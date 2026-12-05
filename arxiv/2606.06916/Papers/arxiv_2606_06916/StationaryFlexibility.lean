module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06916.Defs
public import Papers.arxiv_2606_06916.LittlewoodPaley
public import Papers.arxiv_2606_06916.WienerSpace
public import Papers.arxiv_2606_06916.IntermittentSlab

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Stationary Convex Integration Building Blocks for Periodic gKdV

Part 1 of the formalization of Theorem `\label{thm:stat-gkdv-flex}`: smooth periodic algebra and
Parseval identities, the relaxed stationary $k$-gKdV equation (`IsRelaxedStat`) and its weak
formulation, dyadic fixed-intermittency parameters (`sLam`, `sMu`, `sMuSqrt`, `sNu`, `sDelta`),
stationary amplitudes (`statAmp`) and frequency-localized increments (`statIncrement`),
$L^p$/$\dot{H}^\alpha$ bounds, the $L^k$ lower bound $\ge 1/2$, and asymptotic $\dot{W}^{-4}$
error estimates for the dispersion, Nash, and oscillation errors.

## Main declarations

* `Papers.arxiv_2606_06916.IsRelaxedStat`, `isRelaxedStat_zero`, `isRelaxedStat_weak`,
  `isRelaxedStat_step`: relaxed stationary $k$-gKdV equation and iteration step.
* `Papers.arxiv_2606_06916.statAmp`, `statIncrement`: smooth amplitude and intermittent
  stationary increment, with `statIncrement_freq_support`, `statIncrement_eLpNorm_le`,
  `statIncrement_dotSobolevNorm_le`, and `statIncrement_Lk_lower`.
* `Papers.arxiv_2606_06916.statDispErr`, `statNashErr`, `statOscErr`, `statNextError`:
  error decomposition and asymptotic $\dot{W}^{-4}$ bounds
  (`statDispErr_dotWiener_eventually_le`, `statNashErr_dotWiener_eventually_le`,
  `statOscErr_dotWiener_eventually_le`, `statNextError_dotWiener_eventually_le`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology TauCeti PeriodicGKdV
open scoped ContDiff ENNReal

namespace Papers.arxiv_2606_06916

/-! ### 1. Smooth Periodic Algebra, Parseval, and Relaxed Stationary Equation -/

/-- The identically zero smooth $1$-periodic function. -/
def spZero : SmoothPeriodicFun := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
/-- Constant smooth $1$-periodic function with value `c`. -/
def spConst (c : ℝ) : SmoothPeriodicFun := ⟨fun _ ↦ c, contDiff_const, fun _ ↦ rfl⟩
/-- Pointwise sum of two smooth $1$-periodic functions. -/
def spAdd (f g : SmoothPeriodicFun) : SmoothPeriodicFun :=
  ⟨fun x ↦ f.liftFun x + g.liftFun x, f.smooth.add g.smooth,
    fun x ↦ by simp [f.periodic x, g.periodic x]⟩
/-- Pointwise difference of two smooth $1$-periodic functions. -/
def spSub (f g : SmoothPeriodicFun) : SmoothPeriodicFun :=
  ⟨fun x ↦ f.liftFun x - g.liftFun x, f.smooth.sub g.smooth,
    fun x ↦ by simp [f.periodic x, g.periodic x]⟩
/-- Scalar multiple of a smooth $1$-periodic function. -/
def spSmul (c : ℝ) (f : SmoothPeriodicFun) : SmoothPeriodicFun :=
  ⟨fun x ↦ c * f.liftFun x, contDiff_const.mul f.smooth, fun x ↦ by simp [f.periodic x]⟩
/-- Natural-number power of a smooth $1$-periodic function. -/
def spPow (f : SmoothPeriodicFun) (n : ℕ) : SmoothPeriodicFun :=
  ⟨fun x ↦ f.liftFun x ^ n, f.smooth.pow n, fun x ↦ by simp [f.periodic x]⟩
/-- Finite sum of smooth $1$-periodic functions. -/
def spFinsetSum {ι : Type*} (I : Finset ι) (f : ι → SmoothPeriodicFun) : SmoothPeriodicFun :=
  ⟨fun x ↦ ∑ i ∈ I, (f i).liftFun x, ContDiff.sum fun i _ ↦ (f i).smooth,
    fun x ↦ by simp [fun i ↦ (f i).periodic x]⟩

lemma spZero_liftFun (x : ℝ) : spZero.liftFun x = 0 := by rfl
lemma spConst_liftFun (c x : ℝ) : (spConst c).liftFun x = c := by rfl
lemma spAdd_liftFun (f g : SmoothPeriodicFun) (x : ℝ) :
    (spAdd f g).liftFun x = f.liftFun x + g.liftFun x := by rfl
lemma spSub_liftFun (f g : SmoothPeriodicFun) (x : ℝ) :
    (spSub f g).liftFun x = f.liftFun x - g.liftFun x := by rfl
lemma spSmul_liftFun (c : ℝ) (f : SmoothPeriodicFun) (x : ℝ) :
    (spSmul c f).liftFun x = c * f.liftFun x := by rfl
lemma spPow_liftFun (f : SmoothPeriodicFun) (n : ℕ) (x : ℝ) :
    (spPow f n).liftFun x = f.liftFun x ^ n := by rfl
lemma spFinsetSum_liftFun {ι : Type*} (I : Finset ι) (f : ι → SmoothPeriodicFun) (x : ℝ) :
    (spFinsetSum I f).liftFun x = ∑ i ∈ I, (f i).liftFun x := by rfl

lemma spZero_eval (x : UnitCircle) : spZero.eval x = 0 :=
  QuotientAddGroup.induction_on x fun _ ↦ by simp [spZero, SmoothPeriodicFun.eval_coe]
lemma spConst_eval (c : ℝ) (x : UnitCircle) : (spConst c).eval x = c :=
  QuotientAddGroup.induction_on x fun _ ↦ by simp [spConst, SmoothPeriodicFun.eval_coe]
lemma spAdd_eval (f g : SmoothPeriodicFun) (x : UnitCircle) :
    (spAdd f g).eval x = f.eval x + g.eval x :=
  QuotientAddGroup.induction_on x fun _ ↦ by simp [spAdd, SmoothPeriodicFun.eval_coe]
lemma spSub_eval (f g : SmoothPeriodicFun) (x : UnitCircle) :
    (spSub f g).eval x = f.eval x - g.eval x :=
  QuotientAddGroup.induction_on x fun _ ↦ by simp [spSub, SmoothPeriodicFun.eval_coe]
lemma spSmul_eval (c : ℝ) (f : SmoothPeriodicFun) (x : UnitCircle) :
    (spSmul c f).eval x = c * f.eval x :=
  QuotientAddGroup.induction_on x fun _ ↦ by simp [spSmul, SmoothPeriodicFun.eval_coe]
lemma spPow_eval (f : SmoothPeriodicFun) (n : ℕ) (x : UnitCircle) :
    (spPow f n).eval x = f.eval x ^ n :=
  QuotientAddGroup.induction_on x fun _ ↦ by simp [spPow, SmoothPeriodicFun.eval_coe]
lemma spFinsetSum_eval {ι : Type*} (I : Finset ι) (f : ι → SmoothPeriodicFun) (x : UnitCircle) :
    (spFinsetSum I f).eval x = ∑ i ∈ I, (f i).eval x :=
  QuotientAddGroup.induction_on x fun _ ↦ by simp [spFinsetSum, SmoothPeriodicFun.eval_coe]
lemma spMul_liftFun (f g : SmoothPeriodicFun) (x : ℝ) :
    (f.mul g).liftFun x = f.liftFun x * g.liftFun x := by
  rw [← SmoothPeriodicFun.eval_coe, SmoothPeriodicFun.mul_eval, SmoothPeriodicFun.eval_coe,
    SmoothPeriodicFun.eval_coe]

private lemma cont_int {E : Type*} [NormedAddCommGroup E]
    {f : UnitCircle → E} (hf : Continuous f) : Integrable f circleMeasure :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
lemma sp_integrable (f : SmoothPeriodicFun) : Integrable f.eval circleMeasure :=
  cont_int f.continuous_eval
lemma summable_norm_coeff (f : SmoothPeriodicFun) :
    Summable fun ξ : ℤ ↦ ‖realFourierCoeff f.eval ξ‖ := by
  simpa [memWiener_def] using f.memWiener 0
lemma wienerNorm_zero_eq (c : ℤ → ℂ) : wienerNorm 0 c = ∑' ξ : ℤ, ‖c ξ‖ := by
  simp [wienerNorm_def]

lemma realFourierCoeff_spAdd (f g : SmoothPeriodicFun) (ξ : ℤ) :
    realFourierCoeff (spAdd f g).eval ξ =
      realFourierCoeff f.eval ξ + realFourierCoeff g.eval ξ := by
  rw [show (spAdd f g).eval = fun x ↦ f.eval x + g.eval x from funext (spAdd_eval f g)]
  exact realFourierCoeff_add (sp_integrable f) (sp_integrable g) ξ
lemma realFourierCoeff_spSub (f g : SmoothPeriodicFun) (ξ : ℤ) :
    realFourierCoeff (spSub f g).eval ξ =
      realFourierCoeff f.eval ξ - realFourierCoeff g.eval ξ := by
  have h := realFourierCoeff_add (sp_integrable f) ((sp_integrable g).const_mul (-1)) ξ
  rw [realFourierCoeff_smul (-1)] at h
  rw [show (spSub f g).eval = fun x ↦ f.eval x + (-1) * g.eval x from funext fun x ↦ by
    rw [spSub_eval]; ring, h]; push_cast; ring
lemma realFourierCoeff_spSmul (c : ℝ) (f : SmoothPeriodicFun) (ξ : ℤ) :
    realFourierCoeff (spSmul c f).eval ξ = (c : ℂ) * realFourierCoeff f.eval ξ := by
  rw [show (spSmul c f).eval = fun x ↦ c * f.eval x from funext (spSmul_eval c f)]
  exact realFourierCoeff_smul c f.eval ξ
lemma realFourierCoeff_spFinsetSum {ι : Type*} (I : Finset ι)
    (f : ι → SmoothPeriodicFun) (ξ : ℤ) :
    realFourierCoeff (spFinsetSum I f).eval ξ = ∑ i ∈ I, realFourierCoeff (f i).eval ξ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show (spFinsetSum ∅ f).eval = fun _ ↦ (0 : ℝ) from funext fun x ↦ by
      rw [spFinsetSum_eval, Finset.sum_empty], realFourierCoeff_const]; split_ifs <;> simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih,
      show (spFinsetSum (insert a s) f).eval =
        fun x ↦ (f a).eval x + (spFinsetSum s f).eval x from
          funext fun x ↦ by rw [spFinsetSum_eval, spFinsetSum_eval, Finset.sum_insert ha]]
    exact realFourierCoeff_add (sp_integrable (f a)) (sp_integrable (spFinsetSum s f)) ξ
lemma realFourierCoeff_spZero (ξ : ℤ) : realFourierCoeff spZero.eval ξ = 0 := by
  rw [show spZero.eval = fun _ ↦ (0 : ℝ) from funext spZero_eval, realFourierCoeff_const]
  split_ifs <;> simp

lemma dotWienerNorm_smul (c : ℝ) (s : ℝ) (a : ℤ → ℂ) :
    dotWienerNorm s (fun ξ ↦ (c : ℂ) * a ξ) = |c| * dotWienerNorm s a := by
  rw [dotWienerNorm_def, dotWienerNorm_def, ← tsum_mul_left]
  refine tsum_congr fun ξ ↦ ?_
  split_ifs <;> [simp; (rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring)]
lemma dotWienerNorm_le_const_mul_sup {s M : ℝ} (hs : 1 < s) {a : ℤ → ℂ}
    (ha : ∀ ξ ≠ 0, ‖a ξ‖ ≤ M) :
    dotWienerNorm (-s) a ≤ (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s)) * M := by
  rw [dotWienerNorm_def, ← tsum_mul_right]
  have hdom := (summable_abs_int_rpow_neg hs).mul_right M
  have hle : ∀ ξ : ℤ, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) * ‖a ξ‖) ≤
      (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s)) * M := fun ξ ↦ by
    split_ifs with hξ <;> [simp; exact mul_le_mul_of_nonneg_left (ha ξ hξ) (by positivity)]
  exact (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle hdom).tsum_le_tsum
    hle hdom
lemma dotWienerNorm_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {a : ℤ → ℂ} (ha : MemDotWiener s₂ a) :
    dotWienerNorm s₁ a ≤ dotWienerNorm s₂ a := by
  rw [dotWienerNorm_def, dotWienerNorm_def]; rw [memDotWiener_def] at ha
  have hle : ∀ ξ : ℤ, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s₁ * ‖a ξ‖) ≤
      (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s₂ * ‖a ξ‖) := fun ξ ↦ by
    split_ifs with hξ
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Int.one_le_abs hξ) h) (norm_nonneg _)
  exact (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle ha).tsum_le_tsum hle ha

lemma dotWienerNorm_spFinsetSum_le {ι : Type*} (I : Finset ι) (s : ℝ)
    (f : ι → SmoothPeriodicFun) :
    dotWienerNorm s (realFourierCoeff (spFinsetSum I f).eval) ≤
      ∑ i ∈ I, dotWienerNorm s (realFourierCoeff (f i).eval) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : dotWienerNorm s (realFourierCoeff (spFinsetSum ∅ f).eval) = 0 :=
      dotWienerNorm_of_zero_mode_only fun ξ _ ↦ by
        rw [realFourierCoeff_spFinsetSum, Finset.sum_empty]
    linarith
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hadd : realFourierCoeff (spFinsetSum (insert a t) f).eval =
        realFourierCoeff (f a).eval + realFourierCoeff (spFinsetSum t f).eval := funext fun ξ ↦ by
      rw [realFourierCoeff_spFinsetSum, Finset.sum_insert ha, ← realFourierCoeff_spFinsetSum]; rfl
    rw [hadd]
    exact (dotWienerNorm_add_le ((f a).memDotWiener s) ((spFinsetSum t f).memDotWiener s)).trans
      (add_le_add le_rfl ih)

lemma wienerNorm_zero_mul_le (f g : SmoothPeriodicFun) :
    wienerNorm 0 (realFourierCoeff (f.mul g).eval) ≤
      wienerNorm 0 (realFourierCoeff f.eval) * wienerNorm 0 (realFourierCoeff g.eval) := by
  have hf := summable_norm_coeff f; have hg := summable_norm_coeff g
  have hprod : Summable fun p : ℤ × ℤ ↦
      ‖realFourierCoeff f.eval p.1‖ * ‖realFourierCoeff g.eval p.2‖ :=
    hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (p.1 + p.2, p.2), fun p ↦ (p.1 - p.2, p.2),
    fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  have hsum_e : Summable fun p : ℤ × ℤ ↦
      ‖realFourierCoeff f.eval (p.1 - p.2)‖ * ‖realFourierCoeff g.eval p.2‖ :=
    (e.symm.summable_iff.2 hprod).congr fun p ↦ by simp [e]
  have hpt : ∀ ξ : ℤ, ‖realFourierCoeff (f.mul g).eval ξ‖ ≤
      ∑' η : ℤ, ‖realFourierCoeff f.eval (ξ - η)‖ * ‖realFourierCoeff g.eval η‖ := fun ξ ↦ by
    rw [show (f.mul g).eval = fun x ↦ f.eval x * g.eval x from funext (f.mul_eval g),
      realFourierCoeff_mul, fourierConv_def]
    have hfib : Summable fun η : ℤ ↦
        ‖realFourierCoeff f.eval (ξ - η) * realFourierCoeff g.eval η‖ := by
      simpa only [norm_mul] using (summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hsum_e |>.1 ξ
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hfib
  have hdom := (summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hsum_e |>.2
  have htsum_eq : (∑' ξ : ℤ, ∑' η : ℤ,
        ‖realFourierCoeff f.eval (ξ - η)‖ * ‖realFourierCoeff g.eval η‖) =
      (∑' ξ : ℤ, ‖realFourierCoeff f.eval ξ‖) * ∑' η : ℤ, ‖realFourierCoeff g.eval η‖ := by
    rw [← hsum_e.tsum_prod' ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hsum_e |>.1),
      ← e.tsum_eq]
    have heq : (∑' p : ℤ × ℤ, ‖realFourierCoeff f.eval ((e p).1 - (e p).2)‖ *
        ‖realFourierCoeff g.eval (e p).2‖) =
        ∑' p : ℤ × ℤ, ‖realFourierCoeff f.eval p.1‖ * ‖realFourierCoeff g.eval p.2‖ :=
      tsum_congr fun ⟨_, _⟩ ↦ by simp [e]
    rw [heq, hprod.tsum_prod' (fun a ↦ hg.mul_left ‖realFourierCoeff f.eval a‖)]
    simp_rw [tsum_mul_left]; rw [tsum_mul_right]
  rw [wienerNorm_zero_eq, wienerNorm_zero_eq, wienerNorm_zero_eq]
  exact ((summable_norm_coeff (f.mul g)).tsum_le_tsum hpt hdom).trans_eq htsum_eq

lemma wienerNorm_zero_pow_le (f : SmoothPeriodicFun) (n : ℕ) :
    wienerNorm 0 (realFourierCoeff (spPow f n).eval) ≤
      wienerNorm 0 (realFourierCoeff f.eval) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, wienerNorm_zero_eq,
      show (spPow f 0).eval = fun _ ↦ (1 : ℝ) from funext fun x ↦ by simp [spPow_eval]]
    simp_rw [realFourierCoeff_const]
    rw [tsum_eq_single (0 : ℤ) (fun ξ hξ ↦ by simp [hξ])]; simp
  | succ m ih =>
    rw [pow_succ, show spPow f (m + 1) = (spPow f m).mul f from by
      ext x; rw [spMul_liftFun]; simp [spPow, _root_.pow_succ]]
    exact (wienerNorm_zero_mul_le (spPow f m) f).trans
      (mul_le_mul_of_nonneg_right ih (wienerNorm_nonneg 0 _))

lemma abs_eval_le_wienerNorm_zero (f : SmoothPeriodicFun) (x : UnitCircle) :
    |f.eval x| ≤ wienerNorm 0 (realFourierCoeff f.eval) := by
  have hsum := summable_norm_coeff f
  let fc : C(UnitCircle, ℂ) :=
    ⟨fun y ↦ (f.eval y : ℂ), Complex.continuous_ofReal.comp f.continuous_eval⟩
  have hfc : fourierCoeff fc = realFourierCoeff f.eval :=
    funext fun ξ ↦ (realFourierCoeff_apply _ _).symm
  have hpt := (has_pointwise_sum_fourier_series_of_summable (hfc ▸ hsum.of_norm) x).tsum_eq
  rw [hfc] at hpt
  have hterm : Summable fun ξ : ℤ ↦ ‖realFourierCoeff f.eval ξ • fourier ξ x‖ := by
    simpa [norm_smul, fourier_apply] using hsum
  calc |f.eval x| = ‖(f.eval x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑' ξ : ℤ, realFourierCoeff f.eval ξ • fourier ξ x‖ := by rw [hpt]; rfl
    _ ≤ ∑' ξ : ℤ, ‖realFourierCoeff f.eval ξ • fourier ξ x‖ := norm_tsum_le_tsum_norm hterm
    _ = wienerNorm 0 (realFourierCoeff f.eval) := by
      rw [wienerNorm_zero_eq]; exact tsum_congr fun ξ ↦ by simp [fourier_apply]

lemma integral_mul_eq_fourierPairing (f g : SmoothPeriodicFun) :
    ∫ x : UnitCircle, f.eval x * g.eval x ∂circleMeasure =
      fourierPairing (realFourierCoeff f.eval) (realFourierCoeff g.eval) := by
  have hsum := summable_norm_coeff g
  have hpt : ∀ x : UnitCircle, (g.eval x : ℂ) =
      ∑' ξ : ℤ, realFourierCoeff g.eval ξ * fourier ξ x := fun x ↦ by
    let gc : C(UnitCircle, ℂ) :=
      ⟨fun y ↦ (g.eval y : ℂ), Complex.continuous_ofReal.comp g.continuous_eval⟩
    have hgc : fourierCoeff gc = realFourierCoeff g.eval :=
      funext fun ξ ↦ (realFourierCoeff_apply _ _).symm
    have h := (has_pointwise_sum_fourier_series_of_summable (hgc ▸ hsum.of_norm) x).tsum_eq
    rw [hgc] at h; simpa [gc, smul_eq_mul] using h.symm
  have hmul_pt : ∀ x : UnitCircle, ((f.eval x * g.eval x : ℝ) : ℂ) =
      ∑' ξ : ℤ, (f.eval x : ℂ) * fourier ξ x * realFourierCoeff g.eval ξ := fun x ↦ by
    have hs : Summable fun ξ : ℤ ↦ realFourierCoeff g.eval ξ * fourier ξ x :=
      Summable.of_norm (by simpa [norm_mul, fourier_apply] using hsum)
    rw [Complex.ofReal_mul, hpt x, ← hs.tsum_mul_left]
    exact tsum_congr fun ξ ↦ by ring
  have hint : ∀ ξ : ℤ, Integrable (fun x : UnitCircle ↦
      (f.eval x : ℂ) * fourier ξ x * realFourierCoeff g.eval ξ) circleMeasure := fun ξ ↦
    cont_int (((Complex.continuous_ofReal.comp f.continuous_eval).mul (fourier ξ).continuous).mul
      continuous_const)
  have hdom : Summable fun ξ : ℤ ↦ ∫ x : UnitCircle,
      ‖(f.eval x : ℂ) * fourier ξ x * realFourierCoeff g.eval ξ‖ ∂circleMeasure := by
    rw [show (fun ξ : ℤ ↦ ∫ x : UnitCircle,
        ‖(f.eval x : ℂ) * fourier ξ x * realFourierCoeff g.eval ξ‖ ∂circleMeasure) =
        fun ξ ↦ (∫ x : UnitCircle, |f.eval x| ∂circleMeasure) *
          ‖realFourierCoeff g.eval ξ‖ from by
      ext ξ; rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [fourier_apply])]
    exact hsum.mul_left _
  have hof : ((∫ x : UnitCircle, f.eval x * g.eval x ∂circleMeasure : ℝ) : ℂ) =
      ∫ x : UnitCircle, ((f.eval x * g.eval x : ℝ) : ℂ) ∂circleMeasure :=
    (_root_.integral_ofReal (𝕜 := ℂ)).symm
  have hC : ((∫ x : UnitCircle, f.eval x * g.eval x ∂circleMeasure : ℝ) : ℂ) =
      ∑' ξ : ℤ, realFourierCoeff f.eval ξ * starRingEnd ℂ (realFourierCoeff g.eval ξ) := by
    rw [hof,
      show (fun x : UnitCircle ↦ ((f.eval x * g.eval x : ℝ) : ℂ)) =
        fun x ↦ ∑' ξ : ℤ, (f.eval x : ℂ) * fourier ξ x * realFourierCoeff g.eval ξ from
      funext hmul_pt, ← integral_tsum_of_summable_integral_norm hint hdom, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun ξ ↦ ?_
    rw [Equiv.neg_apply, integral_mul_const, ← realFourierCoeff_neg g.eval ξ]
    congr 1; rw [realFourierCoeff_apply, fourierCoeff]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])
  rw [fourierPairing_def, ← hC, Complex.ofReal_re]

lemma realFourierCoeff_spPow_eq_nonZero (f : SmoothPeriodicFun) (k : ℕ) {η : ℤ}
    (hη : η ≠ 0) :
    realFourierCoeff (spPow f k).eval η =
      nonZeroStationaryProdCoeff k (fun _ ↦ realFourierCoeff f.eval) η := by
  have hf := summable_norm_coeff f
  have hprod_sum : ∀ n : ℕ, Summable fun ξ : Fin n → ℤ ↦ ∏ i, ‖realFourierCoeff f.eval (ξ i)‖ := by
    intro n; induction n with
    | zero => exact (hasSum_fintype _).summable
    | succ r ihr =>
      let e : (ℤ × (Fin r → ℤ)) ≃ (Fin (r + 1) → ℤ) :=
        ⟨fun p ↦ Fin.cons p.1 p.2, fun v ↦ (v 0, fun i ↦ v i.succ),
          fun ⟨_, _⟩ ↦ by ext <;> simp, fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp⟩
      exact e.summable_iff.1 ((hf.mul_of_nonneg ihr (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).congr fun p ↦ by
          simp [e, Fin.prod_univ_succ])
  have hpow_all : ∀ (n : ℕ) (ζ : ℤ), realFourierCoeff (spPow f n).eval ζ =
      ∑' ξ : {ξ : Fin n → ℤ // ∑ i, ξ i = ζ}, ∏ i, realFourierCoeff f.eval (ξ.1 i) := by
    intro n; induction n with
    | zero =>
      intro ζ
      rw [show (spPow f 0).eval = fun _ ↦ (1 : ℝ) from funext fun x ↦ by simp [spPow_eval],
        realFourierCoeff_const]
      by_cases hζ : ζ = 0
      · subst hζ
        have : Unique {ξ : Fin 0 → ℤ // ∑ i, ξ i = (0 : ℤ)} :=
          ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
        rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h), tsum_fintype]; simp
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hζ)]
        have : IsEmpty {ξ : Fin 0 → ℤ // ∑ i, ξ i = ζ} :=
          ⟨fun ⟨_, h⟩ ↦ hζ (by simpa using h.symm)⟩
        exact tsum_empty.symm
    | succ r ihr =>
      intro ζ
      rw [show (spPow f (r + 1)).eval = fun x ↦ f.eval x * (spPow f r).eval x from
        funext fun x ↦ by simp [spPow_eval, _root_.pow_succ'], realFourierCoeff_mul,
        fourierConv_def]
      simp_rw [ihr]
      have hfib_sum : ∀ α : ℤ, Summable fun ξ : {ξ : Fin r → ℤ // ∑ i, ξ i = α} ↦
          ∏ i, realFourierCoeff f.eval (ξ.1 i) := fun α ↦
        Summable.of_norm (((hprod_sum r).subtype _).congr fun ξ ↦ by simp [norm_prod])
      simp_rw [← (hfib_sum _).tsum_mul_left]
      let e : (Σ α : ℤ, {ξ : Fin r → ℤ // ∑ i, ξ i = α}) ≃
          {ξ : Fin (r + 1) → ℤ // ∑ i, ξ i = ζ} :=
        { toFun := fun p ↦ ⟨Fin.cons (ζ - p.1) p.2.1, by
            rw [Fin.sum_univ_succ, Fin.cons_zero]; simp [p.2.2]⟩
          invFun := fun ξ ↦ ⟨∑ i : Fin r, ξ.1 i.succ, ⟨fun i ↦ ξ.1 i.succ, rfl⟩⟩
          left_inv := fun ⟨α, ⟨v, hv⟩⟩ ↦ by
            cases hv; ext <;> simp
          right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (funext fun i ↦ by
            refine Fin.cases ?_ (fun j ↦ by simp) i
            simp only [Fin.cons_zero]; rw [Fin.sum_univ_succ] at hv; linarith) }
      have htot : Summable fun ξ : {ξ : Fin (r + 1) → ℤ // ∑ i, ξ i = ζ} ↦
          ∏ i, realFourierCoeff f.eval (ξ.1 i) :=
        Summable.of_norm (((hprod_sum (r + 1)).subtype _).congr fun ξ ↦ by simp [norm_prod])
      have hsig : Summable fun p : (Σ α : ℤ, {ξ : Fin r → ℤ // ∑ i, ξ i = α}) ↦
          realFourierCoeff f.eval (ζ - p.1) * ∏ i, realFourierCoeff f.eval (p.2.1 i) :=
        (e.summable_iff.2 htot).congr fun p ↦ by simp [e, Fin.prod_univ_succ]
      have h1 := hsig.tsum_sigma' fun α ↦
        (hfib_sum α).mul_left (realFourierCoeff f.eval (ζ - α))
      have h2 := e.tsum_eq (fun ξ : {ξ : Fin (r + 1) → ℤ // ∑ i, ξ i = ζ} ↦
        ∏ i, realFourierCoeff f.eval (ξ.1 i))
      rw [← h1, ← h2]
      exact tsum_congr fun p ↦ by simp [e, Fin.prod_univ_succ]
  rw [nonZeroStationaryProdCoeff_of_ne_zero _ _ hη, hpow_all k η]

/-- Relaxed stationary $k$-gKdV equation $a u^{(3)} + b (u^k)' = E'$. -/
def IsRelaxedStat (k : ℕ) (a b : ℝ) (u E : SmoothPeriodicFun) : Prop :=
  ∀ x : ℝ, a * (u.derivN 3).eval (x : UnitCircle) +
    b * (k : ℝ) * (u.liftFun x) ^ (k - 1) * (u.derivN 1).eval (x : UnitCircle) =
    (E.derivN 1).eval (x : UnitCircle)

lemma isRelaxedStat_def (k : ℕ) (a b : ℝ) (u E : SmoothPeriodicFun) :
    IsRelaxedStat k a b u E ↔
      ∀ x : ℝ, a * (u.derivN 3).eval (x : UnitCircle) +
        b * (k : ℝ) * (u.liftFun x) ^ (k - 1) * (u.derivN 1).eval (x : UnitCircle) =
        (E.derivN 1).eval (x : UnitCircle) := by rfl

lemma isRelaxedStat_zero (k : ℕ) (a b : ℝ) : IsRelaxedStat k a b spZero spZero := by
  intro x
  have hd : ∀ n : ℕ, (spZero.derivN n).eval (x : UnitCircle) = 0 := fun n ↦ by
    rw [SmoothPeriodicFun.derivN_eval_coe]; exact iteratedDeriv_const_zero
  simp [hd 3, hd 1]

lemma isRelaxedStat_weak {k : ℕ} {a b : ℝ} {u E : SmoothPeriodicFun}
    (hrel : IsRelaxedStat k a b u E) (ψ : SmoothPeriodicFun) :
    -a * fourierPairing (realFourierCoeff u.eval) (realFourierCoeff (ψ.derivN 3).eval) -
      b * dotFourierPairing (nonZeroStationaryProdCoeff k (fun _ ↦ realFourierCoeff u.eval))
        (realFourierCoeff (ψ.derivN 1).eval) =
      -dotFourierPairing (realFourierCoeff E.eval) (realFourierCoeff (ψ.derivN 1).eval) := by
  have hIbp : ∀ (f g : SmoothPeriodicFun),
      ∫ x : UnitCircle, (f.derivN 1).eval x * g.eval x ∂circleMeasure =
        -∫ x : UnitCircle, f.eval x * (g.derivN 1).eval x ∂circleMeasure := fun f g ↦ by
    have hvol : circleMeasure = (volume : Measure UnitCircle) := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
    have htoI : ∀ h : UnitCircle → ℝ,
        ∫ x : UnitCircle, h x ∂circleMeasure = ∫ t in (0 : ℝ)..1, h (t : UnitCircle) := fun h ↦ by
      rw [hvol, ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0 h, zero_add]
    rw [htoI, htoI]
    have hfg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ f.liftFun s * g.liftFun s)
        ((f.derivN 1).eval (t : UnitCircle) * g.eval (t : UnitCircle) +
          f.eval (t : UnitCircle) * (g.derivN 1).eval (t : UnitCircle)) t := fun t ↦ by
      rw [SmoothPeriodicFun.derivN_eval_coe, SmoothPeriodicFun.derivN_eval_coe,
        iteratedDeriv_one, iteratedDeriv_one, f.eval_coe, g.eval_coe]
      exact (f.smooth.differentiable (by simp) t).hasDerivAt.mul
        (g.smooth.differentiable (by simp) t).hasDerivAt
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (f.derivN 1).eval (t : UnitCircle) *
        g.eval (t : UnitCircle)) volume 0 1 :=
      (((f.derivN 1).continuous_eval.mul g.continuous_eval).comp
        (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t : ℝ ↦ f.eval (t : UnitCircle) *
        (g.derivN 1).eval (t : UnitCircle)) volume 0 1 :=
      ((f.continuous_eval.mul (g.derivN 1).continuous_eval).comp
        (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hfg_deriv t) (h1.add h2)
    have hper : f.liftFun 1 * g.liftFun 1 - f.liftFun 0 * g.liftFun 0 = 0 := by
      have hf1 := f.periodic 0; have hg1 := g.periodic 0
      rw [zero_add] at hf1 hg1; rw [hf1, hg1, sub_self]
    rw [intervalIntegral.integral_add h1 h2, hper] at hftc; linarith
  have hderiv_pow : ∀ x : ℝ, ((spPow u k).derivN 1).eval (x : UnitCircle) =
      (k : ℝ) * (u.liftFun x) ^ (k - 1) * (u.derivN 1).eval (x : UnitCircle) := fun x ↦ by
    rw [SmoothPeriodicFun.derivN_eval_coe, SmoothPeriodicFun.derivN_eval_coe,
      iteratedDeriv_one, iteratedDeriv_one]
    exact ((u.smooth.differentiable (by simp) x).hasDerivAt.pow k).deriv
  have hpt : ∀ x : UnitCircle, (a * (u.derivN 3).eval x + b * ((spPow u k).derivN 1).eval x) *
      ψ.eval x = (E.derivN 1).eval x * ψ.eval x := fun x ↦
    QuotientAddGroup.induction_on x fun r ↦ by
      have hr := hrel r; rw [hderiv_pow r]
      rw [show b * ((k : ℝ) * u.liftFun r ^ (k - 1) * (u.derivN 1).eval (r : UnitCircle)) =
        b * (k : ℝ) * u.liftFun r ^ (k - 1) * (u.derivN 1).eval (r : UnitCircle) by ring, hr]
  have hint_eq : a * ∫ x : UnitCircle, (u.derivN 3).eval x * ψ.eval x ∂circleMeasure +
      b * ∫ x : UnitCircle, ((spPow u k).derivN 1).eval x * ψ.eval x ∂circleMeasure =
      ∫ x : UnitCircle, (E.derivN 1).eval x * ψ.eval x ∂circleMeasure := by
    have hA : Integrable (fun x : UnitCircle ↦
        a * ((u.derivN 3).eval x * ψ.eval x)) circleMeasure :=
      cont_int (continuous_const.mul ((u.derivN 3).continuous_eval.mul ψ.continuous_eval))
    have hB : Integrable (fun x : UnitCircle ↦
        b * (((spPow u k).derivN 1).eval x * ψ.eval x)) circleMeasure :=
      cont_int (continuous_const.mul (((spPow u k).derivN 1).continuous_eval.mul ψ.continuous_eval))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hA hB]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [← hpt x]; ring)
  have hstep : ∀ (f : SmoothPeriodicFun) (n : ℕ),
      f.derivN (n + 1) = (f.derivN n).derivN 1 := fun f n ↦ by
    ext x; rw [SmoothPeriodicFun.derivN_liftFun, SmoothPeriodicFun.derivN_liftFun,
      iteratedDeriv_one, iteratedDeriv_succ]
    exact congrArg (deriv · x) (funext fun y ↦ (f.derivN_liftFun n y).symm)
  have h3 : ∫ x : UnitCircle, (u.derivN 3).eval x * ψ.eval x ∂circleMeasure =
      -∫ x : UnitCircle, u.eval x * (ψ.derivN 3).eval x ∂circleMeasure := by
    have h1 := hIbp (u.derivN 2) ψ; have h2 := hIbp (u.derivN 1) (ψ.derivN 1)
    have h3' := hIbp u (ψ.derivN 2)
    rw [← hstep u 2] at h1; rw [← hstep u 1, ← hstep ψ 1] at h2; rw [← hstep ψ 2] at h3'; linarith
  rw [h3, hIbp (spPow u k) ψ, hIbp E ψ, integral_mul_eq_fourierPairing u (ψ.derivN 3),
    integral_mul_eq_fourierPairing (spPow u k) (ψ.derivN 1),
    integral_mul_eq_fourierPairing E (ψ.derivN 1)] at hint_eq
  have hpsi0 : realFourierCoeff (ψ.derivN 1).eval 0 = 0 := by
    rw [ψ.realFourierCoeff_derivN 1 0]; simp
  have hfp_eq_dot : ∀ c : ℤ → ℂ, fourierPairing c (realFourierCoeff (ψ.derivN 1).eval) =
      dotFourierPairing c (realFourierCoeff (ψ.derivN 1).eval) := fun c ↦ by
    rw [fourierPairing_def, dotFourierPairing_def]; congr 1
    exact tsum_congr fun ξ ↦ by split_ifs with hξ <;> [subst hξ; rfl]; simp [hpsi0]
  have hpow_dot : dotFourierPairing (realFourierCoeff (spPow u k).eval)
        (realFourierCoeff (ψ.derivN 1).eval) =
      dotFourierPairing (nonZeroStationaryProdCoeff k (fun _ ↦ realFourierCoeff u.eval))
        (realFourierCoeff (ψ.derivN 1).eval) := by
    rw [dotFourierPairing_def, dotFourierPairing_def]; congr 1
    exact tsum_congr fun ξ ↦ by
      split_ifs with hξ <;> [rfl; rw [realFourierCoeff_spPow_eq_nonZero u k hξ]]
  rw [hfp_eq_dot, hfp_eq_dot, hpow_dot] at hint_eq; linarith

/-! ### 2. Stationary Convex Integration Parameters, Amplitude, and Step -/

/-- Stationary oscillation error `E_O = E + b w^k`. -/
def statOscErr (k : ℕ) (b : ℝ) (E w : SmoothPeriodicFun) : SmoothPeriodicFun :=
  spAdd E (spSmul b (spPow w k))
/-- Stationary Nash error `E_N = b ∑_{0 < n < k} C(k, n) w^n u^{k - n}`. -/
def statNashErr (k : ℕ) (b : ℝ) (u w : SmoothPeriodicFun) : SmoothPeriodicFun :=
  spSmul b (spFinsetSum (Finset.Ioo 0 k) fun n ↦
    spSmul (Nat.choose k n : ℝ) ((spPow w n).mul (spPow u (k - n))))
/-- Stationary dispersion error `E_D = a w''`. -/
def statDispErr (a : ℝ) (w : SmoothPeriodicFun) : SmoothPeriodicFun :=
  spSmul a (w.derivN 2)
/-- Stationary relaxed error update `E_next = E_O + E_N + E_D`. -/
def statNextError (k : ℕ) (a b : ℝ) (u E w : SmoothPeriodicFun) : SmoothPeriodicFun :=
  spAdd (spAdd (statOscErr k b E w) (statNashErr k b u w)) (statDispErr a w)

lemma statOscErr_def (k : ℕ) (b : ℝ) (E w : SmoothPeriodicFun) :
    statOscErr k b E w = spAdd E (spSmul b (spPow w k)) := by rfl
lemma statNashErr_def (k : ℕ) (b : ℝ) (u w : SmoothPeriodicFun) :
    statNashErr k b u w = spSmul b (spFinsetSum (Finset.Ioo 0 k) fun n ↦
      spSmul (Nat.choose k n : ℝ) ((spPow w n).mul (spPow u (k - n)))) := by rfl
lemma statDispErr_def (a : ℝ) (w : SmoothPeriodicFun) :
    statDispErr a w = spSmul a (w.derivN 2) := by rfl
lemma statNextError_def (k : ℕ) (a b : ℝ) (u E w : SmoothPeriodicFun) :
    statNextError k a b u E w =
      spAdd (spAdd (statOscErr k b E w) (statNashErr k b u w)) (statDispErr a w) := by rfl

lemma isRelaxedStat_step {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} {u E w : SmoothPeriodicFun}
    (hrel : IsRelaxedStat k a b u E) :
    IsRelaxedStat k a b (spAdd u w) (statNextError k a b u E w) := by
  intro x
  have hdx_add : ∀ (f g : SmoothPeriodicFun) (n : ℕ),
      (spAdd f g |>.derivN n).eval (x : UnitCircle) =
        (f.derivN n).eval (x : UnitCircle) + (g.derivN n).eval (x : UnitCircle) := fun f g n ↦ by
    rw [SmoothPeriodicFun.derivN_eval_coe, SmoothPeriodicFun.derivN_eval_coe,
      SmoothPeriodicFun.derivN_eval_coe]
    exact iteratedDeriv_add (f.smooth.of_le (by simp)).contDiffAt
      (g.smooth.of_le (by simp)).contDiffAt
  have hED : ((statDispErr a w).derivN 1).eval (x : UnitCircle) =
      a * (w.derivN 3).eval (x : UnitCircle) := by
    rw [statDispErr, SmoothPeriodicFun.derivN_eval_coe, SmoothPeriodicFun.derivN_eval_coe,
      iteratedDeriv_one]
    have hfun : (spSmul a (w.derivN 2)).liftFun = fun y ↦ a * iteratedDeriv 2 w.liftFun y :=
      funext fun y ↦ by simp [spSmul, SmoothPeriodicFun.derivN_liftFun]
    have hd2 := (w.smooth.differentiable_iteratedDeriv 2
      (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top 2))) x
    rw [hfun, deriv_const_mul _ hd2, ← iteratedDeriv_succ]
  have hbinom : ∀ y : ℝ, (spAdd (statOscErr k b E w) (statNashErr k b u w)).liftFun y =
      E.liftFun y + b * ((u.liftFun y + w.liftFun y) ^ k - (u.liftFun y) ^ k) := fun y ↦ by
    have hterm : ∀ n : ℕ,
        (spSmul (Nat.choose k n : ℝ) ((spPow w n).mul (spPow u (k - n)))).liftFun y =
          (Nat.choose k n : ℝ) * (w.liftFun y ^ n * u.liftFun y ^ (k - n)) := fun n ↦ by
      change (Nat.choose k n : ℝ) * ((spPow w n).mul (spPow u (k - n))).liftFun y = _
      rw [spMul_liftFun]; rfl
    have hlhs : (spAdd (statOscErr k b E w) (statNashErr k b u w)).liftFun y =
        E.liftFun y + b * w.liftFun y ^ k + b * ∑ n ∈ Finset.Ioo 0 k,
          (Nat.choose k n : ℝ) * (w.liftFun y ^ n * u.liftFun y ^ (k - n)) := by
      change (E.liftFun y + b * w.liftFun y ^ k) +
        b * ∑ n ∈ Finset.Ioo 0 k,
          (spSmul (Nat.choose k n : ℝ) ((spPow w n).mul (spPow u (k - n)))).liftFun y = _
      simp_rw [hterm]
    rw [hlhs]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hadd := add_pow (w.liftFun y) (u.liftFun y) (k' + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right,
      Nat.sub_self, Nat.sub_zero, pow_zero, pow_zero, mul_one, one_mul, Nat.cast_one,
      mul_one, mul_one] at hadd
    have hIoo : ∑ n ∈ Finset.Ioo 0 (k' + 1),
        (Nat.choose (k' + 1) n : ℝ) * (w.liftFun y ^ n * u.liftFun y ^ (k' + 1 - n)) =
        ∑ m ∈ Finset.range k', w.liftFun y ^ (m + 1) * u.liftFun y ^ (k' + 1 - (m + 1)) *
          (Nat.choose (k' + 1) (m + 1) : ℝ) :=
      Finset.sum_bij (fun n _ ↦ n - 1)
        (fun n hn ↦ by rw [Finset.mem_Ioo] at hn; rw [Finset.mem_range]; omega)
        (fun c hc d hd hcd ↦ by rw [Finset.mem_Ioo] at hc hd; omega)
        (fun m hm ↦ ⟨m + 1, by rw [Finset.mem_range] at hm; rw [Finset.mem_Ioo]; omega, by omega⟩)
        (fun n hn ↦ by rw [Finset.mem_Ioo] at hn; rw [show n - 1 + 1 = n by omega]; ring)
    rw [hIoo, add_comm (u.liftFun y) (w.liftFun y), hadd]; ring
  have hON : ((spAdd (statOscErr k b E w) (statNashErr k b u w)).derivN 1).eval (x : UnitCircle) =
      (E.derivN 1).eval (x : UnitCircle) + b * ((k : ℝ) * (u.liftFun x + w.liftFun x) ^ (k - 1) *
        ((u.derivN 1).eval (x : UnitCircle) + (w.derivN 1).eval (x : UnitCircle)) -
        (k : ℝ) * (u.liftFun x) ^ (k - 1) * (u.derivN 1).eval (x : UnitCircle)) := by
    rw [SmoothPeriodicFun.derivN_eval_coe, iteratedDeriv_one, funext hbinom]
    have hds : ∀ f : SmoothPeriodicFun,
        HasDerivAt f.liftFun ((f.derivN 1).eval (x : UnitCircle)) x := fun f ↦ by
      rw [SmoothPeriodicFun.derivN_eval_coe, iteratedDeriv_one]
      exact (f.smooth.differentiable (by simp) x).hasDerivAt
    simpa [mul_assoc] using ((hds E).fun_add
      ((((hds u).fun_add (hds w)).pow k |>.fun_sub ((hds u).pow k)).const_mul b)).deriv
  rw [statNextError, hdx_add _ (statDispErr a w) 1, hON, hED, hdx_add u w 3, hdx_add u w 1]
  change a * ((u.derivN 3).eval (x : UnitCircle) + (w.derivN 3).eval (x : UnitCircle)) +
    b * (k : ℝ) * (u.liftFun x + w.liftFun x) ^ (k - 1) *
      ((u.derivN 1).eval (x : UnitCircle) + (w.derivN 1).eval (x : UnitCircle)) = _
  linarith [hrel x]

/-- Dyadic frequency scale `λ = 2^{N · 2^{m+1}}` for fixed intermittency `δ = 2^{-m}`. -/
def sLam (m N : ℕ) : ℝ := (2 : ℝ) ^ (N * 2 ^ (m + 1))
/-- Dyadic oscillation period parameter `μ = 2^{2N} = λ^δ`. -/
def sMu (N : ℕ) : ℕ := 2 ^ (2 * N)
/-- Square root `μ^{1/2} = 2^N` of the oscillation parameter `sMu N`. -/
def sMuSqrt (N : ℕ) : ℕ := 2 ^ N
/-- High-frequency cutoff `ν = λ · μ = λ^{1+δ}` for stationary increments. -/
def sNu (m N : ℕ) : ℝ := sLam m N * (sMu N : ℝ)
/-- Fixed intermittency exponent `δ = 2^{-m}`. -/
def sDelta (m : ℕ) : ℝ := (2 : ℝ) ^ (-(m : ℤ))

lemma sLam_def (m N : ℕ) : sLam m N = (2 : ℝ) ^ (N * 2 ^ (m + 1)) := by rfl
lemma sMu_def (N : ℕ) : sMu N = 2 ^ (2 * N) := by rfl
lemma sMuSqrt_def (N : ℕ) : sMuSqrt N = 2 ^ N := by rfl
lemma sNu_def (m N : ℕ) : sNu m N = sLam m N * (sMu N : ℝ) := by rfl
lemma sDelta_def (m : ℕ) : sDelta m = (2 : ℝ) ^ (-(m : ℤ)) := by rfl

lemma sDelta_pos (m : ℕ) : 0 < sDelta m := zpow_pos zero_lt_two _
lemma sDelta_le_quarter {m : ℕ} (hm : 2 ≤ m) : sDelta m ≤ 1 / 4 := by
  rw [sDelta, zpow_neg, zpow_natCast, show (1 : ℝ) / 4 = ((2 : ℝ) ^ 2)⁻¹ by norm_num]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hm)
lemma sLam_pos (m N : ℕ) : 0 < sLam m N := by rw [sLam]; positivity
lemma one_le_sLam (m N : ℕ) : 1 ≤ sLam m N := one_le_pow₀ one_le_two
lemma two_le_sLam (m : ℕ) {N : ℕ} (hN : 1 ≤ N) : 2 ≤ sLam m N := by
  rw [sLam]; simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.mul_pos hN (pow_pos (by omega) (m + 1)))
lemma one_le_sMu (N : ℕ) : 1 ≤ sMu N := Nat.one_le_two_pow
lemma sMu_pos (N : ℕ) : (0 : ℝ) < (sMu N : ℝ) := by
  exact_mod_cast (show 0 < sMu N by have := one_le_sMu N; omega)
lemma sMuSqrt_pos (N : ℕ) : (0 : ℝ) < (sMuSqrt N : ℝ) := by rw [sMuSqrt]; positivity
lemma sNu_pos (m N : ℕ) : 0 < sNu m N := mul_pos (sLam_pos m N) (sMu_pos N)
lemma sMu_le_sLam {m : ℕ} (hm : 1 ≤ m) (N : ℕ) : (sMu N : ℝ) ≤ sLam m N := by
  rw [sMu, sLam, Nat.cast_pow, Nat.cast_ofNat]
  refine pow_le_pow_right₀ one_le_two ((Nat.mul_comm 2 N).trans_le (Nat.mul_le_mul_left N ?_))
  exact (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
lemma sLam_rpow_sDelta (m N : ℕ) : sLam m N ^ sDelta m = (sMu N : ℝ) := by
  rw [sLam, sDelta, sMu, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have hexp : ((N * 2 ^ (m + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) = ((2 * N : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, zpow_neg,
      zpow_natCast, pow_succ]; field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
  rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
lemma sLam_div_sMu (m N : ℕ) : sLam m N / (sMu N : ℝ) = sLam m N ^ (1 - sDelta m) := by
  rw [← sLam_rpow_sDelta m N, Real.rpow_sub (sLam_pos m N), Real.rpow_one]
lemma sLam_rpow_one_add_sDelta (m N : ℕ) : sLam m N ^ (1 + sDelta m) = sNu m N := by
  rw [Real.rpow_add (sLam_pos m N), Real.rpow_one, sLam_rpow_sDelta, sNu]
lemma tendsto_sLam (m : ℕ) : Tendsto (sLam m) atTop atTop :=
  tendsto_atTop_mono (fun N : ℕ ↦ by
    rw [sLam]; exact (show (N : ℝ) ≤ (2 : ℝ) ^ N by exact_mod_cast Nat.lt_two_pow_self.le).trans
      (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right N (pow_pos (by omega) _))))
    tendsto_natCast_atTop_atTop
lemma tendsto_sMu : Tendsto (fun N ↦ (sMu N : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun N : ℕ ↦ by
    rw [sMu, Nat.cast_pow, Nat.cast_ofNat]
    exact (show (N : ℝ) ≤ (2 : ℝ) ^ N by exact_mod_cast Nat.lt_two_pow_self.le).trans
      (pow_le_pow_right₀ one_le_two (by omega)))
    tendsto_natCast_atTop_atTop
lemma tendsto_sMuSqrt : Tendsto (fun N ↦ (sMuSqrt N : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun N : ℕ ↦ by
    rw [sMuSqrt, Nat.cast_pow, Nat.cast_ofNat]; exact_mod_cast Nat.lt_two_pow_self.le)
    tendsto_natCast_atTop_atTop

lemma rpow_neg_eventually_le {B θ ε : ℝ} (hB : 0 ≤ B) (hθ : θ < 0) (hε : 0 < ε)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ∀ᶠ N in atTop, B * f N ^ θ ≤ ε := by
  have hneg : 0 < -θ := neg_pos.2 hθ
  let L : ℝ := max (((B + 1) / ε) ^ ((-θ)⁻¹)) 1
  filter_upwards [hf.eventually_ge_atTop L] with N hN
  have hfpos : 0 < f N := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hN
  have hpow : (B + 1) / ε ≤ f N ^ (-θ) := by
    have h1 := Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hN) hneg.le
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (B + 1) / ε),
      inv_mul_cancel₀ hneg.ne', Real.rpow_one] at h1
  have hinv : f N ^ θ ≤ ε / (B + 1) := by
    rw [show θ = -(-θ) by ring, Real.rpow_neg hfpos.le, ← one_div]
    exact (one_div_le_one_div_of_le (by positivity) hpow).trans_eq (one_div_div (B + 1) ε)
  exact ((mul_le_mul_of_nonneg_left hinv hB).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans_eq
      (mul_div_cancel₀ ε (by linarith))

/-- Smooth stationary amplitude `c_q(x) = (A - b⁻¹ E(x))^{1/k}` when `A - b⁻¹ E ≥ 1`. -/
def statAmp (k : ℕ) (b A : ℝ) (E : SmoothPeriodicFun)
    (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x) : SmoothPeriodicFun where
  liftFun x := (A - b⁻¹ * E.liftFun x) ^ ((k : ℝ)⁻¹)
  smooth := ContDiff.rpow_const_of_ne (contDiff_const.sub (contDiff_const.mul E.smooth))
    fun x ↦ by linarith [hpos x]
  periodic x := by simp [E.periodic x]

lemma statAmp_liftFun (k : ℕ) (b A : ℝ) (E : SmoothPeriodicFun)
    (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x) (x : ℝ) :
    (statAmp k b A E hpos).liftFun x = (A - b⁻¹ * E.liftFun x) ^ ((k : ℝ)⁻¹) := by rfl
lemma statAmp_eval_pow {k : ℕ} (hk : 1 ≤ k) (b A : ℝ) (E : SmoothPeriodicFun)
    (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x) (x : UnitCircle) :
    ((statAmp k b A E hpos).eval x) ^ k = A - b⁻¹ * E.eval x :=
  QuotientAddGroup.induction_on x fun r ↦ by
    rw [SmoothPeriodicFun.eval_coe, SmoothPeriodicFun.eval_coe]
    change ((A - b⁻¹ * E.liftFun r) ^ ((k : ℝ)⁻¹)) ^ k = A - b⁻¹ * E.liftFun r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hpos r]),
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), Real.rpow_one]
lemma one_le_statAmp_eval (k : ℕ) (b A : ℝ) (E : SmoothPeriodicFun)
    (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x) (x : UnitCircle) :
    1 ≤ (statAmp k b A E hpos).eval x :=
  QuotientAddGroup.induction_on x fun r ↦ by
    rw [SmoothPeriodicFun.eval_coe]; exact Real.one_le_rpow (hpos r) (by positivity)

/-- Stationary increment `w_{q+1} = (P_{≤ μ^{1/2}} c_q) (P_{≤ ν} ρ_{q+1})`. -/
def statIncrement (k m N : ℕ) (hm : 1 ≤ m) (c : SmoothPeriodicFun) : SmoothPeriodicFun :=
  (lpProjSmooth (sMuSqrt N : ℝ) c.eval).mul
    (lpProjSmooth (sNu m N) (intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm N)
      (one_le_sMu N)).eval)

lemma statIncrement_def (k m N : ℕ) (hm : 1 ≤ m) (c : SmoothPeriodicFun) :
    statIncrement k m N hm c =
      (lpProjSmooth (sMuSqrt N : ℝ) c.eval).mul
        (lpProjSmooth (sNu m N) (intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm N)
          (one_le_sMu N)).eval) := by rfl

lemma statIncrement_eval (k m N : ℕ) (hm : 1 ≤ m) (c : SmoothPeriodicFun)
    (x : UnitCircle) :
    (statIncrement k m N hm c).eval x =
      lpProj (sMuSqrt N : ℝ) c.eval x *
        lpProj (sNu m N) (intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm N)
          (one_le_sMu N)).eval x := by
  simp [statIncrement, SmoothPeriodicFun.mul_eval, lpProjSmooth_eval]

lemma statIncrement_freq_support (k m N : ℕ) (hm : 1 ≤ m) (c : SmoothPeriodicFun)
    {ξ : ℤ} (hξ : realFourierCoeff (statIncrement k m N hm c).eval ξ ≠ 0) :
    (sMu N : ℝ) - 2 * (sMuSqrt N : ℝ) ≤ |(ξ : ℝ)| ∧
      |(ξ : ℝ)| ≤ 2 * (sNu m N + (sMuSqrt N : ℝ)) := by
  let ρ := intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm N) (one_le_sMu N)
  rw [statIncrement, show ((lpProjSmooth (sMuSqrt N : ℝ) c.eval).mul
      (lpProjSmooth (sNu m N) ρ.eval)).eval =
      fun x ↦ (lpProjSmooth (sMuSqrt N : ℝ) c.eval).eval x *
        (lpProjSmooth (sNu m N) ρ.eval).eval x from funext (SmoothPeriodicFun.mul_eval _ _),
    realFourierCoeff_mul, fourierConv_def] at hξ
  have hex : ∃ η : ℤ, realFourierCoeff (lpProj (sMuSqrt N : ℝ) c.eval) (ξ - η) *
      realFourierCoeff (lpProj (sNu m N) ρ.eval) η ≠ 0 := by
    by_contra h; push Not at h
    exact hξ (by simp_rw [lpProjSmooth_eval, h]; exact tsum_zero)
  obtain ⟨η, hη⟩ := hex
  rw [realFourierCoeff_lpProj, realFourierCoeff_lpProj] at hη
  have hc1 : lpCutoffMult (sMuSqrt N : ℝ) (ξ - η) ≠ 0 := fun h0 ↦ hη (by simp [h0])
  have hρ1 : lpCutoffMult (sNu m N) η ≠ 0 := fun h0 ↦ hη (by simp [h0])
  have hρ2 : realFourierCoeff ρ.eval η ≠ 0 := fun h0 ↦ hη (by simp [h0])
  have hdiff_le : |((ξ - η : ℤ) : ℝ)| ≤ 2 * (sMuSqrt N : ℝ) :=
    le_of_not_ge fun hge ↦ hc1 (lpCutoffMult_eq_zero (sMuSqrt_pos N) hge)
  have hη_le : |(η : ℝ)| ≤ 2 * sNu m N :=
    le_of_not_ge fun hge ↦ hρ1 (lpCutoffMult_eq_zero (sNu_pos m N) hge)
  have hη_ne : η ≠ 0 := fun h0 ↦ hρ2 (by
    rw [h0, realFourierCoeff_zero_freq, intermittentSlab_integral_zero, Complex.ofReal_zero])
  have hdvd : ((sMu N : ℤ) ∣ η) := by
    by_contra hndvd; exact hρ2 (realFourierCoeff_intermittentSlab_eq_zero_of_not_dvd k _ _ hndvd)
  have hη_ge : (sMu N : ℝ) ≤ |(η : ℝ)| := by
    rcases hdvd with ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hη_ne (by rw [hr, h0, mul_zero])
    rw [hr, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos (sMu_pos N)]
    exact le_mul_of_one_le_right (sMu_pos N).le (by exact_mod_cast Int.one_le_abs hr0)
  have hcast : ((ξ - η : ℤ) : ℝ) = (ξ : ℝ) - (η : ℝ) := by push_cast; rfl
  constructor
  · have htri := abs_add_le (ξ : ℝ) (-((ξ - η : ℤ) : ℝ))
    rw [show (ξ : ℝ) + -((ξ - η : ℤ) : ℝ) = (η : ℝ) by rw [hcast]; ring, abs_neg] at htri
    linarith
  · have htri := abs_add_le ((ξ - η : ℤ) : ℝ) (η : ℝ)
    rw [show ((ξ - η : ℤ) : ℝ) + (η : ℝ) = (ξ : ℝ) by rw [hcast]; ring] at htri
    linarith

lemma statIncrement_coeff_zero (k m : ℕ) (hm : 1 ≤ m) {N : ℕ} (hN : 2 ≤ N)
    (c : SmoothPeriodicFun) : realFourierCoeff (statIncrement k m N hm c).eval 0 = 0 := by
  by_contra hne
  have hlow := (statIncrement_freq_support k m N hm c hne).1
  simp only [Int.cast_zero, abs_zero] at hlow
  have hlt : 2 * (sMuSqrt N : ℝ) < (sMu N : ℝ) := by
    rw [sMuSqrt, sMu, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ']
    exact pow_lt_pow_right₀ one_lt_two (by omega)
  linarith

lemma statIncrement_eLpNorm_le (k : ℕ) :
    ∃ C > 0, ∀ {m N : ℕ} (hm : 1 ≤ m) (c : SmoothPeriodicFun) {Mc : ℝ}, 0 ≤ Mc →
      (∀ x, |c.eval x| ≤ Mc) → ∀ {p : ℝ≥0∞}, 1 ≤ p →
      eLpNorm (statIncrement k m N hm c).eval p circleMeasure ≤
        ENNReal.ofReal (C * Mc *
          sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / p.toReal))) := by
  have hK : 0 < lpKernelBound := lpKernelBound_pos
  obtain ⟨C₀, hC₀, hslab⟩ := intermittentSlab_eLpNorm_le k
  refine ⟨lpKernelBound ^ 2 * C₀, by positivity, fun {m N} hm c Mc hMc hc {p} hp ↦ ?_⟩
  let ρ := intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm N) (one_le_sMu N)
  have hpt : ∀ x : UnitCircle, ‖(statIncrement k m N hm c).eval x‖ₑ ≤
      ‖((lpKernelBound * Mc) • lpProj (sNu m N) ρ.eval) x‖ₑ := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [statIncrement_eval, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul,
      abs_of_nonneg (mul_nonneg hK.le hMc)]
    exact mul_le_mul_of_nonneg_right
      (lpProj_sup_le (sMuSqrt_pos N) (sp_integrable c) hMc hc x) (abs_nonneg _)
  have h1 : eLpNorm (statIncrement k m N hm c).eval p circleMeasure ≤
      ENNReal.ofReal (lpKernelBound * Mc) * eLpNorm (lpProj (sNu m N) ρ.eval) p circleMeasure := by
    refine (eLpNorm_mono_eNorm (statIncrement k m N hm c).continuous_eval.aestronglyMeasurable
      hpt).trans_eq ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg hK.le hMc)]
  have h2 := lpProj_eLpNorm_le_bound (sNu_pos m N) hp ρ.continuous_eval.aestronglyMeasurable
  have h3 := hslab (sMu_le_sLam hm N) (one_le_sMu N) hp
  rw [sLam_div_sMu m N, ← Real.rpow_mul (sLam_pos m N).le] at h3
  have hmul1 : 0 ≤ lpKernelBound * Mc := mul_nonneg hK.le hMc
  refine (h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hmul1, ← ENNReal.ofReal_mul (mul_nonneg hmul1 hK.le)]
  congr 1; ring

private lemma eLpNorm_nat_toReal_eq (f : SmoothPeriodicFun) {n : ℕ} (hn : 1 ≤ n) :
    (eLpNorm f.eval (n : ℝ≥0∞) circleMeasure).toReal =
      (∫ x : UnitCircle, |f.eval x| ^ (n : ℝ) ∂circleMeasure) ^ ((n : ℝ)⁻¹) := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hint : Integrable (fun x : UnitCircle ↦ |f.eval x| ^ (n : ℝ)) circleMeasure :=
    cont_int (f.continuous_eval.abs.rpow_const fun _ ↦ Or.inr (by positivity))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hn0 (ENNReal.natCast_ne_top n)
    f.continuous_eval.aestronglyMeasurable, ENNReal.toReal_natCast,
    show (∫⁻ x : UnitCircle, ‖f.eval x‖ₑ ^ (n : ℝ) ∂circleMeasure) =
      ENNReal.ofReal (∫ x : UnitCircle, |f.eval x| ^ (n : ℝ) ∂circleMeasure) by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
      exact lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)],
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity), one_div]

lemma statIncrement_dotSobolevNorm_le (k : ℕ) :
    ∃ C > 0, ∀ {m N : ℕ} (hm : 1 ≤ m) (c : SmoothPeriodicFun) {Mc : ℝ}, 0 ≤ Mc →
      (∀ x, |c.eval x| ≤ Mc) → ∀ {α : ℝ}, 0 ≤ α →
      dotSobolevNorm α (realFourierCoeff (statIncrement k m N hm c).eval) ≤
        C * Mc * (4 : ℝ) ^ α *
          sLam m N ^ ((1 + sDelta m) * α + (1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / 2)) := by
  obtain ⟨C, hC, hLp⟩ := statIncrement_eLpNorm_le k
  refine ⟨C, hC, fun {m N} hm c Mc hMc hc {α} hα ↦ ?_⟩
  let w := statIncrement k m N hm c
  have hR : ∀ ξ : ℤ, realFourierCoeff w.eval ξ ≠ 0 → |(ξ : ℝ)| ≤ 4 * sNu m N := fun ξ hξ ↦ by
    have hsup := (statIncrement_freq_support k m N hm c hξ).2
    have hms : (sMuSqrt N : ℝ) ≤ (sMu N : ℝ) := by
      rw [sMuSqrt, sMu]; exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    have hmn : (sMu N : ℝ) ≤ sNu m N := by
      rw [sNu]; exact le_mul_of_one_le_left (sMu_pos N).le (one_le_sLam m N)
    linarith
  have hsum2 : Summable fun ξ : ℤ ↦ ‖realFourierCoeff w.eval ξ‖ ^ 2 := by
    have hW := summable_norm_coeff w
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun ξ ↦ ?_)
      (hW.mul_left (wienerNorm 0 (realFourierCoeff w.eval)))
    rw [sq]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [wienerNorm_zero_eq]; exact hW.le_tsum ξ (fun _ _ ↦ norm_nonneg _)
  have hpars : ∑' ξ : ℤ, ‖realFourierCoeff w.eval ξ‖ ^ 2 =
      ∫ x : UnitCircle, w.eval x * w.eval x ∂circleMeasure := by
    rw [integral_mul_eq_fourierPairing w w, fourierPairing_def]
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hmap := Complex.ofRealCLM.map_tsum hsum2
    simp only [Complex.ofRealCLM_apply] at hmap
    rw [← hmap, Complex.ofReal_re]
  have hpt : ∀ ξ : ℤ, (if ξ = 0 then (0 : ℝ) else
      |(ξ : ℝ)| ^ (2 * α) * ‖realFourierCoeff w.eval ξ‖ ^ 2) ≤
      (4 * sNu m N) ^ (2 * α) * ‖realFourierCoeff w.eval ξ‖ ^ 2 := fun ξ ↦ by
    by_cases h0 : realFourierCoeff w.eval ξ = 0
    · simp [h0]
    · split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (by linarith [sNu_pos m N]) _) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hR ξ h0) (by linarith)) (sq_nonneg _)
  have hsq : dotSobolevNormSq α (realFourierCoeff w.eval) ≤
      (4 * sNu m N) ^ (2 * α) * ∫ x : UnitCircle, w.eval x * w.eval x ∂circleMeasure := by
    rw [dotSobolevNormSq_def, ← hpars, ← tsum_mul_left]
    exact (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hpt
      (hsum2.mul_left _)).tsum_le_tsum hpt (hsum2.mul_left _)
  have hL2_sq : ∫ x : UnitCircle, w.eval x * w.eval x ∂circleMeasure =
      ((eLpNorm w.eval 2 circleMeasure).toReal) ^ 2 := by
    have heq : (eLpNorm w.eval 2 circleMeasure).toReal =
        (∫ x : UnitCircle, |w.eval x| ^ (2 : ℝ) ∂circleMeasure) ^ ((2 : ℝ)⁻¹) := by
      simpa using eLpNorm_nat_toReal_eq w (n := 2) (by omega)
    rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq])
  have hL2_le : (eLpNorm w.eval 2 circleMeasure).toReal ≤
      C * Mc * sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / 2)) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hLp (m := m) (N := N) hm c hMc hc (p := 2) (by norm_num))
    rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le hMc)
      (Real.rpow_nonneg (sLam_pos m N).le _)), ENNReal.toReal_ofNat] at h1
  have h4nu : 0 < 4 * sNu m N := by linarith [sNu_pos m N]
  rw [hL2_sq] at hsq; rw [dotSobolevNorm_def]
  calc Real.sqrt (dotSobolevNormSq α (realFourierCoeff w.eval))
      ≤ Real.sqrt ((4 * sNu m N) ^ (2 * α) * (eLpNorm w.eval 2 circleMeasure).toReal ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = (4 * sNu m N) ^ α * (eLpNorm w.eval 2 circleMeasure).toReal := by
        rw [Real.sqrt_mul (Real.rpow_nonneg h4nu.le _), Real.sqrt_sq ENNReal.toReal_nonneg,
          show (2 * α : ℝ) = α + α by ring, Real.rpow_add h4nu, ← sq,
          Real.sqrt_sq (Real.rpow_nonneg h4nu.le _)]
    _ ≤ (4 * sNu m N) ^ α *
          (C * Mc * sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / 2))) :=
        mul_le_mul_of_nonneg_left hL2_le (Real.rpow_nonneg h4nu.le _)
    _ = C * Mc * (4 : ℝ) ^ α *
          sLam m N ^ ((1 + sDelta m) * α + (1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / 2)) := by
        rw [Real.mul_rpow (by norm_num) (sNu_pos m N).le, ← sLam_rpow_one_add_sDelta m N,
          ← Real.rpow_mul (sLam_pos m N).le, Real.rpow_add (sLam_pos m N)]; ring

private lemma lpProjHigh_sp_sup_decay (f : SmoothPeriodicFun) (M : ℕ) :
    ∃ C ≥ 0, ∀ Λ ≥ (1 : ℝ), ∀ x : UnitCircle, |lpProjHigh Λ f.eval x| ≤ C * Λ ^ (-(M : ℝ)) := by
  let u : SmoothSpacetimeFun := ⟨fun _ x ↦ f.liftFun x, f.smooth.comp contDiff_snd,
    fun _ x ↦ f.periodic x⟩
  obtain ⟨C, hC, hb⟩ := lpProjHighSpacetime_sup_decay u M
  refine ⟨C, hC, fun Λ hΛ x ↦ ?_⟩
  have hev : u.eval 0 = f.eval := by
    ext y; induction y using QuotientAddGroup.induction_on with
    | H r => rw [SmoothSpacetimeFun.eval_coe, SmoothPeriodicFun.eval_coe]
  simpa [lpProjHighSpacetime_eval, hev] using hb Λ hΛ 0 (left_mem_Icc.2 zero_le_one) x

private lemma lpProjHigh_slab_wiener_zero_le (k M : ℕ) :
    ∃ C > 0, ∀ {m N : ℕ} (hm : 1 ≤ m), 1 ≤ N →
      wienerNorm 0 (realFourierCoeff (spSub
        (intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm N) (one_le_sMu N))
        (lpProjSmooth (sNu m N) (intermittentSlab k (sLam m N) (sMu N)
          (sMu_le_sLam hm N) (one_le_sMu N)).eval)).eval) ≤
        C * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (sMu N : ℝ) ^ (-(M : ℝ)) := by
  obtain ⟨C, hC, htail⟩ := intermittentSlab_highFreq_tsum_le k M
  refine ⟨C, hC, fun {m N} hm hN ↦ ?_⟩
  let ρ := intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm N) (one_le_sMu N)
  have hcoeff : ∀ ξ : ℤ, realFourierCoeff (spSub ρ (lpProjSmooth (sNu m N) ρ.eval)).eval ξ =
      ((1 - lpCutoffMult (sNu m N) ξ : ℝ) : ℂ) * realFourierCoeff ρ.eval ξ := fun ξ ↦ by
    rw [realFourierCoeff_spSub, lpProjSmooth_eval, realFourierCoeff_lpProj]; push_cast; ring
  have hle : ∀ ξ : ℤ, ‖realFourierCoeff (spSub ρ (lpProjSmooth (sNu m N) ρ.eval)).eval ξ‖ ≤
      if sLam m N * (sMu N : ℝ) ≤ |(ξ : ℝ)| then ‖realFourierCoeff ρ.eval ξ‖ else 0 := fun ξ ↦ by
    rw [hcoeff ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hge
    · have hm1 : |1 - lpCutoffMult (sNu m N) ξ| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 (lpCutoffMult_le_one _ _))]
        linarith [lpCutoffMult_nonneg (sNu m N) ξ]
      exact (mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)).trans_eq (one_mul _)
    · push Not at hge
      rw [lpCutoffMult_eq_one_of_le (sNu_pos m N) (by rw [sNu]; exact hge.le), sub_self, abs_zero,
        zero_mul]
  have hsum_rhs : Summable fun ξ : ℤ ↦
      if sLam m N * (sMu N : ℝ) ≤ |(ξ : ℝ)| then ‖realFourierCoeff ρ.eval ξ‖ else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun ξ ↦ by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
      (summable_norm_coeff ρ)
  rw [wienerNorm_zero_eq]
  exact ((summable_norm_coeff (spSub ρ (lpProjSmooth (sNu m N) ρ.eval))).tsum_le_tsum hle
    hsum_rhs).trans (htail (sMu_le_sLam hm N) (two_le_sLam m hN) (one_le_sMu N))

/-! ### 3. $L^k$ Lower Bound and Stationary Error Estimates ($E_D, E_N, E_O$) -/

private lemma eLpNorm_le_of_sup_bound {f : UnitCircle → ℝ} (hf : Continuous f) {p : ℝ≥0∞}
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) :
    (eLpNorm f p circleMeasure).toReal ≤ M := by
  have hle : eLpNorm f p circleMeasure ≤ ENNReal.ofReal M :=
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top hf.aestronglyMeasurable).trans <| by
      simpa using eLpNorm_le_of_ae_bound (p := ⊤) hf.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hfM x)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)

lemma eLpNorm_toReal_add_le {f g : UnitCircle → ℝ} (hf : Continuous f) (hg : Continuous g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm (fun x ↦ f x + g x) p circleMeasure).toReal ≤
      (eLpNorm f p circleMeasure).toReal + (eLpNorm g p circleMeasure).toReal := by
  have hfm : MemLp f p circleMeasure := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hgm : MemLp g p circleMeasure := hg.memLp_of_hasCompactSupport (.of_compactSpace _)
  have htri : eLpNorm (f + g) p circleMeasure ≤
      eLpNorm f p circleMeasure + eLpNorm g p circleMeasure := eLpNorm_add_le hp
  have hadd := ENNReal.toReal_add hfm.eLpNorm_lt_top.ne hgm.eLpNorm_lt_top.ne
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfm.eLpNorm_lt_top.ne, hgm.eLpNorm_lt_top.ne⟩)
    htri).trans_eq hadd

lemma statIncrement_Lk_lower {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) {b A : ℝ}
    {E : SmoothPeriodicFun} (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x) :
    ∀ᶠ N in atTop, (1 / 2 : ℝ) ≤
      (eLpNorm (statIncrement k m N (by omega) (statAmp k b A E hpos)).eval
        (k : ℝ≥0∞) circleMeasure).toReal := by
  have hm1 : 1 ≤ m := by omega
  let c := statAmp k b A E hpos
  have hk1 : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ k)
  let Mc : ℝ := wienerNorm 0 (realFourierCoeff c.eval) + 1
  have hMc : 0 < Mc := by linarith [wienerNorm_nonneg 0 (realFourierCoeff c.eval)]
  have hcM : ∀ x, |c.eval x| ≤ Mc := fun x ↦ (abs_eval_le_wienerNorm_zero c x).trans (by linarith)
  obtain ⟨Cρ, hCρ, hρ_lp⟩ := intermittentSlab_eLpNorm_le k
  obtain ⟨Cc, hCc, hc_dec⟩ := lpProjHigh_sp_sup_decay c 2
  let M : ℕ := 2 ^ m + 2
  obtain ⟨Ch, hCh, hρ_dec⟩ := lpProjHigh_slab_wiener_zero_le k M
  have hK : 0 < lpKernelBound := lpKernelBound_pos
  have h1 : ∀ᶠ N in atTop, Cc * (lpKernelBound * Cρ) * (sMuSqrt N : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 4 :=
    rpow_neg_eventually_le (by positivity) (by norm_num) (by norm_num) tendsto_sMuSqrt
  have hθ : (1 - sDelta m) * (1 / (k : ℝ)) - (M : ℝ) * sDelta m < 0 := by
    have hMδ : (1 : ℝ) < (M : ℝ) * sDelta m := by
      rw [sDelta, zpow_neg, zpow_natCast, show (M : ℝ) = (2 : ℝ) ^ m + 2 by simp [M]]
      rw [← div_eq_mul_inv, one_lt_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]; linarith
    have hk_le : (1 : ℝ) / (k : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)
    have hk_nn : 0 ≤ (1 : ℝ) / (k : ℝ) := by positivity
    nlinarith [sDelta_pos m, sDelta_le_quarter hm]
  have h2 : ∀ᶠ N in atTop,
      (Mc * Ch) * sLam m N ^ ((1 - sDelta m) * (1 / (k : ℝ)) - (M : ℝ) * sDelta m) ≤ 1 / 4 :=
    rpow_neg_eventually_le (by positivity) hθ (by norm_num) (tendsto_sLam m)
  filter_upwards [eventually_ge_atTop 1, h1, h2] with N hN1 h1N h2N
  let ρ := intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm1 N) (one_le_sMu N)
  let w := statIncrement k m N hm1 c
  have hρ_one : (1 : ℝ) ≤ (eLpNorm (c.mul ρ).eval (k : ℝ≥0∞) circleMeasure).toReal := by
    have hint_k : Integrable (fun x : UnitCircle ↦ |(c.mul ρ).eval x| ^ (k : ℝ)) circleMeasure :=
      cont_int ((c.mul ρ).continuous_eval.abs.rpow_const fun _ ↦ Or.inr (by positivity))
    have h1_le : (1 : ℝ) ≤ ∫ x : UnitCircle, |(c.mul ρ).eval x| ^ (k : ℝ) ∂circleMeasure := by
      have hρk := intermittentSlab_pow_integral_one hk (sMu_le_sLam hm1 N) (one_le_sMu N)
      have hle_pt : ∀ x : UnitCircle, (ρ.eval x) ^ k ≤ |(c.mul ρ).eval x| ^ (k : ℝ) := fun x ↦ by
        rw [Real.rpow_natCast, SmoothPeriodicFun.mul_eval, abs_mul, mul_pow]
        have hc1 : (1 : ℝ) ≤ |c.eval x| ^ k := one_le_pow₀
          ((one_le_statAmp_eval k b A E hpos x).trans (le_abs_self _))
        exact (le_abs_self _).trans (by
          rw [abs_pow]; exact le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) k) hc1)
      calc (1 : ℝ) = ∫ x : UnitCircle, (ρ.eval x) ^ k ∂circleMeasure := hρk.symm
        _ ≤ ∫ x : UnitCircle, |(c.mul ρ).eval x| ^ (k : ℝ) ∂circleMeasure :=
            integral_mono (cont_int (ρ.continuous_eval.pow k)) hint_k hle_pt
    rw [eLpNorm_nat_toReal_eq (c.mul ρ) (by omega)]
    exact Real.one_le_rpow h1_le (by positivity)
  let r1 : UnitCircle → ℝ := fun x ↦ lpProjHigh (sMuSqrt N : ℝ) c.eval x * lpProj (sNu m N) ρ.eval x
  let r2 : UnitCircle → ℝ := fun x ↦ c.eval x * (spSub ρ (lpProjSmooth (sNu m N) ρ.eval)).eval x
  have hdecomp : (c.mul ρ).eval = fun x ↦ w.eval x + (r1 x + r2 x) := funext fun x ↦ by
    dsimp [r1, r2, w]; rw [SmoothPeriodicFun.mul_eval, statIncrement_eval, lpProjHigh_def,
      spSub_eval, lpProjSmooth_eval]; ring
  have hr1_cont : Continuous r1 := by
    have heq : r1 = fun x ↦ (c.eval x - lpProj (sMuSqrt N : ℝ) c.eval x) *
        lpProj (sNu m N) ρ.eval x := funext fun x ↦ by dsimp [r1]; rw [lpProjHigh_def]
    rw [heq]; exact (c.continuous_eval.sub (continuous_lpProj _ _)).mul (continuous_lpProj _ _)
  have hr2_cont : Continuous r2 :=
    c.continuous_eval.mul (spSub ρ (lpProjSmooth (sNu m N) ρ.eval)).continuous_eval
  have hr1_le : (eLpNorm r1 (k : ℝ≥0∞) circleMeasure).toReal ≤ 1 / 4 := by
    have hsup1 : ∀ x : UnitCircle, |lpProjHigh (sMuSqrt N : ℝ) c.eval x| ≤
        Cc * (sMuSqrt N : ℝ) ^ (-(2 : ℝ)) :=
      hc_dec (sMuSqrt N : ℝ) (by exact_mod_cast (show 1 ≤ sMuSqrt N from Nat.one_le_two_pow))
    have hcoeff_nn : 0 ≤ Cc * (sMuSqrt N : ℝ) ^ (-(2 : ℝ)) :=
      mul_nonneg hCc (Real.rpow_nonneg (sMuSqrt_pos N).le _)
    have hpt1 : ∀ x : UnitCircle, ‖r1 x‖ₑ ≤
        ‖((Cc * (sMuSqrt N : ℝ) ^ (-(2 : ℝ))) • lpProj (sNu m N) ρ.eval) x‖ₑ := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hcoeff_nn]
      exact mul_le_mul_of_nonneg_right (hsup1 x) (abs_nonneg _)
    have he1 : eLpNorm r1 (k : ℝ≥0∞) circleMeasure ≤
        ENNReal.ofReal (Cc * (sMuSqrt N : ℝ) ^ (-(2 : ℝ))) *
          eLpNorm (lpProj (sNu m N) ρ.eval) (k : ℝ≥0∞) circleMeasure := by
      refine (eLpNorm_mono_eNorm hr1_cont.aestronglyMeasurable hpt1).trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hcoeff_nn]
    have he2 := lpProj_eLpNorm_le_bound (sNu_pos m N) hk1 ρ.continuous_eval.aestronglyMeasurable
    have he3 := hρ_lp (sMu_le_sLam hm1 N) (one_le_sMu N) hk1
    rw [ENNReal.toReal_natCast, sub_self, Real.rpow_zero, mul_one] at he3
    have hcomb : eLpNorm r1 (k : ℝ≥0∞) circleMeasure ≤
        ENNReal.ofReal (Cc * (lpKernelBound * Cρ) * (sMuSqrt N : ℝ) ^ (-(2 : ℝ))) := by
      refine (he1.trans (mul_le_mul_right (he2.trans (mul_le_mul_right he3 _)) _)).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hcoeff_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hcoeff_nn hK.le)]
      congr 1; ring
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb).trans_eq
      (ENNReal.toReal_ofReal (by positivity))).trans h1N
  have hr2_le : (eLpNorm r2 (k : ℝ≥0∞) circleMeasure).toReal ≤ 1 / 4 := by
    have hMnn : 0 ≤ Mc * Ch * sLam m N ^ ((1 - sDelta m) * (1 / (k : ℝ)) - (M : ℝ) * sDelta m) :=
      mul_nonneg (mul_nonneg hMc.le hCh.le) (Real.rpow_nonneg (sLam_pos m N).le _)
    refine (eLpNorm_le_of_sup_bound hr2_cont hMnn fun x ↦ ?_).trans h2N
    rw [abs_mul]
    have htail := (abs_eval_le_wienerNorm_zero _ x).trans (hρ_dec (m := m) hm1 hN1)
    have hrpow : (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (sMu N : ℝ) ^ (-(M : ℝ)) =
        sLam m N ^ ((1 - sDelta m) * (1 / (k : ℝ)) - (M : ℝ) * sDelta m) := by
      rw [sLam_div_sMu m N, ← Real.rpow_mul (sLam_pos m N).le, ← sLam_rpow_sDelta m N,
        ← Real.rpow_mul (sLam_pos m N).le, ← Real.rpow_add (sLam_pos m N)]
      congr 1; ring
    rw [mul_assoc, hrpow] at htail
    exact (mul_le_mul (hcM x) htail (abs_nonneg _) hMc.le).trans_eq (by ring)
  have htri1 := eLpNorm_toReal_add_le w.continuous_eval (hr1_cont.add hr2_cont) hk1
  have htri2 := eLpNorm_toReal_add_le hr1_cont hr2_cont hk1
  change (eLpNorm (fun x ↦ w.eval x + (r1 x + r2 x)) (k : ℝ≥0∞) circleMeasure).toReal ≤
    (eLpNorm w.eval (k : ℝ≥0∞) circleMeasure).toReal +
      (eLpNorm (fun x ↦ r1 x + r2 x) (k : ℝ≥0∞) circleMeasure).toReal at htri1
  rw [← hdecomp] at htri1; linarith

lemma statDispErr_dotWiener_eventually_le {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (a : ℝ)
    (c : SmoothPeriodicFun) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, dotWienerNorm (-4)
      (realFourierCoeff (statDispErr a (statIncrement k m N (by omega) c)).eval) ≤ η := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨C₁, hC₁, hLp⟩ := statIncrement_eLpNorm_le k
  let Mc : ℝ := wienerNorm 0 (realFourierCoeff c.eval) + 1
  have hMc : 0 ≤ Mc := by linarith [wienerNorm_nonneg 0 (realFourierCoeff c.eval)]
  have hcM : ∀ x, |c.eval x| ≤ Mc := fun x ↦ (abs_eval_le_wienerNorm_zero c x).trans (by linarith)
  have hsum2 := summable_abs_int_rpow_neg (by norm_num : (1 : ℝ) < 2)
  let S2 : ℝ := ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-2 : ℝ)
  have hS2 : 0 ≤ S2 := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hθ : (1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [sDelta_le_quarter hm])
      (sub_neg.2 ((div_lt_one (Nat.cast_pos.2 (by omega : 0 < k))).2
        (by exact_mod_cast (by omega : 1 < k))))
  have hev := rpow_neg_eventually_le (B := |a| * (2 * Real.pi) ^ 2 * S2 * (C₁ * Mc))
    (by positivity) hθ hη (tendsto_sLam m)
  filter_upwards [hev] with N hN
  let w := statIncrement k m N hm1 c
  have hL1 : ∫ x : UnitCircle, |w.eval x| ∂circleMeasure ≤
      C₁ * Mc * sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1)) := by
    have h1 := hLp (m := m) (N := N) hm1 c hMc hcM (p := 1) le_rfl
    have hint := sp_integrable w
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint, ENNReal.toReal_one, div_one] at h1
    simpa only [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hC₁.le hMc) (Real.rpow_nonneg (sLam_pos m N).le _))).1 h1
  have hcoeff : ∀ ξ : ℤ, realFourierCoeff (statDispErr a w).eval ξ =
      (a : ℂ) * ((2 * Real.pi * I * (ξ : ℂ)) ^ 2 * realFourierCoeff w.eval ξ) := fun ξ ↦ by
    rw [statDispErr, realFourierCoeff_spSmul, w.realFourierCoeff_derivN 2 ξ]
  rw [dotWienerNorm_def]
  have hle : ∀ ξ : ℤ, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-4 : ℝ) *
      ‖realFourierCoeff (statDispErr a w).eval ξ‖) ≤
      (|a| * (2 * Real.pi) ^ 2 * (C₁ * Mc *
        sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1)))) *
        (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-2 : ℝ)) := fun ξ ↦ by
    split_ifs with hξ
    · simp
    · rw [hcoeff ξ, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        show ‖2 * (Real.pi : ℂ) * I * (ξ : ℂ)‖ = 2 * Real.pi * |(ξ : ℝ)| by
          simp [abs_of_pos Real.pi_pos], mul_pow]
      have hξpos : (0 : ℝ) < |(ξ : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hξ)
      have hpow : |(ξ : ℝ)| ^ (-4 : ℝ) * |(ξ : ℝ)| ^ (2 : ℕ) = |(ξ : ℝ)| ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hξpos]; norm_num
      calc |(ξ : ℝ)| ^ (-4 : ℝ) * (|a| * ((2 * Real.pi) ^ 2 * |(ξ : ℝ)| ^ 2 *
              ‖realFourierCoeff w.eval ξ‖))
          = |a| * (2 * Real.pi) ^ 2 * ‖realFourierCoeff w.eval ξ‖ * |(ξ : ℝ)| ^ (-2 : ℝ) := by
            linear_combination |a| * (2 * Real.pi) ^ 2 * ‖realFourierCoeff w.eval ξ‖ * hpow
        _ ≤ |a| * (2 * Real.pi) ^ 2 * (C₁ * Mc *
              sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1))) * |(ξ : ℝ)| ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((norm_realFourierCoeff_le w.eval ξ).trans hL1) (by positivity)) (by positivity)
  have hsum_l := (memDotWiener_def _ _).1 ((statDispErr a w).memDotWiener (-4))
  exact (hsum_l.tsum_le_tsum hle (hsum2.mul_left _)).trans
    (by rw [tsum_mul_left]; dsimp [S2] at hN; linarith)

lemma statNashErr_dotWiener_eventually_le {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (b : ℝ)
    (u c : SmoothPeriodicFun) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, dotWienerNorm (-4)
      (realFourierCoeff (statNashErr k b u (statIncrement k m N (by omega) c)).eval) ≤ η := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨C₁, hC₁, hLp⟩ := statIncrement_eLpNorm_le k
  let Mc : ℝ := wienerNorm 0 (realFourierCoeff c.eval) + 1
  have hMc : 0 ≤ Mc := by linarith [wienerNorm_nonneg 0 (realFourierCoeff c.eval)]
  have hcM : ∀ x, |c.eval x| ≤ Mc := fun x ↦ (abs_eval_le_wienerNorm_zero c x).trans (by linarith)
  let Mu : ℝ := wienerNorm 0 (realFourierCoeff u.eval) + 1
  have hMu : 0 < Mu := by linarith [wienerNorm_nonneg 0 (realFourierCoeff u.eval)]
  have huM : ∀ x, |u.eval x| ≤ Mu := fun x ↦ (abs_eval_le_wienerNorm_zero u x).trans (by linarith)
  let S4 : ℝ := ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-4 : ℝ)
  have hS4 : 0 ≤ S4 := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hterm_ev : ∀ n ∈ Finset.Ioo 0 k, ∀ᶠ N in atTop,
      |b| * (Nat.choose k n : ℝ) * dotWienerNorm (-4) (realFourierCoeff
        ((spPow (statIncrement k m N hm1 c) n).mul (spPow u (k - n))).eval) ≤ η / (k : ℝ) := by
    intro n hn; rw [Finset.mem_Ioo] at hn
    have hθ : (1 - sDelta m) * ((n : ℝ) / (k : ℝ) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [sDelta_le_quarter hm])
        (sub_neg.2 ((div_lt_one (Nat.cast_pos.2 (by omega : 0 < k))).2 (by exact_mod_cast hn.2)))
    have hB : 0 ≤ |b| * (Nat.choose k n : ℝ) * S4 * Mu ^ (k - n) * (C₁ * Mc) ^ n := by positivity
    filter_upwards [rpow_neg_eventually_le hB hθ (div_pos hη (Nat.cast_pos.2 (by omega : 0 < k)))
      (tendsto_sLam m)] with N hN
    let w := statIncrement k m N hm1 c
    have hn1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn.1
    have hwn := hLp (m := m) (N := N) hm1 c hMc hcM (p := (n : ℝ≥0∞)) hn1
    have hw_int : ∫ x : UnitCircle, |w.eval x| ^ n ∂circleMeasure ≤
        (C₁ * Mc) ^ n * sLam m N ^ ((1 - sDelta m) * ((n : ℝ) / (k : ℝ) - 1)) := by
      have hle_toReal : (eLpNorm w.eval (n : ℝ≥0∞) circleMeasure).toReal ≤
          C₁ * Mc * sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / (n : ℝ))) := by
        have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hwn
        rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC₁.le hMc)
          (Real.rpow_nonneg (sLam_pos m N).le _)), ENNReal.toReal_natCast] at h'
      rw [eLpNorm_nat_toReal_eq w hn.1] at hle_toReal
      have hpow_le := pow_le_pow_left₀ (by positivity) hle_toReal n
      have hlhs_pow : ((∫ x : UnitCircle, |w.eval x| ^ (n : ℝ) ∂circleMeasure) ^ ((n : ℝ)⁻¹)) ^ n =
          ∫ x : UnitCircle, |w.eval x| ^ n ∂circleMeasure := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), Real.rpow_one]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ Real.rpow_natCast _ n)
      rw [hlhs_pow, mul_pow, ← Real.rpow_natCast (sLam m N ^ _), ← Real.rpow_mul (sLam_pos m N).le,
        show (1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / (n : ℝ)) * (n : ℝ) =
          (1 - sDelta m) * ((n : ℝ) / (k : ℝ) - 1) by
            field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)]] at hpow_le
      exact hpow_le
    have hcoeff_le : ∀ ξ ≠ 0,
        ‖realFourierCoeff ((spPow w n).mul (spPow u (k - n))).eval ξ‖ ≤ Mu ^ (k - n) *
          ((C₁ * Mc) ^ n * sLam m N ^ ((1 - sDelta m) * ((n : ℝ) / (k : ℝ) - 1))) := fun ξ _ ↦ by
      refine (norm_realFourierCoeff_le _ ξ).trans ?_
      calc ∫ x : UnitCircle, |((spPow w n).mul (spPow u (k - n))).eval x| ∂circleMeasure
          ≤ ∫ x : UnitCircle, Mu ^ (k - n) * |w.eval x| ^ n ∂circleMeasure := by
            refine integral_mono (cont_int ((spPow w n).mul (spPow u (k - n))).continuous_eval.abs)
              (cont_int (continuous_const.mul (w.continuous_eval.abs.pow n))) fun x ↦ ?_
            rw [SmoothPeriodicFun.mul_eval, spPow_eval, spPow_eval,
              abs_mul, abs_pow, abs_pow, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (huM x) _) (by positivity)
        _ = Mu ^ (k - n) * ∫ x : UnitCircle, |w.eval x| ^ n ∂circleMeasure := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hw_int (by positivity)
    have hdw := dotWienerNorm_le_const_mul_sup (by norm_num : (1 : ℝ) < 4) hcoeff_le
    calc |b| * (Nat.choose k n : ℝ) * dotWienerNorm (-4) _
        ≤ |b| * (Nat.choose k n : ℝ) * (S4 * (Mu ^ (k - n) * ((C₁ * Mc) ^ n *
            sLam m N ^ ((1 - sDelta m) * ((n : ℝ) / (k : ℝ) - 1))))) :=
          mul_le_mul_of_nonneg_left hdw (by positivity)
      _ = |b| * (Nat.choose k n : ℝ) * S4 * Mu ^ (k - n) * (C₁ * Mc) ^ n *
            sLam m N ^ ((1 - sDelta m) * ((n : ℝ) / (k : ℝ) - 1)) := by ring
      _ ≤ η / (k : ℝ) := hN
  have hall : ∀ᶠ N in atTop, ∀ n ∈ Finset.Ioo 0 k,
      |b| * (Nat.choose k n : ℝ) * dotWienerNorm (-4) (realFourierCoeff
        ((spPow (statIncrement k m N hm1 c) n).mul (spPow u (k - n))).eval) ≤ η / (k : ℝ) :=
    Filter.eventually_all_finset (Finset.Ioo 0 k) |>.2 hterm_ev
  filter_upwards [hall] with N hN
  let w := statIncrement k m N hm1 c
  rw [statNashErr, show realFourierCoeff (spSmul b _).eval =
      fun ξ ↦ (b : ℂ) * realFourierCoeff _ ξ from funext (realFourierCoeff_spSmul b _),
    dotWienerNorm_smul]
  have hsum_le := dotWienerNorm_spFinsetSum_le (Finset.Ioo 0 k) (-4)
    (fun n ↦ spSmul (Nat.choose k n : ℝ) ((spPow w n).mul (spPow u (k - n))))
  calc |b| * dotWienerNorm (-4) _
      ≤ |b| * ∑ n ∈ Finset.Ioo 0 k, dotWienerNorm (-4) (realFourierCoeff
          (spSmul (Nat.choose k n : ℝ) ((spPow w n).mul (spPow u (k - n)))).eval) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg b)
    _ = ∑ n ∈ Finset.Ioo 0 k, |b| * (Nat.choose k n : ℝ) * dotWienerNorm (-4)
          (realFourierCoeff ((spPow w n).mul (spPow u (k - n))).eval) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show realFourierCoeff (spSmul (Nat.choose k n : ℝ) _).eval =
          fun ξ ↦ ((Nat.choose k n : ℝ) : ℂ) * realFourierCoeff _ ξ from
            funext (realFourierCoeff_spSmul _ _), dotWienerNorm_smul,
          abs_of_nonneg (a := (Nat.choose k n : ℝ)) (Nat.cast_nonneg _)]; ring
    _ ≤ ∑ _n ∈ Finset.Ioo 0 k, (η / (k : ℝ)) := Finset.sum_le_sum hN
    _ ≤ η := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
        have hcard : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
        exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
          (mul_div_cancel₀ η hkpos.ne')

lemma statOscErr_dotWiener_eventually_le {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) {b A : ℝ}
    (hb : b ≠ 0) (E : SmoothPeriodicFun) (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, dotWienerNorm (-4)
      (realFourierCoeff (statOscErr k b E
        (statIncrement k m N (by omega) (statAmp k b A E hpos))).eval) ≤ η := by
  have hm1 : 1 ≤ m := by omega
  let c := statAmp k b A E hpos
  let f : SmoothPeriodicFun := spSub (spConst (b * A)) E
  have hbc : ∀ x : UnitCircle, b * (c.eval x) ^ k = f.eval x := fun x ↦ by
    rw [statAmp_eval_pow (by omega) b A E hpos x, spSub_eval, spConst_eval]; field_simp [hb]
  have hsum4 := summable_abs_int_rpow_neg (by norm_num : (1 : ℝ) < 4)
  let S4 : ℝ := ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-4 : ℝ)
  have hS4 : 0 ≤ S4 := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  let Iφk : ℝ := ∫ t : ℝ, |(slabProfile k t) ^ k|
  have hIφk : 0 ≤ Iφk := integral_nonneg fun _ ↦ abs_nonneg _
  have hT1_ev : ∀ᶠ N in atTop, (2 : ℝ) ^ ((4 : ℝ) / 2) * wienerNorm 4 (realFourierCoeff f.eval) *
      (Iφk * S4 * (sMu N : ℝ) ^ (-4 : ℝ)) ≤ η / 2 := by
    simpa [mul_assoc] using rpow_neg_eventually_le
      (B := (2 : ℝ) ^ ((4 : ℝ) / 2) * wienerNorm 4 (realFourierCoeff f.eval) * (Iφk * S4))
      (mul_nonneg (mul_nonneg (by positivity) (wienerNorm_nonneg 4 _)) (mul_nonneg hIφk hS4))
      (by norm_num : (-4 : ℝ) < 0) (half_pos hη) tendsto_sMu
  let Wc : ℝ := wienerNorm 0 (realFourierCoeff c.eval) + 1
  have hWc : 0 < Wc := by linarith [wienerNorm_nonneg 0 (realFourierCoeff c.eval)]
  obtain ⟨Cρ, hCρ, hρ_abs⟩ := intermittentSlab_abs_le k
  let M₁ : ℕ := 2 ^ (m + 2); let M₂ : ℕ := 2 ^ (m + 1)
  obtain ⟨Cc, hCc, hc_dec⟩ := lpProjHigh_sp_sup_decay c M₁
  obtain ⟨Ch, hCh, hρ_dec⟩ := lpProjHigh_slab_wiener_zero_le k M₂
  have hK : 0 < lpKernelBound := lpKernelBound_pos
  have hθ₁ : 1 - sDelta m - (M₁ : ℝ) * (sDelta m / 2) < 0 := by
    have hM1 : (M₁ : ℝ) * (sDelta m / 2) = 2 := by
      rw [sDelta, zpow_neg, zpow_natCast]; simp only [M₁, Nat.cast_pow, Nat.cast_ofNat]
      rw [show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ]
      field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
    linarith [sDelta_pos m]
  have hθ₂ : 1 - sDelta m - (M₂ : ℝ) * sDelta m < 0 := by
    have hM2 : (M₂ : ℝ) * sDelta m = 2 := by
      rw [sDelta, zpow_neg, zpow_natCast]; simp only [M₂]; push_cast; rw [pow_succ]
      field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
    linarith [sDelta_pos m]
  let K0 : ℝ := (lpKernelBound ^ 2 + 1) * Wc * Cρ
  have hK0 : 0 ≤ K0 := by positivity
  let B₁ : ℝ := |b| * S4 * (k : ℝ) * K0 ^ (k - 1) * (Cc * lpKernelBound * Cρ)
  let B₂ : ℝ := |b| * S4 * (k : ℝ) * K0 ^ (k - 1) * (Wc * Ch)
  have hR1_ev := rpow_neg_eventually_le (B := B₁) (by positivity) hθ₁
    (by positivity : (0 : ℝ) < η / 4) (tendsto_sLam m)
  have hR2_ev := rpow_neg_eventually_le (B := B₂) (by positivity) hθ₂
    (by positivity : (0 : ℝ) < η / 4) (tendsto_sLam m)
  filter_upwards [eventually_ge_atTop 1, hT1_ev, hR1_ev, hR2_ev] with N hN1 hT1 hR1 hR2
  let ρ := intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm1 N) (one_le_sMu N)
  let w := statIncrement k m N hm1 c
  let ρk0 : SmoothPeriodicFun := spSub (spPow ρ k) (spConst 1)
  let rem : SmoothPeriodicFun := spSmul b (spSub (spPow w k) (spPow (c.mul ρ) k))
  have hdecomp : ∀ ξ ≠ 0, realFourierCoeff (statOscErr k b E w).eval ξ =
      realFourierCoeff (f.mul ρk0).eval ξ + realFourierCoeff rem.eval ξ := fun ξ hξ ↦ by
    have hpt : (statOscErr k b E w).eval =
        (spAdd (spConst (b * A)) (spAdd (f.mul ρk0) rem)).eval := funext fun x ↦ by
      have hbc' : b * c.eval x ^ k = b * A - E.eval x := by
        simpa [f, spSub_eval, spConst_eval] using hbc x
      simp only [statOscErr, f, ρk0, rem, spAdd_eval, spSub_eval, spSmul_eval, spPow_eval,
        spConst_eval, SmoothPeriodicFun.mul_eval, mul_pow]
      linear_combination ρ.eval x ^ k * hbc'
    rw [hpt, realFourierCoeff_spAdd, realFourierCoeff_spAdd,
      show (spConst (b * A)).eval = fun _ ↦ b * A from funext (spConst_eval _),
      realFourierCoeff_const, ite_eq_right_iff.2 (fun h ↦ absurd h hξ), zero_add]
  have hdw_split : dotWienerNorm (-4) (realFourierCoeff (statOscErr k b E w).eval) ≤
      dotWienerNorm (-4) (realFourierCoeff (f.mul ρk0).eval) +
        dotWienerNorm (-4) (realFourierCoeff rem.eval) := by
    refine le_trans (le_of_eq ?_)
      (dotWienerNorm_add_le ((f.mul ρk0).memDotWiener (-4)) (rem.memDotWiener (-4)))
    rw [dotWienerNorm_def, dotWienerNorm_def]
    refine tsum_congr fun ξ ↦ ?_; split_ifs with hξ <;> [rfl; (rw [hdecomp ξ hξ]; rfl)]
  have hρk0_zero : realFourierCoeff ρk0.eval 0 = 0 := by
    rw [realFourierCoeff_spSub, realFourierCoeff_zero_freq, realFourierCoeff_zero_freq,
      show (spPow ρ k).eval = fun x ↦ (ρ.eval x) ^ k from funext (spPow_eval ρ k),
      intermittentSlab_pow_integral_one hk (sMu_le_sLam hm1 N) (one_le_sMu N),
      show (spConst 1).eval = fun _ ↦ (1 : ℝ) from funext (spConst_eval 1)]; simp
  have hρk0_ne : ∀ {ξ : ℤ}, ξ ≠ 0 →
      realFourierCoeff ρk0.eval ξ = realFourierCoeff (fun x ↦ (ρ.eval x) ^ k) ξ := fun hξ ↦ by
    rw [realFourierCoeff_spSub,
      show (spConst 1).eval = fun _ ↦ (1 : ℝ) from funext (spConst_eval 1),
      realFourierCoeff_const, ite_eq_right_iff.2 (fun h ↦ absurd h hξ), sub_zero,
      show (spPow ρ k).eval = fun x ↦ (ρ.eval x) ^ k from funext (spPow_eval ρ k)]
  have hρk0_dw : dotWienerNorm (-4) (realFourierCoeff ρk0.eval) ≤
      Iφk * S4 * (sMu N : ℝ) ^ (-4 : ℝ) := by
    rw [dotWienerNorm_def]
    have hndvd : ∀ ξ : ℤ, ¬ ((sMu N : ℤ) ∣ ξ) →
        (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-4 : ℝ) *
          ‖realFourierCoeff ρk0.eval ξ‖) = 0 := fun ξ hnd ↦ by
      split_ifs with hξ
      · rfl
      · rw [hρk0_ne hξ, realFourierCoeff_intermittentSlab_pow (by omega),
          ite_eq_right_iff.2 (fun h ↦ absurd h hnd)]; simp
    let hinj : Function.Injective (fun r : ℤ ↦ (sMu N : ℤ) * r) :=
      mul_right_injective₀ (Nat.cast_ne_zero.2 (by have := one_le_sMu N; omega))
    have hsupp : Function.support (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else
        |(ξ : ℝ)| ^ (-4 : ℝ) * ‖realFourierCoeff ρk0.eval ξ‖) ⊆
        Set.range (fun r : ℤ ↦ (sMu N : ℤ) * r) := fun ξ hξ ↦ by
      by_contra hnr; exact hξ (hndvd ξ fun ⟨r, hr⟩ ↦ hnr ⟨r, hr.symm⟩)
    rw [← hinj.tsum_eq hsupp]
    have hpt : ∀ r : ℤ, (if (sMu N : ℤ) * r = 0 then (0 : ℝ) else
        |(((sMu N : ℤ) * r : ℤ) : ℝ)| ^ (-4 : ℝ) *
          ‖realFourierCoeff ρk0.eval ((sMu N : ℤ) * r)‖) ≤
        (Iφk * (sMu N : ℝ) ^ (-4 : ℝ)) *
          (if r = 0 then (0 : ℝ) else |(r : ℝ)| ^ (-4 : ℝ)) := fun r ↦ by
      by_cases hr : r = 0
      · subst hr; simp
      · have hmr : (sMu N : ℤ) * r ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.2 (by have := one_le_sMu N; omega)) hr
        simp only [hr, hmr, ↓reduceIte]
        have habs : |(((sMu N : ℤ) * r : ℤ) : ℝ)| ^ (-4 : ℝ) =
            (sMu N : ℝ) ^ (-4 : ℝ) * |(r : ℝ)| ^ (-4 : ℝ) := by
          rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos (sMu_pos N),
            Real.mul_rpow (sMu_pos N).le (abs_nonneg _)]
        have hnorm : ‖realFourierCoeff ρk0.eval ((sMu N : ℤ) * r)‖ ≤ Iφk := by
          rw [hρk0_ne hmr, realFourierCoeff_intermittentSlab_pow (by omega),
            ite_eq_left_iff.2 (fun h ↦ absurd (dvd_mul_right _ _) h)]
          exact norm_fourier_slabProfile_pow_le k _
        rw [habs]
        exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring)
    have hsum_l := Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hpt
      (hsum4.mul_left _)
    exact (hsum_l.tsum_le_tsum hpt (hsum4.mul_left _)).trans_eq
      (by rw [tsum_mul_left]; dsimp [S4]; ring)
  have hT1_le : dotWienerNorm (-4) (realFourierCoeff (f.mul ρk0).eval) ≤ η / 2 := by
    have h25 := f.dotWienerNorm_mul_le ρk0 (by norm_num : (0 : ℝ) ≤ 4) hρk0_zero
    rw [show (fun x ↦ f.eval x * ρk0.eval x) = (f.mul ρk0).eval from
      funext fun x ↦ (f.mul_eval ρk0 x).symm] at h25
    exact h25.trans ((mul_le_mul_of_nonneg_left hρk0_dw
      (mul_nonneg (by positivity) (wienerNorm_nonneg 4 _))).trans hT1)
  have hL_pos : 0 < sLam m N / (sMu N : ℝ) := div_pos (sLam_pos m N) (sMu_pos N)
  have hsup_c : ∀ x, |c.eval x| ≤ Wc :=
    fun x ↦ (abs_eval_le_wienerNorm_zero c x).trans (by linarith)
  have hsup_ρ : ∀ x, |ρ.eval x| ≤ Cρ * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
    hρ_abs (sMu_le_sLam hm1 N) (one_le_sMu N)
  have hsup_Pρ : ∀ x, |lpProj (sNu m N) ρ.eval x| ≤
      lpKernelBound * Cρ * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := fun x ↦
    (lpProj_sup_le (sNu_pos m N) (sp_integrable ρ) (by positivity) hsup_ρ x).trans_eq (by ring)
  have hsup_w : ∀ x, |w.eval x| ≤ lpKernelBound ^ 2 * Wc * Cρ *
      (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := fun x ↦ by
    rw [statIncrement_eval, abs_mul]
    have hPc := lpProj_sup_le (sMuSqrt_pos N) (sp_integrable c) hWc.le hsup_c x
    exact (mul_le_mul hPc (hsup_Pρ x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsup_cρ : ∀ x, |(c.mul ρ).eval x| ≤ Wc * Cρ *
      (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := fun x ↦ by
    rw [SmoothPeriodicFun.mul_eval, abs_mul]
    exact (mul_le_mul (hsup_c x) (hsup_ρ x) (abs_nonneg _) hWc.le).trans_eq (by ring)
  have hpow_diff : ∀ u v M : ℝ, |u| ≤ M → |v| ≤ M →
      |u ^ k - v ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |u - v| := fun u v M hu hv ↦ by
    have hM0 : 0 ≤ M := (abs_nonneg u).trans hu
    have hid : u ^ k - v ^ k = (u - v) * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j) := by
      have := geom_sum₂_mul u v k; rw [mul_comm] at this; exact this.symm
    rw [hid, abs_mul, mul_comm |u - v|]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)|
        ≤ ∑ j ∈ Finset.range k, |u ^ j * v ^ (k - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, M ^ (k - 1) := Finset.sum_le_sum fun j hj ↦ by
          rw [abs_mul, abs_pow, abs_pow]; have hjlt : j < k := Finset.mem_range.1 hj
          calc |u| ^ j * |v| ^ (k - 1 - j) ≤ M ^ j * M ^ (k - 1 - j) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu j)
                  (pow_le_pow_left₀ (abs_nonneg _) hv _) (by positivity) (by positivity)
            _ = M ^ (k - 1) := by rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
      _ = (k : ℝ) * M ^ (k - 1) := by simp
  have hdiff_pt : ∀ x : UnitCircle, |w.eval x - (c.mul ρ).eval x| ≤
      Cc * lpKernelBound * Cρ * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
        (sMuSqrt N : ℝ) ^ (-(M₁ : ℝ)) +
      Wc * Ch * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
        (sMu N : ℝ) ^ (-(M₂ : ℝ)) := fun x ↦ by
    have hsplit : w.eval x - (c.mul ρ).eval x =
        -(lpProjHigh (sMuSqrt N : ℝ) c.eval x * lpProj (sNu m N) ρ.eval x) -
          c.eval x * (spSub ρ (lpProjSmooth (sNu m N) ρ.eval)).eval x := by
      rw [statIncrement_eval, SmoothPeriodicFun.mul_eval, lpProjHigh_def, spSub_eval,
        lpProjSmooth_eval]; ring
    rw [hsplit]
    have htri := abs_sub (-(lpProjHigh (sMuSqrt N : ℝ) c.eval x * lpProj (sNu m N) ρ.eval x))
      (c.eval x * (spSub ρ (lpProjSmooth (sNu m N) ρ.eval)).eval x)
    rw [abs_neg, abs_mul, abs_mul] at htri
    have h1 := hc_dec (sMuSqrt N : ℝ)
      (by exact_mod_cast (show 1 ≤ sMuSqrt N from Nat.one_le_two_pow)) x
    have h2 := (abs_eval_le_wienerNorm_zero _ x).trans (hρ_dec (m := m) hm1 hN1)
    have hp1 : |lpProjHigh (sMuSqrt N : ℝ) c.eval x| * |lpProj (sNu m N) ρ.eval x| ≤
        Cc * lpKernelBound * Cρ * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
          (sMuSqrt N : ℝ) ^ (-(M₁ : ℝ)) :=
      (mul_le_mul h1 (hsup_Pρ x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hp2 : |c.eval x| * |(spSub ρ (lpProjSmooth (sNu m N) ρ.eval)).eval x| ≤
        Wc * Ch * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (sMu N : ℝ) ^ (-(M₂ : ℝ)) :=
      (mul_le_mul (hsup_c x) h2 (abs_nonneg _) hWc.le).trans_eq (by ring)
    linarith
  have hrem_sup : ∀ x : UnitCircle, |rem.eval x| ≤
      |b| * ((k : ℝ) * K0 ^ (k - 1) * (Cc * lpKernelBound * Cρ) *
          sLam m N ^ (1 - sDelta m - (M₁ : ℝ) * (sDelta m / 2)) +
        (k : ℝ) * K0 ^ (k - 1) * (Wc * Ch) *
          sLam m N ^ (1 - sDelta m - (M₂ : ℝ) * sDelta m)) := fun x ↦ by
    dsimp only [rem]; rw [spSmul_eval, spSub_eval, spPow_eval, spPow_eval, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
    have hwK : |w.eval x| ≤ K0 * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
      (hsup_w x).trans (mul_le_mul_of_nonneg_right (by
        dsimp [K0]; nlinarith [mul_pos hWc hCρ]) (by positivity))
    have hcρK : |(c.mul ρ).eval x| ≤ K0 * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
      (hsup_cρ x).trans (mul_le_mul_of_nonneg_right (by
        dsimp [K0]; nlinarith [mul_pos hWc hCρ, sq_nonneg lpKernelBound]) (by positivity))
    have hpd := hpow_diff (w.eval x) ((c.mul ρ).eval x)
      (K0 * (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) hwK hcρK
    have hpow_k : ((sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1) *
        (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) = sLam m N ^ (1 - sDelta m) := by
      rw [← _root_.pow_succ, show k - 1 + 1 = k by omega, ← Real.rpow_natCast,
        ← Real.rpow_mul hL_pos.le, one_div_mul_cancel (Nat.cast_ne_zero.2 (by omega)),
        Real.rpow_one, sLam_div_sMu m N]
    have hms1 : (sMuSqrt N : ℝ) ^ (-(M₁ : ℝ)) = sLam m N ^ (-((M₁ : ℝ) * (sDelta m / 2))) := by
      have hsq : (sMuSqrt N : ℝ) = sLam m N ^ (sDelta m / 2) := by
        have hsq2 : ((sMuSqrt N : ℝ)) ^ 2 = (sLam m N ^ (sDelta m / 2)) ^ 2 := by
          rw [← Real.rpow_natCast (sLam m N ^ (sDelta m / 2)), ← Real.rpow_mul (sLam_pos m N).le,
            Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, sLam_rpow_sDelta, sMuSqrt, sMu,
            Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
        nlinarith [sMuSqrt_pos N, Real.rpow_pos_of_pos (sLam_pos m N) (sDelta m / 2)]
      rw [hsq, ← Real.rpow_mul (sLam_pos m N).le]; congr 1; ring
    have hms2 : (sMu N : ℝ) ^ (-(M₂ : ℝ)) = sLam m N ^ (-((M₂ : ℝ) * sDelta m)) := by
      rw [← sLam_rpow_sDelta m N, ← Real.rpow_mul (sLam_pos m N).le]; congr 1; ring
    refine hpd.trans ((mul_le_mul_of_nonneg_left (hdiff_pt x) (by positivity)).trans_eq ?_)
    rw [mul_pow, mul_add, hms1, hms2]
    have he1 : sLam m N ^ (1 - sDelta m) * sLam m N ^ (-((M₁ : ℝ) * (sDelta m / 2))) =
        sLam m N ^ (1 - sDelta m - (M₁ : ℝ) * (sDelta m / 2)) := by
      rw [← Real.rpow_add (sLam_pos m N)]; ring_nf
    have he2 : sLam m N ^ (1 - sDelta m) * sLam m N ^ (-((M₂ : ℝ) * sDelta m)) =
        sLam m N ^ (1 - sDelta m - (M₂ : ℝ) * sDelta m) := by
      rw [← Real.rpow_add (sLam_pos m N)]; ring_nf
    exact congrArg₂ (· + ·) (by rw [← he1, ← hpow_k]; ring) (by rw [← he2, ← hpow_k]; ring)
  have hrem_dw : dotWienerNorm (-4) (realFourierCoeff rem.eval) ≤ η / 2 := by
    let Btot := |b| * ((k : ℝ) * K0 ^ (k - 1) * (Cc * lpKernelBound * Cρ) *
          sLam m N ^ (1 - sDelta m - (M₁ : ℝ) * (sDelta m / 2)) +
        (k : ℝ) * K0 ^ (k - 1) * (Wc * Ch) *
          sLam m N ^ (1 - sDelta m - (M₂ : ℝ) * sDelta m))
    have hcoeff : ∀ ξ ≠ 0, ‖realFourierCoeff rem.eval ξ‖ ≤ Btot := fun ξ _ ↦
      (norm_realFourierCoeff_le rem.eval ξ).trans <|
        (integral_mono (cont_int rem.continuous_eval.abs) (integrable_const Btot) hrem_sup).trans_eq
          (by simp)
    refine (dotWienerNorm_le_const_mul_sup (by norm_num : (1 : ℝ) < 4) hcoeff).trans ?_
    have hS4_eq : S4 * Btot = B₁ * sLam m N ^ (1 - sDelta m - (M₁ : ℝ) * (sDelta m / 2)) +
        B₂ * sLam m N ^ (1 - sDelta m - (M₂ : ℝ) * sDelta m) := by dsimp [Btot, B₁, B₂]; ring
    change S4 * Btot ≤ η / 2; rw [hS4_eq]; linarith
  linarith

lemma statNextError_dotWiener_eventually_le {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) {a b A : ℝ}
    (hb : b ≠ 0) (u E : SmoothPeriodicFun) (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, dotWienerNorm (-4) (realFourierCoeff (statNextError k a b u E
      (statIncrement k m N (by omega) (statAmp k b A E hpos))).eval) ≤ η := by
  have h3 : 0 < η / 3 := by linarith
  filter_upwards [statOscErr_dotWiener_eventually_le hk hm hb E hpos h3,
    statNashErr_dotWiener_eventually_le hk hm b u (statAmp k b A E hpos) h3,
    statDispErr_dotWiener_eventually_le hk hm a (statAmp k b A E hpos) h3] with N hO hN hD
  let w := statIncrement k m N (by omega) (statAmp k b A E hpos)
  have h1 := dotWienerNorm_add_le
    ((spAdd (statOscErr k b E w) (statNashErr k b u w)).memDotWiener (-4))
    ((statDispErr a w).memDotWiener (-4))
  have h2 := dotWienerNorm_add_le ((statOscErr k b E w).memDotWiener (-4))
    ((statNashErr k b u w).memDotWiener (-4))
  rw [statNextError, show realFourierCoeff (spAdd _ (statDispErr a w)).eval =
      realFourierCoeff (spAdd (statOscErr k b E w) (statNashErr k b u w)).eval +
        realFourierCoeff (statDispErr a w).eval from funext (realFourierCoeff_spAdd _ _)]
  rw [show realFourierCoeff (spAdd (statOscErr k b E w) (statNashErr k b u w)).eval =
      realFourierCoeff (statOscErr k b E w).eval +
        realFourierCoeff (statNashErr k b u w).eval from funext (realFourierCoeff_spAdd _ _)]
    at h1 ⊢
  linarith

end Papers.arxiv_2606_06916

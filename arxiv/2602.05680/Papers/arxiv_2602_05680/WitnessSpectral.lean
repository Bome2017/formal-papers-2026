module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_05680.CosineWiener
public import Papers.arxiv_2602_05680.FloquetJordan
public import Papers.arxiv_2602_05680.PeriodicL2Helpers
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.WitnessFamily

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parseval Coercivity and Simple Kernel for the Nonlinear Witness Operator

Provides Parseval coercivity of `floquetPencilCoeff σ k₀ Vpp 0` on `{cos, sin}⊥` via
`hasSum_sq_fourierCoeffOn`, fourth-order `witnessVDeriv` derivative bounds, positive lower
bound `ε₁⁴ ≤ ⟨cos, L(0) cos⟩`, and simple-kernel proof `ker L(0) = ℝ ∙ û_z` for the nonlinear
witness family. All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

section FourierCoercivity

private noncomputable def fcSmooth (g : SmoothPeriodic) (n : ℤ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun z : ℝ ↦ (g.1 z : ℂ)) n

private lemma memLp_smoothPeriodic (g : SmoothPeriodic) :
    MemLp (fun z : ℝ ↦ (g.1 z : ℂ)) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
  have hg_cont : Continuous (fun z : ℝ ↦ (g.1 z : ℂ)) :=
    Complex.continuous_ofReal.comp (smoothPeriodic_contDiff_nat g 0).continuous
  rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
  have hint : IntervalIntegrable (fun z : ℝ ↦ ‖(g.1 z : ℂ)‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hg_cont.norm.pow 2).intervalIntegrable _ _
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hint

private lemma hasSum_sq_fcSmooth (g : SmoothPeriodic) :
    HasSum (fun n : ℤ ↦ ‖fcSmooth g n‖ ^ 2) (periodicInnerProd g.1 g.1) := by
  have h := hasSum_sq_fourierCoeffOn Real.two_pi_pos (memLp_smoothPeriodic g)
  dsimp only [fcSmooth]
  convert h using 1
  rw [sub_zero, smul_eq_mul, periodicInnerProd_apply]
  have hint : ∫ (z : ℝ) in 0..2 * Real.pi, g.1 z * g.1 z =
      ∫ (x : ℝ) in 0..2 * Real.pi, ‖(g.1 x : ℂ)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [hint]
  ring

private lemma fcSmooth_add (a b : SmoothPeriodic) (n : ℤ) :
    fcSmooth (a + b) n = fcSmooth a n + fcSmooth b n := by
  simp only [fcSmooth, fourierCoeffOn_eq_integral, Submodule.coe_add, Pi.add_apply,
    Complex.ofReal_add, smul_eq_mul, mul_add]
  have ha : IntervalIntegrable
      (fun x : ℝ ↦ fourier (-n) (x : AddCircle (2 * Real.pi - 0)) * (a.1 x : ℂ))
      volume 0 (2 * Real.pi) :=
    (((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).mul
      (Complex.continuous_ofReal.comp (smoothPeriodic_contDiff_nat a 0).continuous)
      ).intervalIntegrable _ _
  have hb : IntervalIntegrable
      (fun x : ℝ ↦ fourier (-n) (x : AddCircle (2 * Real.pi - 0)) * (b.1 x : ℂ))
      volume 0 (2 * Real.pi) :=
    (((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).mul
      (Complex.continuous_ofReal.comp (smoothPeriodic_contDiff_nat b 0).continuous)
      ).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ha hb, smul_add]

private lemma fcSmooth_smul (c : ℝ) (a : SmoothPeriodic) (n : ℤ) :
    fcSmooth (c • a) n = (c : ℂ) * fcSmooth a n := by
  simp only [fcSmooth, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  simpa [smul_eq_mul] using
    fourierCoeffOn.const_mul (fun x : ℝ ↦ (a.1 x : ℂ)) (c : ℂ) n Real.two_pi_pos

private lemma fcSmooth_deriv (g : SmoothPeriodic) (n : ℤ) :
    fcSmooth (periodicDerivOp g) n = Complex.I * (n : ℂ) * fcSmooth g n := by
  by_cases hn : n = 0
  · subst hn
    simp only [fcSmooth, fourierCoeffOn_eq_integral, sub_zero, neg_zero, fourier_zero,
      smul_eq_mul, one_mul, Int.cast_zero, mul_zero, zero_mul]
    have hcoe : (fun x : ℝ ↦ ((periodicDerivOp g).1 x : ℂ)) =
        fun x : ℝ ↦ ((deriv g.1 x : ℝ) : ℂ) := funext fun x ↦ by
      rw [periodicDerivOp_apply]
    rw [hcoe, intervalIntegral.integral_ofReal,
      integral_deriv_periodic_eq_zero (smoothPeriodic_periodic g)
        (fun z _ ↦ (smoothPeriodic_contDiff_nat g 1).differentiable one_ne_zero z)
        (((smoothPeriodic_contDiff_nat g 1).continuous_deriv le_rfl).intervalIntegrable _ _),
      Complex.ofReal_zero, smul_zero]
  · have hfd : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt (fun z : ℝ ↦ (g.1 z : ℂ)) (((periodicDerivOp g).1 x : ℝ) : ℂ) x :=
      fun x _ ↦ by
        rw [periodicDerivOp_apply]
        exact ((smoothPeriodic_contDiff_nat g 1).differentiable one_ne_zero x
          ).hasDerivAt.ofReal_comp
    have hint : IntervalIntegrable (fun x : ℝ ↦ ((periodicDerivOp g).1 x : ℂ))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp
        (smoothPeriodic_contDiff_nat (periodicDerivOp g) 0).continuous).intervalIntegrable _ _
    have hfc := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn hfd hint
    have hper0 : ((g.1 (2 * Real.pi) : ℂ) - (g.1 0 : ℂ)) = 0 := by
      have hp : g.1 (2 * Real.pi) = g.1 0 := by
        simpa [zero_add] using smoothPeriodic_periodic g 0
      rw [hp, sub_self]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, sub_zero] at hfc
    rw [hper0, mul_zero, zero_sub] at hfc
    change fcSmooth g n = _ at hfc
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [hfc]
    change fcSmooth (periodicDerivOp g) n = Complex.I * (n : ℂ) *
      (1 / (-2 * ↑Real.pi * Complex.I * ↑n) * -(2 * ↑Real.pi * fcSmooth (periodicDerivOp g) n))
    field_simp [hpi, Complex.I_ne_zero, hnC]

private lemma fcSmooth_iteratedDeriv2 (g : SmoothPeriodic) (n : ℤ) :
    fcSmooth (periodicIteratedDerivOp 2 g) n = -((n : ℂ) ^ 2) * fcSmooth g n := by
  have heq : periodicIteratedDerivOp 2 g = periodicDerivOp (periodicDerivOp g) := by
    rw [periodicIteratedDerivOp_succ, periodicIteratedDerivOp_one]; rfl
  rw [heq, fcSmooth_deriv, fcSmooth_deriv]
  calc Complex.I * (n : ℂ) * (Complex.I * (n : ℂ) * fcSmooth g n)
      = Complex.I ^ 2 * (n : ℂ) ^ 2 * fcSmooth g n := by ring
    _ = -((n : ℂ) ^ 2) * fcSmooth g n := by rw [Complex.I_sq]; ring

private lemma fcSmooth_one_and_neg_one_zero {g : SmoothPeriodic}
    (hcos : periodicInnerProd Real.cos g.1 = 0)
    (hsin : periodicInnerProd Real.sin g.1 = 0) :
    fcSmooth g 1 = 0 ∧ fcSmooth g (-1) = 0 := by
  have hf_eval : ∀ (T : ℝ), T = 2 * Real.pi → ∀ (m : ℤ) (x : ℝ),
      fourier m (x : AddCircle T) = Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
    rintro T rfl m x
    rw [fourier_coe_apply]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    congr 1
    push_cast
    field_simp [hpi]
  have hsplit : ∀ (m : ℤ),
      fcSmooth g m =
        (1 / (2 * Real.pi)) • ∫ x in (0 : ℝ)..(2 * Real.pi),
          ((Real.cos ((m : ℝ) * x) * g.1 x : ℝ) : ℂ) -
            Complex.I * ((Real.sin ((m : ℝ) * x) * g.1 x : ℝ) : ℂ) := fun m ↦ by
    simp only [fcSmooth, fourierCoeffOn_eq_integral, smul_eq_mul]
    rw [show (1 : ℝ) / (2 * Real.pi - 0) = 1 / (2 * Real.pi) by ring]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hf_eval (2 * Real.pi - 0) (sub_zero _) (-m) x]
    have hexp : Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ)) =
        Complex.cos ((m : ℝ) * x) - Complex.sin ((m : ℝ) * x) * Complex.I := by
      have harg : Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) = (-((m : ℝ) * x) : ℝ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hexp]
    push_cast
    ring
  have hcalc : ∀ m : ℤ,
      fcSmooth g m =
        ((periodicInnerProd (fun x ↦ Real.cos ((m : ℝ) * x)) g.1 : ℝ) : ℂ) -
          Complex.I * ((periodicInnerProd (fun x ↦ Real.sin ((m : ℝ) * x)) g.1 : ℝ) : ℂ) :=
    fun m ↦ by
      rw [hsplit m]
      have hc_int : IntervalIntegrable
          (fun x : ℝ ↦ ((Real.cos ((m : ℝ) * x) * g.1 x : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
        (Complex.continuous_ofReal.comp
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (smoothPeriodic_contDiff_nat g 0).continuous)).intervalIntegrable _ _
      have hs_int : IntervalIntegrable
          (fun x : ℝ ↦ Complex.I * ((Real.sin ((m : ℝ) * x) * g.1 x : ℝ) : ℂ))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (smoothPeriodic_contDiff_nat g 0).continuous))).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hc_int hs_int, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
        smul_sub, Complex.real_smul, Complex.real_smul,
        periodicInnerProd_apply, periodicInnerProd_apply]
      push_cast
      ring_nf
  constructor
  · rw [hcalc 1]
    have hc1 : (fun x : ℝ ↦ Real.cos (((1 : ℤ) : ℝ) * x)) = Real.cos := funext fun x ↦ by simp
    have hs1 : (fun x : ℝ ↦ Real.sin (((1 : ℤ) : ℝ) * x)) = Real.sin := funext fun x ↦ by simp
    rw [hc1, hs1, hcos, hsin]
    simp
  · rw [hcalc (-1)]
    have hc_neg : (fun x : ℝ ↦ Real.cos (((-1 : ℤ) : ℝ) * x)) = Real.cos := funext fun x ↦ by
      simp [Real.cos_neg]
    have hs_neg : (fun x : ℝ ↦ Real.sin (((-1 : ℤ) : ℝ) * x)) = fun x ↦ -Real.sin x :=
      funext fun x ↦ by simp [Real.sin_neg]
    rw [hc_neg, hs_neg,
      show periodicInnerProd (fun x ↦ -Real.sin x) g.1 = -periodicInnerProd Real.sin g.1 from
        by rw [show (fun x ↦ -Real.sin x) = fun x ↦ (-1 : ℝ) * Real.sin x from
          funext fun _ ↦ by ring, periodicInnerProd_smul_left]; ring,
      hcos, hsin]
    simp

/-- **Parseval coercivity of `L(0) = floquetPencilCoeff σ k₀ Vpp 0` on `{cos, sin}⊥`**:
for `1 ≤ k₀²`, `|σ - 2| ≤ 1/4`, and `|V''(û₀ z) - 1| ≤ 1/4`, any `v : SmoothPeriodic` orthogonal
to `cos` and `sin` satisfies `(1/2) ‖v‖₂² ≤ ⟨v, L(0) v⟩`. -/
theorem coercive_floquetPencil {σ k₀ : ℝ} {Vpp v : SmoothPeriodic}
    (hk2 : 1 ≤ k₀ ^ 2) (hσ : |σ - 2| ≤ 1 / 4) (hVpp : ∀ z, |Vpp.1 z - 1| ≤ 1 / 4)
    (hcos : periodicInnerProd Real.cos v.1 = 0) (hsin : periodicInnerProd Real.sin v.1 = 0) :
    (1 / 2 : ℝ) * periodicInnerProd v.1 v.1 ≤
      periodicBilinForm v (floquetPencilCoeff σ k₀ Vpp 0 v) := by
  let w : SmoothPeriodic := k₀ ^ 2 • periodicIteratedDerivOp 2 v + (σ / 2) • v
  have hfc_w : ∀ n : ℤ,
      fcSmooth w n = ((-(k₀ ^ 2 * (n : ℝ) ^ 2) + σ / 2 : ℝ) : ℂ) * fcSmooth v n := fun n ↦ by
    dsimp [w]
    rw [fcSmooth_add, fcSmooth_smul, fcSmooth_smul, fcSmooth_iteratedDeriv2]
    push_cast
    ring
  obtain ⟨hv1, hvm1⟩ := fcSmooth_one_and_neg_one_zero hcos hsin
  have hterm : ∀ n : ℤ,
      (3 / 4 : ℝ) * ‖fcSmooth v n‖ ^ 2 ≤
        ‖fcSmooth w n‖ ^ 2 + (1 - σ ^ 2 / 4) * ‖fcSmooth v n‖ ^ 2 := fun n ↦ by
    rw [hfc_w n, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hn1 : n = 1
    · subst hn1; simp [hv1]
    · by_cases hnm1 : n = -1
      · subst hnm1; simp [hvm1]
      · have hcomb : ((-(k₀ ^ 2 * (n : ℝ) ^ 2) + σ / 2) ^ 2 + (1 - σ ^ 2 / 4)) *
            ‖fcSmooth v n‖ ^ 2 =
            (-(k₀ ^ 2 * (n : ℝ) ^ 2) + σ / 2) ^ 2 * ‖fcSmooth v n‖ ^ 2 +
              (1 - σ ^ 2 / 4) * ‖fcSmooth v n‖ ^ 2 := by ring
        rw [← hcomb]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rcases eq_or_ne n 0 with rfl | hn0
        · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, neg_zero, zero_add]
          linarith
        · have hn_ge2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
            have hcases : (2 : ℤ) ≤ n ∨ n ≤ -2 := by omega
            rcases hcases with hn2 | hn2
            · have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
              nlinarith
            · have : (n : ℝ) ≤ -2 := by exact_mod_cast hn2
              nlinarith
          have hσ_lo : (7 / 4 : ℝ) ≤ σ := by linarith [abs_le.mp hσ]
          have hσ_hi : σ ≤ 9 / 4 := by linarith [abs_le.mp hσ]
          have hk_n : (4 : ℝ) ≤ k₀ ^ 2 * (n : ℝ) ^ 2 := by nlinarith
          have hdiff : (-(k₀ ^ 2 * (n : ℝ) ^ 2) + σ / 2) ≤ -(23 / 8 : ℝ) := by linarith
          have hsq1 : (529 / 64 : ℝ) ≤ (-(k₀ ^ 2 * (n : ℝ) ^ 2) + σ / 2) ^ 2 := by nlinarith
          have hσ2 : σ ^ 2 ≤ 81 / 16 := by nlinarith
          linarith
  have hw_ge : (3 / 4 : ℝ) * periodicInnerProd v.1 v.1 ≤
      periodicInnerProd w.1 w.1 + (1 - σ ^ 2 / 4) * periodicInnerProd v.1 v.1 := by
    have hv_sum := hasSum_sq_fcSmooth v
    have hw_sum := hasSum_sq_fcSmooth w
    have hcomb_sum :
        HasSum (fun n : ℤ ↦ ‖fcSmooth w n‖ ^ 2 + (1 - σ ^ 2 / 4) * ‖fcSmooth v n‖ ^ 2)
          (periodicInnerProd w.1 w.1 + (1 - σ ^ 2 / 4) * periodicInnerProd v.1 v.1) :=
      hw_sum.add (hv_sum.mul_left (1 - σ ^ 2 / 4))
    rw [← hcomb_sum.tsum_eq, ← (hv_sum.mul_left (3 / 4 : ℝ)).tsum_eq]
    exact (hv_sum.summable.mul_left (3 / 4 : ℝ)).tsum_le_tsum hterm hcomb_sum.summable
  have hw_expand :
      periodicInnerProd w.1 w.1 =
        periodicBilinForm v (floquetPencilCoeff σ k₀ Vpp 0 v) +
          (σ ^ 2 / 4 - 1) * periodicInnerProd v.1 v.1 -
          periodicInnerProd (fun z ↦ (Vpp.1 z - 1) * v.1 z) v.1 := by
    let v2 : SmoothPeriodic := periodicIteratedDerivOp 2 v
    have hv2_4 : periodicBilinForm v (periodicIteratedDerivOp 4 v) =
        periodicBilinForm v2 v2 := by
      have heq4 : periodicIteratedDerivOp 4 v = periodicIteratedDerivOp 2 v2 := by
        dsimp [v2]
        rw [periodicIteratedDerivOp_eq_pow, periodicIteratedDerivOp_eq_pow,
          ← mul_apply_eq_comp, ← pow_add]
      rw [heq4, periodicBilinForm_iteratedDeriv2_left]
    have hv_2 : periodicBilinForm v v2 = periodicBilinForm v2 v :=
      periodicBilinForm_isSymm.eq v v2
    have hL_bilin :
        periodicBilinForm v (floquetPencilCoeff σ k₀ Vpp 0 v) =
          k₀ ^ 4 * periodicBilinForm v2 v2 +
            σ * k₀ ^ 2 * periodicBilinForm v v2 +
            periodicBilinForm v (periodicMulOp Vpp v) := by
      rw [floquetPencilCoeff_zero, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, hv2_4]
    have hV_split :
        periodicBilinForm v (periodicMulOp Vpp v) =
          periodicInnerProd v.1 v.1 +
            periodicInnerProd (fun z ↦ (Vpp.1 z - 1) * v.1 z) v.1 := by
      rw [periodicBilinForm_apply, periodicInnerProd_comm,
        show (periodicMulOp Vpp v).1 = fun z ↦ Vpp.1 z * v.1 z from
          funext fun z ↦ periodicMulOp_apply Vpp v z]
      have heqV : (fun z ↦ Vpp.1 z * v.1 z) =
          fun z ↦ v.1 z + (Vpp.1 z - 1) * v.1 z := funext fun z ↦ by ring
      have hiv1 : IntervalIntegrable (fun z ↦ v.1 z * v.1 z) volume 0 (2 * Real.pi) :=
        smoothPeriodic_mul_intervalIntegrable v v
      have hiv2 : IntervalIntegrable (fun z ↦ (Vpp.1 z - 1) * v.1 z * v.1 z)
          volume 0 (2 * Real.pi) :=
        (((smoothPeriodic_contDiff_nat Vpp 0).continuous.sub continuous_const).mul
          (smoothPeriodic_contDiff_nat v 0).continuous |>.mul
          (smoothPeriodic_contDiff_nat v 0).continuous).intervalIntegrable _ _
      rw [heqV, periodicInnerProd_add_left hiv1 hiv2]
    have hw_bilin :
        periodicInnerProd w.1 w.1 =
          k₀ ^ 4 * periodicBilinForm v2 v2 +
            σ * k₀ ^ 2 * periodicBilinForm v v2 +
            (σ ^ 2 / 4) * periodicInnerProd v.1 v.1 := by
      rw [← periodicBilinForm_apply w w]
      dsimp [w]
      change periodicBilinForm (k₀ ^ 2 • v2 + (σ / 2) • v) (k₀ ^ 2 • v2 + (σ / 2) • v) = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hv_2, periodicBilinForm_apply v v]
      ring
    rw [hw_bilin, hL_bilin, hV_split]
    ring
  have hV_err :
      |periodicInnerProd (fun z ↦ (Vpp.1 z - 1) * v.1 z) v.1| ≤
        (1 / 4 : ℝ) * periodicInnerProd v.1 v.1 := by
    have hVcont : Continuous fun z ↦ Vpp.1 z - 1 :=
      (smoothPeriodic_contDiff_nat Vpp 0).continuous.sub continuous_const
    have hcs := periodicInnerProd_mul_sq_le hVcont
      (smoothPeriodic_contDiff_nat v 0).continuous
      (smoothPeriodic_contDiff_nat v 0).continuous
      (by norm_num : (0 : ℝ) ≤ 1 / 4) hVpp
    have hsq :
        periodicInnerProd (fun z ↦ (Vpp.1 z - 1) * v.1 z) v.1 ^ 2 ≤
          ((1 / 4 : ℝ) * periodicInnerProd v.1 v.1) ^ 2 := by
      linarith
    rw [← sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (by norm_num) (periodicInnerProd_self_nonneg v.1)), sq_abs]
    exact hsq
  have herr_lo1 := (abs_le.mp hV_err).1
  linarith

end FourierCoercivity

section WitnessVDerivBounds

/-- First derivative `V''(u) = 1 + 32 ε² u² - 24 u⁴` of `witnessVDeriv ε`. -/
noncomputable def witnessVDerivDeriv (ε u : ℝ) : ℝ :=
  1 + 32 * ε ^ 2 * u ^ 2 - 24 * u ^ 4

/-- Second derivative `V'''(u) = 64 ε² u - 96 u³` of `witnessVDeriv ε`. -/
noncomputable def witnessVDerivDeriv2 (ε u : ℝ) : ℝ :=
  64 * ε ^ 2 * u - 96 * u ^ 3

/-- Third derivative `V''''(u) = 64 ε² - 288 u²` of `witnessVDeriv ε`. -/
noncomputable def witnessVDerivDeriv3 (ε u : ℝ) : ℝ :=
  64 * ε ^ 2 - 288 * u ^ 2

/-- Fourth derivative `V'''''(u) = -576 u` of `witnessVDeriv ε`. -/
noncomputable def witnessVDerivDeriv4 (u : ℝ) : ℝ :=
  -576 * u

theorem witnessVDerivDeriv_apply (ε u : ℝ) :
    witnessVDerivDeriv ε u = 1 + 32 * ε ^ 2 * u ^ 2 - 24 * u ^ 4 := by rfl

theorem witnessVDerivDeriv2_apply (ε u : ℝ) :
    witnessVDerivDeriv2 ε u = 64 * ε ^ 2 * u - 96 * u ^ 3 := by rfl

theorem witnessVDerivDeriv3_apply (ε u : ℝ) :
    witnessVDerivDeriv3 ε u = 64 * ε ^ 2 - 288 * u ^ 2 := by rfl

theorem witnessVDerivDeriv4_apply (u : ℝ) :
    witnessVDerivDeriv4 u = -576 * u := by rfl

theorem hasDerivAt_witnessVDeriv (ε y : ℝ) :
    HasDerivAt (witnessVDeriv ε) (witnessVDerivDeriv ε y) y := by
  rw [witnessVDeriv_def, witnessVDerivDeriv_apply]
  have hd := ((hasDerivAt_id y).add ((hasDerivAt_pow 3 y).const_mul ((32 / 3 : ℝ) * ε ^ 2))).sub
    ((hasDerivAt_pow 5 y).const_mul (24 / 5 : ℝ))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by norm_num; ring)

theorem hasDerivAt_witnessVDerivDeriv (ε y : ℝ) :
    HasDerivAt (witnessVDerivDeriv ε) (witnessVDerivDeriv2 ε y) y := by
  have hd := (((hasDerivAt_pow 2 y).const_mul (32 * ε ^ 2)).const_add 1).sub
    ((hasDerivAt_pow 4 y).const_mul (24 : ℝ))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by rw [witnessVDerivDeriv2_apply]; norm_num; ring)

theorem hasDerivAt_witnessVDerivDeriv2 (ε y : ℝ) :
    HasDerivAt (witnessVDerivDeriv2 ε) (witnessVDerivDeriv3 ε y) y := by
  have hd := ((hasDerivAt_id y).const_mul (64 * ε ^ 2)).sub
    ((hasDerivAt_pow 3 y).const_mul (96 : ℝ))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by rw [witnessVDerivDeriv3_apply]; norm_num; ring)

theorem hasDerivAt_witnessVDerivDeriv3 (ε y : ℝ) :
    HasDerivAt (witnessVDerivDeriv3 ε) (witnessVDerivDeriv4 y) y := by
  have hd := ((hasDerivAt_pow 2 y).const_mul (288 : ℝ)).const_sub (64 * ε ^ 2)
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by rw [witnessVDerivDeriv4_apply]; norm_num; ring)

theorem contDiff_witnessVDerivDeriv3 (ε : ℝ) :
    ContDiff ℝ ∞ (witnessVDerivDeriv3 ε) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))

theorem contDiff_witnessVDerivDeriv (ε : ℝ) :
    ContDiff ℝ ∞ (witnessVDerivDeriv ε) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sub
    (contDiff_const.mul (contDiff_id.pow 4))

/-- `periodicInnerProd Real.sin (deriv (evalCosPerp b)) = 0`. -/
theorem periodicInnerProd_sin_deriv_evalCosPerp (b : CosWienerPerp) :
    periodicInnerProd Real.sin (deriv (evalCosPerp b)) = 0 := by
  have heval : evalCosPerp b = evalCos (perpToCosWiener b) :=
    funext fun z ↦ (evalCos_perpToCosWiener b z).symm
  rw [heval]
  have hcd := contDiff_evalCos (perpToCosWiener b)
  have hper := evalCos_periodic (perpToCosWiener b)
  rw [← periodicInnerProd_comm,
    periodicInnerProd_deriv_left hper Real.sin_periodic (hcd.of_le (WithTop.coe_le_coe.mpr le_top))
      (Real.contDiff_sin.of_le (WithTop.coe_le_coe.mpr le_top)),
    show deriv Real.sin = Real.cos from Real.deriv_sin,
    periodicInnerProd_comm, ← heval, periodicInnerProd_cos_evalCosPerp b, neg_zero]

/-- Uniform derivative bound `|iteratedDeriv m (evalCosPerp b) z| ≤ 8 * ‖b‖` for `m ≤ 3`. -/
theorem abs_iteratedDeriv_evalCosPerp_le (b : CosWienerPerp) {m : ℕ} (hm : m ≤ 3) (z : ℝ) :
    |iteratedDeriv m (evalCosPerp b) z| ≤ 8 * ‖b‖ := by
  have hev : evalCosPerp b = evalCos (perpToCosWiener b) :=
    funext fun y ↦ (evalCos_perpToCosWiener b y).symm
  rw [hev, iteratedDeriv_evalCos]
  let a := perpToCosWiener b
  have ha_le : ‖a‖ ≤ ‖b‖ := norm_perpToCosWiener_le b
  have hpow_le : ∀ n : ℕ, (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n ≤ 8 := fun n ↦ by
    have hm3 : (n : ℝ) ^ m ≤ (n : ℝ) ^ 3 + 1 := by
      by_cases hn1 : (n : ℝ) ≤ 1
      · calc (n : ℝ) ^ m ≤ 1 ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hn1 m
          _ = 1 := one_pow m
          _ ≤ (n : ℝ) ^ 3 + 1 := by linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity]
      · have hge : (1 : ℝ) ≤ n := le_of_not_ge hn1
        calc (n : ℝ) ^ m ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hge hm
          _ ≤ (n : ℝ) ^ 3 + 1 := by linarith
    have h3_le : (n : ℝ) ^ 3 ≤ 6 * (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ k _ =>
        have : ∀ j : ℕ, (j : ℝ) ^ 3 ≤ 6 * (2 : ℝ) ^ j := by
          intro j
          induction j with
          | zero => norm_num
          | succ j ih =>
            rcases j with _ | _ | _ | _ | j
            · norm_num
            · norm_num
            · norm_num
            · norm_num
            · have hbound : ((j + 5 : ℕ) : ℝ) ^ 3 ≤ 2 * ((j + 4 : ℕ) : ℝ) ^ 3 := by
                push_cast
                have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
                nlinarith [sq_nonneg (j : ℝ)]
              have h2pow : (2 : ℝ) ^ (j + 5) = 2 * (2 : ℝ) ^ (j + 4) := by ring
              calc ((j + 5 : ℕ) : ℝ) ^ 3 ≤ 2 * ((j + 4 : ℕ) : ℝ) ^ 3 := hbound
                _ ≤ 2 * (6 * (2 : ℝ) ^ (j + 4)) := by gcongr
                _ = 6 * (2 : ℝ) ^ (j + 5) := by rw [h2pow]; ring
        exact this (k + 1)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdiv : (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n ≤ 6 := by
      rw [one_div_pow, mul_one_div, div_le_iff₀ hpos]
      exact h3_le
    have h1 : (1 : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
      simpa using pow_le_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hmul : ((n : ℝ) ^ 3 + 1) * (1 / 2 : ℝ) ^ n ≤ 8 := by linarith
    exact (mul_le_mul_of_nonneg_right hm3 (by positivity)).trans hmul
  have ha_sum_base : Summable fun n : ℕ ↦ ‖a n‖ := by simpa using a.2.summable
  have ha_sum : Summable fun n : ℕ ↦ 8 * ‖a n‖ := ha_sum_base.mul_left 8
  have hterm : ∀ n : ℕ,
      ‖iteratedDeriv m (fun y ↦ a n * (1 / 2 : ℝ) ^ n * Real.cos ((n : ℝ) * y)) z‖ ≤
        8 * ‖a n‖ := fun n ↦ by
    rw [Real.norm_eq_abs, iteratedDeriv_const_mul_field]
    have hid := congrFun (iteratedDeriv_comp_const_mul (n := m) Real.contDiff_cos (n : ℝ)) z
    rw [show (fun x ↦ Real.cos ((n : ℝ) * x)) = fun y : ℝ ↦ Real.cos ((n : ℝ) * y) from rfl]
      at hid
    rw [hid, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ m)]
    calc |a n| * (1 / 2 : ℝ) ^ n * ((n : ℝ) ^ m * |iteratedDeriv m Real.cos ((n : ℝ) * z)|)
        ≤ |a n| * (1 / 2 : ℝ) ^ n * ((n : ℝ) ^ m * 1) := by
          gcongr; exact Real.abs_iteratedDeriv_cos_le_one m _
      _ = ((n : ℝ) ^ m * (1 / 2 : ℝ) ^ n) * |a n| := by ring
      _ ≤ 8 * |a n| := mul_le_mul_of_nonneg_right (hpow_le n) (abs_nonneg _)
      _ = 8 * ‖a n‖ := by simp [Real.norm_eq_abs]
  have hts := norm_tsum_le_tsum_norm (ha_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
  have hle := (ha_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm ha_sum
  have hnorm_sum : ∑' n : ℕ, 8 * ‖a n‖ = 8 * ‖a‖ := by
    rw [tsum_mul_left]
    have hna : ∑' n : ℕ, ‖a n‖ = ‖a‖ := by
      rw [lp.norm_eq_tsum_rpow (by norm_num)]
      simp
    rw [hna]
  rw [Real.norm_eq_abs] at hts
  linarith

private lemma witness_cos_bounds_arith {ε₁ t₀ s₂ κ₀ : ℝ}
    (hε_pos : 0 < ε₁) (hε_lt : ε₁ ≤ 1 / 100)
    (ht : |t₀ - 1| ≤ 1 / 100) (hs2 : |s₂ - 6| ≤ 1 / 10) (hkap : |κ₀ - 1 / 2| ≤ 1 / 100) :
    (12 / 10 : ℝ) ≤
        (4 * κ₀ ^ 2 - s₂) * (1 / 2 : ℝ) + (12 * t₀ ^ 2 - (15 / 2 : ℝ) * t₀ ^ 4) ∧
      (4 * κ₀ ^ 2 - s₂) * (1 / 2 : ℝ) + (12 * t₀ ^ 2 - (15 / 2 : ℝ) * t₀ ^ 4) ≤ 3 ∧
      20 * ε₁ ^ 6 ≤ (1 / 10 : ℝ) * ε₁ ^ 4 ∧
      4000 * ε₁ ^ 8 ≤ (1 / 10 : ℝ) * ε₁ ^ 4 := by
  have hκ_lo : (49 / 100 : ℝ) ≤ κ₀ := by linarith [abs_le.mp hkap]
  have hκ_hi : κ₀ ≤ 51 / 100 := by linarith [abs_le.mp hkap]
  have hs_lo : (59 / 10 : ℝ) ≤ s₂ := by linarith [abs_le.mp hs2]
  have hs_hi : s₂ ≤ 61 / 10 := by linarith [abs_le.mp hs2]
  have ht_lo : (99 / 100 : ℝ) ≤ t₀ := by linarith [abs_le.mp ht]
  have ht_hi : t₀ ≤ 101 / 100 := by linarith [abs_le.mp ht]
  have ht2_lo : (98 / 100 : ℝ) ≤ t₀ ^ 2 := by nlinarith
  have ht2_hi : t₀ ^ 2 ≤ 10201 / 10000 := by nlinarith
  have ht4_lo : (96 / 100 : ℝ) ≤ t₀ ^ 4 := by nlinarith
  have ht4_hi : t₀ ^ 4 ≤ 1041 / 1000 := by nlinarith
  have hκ2_lo : (24 / 100 : ℝ) ≤ κ₀ ^ 2 := by nlinarith
  have hκ2_hi : κ₀ ^ 2 ≤ 27 / 100 := by nlinarith
  have h2 : ε₁ ^ 2 ≤ 1 / 10000 := by nlinarith
  have h4 : ε₁ ^ 4 ≤ 1 / 100000000 := by nlinarith
  have he4_pos : 0 < ε₁ ^ 4 := pow_pos hε_pos 4
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- Explicit positive lower bound `ε₁⁴ ≤ ⟨cos, L(0) cos⟩` and upper bound `≤ 10 ε₁⁴` for the
nonlinear witness family, together with `|V''(û₀ z) - 1| ≤ 3000 ε₁⁴`. -/
theorem witness_cos_floquetPencil_bounds {ε₁ t₀ s₂ κ₀ k₀ σ : ℝ} {w₀ : CosWienerPerp}
    {û₀ : ℝ → ℝ} {Vpp : SmoothPeriodic}
    (hε_pos : 0 < ε₁) (hε_lt : ε₁ ≤ 1 / 100)
    (ht : |t₀ - 1| ≤ 1 / 100) (hs2 : |s₂ - 6| ≤ 1 / 10) (hkap : |κ₀ - 1 / 2| ≤ 1 / 100)
    (hk : k₀ = 1 + ε₁ ^ 2 * κ₀) (hσ : σ = 2 + ε₁ ^ 4 * s₂) (hw : ‖w₀‖ ≤ 2)
    (hu₀ : ∀ z, û₀ z = ε₁ * t₀ * (Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z))
    (hVpp : ∀ z, Vpp.1 z = witnessVDerivDeriv ε₁ (û₀ z)) :
    (∀ z, |Vpp.1 z - 1| ≤ 3000 * ε₁ ^ 4) ∧
    ε₁ ^ 4 ≤ periodicBilinForm cosSP (floquetPencilCoeff σ k₀ Vpp 0 cosSP) ∧
    periodicBilinForm cosSP (floquetPencilCoeff σ k₀ Vpp 0 cosSP) ≤ 10 * ε₁ ^ 4 := by
  have hcos_fn : cosSP.1 = Real.cos := funext cosSP_apply
  have hu₀_bd : ∀ z, |û₀ z| ≤ 3 * ε₁ := fun z ↦ by
    rw [hu₀ z, abs_mul, abs_mul, abs_of_pos hε_pos]
    have ht_hi : |t₀| ≤ 2 := by rw [abs_le]; constructor <;> linarith [abs_le.mp ht]
    have hcos_e : |Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z| ≤ 1 + 1 / 100 := by
      have he4 : ε₁ ^ 4 ≤ 1 / 200 := by
        calc ε₁ ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε_lt 4
          _ ≤ 1 / 200 := by norm_num
      calc |Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z|
          ≤ |Real.cos z| + |ε₁ ^ 4 * evalCosPerp w₀ z| := abs_add_le _ _
        _ = |Real.cos z| + ε₁ ^ 4 * |evalCosPerp w₀ z| := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le 4)]
        _ ≤ 1 + (1 / 200 : ℝ) * 2 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact (abs_evalCosPerp_le w₀ z).trans hw
        _ = 1 + 1 / 100 := by ring
    calc ε₁ * |t₀| * |Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z|
        ≤ ε₁ * 2 * (1 + 1 / 100) := by gcongr
      _ ≤ 3 * ε₁ := by linarith
  have hV_bd : ∀ z, |Vpp.1 z - 1| ≤ 3000 * ε₁ ^ 4 := fun z ↦ by
    rw [hVpp z, witnessVDerivDeriv_apply]
    have heq : 1 + 32 * ε₁ ^ 2 * û₀ z ^ 2 - 24 * û₀ z ^ 4 - 1 =
        32 * ε₁ ^ 2 * û₀ z ^ 2 - 24 * û₀ z ^ 4 := by ring
    rw [heq]
    have h2 : û₀ z ^ 2 ≤ 9 * ε₁ ^ 2 := by
      have hsq : |û₀ z| ^ 2 ≤ (3 * ε₁) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hu₀_bd z) 2
      rw [sq_abs] at hsq
      linarith
    have h4 : û₀ z ^ 4 ≤ 81 * ε₁ ^ 4 := by
      have hpw : |û₀ z| ^ 4 ≤ (3 * ε₁) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) (hu₀_bd z) 4
      have habs4 : |û₀ z| ^ 4 = û₀ z ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [habs4] at hpw
      linarith
    calc |32 * ε₁ ^ 2 * û₀ z ^ 2 - 24 * û₀ z ^ 4|
        ≤ |32 * ε₁ ^ 2 * û₀ z ^ 2| + |24 * û₀ z ^ 4| := abs_sub _ _
      _ = 32 * ε₁ ^ 2 * û₀ z ^ 2 + 24 * û₀ z ^ 4 := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 32 * ε₁ ^ 2 * (9 * ε₁ ^ 2) + 24 * (81 * ε₁ ^ 4) := by gcongr
      _ = 2232 * ε₁ ^ 4 := by ring
      _ ≤ 3000 * ε₁ ^ 4 := by gcongr; norm_num
  have hc2 : iteratedDeriv 2 Real.cos = fun z ↦ -Real.cos z := funext fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv Real.cos = fun w ↦ -Real.sin w from
      funext fun _ ↦ Real.deriv_cos]
    exact (Real.hasDerivAt_sin z).neg.deriv
  have hc4 : iteratedDeriv 4 Real.cos = Real.cos := funext fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hc2,
      show deriv (fun w ↦ -Real.cos w) = Real.sin from funext fun w ↦ by simp]
    exact congrFun Real.deriv_sin z
  have hbilin_eq :
      periodicBilinForm cosSP (floquetPencilCoeff σ k₀ Vpp 0 cosSP) =
        (k₀ ^ 4 - σ * k₀ ^ 2 + 1) * (1 / 2 : ℝ) +
          periodicInnerProd (fun z ↦ (Vpp.1 z - 1) * Real.cos z) Real.cos := by
    rw [periodicBilinForm_apply]
    have hLcos : (floquetPencilCoeff σ k₀ Vpp 0 cosSP).1 =
        fun z ↦ (k₀ ^ 4 - σ * k₀ ^ 2 + 1) * Real.cos z + (Vpp.1 z - 1) * Real.cos z :=
      funext fun z ↦ by
        rw [floquetPencilCoeff_zero_apply, hcos_fn, hc4, hc2]
        ring
    have hiv1 : IntervalIntegrable
        (fun z ↦ Real.cos z * ((k₀ ^ 4 - σ * k₀ ^ 2 + 1) * Real.cos z)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.mul (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
    have hiv2 : IntervalIntegrable
        (fun z ↦ Real.cos z * ((Vpp.1 z - 1) * Real.cos z)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.mul (((smoothPeriodic_contDiff_nat Vpp 0).continuous.sub
        continuous_const).mul Real.continuous_cos)).intervalIntegrable _ _
    rw [hcos_fn]
    change periodicInnerProd Real.cos (floquetPencilCoeff σ k₀ Vpp 0 cosSP).1 = _
    rw [hLcos, periodicInnerProd_add_right hiv1 hiv2, periodicInnerProd_smul_right,
      periodicInnerProd_cos_cos, periodicInnerProd_comm Real.cos]
  have hlin_bd :
      (4 * κ₀ ^ 2 - s₂) * (1 / 2 : ℝ) * ε₁ ^ 4 - 20 * ε₁ ^ 6 ≤
          (k₀ ^ 4 - σ * k₀ ^ 2 + 1) * (1 / 2 : ℝ) ∧
        (k₀ ^ 4 - σ * k₀ ^ 2 + 1) * (1 / 2 : ℝ) ≤
          (4 * κ₀ ^ 2 - s₂) * (1 / 2 : ℝ) * ε₁ ^ 4 + 20 * ε₁ ^ 6 := by
    have heq : k₀ ^ 4 - σ * k₀ ^ 2 + 1 =
        (4 * κ₀ ^ 2 - s₂) * ε₁ ^ 4 + (4 * κ₀ ^ 3 - 2 * κ₀ * s₂) * ε₁ ^ 6 +
          (κ₀ ^ 4 - κ₀ ^ 2 * s₂) * ε₁ ^ 8 := by
      rw [hk, hσ]; ring
    have hκ_bd : |κ₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hkap]
    have hs_bd : |s₂| ≤ 7 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hs2]
    have he8 : ε₁ ^ 8 ≤ ε₁ ^ 6 := by
      have : ε₁ ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hε_pos.le 6]
    have hrem : |(4 * κ₀ ^ 3 - 2 * κ₀ * s₂) * ε₁ ^ 6 + (κ₀ ^ 4 - κ₀ ^ 2 * s₂) * ε₁ ^ 8| ≤
        40 * ε₁ ^ 6 := by
      have h1 : |4 * κ₀ ^ 3 - 2 * κ₀ * s₂| ≤ 18 := by
        calc |4 * κ₀ ^ 3 - 2 * κ₀ * s₂| ≤ 4 * |κ₀| ^ 3 + 2 * |κ₀| * |s₂| := by
              calc |4 * κ₀ ^ 3 - 2 * κ₀ * s₂| ≤ |4 * κ₀ ^ 3| + |2 * κ₀ * s₂| := abs_sub _ _
                _ = 4 * |κ₀| ^ 3 + 2 * |κ₀| * |s₂| := by
                    rw [abs_mul, abs_mul, abs_mul, abs_pow]; norm_num
          _ ≤ 4 * 1 ^ 3 + 2 * 1 * 7 := by gcongr
          _ = 18 := by norm_num
      have h2 : |κ₀ ^ 4 - κ₀ ^ 2 * s₂| ≤ 8 := by
        calc |κ₀ ^ 4 - κ₀ ^ 2 * s₂| ≤ |κ₀| ^ 4 + |κ₀| ^ 2 * |s₂| := by
              calc |κ₀ ^ 4 - κ₀ ^ 2 * s₂| ≤ |κ₀ ^ 4| + |κ₀ ^ 2 * s₂| := abs_sub _ _
                _ = |κ₀| ^ 4 + |κ₀| ^ 2 * |s₂| := by rw [abs_mul, abs_pow, abs_pow]
          _ ≤ 1 ^ 4 + 1 ^ 2 * 7 := by gcongr
          _ = 8 := by norm_num
      calc |(4 * κ₀ ^ 3 - 2 * κ₀ * s₂) * ε₁ ^ 6 + (κ₀ ^ 4 - κ₀ ^ 2 * s₂) * ε₁ ^ 8|
          ≤ |4 * κ₀ ^ 3 - 2 * κ₀ * s₂| * ε₁ ^ 6 + |κ₀ ^ 4 - κ₀ ^ 2 * s₂| * ε₁ ^ 8 := by
            calc _ ≤ |(4 * κ₀ ^ 3 - 2 * κ₀ * s₂) * ε₁ ^ 6| + |(κ₀ ^ 4 - κ₀ ^ 2 * s₂) * ε₁ ^ 8| :=
                  abs_add_le _ _
              _ = _ := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le 6),
                    abs_of_nonneg (pow_nonneg hε_pos.le 8)]
        _ ≤ 18 * ε₁ ^ 6 + 8 * ε₁ ^ 6 := by gcongr
        _ ≤ 40 * ε₁ ^ 6 := by linarith [pow_nonneg hε_pos.le 6]
    have hrem' := abs_le.mp hrem
    rw [heq]
    constructor <;> linarith
  have hnonlin_bd :
      |periodicInnerProd (fun z ↦ (Vpp.1 z - 1) * Real.cos z) Real.cos -
          (12 * t₀ ^ 2 - (15 / 2 : ℝ) * t₀ ^ 4) * ε₁ ^ 4| ≤ 4000 * ε₁ ^ 8 := by
    let p : ℝ → ℝ := fun z ↦ Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z
    let rem : ℝ → ℝ := fun z ↦
      32 * ε₁ ^ 4 * t₀ ^ 2 * (p z ^ 2 - Real.cos z ^ 2) -
        24 * ε₁ ^ 4 * t₀ ^ 4 * (p z ^ 4 - Real.cos z ^ 4)
    have hV_split : (fun z ↦ (Vpp.1 z - 1) * Real.cos z) =
        fun z ↦
          ((32 * t₀ ^ 2 * ε₁ ^ 4) * (Real.cos z ^ 2 * Real.cos z) -
            (24 * t₀ ^ 4 * ε₁ ^ 4) * (Real.cos z ^ 4 * Real.cos z)) + rem z * Real.cos z :=
      funext fun z ↦ by
        rw [hVpp z, witnessVDerivDeriv_apply, hu₀ z]
        change (1 + 32 * ε₁ ^ 2 * (ε₁ * t₀ * p z) ^ 2 - 24 * (ε₁ * t₀ * p z) ^ 4 - 1) *
            Real.cos z = _
        dsimp [rem]
        ring
    have hp_cont : Continuous p :=
      Real.continuous_cos.add
        (continuous_const.mul ((contDiff_evalCos (perpToCosWiener w₀)).continuous.congr fun z ↦
          evalCos_perpToCosWiener w₀ z))
    have hrem_cont : Continuous rem :=
      (continuous_const.mul ((hp_cont.pow 2).sub (Real.continuous_cos.pow 2))).sub
        (continuous_const.mul ((hp_cont.pow 4).sub (Real.continuous_cos.pow 4)))
    have hp_rem : ∀ z, |rem z| ≤ 4000 * ε₁ ^ 8 := fun z ↦ by
      have he4 : ε₁ ^ 4 ≤ 1 / 100 := by
        calc ε₁ ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε_lt 4
          _ ≤ 1 / 100 := by norm_num
      have hpw : |ε₁ ^ 4 * evalCosPerp w₀ z| ≤ 2 * ε₁ ^ 4 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le 4)]
        exact (mul_le_mul_of_nonneg_left ((abs_evalCosPerp_le w₀ z).trans hw)
          (pow_nonneg hε_pos.le 4)).trans_eq (mul_comm _ _)
      have hp_bd : |p z| ≤ 2 := by
        calc |Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z|
            ≤ |Real.cos z| + |ε₁ ^ 4 * evalCosPerp w₀ z| := abs_add_le _ _
          _ ≤ 1 + 2 * ε₁ ^ 4 := by gcongr; exact Real.abs_cos_le_one _
          _ ≤ 1 + 2 * (1 / 100) := by gcongr
          _ ≤ 2 := by norm_num
      have hdiff : |p z - Real.cos z| ≤ 2 * ε₁ ^ 4 := by
        have : p z - Real.cos z = ε₁ ^ 4 * evalCosPerp w₀ z := by dsimp [p]; ring
        rwa [this]
      have hdiff2 : |p z ^ 2 - Real.cos z ^ 2| ≤ 6 * ε₁ ^ 4 := by
        have hfac : p z ^ 2 - Real.cos z ^ 2 = (p z - Real.cos z) * (p z + Real.cos z) := by ring
        have hsum : |p z + Real.cos z| ≤ 3 :=
          (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one z, hp_bd])
        rw [hfac, abs_mul]
        calc |p z - Real.cos z| * |p z + Real.cos z| ≤ (2 * ε₁ ^ 4) * 3 := by gcongr
          _ = 6 * ε₁ ^ 4 := by ring
      have hdiff4 : |p z ^ 4 - Real.cos z ^ 4| ≤ 30 * ε₁ ^ 4 := by
        have hfac : p z ^ 4 - Real.cos z ^ 4 =
            (p z ^ 2 - Real.cos z ^ 2) * (p z ^ 2 + Real.cos z ^ 2) := by ring
        have hsum : |p z ^ 2 + Real.cos z ^ 2| ≤ 5 := by
          have hpsq : |p z| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (p z), hp_bd]
          have hcsq : |Real.cos z| ^ 2 ≤ 1 := by
            nlinarith [abs_nonneg (Real.cos z), Real.abs_cos_le_one z]
          rw [sq_abs] at hpsq hcsq
          calc |p z ^ 2 + Real.cos z ^ 2| ≤ |p z ^ 2| + |Real.cos z ^ 2| := abs_add_le _ _
            _ = p z ^ 2 + Real.cos z ^ 2 := by
                rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
            _ ≤ 5 := by linarith
        rw [hfac, abs_mul]
        calc |p z ^ 2 - Real.cos z ^ 2| * |p z ^ 2 + Real.cos z ^ 2| ≤ (6 * ε₁ ^ 4) * 5 := by
              gcongr
          _ = 30 * ε₁ ^ 4 := by ring
      have ht2 : t₀ ^ 2 ≤ 2 := by
        have := abs_le.mp ht; nlinarith
      have ht4 : t₀ ^ 4 ≤ 4 := by nlinarith [sq_nonneg t₀]
      have hpos1 : (0 : ℝ) ≤ 32 * ε₁ ^ 4 * t₀ ^ 2 := by positivity
      have hpos2 : (0 : ℝ) ≤ 24 * ε₁ ^ 4 * t₀ ^ 4 := by positivity
      calc |rem z|
          ≤ |32 * ε₁ ^ 4 * t₀ ^ 2 * (p z ^ 2 - Real.cos z ^ 2)| +
              |24 * ε₁ ^ 4 * t₀ ^ 4 * (p z ^ 4 - Real.cos z ^ 4)| := abs_sub _ _
        _ = 32 * ε₁ ^ 4 * t₀ ^ 2 * |p z ^ 2 - Real.cos z ^ 2| +
              24 * ε₁ ^ 4 * t₀ ^ 4 * |p z ^ 4 - Real.cos z ^ 4| := by
            rw [abs_mul (32 * ε₁ ^ 4 * t₀ ^ 2), abs_mul (24 * ε₁ ^ 4 * t₀ ^ 4),
              abs_of_nonneg hpos1, abs_of_nonneg hpos2]
        _ ≤ 32 * ε₁ ^ 4 * 2 * (6 * ε₁ ^ 4) + 24 * ε₁ ^ 4 * 4 * (30 * ε₁ ^ 4) := by gcongr
        _ = 3264 * ε₁ ^ 8 := by ring
        _ ≤ 4000 * ε₁ ^ 8 := by gcongr; norm_num
    let main : ℝ → ℝ := fun z ↦
      (32 * t₀ ^ 2 * ε₁ ^ 4) * (Real.cos z ^ 2 * Real.cos z) -
        (24 * t₀ ^ 4 * ε₁ ^ 4) * (Real.cos z ^ 4 * Real.cos z)
    have hmain_cont : Continuous main :=
      (continuous_const.mul ((Real.continuous_cos.pow 2).mul Real.continuous_cos)).sub
        (continuous_const.mul ((Real.continuous_cos.pow 4).mul Real.continuous_cos))
    have hiv_main : IntervalIntegrable (fun z ↦ main z * Real.cos z) volume 0 (2 * Real.pi) :=
      (hmain_cont.mul Real.continuous_cos).intervalIntegrable _ _
    have hiv_rem : IntervalIntegrable (fun z ↦ rem z * Real.cos z * Real.cos z)
        volume 0 (2 * Real.pi) :=
      ((hrem_cont.mul Real.continuous_cos).mul Real.continuous_cos).intervalIntegrable _ _
    have hiv_p1 : IntervalIntegrable
        (fun z ↦ (32 * t₀ ^ 2 * ε₁ ^ 4) * (Real.cos z ^ 2 * Real.cos z) * Real.cos z)
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul ((Real.continuous_cos.pow 2).mul Real.continuous_cos)).mul
        Real.continuous_cos).intervalIntegrable _ _
    have hiv_p2 : IntervalIntegrable
        (fun z ↦ (-(24 * t₀ ^ 4 * ε₁ ^ 4)) * (Real.cos z ^ 4 * Real.cos z) * Real.cos z)
        volume 0 (2 * Real.pi) :=
      ((continuous_const.mul ((Real.continuous_cos.pow 4).mul Real.continuous_cos)).mul
        Real.continuous_cos).intervalIntegrable _ _
    have hsplit_ip :
        periodicInnerProd (fun z ↦ (Vpp.1 z - 1) * Real.cos z) Real.cos =
          (12 * t₀ ^ 2 - (15 / 2 : ℝ) * t₀ ^ 4) * ε₁ ^ 4 +
            periodicInnerProd (fun z ↦ rem z * Real.cos z) Real.cos := by
      rw [hV_split, periodicInnerProd_add_left hiv_main hiv_rem]
      have hmain_eq : periodicInnerProd main Real.cos =
          (12 * t₀ ^ 2 - (15 / 2 : ℝ) * t₀ ^ 4) * ε₁ ^ 4 := by
        have hfn : main = fun z ↦
            (32 * t₀ ^ 2 * ε₁ ^ 4) * (Real.cos z ^ 2 * Real.cos z) +
              (-(24 * t₀ ^ 4 * ε₁ ^ 4)) * (Real.cos z ^ 4 * Real.cos z) := funext fun z ↦ by
          dsimp [main]; ring
        rw [hfn, periodicInnerProd_add_left hiv_p1 hiv_p2, periodicInnerProd_smul_left,
          periodicInnerProd_smul_left]
        have h4 : periodicInnerProd (fun z ↦ Real.cos z ^ 2 * Real.cos z) Real.cos = 3 / 8 := by
          have heq : periodicInnerProd (fun z ↦ Real.cos z ^ 2 * Real.cos z) Real.cos =
              periodicInnerProd (fun z ↦ Real.cos z ^ 2) (fun z ↦ Real.cos z ^ 2) := by
            simp only [periodicInnerProd_apply]
            congr 1
            refine intervalIntegral.integral_congr fun z _ ↦ by ring
          rw [heq, periodicInnerProd_cos_pow4]
        have h6 : periodicInnerProd (fun z ↦ Real.cos z ^ 4 * Real.cos z) Real.cos = 5 / 16 := by
          have heq : periodicInnerProd (fun z ↦ Real.cos z ^ 4 * Real.cos z) Real.cos =
              periodicInnerProd (fun z ↦ Real.cos z ^ 3) (fun z ↦ Real.cos z ^ 3) := by
            simp only [periodicInnerProd_apply]
            congr 1
            refine intervalIntegral.integral_congr fun z _ ↦ by ring
          rw [heq, periodicInnerProd_cos_pow6]
        rw [h4, h6]; ring
      rw [hmain_eq]
    rw [hsplit_ip, add_sub_cancel_left]
    have hcs := periodicInnerProd_mul_sq_le hrem_cont Real.continuous_cos Real.continuous_cos
      (by positivity : (0 : ℝ) ≤ 4000 * ε₁ ^ 8) hp_rem
    rw [periodicInnerProd_cos_cos] at hcs
    have hsq : periodicInnerProd (fun z ↦ rem z * Real.cos z) Real.cos ^ 2 ≤
        (4000 * ε₁ ^ 8) ^ 2 := by
      nlinarith [sq_nonneg (4000 * ε₁ ^ 8)]
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 4000 * ε₁ ^ 8), sq_abs]
    exact hsq
  obtain ⟨hlead_lo, hlead_hi, hrem6, hrem8⟩ :=
    witness_cos_bounds_arith hε_pos hε_lt ht hs2 hkap
  have he4_pos : 0 < ε₁ ^ 4 := pow_pos hε_pos 4
  have hnl' := abs_le.mp hnonlin_bd
  refine ⟨hV_bd, ?_, ?_⟩
  · have hlead : (12 / 10 : ℝ) * ε₁ ^ 4 ≤
        ((4 * κ₀ ^ 2 - s₂) * (1 / 2 : ℝ) + (12 * t₀ ^ 2 - (15 / 2 : ℝ) * t₀ ^ 4)) * ε₁ ^ 4 :=
      mul_le_mul_of_nonneg_right hlead_lo he4_pos.le
    linarith
  · have hlead : ((4 * κ₀ ^ 2 - s₂) * (1 / 2 : ℝ) +
        (12 * t₀ ^ 2 - (15 / 2 : ℝ) * t₀ ^ 4)) * ε₁ ^ 4 ≤ 3 * ε₁ ^ 4 :=
      mul_le_mul_of_nonneg_right hlead_hi he4_pos.le
    linarith

/-- **Simple kernel `ker L(0) = ℝ ∙ û_z` and exact `sin`/`cos` projections** for the nonlinear
witness operator when `0 < ε₁ ≤ 1 / 1000`. -/
theorem witness_ker_floquetPencil_eq_span {ε₁ t₀ s₂ κ₀ k₀ σ : ℝ} {w₀ : CosWienerPerp}
    {û₀SP Vpp : SmoothPeriodic}
    (hε_pos : 0 < ε₁) (hε_lt : ε₁ ≤ 1 / 1000)
    (ht : |t₀ - 1| ≤ 1 / 100) (hs2 : |s₂ - 6| ≤ 1 / 10) (hkap : |κ₀ - 1 / 2| ≤ 1 / 100)
    (hk : k₀ = 1 + ε₁ ^ 2 * κ₀) (hσ : σ = 2 + ε₁ ^ 4 * s₂) (hw : ‖w₀‖ ≤ 2)
    (hu₀ : ∀ z, û₀SP.1 z = ε₁ * t₀ * (Real.cos z + ε₁ ^ 4 * evalCosPerp w₀ z))
    (hu₀_even : ∀ z, û₀SP.1 (-z) = û₀SP.1 z)
    (hVpp : ∀ z, Vpp.1 z = witnessVDerivDeriv ε₁ (û₀SP.1 z))
    (hker0 : floquetPencilCoeff σ k₀ Vpp 0 (periodicDerivOp û₀SP) = 0) :
    periodicInnerProd Real.sin (periodicDerivOp û₀SP).1 = -(1 / 2 : ℝ) * ε₁ * t₀ ∧
    periodicInnerProd Real.cos (periodicDerivOp û₀SP).1 = 0 ∧
    periodicDerivOp û₀SP ≠ 0 ∧
    LinearMap.ker (floquetPencilCoeff σ k₀ Vpp 0) =
      Submodule.span ℝ {periodicDerivOp û₀SP} := by
  let ξ₁ : SmoothPeriodic := periodicDerivOp û₀SP
  let L : SmoothPeriodic →ₗ[ℝ] SmoothPeriodic := floquetPencilCoeff σ k₀ Vpp 0
  have hcos_fn : cosSP.1 = Real.cos := funext cosSP_apply
  have hsin_fn : sinSP.1 = Real.sin := funext sinSP_apply
  have hε100 : ε₁ ≤ 1 / 100 := hε_lt.trans (by norm_num)
  obtain ⟨hV_bd, hLcos_lo, hLcos_hi⟩ := witness_cos_floquetPencil_bounds hε_pos hε100 ht hs2 hkap
    hk hσ hw hu₀ hVpp
  have hξ₁_deriv : ∀ z, ξ₁.1 z = -ε₁ * t₀ * Real.sin z +
      ε₁ ^ 5 * t₀ * deriv (evalCosPerp w₀) z := fun z ↦ by
    dsimp [ξ₁]
    rw [periodicDerivOp_apply]
    have hfn : û₀SP.1 = fun y ↦ ε₁ * t₀ * Real.cos y + ε₁ ^ 5 * t₀ * evalCosPerp w₀ y :=
      funext fun y ↦ by rw [hu₀ y]; ring
    have hw_cd : ContDiff ℝ ∞ (evalCosPerp w₀) := by
      have hev : evalCosPerp w₀ = evalCos (perpToCosWiener w₀) :=
        funext fun y ↦ (evalCos_perpToCosWiener w₀ y).symm
      rw [hev]; exact contDiff_evalCos _
    have hd1 : HasDerivAt (fun y ↦ ε₁ * t₀ * Real.cos y) (-ε₁ * t₀ * Real.sin z) z := by
      refine ((Real.hasDerivAt_cos z).const_mul (ε₁ * t₀)).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun y ↦ ε₁ ^ 5 * t₀ * evalCosPerp w₀ y)
        (ε₁ ^ 5 * t₀ * deriv (evalCosPerp w₀) z) z :=
      (((hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
        one_ne_zero z).hasDerivAt).const_mul (ε₁ ^ 5 * t₀)
    rw [hfn]
    exact (hd1.add hd2).deriv
  have hsin_ξ₁ : periodicInnerProd Real.sin ξ₁.1 = -(1 / 2 : ℝ) * ε₁ * t₀ := by
    have heval_cd : ContDiff ℝ ∞ (evalCosPerp w₀) := by
      have hev : evalCosPerp w₀ = evalCos (perpToCosWiener w₀) :=
        funext fun y ↦ (evalCos_perpToCosWiener w₀ y).symm
      rw [hev]; exact contDiff_evalCos _
    have hiv1 : IntervalIntegrable (fun z ↦ Real.sin z * (-ε₁ * t₀ * Real.sin z))
        volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.mul (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
    have hiv2 : IntervalIntegrable
        (fun z ↦ Real.sin z * (ε₁ ^ 5 * t₀ * deriv (evalCosPerp w₀) z))
        volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.mul (continuous_const.mul
        ((heval_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_deriv
          le_rfl))).intervalIntegrable _ _
    rw [show ξ₁.1 = fun z ↦ (-ε₁ * t₀) * Real.sin z +
          (ε₁ ^ 5 * t₀) * deriv (evalCosPerp w₀) z from funext fun z ↦ hξ₁_deriv z,
      periodicInnerProd_add_right hiv1 hiv2, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_sin_sin,
      periodicInnerProd_sin_deriv_evalCosPerp]
    ring
  have hcos_ξ₁ : periodicInnerProd Real.cos ξ₁.1 = 0 := by
    have hξ₁_odd : ∀ z, ξ₁.1 (-z) = -ξ₁.1 z := fun z ↦ by
      dsimp [ξ₁]
      rw [periodicDerivOp_apply, periodicDerivOp_apply]
      exact deriv_odd_of_even ((smoothPeriodic_contDiff_nat û₀SP 1).differentiable one_ne_zero)
        hu₀_even z
    have hodd' : ∀ z, Real.cos (-z) * ξ₁.1 (-z) = -(Real.cos z * ξ₁.1 z) := fun z ↦ by
      rw [Real.cos_neg, hξ₁_odd z]; ring
    have hper_prod : Function.Periodic (fun z ↦ Real.cos z * ξ₁.1 z) (2 * Real.pi) :=
      fun z ↦ by simp only [Real.cos_periodic z, smoothPeriodic_periodic ξ₁ z]
    have hc_prod : Continuous (fun z ↦ Real.cos z * ξ₁.1 z) :=
      Real.continuous_cos.mul (smoothPeriodic_contDiff_nat ξ₁ 0).continuous
    rw [periodicInnerProd_apply,
      intervalIntegral_eq_zero_of_periodic_odd hc_prod hper_prod hodd',
      mul_zero]
  have ht_pos : 0 < t₀ := by linarith [abs_le.mp ht]
  have hsin_ne : periodicInnerProd Real.sin ξ₁.1 ≠ 0 := by
    rw [hsin_ξ₁]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hε_pos.ne') ht_pos.ne'
  have hξ₁_ne : ξ₁ ≠ 0 := fun h ↦ hsin_ne (by simp [h])
  have hker_eq : LinearMap.ker L = Submodule.span ℝ {ξ₁} := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      let α : ℝ := periodicInnerProd Real.sin v.1 / periodicInnerProd Real.sin ξ₁.1
      let β : ℝ := 2 * periodicInnerProd Real.cos v.1
      let v_perp : SmoothPeriodic := v - α • ξ₁ - β • cosSP
      have hv_sin : periodicInnerProd Real.sin v_perp.1 = 0 := by
        rw [← hsin_fn, ← periodicBilinForm_apply sinSP v_perp]
        dsimp [v_perp]
        rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          periodicBilinForm_apply, periodicBilinForm_apply, periodicBilinForm_apply,
          hsin_fn, hcos_fn, show periodicInnerProd Real.sin Real.cos = 0 from
            (periodicInnerProd_comm _ _).trans periodicInnerProd_cos_sin,
          mul_zero, sub_zero]
        dsimp [α]
        field_simp [hsin_ne]
        ring
      have hv_cos : periodicInnerProd Real.cos v_perp.1 = 0 := by
        rw [← hcos_fn, ← periodicBilinForm_apply cosSP v_perp]
        dsimp [v_perp]
        rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          periodicBilinForm_apply, periodicBilinForm_apply, periodicBilinForm_apply,
          hcos_fn, hcos_ξ₁, periodicInnerProd_cos_cos]
        dsimp [β]
        ring
      have hLv_perp : L v_perp = -(β • L cosSP) := by
        dsimp [v_perp]
        rw [map_sub, map_sub, map_smul, map_smul, hv, show L ξ₁ = 0 from hker0, smul_zero,
          sub_zero, zero_sub]
      have hk2_ge1 : 1 ≤ k₀ ^ 2 := by
        have hκ_pos : 0 < κ₀ := by linarith [abs_le.mp hkap]
        have hk_ge1 : 1 ≤ k₀ := by rw [hk]; linarith [mul_pos (pow_pos hε_pos 2) hκ_pos]
        nlinarith
      have hσ_14 : |σ - 2| ≤ 1 / 4 := by
        have he4 : ε₁ ^ 4 ≤ 1 / 100 := by
          calc ε₁ ^ 4 ≤ (1 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε_lt 4
            _ ≤ 1 / 100 := by norm_num
        have hs_le : |s₂| ≤ 7 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hs2]
        rw [hσ, add_sub_cancel_left, abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le 4)]
        nlinarith
      have hV_14 : ∀ z, |Vpp.1 z - 1| ≤ 1 / 4 := fun z ↦ by
        have h1 := hV_bd z
        have he4 : ε₁ ^ 4 ≤ 1 / 1000000 := by
          calc ε₁ ^ 4 ≤ (1 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε_lt 4
            _ ≤ 1 / 1000000 := by norm_num
        linarith
      have hcoer := coercive_floquetPencil hk2_ge1 hσ_14 hV_14 hv_cos hv_sin
      have hvp_Lcos : periodicBilinForm v_perp (L cosSP) =
          -(β * periodicBilinForm cosSP (L cosSP)) := by
        have hsymm : periodicBilinForm v_perp (L cosSP) = periodicBilinForm (L v_perp) cosSP :=
          (floquetPencilCoeff_zero_symm σ k₀ Vpp v_perp cosSP).symm
        rw [hsymm, hLv_perp, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, periodicBilinForm_isSymm.eq]
      have hvp_eq : periodicBilinForm v_perp (L v_perp) =
          β ^ 2 * periodicBilinForm cosSP (L cosSP) := by
        rw [hLv_perp, map_neg, map_smul, smul_eq_mul, hvp_Lcos]
        ring
      have hvp_norm_bd : periodicInnerProd v_perp.1 v_perp.1 ≤ 20 * ε₁ ^ 4 * β ^ 2 := by
        have h1 : (1 / 2 : ℝ) * periodicInnerProd v_perp.1 v_perp.1 ≤
            β ^ 2 * periodicBilinForm cosSP (L cosSP) := by linarith
        have h2 : β ^ 2 * periodicBilinForm cosSP (L cosSP) ≤ β ^ 2 * (10 * ε₁ ^ 4) :=
          mul_le_mul_of_nonneg_left hLcos_hi (sq_nonneg β)
        linarith
      have hLcos_proj : periodicBilinForm v_perp (L cosSP) =
          periodicInnerProd (fun z ↦ (Vpp.1 z - 1) * v_perp.1 z) Real.cos := by
        have hc2 : iteratedDeriv 2 Real.cos = fun z ↦ -Real.cos z := funext fun z ↦ by
          rw [iteratedDeriv_succ, iteratedDeriv_one,
            show deriv Real.cos = fun w ↦ -Real.sin w from funext fun _ ↦ Real.deriv_cos]
          exact (Real.hasDerivAt_sin z).neg.deriv
        have hc4 : iteratedDeriv 4 Real.cos = Real.cos := funext fun z ↦ by
          rw [iteratedDeriv_succ, iteratedDeriv_succ, hc2,
            show deriv (fun w ↦ -Real.cos w) = Real.sin from funext fun w ↦ by simp]
          exact congrFun Real.deriv_sin z
        have hLcos_fn : (L cosSP).1 =
            fun z ↦ (k₀ ^ 4 - σ * k₀ ^ 2 + 1) * Real.cos z + (Vpp.1 z - 1) * Real.cos z :=
          funext fun z ↦ by
            rw [floquetPencilCoeff_zero_apply, hcos_fn, hc4, hc2]
            ring
        have hiv1 : IntervalIntegrable
            (fun z ↦ v_perp.1 z * ((k₀ ^ 4 - σ * k₀ ^ 2 + 1) * Real.cos z))
            volume 0 (2 * Real.pi) :=
          ((smoothPeriodic_contDiff_nat v_perp 0).continuous.mul
            (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
        have hiv2 : IntervalIntegrable
            (fun z ↦ v_perp.1 z * ((Vpp.1 z - 1) * Real.cos z)) volume 0 (2 * Real.pi) :=
          ((smoothPeriodic_contDiff_nat v_perp 0).continuous.mul
            (((smoothPeriodic_contDiff_nat Vpp 0).continuous.sub continuous_const).mul
              Real.continuous_cos)).intervalIntegrable _ _
        rw [periodicBilinForm_apply]
        change periodicInnerProd v_perp.1 (L cosSP).1 = _
        rw [hLcos_fn, periodicInnerProd_add_right hiv1 hiv2, periodicInnerProd_smul_right,
          periodicInnerProd_comm v_perp.1 Real.cos, hv_cos, mul_zero, zero_add]
        simp only [periodicInnerProd_apply]
        congr 1
        refine intervalIntegral.integral_congr fun z _ ↦ by ring
      have hVcont : Continuous fun z ↦ Vpp.1 z - 1 :=
        (smoothPeriodic_contDiff_nat Vpp 0).continuous.sub continuous_const
      have hcs := periodicInnerProd_mul_sq_le hVcont
        (smoothPeriodic_contDiff_nat v_perp 0).continuous Real.continuous_cos
        (by positivity : (0 : ℝ) ≤ 3000 * ε₁ ^ 4) hV_bd
      rw [← hLcos_proj, hvp_Lcos, periodicInnerProd_cos_cos] at hcs
      have he4_pos : 0 < ε₁ ^ 4 := pow_pos hε_pos 4
      have he8_pos : 0 < ε₁ ^ 8 := pow_pos hε_pos 8
      have hbeta_sq_lo : ε₁ ^ 8 * β ^ 2 ≤
          (-(β * periodicBilinForm cosSP (L cosSP))) ^ 2 := by
        have heq : (-(β * periodicBilinForm cosSP (L cosSP))) ^ 2 =
            β ^ 2 * periodicBilinForm cosSP (L cosSP) ^ 2 := by ring
        have heq2 : ε₁ ^ 8 * β ^ 2 = β ^ 2 * ε₁ ^ 8 := by ring
        rw [heq, heq2]
        exact mul_le_mul_of_nonneg_left
          (by
            calc ε₁ ^ 8 = (ε₁ ^ 4) ^ 2 := by ring
              _ ≤ periodicBilinForm cosSP (L cosSP) ^ 2 :=
                  pow_le_pow_left₀ he4_pos.le hLcos_lo 2)
          (sq_nonneg β)
      have hbeta_sq_hi :
          (3000 * ε₁ ^ 4) ^ 2 * periodicInnerProd v_perp.1 v_perp.1 * (1 / 2 : ℝ) ≤
            (1 / 4 : ℝ) * ε₁ ^ 8 * β ^ 2 := by
        have hmul1 :
            (3000 * ε₁ ^ 4) ^ 2 * periodicInnerProd v_perp.1 v_perp.1 * (1 / 2 : ℝ) ≤
              (3000 * ε₁ ^ 4) ^ 2 * (20 * ε₁ ^ 4 * β ^ 2) * (1 / 2 : ℝ) := by
          have hnn : 0 ≤ (3000 * ε₁ ^ 4) ^ 2 := sq_nonneg _
          nlinarith
        have he12 : 90000000 * ε₁ ^ 4 ≤ (1 / 4 : ℝ) := by
          have : ε₁ ^ 4 ≤ (1 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hε_pos.le hε_lt 4
          linarith
        have hmul2 :
            (3000 * ε₁ ^ 4) ^ 2 * (20 * ε₁ ^ 4 * β ^ 2) * (1 / 2 : ℝ) =
              (90000000 * ε₁ ^ 4) * (ε₁ ^ 8 * β ^ 2) := by ring
        rw [hmul2] at hmul1
        have hmul3 : (90000000 * ε₁ ^ 4) * (ε₁ ^ 8 * β ^ 2) ≤
            (1 / 4 : ℝ) * (ε₁ ^ 8 * β ^ 2) :=
          mul_le_mul_of_nonneg_right he12 (mul_nonneg he8_pos.le (sq_nonneg β))
        linarith
      have hbeta0 : β = 0 := by
        have hsq0 : ε₁ ^ 8 * β ^ 2 ≤ (1 / 4 : ℝ) * ε₁ ^ 8 * β ^ 2 := by linarith
        have hb2 : β ^ 2 ≤ 0 := by
          have : (3 / 4 : ℝ) * ε₁ ^ 8 * β ^ 2 ≤ 0 := by linarith
          nlinarith [sq_nonneg β]
        exact sq_eq_zero_iff.mp (le_antisymm hb2 (sq_nonneg β))
      have hvp_0 : periodicInnerProd v_perp.1 v_perp.1 = 0 := by
        rw [hbeta0, zero_pow two_ne_zero, mul_zero] at hvp_norm_bd
        exact le_antisymm hvp_norm_bd (periodicInnerProd_self_nonneg v_perp.1)
      have hvp_eq0 : v_perp = 0 := by
        ext1
        exact (periodicInnerProd_self_eq_zero_iff
          (smoothPeriodic_contDiff_nat v_perp 0).continuous
          (smoothPeriodic_periodic v_perp)).mp hvp_0
      have hv_eq : v = α • ξ₁ := by
        have hsub0 : v - α • ξ₁ = 0 := by
          simpa [v_perp, hbeta0, sub_zero] using hvp_eq0
        exact sub_eq_zero.mp hsub0
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hker0
  exact ⟨hsin_ξ₁, hcos_ξ₁, hξ₁_ne, hker_eq⟩

end WitnessVDerivBounds

end Papers.arxiv_2602_05680

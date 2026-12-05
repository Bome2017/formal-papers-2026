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
public import Papers.arxiv_2602_05680.ActionDerivatives
public import Papers.arxiv_2602_05680.NormalForm
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.PrimaryODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix C: Proof of `2κ = A_{kkk}` (`kappaCoeff_eq_half_actionDeriv3`)

Formalizes Appendix C (`\label{app-c}`, `(C-1)`–`(C-2)`, `L2194`) of `arXiv:2602.05680`:
1. `two_mul_kappaCoeff_eq_actionDeriv3`: proves `2 * kappaCoeff = actionDeriv3` by periodic
   integration by parts and back-substitution of `pdeParamDeriv1_derivZ_eq_zero`,
   `pdeParamDeriv2_derivZ_eq_zero`, `L(0) ξ₃ = rhs_{ξ₃}`, and `xi3DerivResidual = 0`.
2. `kappaCoeff_eq_half_actionDeriv3`: deduces `κ = (1 / 2) * A_{kkk}`.

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

section AppendixCKappa

private lemma ii_prod_kp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun z ↦ f z * g z) volume 0 (2 * Real.pi) :=
  (hf.mul hg).intervalIntegrable _ _

private lemma ii_const_prod_kp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    IntervalIntegrable (fun z ↦ f z * (c * g z)) volume 0 (2 * Real.pi) :=
  (hf.mul (continuous_const.mul hg)).intervalIntegrable _ _

private lemma ii_left_const_kp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    IntervalIntegrable (fun z ↦ (c * f z) * g z) volume 0 (2 * Real.pi) :=
  ((continuous_const.mul hf).mul hg).intervalIntegrable _ _

private lemma ii_mul_add_kp {a b c : ℝ → ℝ}
    (hab : IntervalIntegrable (fun z ↦ a z * b z) volume 0 (2 * Real.pi))
    (hac : IntervalIntegrable (fun z ↦ a z * c z) volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun z ↦ a z * (b z + c z)) volume 0 (2 * Real.pi) := by
  rw [show (fun z ↦ a z * (b z + c z)) = fun z ↦ a z * b z + a z * c z from
    funext fun z ↦ mul_add _ _ _]
  exact hab.add hac

private lemma ii_add_mul_kp {a b c : ℝ → ℝ}
    (hac : IntervalIntegrable (fun z ↦ a z * c z) volume 0 (2 * Real.pi))
    (hbc : IntervalIntegrable (fun z ↦ b z * c z) volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun z ↦ (a z + b z) * c z) volume 0 (2 * Real.pi) := by
  rw [show (fun z ↦ (a z + b z) * c z) = fun z ↦ a z * c z + b z * c z from
    funext fun z ↦ add_mul _ _ _]
  exact hac.add hbc

private lemma familyMixedDeriv_deriv_iteratedDeriv_kp {n m r : ℕ} (û : ℝ → ℝ → ℝ)
    (k z : ℝ) :
    iteratedDeriv r (familyMixedDeriv û n m k) z = familyMixedDeriv û n (m + r) k z := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ',
      show deriv (familyMixedDeriv û n m k) = familyMixedDeriv û n (m + 1) k from
        funext fun w ↦ (familyMixedDeriv_succ_snd û n m k w).symm,
      ih, show m + 1 + r = m + (r + 1) by omega]

/-- **Appendix C (`(C-1)`–`(C-2)`, `L2194`)**: `2 * κ = A_{kkk}` for the cubic normal-form
coefficient `kappaCoeff`, holding for any smooth solution family of `(3.2)` with
`L(0) ξ₃ = rhs_{ξ₃}` and `xi3DerivResidual = 0`. -/
theorem two_mul_kappaCoeff_eq_actionDeriv3 {σ k₀ : ℝ} {V' V'' V''' V'''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4c : Continuous V'''')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {ξ₃ ξ₃k : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0) :
    2 * kappaCoeff σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1 = actionDeriv3 σ k₀ û := by
  let sl (n m : ℕ) := contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
    (r := 5) (n := n) (m := m) le_rfl
  have hu6 : ContDiffOn ℝ (6 : ℕ) (Function.uncurry û) (I ×ˢ Set.univ) := hu.of_le (by simp)
  have hV2c : Continuous fun z ↦ V'' (û k₀ z) :=
    (continuous_iff_continuousAt.2 fun y ↦ (hV2 y).continuousAt).comp
      (contDiff_slice_fst hk hu).continuous
  have hV3c : Continuous V''' := continuous_iff_continuousAt.2 fun y ↦ (hV3 y).continuousAt
  have hV3uc : Continuous fun z ↦ V''' (û k₀ z) := hV3c.comp (contDiff_slice_fst hk hu).continuous
  have hV4uc : Continuous fun z ↦ V'''' (û k₀ z) := hV4c.comp (contDiff_slice_fst hk hu).continuous
  have hξ3_4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξk_4 := smoothPeriodic_contDiff_nat ξ₃k 4
  have hξ3_per := smoothPeriodic_periodic ξ₃
  have hξk_per := smoothPeriodic_periodic ξ₃k
  have cK : Continuous fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃k.1 z +
      2 * σ * k₀ * iteratedDeriv 2 ξ₃k.1 z +
      V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃k.1 z :=
    ((continuous_const.mul (hξk_4.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (hξk_4.continuous_iteratedDeriv 2 (by norm_num)))).add
      ((hV3uc.mul (sl 1 0).continuous).mul hξk_4.continuous)
  have c3 : Continuous fun z ↦ 6 * k₀ ^ 2 * iteratedDeriv 4 ξ₃.1 z + σ * iteratedDeriv 2 ξ₃.1 z +
      ((1 / 2 : ℝ) * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * ξ₃.1 z +
        (1 / 2 : ℝ) * V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * ξ₃.1 z) :=
    ((continuous_const.mul (hξ3_4.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 2 (by norm_num)))).add
      ((((continuous_const.mul hV4uc).mul ((sl 1 0).continuous.pow 2)).mul hξ3_4.continuous).add
        (((continuous_const.mul hV3uc).mul (sl 2 0).continuous).mul hξ3_4.continuous))
  have cU : Continuous fun z ↦ 2 * k₀ ^ 3 * familyMixedDeriv û 3 3 k₀ z +
      15 * k₀ ^ 2 * familyMixedDeriv û 2 3 k₀ z + 24 * k₀ * familyMixedDeriv û 1 3 k₀ z +
      6 * familyMixedDeriv û 0 3 k₀ z + σ * k₀ * familyMixedDeriv û 3 1 k₀ z +
      (5 / 2 : ℝ) * σ * familyMixedDeriv û 2 1 k₀ z :=
    (((((continuous_const.mul (sl 3 3).continuous).add
      (continuous_const.mul (sl 2 3).continuous)).add
      (continuous_const.mul (sl 1 3).continuous)).add
      (continuous_const.mul (sl 0 3).continuous)).add
      (continuous_const.mul (sl 3 1).continuous)).add
      (continuous_const.mul (sl 2 1).continuous)
  have hup_eq : normalFormUpsilon σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1 = fun z ↦
      (2 * k₀ ^ 3 * familyMixedDeriv û 3 3 k₀ z + 15 * k₀ ^ 2 * familyMixedDeriv û 2 3 k₀ z +
        24 * k₀ * familyMixedDeriv û 1 3 k₀ z + 6 * familyMixedDeriv û 0 3 k₀ z +
        σ * k₀ * familyMixedDeriv û 3 1 k₀ z + (5 / 2 : ℝ) * σ * familyMixedDeriv û 2 1 k₀ z) +
      (4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃k.1 z + 2 * σ * k₀ * iteratedDeriv 2 ξ₃k.1 z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃k.1 z) +
      (6 * k₀ ^ 2 * iteratedDeriv 4 ξ₃.1 z + σ * iteratedDeriv 2 ξ₃.1 z +
        ((1 / 2 : ℝ) * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * ξ₃.1 z +
          (1 / 2 : ℝ) * V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * ξ₃.1 z)) :=
    funext fun z ↦ by simp only [normalFormUpsilon_apply]; ring
  have hK_pair : 2 * periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃k.1 z + 2 * σ * k₀ * iteratedDeriv 2 ξ₃k.1 z +
          V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃k.1 z) =
      -2 * periodicInnerProd (familyMixedDeriv û 1 1 k₀) (xi3ForcingParamDeriv σ k₀ û) +
      periodicInnerProd (fun z ↦ 8 * k₀ ^ 3 * familyMixedDeriv û 1 5 k₀ z +
        4 * σ * k₀ * familyMixedDeriv û 1 3 k₀ z +
        2 * V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 1 1 k₀ z) ξ₃.1 := by
    have i4 := ii_const_prod_kp (sl 0 1).continuous
      (hξk_4.continuous_iteratedDeriv 4 le_rfl) (4 * k₀ ^ 3)
    have i2 := ii_const_prod_kp (sl 0 1).continuous
      (hξk_4.continuous_iteratedDeriv 2 (by norm_num)) (2 * σ * k₀)
    have iV' : IntervalIntegrable (fun z ↦ familyMixedDeriv û 0 1 k₀ z *
        (V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃k.1 z)) volume 0 (2 * Real.pi) :=
      ((sl 0 1).continuous.mul
        ((hV3uc.mul (sl 1 0).continuous).mul hξk_4.continuous)).intervalIntegrable _ _
    have hL11 : (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 0 5 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 0 3 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 0 1 k₀ z) =
        fun z ↦ -rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 1 k₀) z := funext fun z ↦ by
      have h0 := pdeParamDeriv1_derivZ_eq_zero hI hk hu hV1 hV2 hres z; linarith
    have l05 := ii_left_const_kp (sl 0 5).continuous hξk_4.continuous (4 * k₀ ^ 3)
    have l03 := ii_left_const_kp (sl 0 3).continuous hξk_4.continuous (2 * σ * k₀)
    have lV : IntervalIntegrable (fun z ↦ (V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z *
        familyMixedDeriv û 0 1 k₀ z) * ξ₃k.1 z) volume 0 (2 * Real.pi) :=
      (((hV3uc.mul (sl 1 0).continuous).mul (sl 0 1).continuous).mul
        hξk_4.continuous).intervalIntegrable _ _
    have hVswap : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
          (fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃k.1 z) =
        periodicInnerProd (fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z *
          familyMixedDeriv û 0 1 k₀ z) ξ₃k.1 := by
      simp only [periodicInnerProd_apply]
      exact congrArg (Real.pi⁻¹ * 2⁻¹ * ·) (intervalIntegral.integral_congr fun z _ ↦ by ring)
    rw [periodicInnerProd_add_right (ii_mul_add_kp i4 i2) iV', periodicInnerProd_add_right i4 i2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      ← periodicInnerProd_iteratedDeriv4_left (familyMixedDeriv_periodic hI hper 0 1 hk)
        hξk_per ((sl 0 1).of_le (by norm_num)) hξk_4,
      ← periodicInnerProd_iteratedDeriv2_left (familyMixedDeriv_periodic hI hper 0 1 hk)
        hξk_per ((sl 0 1).of_le (by norm_num)) (hξk_4.of_le (by norm_num)),
      show iteratedDeriv 4 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 5 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_kp û k₀ z,
      show iteratedDeriv 2 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 3 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_kp û k₀ z,
      hVswap, ← periodicInnerProd_smul_left, ← periodicInnerProd_smul_left,
      ← periodicInnerProd_add_left l05 l03, ← periodicInnerProd_add_left (ii_add_mul_kp l05 l03) lV,
      show (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 0 5 k₀ z +
          2 * σ * k₀ * familyMixedDeriv û 0 3 k₀ z +
          V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 0 1 k₀ z) =
        fun z ↦ (4 * k₀ ^ 3 * familyMixedDeriv û 0 5 k₀ z +
          2 * σ * k₀ * familyMixedDeriv û 0 3 k₀ z) +
          V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 0 1 k₀ z from rfl,
      show (fun z ↦ (4 * k₀ ^ 3 * familyMixedDeriv û 0 5 k₀ z +
          2 * σ * k₀ * familyMixedDeriv û 0 3 k₀ z) +
          V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 0 1 k₀ z) =
        fun z ↦ -rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 1 k₀) z from hL11,
      periodicInnerProd_neg_left,
      periodicInnerProd_rescaledLinOp_comm (familyMixedDeriv_periodic hI hper 1 1 hk)
        hξk_per ((sl 1 1).of_le (by norm_num)) hξk_4 hV2c]
    have hLξk : rescaledLinOp σ k₀ V'' (û k₀) ξ₃k.1 = fun z ↦ xi3ForcingParamDeriv σ k₀ û z -
        (4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃.1 z + 2 * σ * k₀ * iteratedDeriv 2 ξ₃.1 z +
          V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z) := funext fun z ↦ by
      have h0 := hξ₃k z; rw [xi3DerivResidual_apply] at h0; linarith
    have hcP : Continuous (xi3ForcingParamDeriv σ k₀ û) := by
      simp only [xi3ForcingParamDeriv_def]
      exact ((((continuous_const.mul (sl 2 3).continuous).add
        (continuous_const.mul (sl 1 3).continuous)).add
        (continuous_const.mul (sl 0 3).continuous)).add
        (continuous_const.mul (sl 2 1).continuous)).add
        (continuous_const.mul (sl 1 1).continuous) |>.neg
    have hcQ : Continuous fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃.1 z +
        2 * σ * k₀ * iteratedDeriv 2 ξ₃.1 z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z :=
      ((continuous_const.mul (hξ3_4.continuous_iteratedDeriv 4 le_rfl)).add
        (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 2 (by norm_num)))).add
        ((hV3uc.mul (sl 1 0).continuous).mul hξ3_4.continuous)
    rw [hLξk, periodicInnerProd_sub_right (ii_prod_kp (sl 1 1).continuous hcP)
      (ii_prod_kp (sl 1 1).continuous hcQ)]
    have m4 := ii_const_prod_kp (sl 1 1).continuous (hξ3_4.continuous_iteratedDeriv 4 le_rfl)
      (4 * k₀ ^ 3)
    have m2 := ii_const_prod_kp (sl 1 1).continuous
      (hξ3_4.continuous_iteratedDeriv 2 (by norm_num)) (2 * σ * k₀)
    have mV' : IntervalIntegrable (fun z ↦ familyMixedDeriv û 1 1 k₀ z *
        (V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z)) volume 0 (2 * Real.pi) :=
      ((sl 1 1).continuous.mul
        ((hV3uc.mul (sl 1 0).continuous).mul hξ3_4.continuous)).intervalIntegrable _ _
    have n4 := ii_left_const_kp (sl 1 5).continuous hξ3_4.continuous (8 * k₀ ^ 3)
    have n2 := ii_left_const_kp (sl 1 3).continuous hξ3_4.continuous (4 * σ * k₀)
    have nV : IntervalIntegrable (fun z ↦ (2 * V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z *
        familyMixedDeriv û 1 1 k₀ z) * ξ₃.1 z) volume 0 (2 * Real.pi) :=
      ((((continuous_const.mul hV3uc).mul (sl 1 0).continuous).mul (sl 1 1).continuous).mul
        hξ3_4.continuous).intervalIntegrable _ _
    have hVswap2 : periodicInnerProd (familyMixedDeriv û 1 1 k₀)
          (fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z) =
        periodicInnerProd (fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z *
          familyMixedDeriv û 1 1 k₀ z) ξ₃.1 := by
      simp only [periodicInnerProd_apply]
      exact congrArg (Real.pi⁻¹ * 2⁻¹ * ·) (intervalIntegral.integral_congr fun z _ ↦ by ring)
    rw [periodicInnerProd_add_right (ii_mul_add_kp m4 m2) mV',
      periodicInnerProd_add_right m4 m2, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right,
      ← periodicInnerProd_iteratedDeriv4_left (familyMixedDeriv_periodic hI hper 1 1 hk)
        hξ3_per ((sl 1 1).of_le (by norm_num)) hξ3_4,
      ← periodicInnerProd_iteratedDeriv2_left (familyMixedDeriv_periodic hI hper 1 1 hk)
        hξ3_per ((sl 1 1).of_le (by norm_num)) (hξ3_4.of_le (by norm_num)),
      show iteratedDeriv 4 (familyMixedDeriv û 1 1 k₀) = familyMixedDeriv û 1 5 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_kp û k₀ z,
      show iteratedDeriv 2 (familyMixedDeriv û 1 1 k₀) = familyMixedDeriv û 1 3 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_kp û k₀ z,
      hVswap2,
      periodicInnerProd_add_left (ii_add_mul_kp n4 n2) nV,
      periodicInnerProd_add_left n4 n2,
      periodicInnerProd_smul_left, periodicInnerProd_smul_left,
      show (fun z ↦ 2 * V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z *
          familyMixedDeriv û 1 1 k₀ z) =
        fun z ↦ 2 * (V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z *
          familyMixedDeriv û 1 1 k₀ z) from funext fun z ↦ by ring,
      periodicInnerProd_smul_left]
    ring
  have h3_pair : 2 * periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ 6 * k₀ ^ 2 * iteratedDeriv 4 ξ₃.1 z + σ * iteratedDeriv 2 ξ₃.1 z +
          ((1 / 2 : ℝ) * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * ξ₃.1 z +
            (1 / 2 : ℝ) * V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * ξ₃.1 z)) =
      periodicInnerProd (fun z ↦ 12 * k₀ ^ 2 * familyMixedDeriv û 0 5 k₀ z +
        2 * σ * familyMixedDeriv û 0 3 k₀ z +
        V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * familyMixedDeriv û 0 1 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * familyMixedDeriv û 0 1 k₀ z) ξ₃.1 := by
    have i4 := ii_const_prod_kp (sl 0 1).continuous
      (hξ3_4.continuous_iteratedDeriv 4 le_rfl) (6 * k₀ ^ 2)
    have i2 := ii_const_prod_kp (sl 0 1).continuous
      (hξ3_4.continuous_iteratedDeriv 2 (by norm_num)) σ
    have iV4 : IntervalIntegrable (fun z ↦ familyMixedDeriv û 0 1 k₀ z *
        ((1 / 2 : ℝ) * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * ξ₃.1 z))
        volume 0 (2 * Real.pi) :=
      ((sl 0 1).continuous.mul
        (((continuous_const.mul hV4uc).mul ((sl 1 0).continuous.pow 2)).mul
          hξ3_4.continuous)).intervalIntegrable _ _
    have iV3 : IntervalIntegrable (fun z ↦ familyMixedDeriv û 0 1 k₀ z *
        ((1 / 2 : ℝ) * V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * ξ₃.1 z))
        volume 0 (2 * Real.pi) :=
      ((sl 0 1).continuous.mul
        (((continuous_const.mul hV3uc).mul (sl 2 0).continuous).mul
          hξ3_4.continuous)).intervalIntegrable _ _
    have p1 := ii_left_const_kp (sl 0 5).continuous hξ3_4.continuous (12 * k₀ ^ 2)
    have p2 := ii_left_const_kp (sl 0 3).continuous hξ3_4.continuous (2 * σ)
    have p3 : IntervalIntegrable (fun z ↦ (V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 *
        familyMixedDeriv û 0 1 k₀ z) * ξ₃.1 z) volume 0 (2 * Real.pi) :=
      (((hV4uc.mul ((sl 1 0).continuous.pow 2)).mul (sl 0 1).continuous).mul
        hξ3_4.continuous).intervalIntegrable _ _
    have p4 : IntervalIntegrable (fun z ↦ (V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z *
        familyMixedDeriv û 0 1 k₀ z) * ξ₃.1 z) volume 0 (2 * Real.pi) :=
      (((hV3uc.mul (sl 2 0).continuous).mul (sl 0 1).continuous).mul
        hξ3_4.continuous).intervalIntegrable _ _
    have hswap : ∀ f : ℝ → ℝ, periodicInnerProd (familyMixedDeriv û 0 1 k₀)
          (fun z ↦ (1 / 2 : ℝ) * f z * ξ₃.1 z) =
        (1 / 2 : ℝ) * periodicInnerProd (fun z ↦ f z * familyMixedDeriv û 0 1 k₀ z) ξ₃.1 :=
      fun f ↦ by
        simp only [periodicInnerProd_apply, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun z _ ↦ by ring
    rw [periodicInnerProd_add_right (ii_mul_add_kp i4 i2) (ii_mul_add_kp iV4 iV3),
      periodicInnerProd_add_right i4 i2, periodicInnerProd_add_right iV4 iV3,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      ← periodicInnerProd_iteratedDeriv4_left (familyMixedDeriv_periodic hI hper 0 1 hk)
        hξ3_per ((sl 0 1).of_le (by norm_num)) hξ3_4,
      ← periodicInnerProd_iteratedDeriv2_left (familyMixedDeriv_periodic hI hper 0 1 hk)
        hξ3_per ((sl 0 1).of_le (by norm_num)) (hξ3_4.of_le (by norm_num)),
      show iteratedDeriv 4 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 5 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_kp û k₀ z,
      show iteratedDeriv 2 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 3 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_kp û k₀ z,
      show (fun z ↦ (1 / 2 : ℝ) * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * ξ₃.1 z) =
        fun z ↦ (1 / 2 : ℝ) * (V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) * ξ₃.1 z from
        funext fun z ↦ by ring,
      show (fun z ↦ (1 / 2 : ℝ) * V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * ξ₃.1 z) =
        fun z ↦ (1 / 2 : ℝ) * (V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z) * ξ₃.1 z from
        funext fun z ↦ by ring,
      hswap _, hswap _,
      periodicInnerProd_add_left (ii_add_mul_kp (ii_add_mul_kp p1 p2) p3) p4,
      periodicInnerProd_add_left (ii_add_mul_kp p1 p2) p3,
      periodicInnerProd_add_left p1 p2,
      periodicInnerProd_smul_left, periodicInnerProd_smul_left]
    ring
  have hL21 : (fun z ↦ (8 * k₀ ^ 3 * familyMixedDeriv û 1 5 k₀ z +
        4 * σ * k₀ * familyMixedDeriv û 1 3 k₀ z +
        2 * V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 1 1 k₀ z) +
      (12 * k₀ ^ 2 * familyMixedDeriv û 0 5 k₀ z + 2 * σ * familyMixedDeriv û 0 3 k₀ z +
        V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * familyMixedDeriv û 0 1 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * familyMixedDeriv û 0 1 k₀ z)) =
      fun z ↦ -rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 2 1 k₀) z := funext fun z ↦ by
    have h0 := pdeParamDeriv2_derivZ_eq_zero hI hk hu hV1 hV2 hV3 hres z; linarith
  have hK3_sum :
      periodicInnerProd (fun z ↦ 8 * k₀ ^ 3 * familyMixedDeriv û 1 5 k₀ z +
        4 * σ * k₀ * familyMixedDeriv û 1 3 k₀ z +
        2 * V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 1 1 k₀ z) ξ₃.1 +
      periodicInnerProd (fun z ↦ 12 * k₀ ^ 2 * familyMixedDeriv û 0 5 k₀ z +
        2 * σ * familyMixedDeriv û 0 3 k₀ z +
        V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * familyMixedDeriv û 0 1 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * familyMixedDeriv û 0 1 k₀ z) ξ₃.1 =
      -periodicInnerProd (familyMixedDeriv û 2 1 k₀) (xi3Forcing σ k₀ û) := by
    have ha : Continuous fun z ↦ 8 * k₀ ^ 3 * familyMixedDeriv û 1 5 k₀ z +
        4 * σ * k₀ * familyMixedDeriv û 1 3 k₀ z +
        2 * V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 1 1 k₀ z :=
      ((continuous_const.mul (sl 1 5).continuous).add
        (continuous_const.mul (sl 1 3).continuous)).add
        (((continuous_const.mul hV3uc).mul (sl 1 0).continuous).mul (sl 1 1).continuous)
    have hb : Continuous fun z ↦ 12 * k₀ ^ 2 * familyMixedDeriv û 0 5 k₀ z +
        2 * σ * familyMixedDeriv û 0 3 k₀ z +
        V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * familyMixedDeriv û 0 1 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * familyMixedDeriv û 0 1 k₀ z :=
      (((continuous_const.mul (sl 0 5).continuous).add
        (continuous_const.mul (sl 0 3).continuous)).add
        ((hV4uc.mul ((sl 1 0).continuous.pow 2)).mul (sl 0 1).continuous)).add
        ((hV3uc.mul (sl 2 0).continuous).mul (sl 0 1).continuous)
    rw [← periodicInnerProd_add_left (ii_prod_kp ha hξ3_4.continuous)
        (ii_prod_kp hb hξ3_4.continuous),
      hL21, periodicInnerProd_neg_left,
      periodicInnerProd_rescaledLinOp_comm (familyMixedDeriv_periodic hI hper 2 1 hk) hξ3_per
        ((sl 2 1).of_le (by norm_num)) hξ3_4 hV2c,
      show rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 = xi3Forcing σ k₀ û from funext hξ₃]
  have ibp_sym : ∀ {n₁ m₁ n₂ m₂ : ℕ}, n₁ + m₁ + 1 ≤ 6 → n₂ + m₂ + 1 ≤ 6 →
      periodicInnerProd (familyMixedDeriv û n₁ m₁ k₀) (familyMixedDeriv û n₂ (m₂ + 1) k₀) =
        -periodicInnerProd (familyMixedDeriv û n₁ (m₁ + 1) k₀) (familyMixedDeriv û n₂ m₂ k₀) :=
    fun h1 h2 ↦ periodicInnerProd_familyMixedDeriv_deriv_right hI hk hu6 hper h1 h2
  have h21_F : -periodicInnerProd (familyMixedDeriv û 2 1 k₀) (xi3Forcing σ k₀ û) =
      -4 * k₀ ^ 3 * periodicInnerProd (familyMixedDeriv û 2 2 k₀) (familyMixedDeriv û 1 2 k₀) -
      6 * k₀ ^ 2 * periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 2 2 k₀) +
      2 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 1 1 k₀) (familyMixedDeriv û 2 1 k₀) +
      σ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 1 k₀) := by
    have i1 := ii_const_prod_kp (sl 2 1).continuous (sl 1 3).continuous (4 * k₀ ^ 3)
    have i2 := ii_const_prod_kp (sl 2 1).continuous (sl 0 3).continuous (6 * k₀ ^ 2)
    have i3 := ii_const_prod_kp (sl 2 1).continuous (sl 1 1).continuous (2 * σ * k₀)
    have i4 := ii_const_prod_kp (sl 2 1).continuous (sl 0 1).continuous σ
    rw [xi3Forcing_def, periodicInnerProd_neg_right, neg_neg,
      show (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 1 3 k₀ z +
          6 * k₀ ^ 2 * familyMixedDeriv û 0 3 k₀ z +
          2 * σ * k₀ * familyMixedDeriv û 1 1 k₀ z + σ * familyMixedDeriv û 0 1 k₀ z) =
        fun z ↦ ((4 * k₀ ^ 3 * familyMixedDeriv û 1 3 k₀ z +
          6 * k₀ ^ 2 * familyMixedDeriv û 0 3 k₀ z) +
          2 * σ * k₀ * familyMixedDeriv û 1 1 k₀ z) + σ * familyMixedDeriv û 0 1 k₀ z from
        funext fun z ↦ by ring,
      periodicInnerProd_add_right (ii_mul_add_kp (ii_mul_add_kp i1 i2) i3) i4,
      periodicInnerProd_add_right (ii_mul_add_kp i1 i2) i3, periodicInnerProd_add_right i1 i2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right,
      ibp_sym (n₁ := 2) (m₁ := 1) (n₂ := 1) (m₂ := 2) (by omega) (by omega),
      ibp_sym (n₁ := 2) (m₁ := 1) (n₂ := 0) (m₂ := 2) (by omega) (by omega),
      periodicInnerProd_comm (familyMixedDeriv û 2 2 k₀) (familyMixedDeriv û 0 2 k₀),
      periodicInnerProd_comm (familyMixedDeriv û 2 1 k₀) (familyMixedDeriv û 1 1 k₀),
      periodicInnerProd_comm (familyMixedDeriv û 2 1 k₀) (familyMixedDeriv û 0 1 k₀)]
    ring
  have h11_P : -2 * periodicInnerProd (familyMixedDeriv û 1 1 k₀) (xi3ForcingParamDeriv σ k₀ û) =
      -8 * k₀ ^ 3 * periodicInnerProd (familyMixedDeriv û 2 2 k₀) (familyMixedDeriv û 1 2 k₀) -
      36 * k₀ ^ 2 * periodicInnerProd (familyMixedDeriv û 1 2 k₀) (familyMixedDeriv û 1 2 k₀) -
      24 * k₀ * periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 1 2 k₀) +
      4 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 1 1 k₀) (familyMixedDeriv û 2 1 k₀) +
      6 * σ * periodicInnerProd (familyMixedDeriv û 1 1 k₀) (familyMixedDeriv û 1 1 k₀) := by
    have j1 := ii_const_prod_kp (sl 1 1).continuous (sl 2 3).continuous (4 * k₀ ^ 3)
    have j2 := ii_const_prod_kp (sl 1 1).continuous (sl 1 3).continuous (18 * k₀ ^ 2)
    have j3 := ii_const_prod_kp (sl 1 1).continuous (sl 0 3).continuous (12 * k₀)
    have j4 := ii_const_prod_kp (sl 1 1).continuous (sl 2 1).continuous (2 * σ * k₀)
    have j5 := ii_const_prod_kp (sl 1 1).continuous (sl 1 1).continuous (3 * σ)
    rw [xi3ForcingParamDeriv_def, periodicInnerProd_neg_right,
      show (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 2 3 k₀ z +
          18 * k₀ ^ 2 * familyMixedDeriv û 1 3 k₀ z +
          12 * k₀ * familyMixedDeriv û 0 3 k₀ z +
          2 * σ * k₀ * familyMixedDeriv û 2 1 k₀ z + 3 * σ * familyMixedDeriv û 1 1 k₀ z) =
        fun z ↦ (((4 * k₀ ^ 3 * familyMixedDeriv û 2 3 k₀ z +
          18 * k₀ ^ 2 * familyMixedDeriv û 1 3 k₀ z) +
          12 * k₀ * familyMixedDeriv û 0 3 k₀ z) +
          2 * σ * k₀ * familyMixedDeriv û 2 1 k₀ z) + 3 * σ * familyMixedDeriv û 1 1 k₀ z from
        funext fun z ↦ by ring,
      periodicInnerProd_add_right (ii_mul_add_kp (ii_mul_add_kp (ii_mul_add_kp j1 j2) j3) j4) j5,
      periodicInnerProd_add_right (ii_mul_add_kp (ii_mul_add_kp j1 j2) j3) j4,
      periodicInnerProd_add_right (ii_mul_add_kp j1 j2) j3, periodicInnerProd_add_right j1 j2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      ibp_sym (n₁ := 1) (m₁ := 1) (n₂ := 2) (m₂ := 2) (by omega) (by omega),
      ibp_sym (n₁ := 1) (m₁ := 1) (n₂ := 1) (m₂ := 2) (by omega) (by omega),
      ibp_sym (n₁ := 1) (m₁ := 1) (n₂ := 0) (m₂ := 2) (by omega) (by omega),
      periodicInnerProd_comm (familyMixedDeriv û 1 2 k₀) (familyMixedDeriv û 2 2 k₀),
      periodicInnerProd_comm (familyMixedDeriv û 1 2 k₀) (familyMixedDeriv û 0 2 k₀)]
    ring
  have hU_exp : 2 * periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ 2 * k₀ ^ 3 * familyMixedDeriv û 3 3 k₀ z +
          15 * k₀ ^ 2 * familyMixedDeriv û 2 3 k₀ z +
          24 * k₀ * familyMixedDeriv û 1 3 k₀ z + 6 * familyMixedDeriv û 0 3 k₀ z +
          σ * k₀ * familyMixedDeriv û 3 1 k₀ z +
          (5 / 2 : ℝ) * σ * familyMixedDeriv û 2 1 k₀ z) =
      -4 * k₀ ^ 3 * periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 3 2 k₀) -
      30 * k₀ ^ 2 * periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 2 2 k₀) -
      48 * k₀ * periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 1 2 k₀) -
      12 * periodicInnerProd (familyMixedDeriv û 0 2 k₀) (familyMixedDeriv û 0 2 k₀) +
      2 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 3 1 k₀) +
      5 * σ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 1 k₀) := by
    have k1 := ii_const_prod_kp (sl 0 1).continuous (sl 3 3).continuous (2 * k₀ ^ 3)
    have k2 := ii_const_prod_kp (sl 0 1).continuous (sl 2 3).continuous (15 * k₀ ^ 2)
    have k3 := ii_const_prod_kp (sl 0 1).continuous (sl 1 3).continuous (24 * k₀)
    have k4 := ii_const_prod_kp (sl 0 1).continuous (sl 0 3).continuous 6
    have k5 := ii_const_prod_kp (sl 0 1).continuous (sl 3 1).continuous (σ * k₀)
    have k6 := ii_const_prod_kp (sl 0 1).continuous (sl 2 1).continuous ((5 / 2 : ℝ) * σ)
    rw [show (fun z ↦ 2 * k₀ ^ 3 * familyMixedDeriv û 3 3 k₀ z +
          15 * k₀ ^ 2 * familyMixedDeriv û 2 3 k₀ z +
          24 * k₀ * familyMixedDeriv û 1 3 k₀ z + 6 * familyMixedDeriv û 0 3 k₀ z +
          σ * k₀ * familyMixedDeriv û 3 1 k₀ z +
          (5 / 2 : ℝ) * σ * familyMixedDeriv û 2 1 k₀ z) = fun z ↦
        ((((2 * k₀ ^ 3 * familyMixedDeriv û 3 3 k₀ z +
          15 * k₀ ^ 2 * familyMixedDeriv û 2 3 k₀ z) +
          24 * k₀ * familyMixedDeriv û 1 3 k₀ z) +
          6 * familyMixedDeriv û 0 3 k₀ z) +
          σ * k₀ * familyMixedDeriv û 3 1 k₀ z) +
          (5 / 2 : ℝ) * σ * familyMixedDeriv û 2 1 k₀ z from funext fun z ↦ by ring,
      periodicInnerProd_add_right (ii_mul_add_kp (ii_mul_add_kp (ii_mul_add_kp (ii_mul_add_kp k1 k2)
        k3) k4) k5) k6,
      periodicInnerProd_add_right (ii_mul_add_kp (ii_mul_add_kp (ii_mul_add_kp k1 k2) k3) k4) k5,
      periodicInnerProd_add_right (ii_mul_add_kp (ii_mul_add_kp k1 k2) k3) k4,
      periodicInnerProd_add_right (ii_mul_add_kp k1 k2) k3,
      periodicInnerProd_add_right k1 k2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      ibp_sym (n₁ := 0) (m₁ := 1) (n₂ := 3) (m₂ := 2) (by omega) (by omega),
      ibp_sym (n₁ := 0) (m₁ := 1) (n₂ := 2) (m₂ := 2) (by omega) (by omega),
      ibp_sym (n₁ := 0) (m₁ := 1) (n₂ := 1) (m₂ := 2) (by omega) (by omega),
      ibp_sym (n₁ := 0) (m₁ := 1) (n₂ := 0) (m₂ := 2) (by omega) (by omega)]
    ring
  rw [kappaCoeff_apply,
    show deriv (û k₀) = familyMixedDeriv û 0 1 k₀ from
      funext fun z ↦ (familyMixedDeriv_zero_one û k₀ z).symm,
    hup_eq,
    periodicInnerProd_add_right (ii_mul_add_kp (ii_prod_kp (sl 0 1).continuous cU)
      (ii_prod_kp (sl 0 1).continuous cK)) (ii_prod_kp (sl 0 1).continuous c3),
    periodicInnerProd_add_right (ii_prod_kp (sl 0 1).continuous cU)
      (ii_prod_kp (sl 0 1).continuous cK),
    mul_add, mul_add, hK_pair, h3_pair, hU_exp,
    actionDeriv3_eq_periodicInnerProd hI hk hu6 (by omega)]
  linear_combination hK3_sum + h21_F + h11_P

/-- **Appendix C (`κ = (1/2) A_{kkk}`)**: divided-by-2 form of
`two_mul_kappaCoeff_eq_actionDeriv3`. -/
theorem kappaCoeff_eq_half_actionDeriv3 {σ k₀ : ℝ} {V' V'' V''' V'''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4c : Continuous V'''')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {ξ₃ ξ₃k : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0) :
    kappaCoeff σ k₀ V''' V'''' û ξ₃.1 ξ₃k.1 = (1 / 2 : ℝ) * actionDeriv3 σ k₀ û := by
  linarith [two_mul_kappaCoeff_eq_actionDeriv3 hI hk hu hV1 hV2 hV3 hV4c hper hres hξ₃ hξ₃k]

end AppendixCKappa

end Papers.arxiv_2602_05680

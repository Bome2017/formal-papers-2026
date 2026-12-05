module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.AppendixTheta
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.ThetaIdentities

import PaperLib.Analysis.QCalculus.RamanujanPsi11
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Three $q$-Laplace Transforms and Transform Table (§2.2, Table 1, App. A)

This module formalizes the $q$-Laplace bridge identities (Appendix A, eqs. (1288)--(1293)),
the discrete-to-continuous integral representations `\eqref{Intlamda}` and `\eqref{IntlamdaE}`
(§2.2), and all operational rules and explicit transform pairs (1)--(10) of Table 1
(`tab:qLaplace`) for `qLaplaceE`, `qLaplaceTheta`, and `qLaplaceDiscrete` in
`arXiv:2611.12688v1`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Set
open scoped Real

/-! ### Auxiliary helpers -/

section Helpers

private lemma log_q_ne_zero'' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.log q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne

private lemma qNormConst_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (qNormConst q : ℂ) ≠ 0 := by
  rw [qNormConst_def, Complex.ofReal_div, Complex.ofReal_one, one_div]
  refine inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ?_).ne')
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  nlinarith [Real.pi_pos]

private lemma ofReal_div_mem_slitPlane {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (t : ℂ) / z ∈ Complex.slitPlane := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  rw [Complex.mem_slitPlane_iff]
  rcases Complex.mem_slitPlane_iff.mp hz with hzre | hzim
  · left
    simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos ht hzre) hns
  · right
    simp only [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, zero_sub]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ht.ne' hzim) hns.ne')

private lemma qPeriodicP_ne_zero_of_slitPlane {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w : ℂ} (hw : w ∈ Complex.slitPlane) : qPeriodicP q w ≠ 0 := by
  rw [qPeriodicP_def]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact neg_ne_zero.mpr (log_q_ne_zero'' hq0 hq1)
  · exact qNormConst_ne_zero hq0 hq1
  · rw [qExpKernel_def]; exact Complex.exp_ne_zero _
  · exact qThetaFn_ne_zero_of_slitPlane hq0 hq1 hw

private lemma tsum_mul_left_of_ne_zero {α : Type*} {a : ℂ} (ha : a ≠ 0) (f : α → ℂ) :
    ∑' x, a * f x = a * ∑' x, f x := by
  by_cases hs : Summable f
  · exact hs.tsum_mul_left a
  · have hns : ¬ Summable (fun x ↦ a * f x) := fun h ↦
      hs ((h.mul_left a⁻¹).congr fun x ↦ by simp [ha])
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, mul_zero]

private lemma int_mul_pred_div_two_cast'' (n : ℤ) :
    ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hdiv : n * (n - 1) / 2 = m := by omega
  have hc : ((n * (n - 1) : ℤ) : ℂ) = ((m + m : ℤ) : ℂ) := congrArg Int.cast hm
  rw [hdiv]; push_cast at hc ⊢; linear_combination -hc / 2

private lemma nat_choose_two_cast_int (n : ℕ) :
    ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
  rw [Nat.choose_two_right, Int.natCast_ediv]
  cases n with
  | zero => simp
  | succ k => simp

private lemma integral_Ioc_inv_eq_neg_log {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (-(Real.log q : ℂ))⁻¹ * ∫ lam in Set.Ioc q 1, (lam : ℂ)⁻¹ = 1 := by
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero'' hq0 hq1
  have hreal : ∫ lam in Set.Ioc q 1, (lam : ℝ)⁻¹ = -Real.log q := by
    rw [← intervalIntegral.integral_of_le hq1.le,
      integral_inv_of_pos hq0 zero_lt_one, one_div, Real.log_inv]
  have heq : (fun lam : ℝ ↦ (lam : ℂ)⁻¹) = fun lam : ℝ ↦ ((lam⁻¹ : ℝ) : ℂ) := by
    ext lam; push_cast; rfl
  have hcomp : ∫ lam in Set.Ioc q 1, ((lam⁻¹ : ℝ) : ℂ) = ((-Real.log q : ℝ) : ℂ) := by
    rw [← hreal]
    exact integral_ofReal (𝕜 := ℂ) (f := fun lam : ℝ ↦ lam⁻¹)
  rw [heq, hcomp, Complex.ofReal_neg, inv_mul_cancel₀ (neg_ne_zero.mpr hlog_ne)]

end Helpers

/-! ### Appendix A Bridge Identities (eqs. (1288)--(1293)) -/

section AppendixABridge

/-- Appendix A eq. (1288)--(1289): bridge from `qLaplaceE` to `qLaplaceTheta` via
`qPeriodicP`. -/
theorem qLaplaceE_eq_qLaplaceTheta_mul_qPeriodicP {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (B : ℂ → ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    qLaplaceE q B z =
      (-1 / (Real.log q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          B (t : ℂ) * qPeriodicP q ((t : ℂ) / z) /
            (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ)) := by
  rw [qLaplaceE_def, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have htz : (t : ℂ) / z ∈ Complex.slitPlane := ofReal_div_mem_slitPlane ht hz
  have hθ : qThetaFn (q : ℂ) ((t : ℂ) / z) ≠ 0 := qThetaFn_ne_zero_of_slitPlane hq0 hq1 htz
  have hkt := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1 (Complex.slitPlane_ne_zero htz) hθ
  rw [kappaE_def, kappaTheta_def] at hkt
  calc (qNormConst q : ℂ) * (B (t : ℂ) * qExpKernel q ((t : ℂ) / z) / (t : ℂ))
      = B (t : ℂ) * ((qNormConst q : ℂ) * qExpKernel q ((t : ℂ) / z)) / (t : ℂ) := by ring
    _ = B (t : ℂ) * ((-1 / (Real.log q : ℂ)) / qThetaFn (q : ℂ) ((t : ℂ) / z) *
          qPeriodicP q ((t : ℂ) / z)) / (t : ℂ) := by rw [hkt]
    _ = (-1 / (Real.log q : ℂ)) * (B (t : ℂ) * qPeriodicP q ((t : ℂ) / z) /
          (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))) := by ring

/-- Appendix A eq. (1291)--(1293): bridge from `qLaplaceTheta` to `qLaplaceE` via
`qPeriodicP`. -/
theorem qLaplaceTheta_eq_qLaplaceE_div_qPeriodicP {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (B : ℂ → ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q B z =
      (qNormConst q : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ),
          B (t : ℂ) * qExpKernel q ((t : ℂ) / z) /
            (qPeriodicP q ((t : ℂ) / z) * (t : ℂ)) := by
  rw [qLaplaceTheta_def, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have htz : (t : ℂ) / z ∈ Complex.slitPlane := ofReal_div_mem_slitPlane ht hz
  have hθ : qThetaFn (q : ℂ) ((t : ℂ) / z) ≠ 0 := qThetaFn_ne_zero_of_slitPlane hq0 hq1 htz
  have hP : qPeriodicP q ((t : ℂ) / z) ≠ 0 := qPeriodicP_ne_zero_of_slitPlane hq0 hq1 htz
  have hkt := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1 (Complex.slitPlane_ne_zero htz) hθ
  rw [kappaE_def, kappaTheta_def] at hkt
  have hdiv : (-1 / (Real.log q : ℂ)) / qThetaFn (q : ℂ) ((t : ℂ) / z) =
      (qNormConst q : ℂ) * qExpKernel q ((t : ℂ) / z) / qPeriodicP q ((t : ℂ) / z) :=
    eq_div_of_mul_eq hP hkt.symm
  calc (-1 / (Real.log q : ℂ)) * (B (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ)))
      = B (t : ℂ) * ((-1 / (Real.log q : ℂ)) / qThetaFn (q : ℂ) ((t : ℂ) / z)) /
          (t : ℂ) := by ring
    _ = B (t : ℂ) * ((qNormConst q : ℂ) * qExpKernel q ((t : ℂ) / z) /
          qPeriodicP q ((t : ℂ) / z)) / (t : ℂ) := by rw [hdiv]
    _ = (qNormConst q : ℂ) * (B (t : ℂ) * qExpKernel q ((t : ℂ) / z) /
          (qPeriodicP q ((t : ℂ) / z) * (t : ℂ))) := by ring

end AppendixABridge

/-! ### Discrete-to-Continuous Representations `\eqref{Intlamda}` and `\eqref{IntlamdaE}` (§2.2) -/

section DiscreteToContinuous

private lemma iUnion_Ioc_zpow_eq_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (⋃ n : ℤ, Set.Ioc (q ^ (n + 1)) (q ^ n)) = Set.Ioi (0 : ℝ) := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨n, h1, _⟩; exact (zpow_pos hq0 (n + 1)).trans h1
  · intro ht
    have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
    let n : ℤ := ⌊Real.log t / Real.log q⌋
    have hn_le : (n : ℝ) ≤ Real.log t / Real.log q := Int.floor_le _
    have hn_lt : Real.log t / Real.log q < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul1 : ((n : ℝ) + 1) * Real.log q < Real.log t := by
      have h := mul_lt_mul_of_neg_right hn_lt hlogq
      rwa [div_mul_cancel₀ _ hlogq.ne] at h
    have hmul2 : Real.log t ≤ (n : ℝ) * Real.log q := by
      have h := mul_le_mul_of_nonpos_right hn_le hlogq.le
      rwa [div_mul_cancel₀ _ hlogq.ne] at h
    refine ⟨n, ?_, ?_⟩
    · rw [← Real.exp_log ht, show q ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log q) by
        rw [← Real.rpow_intCast q (n + 1), Real.rpow_def_of_pos hq0, mul_comm]; push_cast; rfl]
      exact Real.exp_lt_exp.mpr hmul1
    · rw [← Real.exp_log ht, show q ^ n = Real.exp ((n : ℝ) * Real.log q) by
        rw [← Real.rpow_intCast q n, Real.rpow_def_of_pos hq0, mul_comm]]
      exact Real.exp_le_exp.mpr hmul2

private lemma pairwise_disjoint_Ioc_zpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Pairwise fun i j : ℤ ↦
      Disjoint (Set.Ioc (q ^ (i + 1)) (q ^ i)) (Set.Ioc (q ^ (j + 1)) (q ^ j)) := by
  intro i j hij
  rw [Set.disjoint_iff]
  intro t ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  rcases lt_or_gt_of_ne hij with h | h
  · have hle : q ^ j ≤ q ^ (i + 1) :=
      zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
    linarith
  · have hle : q ^ i ≤ q ^ (j + 1) :=
      zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
    linarith

private lemma image_zpow_mul_Ioc {q : ℝ} (hq0 : 0 < q) (n : ℤ) :
    (fun lam : ℝ ↦ q ^ n * lam) '' Set.Ioc q 1 = Set.Ioc (q ^ (n + 1)) (q ^ n) := by
  have hqn : 0 < q ^ n := zpow_pos hq0 n
  ext t
  simp only [Set.mem_image, Set.mem_Ioc]
  constructor
  · rintro ⟨lam, ⟨hl1, hl2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · calc q ^ (n + 1) = q ^ n * q := by rw [zpow_add_one₀ hq0.ne']
        _ < q ^ n * lam := mul_lt_mul_of_pos_left hl1 hqn
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hl2 hqn.le
  · rintro ⟨ht1, ht2⟩
    refine ⟨(q ^ n)⁻¹ * t, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_inv_mul_iff₀ hqn]
      calc q ^ n * q = q ^ (n + 1) := by rw [zpow_add_one₀ hq0.ne']
        _ < t := ht1
    · rw [inv_mul_le_iff₀ hqn, mul_one]; exact ht2
    · rw [← mul_assoc, mul_inv_cancel₀ hqn.ne', one_mul]

private lemma integrable_Ioi_dyadic_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {F : ℝ → ℂ} (hInt : IntegrableOn F (Set.Ioi (0 : ℝ))) :
    let g : ℤ → ℝ → ℂ := fun n lam ↦ ((q ^ n : ℝ) : ℂ) * F (q ^ n * lam)
    (∀ n : ℤ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioc q 1))) ∧
    (∑' n : ℤ, ∫⁻ lam in Set.Ioc q 1, ‖g n lam‖ₑ) ≠ ⊤ ∧
    ∫ t in Set.Ioi (0 : ℝ), F t = ∫ lam in Set.Ioc q 1, ∑' n : ℤ, g n lam := by
  intro g
  let S : ℤ → Set ℝ := fun n ↦ Set.Ioc (q ^ (n + 1)) (q ^ n)
  have hUnion : (⋃ n : ℤ, S n) = Set.Ioi (0 : ℝ) := iUnion_Ioc_zpow_eq_Ioi hq0 hq1
  have hDisj : Pairwise fun i j : ℤ ↦ Disjoint (S i) (S j) :=
    pairwise_disjoint_Ioc_zpow hq0 hq1
  have hmeas : ∀ n : ℤ, MeasurableSet (S n) := fun _ ↦ measurableSet_Ioc
  have hSn_sub : ∀ n : ℤ, S n ⊆ Set.Ioi (0 : ℝ) := fun n t ht ↦
    (zpow_pos hq0 (n + 1)).trans ht.1
  have hInt_Sn : ∀ n : ℤ, IntegrableOn F (S n) := fun n ↦ hInt.mono_set (hSn_sub n)
  have hφ_deriv : ∀ n : ℤ, ∀ lam ∈ Set.Ioc q 1,
      HasDerivWithinAt (fun x : ℝ ↦ q ^ n * x) (q ^ n) (Set.Ioc q 1) lam := fun n lam _ ↦ by
    have h := ((hasDerivAt_id' lam).const_mul (q ^ n)).hasDerivWithinAt (s := Set.Ioc q 1)
    simpa only [mul_one] using h
  have hφ_inj : ∀ n : ℤ, Set.InjOn (fun x : ℝ ↦ q ^ n * x) (Set.Ioc q 1) :=
    fun n _ _ _ _ h ↦ mul_left_cancel₀ (zpow_ne_zero n hq0.ne') h
  have hg_int : ∀ n : ℤ, IntegrableOn (g n) (Set.Ioc q 1) := fun n ↦ by
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
      (hφ_deriv n) (hφ_inj n) F).mp
      (by simpa only [image_zpow_mul_Ioc hq0 n] using hInt_Sn n)
    refine h1.congr_fun (fun lam _ ↦ ?_) measurableSet_Ioc
    dsimp only [g]
    rw [abs_of_pos (zpow_pos hq0 n), Complex.real_smul]
  have hg_meas : ∀ n : ℤ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioc q 1)) :=
    fun n ↦ (hg_int n).aestronglyMeasurable
  have hlint_eq : ∀ n : ℤ,
      (∫⁻ lam in Set.Ioc q 1, ‖g n lam‖ₑ) = ∫⁻ t in S n, ‖F t‖ₑ := fun n ↦ by
    have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
      (hφ_deriv n) (hφ_inj n) (fun t ↦ ‖F t‖ₑ)
    rw [image_zpow_mul_Ioc hq0 n] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioc fun lam _ ↦ ?_
    dsimp [g]
    rw [abs_of_pos (zpow_pos hq0 n), eNorm_mul,
      show ‖((q ^ n : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (q ^ n) by
        rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          Complex.norm_of_nonneg (zpow_pos hq0 n).le]]
  have hlint_finite : (∑' n : ℤ, ∫⁻ lam in Set.Ioc q 1, ‖g n lam‖ₑ) ≠ ⊤ := by
    simp_rw [hlint_eq]
    rw [← lintegral_iUnion hmeas hDisj, hUnion]
    exact hInt.hasFiniteIntegral.ne
  have hint_eq : ∀ n : ℤ, ∫ t in S n, F t = ∫ lam in Set.Ioc q 1, g n lam := fun n ↦ by
    have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (hφ_deriv n) (hφ_inj n) F
    rw [image_zpow_mul_Ioc hq0 n] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioc fun lam _ ↦ ?_
    rw [abs_of_pos (zpow_pos hq0 n), Complex.real_smul]
  refine ⟨hg_meas, hlint_finite, ?_⟩
  calc ∫ t in Set.Ioi (0 : ℝ), F t
      = ∫ t in ⋃ n : ℤ, S n, F t := by rw [hUnion]
    _ = ∑' n : ℤ, ∫ t in S n, F t :=
        MeasureTheory.integral_iUnion hmeas hDisj (by rwa [hUnion])
    _ = ∑' n : ℤ, ∫ lam in Set.Ioc q 1, g n lam := tsum_congr hint_eq
    _ = ∫ lam in Set.Ioc q 1, ∑' n : ℤ, g n lam :=
        (MeasureTheory.integral_tsum hg_meas hlint_finite).symm

/-- Discrete-to-continuous representation `\eqref{Intlamda}` (§2.2):
$\mathcal{L}_{q,\theta}\{B\}(z) = (-\ln q)^{-1} \int_q^1 \mathcal{L}_{q,\lambda}\{B\}(z)
\frac{d\lambda}{\lambda}$. -/
theorem qLaplaceTheta_eq_integral_qLaplaceDiscrete {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : ℂ → ℂ} {z : ℂ} (_hz : z ∈ Complex.slitPlane)
    (hInt : IntegrableOn
      (fun t : ℝ ↦ B (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ)))
      (Set.Ioi (0 : ℝ))) :
    qLaplaceTheta q B z =
      (-1 / (Real.log q : ℂ)) *
        ∫ lam in Set.Ioc q 1, qLaplaceDiscrete q (lam : ℂ) B z / (lam : ℂ) := by
  obtain ⟨_, _, hsum⟩ := integrable_Ioi_dyadic_sum hq0 hq1 hInt
  rw [qLaplaceTheta_def, hsum]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun lam hlam ↦ ?_
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq0.trans hlam.1).ne'
  rw [qLaplaceDiscrete_def, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  have hqn0 : (q : ℂ) ^ n ≠ 0 := zpow_ne_zero n (Complex.ofReal_ne_zero.mpr hq0.ne')
  push_cast
  field_simp [hqn0, hlam0]

/-- Discrete-to-continuous representation `\eqref{IntlamdaE}` (§2.2):
$\mathcal{L}_{q,E}\{B\}(z) = (-\ln q)^{-1} \int_q^1 \mathcal{L}_{q,\lambda}\{B\}(z)
\mathcal{P}_q(\lambda / z) \frac{d\lambda}{\lambda}$. -/
theorem qLaplaceE_eq_integral_qLaplaceDiscrete {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : ℂ → ℂ} {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hInt : IntegrableOn
      (fun t : ℝ ↦ B (t : ℂ) * qExpKernel q ((t : ℂ) / z) / (t : ℂ))
      (Set.Ioi (0 : ℝ))) :
    qLaplaceE q B z =
      (-1 / (Real.log q : ℂ)) *
        ∫ lam in Set.Ioc q 1,
          qLaplaceDiscrete q (lam : ℂ) B z * qPeriodicP q ((lam : ℂ) / z) / (lam : ℂ) := by
  let c : ℂ := (qNormConst q : ℂ) / (-1 / (Real.log q : ℂ))
  have hc_int : IntegrableOn
      (fun t : ℝ ↦ B (t : ℂ) * qPeriodicP q ((t : ℂ) / z) /
        (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
    refine MeasureTheory.IntegrableOn.congr_fun (hInt.const_mul c) (fun t ht ↦ ?_)
      measurableSet_Ioi
    have htz : (t : ℂ) / z ∈ Complex.slitPlane := ofReal_div_mem_slitPlane ht hz
    have hθ : qThetaFn (q : ℂ) ((t : ℂ) / z) ≠ 0 := qThetaFn_ne_zero_of_slitPlane hq0 hq1 htz
    have hkt := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1 (Complex.slitPlane_ne_zero htz) hθ
    rw [kappaE_def, kappaTheta_def] at hkt
    have hlog_ne : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero'' hq0 hq1
    dsimp only [c]
    calc (qNormConst q : ℂ) / (-1 / (Real.log q : ℂ)) *
          (B (t : ℂ) * qExpKernel q ((t : ℂ) / z) / (t : ℂ))
        = (B (t : ℂ) * ((qNormConst q : ℂ) * qExpKernel q ((t : ℂ) / z)) / (t : ℂ)) /
            (-1 / (Real.log q : ℂ)) := by ring
      _ = (B (t : ℂ) * ((-1 / (Real.log q : ℂ)) / qThetaFn (q : ℂ) ((t : ℂ) / z) *
            qPeriodicP q ((t : ℂ) / z)) / (t : ℂ)) / (-1 / (Real.log q : ℂ)) := by rw [hkt]
      _ = _ := by field_simp [hlog_ne, hθ]
  obtain ⟨_, _, hsum⟩ := integrable_Ioi_dyadic_sum hq0 hq1 hc_int
  rw [qLaplaceE_eq_qLaplaceTheta_mul_qPeriodicP hq0 hq1 B hz, hsum]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun lam hlam ↦ ?_
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq0.trans hlam.1).ne'
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlz0 : (lam : ℂ) / z ≠ 0 := div_ne_zero hlam0 hz0
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qLaplaceDiscrete_def, mul_div_assoc, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have hqn0 : (q : ℂ) ^ n ≠ 0 := zpow_ne_zero n hq_ne
  have hP : qPeriodicP q (((q : ℂ) ^ n * (lam : ℂ)) / z) = qPeriodicP q ((lam : ℂ) / z) := by
    rw [mul_div_assoc]; exact qPeriodicP_qpow_mul hq0 hq1 n hlz0
  push_cast
  rw [hP]
  field_simp [hqn0, hlam0]

private lemma qLaplaceTheta_of_qLaplaceDiscrete_ae_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : ℂ → ℂ} {z C : ℂ} (hz : z ∈ Complex.slitPlane)
    (hInt : IntegrableOn
      (fun t : ℝ ↦ B (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ)))
      (Set.Ioi (0 : ℝ)))
    (hae : ∀ᵐ (lam : ℝ) ∂(volume.restrict (Set.Ioc q 1)),
      qLaplaceDiscrete q (lam : ℂ) B z = C) :
    qLaplaceTheta q B z = C := by
  rw [qLaplaceTheta_eq_integral_qLaplaceDiscrete hq0 hq1 hz hInt]
  have hcon : ∫ lam in Set.Ioc q 1, qLaplaceDiscrete q (lam : ℂ) B z / (lam : ℂ) =
      ∫ lam in Set.Ioc q 1, C * (lam : ℂ)⁻¹ := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_imp_of_ae_restrict hae] with lam hlam hmem
    rw [hlam hmem, div_eq_mul_inv]
  rw [hcon, MeasureTheory.integral_const_mul,
    show (-1 / (Real.log q : ℂ)) * (C * ∫ lam in Set.Ioc q 1, (lam : ℂ)⁻¹) =
      C * ((-(Real.log q : ℂ))⁻¹ * ∫ lam in Set.Ioc q 1, (lam : ℂ)⁻¹) by
      rw [neg_div, one_div]; ring,
    integral_Ioc_inv_eq_neg_log hq0 hq1, mul_one]

private lemma qLaplaceE_of_qLaplaceDiscrete_ae_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : ℂ → ℂ} {z C : ℂ} (hz : z ∈ Complex.slitPlane)
    (hInt : IntegrableOn
      (fun t : ℝ ↦ B (t : ℂ) * qExpKernel q ((t : ℂ) / z) / (t : ℂ)) (Set.Ioi (0 : ℝ)))
    (hae : ∀ᵐ (lam : ℝ) ∂(volume.restrict (Set.Ioc q 1)),
      qLaplaceDiscrete q (lam : ℂ) B z = C) :
    qLaplaceE q B z = C := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [qLaplaceE_eq_integral_qLaplaceDiscrete hq0 hq1 hz hInt]
  have hcon : ∫ lam in Set.Ioc q 1,
        qLaplaceDiscrete q (lam : ℂ) B z * qPeriodicP q ((lam : ℂ) / z) / (lam : ℂ) =
      ∫ lam in Set.Ioc q 1, C * (qPeriodicP q (z⁻¹ * (lam : ℂ)) / (lam : ℂ)) := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_imp_of_ae_restrict hae] with lam hlam hmem
    rw [hlam hmem, div_eq_mul_inv (lam : ℂ) z, mul_comm (lam : ℂ) z⁻¹, mul_div_assoc]
  rw [hcon, MeasureTheory.integral_const_mul,
    show (-1 / (Real.log q : ℂ)) *
        (C * ∫ lam in Set.Ioc q 1, qPeriodicP q (z⁻¹ * (lam : ℂ)) / (lam : ℂ)) =
      C * ((-(Real.log q : ℂ))⁻¹ *
        ∫ lam in Set.Ioc q 1, qPeriodicP q (z⁻¹ * (lam : ℂ)) / (lam : ℂ)) by
      rw [neg_div, one_div]; ring,
    integral_qPeriodicP_eq_one hq0 hq1 (inv_ne_zero hz0), mul_one]

private lemma integrableOn_of_dyadic_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {F : ℝ → ℂ} (hF_cont : ContinuousOn F (Set.Ioi 0)) {bound : ℤ → ℝ}
    (hsum : Summable bound)
    (hpt : ∀ m : ℤ, ∀ lam ∈ Set.Ioc q 1,
      ‖((q ^ m : ℝ) : ℂ) * F (q ^ m * lam)‖ ≤ bound m) :
    IntegrableOn F (Set.Ioi (0 : ℝ)) := by
  let S : ℤ → Set ℝ := fun m ↦ Set.Ioc (q ^ (m + 1)) (q ^ m)
  have hUnion := iUnion_Ioc_zpow_eq_Ioi hq0 hq1
  have hDisj := pairwise_disjoint_Ioc_zpow hq0 hq1
  have hmeas : ∀ m : ℤ, MeasurableSet (S m) := fun _ ↦ measurableSet_Ioc
  have hφ_deriv : ∀ m : ℤ, ∀ lam ∈ Set.Ioc q 1,
      HasDerivWithinAt (fun x : ℝ ↦ q ^ m * x) (q ^ m) (Set.Ioc q 1) lam := fun m lam _ ↦ by
    have hd := ((hasDerivAt_id' lam).const_mul (q ^ m)).hasDerivWithinAt (s := Set.Ioc q 1)
    simpa only [mul_one] using hd
  have hφ_inj : ∀ m : ℤ, Set.InjOn (fun x : ℝ ↦ q ^ m * x) (Set.Ioc q 1) :=
    fun m _ _ _ _ h ↦ mul_left_cancel₀ (zpow_ne_zero m hq0.ne') h
  have hbound : ∀ m : ℤ,
      ∫⁻ t in S m, ‖F t‖ₑ ≤ ENNReal.ofReal ((1 - q) * bound m) := fun m ↦ by
    dsimp only [S]
    rw [← image_zpow_mul_Ioc hq0 m, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      measurableSet_Ioc (hφ_deriv m) (hφ_inj m) (fun t ↦ ‖F t‖ₑ)]
    calc ∫⁻ lam in Set.Ioc q 1, ENNReal.ofReal |q ^ m| * ‖F (q ^ m * lam)‖ₑ
        ≤ ∫⁻ _ in Set.Ioc q 1, ENNReal.ofReal (bound m) := by
          refine setLIntegral_mono' measurableSet_Ioc fun lam hlam ↦ ?_
          have hqm : 0 < q ^ m := zpow_pos hq0 m
          have h1 : ENNReal.ofReal |q ^ m| = ‖((q ^ m : ℝ) : ℂ)‖ₑ := by
            rw [abs_of_pos hqm, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
              Complex.norm_of_nonneg hqm.le]
          rw [h1, ← eNorm_mul, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
          exact ENNReal.ofReal_le_ofReal (hpt m lam hlam)
      _ = ENNReal.ofReal ((1 - q) * bound m) := by
          simp only [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
          rw [mul_comm (ENNReal.ofReal (bound m)), ← ENNReal.ofReal_mul (sub_nonneg.mpr hq1.le)]
  have hlint_finite : ∫⁻ t in Set.Ioi (0 : ℝ), ‖F t‖ₑ ≠ ⊤ := by
    rw [← hUnion, lintegral_iUnion hmeas hDisj]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    have hnn : ∀ m : ℤ, 0 ≤ (1 - q) * bound m := fun m ↦
      mul_nonneg (sub_nonneg.mpr hq1.le) ((norm_nonneg _).trans (hpt m 1 ⟨hq1, le_rfl⟩))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_left (1 - q))]
    exact ENNReal.ofReal_ne_top
  exact ⟨hF_cont.aestronglyMeasurable measurableSet_Ioi, lt_top_iff_ne_top.mpr hlint_finite⟩

private lemma qThetaFn_continuousOn_compl_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousOn (fun w : ℂ ↦ qThetaFn (q : ℂ) w) {0}ᶜ := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ qThetaFn (q : ℂ) w) {0}ᶜ := fun w hw ↦ by
    have h1 : DifferentiableAt ℂ (fun t : ℂ ↦ TauCeti.qTheta (q : ℂ) (-t)) w :=
      ((TauCeti.differentiableOn_qTheta hqnorm (-w) (neg_ne_zero.mpr hw)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hw))).comp w differentiableAt_id.neg
    have h2 := (h1.const_mul (TauCeti.qPochhammerInf (q : ℂ) q)).differentiableWithinAt
      (s := {0}ᶜ)
    simpa only [funext (qThetaFn_def (q : ℂ))] using h2
  exact hd.continuousOn

private lemma qThetaFn_inv_bound_on_Icc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ c0 : ℝ, 0 < c0 ∧
      ∀ lam ∈ Set.Icc q 1, c0 ≤ ‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖ := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hc :
      ContinuousOn (fun lam : ℝ ↦ ‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖) (Set.Icc q 1) :=
    ((qThetaFn_continuousOn_compl_zero hq0 hq1).comp (Continuous.continuousOn (by fun_prop))
      fun lam hlam ↦
        div_ne_zero (Complex.ofReal_ne_zero.mpr (hq0.trans_le (Set.mem_Icc.mp hlam).1).ne')
          hz0).norm
  obtain ⟨lam0, hlam0, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨q, Set.left_mem_Icc.mpr hq1.le⟩ hc
  refine ⟨‖qThetaFn (q : ℂ) ((lam0 : ℂ) / z)‖,
    norm_pos_iff.mpr (qThetaFn_ne_zero_of_slitPlane hq0 hq1
      (ofReal_div_mem_slitPlane (hq0.trans_le hlam0.1) hz)), fun lam hlam ↦ hmin hlam⟩

private lemma qPeriodicP_bound_on_Icc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ lam ∈ Set.Icc q 1, ‖qPeriodicP q ((lam : ℂ) / z)‖ ≤ M := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero'' hq0 hq1
  have hP_cont :
      ContinuousOn (fun lam : ℝ ↦ ‖qPeriodicP q ((lam : ℂ) / z)‖) (Set.Icc q 1) := by
    have heq : (fun lam : ℝ ↦ ‖qPeriodicP q ((lam : ℂ) / z)‖) =
        fun lam : ℝ ↦ ‖-(Real.log q : ℂ) * (qNormConst q : ℂ) *
          Complex.exp (Complex.log ((lam : ℂ) / z / (Real.sqrt q : ℂ)) ^ 2 /
            (2 * (Real.log q : ℂ))) * qThetaFn (q : ℂ) ((lam : ℂ) / z)‖ := by
      ext lam; rw [qPeriodicP_def, qExpKernel_def]
    rw [heq]
    refine (ContinuousOn.mul ?_ ((qThetaFn_continuousOn_compl_zero hq0 hq1).comp
      (Continuous.continuousOn (by fun_prop)) fun lam hlam ↦
      div_ne_zero (Complex.ofReal_ne_zero.mpr (hq0.trans_le (Set.mem_Icc.mp hlam).1).ne') hz0)).norm
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.cexp (ContinuousOn.div ?_
      continuousOn_const (fun _ _ ↦ mul_ne_zero two_ne_zero hlog_ne)))
    refine ContinuousOn.pow (ContinuousOn.clog (Continuous.continuousOn (by fun_prop))
      fun lam hlam ↦ ?_) 2
    have hlam_pos : 0 < lam := hq0.trans_le (Set.mem_Icc.mp hlam).1
    have hdiv : (lam : ℂ) / z / (Real.sqrt q : ℂ) =
        ((lam / Real.sqrt q : ℝ) : ℂ) / z := by push_cast; ring
    rw [hdiv]
    exact ofReal_div_mem_slitPlane (div_pos hlam_pos (Real.sqrt_pos.mpr hq0)) hz
  obtain ⟨lam0, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨q, Set.left_mem_Icc.mpr hq1.le⟩ hP_cont
  exact ⟨‖qPeriodicP q ((lam0 : ℂ) / z)‖, norm_nonneg _, fun lam hlam ↦ hmax hlam⟩

end DiscreteToContinuous

/-! ### Operational Rules (1)--(3) of Table 1 (`tab:qLaplace`) -/

section TableRules

/-- Table 1, Rule (1) for `qLaplaceE` ($n \in \mathbb{Z}$):
$\mathcal{L}_{q,E}\{t^n f(t)\}(z) = q^{-n(n-1)/2} z^n \mathcal{L}_{q,E}\{f\}(z q^{-n})$
for $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceE_zpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (_hInt : IntegrableOn
      (fun t : ℝ ↦ f (t : ℂ) * qExpKernel q ((t : ℂ) / (z * (q : ℂ) ^ (-n))) / (t : ℂ))
      (Set.Ioi (0 : ℝ))) :
    qLaplaceE q (fun t ↦ t ^ n * f t) z =
      (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n * qLaplaceE q f (z * (q : ℂ) ^ (-n)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqp_ne : (q : ℂ) ^ (n * (n - 1) / 2) ≠ 0 := zpow_ne_zero _ hq_ne
  have hzn_ne : z ^ n ≠ 0 := zpow_ne_zero n hz0
  rw [qLaplaceE_def, qLaplaceE_def,
    show (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n *
        ((qNormConst q : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            f (t : ℂ) * qExpKernel q ((t : ℂ) / (z * (q : ℂ) ^ (-n))) / (t : ℂ)) =
      (qNormConst q : ℂ) *
        (((q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n) *
          ∫ t in Set.Ioi (0 : ℝ),
            f (t : ℂ) * qExpKernel q ((t : ℂ) / (z * (q : ℂ) ^ (-n))) / (t : ℂ)) by ring]
  conv_rhs => rw [← MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have htz : (t : ℂ) / z ≠ 0 := div_ne_zero ht0 hz0
  have harg : (t : ℂ) / (z * (q : ℂ) ^ (-n)) = (q : ℂ) ^ n * ((t : ℂ) / z) := by
    rw [zpow_neg]; field_simp [hq_ne, hz0]
  rw [harg, qExpKernel_qpow_mul hq0 hq1.ne n htz, div_zpow, zpow_neg]
  field_simp [hqp_ne, hzn_ne]

/-- Table 1, Rule (1) for `qLaplaceTheta` ($n \in \mathbb{Z}$):
$\mathcal{L}_{q,\theta}\{t^n f(t)\}(z) = q^{-n(n-1)/2} z^n
\mathcal{L}_{q,\theta}\{f\}(z q^{-n})$ for $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceTheta_zpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (_hInt : IntegrableOn
      (fun t : ℝ ↦
        f (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / (z * (q : ℂ) ^ (-n))) * (t : ℂ)))
      (Set.Ioi (0 : ℝ))) :
    qLaplaceTheta q (fun t ↦ t ^ n * f t) z =
      (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n * qLaplaceTheta q f (z * (q : ℂ) ^ (-n)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqp_ne : (q : ℂ) ^ (n * (n - 1) / 2) ≠ 0 := zpow_ne_zero _ hq_ne
  have hzn_ne : z ^ n ≠ 0 := zpow_ne_zero n hz0
  rw [qLaplaceTheta_def, qLaplaceTheta_def,
    show (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n *
        ((-1 / (Real.log q : ℂ)) *
          ∫ t in Set.Ioi (0 : ℝ),
            f (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / (z * (q : ℂ) ^ (-n))) * (t : ℂ))) =
      (-1 / (Real.log q : ℂ)) *
        (((q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n) *
          ∫ t in Set.Ioi (0 : ℝ),
            f (t : ℂ) /
              (qThetaFn (q : ℂ) ((t : ℂ) / (z * (q : ℂ) ^ (-n))) * (t : ℂ))) by ring]
  conv_rhs => rw [← MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have htz : (t : ℂ) / z ≠ 0 := div_ne_zero ht0 hz0
  have harg : (t : ℂ) / (z * (q : ℂ) ^ (-n)) = (q : ℂ) ^ n * ((t : ℂ) / z) := by
    rw [zpow_neg]; field_simp [hq_ne, hz0]
  rw [harg, qThetaFn_qpow_mul hqnorm hq_ne n htz, zpow_neg, zpow_neg, div_zpow]
  field_simp [hqp_ne, hzn_ne, zpow_ne_zero n ht0]

/-- Table 1, Rule (1) for `qLaplaceDiscrete` ($n \in \mathbb{Z}$):
$\mathcal{L}_{q,\lambda}\{t^n f(t)\}(z) = q^{-n(n-1)/2} z^n
\mathcal{L}_{q,\lambda}\{f\}(z q^{-n})$. -/
theorem qLaplaceDiscrete_zpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ) (lam : ℂ)
    (hlam : lam ≠ 0) (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0)
    (_hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0)
    (_hsum : Summable fun m : ℤ ↦
      f ((q : ℂ) ^ m * lam) /
        qThetaFn (q : ℂ) ((q : ℂ) ^ m * lam / (z * (q : ℂ) ^ (-n)))) :
    qLaplaceDiscrete q lam (fun t ↦ t ^ n * f t) z =
      (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n *
        qLaplaceDiscrete q lam f (z * (q : ℂ) ^ (-n)) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqp_ne : (q : ℂ) ^ (n * (n - 1) / 2) ≠ 0 := zpow_ne_zero _ hq_ne
  have hzn_ne : z ^ n ≠ 0 := zpow_ne_zero n hz
  have hc_ne : (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq_ne) hzn_ne
  rw [qLaplaceDiscrete_def, qLaplaceDiscrete_def, ← tsum_mul_left_of_ne_zero hc_ne]
  refine tsum_congr fun m ↦ ?_
  have htm0 : (q : ℂ) ^ m * lam ≠ 0 := mul_ne_zero (zpow_ne_zero m hq_ne) hlam
  have htz : ((q : ℂ) ^ m * lam) / z ≠ 0 := div_ne_zero htm0 hz
  have harg : (q : ℂ) ^ m * lam / (z * (q : ℂ) ^ (-n)) =
      (q : ℂ) ^ n * (((q : ℂ) ^ m * lam) / z) := by
    rw [zpow_neg]; field_simp [hq_ne, hz]
  rw [harg, qThetaFn_qpow_mul hqnorm hq_ne n htz, zpow_neg, zpow_neg, div_zpow]
  field_simp [hqp_ne, hzn_ne, zpow_ne_zero n htm0]

private lemma integral_Ioi_comp_mul {a : ℝ} (ha : 0 < a) (F : ℝ → ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), F u = ∫ t in Set.Ioi (0 : ℝ), a • F (a * t) := by
  have him : (a * ·) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos ha ht,
      fun hu ↦ ⟨a⁻¹ * u, mul_pos (inv_pos.mpr ha) hu, by field_simp [ha.ne']⟩⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ a * x) a (Set.Ioi (0 : ℝ)) t := fun t _ ↦ by
    have hd := ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    simpa only [mul_one] using hd
  have hinj : Set.InjOn (fun x : ℝ ↦ a * x) (Set.Ioi (0 : ℝ)) := fun _ _ _ _ h ↦
    mul_left_cancel₀ ha.ne' h
  conv_lhs => rw [← him, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [abs_of_pos ha]

private lemma integral_Ioi_comp_div {a : ℝ} (ha : 0 < a) (F : ℝ → ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), F u = ∫ t in Set.Ioi (0 : ℝ), (a / t ^ 2) • F (a / t) := by
  have him : (fun t : ℝ ↦ a / t) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ div_pos ha ht,
      fun hu ↦ ⟨a / u, div_pos ha hu, by field_simp [ha.ne', hu.ne']⟩⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ a / x) (-a / t ^ 2) (Set.Ioi (0 : ℝ)) t := fun t ht ↦ by
    have hd := ((hasDerivAt_inv ht.ne').const_mul a).hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    convert hd using 1
    · ext y; exact div_eq_mul_inv a y
    · rw [div_eq_mul_inv, neg_mul, mul_neg]
  have hinj : Set.InjOn (fun x : ℝ ↦ a / x) (Set.Ioi (0 : ℝ)) := fun x hx y hy h ↦ by
    dsimp only at h
    field_simp [ha.ne', hx.ne', hy.ne'] at h
    exact h.symm
  conv_lhs => rw [← him, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [abs_div, abs_neg, abs_of_pos ha, abs_of_pos (sq_pos_of_pos ht)]

/-- Table 1, Rule (2) for `qLaplaceE`: $\mathcal{L}_{q,E}\{f(q t)\}(z) =
\mathcal{L}_{q,E}\{f\}(q z)$ for $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceE_comp_q_mul {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (f : ℂ → ℂ)
    {z : ℂ} (_hz : z ∈ Complex.slitPlane)
    (_hInt : IntegrableOn
      (fun t : ℝ ↦ f (t : ℂ) * qExpKernel q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ))
      (Set.Ioi (0 : ℝ))) :
    qLaplaceE q (fun t ↦ f ((q : ℂ) * t)) z = qLaplaceE q f ((q : ℂ) * z) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qLaplaceE_def, qLaplaceE_def]
  conv_rhs => rw [integral_Ioi_comp_mul hq0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.real_smul]; push_cast
  rw [mul_div_mul_left _ _ hq_ne]; field_simp [hq_ne, ht0]

/-- Table 1, Rule (2) for `qLaplaceTheta`: $\mathcal{L}_{q,\theta}\{f(q t)\}(z) =
\mathcal{L}_{q,\theta}\{f\}(q z)$ for $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceTheta_comp_q_mul {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (f : ℂ → ℂ)
    {z : ℂ} (_hz : z ∈ Complex.slitPlane)
    (_hInt : IntegrableOn
      (fun t : ℝ ↦ f (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / ((q : ℂ) * z)) * (t : ℂ)))
      (Set.Ioi (0 : ℝ))) :
    qLaplaceTheta q (fun t ↦ f ((q : ℂ) * t)) z = qLaplaceTheta q f ((q : ℂ) * z) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qLaplaceTheta_def, qLaplaceTheta_def]
  conv_rhs => rw [integral_Ioi_comp_mul hq0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.real_smul]; push_cast
  rw [mul_div_mul_left _ _ hq_ne]; field_simp [hq_ne, ht0]

/-- Table 1, Rule (2) for `qLaplaceDiscrete`: $\mathcal{L}_{q,\lambda}\{f(q t)\}(z) =
\mathcal{L}_{q,\lambda}\{f\}(q z)$. -/
theorem qLaplaceDiscrete_comp_q_mul {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) {lam : ℂ}
    (_hlam : lam ≠ 0) (f : ℂ → ℂ) {z : ℂ} (_hz : z ≠ 0)
    (_hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0)
    (_hsum : Summable fun n : ℤ ↦
      f ((q : ℂ) ^ n * lam) / qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / ((q : ℂ) * z))) :
    qLaplaceDiscrete q lam (fun t ↦ f ((q : ℂ) * t)) z =
      qLaplaceDiscrete q lam f ((q : ℂ) * z) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qLaplaceDiscrete_def, qLaplaceDiscrete_def]
  refine (tsum_congr fun n ↦ ?_).trans ((Equiv.addRight (1 : ℤ)).tsum_eq
    fun k ↦ f ((q : ℂ) ^ k * lam) / qThetaFn (q : ℂ) ((q : ℂ) ^ k * lam / ((q : ℂ) * z)))
  dsimp only [Equiv.coe_addRight]
  have h1 : (q : ℂ) * ((q : ℂ) ^ n * lam) = (q : ℂ) ^ (n + 1) * lam := by
    rw [zpow_add_one₀ hq_ne]; ring
  have h2 : (q : ℂ) ^ n * lam / z = (q : ℂ) ^ (n + 1) * lam / ((q : ℂ) * z) := by
    rw [zpow_add_one₀ hq_ne, mul_comm ((q : ℂ) ^ n) (q : ℂ),
      mul_assoc (q : ℂ) ((q : ℂ) ^ n) lam, mul_div_mul_left _ _ hq_ne]
  rw [h1, h2]

/-- Table 1, Rule (3) for `qLaplaceE`: $\mathcal{L}_{q,E}\{f(q / t)\}(z) =
\mathcal{L}_{q,E}\{f\}(z^{-1})$ for $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceE_comp_q_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (_hInt : IntegrableOn
      (fun t : ℝ ↦ f (t : ℂ) * qExpKernel q ((t : ℂ) / z⁻¹) / (t : ℂ))
      (Set.Ioi (0 : ℝ))) :
    qLaplaceE q (fun t ↦ f ((q : ℂ) / t)) z = qLaplaceE q f z⁻¹ := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qLaplaceE_def, qLaplaceE_def]
  conv_rhs => rw [integral_Ioi_comp_div hq0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.real_smul]; push_cast
  have harg : (q : ℂ) / (t : ℂ) / z⁻¹ = (q : ℂ) / ((t : ℂ) / z) := by field_simp [hz0]
  rw [harg, qExpKernel_q_div hq0 hq1.ne (ofReal_div_mem_slitPlane ht hz)]
  field_simp [hq_ne, ht0]

/-- Table 1, Rule (3) for `qLaplaceTheta`: $\mathcal{L}_{q,\theta}\{f(q / t)\}(z) =
\mathcal{L}_{q,\theta}\{f\}(z^{-1})$ for $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceTheta_comp_q_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (_hInt : IntegrableOn
      (fun t : ℝ ↦ f (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / z⁻¹) * (t : ℂ)))
      (Set.Ioi (0 : ℝ))) :
    qLaplaceTheta q (fun t ↦ f ((q : ℂ) / t)) z = qLaplaceTheta q f z⁻¹ := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qLaplaceTheta_def, qLaplaceTheta_def]
  conv_rhs => rw [integral_Ioi_comp_div hq0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.real_smul]; push_cast
  have harg : (q : ℂ) / (t : ℂ) / z⁻¹ = (q : ℂ) / ((t : ℂ) / z) := by field_simp [hz0]
  rw [harg, qThetaFn_q_div hqnorm hq_ne (div_ne_zero ht0 hz0)]
  field_simp [hq_ne, ht0]

/-- Table 1, Rule (3) for `qLaplaceDiscrete`: $\mathcal{L}_{q,\lambda}\{f(q / t)\}(z) =
\mathcal{L}_{q,\lambda^{-1}}\{f\}(z^{-1})$ for $\lambda \ne 0$, $z \ne 0$, and
$\theta_q(\lambda / z) \ne 0$. -/
theorem qLaplaceDiscrete_comp_q_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam : ℂ}
    (hlam : lam ≠ 0) (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0)
    (_hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0)
    (_hsum : Summable fun n : ℤ ↦
      f ((q : ℂ) ^ n * lam⁻¹) / qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam⁻¹ / z⁻¹)) :
    qLaplaceDiscrete q lam (fun t ↦ f ((q : ℂ) / t)) z =
      qLaplaceDiscrete q lam⁻¹ f z⁻¹ := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qLaplaceDiscrete_def, qLaplaceDiscrete_def]
  refine (Equiv.subLeft (1 : ℤ)).tsum_eq _ |>.symm.trans ?_
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.subLeft_apply]
  have harg1 : (q : ℂ) / ((q : ℂ) ^ (1 - n) * lam) = (q : ℂ) ^ n * lam⁻¹ := by
    rw [zpow_sub₀ hq_ne, zpow_one]; field_simp [zpow_ne_zero n hq_ne, hlam]
  have harg2 : (q : ℂ) ^ (1 - n) * lam / z = (q : ℂ) / ((q : ℂ) ^ n * lam⁻¹ / z⁻¹) := by
    rw [zpow_sub₀ hq_ne, zpow_one]; field_simp [zpow_ne_zero n hq_ne, hlam, hz]
  have hnz : (q : ℂ) ^ n * lam⁻¹ / z⁻¹ ≠ 0 :=
    div_ne_zero (mul_ne_zero (zpow_ne_zero n hq_ne) (inv_ne_zero hlam)) (inv_ne_zero hz)
  rw [harg1, harg2, qThetaFn_q_div hqnorm hq_ne hnz]

end TableRules

/-! ### Table 1, Pair (4): Powers $t^n \mapsto q^{-\binom{n}{2}} z^n$ -/

section TablePair4

private lemma summable_zpow_tri_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {R : ℝ}
    (hR : 0 ≤ R) :
    Summable fun k : ℤ ↦ q ^ (|k| * (|k| - 1) / 2 : ℤ) * R ^ |k| := by
  have hnat : Summable fun m : ℕ ↦ q ^ ((m : ℤ) * ((m : ℤ) - 1) / 2 : ℤ) * R ^ m := by
    have hlim : Tendsto (fun m : ℕ ↦ q ^ m * R) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const R
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
    have hexp : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) / 2 =
        (m : ℤ) * ((m : ℤ) - 1) / 2 + (m : ℤ) := by
      obtain ⟨a, ha⟩ := Int.even_mul_pred_self (m : ℤ)
      have h1 : (m : ℤ) * ((m : ℤ) - 1) / 2 = a := by omega
      have h2 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = 2 * (a + (m : ℤ)) := by
        push_cast; linarith
      omega
    have hnn : 0 ≤ q ^ ((m : ℤ) * ((m : ℤ) - 1) / 2 : ℤ) * R ^ m := by positivity
    have hnn1 : 0 ≤ q ^ (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) / 2 : ℤ) *
        R ^ (m + 1) := by
      positivity
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hexp, zpow_add₀ hq0.ne',
      zpow_natCast, pow_succ]
    calc q ^ ((m : ℤ) * ((m : ℤ) - 1) / 2 : ℤ) * q ^ m * (R ^ m * R)
        = (q ^ m * R) * (q ^ ((m : ℤ) * ((m : ℤ) - 1) / 2 : ℤ) * R ^ m) := by ring
      _ ≤ (1 / 2) * (q ^ ((m : ℤ) * ((m : ℤ) - 1) / 2 : ℤ) * R ^ m) :=
          mul_le_mul_of_nonneg_right hm.le hnn
  have hpos : Summable fun m : ℕ ↦
      q ^ (|(m : ℤ)| * (|(m : ℤ)| - 1) / 2 : ℤ) * R ^ |(m : ℤ)| := by
    refine hnat.congr fun m ↦ ?_
    simp [abs_of_nonneg (Int.natCast_nonneg m), zpow_natCast]
  have hneg : Summable fun m : ℕ ↦
      q ^ (|-(m : ℤ)| * (|-(m : ℤ)| - 1) / 2 : ℤ) * R ^ |-(m : ℤ)| := by
    simpa [abs_neg] using hpos
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private lemma abs_tri_le_tri (k : ℤ) : |k| * (|k| - 1) / 2 ≤ k * (k - 1) / 2 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]
  · rw [abs_of_neg hk]
    obtain ⟨a, ha⟩ := Int.even_mul_pred_self k
    have h1 : k * (k - 1) / 2 = a := by omega
    have h2 : (-k) * (-k - 1) = 2 * (a + k) := by linarith
    omega

/-- Table 1, Pair (4) for `qLaplaceE` ($n \in \mathbb{C}$):
$\mathcal{L}_{q,E}\{t^n\}(z) = q^{-n(n-1)/2} z^n$ for $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceE_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℂ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    qLaplaceE q (fun t ↦ t ^ n) z = (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero'' hq0 hq1
  let L : ℝ := Real.log q
  let b : ℝ := -1 / (2 * L)
  have hb_pos : 0 < b := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hb_re : 0 < (b : ℂ).re := by simpa using hb_pos
  have him : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ Real.exp_pos u,
      fun ht ↦ ⟨Real.log t, Real.exp_log ht⟩⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ ↦ (t : ℂ) ^ n * qExpKernel q ((t : ℂ) / z) / (t : ℂ))
  rw [him, Measure.restrict_univ] at hcov
  let α : ℂ := Complex.log z
  have hlog_tz : ∀ u : ℝ,
      Complex.log ((Real.exp u : ℂ) / z / (Real.sqrt q : ℂ)) =
        (u : ℂ) - α - (L : ℂ) / 2 := fun u ↦ by
    have hsqrt : Complex.exp ((L : ℂ) / 2) = (Real.sqrt q : ℂ) := by
      rw [show (L : ℂ) / 2 = ((Real.log q / 2 : ℝ) : ℂ) by dsimp [L]; push_cast; rfl,
        ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0, mul_comm,
        div_eq_inv_mul]
      norm_num
    have hez : Complex.exp ((u : ℂ) - α - (L : ℂ) / 2) =
        (Real.exp u : ℂ) / z / (Real.sqrt q : ℂ) := by
      rw [Complex.exp_sub, Complex.exp_sub, Complex.ofReal_exp, Complex.exp_log hz0, hsqrt]
    have him_bound : ((u : ℂ) - α - (L : ℂ) / 2).im ∈ Set.Ioc (-Real.pi) Real.pi := by
      have hL2 : ((L : ℂ) / 2).im = 0 := by
        rw [show (L : ℂ) / 2 = ((L / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
      simp only [Complex.sub_im, Complex.ofReal_im, hL2, zero_sub, sub_zero, α, Complex.log_im]
      have harg := Complex.mem_slitPlane_iff_arg.mp hz
      exact ⟨neg_lt_neg_iff.mpr (lt_of_le_of_ne (Complex.arg_le_pi z) harg.1),
        (neg_lt.mp (Complex.neg_pi_lt_arg z)).le⟩
    rw [← hez, Complex.log_exp him_bound.1 him_bound.2]
  have heq : qLaplaceE q (fun t ↦ t ^ n) z =
      ((qNormConst q : ℂ) * ((q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n)) *
        ∫ u : ℝ, Complex.exp (-(b : ℂ) *
          (((u + (-α.re + (n.re - 1 / 2) * L) : ℝ) : ℂ) +
            ((-α.im + n.im * L : ℝ) : ℂ) * Complex.I) ^ 2) := by
    rw [qLaplaceE_def, hcov, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp_pos.ne'
    rw [abs_of_pos hexp_pos, Complex.real_smul, qExpKernel_def, hlog_tz u]
    have hpow : ((Real.exp u : ℂ) ^ n) = Complex.exp (n * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log hexp_pos.le, Real.log_exp,
        mul_comm]
    have hzn : z ^ n = Complex.exp (n * α) := by
      rw [Complex.cpow_def_of_ne_zero hz0, mul_comm]
    have hqn : (q : ℂ) ^ (-(n * (n - 1) / 2)) =
        Complex.exp (-(n * (n - 1) / 2) * (L : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'),
        ← Complex.ofReal_log hq0.le, mul_comm]
    have hre_im : (((u + (-α.re + (n.re - 1 / 2) * L) : ℝ) : ℂ) +
          ((-α.im + n.im * L : ℝ) : ℂ) * Complex.I) =
        (u : ℂ) - α + (n - 1 / 2) * (L : ℂ) := by
      apply Complex.ext
      · simp [α, L]; ring
      · simp [α, L]
    rw [hpow, hzn, hqn, hre_im,
      show (Real.exp u : ℂ) * (Complex.exp (n * (u : ℂ)) *
        Complex.exp (((u : ℂ) - α - (L : ℂ) / 2) ^ 2 / (2 * (L : ℂ))) / (Real.exp u : ℂ)) =
        Complex.exp (n * (u : ℂ)) *
          Complex.exp (((u : ℂ) - α - (L : ℂ) / 2) ^ 2 / (2 * (L : ℂ))) by
        rw [mul_div_cancel₀ _ hexp_ne]]
    conv_rhs => rw [mul_assoc (qNormConst q : ℂ)]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hb_eq : (b : ℂ) = -1 / (2 * (L : ℂ)) := by dsimp [b, L]; push_cast; rfl
    rw [hb_eq]; dsimp [L]; field_simp [hlog_ne]; ring
  rw [heq, MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦
      Complex.exp (-(b : ℂ) * ((u : ℂ) + ((-α.im + n.im * L : ℝ) : ℂ) * Complex.I) ^ 2))
      (-α.re + (n.re - 1 / 2) * L),
    GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb_re (-α.im + n.im * L)]
  have hpi_b : (Real.pi : ℂ) / (b : ℂ) = ((-2 * Real.pi * L : ℝ) : ℂ) := by
    dsimp [b, L]; push_cast; field_simp [hlog_ne]
  have hpos_rad : 0 < -2 * Real.pi * L := by
    have : -2 * Real.pi * L = 2 * Real.pi * (-L) := by ring
    rw [this]; exact mul_pos (mul_pos two_pos Real.pi_pos) (neg_pos.mpr hlog_neg)
  have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
  rw [hpi_b, hhalf, ← Complex.ofReal_cpow hpos_rad.le]
  have hc_cancel :
      ((qNormConst q : ℂ) * ((((-2 * Real.pi * L) ^ (1 / 2 : ℝ) : ℝ) : ℂ))) = 1 := by
    rw [qNormConst_def, ← Complex.ofReal_mul]
    have h1 : (1 / Real.sqrt (-2 * Real.pi * L)) * ((-2 * Real.pi * L) ^ (1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow]
      exact one_div_mul_cancel (Real.rpow_pos_of_pos hpos_rad _).ne'
    dsimp [L] at h1 ⊢; rw [h1, Complex.ofReal_one]
  calc (qNormConst q : ℂ) * ((q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n) *
        ((((-2 * Real.pi * L) ^ (1 / 2 : ℝ) : ℝ) : ℂ))
      = ((qNormConst q : ℂ) * ((((-2 * Real.pi * L) ^ (1 / 2 : ℝ) : ℝ) : ℂ))) *
          ((q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n) := by ring
    _ = (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n := by rw [hc_cancel, one_mul]

/-- Table 1, Pair (4) for `qLaplaceDiscrete` ($n \in \mathbb{Z}$):
$\mathcal{L}_{q,\lambda}\{t^n\}(z) = q^{-n(n-1)/2} z^n$ whenever $\lambda \ne 0$, $z \ne 0$, and
$\theta_q(\lambda / z) \ne 0$. -/
theorem qLaplaceDiscrete_zpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam z : ℂ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0) (n : ℤ) :
    qLaplaceDiscrete q lam (fun t ↦ t ^ n) z = (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hlz : lam / z ≠ 0 := div_ne_zero hlam hz
  have hc_ne : ((q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n) / qThetaFn (q : ℂ) (lam / z) ≠ 0 :=
    div_ne_zero (mul_ne_zero (zpow_ne_zero _ hq_ne) (zpow_ne_zero n hz)) hθ
  rw [qLaplaceDiscrete_def]
  have hterm :
      (fun m : ℤ ↦ ((q : ℂ) ^ m * lam) ^ n / qThetaFn (q : ℂ) ((q : ℂ) ^ m * lam / z)) =
      fun m : ℤ ↦ ((q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n) / qThetaFn (q : ℂ) (lam / z) *
        ((q : ℂ) ^ ((m + n) * (m + n - 1) / 2) * (lam / z) ^ (m + n)) := by
    ext m
    rw [mul_div_assoc, qThetaFn_qpow_mul hqnorm hq_ne m hlz, zpow_neg, zpow_neg]
    have hexp : n * m + m * (m - 1) / 2 = -(n * (n - 1) / 2) + (m + n) * (m + n - 1) / 2 := by
      obtain ⟨a, ha⟩ := Int.even_mul_pred_self m
      obtain ⟨b, hb⟩ := Int.even_mul_pred_self n
      obtain ⟨c, hc⟩ := Int.even_mul_pred_self (m + n)
      have hm' : m * (m - 1) / 2 = a := by omega
      have hn' : n * (n - 1) / 2 = b := by omega
      have hmn' : (m + n) * (m + n - 1) / 2 = c := by omega
      have h2 : 2 * (n * m + a) = 2 * (-b + c) := by linarith
      omega
    rw [mul_zpow, ← zpow_mul, mul_comm m n, div_zpow, inv_div]
    calc (q : ℂ) ^ (n * m) * lam ^ n /
          ((z ^ m / lam ^ m) * ((q : ℂ) ^ (m * (m - 1) / 2))⁻¹ * qThetaFn (q : ℂ) (lam / z))
        = (((q : ℂ) ^ (n * m) * (q : ℂ) ^ (m * (m - 1) / 2)) *
            (lam ^ n * lam ^ m / z ^ m)) / qThetaFn (q : ℂ) (lam / z) := by
          field_simp [hθ, zpow_ne_zero m hlam, zpow_ne_zero m hz, zpow_ne_zero _ hq_ne]
      _ = ((q : ℂ) ^ (-(n * (n - 1) / 2)) * (q : ℂ) ^ ((m + n) * (m + n - 1) / 2)) *
            (z ^ n * (lam ^ (m + n) / z ^ (m + n))) / qThetaFn (q : ℂ) (lam / z) := by
          rw [← zpow_add₀ hq_ne, hexp, zpow_add₀ hq_ne, zpow_add₀ hlam, zpow_add₀ hz]
          field_simp [zpow_ne_zero n hz, zpow_ne_zero m hz]
      _ = _ := by rw [div_zpow]; ring
  rw [hterm, tsum_mul_left_of_ne_zero hc_ne]
  have hshift : (∑' m : ℤ, (q : ℂ) ^ ((m + n) * (m + n - 1) / 2) * (lam / z) ^ (m + n)) =
      ∑' k : ℤ, (q : ℂ) ^ (k * (k - 1) / 2) * (lam / z) ^ k :=
    (Equiv.addRight n).tsum_eq fun k : ℤ ↦ (q : ℂ) ^ (k * (k - 1) / 2) * (lam / z) ^ k
  rw [hshift, ← qThetaFn_eq_tsum hqnorm hlz, div_mul_cancel₀ _ hθ]

private lemma integrableOn_zpow_div_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (n : ℤ) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ n / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  obtain ⟨c0, hc0_pos, hc0⟩ := qThetaFn_inv_bound_on_Icc hq0 hq1 hz
  let F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ n / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))
  have hF_cont : ContinuousOn F (Set.Ioi 0) := by
    refine ContinuousOn.div (ContinuousOn.zpow₀ (Continuous.continuousOn (by fun_prop)) n
      fun t ht ↦ Or.inl (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'))
      (((qThetaFn_continuousOn_compl_zero hq0 hq1).comp (Continuous.continuousOn (by fun_prop))
        fun t ht ↦ div_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne') hz0).mul
        (Continuous.continuousOn (by fun_prop))) ?_
    intro t ht
    exact mul_ne_zero (qThetaFn_ne_zero_of_slitPlane hq0 hq1 (ofReal_div_mem_slitPlane ht hz))
      (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne')
  let R : ℝ := max (‖z‖⁻¹) (q⁻¹ * ‖z‖)
  have hR_nn : 0 ≤ R := le_trans (inv_nonneg.mpr (norm_nonneg z)) (le_max_left _ _)
  let K : ℝ := c0⁻¹ * q⁻¹ * q ^ (-(n * (n - 1) / 2)) * ‖z‖ ^ n
  refine integrableOn_of_dyadic_bound hq0 hq1 hF_cont
    ((summable_zpow_tri_mul_pow hq0 hq1 hR_nn).comp_injective (add_left_injective n) |>.mul_left K)
    fun m lam hlam ↦ ?_
  have hlam_pos : 0 < lam := hq0.trans hlam.1
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have hqn0 : (q : ℂ) ^ m ≠ 0 := zpow_ne_zero m hq_ne
  have hexp : n * m + m * (m - 1) / 2 = -(n * (n - 1) / 2) + (m + n) * (m + n - 1) / 2 := by
    obtain ⟨a, ha⟩ := Int.even_mul_pred_self m
    obtain ⟨b, hb⟩ := Int.even_mul_pred_self n
    obtain ⟨c, hc⟩ := Int.even_mul_pred_self (m + n)
    have hm' : m * (m - 1) / 2 = a := by omega
    have hn' : n * (n - 1) / 2 = b := by omega
    have hmn' : (m + n) * (m + n - 1) / 2 = c := by omega
    have h2 : 2 * (n * m + a) = 2 * (-b + c) := by linarith
    omega
  have hterm : ((q ^ m : ℝ) : ℂ) * F (q ^ m * lam) =
      ((q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n / (lam : ℂ)) *
        ((q : ℂ) ^ ((m + n) * (m + n - 1) / 2) * ((lam : ℂ) / z) ^ (m + n)) /
        qThetaFn (q : ℂ) ((lam : ℂ) / z) := by
    dsimp [F]; push_cast
    rw [show (q : ℂ) ^ m * (((q : ℂ) ^ m * (lam : ℂ)) ^ n /
        (qThetaFn (q : ℂ) ((q : ℂ) ^ m * (lam : ℂ) / z) * ((q : ℂ) ^ m * (lam : ℂ)))) =
        ((q : ℂ) ^ m * (lam : ℂ)) ^ n /
          (qThetaFn (q : ℂ) ((q : ℂ) ^ m * ((lam : ℂ) / z)) * (lam : ℂ)) by
      rw [mul_div_assoc]; field_simp [hqn0, hlam0]]
    rw [qThetaFn_qpow_mul hqnorm hq_ne m (div_ne_zero hlam0 hz0), zpow_neg, zpow_neg,
      mul_zpow, ← zpow_mul, mul_comm m n, div_zpow, inv_div]
    calc (q : ℂ) ^ (n * m) * (lam : ℂ) ^ n /
          ((z ^ m / (lam : ℂ) ^ m) * ((q : ℂ) ^ (m * (m - 1) / 2))⁻¹ *
            qThetaFn (q : ℂ) ((lam : ℂ) / z) * (lam : ℂ))
        = (((q : ℂ) ^ (n * m) * (q : ℂ) ^ (m * (m - 1) / 2)) *
            ((lam : ℂ) ^ n * (lam : ℂ) ^ m / z ^ m)) /
            (qThetaFn (q : ℂ) ((lam : ℂ) / z) * (lam : ℂ)) := by
          field_simp [zpow_ne_zero m hlam0, zpow_ne_zero m hz0, zpow_ne_zero _ hq_ne]
      _ = ((q : ℂ) ^ (-(n * (n - 1) / 2)) * (q : ℂ) ^ ((m + n) * (m + n - 1) / 2)) *
            (z ^ n * (((lam : ℂ) ^ (m + n)) / z ^ (m + n))) /
            (qThetaFn (q : ℂ) ((lam : ℂ) / z) * (lam : ℂ)) := by
          rw [← zpow_add₀ hq_ne, hexp, zpow_add₀ hq_ne, zpow_add₀ hlam0, zpow_add₀ hz0]
          field_simp [zpow_ne_zero n hz0, zpow_ne_zero m hz0]
      _ = _ := by rw [div_zpow]; ring
  rw [hterm, norm_div, norm_mul, norm_div, norm_mul, norm_mul, norm_zpow, norm_zpow,
    Complex.norm_of_nonneg hq0.le, Complex.norm_of_nonneg hlam_pos.le, norm_zpow,
    Complex.norm_of_nonneg hq0.le, norm_zpow,
    div_eq_mul_inv _ ‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖]
  have hden_ge := hc0 lam ⟨hlam.1.le, hlam.2⟩
  have hlz_pow : ‖(lam : ℂ) / z‖ ^ (m + n) ≤ R ^ |m + n| := by
    rcases le_or_gt 0 (m + n) with hk | hk
    · lift (m + n) to ℕ using hk with k
      rw [Int.abs_natCast, zpow_natCast]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
      rw [norm_div, Complex.norm_of_nonneg hlam_pos.le]
      calc lam / ‖z‖ ≤ 1 / ‖z‖ := div_le_div_of_nonneg_right hlam.2 (norm_nonneg z)
        _ = ‖z‖⁻¹ := one_div _
        _ ≤ R := le_max_left _ _
    · have hk' : 0 ≤ -(m + n) := by omega
      lift -(m + n) to ℕ using hk' with k hk_eq
      have hmn_eq : m + n = -(k : ℤ) := by omega
      rw [hmn_eq, abs_neg, Int.abs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
      refine pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) ?_ k
      rw [norm_div, inv_div, Complex.norm_of_nonneg hlam_pos.le]
      calc ‖z‖ / lam ≤ ‖z‖ / q := div_le_div_of_nonneg_left (norm_nonneg z) hq0 hlam.1.le
        _ = q⁻¹ * ‖z‖ := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ R := le_max_right _ _
  have hq_tri := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (abs_tri_le_tri (m + n))
  have hlam_inv : lam⁻¹ ≤ q⁻¹ := inv_anti₀ hq0 hlam.1.le
  have h1 : q ^ (-(n * (n - 1) / 2)) * ‖z‖ ^ n * lam⁻¹ ≤
      q ^ (-(n * (n - 1) / 2)) * ‖z‖ ^ n * q⁻¹ := by gcongr
  have h2' :
      (‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖)⁻¹ ≤ c0⁻¹ := inv_anti₀ hc0_pos hden_ge
  calc (q ^ (-(n * (n - 1) / 2)) * ‖z‖ ^ n / lam) *
        (q ^ ((m + n) * (m + n - 1) / 2) * ‖(lam : ℂ) / z‖ ^ (m + n)) *
        ‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖⁻¹
      ≤ (q ^ (-(n * (n - 1) / 2)) * ‖z‖ ^ n * q⁻¹) *
          (q ^ (|m + n| * (|m + n| - 1) / 2 : ℤ) * R ^ |m + n|) * c0⁻¹ := by
        rw [div_eq_mul_inv (q ^ (-(n * (n - 1) / 2)) * ‖z‖ ^ n) lam]
        gcongr
    _ = K * (q ^ (|m + n| * (|m + n| - 1) / 2 : ℤ) * R ^ |m + n|) := by dsimp [K]; ring

/-- Table 1, Pair (4) for `qLaplaceTheta` ($n \in \mathbb{Z}$):
$\mathcal{L}_{q,\theta}\{t^n\}(z) = q^{-n(n-1)/2} z^n$ for
$z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceTheta_zpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q (fun t ↦ t ^ n) z = (q : ℂ) ^ (-(n * (n - 1) / 2)) * z ^ n := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  refine qLaplaceTheta_of_qLaplaceDiscrete_ae_eq hq0 hq1 hz
    (integrableOn_zpow_div_qThetaFn hq0 hq1 hz n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
  have hlam_pos : 0 < lam := hq0.trans hlam.1
  have hθ : qThetaFn (q : ℂ) ((lam : ℂ) / z) ≠ 0 :=
    qThetaFn_ne_zero_of_slitPlane hq0 hq1 (ofReal_div_mem_slitPlane hlam_pos hz)
  exact qLaplaceDiscrete_zpow hq0 hq1 (Complex.ofReal_ne_zero.mpr hlam_pos.ne') hz0 hθ n

/-- Natural-power specialization of Table 1, Pair (4) for `qLaplaceE`. -/
theorem qLaplaceE_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    qLaplaceE q (fun t ↦ t ^ n) z = (q : ℂ) ^ (-(n.choose 2 : ℤ)) * z ^ n := by
  have h := qLaplaceE_cpow hq0 hq1 (n : ℂ) hz
  have hpow : (fun t : ℂ ↦ t ^ (n : ℂ)) = fun t : ℂ ↦ t ^ n := by
    ext t; exact Complex.cpow_natCast t n
  rw [hpow, Complex.cpow_natCast] at h
  have hexp : ((-((n.choose 2 : ℕ) : ℤ) : ℤ) : ℂ) = -((n : ℂ) * ((n : ℂ) - 1) / 2) := by
    rw [nat_choose_two_cast_int n]
    rw [Int.cast_neg, int_mul_pred_div_two_cast'' (n : ℤ)]
    push_cast; rfl
  rw [h, ← hexp, Complex.cpow_intCast]

/-- Natural-power specialization of Table 1, Pair (4) for `qLaplaceDiscrete`. -/
theorem qLaplaceDiscrete_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam z : ℂ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0) (n : ℕ) :
    qLaplaceDiscrete q lam (fun t ↦ t ^ n) z = (q : ℂ) ^ (-(n.choose 2 : ℤ)) * z ^ n := by
  have h := qLaplaceDiscrete_zpow hq0 hq1 hlam hz hθ (n : ℤ)
  simpa only [zpow_natCast, nat_choose_two_cast_int] using h

/-- Natural-power specialization of Table 1, Pair (4) for `qLaplaceTheta`. -/
theorem qLaplaceTheta_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q (fun t ↦ t ^ n) z = (q : ℂ) ^ (-(n.choose 2 : ℤ)) * z ^ n := by
  have h := qLaplaceTheta_zpow hq0 hq1 (n : ℤ) hz
  simpa only [zpow_natCast, nat_choose_two_cast_int] using h

end TablePair4

end Papers.arxiv_2611_12688

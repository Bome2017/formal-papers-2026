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

public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.LaplaceTable
public import Papers.arxiv_2611_12688.ThetaIdentities

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.RamanujanPsi11
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Explicit $q$-Laplace Transform Pairs (5)--(10) of Table 1

This module formalizes the remaining explicit transform pairs (5)--(10) of Table 1 (`tab:qLaplace`)
in `arXiv:2611.12688v1` for the three $q$-Laplace transforms `qLaplaceE`, `qLaplaceTheta`, and
`qLaplaceDiscrete`:

* General power-series and finite-sum interchange theorems (`qLaplaceDiscrete_tsum_pow`,
  `qLaplaceTheta_tsum_pow`, `qLaplaceE_tsum_pow`, and their finite-sum corollaries).
* Table 1, Pair (7): $(-a t; q)_\infty (-b q / t; q)_\infty \mapsto
  (a b; q)_\infty / ((a z; q)_\infty (b / z; q)_\infty)$ via Ramanujan's ${}_1\psi_1$ summation.
* Table 1, Pairs (5) and (6): $(-a t; q)_\infty \mapsto 1 / (a z; q)_\infty$ and
  $(-b q / t; q)_\infty \mapsto 1 / (b / z; q)_\infty$.
* Table 1, Pair (8): $(-a t; q)_\infty / (-b t; q)_\infty = {}_2\phi_1(0, a / b; 0; q, -b t)$ on
  $\lVert b t \rVert < 1$ (with the full global transforms into $\mathrm{U}_{q, e}(0, a / b; b z)$
  for $e = E, \theta$ proved via meromorphic continuation in `AnalyticKummer`).
* Table 1, Pair (9): ${}_1\phi_1(q^{-n}; 0; q, -t q^n) \mapsto (z; q)_n$.
* Table 1, Pair (10): ${}_r\phi_{s+1}(a_1, \dots, a_r; b_1, \dots, b_s, 0; q, -t) \mapsto
  {}_r\phi_s(a_1, \dots, a_r; b_1, \dots, b_s; q, z)$ for both $r \le s$ (entire in $z$) and
  $r = s + 1$ ($\lVert z \rVert < 1$).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Set
open scoped Real

/-! ### Auxiliary Helpers -/

section Helpers

private lemma log_q_ne_zero''' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : (Real.log q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne

private lemma qNormConst_ne_zero' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (qNormConst q : ℂ) ≠ 0 := by
  rw [qNormConst_def, Complex.ofReal_div, Complex.ofReal_one, one_div]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (by nlinarith [Real.pi_pos, neg_pos.mpr (Real.log_neg hq0 hq1)])).ne')

private lemma ofReal_div_mem_slitPlane' {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (t : ℂ) / z ∈ Complex.slitPlane := by
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero hz)
  rcases Complex.mem_slitPlane_iff.mp hz with hre | him
  · exact Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
      simpa [Complex.div_re] using div_pos (mul_pos ht hre) hns
  · exact Complex.mem_slitPlane_iff.mpr <| Or.inr <| by
      simpa [Complex.div_im] using neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ht.ne' him) hns.ne')

private lemma inv_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z⁻¹ ∈ Complex.slitPlane := by simpa using ofReal_div_mem_slitPlane' zero_lt_one hz

private lemma integral_Ioc_inv_eq_neg_log' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (-(Real.log q : ℂ))⁻¹ * ∫ lam in Set.Ioc q 1, (lam : ℂ)⁻¹ = 1 := by
  have hreal : ∫ lam in Set.Ioc q 1, (lam : ℝ)⁻¹ = -Real.log q := by
    rw [← intervalIntegral.integral_of_le hq1.le, integral_inv_of_pos hq0 zero_lt_one,
      one_div, Real.log_inv]
  have hcomp : ∫ lam in Set.Ioc q 1, ((lam⁻¹ : ℝ) : ℂ) = ((-Real.log q : ℝ) : ℂ) := by
    rw [← hreal]; exact integral_ofReal (𝕜 := ℂ) (f := fun lam : ℝ ↦ lam⁻¹)
  rw [show (fun lam : ℝ ↦ (lam : ℂ)⁻¹) = fun lam : ℝ ↦ ((lam⁻¹ : ℝ) : ℂ) by
      ext; push_cast; rfl,
    hcomp, Complex.ofReal_neg, inv_mul_cancel₀ (neg_ne_zero.mpr (log_q_ne_zero''' hq0 hq1))]

private lemma qLaplaceTheta_of_qLaplaceDiscrete_ae_eq' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : ℂ → ℂ} {z C : ℂ} (hz : z ∈ Complex.slitPlane) (hInt : IntegrableOn
      (fun t : ℝ ↦ B (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))) (Set.Ioi 0))
    (hae : ∀ᵐ (lam : ℝ) ∂(volume.restrict (Set.Ioc q 1)),
      qLaplaceDiscrete q (lam : ℂ) B z = C) : qLaplaceTheta q B z = C := by
  rw [qLaplaceTheta_eq_integral_qLaplaceDiscrete hq0 hq1 hz hInt,
    show ∫ lam in Set.Ioc q 1, qLaplaceDiscrete q (lam : ℂ) B z / (lam : ℂ) =
      ∫ lam in Set.Ioc q 1, C * (lam : ℂ)⁻¹ from setIntegral_congr_ae measurableSet_Ioc (by
        filter_upwards [ae_imp_of_ae_restrict hae] with lam hlam hmem
        rw [hlam hmem, div_eq_mul_inv]), MeasureTheory.integral_const_mul,
    show (-1 / (Real.log q : ℂ)) * (C * ∫ lam in Set.Ioc q 1, (lam : ℂ)⁻¹) =
      C * ((-(Real.log q : ℂ))⁻¹ * ∫ lam in Set.Ioc q 1, (lam : ℂ)⁻¹) by
      rw [neg_div, one_div]; ring, integral_Ioc_inv_eq_neg_log' hq0 hq1, mul_one]

private lemma iUnion_Ioc_zpow_eq_Ioi' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (⋃ n : ℤ, Set.Ioc (q ^ (n + 1)) (q ^ n)) = Set.Ioi (0 : ℝ) := by
  ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  refine ⟨fun ⟨n, h1, _⟩ ↦ (zpow_pos hq0 (n + 1)).trans h1, fun ht ↦ ?_⟩
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  refine ⟨⌊Real.log t / Real.log q⌋, ?_, ?_⟩
  · conv_rhs => rw [← Real.exp_log ht]
    rw [show q ^ (⌊Real.log t / Real.log q⌋ + 1) =
        Real.exp (((⌊Real.log t / Real.log q⌋ : ℝ) + 1) * Real.log q) by
      rw [← Real.rpow_intCast q _, Real.rpow_def_of_pos hq0, mul_comm]; push_cast; rfl]
    exact Real.exp_lt_exp.mpr (by
      simpa only [div_mul_cancel₀ _ hlogq.ne] using
        mul_lt_mul_of_neg_right (Int.lt_floor_add_one (Real.log t / Real.log q)) hlogq)
  · conv_lhs => rw [← Real.exp_log ht]
    rw [show q ^ ⌊Real.log t / Real.log q⌋ = Real.exp ((⌊Real.log t / Real.log q⌋ : ℝ) *
        Real.log q) by rw [← Real.rpow_intCast q _, Real.rpow_def_of_pos hq0, mul_comm]]
    exact Real.exp_le_exp.mpr (by
      simpa only [div_mul_cancel₀ _ hlogq.ne] using
        mul_le_mul_of_nonpos_right (Int.floor_le (Real.log t / Real.log q)) hlogq.le)

private lemma pairwise_disjoint_Ioc_zpow' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : Pairwise
    fun i j : ℤ ↦ Disjoint (Set.Ioc (q ^ (i + 1)) (q ^ i)) (Set.Ioc (q ^ (j + 1)) (q ^ j)) := by
  intro i j hij; rw [Set.disjoint_iff]; intro t ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (show i + 1 ≤ j by omega)]
  · linarith [zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (show j + 1 ≤ i by omega)]

private lemma image_zpow_mul_Ioc' {q : ℝ} (hq0 : 0 < q) (n : ℤ) :
    (fun lam : ℝ ↦ q ^ n * lam) '' Set.Ioc q 1 = Set.Ioc (q ^ (n + 1)) (q ^ n) := by
  have hqn : 0 < q ^ n := zpow_pos hq0 n
  ext t; simp only [Set.mem_image, Set.mem_Ioc]; constructor
  · rintro ⟨lam, ⟨hl1, hl2⟩, rfl⟩
    exact ⟨by rw [zpow_add_one₀ hq0.ne']; exact mul_lt_mul_of_pos_left hl1 hqn,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left hl2 hqn.le⟩
  · rintro ⟨ht1, ht2⟩; refine ⟨(q ^ n)⁻¹ * t, ⟨?_, ?_⟩, ?_⟩
    · rwa [lt_inv_mul_iff₀ hqn, ← zpow_add_one₀ hq0.ne']
    · rwa [inv_mul_le_iff₀ hqn, mul_one]
    · rw [← mul_assoc, mul_inv_cancel₀ hqn.ne', one_mul]

private lemma integrableOn_of_dyadic_bound' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {F : ℝ → ℂ} (hF_cont : ContinuousOn F (Set.Ioi 0)) {bound : ℤ → ℝ}
    (hsum : Summable bound) (hpt : ∀ m : ℤ, ∀ lam ∈ Set.Ioc q 1,
      ‖((q ^ m : ℝ) : ℂ) * F (q ^ m * lam)‖ ≤ bound m) :
    IntegrableOn F (Set.Ioi (0 : ℝ)) := by
  have hbound : ∀ m : ℤ, ∫⁻ t in Set.Ioc (q ^ (m + 1)) (q ^ m), ‖F t‖ₑ ≤
      ENNReal.ofReal ((1 - q) * bound m) := fun m ↦ by
    rw [← image_zpow_mul_Ioc' hq0 m, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      measurableSet_Ioc (fun lam _ ↦ by
        simpa only [mul_one] using ((hasDerivAt_id' lam).const_mul (q ^ m)).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ (zpow_ne_zero m hq0.ne') h) (fun t ↦ ‖F t‖ₑ)]
    calc ∫⁻ lam in Set.Ioc q 1, ENNReal.ofReal |q ^ m| * ‖F (q ^ m * lam)‖ₑ
        ≤ ∫⁻ _ in Set.Ioc q 1, ENNReal.ofReal (bound m) := by
          refine setLIntegral_mono' measurableSet_Ioc fun lam hlam ↦ ?_
          have hqm : 0 < q ^ m := zpow_pos hq0 m
          rw [show ENNReal.ofReal |q ^ m| = ‖((q ^ m : ℝ) : ℂ)‖ₑ by
            rw [abs_of_pos hqm, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
              Complex.norm_of_nonneg hqm.le], ← eNorm_mul, eNorm_eq_nnNorm,
            ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
          exact ENNReal.ofReal_le_ofReal (hpt m lam hlam)
      _ = ENNReal.ofReal ((1 - q) * bound m) := by
          simp only [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
          rw [mul_comm (ENNReal.ofReal (bound m)), ← ENNReal.ofReal_mul (sub_nonneg.mpr hq1.le)]
  refine ⟨hF_cont.aestronglyMeasurable measurableSet_Ioi, lt_top_iff_ne_top.mpr ?_⟩
  rw [← iUnion_Ioc_zpow_eq_Ioi' hq0 hq1,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_zpow' hq0 hq1)]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (sub_nonneg.mpr hq1.le)
    ((norm_nonneg _).trans (hpt m 1 ⟨hq1, le_rfl⟩))) (hsum.mul_left (1 - q))]
  exact ENNReal.ofReal_ne_top

private lemma qThetaFn_continuousOn_compl_zero' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousOn (fun w : ℂ ↦ qThetaFn (q : ℂ) w) {0}ᶜ := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  refine DifferentiableOn.continuousOn (𝕜 := ℂ) fun w hw ↦ ?_
  have h1 : DifferentiableAt ℂ (fun t : ℂ ↦ TauCeti.qTheta (q : ℂ) (-t)) w :=
    ((TauCeti.differentiableOn_qTheta hqnorm (-w) (neg_ne_zero.mpr hw)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hw))).comp w differentiableAt_id.neg
  simpa only [funext (qThetaFn_def (q : ℂ))] using
    (h1.const_mul (TauCeti.qPochhammerInf (q : ℂ) q)).differentiableWithinAt (s := {0}ᶜ)

private lemma qThetaFn_inv_bound_on_Icc' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : ∃ c0 : ℝ, 0 < c0 ∧
      ∀ lam ∈ Set.Icc q 1, c0 ≤ ‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖ := by
  obtain ⟨lam0, hlam0, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨q, Set.left_mem_Icc.mpr hq1.le⟩ (((qThetaFn_continuousOn_compl_zero' hq0 hq1).comp
      (Continuous.continuousOn (by fun_prop)) fun _ hlam ↦ div_ne_zero
        (Complex.ofReal_ne_zero.mpr (hq0.trans_le (Set.mem_Icc.mp hlam).1).ne')
        (Complex.slitPlane_ne_zero hz)).norm)
  exact ⟨‖qThetaFn (q : ℂ) ((lam0 : ℂ) / z)‖, norm_pos_iff.mpr
    (qThetaFn_ne_zero_of_slitPlane hq0 hq1 (ofReal_div_mem_slitPlane' (hq0.trans_le hlam0.1)
      hz)), fun _ hlam ↦ hmin hlam⟩

private lemma integrableOn_qExpKernel_of_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : ℂ → ℂ} {z : ℂ} (hz : z ∈ Complex.slitPlane) (hIntθ : IntegrableOn
      (fun t : ℝ ↦ B (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))) (Set.Ioi 0)) :
    IntegrableOn
      (fun t : ℝ ↦ B (t : ℂ) * qExpKernel q ((t : ℂ) / z) / (t : ℂ)) (Set.Ioi 0) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hP_cont : ContinuousOn (fun t : ℝ ↦ qPeriodicP q ((t : ℂ) / z)) (Set.Ioi 0) := by
    rw [show (fun t : ℝ ↦ qPeriodicP q ((t : ℂ) / z)) = fun t : ℝ ↦ -(Real.log q : ℂ) *
        (qNormConst q : ℂ) * Complex.exp (Complex.log ((t : ℂ) / z / (Real.sqrt q : ℂ)) ^ 2 /
          (2 * (Real.log q : ℂ))) * qThetaFn (q : ℂ) ((t : ℂ) / z) by
      ext t; rw [qPeriodicP_def, qExpKernel_def]]
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const (ContinuousOn.cexp
      (ContinuousOn.div (ContinuousOn.pow (ContinuousOn.clog (Continuous.continuousOn
        (by fun_prop)) fun t ht ↦ by
          rw [show (t : ℂ) / z / (Real.sqrt q : ℂ) = ((t / Real.sqrt q : ℝ) : ℂ) / z by
            push_cast; ring]
          exact ofReal_div_mem_slitPlane' (div_pos ht (Real.sqrt_pos.mpr hq0)) hz) 2)
      continuousOn_const (fun _ _ ↦ mul_ne_zero two_ne_zero (log_q_ne_zero''' hq0 hq1)))))
      ((qThetaFn_continuousOn_compl_zero' hq0 hq1).comp (Continuous.continuousOn (by fun_prop))
        fun t ht ↦ div_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne') hz0)
  obtain ⟨lam0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨q, Set.left_mem_Icc.mpr hq1.le⟩
    (hP_cont.norm.mono fun t ht ↦ hq0.trans_le ht.1)
  let K : ℂ := (-1 / (Real.log q : ℂ)) / (qNormConst q : ℂ)
  have hg_bdd : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖K * qPeriodicP q
      ((t : ℂ) / z)‖ ≤ ‖K‖ * ‖qPeriodicP q ((lam0 : ℂ) / z)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← iUnion_Ioc_zpow_eq_Ioi' hq0 hq1] at ht
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ht; rw [← image_zpow_mul_Ioc' hq0 m] at hm
    obtain ⟨lam, hlam, rfl⟩ := hm; push_cast
    rw [mul_div_assoc, qPeriodicP_qpow_mul hq0 hq1 m (div_ne_zero
      (Complex.ofReal_ne_zero.mpr (hq0.trans hlam.1).ne') hz0), norm_mul]
    exact mul_le_mul_of_nonneg_left (hmax ⟨hlam.1.le, hlam.2⟩) (norm_nonneg K)
  refine MeasureTheory.IntegrableOn.congr_fun (Integrable.bdd_mul hIntθ
    ((continuousOn_const.mul hP_cont).aestronglyMeasurable measurableSet_Ioi) hg_bdd)
    (fun t ht ↦ ?_) measurableSet_Ioi
  have htz : (t : ℂ) / z ∈ Complex.slitPlane := ofReal_div_mem_slitPlane' ht hz
  have hkt := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1 (Complex.slitPlane_ne_zero htz)
    (qThetaFn_ne_zero_of_slitPlane hq0 hq1 htz)
  rw [kappaE_def, kappaTheta_def] at hkt
  rw [show qExpKernel q ((t : ℂ) / z) = K * qPeriodicP q ((t : ℂ) / z) /
      qThetaFn q ((t : ℂ) / z) by dsimp only [K]; rw [← mul_div_cancel_left₀
        (qExpKernel q ((t : ℂ) / z)) (qNormConst_ne_zero' hq0 hq1), hkt]; ring]
  dsimp only [Pi.mul_apply, K]; ring

private lemma qLaplaceE_of_qLaplaceDiscrete_ae_eq_of_theta' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : ℂ → ℂ} {z C : ℂ} (hz : z ∈ Complex.slitPlane) (hIntθ : IntegrableOn
      (fun t : ℝ ↦ B (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))) (Set.Ioi 0))
    (hae : ∀ᵐ (lam : ℝ) ∂(volume.restrict (Set.Ioc q 1)),
      qLaplaceDiscrete q (lam : ℂ) B z = C) : qLaplaceE q B z = C := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hIntE := integrableOn_qExpKernel_of_qThetaFn hq0 hq1 hz hIntθ
  rw [qLaplaceE_eq_integral_qLaplaceDiscrete hq0 hq1 hz hIntE, show ∫ lam in Set.Ioc q 1,
        qLaplaceDiscrete q (lam : ℂ) B z * qPeriodicP q ((lam : ℂ) / z) / (lam : ℂ) =
      ∫ lam in Set.Ioc q 1, C * (qPeriodicP q (z⁻¹ * (lam : ℂ)) / (lam : ℂ)) from
      setIntegral_congr_ae measurableSet_Ioc (by
        filter_upwards [ae_imp_of_ae_restrict hae] with lam hlam hmem
        rw [hlam hmem, div_eq_mul_inv (lam : ℂ) z, mul_comm (lam : ℂ) z⁻¹, mul_div_assoc]),
    MeasureTheory.integral_const_mul, show (-1 / (Real.log q : ℂ)) * (C * ∫ lam in Set.Ioc q 1,
        qPeriodicP q (z⁻¹ * (lam : ℂ)) / (lam : ℂ)) = C * ((-(Real.log q : ℂ))⁻¹ *
        ∫ lam in Set.Ioc q 1, qPeriodicP q (z⁻¹ * (lam : ℂ)) / (lam : ℂ)) by
      rw [neg_div, one_div]; ring, integral_qPeriodicP_eq_one hq0 hq1 (inv_ne_zero hz0), mul_one]

private lemma two_mul_tri_div_two (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd

private lemma ofReal_norm_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma summable_zpow_tri_mul_pow' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {R : ℝ}
    (hR : 0 ≤ R) : Summable fun k : ℤ ↦ q ^ (|k| * (|k| - 1) / 2 : ℤ) * R ^ |k| := by
  have hnat : Summable fun m : ℕ ↦ q ^ ((m : ℤ) * ((m : ℤ) - 1) / 2 : ℤ) * R ^ m := by
    have hlim : Tendsto (fun m : ℕ ↦ q ^ m * R) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const R
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
    have hexp : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) / 2 =
        (m : ℤ) * ((m : ℤ) - 1) / 2 + (m : ℤ) := by
      have := two_mul_tri_div_two (m : ℤ)
      have h2 := two_mul_tri_div_two ((m + 1 : ℕ) : ℤ); push_cast at h2 ⊢; linarith
    have hnn : 0 ≤ q ^ ((m : ℤ) * ((m : ℤ) - 1) / 2 : ℤ) * R ^ m := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn, hexp, zpow_add₀ hq0.ne',
      zpow_natCast, pow_succ]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hm.le hnn)
  have hpos : Summable fun m : ℕ ↦
      q ^ (|(m : ℤ)| * (|(m : ℤ)| - 1) / 2 : ℤ) * R ^ |(m : ℤ)| :=
    hnat.congr fun m ↦ by simp [abs_of_nonneg (Int.natCast_nonneg m), zpow_natCast]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, by simpa [abs_neg] using hpos⟩

private lemma summable_prod_shift (w : ℕ → ℝ) (g : ℤ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hg_nn : ∀ r, 0 ≤ g r) (hw : Summable w) (hg : Summable g) :
    Summable fun p : ℕ × ℤ ↦ w p.1 * g (p.2 + (p.1 : ℤ)) := by
  refine (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hw_nn p.1) (hg_nn _))).mpr
    ⟨fun k ↦ (hg.comp_injective (add_left_injective (k : ℤ))).mul_left (w k), ?_⟩
  have hconst : ∀ k : ℕ,
      (∑' n : ℤ, w k * g (n + (k : ℤ))) = w k * ∑' r : ℤ, g r := fun k ↦ by
    rw [tsum_mul_left]; congr 1
    simpa only [Equiv.coe_addRight] using (Equiv.addRight (k : ℤ)).tsum_eq g
  simp_rw [hconst]; exact hw.mul_right _

private lemma summable_tsum_shift (w : ℕ → ℝ) (g : ℤ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hg_nn : ∀ r, 0 ≤ g r) (hw : Summable w) (hg : Summable g) :
    Summable fun m : ℤ ↦ ∑' k : ℕ, w k * g (m + (k : ℤ)) :=
  ((summable_prod_of_nonneg (fun p : ℤ × ℕ ↦ mul_nonneg (hw_nn p.2) (hg_nn _))).mp
    ((summable_prod_shift w g hw_nn hg_nn hw hg).comp_injective Prod.swap_injective)).2

private lemma abs_tri_le_tri' (k : ℤ) : |k| * (|k| - 1) / 2 ≤ k * (k - 1) / 2 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]
  · have := two_mul_tri_div_two k; have := two_mul_tri_div_two (-k); rw [abs_of_neg hk]; linarith

private lemma int_mul_pred_div_two_add (n k : ℤ) :
    k * n + n * (n - 1) / 2 = -(k * (k - 1) / 2) + (n + k) * (n + k - 1) / 2 := by
  have := two_mul_tri_div_two n; have := two_mul_tri_div_two k
  have := two_mul_tri_div_two (n + k); linarith

private lemma nat_choose_two_cast_int' (n : ℕ) :
    ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
  rw [Nat.choose_two_right, Int.natCast_ediv]; cases n <;> simp

private lemma int_neg_succ_tri (m : ℕ) :
    -(m + 1 : ℤ) * (-(m + 1 : ℤ) - 1) / 2 = ((m + 2).choose 2 : ℤ) := by
  have := two_mul_tri_div_two (-(m + 1 : ℤ)); have := two_mul_tri_div_two ((m : ℤ) + 2)
  have h3 := nat_choose_two_cast_int' (m + 2); push_cast at h3 ⊢; linarith

private lemma summable_pow_choose_two_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℝ) :
    Summable fun k : ℕ ↦ q ^ (k.choose 2) * r ^ k := by
  have hlim : Tendsto (fun k : ℕ ↦ q ^ k * |r|) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const |r|
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0.le _),
    abs_of_nonneg (pow_nonneg hq0.le _), abs_pow, abs_pow, show (k + 1).choose 2 = k.choose 2 + k
      by rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm], pow_add, pow_succ]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hk.le
    (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (abs_nonneg _) _)))

end Helpers

/-! ### Power-Series and Finite-Sum Interchange Theorems -/

section PowerSeriesTransform

private lemma summable_power_series_at_point {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {c : ℕ → ℂ} {z : ℂ} (hz0 : z ≠ 0)
    (hcs : Summable fun k : ℕ ↦ ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) (t : ℂ) :
    Summable fun k : ℕ ↦ ‖c k * t ^ k‖ := by
  obtain ⟨M, hM⟩ :=
    (summable_pow_choose_two_mul_pow hq0 hq1 (‖t‖ / ‖z‖)).tendsto_atTop_zero.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hcs.mul_left M)
  rw [norm_mul, norm_pow, show ‖c k‖ * ‖t‖ ^ k =
      (q ^ (k.choose 2) * (‖t‖ / ‖z‖) ^ k) *
        (‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) by
    rw [zpow_neg, zpow_natCast, div_pow]
    field_simp [pow_ne_zero (k.choose 2) hq0.ne', pow_ne_zero k (norm_pos_iff.mpr hz0).ne']]
  exact mul_le_mul_of_nonneg_right (hM ⟨k, rfl⟩) (by positivity)

private lemma qLaplaceDiscrete_pow_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam z : ℂ} (hlam : lam ≠ 0) (hz : z ≠ 0) (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0)
    (k : ℕ) (n : ℤ) :
    ((q : ℂ) ^ n * lam) ^ k / qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / z) =
      ((q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k / qThetaFn (q : ℂ) (lam / z)) *
        ((q : ℂ) ^ ((n + (k : ℤ)) * (n + (k : ℤ) - 1) / 2) *
          (lam / z) ^ (n + (k : ℤ))) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hlz0 : lam / z ≠ 0 := div_ne_zero hlam hz
  rw [mul_div_assoc ((q : ℂ) ^ n) lam z,
    qThetaFn_qpow_mul (ofReal_norm_lt_one hq0 hq1) hq_ne n hlz0,
    ← zpow_natCast ((q : ℂ) ^ n * lam) k, mul_zpow, ← zpow_mul, mul_comm n (k : ℤ),
    zpow_add₀ hlz0, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    show lam ^ k = z ^ k * (lam / z) ^ k by rw [div_pow]; field_simp [pow_ne_zero k hz]]
  have hexp : (k : ℤ) * n + n * (n - 1) / 2 =
      -(k.choose 2 : ℤ) + (n + (k : ℤ)) * (n + (k : ℤ) - 1) / 2 := by
    rw [nat_choose_two_cast_int' k]; exact int_mul_pred_div_two_add n (k : ℤ)
  calc (q : ℂ) ^ ((k : ℤ) * n) * (z ^ k * (lam / z) ^ k) /
        (((lam / z) ^ n)⁻¹ * ((q : ℂ) ^ (n * (n - 1) / 2))⁻¹ * qThetaFn (q : ℂ) (lam / z))
      = ((q : ℂ) ^ ((k : ℤ) * n + n * (n - 1) / 2) * z ^ k / qThetaFn (q : ℂ) (lam / z)) *
          ((lam / z) ^ n * (lam / z) ^ k) := by
        rw [zpow_add₀ hq_ne]; field_simp [hθ, zpow_ne_zero n hlz0, zpow_ne_zero _ hq_ne]
    _ = _ := by rw [hexp, zpow_add₀ hq_ne]; ring

private lemma zpow_tri_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ} (R : ℝ)
    (h1 : ‖w‖ ≤ R) (h2 : ‖w‖⁻¹ ≤ R) (m : ℤ) :
    q ^ (m * (m - 1) / 2) * ‖w‖ ^ m ≤ q ^ (|m| * (|m| - 1) / 2 : ℤ) * R ^ |m| := by
  refine mul_le_mul (zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (abs_tri_le_tri' m)) ?_
    (zpow_nonneg (norm_nonneg _) _) (zpow_nonneg hq0.le _)
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm with u; rw [Int.abs_natCast, zpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg w) h1 u
  · have hm' : 0 ≤ -m := by omega
    lift -m to ℕ using hm' with u hu
    rw [show m = -(u : ℤ) by omega, abs_neg, Int.abs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg w)) h2 u

private lemma summable_qLaplaceDiscrete_pow_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam z : ℂ} (hlam : lam ≠ 0) (hz : z ≠ 0) (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0)
    {c : ℕ → ℂ} (hcs : Summable fun k : ℕ ↦
      ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) :
    Summable fun p : ℕ × ℤ ↦ c p.1 * ((q : ℂ) ^ p.2 * lam) ^ p.1 /
      qThetaFn (q : ℂ) ((q : ℂ) ^ p.2 * lam / z) := by
  let R : ℝ := max ‖lam / z‖ ‖lam / z‖⁻¹
  have hmaj := summable_prod_shift (fun k : ℕ ↦
      ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k / ‖qThetaFn (q : ℂ) (lam / z)‖)
    (fun r : ℤ ↦ q ^ (|r| * (|r| - 1) / 2 : ℤ) * R ^ |r|) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity) (hcs.div_const _)
    (summable_zpow_tri_mul_pow' hq0 hq1 (le_trans (norm_nonneg _) (le_max_left _ _)))
  refine Summable.of_norm_bounded hmaj fun ⟨k, n⟩ ↦ ?_
  rw [mul_div_assoc, qLaplaceDiscrete_pow_term hq0 hq1 hlam hz hθ k n, show ‖c k *
      ((q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k / qThetaFn (q : ℂ) (lam / z) *
        ((q : ℂ) ^ ((n + (k : ℤ)) * (n + (k : ℤ) - 1) / 2) *
          (lam / z) ^ (n + (k : ℤ))))‖ = (‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k /
        ‖qThetaFn (q : ℂ) (lam / z)‖) * (q ^ ((n + (k : ℤ)) * (n + (k : ℤ) - 1) / 2) *
        ‖lam / z‖ ^ (n + (k : ℤ))) by
    simp only [norm_mul, norm_div, norm_zpow, norm_pow, Complex.norm_of_nonneg hq0.le]; ring]
  exact mul_le_mul_of_nonneg_left (zpow_tri_bound hq0 hq1 R (le_max_left _ _)
    (le_max_right _ _) (n + (k : ℤ))) (by positivity)

/-- Power-series interchange for `qLaplaceDiscrete` when
`∑' k, ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k < ∞`. -/
theorem qLaplaceDiscrete_tsum_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam z : ℂ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0) {c : ℕ → ℂ}
    (hcs : Summable fun k : ℕ ↦ ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) :
    qLaplaceDiscrete q lam (fun t ↦ ∑' k : ℕ, c k * t ^ k) z =
      ∑' k : ℕ, c k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k := by
  have hprod := summable_qLaplaceDiscrete_pow_prod hq0 hq1 hlam hz hθ hcs
  rw [qLaplaceDiscrete_def, show (∑' n : ℤ, (∑' k : ℕ, c k * ((q : ℂ) ^ n * lam) ^ k) /
        qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / z)) = ∑' n : ℤ, ∑' k : ℕ,
        c k * ((q : ℂ) ^ n * lam) ^ k / qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / z) from
      tsum_congr fun n ↦ by rw [← tsum_div_const],
    show (∑' n : ℤ, ∑' k : ℕ, c k * ((q : ℂ) ^ n * lam) ^ k / qThetaFn (q : ℂ)
        ((q : ℂ) ^ n * lam / z)) = ∑' k : ℕ, ∑' n : ℤ, c k * ((q : ℂ) ^ n * lam) ^ k /
        qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / z) from by
      simpa only [Function.comp_def] using hprod.tsum_comm'
        (fun k ↦ hprod.comp_injective (Prod.mk_right_injective k))
        (fun n ↦ hprod.comp_injective (Prod.mk_left_injective n))]
  refine tsum_congr fun k ↦ ?_
  have hpow := qLaplaceDiscrete_pow hq0 hq1 hlam hz hθ k; rw [qLaplaceDiscrete_def] at hpow
  rw [show (∑' n : ℤ, c k * ((q : ℂ) ^ n * lam) ^ k / qThetaFn (q : ℂ)
        ((q : ℂ) ^ n * lam / z)) = c k * ∑' n : ℤ, ((q : ℂ) ^ n * lam) ^ k /
        qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / z) by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring, hpow, mul_assoc]

private lemma continuousOn_tsum_pow_div_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) {c : ℕ → ℂ}
    (hcs : Summable fun k : ℕ ↦ ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) :
    ContinuousOn (fun t : ℝ ↦ (∑' k : ℕ, c k * (t : ℂ) ^ k) /
      (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))) (Set.Ioi 0) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hB_cont : Continuous (fun t : ℝ ↦ ∑' k : ℕ, c k * (t : ℂ) ^ k) := by
    rw [continuous_iff_continuousAt]; intro t0
    have hR0 : Summable fun k : ℕ ↦ ‖c k‖ * (|t0| + 1) ^ k := by
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ |t0| + 1)] using
        summable_power_series_at_point hq0 hq1 hz0 hcs ((|t0| + 1 : ℝ) : ℂ)
    exact (continuousOn_tsum (fun k ↦ (by fun_prop :
        Continuous fun t : ℝ ↦ c k * (t : ℂ) ^ k).continuousOn) hR0 fun k t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t)
        (by linarith [abs_sub_abs_le_abs_sub t t0]) k) (norm_nonneg _)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  exact ContinuousOn.div hB_cont.continuousOn (((qThetaFn_continuousOn_compl_zero' hq0 hq1).comp
      (Continuous.continuousOn (by fun_prop)) fun t ht ↦ div_ne_zero
      (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne') hz0).mul
      (Continuous.continuousOn (by fun_prop))) fun t ht ↦ mul_ne_zero
    (qThetaFn_ne_zero_of_slitPlane hq0 hq1 (ofReal_div_mem_slitPlane' ht hz))
    (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne')

private lemma dyadic_tsum_pow_term_le {q c0 R : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc0_pos : 0 < c0) {z : ℂ} (hz : z ∈ Complex.slitPlane) (hR1 : ‖z‖⁻¹ ≤ R)
    (hR2 : q⁻¹ * ‖z‖ ≤ R) (c : ℕ → ℂ) {lam : ℝ} (hlam : lam ∈ Set.Ioc q 1)
    (hc0 : c0 ≤ ‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖) (m : ℤ) (k : ℕ) :
    ‖((q ^ m : ℝ) : ℂ) * (c k * ((q ^ m * lam : ℝ) : ℂ) ^ k) / (qThetaFn (q : ℂ)
        (((q ^ m * lam : ℝ) : ℂ) / z) * ((q ^ m * lam : ℝ) : ℂ))‖ ≤
      (c0⁻¹ * q⁻¹) * (‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) *
        (q ^ (|m + (k : ℤ)| * (|m + (k : ℤ)| - 1) / 2 : ℤ) * R ^ |m + (k : ℤ)|) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlam_pos : 0 < lam := hq0.trans hlam.1
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  rw [show ((q ^ m : ℝ) : ℂ) * (c k * ((q ^ m * lam : ℝ) : ℂ) ^ k) /
        (qThetaFn (q : ℂ) (((q ^ m * lam : ℝ) : ℂ) / z) * ((q ^ m * lam : ℝ) : ℂ)) =
      c k * ((q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k * (lam : ℂ)⁻¹) * ((q : ℂ) ^
        ((m + (k : ℤ)) * (m + (k : ℤ) - 1) / 2) * ((lam : ℂ) / z) ^ (m + (k : ℤ))) /
        qThetaFn (q : ℂ) ((lam : ℂ) / z) by
    push_cast; rw [show (q : ℂ) ^ m * (c k * ((q : ℂ) ^ m * (lam : ℂ)) ^ k) / (qThetaFn q
        ((q : ℂ) ^ m * (lam : ℂ) / z) * ((q : ℂ) ^ m * (lam : ℂ))) = c k * (((q : ℂ) ^ m *
        (lam : ℂ)) ^ k / qThetaFn q ((q : ℂ) ^ m * (lam : ℂ) / z)) / (lam : ℂ) by
        field_simp [zpow_ne_zero m (Complex.ofReal_ne_zero.mpr hq0.ne'), hlam0],
      qLaplaceDiscrete_pow_term hq0 hq1 hlam0 hz0 (qThetaFn_ne_zero_of_slitPlane hq0 hq1
        (ofReal_div_mem_slitPlane' hlam_pos hz)) k m]; ring]
  simp only [norm_div, norm_mul, norm_inv, norm_zpow, norm_pow, Complex.norm_of_nonneg hq0.le,
    Complex.norm_of_nonneg hlam_pos.le]
  have htri' := zpow_tri_bound hq0 hq1 (w := (lam : ℂ) / z) R (by
      rw [norm_div, Complex.norm_of_nonneg hlam_pos.le]
      exact ((div_le_div_of_nonneg_right hlam.2 (norm_nonneg z)).trans_eq (one_div _)).trans hR1)
    (by rw [norm_div, inv_div, Complex.norm_of_nonneg hlam_pos.le]
        exact ((div_le_div_of_nonneg_left (norm_nonneg z) hq0 hlam.1.le).trans_eq
          (by rw [div_eq_mul_inv, mul_comm])).trans hR2) (m + (k : ℤ))
  have hlam_inv : lam⁻¹ ≤ q⁻¹ := inv_anti₀ hq0 hlam.1.le
  have hθ_inv : ‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖⁻¹ ≤ c0⁻¹ :=
    inv_anti₀ hc0_pos hc0
  have hR_nn : 0 ≤ R := (inv_nonneg.mpr (norm_nonneg z)).trans hR1
  rw [← show ‖(lam : ℂ) / z‖ = lam / ‖z‖ by
      rw [norm_div, Complex.norm_of_nonneg hlam_pos.le], div_eq_mul_inv]
  exact (le_of_eq (by ac_rfl)).trans <| (by gcongr :
    ‖c k‖ * (q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k * lam⁻¹) * (q ^ ((m + (k : ℤ)) *
      (m + (k : ℤ) - 1) / 2) * ‖(lam : ℂ) / z‖ ^ (m + (k : ℤ))) *
      ‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖⁻¹ ≤
    ‖c k‖ * (q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k * q⁻¹) * (q ^ (|m + (k : ℤ)| *
      (|m + (k : ℤ)| - 1) / 2 : ℤ) * R ^ |m + (k : ℤ)|) * c0⁻¹).trans_eq (by ac_rfl)

private lemma tsum_norm_le_of_le_shift {f : ℕ → ℂ} {w : ℕ → ℝ} {g : ℤ → ℝ}
    (m : ℤ) (hw_nn : ∀ k, 0 ≤ w k) (hg_nn : ∀ r, 0 ≤ g r) (hw : Summable w)
    (hg : Summable g) (hle : ∀ k : ℕ, ‖f k‖ ≤ w k * g (m + (k : ℤ))) :
    ‖∑' k : ℕ, f k‖ ≤ ∑' k : ℕ, w k * g (m + (k : ℤ)) := by
  have hcol : Summable fun k : ℕ ↦ w k * g (m + (k : ℤ)) :=
    (summable_prod_shift w g hw_nn hg_nn hw hg).comp_injective (Prod.mk_left_injective m)
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hcol
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hle hcol)

private lemma integrableOn_tsum_pow_div_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) {c : ℕ → ℂ}
    (hcs : Summable fun k : ℕ ↦ ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) :
    IntegrableOn (fun t : ℝ ↦ (∑' k : ℕ, c k * (t : ℂ) ^ k) /
      (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨c0, hc0_pos, hc0⟩ := qThetaFn_inv_bound_on_Icc' hq0 hq1 hz
  have htri := summable_zpow_tri_mul_pow' hq0 hq1 (R := max (‖z‖⁻¹) (q⁻¹ * ‖z‖))
    (le_trans (inv_nonneg.mpr (norm_nonneg z)) (le_max_left _ _))
  refine integrableOn_of_dyadic_bound' hq0 hq1
    (continuousOn_tsum_pow_div_qThetaFn hq0 hq1 hz hcs) (summable_tsum_shift
      (fun k : ℕ ↦ (c0⁻¹ * q⁻¹) * (‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k))
      (fun r : ℤ ↦ q ^ (|r| * (|r| - 1) / 2 : ℤ) *
        (max (‖z‖⁻¹) (q⁻¹ * ‖z‖)) ^ |r|)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (hcs.mul_left _) htri)
    fun m lam hlam ↦ ?_
  rw [show ((q ^ m : ℝ) : ℂ) * ((∑' k : ℕ, c k * ((q ^ m * lam : ℝ) : ℂ) ^ k) /
        (qThetaFn (q : ℂ) (((q ^ m * lam : ℝ) : ℂ) / z) * ((q ^ m * lam : ℝ) : ℂ))) =
      ∑' k : ℕ, ((q ^ m : ℝ) : ℂ) * (c k * ((q ^ m * lam : ℝ) : ℂ) ^ k) /
        (qThetaFn (q : ℂ) (((q ^ m * lam : ℝ) : ℂ) / z) * ((q ^ m * lam : ℝ) : ℂ)) by
    rw [mul_div_assoc', ← tsum_mul_left, ← tsum_div_const]]
  exact tsum_norm_le_of_le_shift m (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (hcs.mul_left _) htri (dyadic_tsum_pow_term_le hq0 hq1 hc0_pos hz (le_max_left _ _)
      (le_max_right _ _) c hlam (hc0 lam ⟨hlam.1.le, hlam.2⟩) m)

private lemma ae_qLaplaceDiscrete_tsum_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) {c : ℕ → ℂ}
    (hcs : Summable fun k : ℕ ↦ ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) :
    ∀ᵐ (lam : ℝ) ∂(volume.restrict (Set.Ioc q 1)),
      qLaplaceDiscrete q (lam : ℂ) (fun t ↦ ∑' k : ℕ, c k * t ^ k) z =
        ∑' k : ℕ, c k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
  exact qLaplaceDiscrete_tsum_pow hq0 hq1
    (Complex.ofReal_ne_zero.mpr (hq0.trans hlam.1).ne') (Complex.slitPlane_ne_zero hz)
    (qThetaFn_ne_zero_of_slitPlane hq0 hq1
      (ofReal_div_mem_slitPlane' (hq0.trans hlam.1) hz)) hcs

/-- Power-series interchange for `qLaplaceTheta` on $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceTheta_tsum_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) {c : ℕ → ℂ}
    (hcs : Summable fun k : ℕ ↦ ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) :
    qLaplaceTheta q (fun t ↦ ∑' k : ℕ, c k * t ^ k) z =
      ∑' k : ℕ, c k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k :=
  qLaplaceTheta_of_qLaplaceDiscrete_ae_eq' hq0 hq1 hz (integrableOn_tsum_pow_div_qThetaFn hq0 hq1
    hz hcs) (ae_qLaplaceDiscrete_tsum_pow hq0 hq1 hz hcs)

/-- Power-series interchange for `qLaplaceE` on $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qLaplaceE_tsum_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) {c : ℕ → ℂ}
    (hcs : Summable fun k : ℕ ↦ ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) :
    qLaplaceE q (fun t ↦ ∑' k : ℕ, c k * t ^ k) z =
      ∑' k : ℕ, c k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k :=
  qLaplaceE_of_qLaplaceDiscrete_ae_eq_of_theta' hq0 hq1 hz (integrableOn_tsum_pow_div_qThetaFn hq0
    hq1 hz hcs) (ae_qLaplaceDiscrete_tsum_pow hq0 hq1 hz hcs)

private lemma sum_range_eq_tsum_trunc (N : ℕ) (f g : ℕ → ℂ) :
    (∑ k ∈ Finset.range N, f k * g k) = ∑' k : ℕ, (if k < N then f k else 0) * g k :=
  (tsum_eq_sum (s := Finset.range N) fun _ hk ↦ by simp [Finset.mem_range.not.mp hk]).trans
    (Finset.sum_congr rfl fun _ hk ↦ by simp [Finset.mem_range.mp hk]) |>.symm

private lemma sum_range_mul_mul_eq_tsum (N : ℕ) (c a b : ℕ → ℂ) :
    (∑ k ∈ Finset.range N, c k * a k * b k) =
      ∑' k : ℕ, (if k < N then c k else 0) * a k * b k := by
  simp_rw [mul_assoc]; exact sum_range_eq_tsum_trunc N c (fun k ↦ a k * b k)

private lemma summable_trunc_norm {q : ℝ} (c : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖if k < N then c k else 0‖ * q ^ (-(k.choose 2 : ℤ)) *
      ‖z‖ ^ k :=
  summable_of_ne_finset_zero (s := Finset.range N) fun _ hk ↦ by simp [Finset.mem_range.not.mp hk]

/-- Finite-sum specialization of `qLaplaceDiscrete_tsum_pow` on `Finset.range N`. -/
theorem qLaplaceDiscrete_sum_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam z : ℂ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0)
    (c : ℕ → ℂ) (N : ℕ) :
    qLaplaceDiscrete q lam (fun t ↦ ∑ k ∈ Finset.range N, c k * t ^ k) z =
      ∑ k ∈ Finset.range N, c k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k := by
  simp_rw [sum_range_eq_tsum_trunc N c,
    qLaplaceDiscrete_tsum_pow hq0 hq1 hlam hz hθ (summable_trunc_norm c N z),
    ← sum_range_mul_mul_eq_tsum N c]

/-- Finite-sum specialization of `qLaplaceTheta_tsum_pow` on `Finset.range N`. -/
theorem qLaplaceTheta_sum_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (c : ℕ → ℂ) (N : ℕ) :
    qLaplaceTheta q (fun t ↦ ∑ k ∈ Finset.range N, c k * t ^ k) z =
      ∑ k ∈ Finset.range N, c k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k := by
  simp_rw [sum_range_eq_tsum_trunc N c,
    qLaplaceTheta_tsum_pow hq0 hq1 hz (summable_trunc_norm c N z),
    ← sum_range_mul_mul_eq_tsum N c]

/-- Finite-sum specialization of `qLaplaceE_tsum_pow` on `Finset.range N`. -/
theorem qLaplaceE_sum_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (c : ℕ → ℂ) (N : ℕ) :
    qLaplaceE q (fun t ↦ ∑ k ∈ Finset.range N, c k * t ^ k) z =
      ∑ k ∈ Finset.range N, c k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k := by
  simp_rw [sum_range_eq_tsum_trunc N c,
    qLaplaceE_tsum_pow hq0 hq1 hz (summable_trunc_norm c N z),
    ← sum_range_mul_mul_eq_tsum N c]

end PowerSeriesTransform

/-! ### Table 1, Pairs (5) and (6) -/

section TablePairs5And6

private lemma qPochhammerInf_neg_mul_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a t : ℂ) :
    TauCeti.qPochhammerInf (-a * t) (q : ℂ) = ∑' k : ℕ,
      ((q : ℂ) ^ (k.choose 2) * a ^ k / TauCeti.qPochhammer (q : ℂ) q k) * t ^ k := by
  rw [← QCalculus.tsum_euler_qPochhammerInf (ofReal_norm_lt_one hq0 hq1) (-a * t)]
  refine tsum_congr fun k ↦ ?_
  rw [show (-a * t) ^ k = (-1 : ℂ) ^ k * a ^ k * t ^ k by rw [neg_mul, neg_pow, mul_pow]; ring,
    show (-1 : ℂ) ^ k * (q : ℂ) ^ k.choose 2 * ((-1 : ℂ) ^ k * a ^ k * t ^ k) /
        TauCeti.qPochhammer (q : ℂ) q k = ((-1 : ℂ) ^ k) ^ 2 * ((q : ℂ) ^ k.choose 2 * a ^ k /
        TauCeti.qPochhammer (q : ℂ) q k * t ^ k) by ring, neg_one_pow_sq, one_mul]

private lemma summable_inv_qPochhammer_mul_norm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a z : ℂ} (haz : ‖a * z‖ < 1) : Summable fun k : ℕ ↦
      ‖(q : ℂ) ^ (k.choose 2) * a ^ k / TauCeti.qPochhammer (q : ℂ) q k‖ *
        q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k := by
  refine (QCalculus.summable_norm_qBinomial_term (0 : ℂ)
    (ofReal_norm_lt_one hq0 hq1) haz).congr fun k ↦ ?_
  simp only [TauCeti.qPochhammer_zero_left, one_div, norm_mul, norm_div, norm_inv, norm_pow,
    Complex.norm_of_nonneg hq0.le, zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero (k.choose 2) hq0.ne']; ring

private lemma tsum_inv_qPochhammer_mul_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a z : ℂ} (haz : ‖a * z‖ < 1) :
    (∑' k : ℕ, ((q : ℂ) ^ (k.choose 2) * a ^ k / TauCeti.qPochhammer (q : ℂ) q k) *
        (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k) =
      1 / TauCeti.qPochhammerInf (a * z) (q : ℂ) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [← QCalculus.tsum_inv_qPochhammer_mul_pow (ofReal_norm_lt_one hq0 hq1) haz]
  refine tsum_congr fun k ↦ ?_
  rw [zpow_neg, zpow_natCast, mul_pow]; field_simp [pow_ne_zero (k.choose 2) hq_ne]

/-- Table 1, Pair (5) for `qLaplaceDiscrete` ($\lVert a z \rVert < 1$). -/
theorem qLaplaceDiscrete_qPochhammerInf_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a lam z : ℂ} (haz : ‖a * z‖ < 1) (hlam : lam ≠ 0) (hz : z ≠ 0)
    (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0) :
    qLaplaceDiscrete q lam (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ)) z =
      1 / TauCeti.qPochhammerInf (a * z) (q : ℂ) := by
  simp_rw [qPochhammerInf_neg_mul_tsum hq0 hq1 a,
    qLaplaceDiscrete_tsum_pow hq0 hq1 hlam hz hθ (summable_inv_qPochhammer_mul_norm hq0 hq1 haz),
    tsum_inv_qPochhammer_mul_eq hq0 hq1 haz]

/-- Table 1, Pair (5) for `qLaplaceTheta` ($\lVert a z \rVert < 1$, $z \notin (-\infty, 0]$). -/
theorem qLaplaceTheta_qPochhammerInf_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a z : ℂ} (haz : ‖a * z‖ < 1) (hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ)) z =
      1 / TauCeti.qPochhammerInf (a * z) (q : ℂ) := by
  simp_rw [qPochhammerInf_neg_mul_tsum hq0 hq1 a,
    qLaplaceTheta_tsum_pow hq0 hq1 hz (summable_inv_qPochhammer_mul_norm hq0 hq1 haz),
    tsum_inv_qPochhammer_mul_eq hq0 hq1 haz]

/-- Table 1, Pair (5) for `qLaplaceE` ($\lVert a z \rVert < 1$, $z \notin (-\infty, 0]$). -/
theorem qLaplaceE_qPochhammerInf_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a z : ℂ} (haz : ‖a * z‖ < 1) (hz : z ∈ Complex.slitPlane) :
    qLaplaceE q (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ)) z =
      1 / TauCeti.qPochhammerInf (a * z) (q : ℂ) := by
  simp_rw [qPochhammerInf_neg_mul_tsum hq0 hq1 a,
    qLaplaceE_tsum_pow hq0 hq1 hz (summable_inv_qPochhammer_mul_norm hq0 hq1 haz),
    tsum_inv_qPochhammer_mul_eq hq0 hq1 haz]

private lemma integrableOn_qPochhammerInf_div_qThetaFn_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b z : ℂ} (hbz : ‖b / z‖ < 1) (hz : z ∈ Complex.slitPlane) :
    IntegrableOn
      (fun t : ℝ ↦ TauCeti.qPochhammerInf (-b * (t : ℂ)) (q : ℂ) /
        (qThetaFn (q : ℂ) ((t : ℂ) / z⁻¹) * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  have hInt := integrableOn_tsum_pow_div_qThetaFn hq0 hq1 (inv_mem_slitPlane hz)
    (summable_inv_qPochhammer_mul_norm hq0 hq1 (by rwa [← div_eq_mul_inv]))
  refine hInt.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [qPochhammerInf_neg_mul_tsum hq0 hq1 b]

private lemma summable_tsum_pow_div_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam z : ℂ} (hlam : lam ≠ 0) (hz : z ≠ 0) (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0)
    {c : ℕ → ℂ} (hcs : Summable fun k : ℕ ↦ ‖c k‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k) :
    Summable fun n : ℤ ↦
      (∑' k : ℕ, c k * ((q : ℂ) ^ n * lam) ^ k) /
        qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / z) := by
  have hprod := summable_qLaplaceDiscrete_pow_prod hq0 hq1 hlam hz hθ hcs
  have hswap := hprod.comp_injective (Prod.swap_injective (α := ℤ) (β := ℕ))
  refine (hswap.hasSum.prod_fiberwise fun n ↦ ?_).summable
  rw [← tsum_div_const]
  exact (hprod.comp_injective (Prod.mk_left_injective n)).hasSum

/-- Table 1, Pair (6) for `qLaplaceDiscrete` ($\lVert b / z \rVert < 1$). -/
theorem qLaplaceDiscrete_qPochhammerInf_right {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b lam z : ℂ} (hbz : ‖b / z‖ < 1) (hlam : lam ≠ 0) (hz : z ≠ 0)
    (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0) :
    qLaplaceDiscrete q lam (fun t ↦ TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) z =
      1 / TauCeti.qPochhammerInf (b / z) (q : ℂ) := by
  have hθ_inv : qThetaFn (q : ℂ) (lam⁻¹ / z⁻¹) ≠ 0 := by
    rw [show lam⁻¹ / z⁻¹ = (lam / z)⁻¹ by field_simp [hlam, hz],
      qThetaFn_inv (ofReal_norm_lt_one hq0 hq1) (div_ne_zero hlam hz)]
    exact mul_ne_zero (inv_ne_zero (div_ne_zero hlam hz)) hθ
  have hsum : Summable fun n : ℤ ↦
      TauCeti.qPochhammerInf (-b * ((q : ℂ) ^ n * lam⁻¹)) (q : ℂ) /
        qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam⁻¹ / z⁻¹) := by
    refine (summable_tsum_pow_div_qThetaFn hq0 hq1 (inv_ne_zero hlam) (inv_ne_zero hz) hθ_inv
      (summable_inv_qPochhammer_mul_norm hq0 hq1 (by rwa [← div_eq_mul_inv]))).congr fun n ↦ ?_
    rw [← qPochhammerInf_neg_mul_tsum hq0 hq1 b]
  rw [show (fun t : ℂ ↦ TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) = fun t ↦
      TauCeti.qPochhammerInf (-b * ((q : ℂ) / t)) q by ext t; rw [mul_div_assoc],
    qLaplaceDiscrete_comp_q_div hq0 hq1 hlam (fun t ↦ TauCeti.qPochhammerInf (-b * t) q) hz hθ
      hsum,
    qLaplaceDiscrete_qPochhammerInf_left hq0 hq1 (by rwa [← div_eq_mul_inv])
      (inv_ne_zero hlam) (inv_ne_zero hz) hθ_inv, div_eq_mul_inv b z]

/-- Table 1, Pair (6) for `qLaplaceTheta` ($\lVert b / z \rVert < 1$, $z \notin (-\infty, 0]$). -/
theorem qLaplaceTheta_qPochhammerInf_right {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b z : ℂ} (hbz : ‖b / z‖ < 1) (hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q (fun t ↦ TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) z =
      1 / TauCeti.qPochhammerInf (b / z) (q : ℂ) := by
  have hInt := integrableOn_qPochhammerInf_div_qThetaFn_inv hq0 hq1 hbz hz
  rw [show (fun t : ℂ ↦ TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) = fun t ↦
      TauCeti.qPochhammerInf (-b * ((q : ℂ) / t)) q by ext t; rw [mul_div_assoc],
    qLaplaceTheta_comp_q_div hq0 hq1 (fun t ↦ TauCeti.qPochhammerInf (-b * t) q) hz hInt,
    qLaplaceTheta_qPochhammerInf_left hq0 hq1 (by rwa [← div_eq_mul_inv]) (inv_mem_slitPlane hz),
    div_eq_mul_inv b z]

/-- Table 1, Pair (6) for `qLaplaceE` ($\lVert b / z \rVert < 1$, $z \notin (-\infty, 0]$). -/
theorem qLaplaceE_qPochhammerInf_right {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b z : ℂ} (hbz : ‖b / z‖ < 1) (hz : z ∈ Complex.slitPlane) :
    qLaplaceE q (fun t ↦ TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) z =
      1 / TauCeti.qPochhammerInf (b / z) (q : ℂ) := by
  have hIntθ := integrableOn_qPochhammerInf_div_qThetaFn_inv hq0 hq1 hbz hz
  have hIntE := integrableOn_qExpKernel_of_qThetaFn
    (B := fun t ↦ TauCeti.qPochhammerInf (-b * t) (q : ℂ)) hq0 hq1 (inv_mem_slitPlane hz) hIntθ
  rw [show (fun t : ℂ ↦ TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) = fun t ↦
      TauCeti.qPochhammerInf (-b * ((q : ℂ) / t)) q by ext t; rw [mul_div_assoc],
    qLaplaceE_comp_q_div hq0 hq1 (fun t ↦ TauCeti.qPochhammerInf (-b * t) q) hz hIntE,
    qLaplaceE_qPochhammerInf_left hq0 hq1 (by rwa [← div_eq_mul_inv]) (inv_mem_slitPlane hz),
    div_eq_mul_inv b z]

end TablePairs5And6

/-! ### Table 1, Pair (7): Product $(-a t; q)_\infty (-b q / t; q)_\infty$ -/

section TablePair7

private lemma qPochhammer_mul_inv_pow_eq_prod_range {q t : ℂ} (hq : q ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer (t * (q ^ k)⁻¹) q k =
      ∏ j ∈ Finset.range k, (1 - t * (q ^ (j + 1))⁻¹) := by
  rw [TauCeti.qPochhammer_def, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  rw [mul_assoc, show (q ^ k)⁻¹ * q ^ (k - 1 - j) = (q ^ (j + 1))⁻¹ by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq,
      ← zpow_neg]
    congr 1; omega]

private lemma qPochhammerInf_neg_div_qpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {b lam : ℂ} (hb0 : b ≠ 0) (hlam : lam ≠ 0) (k : ℕ) :
    TauCeti.qPochhammerInf (-b * (q : ℂ) / ((q : ℂ) ^ k * lam)) (q : ℂ) =
      (-1 : ℂ) ^ k * (-b * (q : ℂ) / lam) ^ k * ((q : ℂ) ^ (k.choose 2 + k))⁻¹ *
        TauCeti.qPochhammer (-lam / b) (q : ℂ) k * TauCeti.qPochhammerInf (-b * q / lam) q := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [show -b * (q : ℂ) / ((q : ℂ) ^ k * lam) = -b * (q : ℂ) / lam * ((q : ℂ) ^ k)⁻¹ by
    field_simp [pow_ne_zero k hq_ne, hlam]]
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul (ofReal_norm_lt_one hq0 hq1)
    (-b * q / lam * ((q : ℂ) ^ k)⁻¹) k
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hq_ne), mul_one] at hfac
  rw [hfac, QCalculus.qPochhammer_mul_inv_pow_eq hq_ne (div_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr hb0) hq_ne) hlam) k,
    show (q : ℂ) / (-b * (q : ℂ) / lam) = -lam / b by field_simp [hb0, hlam, hq_ne],
    show (k + 1).choose 2 = k.choose 2 + k by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]]

private lemma qPochhammerInf_neg_mul_inv_qpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a lam : ℂ} (ha0 : a ≠ 0) (hlam : lam ≠ 0) (k : ℕ) :
    TauCeti.qPochhammerInf (-a * ((q ^ (k + 1) : ℂ)⁻¹ * lam)) (q : ℂ) =
      (-1 : ℂ) ^ (k + 1) * (-a * lam) ^ (k + 1) * ((q : ℂ) ^ (k + 2).choose 2)⁻¹ *
        TauCeti.qPochhammer ((q : ℂ) / (-a * lam)) (q : ℂ) (k + 1) *
        TauCeti.qPochhammerInf (-a * lam) (q : ℂ) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [show -a * ((q ^ (k + 1) : ℂ)⁻¹ * lam) = (-a * lam) * ((q : ℂ) ^ (k + 1))⁻¹ by ring]
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul (ofReal_norm_lt_one hq0 hq1)
    (-a * lam * ((q : ℂ) ^ (k + 1))⁻¹) (k + 1)
  rw [show -a * lam * ((q : ℂ) ^ (k + 1))⁻¹ * (q : ℂ) ^ (k + 1) = -a * lam by
    field_simp [pow_ne_zero (k + 1) hq_ne]] at hfac
  rw [hfac, QCalculus.qPochhammer_mul_inv_pow_eq hq_ne
    (mul_ne_zero (neg_ne_zero.mpr ha0) hlam) (k + 1)]

private lemma qPochhammerInf_mul_div_qThetaFn_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b lam z : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hlam : lam ≠ 0) (hz : z ≠ 0)
    (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0)
    (ha_inf : TauCeti.qPochhammerInf (-a * lam) (q : ℂ) ≠ 0)
    (hb_inf : TauCeti.qPochhammerInf (-b * (q : ℂ) / lam) (q : ℂ) ≠ 0) (n : ℤ) :
    TauCeti.qPochhammerInf (-a * ((q : ℂ) ^ n * lam)) (q : ℂ) *
        TauCeti.qPochhammerInf (-b * (q : ℂ) / ((q : ℂ) ^ n * lam)) (q : ℂ) /
        qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / z) =
      (TauCeti.qPochhammerInf (-a * lam) (q : ℂ) *
          TauCeti.qPochhammerInf (-b * (q : ℂ) / lam) (q : ℂ) / qThetaFn (q : ℂ) (lam / z)) *
        (QCalculus.psi11Ratio (-lam / b) (-a * lam) (q : ℂ) n * (b / z) ^ n) := by
  have hqnorm := ofReal_norm_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hlz0 : lam / z ≠ 0 := div_ne_zero hlam hz
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, QCalculus.psi11Ratio_ofNat,
      mul_div_assoc ((q : ℂ) ^ (k : ℤ)) lam z,
      qThetaFn_qpow_mul hqnorm hq_ne (k : ℤ) hlz0, zpow_natCast, zpow_natCast]
    have hA_fac : TauCeti.qPochhammerInf (-a * lam) (q : ℂ) = TauCeti.qPochhammer (-a * lam)
        q k * TauCeti.qPochhammerInf (-a * ((q : ℂ) ^ k * lam)) q := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm (-a * lam) k]; congr 2; ring
    have hAk_ne := left_ne_zero_of_mul (hA_fac ▸ ha_inf)
    rw [eq_div_of_mul_eq hAk_ne (by rw [mul_comm, ← hA_fac] : TauCeti.qPochhammerInf
        (-a * ((q : ℂ) ^ k * lam)) q * TauCeti.qPochhammer (-a * lam) q k =
        TauCeti.qPochhammerInf (-a * lam) q), qPochhammerInf_neg_div_qpow_mul hq0 hq1 hb0 hlam k,
      pow_add, ← nat_choose_two_cast_int' k, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      div_pow (-b * (q : ℂ)) lam k, neg_mul b (q : ℂ), neg_pow (b * (q : ℂ)), mul_pow,
      div_pow lam z k, div_pow b z k]
    field_simp [hAk_ne, hθ, pow_ne_zero k hlam, pow_ne_zero k hz,
      pow_ne_zero (k.choose 2) hq_ne, pow_ne_zero k hq_ne]; rw [neg_one_pow_sq k, mul_one]
  | negSucc m =>
    rw [QCalculus.psi11Ratio_negSucc, show (Int.negSucc m : ℤ) = -(m + 1 : ℤ) by omega,
      mul_div_assoc ((q : ℂ) ^ (-(m + 1 : ℤ))) lam z,
      qThetaFn_qpow_mul hqnorm hq_ne (-(m + 1 : ℤ)) hlz0, int_neg_succ_tri m,
      ← Nat.cast_add_one m]
    simp only [zpow_neg, zpow_natCast, inv_inv]
    have hA_fac : TauCeti.qPochhammerInf (-a * ((q ^ (m + 1) : ℂ)⁻¹ * lam)) (q : ℂ) =
        TauCeti.qPochhammer (-a * lam * ((q : ℂ) ^ (m + 1))⁻¹) (q : ℂ) (m + 1) *
          TauCeti.qPochhammerInf (-a * lam) (q : ℂ) := by
      rw [show -a * ((q ^ (m + 1) : ℂ)⁻¹ * lam) = (-a * lam) * ((q : ℂ) ^ (m + 1))⁻¹
          by ring, TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm _ (m + 1),
        show (-a * lam) * ((q : ℂ) ^ (m + 1))⁻¹ * (q : ℂ) ^ (m + 1) = -a * lam by
          field_simp [pow_ne_zero (m + 1) hq_ne]]
    have hB_fac : TauCeti.qPochhammerInf (-b * (q : ℂ) / lam) (q : ℂ) =
        TauCeti.qPochhammer (-b * q / lam) q (m + 1) *
          TauCeti.qPochhammerInf (-b * q / ((q ^ (m + 1) : ℂ)⁻¹ * lam)) q := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm (-b * q / lam) (m + 1)]
      congr 2; field_simp [pow_ne_zero (m + 1) hq_ne, hlam]
    have hBk_ne := left_ne_zero_of_mul (hB_fac ▸ hb_inf)
    have h_ratio : ∀ u : ℂ, (∏ j ∈ Finset.range (m + 1), ((q : ℂ) ^ (j + 1) - u)) =
        (∏ j ∈ Finset.range (m + 1), (q : ℂ) ^ (j + 1)) *
          TauCeti.qPochhammer (u * ((q : ℂ) ^ (m + 1))⁻¹) (q : ℂ) (m + 1) := fun u ↦ by
      rw [qPochhammer_mul_inv_pow_eq_prod_range hq_ne (m + 1), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [mul_sub, mul_one, show (q : ℂ) ^ (j + 1) * (u * ((q : ℂ) ^ (j + 1))⁻¹) = u by
          field_simp [pow_ne_zero (j + 1) hq_ne]]
    have hqprod_ne : (∏ j ∈ Finset.range (m + 1), (q : ℂ) ^ (j + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (j + 1) hq_ne
    have h_den_rev := QCalculus.qPochhammer_mul_inv_pow_eq hq_ne
      (div_ne_zero (neg_ne_zero.mpr hlam) hb0) (m + 1)
    have hqdiv' : (q : ℂ) / (-lam / b) = -b * (q : ℂ) / lam := by field_simp [hb0, hlam, hq_ne]
    have h_den_ne :
        TauCeti.qPochhammer ((-lam / b) * ((q : ℂ) ^ (m + 1))⁻¹) (q : ℂ) (m + 1) ≠ 0 := by
      rw [h_den_rev, hqdiv']
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hBk_ne <;> simp [hlam, hb0, hq_ne]
    rw [hA_fac, eq_div_of_mul_eq hBk_ne (by rw [mul_comm, ← hB_fac] : TauCeti.qPochhammerInf
        (-b * (q : ℂ) / ((q ^ (m + 1) : ℂ)⁻¹ * lam)) q * TauCeti.qPochhammer (-b * q / lam) q
        (m + 1) = TauCeti.qPochhammerInf (-b * q / lam) q),
      h_ratio (-a * lam), h_ratio (-lam / b), mul_div_mul_left _ _ hqprod_ne, h_den_rev, hqdiv',
      div_pow lam z (m + 1), div_pow (-lam) b (m + 1), div_pow b z (m + 1), neg_pow lam]
    field_simp [hθ, hBk_ne, h_den_ne, pow_ne_zero (m + 1) hlam, pow_ne_zero (m + 1) hz,
      pow_ne_zero (m + 1) hb0, pow_ne_zero ((m + 2).choose 2) hq_ne]
    rw [neg_one_pow_sq (m + 1), mul_one]

/-- Table 1, Pair (7) for `qLaplaceDiscrete`:
$\mathcal{L}_{q,\lambda}\{(-a t; q)_\infty (-b q / t; q)_\infty\}(z) =
\frac{(a b; q)_\infty}{(a z; q)_\infty (b / z; q)_\infty}$. -/
theorem qLaplaceDiscrete_qPochhammerInf_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b lam z : ℂ}
    (haz : ‖a * z‖ < 1) (hbz : ‖b / z‖ < 1) (hlam : lam ≠ 0) (hz : z ≠ 0)
    (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0)
    (ha_inf : TauCeti.qPochhammerInf (-a * lam) (q : ℂ) ≠ 0)
    (hb_inf : TauCeti.qPochhammerInf (-b * (q : ℂ) / lam) (q : ℂ) ≠ 0) :
    qLaplaceDiscrete q lam (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ) *
        TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) z =
      TauCeti.qPochhammerInf (a * b) (q : ℂ) /
        (TauCeti.qPochhammerInf (a * z) (q : ℂ) * TauCeti.qPochhammerInf (b / z) (q : ℂ)) := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [neg_zero, zero_mul, TauCeti.qPochhammerInf_zero_left, one_mul]
    exact qLaplaceDiscrete_qPochhammerInf_right hq0 hq1 hbz hlam hz hθ
  · by_cases hb0 : b = 0
    · subst hb0; simp only [neg_zero, zero_mul, mul_zero, zero_div,
        TauCeti.qPochhammerInf_zero_left, mul_one]
      exact qLaplaceDiscrete_qPochhammerInf_left hq0 hq1 haz hlam hz hθ
    · have hqnorm := ofReal_norm_lt_one hq0 hq1
      have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
      let A : ℂ := -lam / b; let B : ℂ := -a * lam; let Z : ℂ := b / z
      have hAZ : A * Z = -lam / z := by dsimp only [A, Z]; field_simp [hb0]
      have hBZ : ‖B‖ < ‖A * Z‖ := by
        rw [hAZ, norm_div, norm_neg, show ‖B‖ = ‖a * z‖ * (‖lam‖ / ‖z‖) by
          dsimp only [B]; rw [norm_mul, norm_neg, norm_mul]; field_simp [norm_ne_zero_iff.mpr hz]]
        exact (mul_lt_mul_of_pos_right haz (div_pos (norm_pos_iff.mpr hlam)
          (norm_pos_iff.mpr hz))).trans_eq (one_mul _)
      have hqa : (q : ℂ) / A = -b * (q : ℂ) / lam := by dsimp only [A]; field_simp [hb0, hlam]
      have hpsi := QCalculus.tsum_ramanujan_psi11 hq_ne hqnorm (div_ne_zero
        (neg_ne_zero.mpr hlam) hb0) hBZ hbz (by simpa only [B] using ha_inf) (by rwa [hqa])
      have hθ_eq : qThetaFn (q : ℂ) (lam / z) = TauCeti.qPochhammerInf (q : ℂ) q *
          TauCeti.qPochhammerInf (A * Z) q * TauCeti.qPochhammerInf ((q : ℂ) / (A * Z)) q := by
        rw [qThetaFn_def, TauCeti.qTheta_eq_qPochhammerInf_mul hqnorm, hAZ, neg_div, mul_assoc,
          div_eq_mul_inv (q : ℂ)]
      have hqinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm hqnorm
      have hθ1 : TauCeti.qPochhammerInf (A * Z) q ≠ 0 :=
        fun h0 ↦ hθ (by rw [hθ_eq, h0, mul_zero, zero_mul])
      have hθ2 : TauCeti.qPochhammerInf ((q : ℂ) / (A * Z)) q ≠ 0 :=
        fun h0 ↦ hθ (by rw [hθ_eq, h0, mul_zero])
      rw [qLaplaceDiscrete_def, show (∑' n : ℤ, TauCeti.qPochhammerInf (-a * ((q : ℂ) ^ n *
            lam)) q * TauCeti.qPochhammerInf (-b * q / ((q : ℂ) ^ n * lam)) q /
            qThetaFn q ((q : ℂ) ^ n * lam / z)) = (TauCeti.qPochhammerInf (-a * lam) q *
            TauCeti.qPochhammerInf (-b * q / lam) q / qThetaFn q (lam / z)) *
            ∑' n : ℤ, QCalculus.psi11Ratio A B (q : ℂ) n * Z ^ n from by
        rw [← tsum_mul_left]; exact tsum_congr fun n ↦
          qPochhammerInf_mul_div_qThetaFn_term hq0 hq1 ha0 hb0 hlam hz hθ ha_inf hb_inf n,
        hpsi, hqa, show B / A = a * b by dsimp only [A, B]; field_simp [hb0, hlam],
        show B / (A * Z) = a * z by rw [hAZ]; dsimp only [B]; field_simp [hz, hlam], hθ_eq]
      rw [neg_mul] at ha_inf
      rw [show -b * (q : ℂ) / lam = -(b * (q : ℂ) / lam) by ring] at hb_inf ⊢
      rw [show B = -(a * lam) from neg_mul a lam, neg_mul a lam,
        show TauCeti.qPochhammerInf (-(a * lam)) q * TauCeti.qPochhammerInf (-(b * q / lam)) q /
          (TauCeti.qPochhammerInf (q : ℂ) q * TauCeti.qPochhammerInf (A * Z) q *
            TauCeti.qPochhammerInf ((q : ℂ) / (A * Z)) q) * (TauCeti.qPochhammerInf (A * Z) q *
            TauCeti.qPochhammerInf ((q : ℂ) / (A * Z)) q * TauCeti.qPochhammerInf (q : ℂ) q *
            TauCeti.qPochhammerInf (a * b) q / (TauCeti.qPochhammerInf Z q *
              TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (-(a * lam)) q *
              TauCeti.qPochhammerInf (-(b * q / lam)) q)) = TauCeti.qPochhammerInf (a * b) q /
            (TauCeti.qPochhammerInf Z q * TauCeti.qPochhammerInf (a * z) q) by
          field_simp [hqinf_ne, ha_inf, hb_inf, hθ1, hθ2],
        show Z = b / z from rfl, mul_comm (TauCeti.qPochhammerInf (b / z) q)]

private lemma norm_qPochhammerInf_neg_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c x : ℂ)
    (hx : ‖x‖ ≤ ‖c‖) : ‖TauCeti.qPochhammerInf (-x) (q : ℂ)‖ ≤
      (1 + ‖c‖) * Real.exp (q * ‖c‖ / (1 - q)) := by
  refine (TauCeti.norm_qPochhammerInf_le (ofReal_norm_lt_one hq0 hq1) (-x)).trans
    (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
  · rw [sub_neg_eq_add]; exact (norm_add_le 1 x).trans (by rw [norm_one]; linarith)
  · rw [Complex.norm_of_nonneg hq0.le, norm_neg]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hq0.le) (sub_pos.mpr hq1).le

private lemma norm_mul3_mul_div_theta {lam : ℝ} (hlam : 0 < lam) (x y u d th : ℂ) :
    ‖x * y * u * d / (th * (lam : ℂ))‖ =
      ‖x‖ * ‖y‖ * ‖u‖ * ‖th‖⁻¹ * lam⁻¹ * ‖d‖ := by
  simp only [norm_div, norm_mul, Complex.norm_of_nonneg hlam.le]
  rw [div_eq_mul_inv _ (‖th‖ * lam), mul_inv]; ring

private lemma integrableOn_qPochhammerInf_mul_div_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b z : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (haz : ‖a * z‖ < 1) (hbz : ‖b / z‖ < 1)
    (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (TauCeti.qPochhammerInf (-a * (t : ℂ)) (q : ℂ) *
        TauCeti.qPochhammerInf (-b * (q : ℂ) / (t : ℂ)) (q : ℂ)) /
        (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))) (Set.Ioi 0) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hqnorm := ofReal_norm_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  obtain ⟨c0, hc0_pos, hc0⟩ := qThetaFn_inv_bound_on_Icc' hq0 hq1 hz
  have hF_cont : ContinuousOn (fun t : ℝ ↦ (TauCeti.qPochhammerInf (-a * (t : ℂ)) (q : ℂ) *
      TauCeti.qPochhammerInf (-b * (q : ℂ) / (t : ℂ)) (q : ℂ)) /
      (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))) (Set.Ioi 0) :=
    ContinuousOn.div ((((TauCeti.continuous_qPochhammerInf_left hqnorm).comp
        (by fun_prop)).continuousOn).mul ((TauCeti.continuous_qPochhammerInf_left
          hqnorm).comp_continuousOn (ContinuousOn.div continuousOn_const
          (Continuous.continuousOn (by fun_prop)) fun t ht ↦
            Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne')))
      (((qThetaFn_continuousOn_compl_zero' hq0 hq1).comp (Continuous.continuousOn (by fun_prop))
        fun t ht ↦ div_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne') hz0).mul
        (Continuous.continuousOn (by fun_prop))) fun t ht ↦ mul_ne_zero
      (qThetaFn_ne_zero_of_slitPlane hq0 hq1 (ofReal_div_mem_slitPlane' ht hz))
      (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne')
  let Cpos := (1 + ‖a‖) * Real.exp (q * ‖a‖ / (1 - q)) * ((1 + ‖b‖) *
    Real.exp (q * ‖b‖ / (1 - q))) * Real.exp (‖b‖⁻¹ / (1 - q)) * c0⁻¹ * q⁻¹
  let Cneg := (1 + ‖b‖) * Real.exp (q * ‖b‖ / (1 - q)) * ((1 + ‖a‖) *
    Real.exp (q * ‖a‖ / (1 - q))) * Real.exp (‖a‖⁻¹ / (1 - q)) * c0⁻¹ * q⁻¹
  let bound : ℤ → ℝ := fun m ↦
    if 0 ≤ m then Cpos * ‖b / z‖ ^ m.toNat else Cneg * ‖a * z‖ ^ (-m).toNat
  have hsum_neg : Summable fun k : ℕ ↦ bound (-(k : ℤ)) := by
    refine (summable_nat_add_iff 1).mp ?_
    rw [show (fun k : ℕ ↦ bound (-((k + 1 : ℕ) : ℤ))) =
        fun k : ℕ ↦ Cneg * ‖a * z‖ * ‖a * z‖ ^ k by
      ext k; dsimp only [bound]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      simp [pow_succ']; ring]
    exact (summable_geometric_of_lt_one (norm_nonneg _) haz).mul_left (Cneg * ‖a * z‖)
  refine integrableOn_of_dyadic_bound' hq0 hq1 hF_cont (summable_int_iff_summable_nat_and_neg.mpr
    ⟨((summable_geometric_of_lt_one (norm_nonneg _) hbz).mul_left Cpos).congr fun k ↦ by
      simp [bound], hsum_neg⟩) fun m lam hlam ↦ ?_
  have hlam_pos : 0 < lam := hq0.trans hlam.1
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have h1q : ‖(q : ℂ)‖ = q := Complex.norm_of_nonneg hq0.le
  have hden_inv : ‖qThetaFn (q : ℂ) ((lam : ℂ) / z)‖⁻¹ ≤ c0⁻¹ :=
    inv_anti₀ hc0_pos (hc0 lam ⟨hlam.1.le, hlam.2⟩)
  have hlam_inv : lam⁻¹ ≤ q⁻¹ := inv_anti₀ hq0 hlam.1.le
  have hqlam_le : q / lam ≤ 1 := (div_le_one hlam_pos).mpr hlam.1.le
  rw [show ((q ^ m : ℝ) : ℂ) * ((TauCeti.qPochhammerInf (-a * ((q ^ m * lam : ℝ) : ℂ)) q *
        TauCeti.qPochhammerInf (-b * q / ((q ^ m * lam : ℝ) : ℂ)) q) /
        (qThetaFn (q : ℂ) (((q ^ m * lam : ℝ) : ℂ) / z) * ((q ^ m * lam : ℝ) : ℂ))) =
      TauCeti.qPochhammerInf (-a * ((q : ℂ) ^ m * lam)) q * TauCeti.qPochhammerInf (-b * q /
        ((q : ℂ) ^ m * lam)) q / (qThetaFn q ((q : ℂ) ^ m * lam / z) * lam) by
    push_cast; field_simp [zpow_ne_zero m hq_ne, hlam0]]
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, mul_div_assoc ((q : ℂ) ^ (k : ℤ)) (lam : ℂ) z, qThetaFn_qpow_mul
        hqnorm hq_ne (k : ℤ) (div_ne_zero hlam0 hz0), ← nat_choose_two_cast_int' k]
    simp only [zpow_neg, zpow_natCast]
    have hA_bd := norm_qPochhammerInf_neg_le hq0 hq1 a (a * ((q : ℂ) ^ k * lam)) (by
      rw [norm_mul, norm_mul, norm_pow, h1q, Complex.norm_of_nonneg hlam_pos.le]
      exact mul_le_of_le_one_right (norm_nonneg a) (le_trans (mul_le_mul (pow_le_one₀ hq0.le
        hq1.le) hlam.2 hlam_pos.le zero_le_one) (mul_one 1).le))
    have hB_bd := norm_qPochhammerInf_neg_le hq0 hq1 b (b * (q : ℂ) / lam) (by
      rw [norm_div, norm_mul, h1q, Complex.norm_of_nonneg hlam_pos.le, mul_div_assoc]
      exact mul_le_of_le_one_right (norm_nonneg b) hqlam_le)
    rw [← neg_mul] at hA_bd; rw [← neg_div, ← neg_mul] at hB_bd
    have hP_bd : ‖TauCeti.qPochhammer (-lam / b) (q : ℂ) k‖ ≤
        Real.exp (‖b‖⁻¹ / (1 - q)) := (QCalculus.norm_qPochhammer_le_exp (-lam / b)
          hqnorm k).trans (Real.exp_le_exp.mpr (by
        rw [h1q, norm_div, norm_neg, Complex.norm_of_nonneg hlam_pos.le, div_eq_mul_inv,
          div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
          (inv_nonneg.mpr (norm_nonneg b)) hlam.2) (inv_nonneg.mpr (sub_pos.mpr hq1).le)))
    have hsimp : (-1 : ℂ) ^ k * (-b * (q : ℂ) / lam) ^ k * ((q : ℂ) ^ (k.choose 2 + k))⁻¹ /
        ((((lam : ℂ) / z) ^ k)⁻¹ * ((q : ℂ) ^ k.choose 2)⁻¹) =
        (-1 : ℂ) ^ k * (-(b / z)) ^ k := by
      rw [pow_add, div_pow, neg_mul b (q : ℂ), neg_pow (b * (q : ℂ)), mul_pow, neg_pow (b / z)]
      field_simp [pow_ne_zero k hlam0, pow_ne_zero k hz0, pow_ne_zero (k.choose 2) hq_ne,
        pow_ne_zero k hq_ne]; ring
    rw [qPochhammerInf_neg_div_qpow_mul hq0 hq1 hb0 hlam0 k,
      show TauCeti.qPochhammerInf (-a * ((q : ℂ) ^ k * lam)) q * ((-1 : ℂ) ^ k *
        (-b * q / lam) ^ k * ((q : ℂ) ^ (k.choose 2 + k))⁻¹ *
        TauCeti.qPochhammer (-lam / b) q k * TauCeti.qPochhammerInf (-b * q / lam) q) /
        ((((lam : ℂ) / z) ^ k)⁻¹ * ((q : ℂ) ^ k.choose 2)⁻¹ *
          qThetaFn q ((lam : ℂ) / z) * lam) =
        TauCeti.qPochhammerInf (-a * ((q : ℂ) ^ k * lam)) q * TauCeti.qPochhammerInf
          (-b * q / lam) q * TauCeti.qPochhammer (-lam / b) q k * ((-1 : ℂ) ^ k *
            (-(b / z)) ^ k) / (qThetaFn (q : ℂ) ((lam : ℂ) / z) * lam) by rw [← hsimp]; ring,
      norm_mul3_mul_div_theta hlam_pos,
      show ‖(-1 : ℂ) ^ k * (-(b / z)) ^ k‖ = ‖b / z‖ ^ k by simp,
      show bound (k : ℤ) = Cpos * ‖b / z‖ ^ k by simp [bound]]
    dsimp only [Cpos]; gcongr
  | negSucc k =>
    rw [show (Int.negSucc k : ℤ) = -(k + 1 : ℤ) by omega, mul_div_assoc ((q : ℂ) ^
        (-(k + 1 : ℤ))) (lam : ℂ) z, qThetaFn_qpow_mul hqnorm hq_ne (-(k + 1 : ℤ))
        (div_ne_zero hlam0 hz0), int_neg_succ_tri k, ← Nat.cast_add_one k]
    simp only [zpow_neg, zpow_natCast, inv_inv]
    have hB_bd := norm_qPochhammerInf_neg_le hq0 hq1 b (b * (q : ℂ) / ((q ^ (k + 1) : ℂ)⁻¹ *
      lam)) (by
        rw [norm_div, norm_mul, norm_mul, norm_inv, norm_pow, h1q, Complex.norm_of_nonneg
            hlam_pos.le, show ‖b‖ * q / ((q ^ (k + 1))⁻¹ * lam) = ‖b‖ *
              (q / lam * q ^ (k + 1)) by field_simp [pow_ne_zero (k + 1) hq0.ne']]
        exact mul_le_of_le_one_right (norm_nonneg b) (le_trans (mul_le_mul hqlam_le
          (pow_le_one₀ hq0.le hq1.le) (pow_nonneg hq0.le _) zero_le_one) (mul_one 1).le))
    have hA_bd := norm_qPochhammerInf_neg_le hq0 hq1 a (a * (lam : ℂ)) (by
      rw [norm_mul, Complex.norm_of_nonneg hlam_pos.le]
      exact mul_le_of_le_one_right (norm_nonneg a) hlam.2)
    rw [← neg_div, ← neg_mul] at hB_bd; rw [← neg_mul] at hA_bd
    have hP_bd : ‖TauCeti.qPochhammer ((q : ℂ) / (-a * lam)) (q : ℂ) (k + 1)‖ ≤
        Real.exp (‖a‖⁻¹ / (1 - q)) := (QCalculus.norm_qPochhammer_le_exp
          ((q : ℂ) / (-a * lam)) hqnorm (k + 1)).trans (Real.exp_le_exp.mpr (by
        rw [h1q, norm_div, norm_mul, norm_neg, h1q, Complex.norm_of_nonneg hlam_pos.le]
        exact div_le_div_of_nonneg_right (by
          rw [show q / (‖a‖ * lam) = (q / lam) * ‖a‖⁻¹ by
            field_simp [norm_ne_zero_iff.mpr ha0]]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg a)) hqlam_le)
          (sub_pos.mpr hq1).le))
    have hsimp : (-1 : ℂ) ^ (k + 1) * (-a * lam) ^ (k + 1) * ((q : ℂ) ^ (k + 2).choose 2)⁻¹ /
        (((lam : ℂ) / z) ^ (k + 1) * ((q : ℂ) ^ (k + 2).choose 2)⁻¹) =
        (-1 : ℂ) ^ (k + 1) * (-(a * z)) ^ (k + 1) := by
      rw [div_pow, neg_mul, neg_pow (a * (lam : ℂ)), neg_pow (a * z), mul_pow]
      field_simp [pow_ne_zero (k + 1) hlam0, pow_ne_zero (k + 1) hz0,
        pow_ne_zero ((k + 2).choose 2) hq_ne]; ring
    rw [qPochhammerInf_neg_mul_inv_qpow hq0 hq1 ha0 hlam0 k,
      show (-1 : ℂ) ^ (k + 1) * (-a * lam) ^ (k + 1) * ((q : ℂ) ^ (k + 2).choose 2)⁻¹ *
        TauCeti.qPochhammer (q / (-a * lam)) q (k + 1) * TauCeti.qPochhammerInf (-a * lam) q *
        TauCeti.qPochhammerInf (-b * q / ((q ^ (k + 1) : ℂ)⁻¹ * lam)) q / (((lam : ℂ) / z) ^
          (k + 1) * ((q : ℂ) ^ (k + 2).choose 2)⁻¹ * qThetaFn q ((lam : ℂ) / z) * lam) =
        TauCeti.qPochhammerInf (-b * q / ((q ^ (k + 1) : ℂ)⁻¹ * lam)) q *
          TauCeti.qPochhammerInf (-a * lam) q * TauCeti.qPochhammer (q / (-a * lam)) q (k + 1) *
          ((-1 : ℂ) ^ (k + 1) * (-(a * z)) ^ (k + 1)) /
          (qThetaFn q ((lam : ℂ) / z) * lam) by rw [← hsimp]; ring,
      norm_mul3_mul_div_theta hlam_pos,
      show ‖(-1 : ℂ) ^ (k + 1) * (-(a * z)) ^ (k + 1)‖ = ‖a * z‖ ^ (k + 1) by simp,
      show bound (-((k + 1 : ℕ) : ℤ)) = Cneg * ‖a * z‖ ^ (k + 1) by
        dsimp only [bound]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; simp]
    dsimp only [Cneg]; gcongr

private lemma ae_qPochhammerInf_ne_zero_Ioc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℂ) :
    ∀ᵐ (lam : ℝ) ∂(volume.restrict (Set.Ioc q 1)),
      TauCeti.qPochhammerInf (-a * (lam : ℂ)) (q : ℂ) ≠ 0 := by
  have hqnorm := ofReal_norm_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  by_cases ha0 : a = 0
  · subst ha0; exact Filter.Eventually.of_forall fun _ ↦ by simp
  · have hS_cnt : (⋃ k : ℕ, {lam : ℝ | (lam : ℂ) = -(a * (q : ℂ) ^ k)⁻¹}).Countable :=
      Set.countable_iUnion fun k ↦
        (Set.countable_singleton (-(a * (q : ℂ) ^ k)⁻¹)).preimage Complex.ofReal_injective
    have hae : ∀ᵐ lam : ℝ, lam ∉ ⋃ k : ℕ,
        {lam : ℝ | (lam : ℂ) = -(a * (q : ℂ) ^ k)⁻¹} :=
      compl_mem_ae_iff.mpr (hS_cnt.measure_zero volume)
    filter_upwards [ae_restrict_of_ae hae] with lam hlam
    refine TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ hlam (Set.mem_iUnion.mpr ⟨k, ?_⟩)
    rw [Set.mem_ofPred_eq, show (lam : ℂ) = -((-a * (lam : ℂ) * (q : ℂ) ^ k) /
      (a * (q : ℂ) ^ k)) by field_simp [ha0, pow_ne_zero k hq_ne], hk, one_div]

private lemma ae_qPochhammerInf_div_ne_zero_Ioc {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : ℂ) :
    ∀ᵐ (lam : ℝ) ∂(volume.restrict (Set.Ioc q 1)),
      TauCeti.qPochhammerInf (-b * (q : ℂ) / (lam : ℂ)) (q : ℂ) ≠ 0 := by
  have hqnorm := ofReal_norm_lt_one hq0 hq1
  by_cases hb0 : b = 0
  · subst hb0; exact Filter.Eventually.of_forall fun _ ↦ by simp
  · have hS_cnt : (⋃ k : ℕ, {lam : ℝ | (lam : ℂ) = -b * (q : ℂ) ^ (k + 1)}).Countable :=
      Set.countable_iUnion fun k ↦
        (Set.countable_singleton (-b * (q : ℂ) ^ (k + 1))).preimage Complex.ofReal_injective
    have hae : ∀ᵐ lam : ℝ, lam ∉ ⋃ k : ℕ,
        {lam : ℝ | (lam : ℂ) = -b * (q : ℂ) ^ (k + 1)} :=
      compl_mem_ae_iff.mpr (hS_cnt.measure_zero volume)
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with lam hlam hmem
    have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq0.trans hmem.1).ne'
    refine TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ hlam (Set.mem_iUnion.mpr ⟨k, ?_⟩)
    rw [Set.mem_ofPred_eq, show (lam : ℂ) = (lam : ℂ) * ((-b * q / (lam : ℂ)) * (q : ℂ) ^ k)
      by rw [hk, mul_one], pow_succ']; field_simp [hlam0]

private lemma ae_qLaplaceDiscrete_qPochhammerInf_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b z : ℂ} (haz : ‖a * z‖ < 1) (hbz : ‖b / z‖ < 1) (hz0 : z ≠ 0)
    (hz : z ∈ Complex.slitPlane) :
    ∀ᵐ (lam : ℝ) ∂(volume.restrict (Set.Ioc q 1)), qLaplaceDiscrete q (lam : ℂ)
      (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ) *
        TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) z =
      TauCeti.qPochhammerInf (a * b) (q : ℂ) /
        (TauCeti.qPochhammerInf (a * z) (q : ℂ) * TauCeti.qPochhammerInf (b / z) (q : ℂ)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_qPochhammerInf_ne_zero_Ioc hq0 hq1 a,
    ae_qPochhammerInf_div_ne_zero_Ioc hq0 hq1 b] with lam hlam ha_ne hb_ne
  exact qLaplaceDiscrete_qPochhammerInf_mul hq0 hq1 haz hbz
    (Complex.ofReal_ne_zero.mpr (hq0.trans hlam.1).ne') hz0 (qThetaFn_ne_zero_of_slitPlane
      hq0 hq1 (ofReal_div_mem_slitPlane' (hq0.trans hlam.1) hz)) ha_ne hb_ne

/-- Table 1, Pair (7) for `qLaplaceTheta` ($\lVert a z \rVert < 1$, $\lVert b / z \rVert < 1$,
$z \in \mathbb{C} \setminus (-\infty, 0]$). -/
theorem qLaplaceTheta_qPochhammerInf_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b z : ℂ} (haz : ‖a * z‖ < 1) (hbz : ‖b / z‖ < 1) (hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ) *
        TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) z =
      TauCeti.qPochhammerInf (a * b) (q : ℂ) /
        (TauCeti.qPochhammerInf (a * z) (q : ℂ) * TauCeti.qPochhammerInf (b / z) (q : ℂ)) := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using qLaplaceTheta_qPochhammerInf_right hq0 hq1 hbz hz
  · by_cases hb0 : b = 0
    · subst hb0; simpa using qLaplaceTheta_qPochhammerInf_left hq0 hq1 haz hz
    · exact qLaplaceTheta_of_qLaplaceDiscrete_ae_eq' hq0 hq1 hz
        (integrableOn_qPochhammerInf_mul_div_qThetaFn hq0 hq1 ha0 hb0 haz hbz hz)
        (ae_qLaplaceDiscrete_qPochhammerInf_mul hq0 hq1 haz hbz (Complex.slitPlane_ne_zero hz) hz)

/-- Table 1, Pair (7) for `qLaplaceE` ($\lVert a z \rVert < 1$, $\lVert b / z \rVert < 1$,
$z \in \mathbb{C} \setminus (-\infty, 0]$). -/
theorem qLaplaceE_qPochhammerInf_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b z : ℂ} (haz : ‖a * z‖ < 1) (hbz : ‖b / z‖ < 1) (hz : z ∈ Complex.slitPlane) :
    qLaplaceE q (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ) *
        TauCeti.qPochhammerInf (-b * (q : ℂ) / t) (q : ℂ)) z =
      TauCeti.qPochhammerInf (a * b) (q : ℂ) /
        (TauCeti.qPochhammerInf (a * z) (q : ℂ) * TauCeti.qPochhammerInf (b / z) (q : ℂ)) := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using qLaplaceE_qPochhammerInf_right hq0 hq1 hbz hz
  · by_cases hb0 : b = 0
    · subst hb0; simpa using qLaplaceE_qPochhammerInf_left hq0 hq1 haz hz
    · exact qLaplaceE_of_qLaplaceDiscrete_ae_eq_of_theta' hq0 hq1 hz
        (integrableOn_qPochhammerInf_mul_div_qThetaFn hq0 hq1 ha0 hb0 haz hbz hz)
        (ae_qLaplaceDiscrete_qPochhammerInf_mul hq0 hq1 haz hbz (Complex.slitPlane_ne_zero hz) hz)

end TablePair7

/-! ### Table 1, Pair (8): Disk Identity for $(-a t; q)_\infty / (-b t; q)_\infty$

The disk-of-convergence identity ${}_2\phi_1(0, a / b; 0; q, -b t) = (-a t; q)_\infty / (-b t;
q)_\infty$
is proved below; the full analytic-continuation transforms
`qLaplaceE_qPochhammerInf_div` and `qLaplaceTheta_qPochhammerInf_div` into
$\mathrm{U}_{q,e}(0, a / b; b z)$ ($e = E, \theta$) are proved in
`Papers.arxiv_2611_12688.AnalyticKummer`. -/

section TablePair8

private lemma basicHypergeom_zero_eq_one_zero (c q x : ℂ) :
    QCalculus.basicHypergeom ![0, c] ![0] q x = QCalculus.basicHypergeom ![c] ![] q x := by
  rw [QCalculus.basicHypergeom_def, QCalculus.basicHypergeom_def]; refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two,
    Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, one_mul,
    mul_one, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [show (1 : ℤ) + (0 + 1) - (1 + 1) = 0 by omega, show (1 : ℤ) - (0 + 1) = 0 by omega,
    zpow_zero]

/-- On the disk of convergence $\lVert b t \rVert < 1$ ($b \ne 0$),
${}_2\phi_1(0, a / b; 0; q, -b t) = (-a t; q)_\infty / (-b t; q)_\infty$. -/
theorem basicHypergeom_zero_div_eq_qPochhammerInf_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b t : ℂ} (hb : b ≠ 0) (hbt : ‖b * t‖ < 1) :
    QCalculus.basicHypergeom ![0, a / b] ![0] (q : ℂ) (-(b * t)) =
      TauCeti.qPochhammerInf (-a * t) (q : ℂ) / TauCeti.qPochhammerInf (-b * t) (q : ℂ) := by
  rw [basicHypergeom_zero_eq_one_zero, QCalculus.basicHypergeom_one_zero (a / b)
    (ofReal_norm_lt_one hq0 hq1) (by simpa only [norm_neg] using hbt)]
  congr 2; exacts [by field_simp [hb], (neg_mul b t).symm]

end TablePair8

/-! ### Table 1, Pair (9): ${}_1\phi_1(q^{-n}; 0; q, -t q^n) \mapsto (z; q)_n$ -/

section TablePair9

private lemma phi11_inv_pow_eq_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (t : ℂ) :
    QCalculus.phi11 (((q : ℂ) ^ n)⁻¹) 0 (q : ℂ) (-t * (q : ℂ) ^ n) =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℂ) ^ k * (q : ℂ) ^ (2 * k.choose 2) *
        QAnalogue.qBinom (q : ℂ) n k) * t ^ k := by
  have hqnorm := ofReal_norm_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [QCalculus.phi11_inv_pow_eq_sum_range hq_ne n 0 (-t * (q : ℂ) ^ n)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [TauCeti.qPochhammer_zero_left, mul_one, QCalculus.qPochhammer_inv_pow_eq hq_ne hkn
      (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hqnorm (n - k)), mul_div_assoc, div_div,
    mul_comm (TauCeti.qPochhammer (q : ℂ) q (n - k)),
    ← QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hqnorm hkn,
    neg_mul, neg_pow (t * (q : ℂ) ^ n), mul_pow, ← pow_mul,
    show (-1 : ℂ) ^ k * (q : ℂ) ^ k.choose 2 * ((q : ℂ) ^ (n * k))⁻¹ *
        QAnalogue.qBinom (q : ℂ) n k * ((-1 : ℂ) ^ k * (q : ℂ) ^ k.choose 2) *
        ((-1 : ℂ) ^ k * (t ^ k * (q : ℂ) ^ (n * k))) =
      ((-1 : ℂ) ^ k) ^ 2 * ((q : ℂ) ^ (n * k) * ((q : ℂ) ^ (n * k))⁻¹) * ((-1 : ℂ) ^ k *
      ((q : ℂ) ^ k.choose 2 * (q : ℂ) ^ k.choose 2) * QAnalogue.qBinom (q : ℂ) n k) * t ^ k by
      ring, neg_one_pow_sq k, mul_inv_cancel₀ (pow_ne_zero (n * k) hq_ne), one_mul, one_mul,
    ← pow_add, ← two_mul]

private lemma phi11_inv_pow_rhs_eq {q : ℝ} (hq0 : 0 < q) (n : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range (n + 1), ((-1 : ℂ) ^ k * (q : ℂ) ^ (2 * k.choose 2) *
      QAnalogue.qBinom (q : ℂ) n k) * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k) =
      TauCeti.qPochhammer z (q : ℂ) n := by
  rw [QCalculus.qPochhammer_eq_sum_qBinom z (q : ℂ) n]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zpow_neg, zpow_natCast, two_mul, pow_add]
  field_simp [pow_ne_zero (k.choose 2) (Complex.ofReal_ne_zero.mpr hq0.ne')]

/-- Table 1, Pair (9) for `qLaplaceDiscrete`. -/
theorem qLaplaceDiscrete_phi11_inv_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {lam z : ℂ} (hlam : lam ≠ 0) (hz : z ≠ 0) (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0) :
    qLaplaceDiscrete q lam (fun t ↦ QCalculus.phi11 (((q : ℂ) ^ n)⁻¹) 0 (q : ℂ)
      (-t * (q : ℂ) ^ n)) z = TauCeti.qPochhammer z (q : ℂ) n := by
  simp_rw [phi11_inv_pow_eq_sum hq0 hq1 n,
    qLaplaceDiscrete_sum_pow hq0 hq1 hlam hz hθ _ (n + 1), phi11_inv_pow_rhs_eq hq0 n z]

/-- Table 1, Pair (9) for `qLaplaceTheta` ($z \in \mathbb{C} \setminus (-\infty, 0]$). -/
theorem qLaplaceTheta_phi11_inv_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q (fun t ↦ QCalculus.phi11 (((q : ℂ) ^ n)⁻¹) 0 (q : ℂ)
      (-t * (q : ℂ) ^ n)) z = TauCeti.qPochhammer z (q : ℂ) n := by
  simp_rw [phi11_inv_pow_eq_sum hq0 hq1 n,
    qLaplaceTheta_sum_pow hq0 hq1 hz _ (n + 1), phi11_inv_pow_rhs_eq hq0 n z]

/-- Table 1, Pair (9) for `qLaplaceE` ($z \in \mathbb{C} \setminus (-\infty, 0]$). -/
theorem qLaplaceE_phi11_inv_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    qLaplaceE q (fun t ↦ QCalculus.phi11 (((q : ℂ) ^ n)⁻¹) 0 (q : ℂ)
      (-t * (q : ℂ) ^ n)) z = TauCeti.qPochhammer z (q : ℂ) n := by
  simp_rw [phi11_inv_pow_eq_sum hq0 hq1 n,
    qLaplaceE_sum_pow hq0 hq1 hz _ (n + 1), phi11_inv_pow_rhs_eq hq0 n z]

end TablePair9

/-! ### Table 1, Pair (10): ${}_r\phi_{s+1}(a; b, 0; q, -t) \mapsto {}_r\phi_s(a; b; q, z)$ -/

section TablePair10

private lemma basicHypergeom_snoc_zero_eq_tsum {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    {q : ℂ} (hq : q ≠ 0) (t : ℂ) :
    QCalculus.basicHypergeom a (Fin.snoc b 0) q (-t) =
      ∑' k : ℕ, (QCalculus.basicHypergeomTerm a b q 1 k * q ^ (k.choose 2)) * t ^ k := by
  rw [QCalculus.basicHypergeom_def]; refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, Fin.prod_univ_castSucc]
  simp_rw [Fin.snoc_castSucc, Fin.snoc_last, TauCeti.qPochhammer_zero_left, mul_one]
  rw [show ((1 : ℤ) + ((s + 1 : ℕ) : ℤ) - (r : ℤ)) =
      ((1 : ℤ) + (s : ℤ) - (r : ℤ)) + 1 by omega,
    zpow_add_one₀ (mul_ne_zero (pow_ne_zero k (by norm_num)) (pow_ne_zero (k.choose 2) hq)),
    one_pow, mul_one, neg_pow t k, show (∏ i, TauCeti.qPochhammer (a i) q k) /
      (TauCeti.qPochhammer q q k * ∏ j, TauCeti.qPochhammer (b j) q k) *
      (((-1 : ℂ) ^ k * q ^ k.choose 2) ^ ((1 : ℤ) + (s : ℤ) - (r : ℤ)) *
        ((-1 : ℂ) ^ k * q ^ k.choose 2)) * ((-1 : ℂ) ^ k * t ^ k) =
      ((∏ i, TauCeti.qPochhammer (a i) q k) / (TauCeti.qPochhammer q q k *
        ∏ j, TauCeti.qPochhammer (b j) q k) * ((-1 : ℂ) ^ k * q ^ k.choose 2) ^
        ((1 : ℤ) + (s : ℤ) - (r : ℤ)) * q ^ k.choose 2 * t ^ k) *
        ((-1 : ℂ) ^ k) ^ 2 by ring,
    neg_one_pow_sq k, mul_one]

private lemma tsum_snoc_zero_rhs {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) {q : ℝ}
    (hq0 : 0 < q) (z : ℂ) : (∑' k : ℕ, (QCalculus.basicHypergeomTerm a b (q : ℂ) 1 k *
      (q : ℂ) ^ k.choose 2) * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * z ^ k) =
      QCalculus.basicHypergeom a b (q : ℂ) z := by
  rw [QCalculus.basicHypergeom_def]; refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, one_pow, mul_one,
    zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero (k.choose 2) (Complex.ofReal_ne_zero.mpr hq0.ne')]

private lemma norm_snoc_zero_term_eq {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) {q : ℝ}
    (hq0 : 0 < q) (z : ℂ) (k : ℕ) : ‖QCalculus.basicHypergeomTerm a b (q : ℂ) z k‖ =
      ‖QCalculus.basicHypergeomTerm a b (q : ℂ) 1 k * (q : ℂ) ^ k.choose 2‖ *
        q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k := by
  simp only [QCalculus.basicHypergeomTerm_def, one_pow, mul_one, norm_mul, norm_pow,
    Complex.norm_of_nonneg hq0.le, zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero (k.choose 2) hq0.ne']

private lemma summable_snoc_zero_of_le {r s : ℕ} (hrs : r ≤ s) (a : Fin r → ℂ)
    (b : Fin s → ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * (q : ℂ) ^ k ≠ 1) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖QCalculus.basicHypergeomTerm a b (q : ℂ) 1 k *
      (q : ℂ) ^ k.choose 2‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k :=
  (QCalculus.summable_norm_basicHypergeomTerm_of_le hrs a (ofReal_norm_lt_one hq0 hq1) hb
    z).congr (norm_snoc_zero_term_eq a b hq0 z)

private lemma summable_snoc_zero_of_eq_succ {r s : ℕ} (hrs : r = s + 1) (a : Fin r → ℂ)
    (b : Fin s → ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : ‖z‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * (q : ℂ) ^ k ≠ 1) :
    Summable fun k : ℕ ↦ ‖QCalculus.basicHypergeomTerm a b (q : ℂ) 1 k *
      (q : ℂ) ^ k.choose 2‖ * q ^ (-(k.choose 2 : ℤ)) * ‖z‖ ^ k :=
  (QCalculus.summable_norm_basicHypergeomTerm_of_eq_succ hrs a (ofReal_norm_lt_one hq0 hq1) hz
    hb).congr (norm_snoc_zero_term_eq a b hq0 z)

/-- Table 1, Pair (10) for `qLaplaceDiscrete` ($r \le s$). -/
theorem qLaplaceDiscrete_basicHypergeom_snoc_zero_of_le {r s : ℕ} (hrs : r ≤ s)
    (a : Fin r → ℂ) (b : Fin s → ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * (q : ℂ) ^ k ≠ 1) {lam z : ℂ} (hlam : lam ≠ 0)
    (hz : z ≠ 0) (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0) :
    qLaplaceDiscrete q lam (fun t ↦ QCalculus.basicHypergeom a (Fin.snoc b 0) (q : ℂ) (-t))
        z = QCalculus.basicHypergeom a b (q : ℂ) z := by
  simp_rw [basicHypergeom_snoc_zero_eq_tsum a b (Complex.ofReal_ne_zero.mpr hq0.ne'),
    qLaplaceDiscrete_tsum_pow hq0 hq1 hlam hz hθ (summable_snoc_zero_of_le hrs a b hq0 hq1
      hb z), tsum_snoc_zero_rhs a b hq0 z]

/-- Table 1, Pair (10) for `qLaplaceTheta` ($r \le s$). -/
theorem qLaplaceTheta_basicHypergeom_snoc_zero_of_le {r s : ℕ} (hrs : r ≤ s)
    (a : Fin r → ℂ) (b : Fin s → ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * (q : ℂ) ^ k ≠ 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q (fun t ↦ QCalculus.basicHypergeom a (Fin.snoc b 0) (q : ℂ) (-t)) z =
      QCalculus.basicHypergeom a b (q : ℂ) z := by
  simp_rw [basicHypergeom_snoc_zero_eq_tsum a b (Complex.ofReal_ne_zero.mpr hq0.ne'),
    qLaplaceTheta_tsum_pow hq0 hq1 hz (summable_snoc_zero_of_le hrs a b hq0 hq1 hb z),
    tsum_snoc_zero_rhs a b hq0 z]

/-- Table 1, Pair (10) for `qLaplaceE` ($r \le s$). -/
theorem qLaplaceE_basicHypergeom_snoc_zero_of_le {r s : ℕ} (hrs : r ≤ s)
    (a : Fin r → ℂ) (b : Fin s → ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * (q : ℂ) ^ k ≠ 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    qLaplaceE q (fun t ↦ QCalculus.basicHypergeom a (Fin.snoc b 0) (q : ℂ) (-t)) z =
      QCalculus.basicHypergeom a b (q : ℂ) z := by
  simp_rw [basicHypergeom_snoc_zero_eq_tsum a b (Complex.ofReal_ne_zero.mpr hq0.ne'),
    qLaplaceE_tsum_pow hq0 hq1 hz (summable_snoc_zero_of_le hrs a b hq0 hq1 hb z),
    tsum_snoc_zero_rhs a b hq0 z]

/-- Table 1, Pair (10) for `qLaplaceDiscrete` ($r = s + 1$, $\lVert z \rVert < 1$). -/
theorem qLaplaceDiscrete_basicHypergeom_snoc_zero_of_eq_succ {r s : ℕ} (hrs : r = s + 1)
    (a : Fin r → ℂ) (b : Fin s → ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * (q : ℂ) ^ k ≠ 1) {lam z : ℂ}
    (hz_norm : ‖z‖ < 1) (hlam : lam ≠ 0) (hz : z ≠ 0)
    (hθ : qThetaFn (q : ℂ) (lam / z) ≠ 0) :
    qLaplaceDiscrete q lam (fun t ↦ QCalculus.basicHypergeom a (Fin.snoc b 0) (q : ℂ) (-t))
        z = QCalculus.basicHypergeom a b (q : ℂ) z := by
  simp_rw [basicHypergeom_snoc_zero_eq_tsum a b (Complex.ofReal_ne_zero.mpr hq0.ne'),
    qLaplaceDiscrete_tsum_pow hq0 hq1 hlam hz hθ (summable_snoc_zero_of_eq_succ hrs a b hq0
      hq1 hz_norm hb), tsum_snoc_zero_rhs a b hq0 z]

/-- Table 1, Pair (10) for `qLaplaceTheta` ($r = s + 1$, $\lVert z \rVert < 1$). -/
theorem qLaplaceTheta_basicHypergeom_snoc_zero_of_eq_succ {r s : ℕ} (hrs : r = s + 1)
    (a : Fin r → ℂ) (b : Fin s → ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * (q : ℂ) ^ k ≠ 1) {z : ℂ} (hz_norm : ‖z‖ < 1)
    (hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q (fun t ↦ QCalculus.basicHypergeom a (Fin.snoc b 0) (q : ℂ) (-t)) z =
      QCalculus.basicHypergeom a b (q : ℂ) z := by
  simp_rw [basicHypergeom_snoc_zero_eq_tsum a b (Complex.ofReal_ne_zero.mpr hq0.ne'),
    qLaplaceTheta_tsum_pow hq0 hq1 hz (summable_snoc_zero_of_eq_succ hrs a b hq0 hq1
      hz_norm hb), tsum_snoc_zero_rhs a b hq0 z]

/-- Table 1, Pair (10) for `qLaplaceE` ($r = s + 1$, $\lVert z \rVert < 1$). -/
theorem qLaplaceE_basicHypergeom_snoc_zero_of_eq_succ {r s : ℕ} (hrs : r = s + 1)
    (a : Fin r → ℂ) (b : Fin s → ℂ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * (q : ℂ) ^ k ≠ 1) {z : ℂ} (hz_norm : ‖z‖ < 1)
    (hz : z ∈ Complex.slitPlane) :
    qLaplaceE q (fun t ↦ QCalculus.basicHypergeom a (Fin.snoc b 0) (q : ℂ) (-t)) z =
      QCalculus.basicHypergeom a b (q : ℂ) z := by
  simp_rw [basicHypergeom_snoc_zero_eq_tsum a b (Complex.ofReal_ne_zero.mpr hq0.ne'),
    qLaplaceE_tsum_pow hq0 hq1 hz (summable_snoc_zero_of_eq_succ hrs a b hq0 hq1 hz_norm hb),
    tsum_snoc_zero_rhs a b hq0 z]

end TablePair10

end Papers.arxiv_2611_12688

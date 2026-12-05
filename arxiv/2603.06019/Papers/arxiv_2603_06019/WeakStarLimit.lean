module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import PaperLib.Analysis.ODE.MeasureDifferential.NodalStructure
public import Papers.arxiv_2603_06019.Defs
public import Papers.arxiv_2603_06019.EulerLagrange

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_06019.AmbrosettiEquation
import Papers.arxiv_2603_06019.LpLinfLimit

/-!
# Weak* Extraction and Limiting Eigenpair (`p → 1+`)

Formalization of the first half of Section 3 (`\label{cons}`, lines 602–800) of
`arXiv:2603.06019v1`: weak* continuity of Dirichlet eigenvalues (`Lemma 2.2`),
weak* subsequence extraction, uniform convergence of critical
eigenfunctions (`Lemma ucs`), nodal structure and positivity (`Remark la9`), limiting
normalizations (`Lemma nm1`), and the inhomogeneous MDE `du' + u d(2μ) = h dt` (`Lemma umu`).

## Main declarations

* `Papers.arxiv_2603_06019.tendsto_mdeEigenvalue_unitInterval_of_tendsto_weakDualIcc`
* `Papers.arxiv_2603_06019.exists_weakStar_subseq_of_lpCriticalMaximizer`
* `Papers.arxiv_2603_06019.exists_limitingEigenpair`
* `Papers.arxiv_2603_06019.limitingEigenpairOf`
* `Papers.arxiv_2603_06019.limitingEigenpair_tendstoUniformlyOn_u`
* `Papers.arxiv_2603_06019.limitingEigenpair_tendstoUniformlyOn_h`

## Source correspondence

* `sum-max-v1.tex`: `Lemma 2.2` (`\label{dc}`, lines 442–443; invoked
  at lines 610–614), `\label{qpw}`–`\label{llp}`, `Lemma ucs` (`\label{ucs}`, lines 622–709),
  `Remark la9` (`\label{la9}`, line 713), `Lemma nm1` (`\label{nm1}`, lines 720–755), and
  `Lemma umu` (`\label{umu}`, `\label{ut}`–`\label{mde3}`, lines 762–800).

## Formalization notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Papers.arxiv_2603_06019

public section

noncomputable section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Weak* Spectral Continuity (`Lemma 2.2`) and Compactness -/

/-- **`Lemma 2.2`** (`\label{dc}`, lines 442–443; invoked at lines 610–614): weak* convergence
`\mu_k \rightharpoonup \mu` in `RadonSignedMeasure [0, 1]` implies
`\lambda_m(\mu_k) \to \lambda_m(\mu)` for all `m \ge 0`. -/
theorem tendsto_mdeEigenvalue_unitInterval_of_tendsto_weakDualIcc
    {μ : ℕ → RadonSignedMeasure (Icc (0 : ℝ) 1)} {μ₀ : RadonSignedMeasure (Icc (0 : ℝ) 1)}
    (hweak : Tendsto (fun k ↦ ODE.toWeakDualIcc (μ k)) atTop (𝓝 (ODE.toWeakDualIcc μ₀)))
    (m : ℕ) :
    Tendsto (fun k ↦ ODE.mdeEigenvalue zero_lt_one (μ k) m) atTop
      (𝓝 (ODE.mdeEigenvalue zero_lt_one μ₀ m)) := by
  simpa only [ODE.mdeEigenvalue_def] using
    ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc zero_lt_one hweak m

private lemma radonMeasureOfLp_nonpos_of_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hq : (q : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) :
    radonMeasureOfLp q ≤ 0 := by
  rw [radonMeasureOfLp_def]
  exact ODE.radonSignedMeasureOfIntegrable_nonpos_of_ae (integrableOn_of_lp q) hq

private lemma crit_measure_nonpos {p r : ℝ} (c : LpCriticalMaximizer p r) :
    (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
     radonMeasureOfLp c.q) ≤ 0 := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
  refine radonMeasureOfLp_nonpos_of_ae ?_
  filter_upwards [c.hq_ae, ae_restrict_mem measurableSet_Icc] with t ht htIcc
  rw [ht, Pi.zero_apply, c.hq_formula t htIcc, neg_nonpos]
  exact Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _

private lemma crit_measure_norm_le {p r : ℝ} (c : LpCriticalMaximizer p r) :
    ‖(have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
      radonMeasureOfLp c.q)‖ ≤ r := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
  exact (norm_radonMeasureOfLp_le c.q).trans_eq (mem_lpSphere_iff.mp c.hq_sph)

/-- **Weak* compactness and eigenvalue convergence** (`\label{qpw}`, lines 602–615):
along a subsequence `p_k = seqExp (φ k) → 1+`, the induced measures `\mu_{p_k}` converge weak* in
`RadonSignedMeasure [0, 1]` to a nonpositive measure `\mu` with `\|\mu\| \le r`, and
`\xi_{p_k} \to \lambda_1(\mu)`, `\eta_{p_k} \to \lambda_2(\mu)`. -/
theorem exists_weakStar_subseq_of_lpCriticalMaximizer {r : ℝ} (hr : 0 < r)
    (crit : ∀ {p : ℝ}, 1 < p → 0 < r → LpCriticalMaximizer p r) :
    ∃ (φ : ℕ → ℕ) (μ : RadonSignedMeasure (Icc (0 : ℝ) 1)),
      StrictMono φ ∧ μ ≤ 0 ∧ ‖μ‖ ≤ r ∧
      (let p : ℕ → ℝ := fun k ↦ seqExp (φ k)
       let c : ∀ k, LpCriticalMaximizer (p k) r := fun k ↦ crit (one_lt_seqExp (φ k)) hr
       let μ_k : ℕ → RadonSignedMeasure (Icc (0 : ℝ) 1) := fun k ↦
         have _ : Fact (1 ≤ ENNReal.ofReal (p k)) :=
           ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (φ k)).le⟩
         radonMeasureOfLp (c k).q
       Tendsto (fun k ↦ ODE.toWeakDualIcc (μ_k k)) atTop (𝓝 (ODE.toWeakDualIcc μ)) ∧
       Tendsto (fun k ↦ (c k).ξ) atTop (𝓝 (ODE.mdeEigenvalue zero_lt_one μ 0)) ∧
       Tendsto (fun k ↦ (c k).η) atTop (𝓝 (ODE.mdeEigenvalue zero_lt_one μ 1))) := by
  let c₀ : ∀ k, LpCriticalMaximizer (seqExp k) r := fun k ↦ crit (one_lt_seqExp k) hr
  obtain ⟨μ, hμ_norm, φ, hφ_mono, hweak⟩ :=
    ODE.isSeqCompact_closedBall_radonSignedMeasure (fun k ↦ crit_measure_norm_le (c₀ k))
  have hμ_nonpos : μ ≤ 0 :=
    ODE.le_zero_of_tendsto_weakDualIcc hweak (fun k ↦ crit_measure_nonpos (c₀ (φ k)))
  refine ⟨φ, μ, hφ_mono, hμ_nonpos, hμ_norm, ?_⟩
  dsimp only
  have h0 := tendsto_mdeEigenvalue_unitInterval_of_tendsto_weakDualIcc hweak 0
  have h1 := tendsto_mdeEigenvalue_unitInterval_of_tendsto_weakDualIcc hweak 1
  exact ⟨hweak, h0.congr fun k ↦ ((c₀ (φ k)).hξ_eq).symm,
    h1.congr fun k ↦ ((c₀ (φ k)).hη_eq).symm⟩

/-! ### 2. MDE Bridges and Uniform Convergence Helpers (`Lemma ucs`, `Lemma umu`) -/

private lemma crit_qCont_continuousOn {p r : ℝ} (c : LpCriticalMaximizer p r) :
    ContinuousOn c.qCont (Icc (0 : ℝ) 1) :=
  ((((c.hy_contDiff.continuous.continuousOn.pow 2).add
    (c.hz_contDiff.continuous.continuousOn.pow 2)).rpow_const
    (fun _ _ ↦ Or.inr (sub_nonneg.mpr (one_lt_conjExp c.hp).le))).neg).congr c.hq_formula

/-- Integrability of the continuous representative `c.qCont` of a critical potential on `[0, 1]`. -/
theorem crit_qCont_integrableOn {p r : ℝ} (c : LpCriticalMaximizer p r) :
    IntegrableOn c.qCont (Icc (0 : ℝ) 1) volume :=
  (crit_qCont_continuousOn c).integrableOn_Icc

private lemma crit_hFun_continuousOn {p r : ℝ} (c : LpCriticalMaximizer p r) :
    ContinuousOn c.hFun (Icc (0 : ℝ) 1) := by
  have : c.hFun = fun t ↦ 2 * c.a ^ 2 + 2 * c.b ^ 2 - 4 * c.ξ * c.y t ^ 2 - 4 * c.η * c.z t ^ 2 :=
    funext c.hFun_def
  rw [this]
  exact ((continuousOn_const.sub
    (continuousOn_const.mul (c.hy_contDiff.continuous.continuousOn.pow 2))).sub
    (continuousOn_const.mul (c.hz_contDiff.continuous.continuousOn.pow 2)))

/-- Identification of the signed Radon measure induced by `c.q` with the measure induced by its
continuous representative `c.qCont` on `[0, 1]`. -/
theorem radonMeasureOfLp_eq_qCont {p r : ℝ} (c : LpCriticalMaximizer p r) :
    (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
     radonMeasureOfLp c.q) =
      ODE.radonSignedMeasureOfIntegrable (crit_qCont_integrableOn c) := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
  ext s hs
  change (radonMeasureOfLp c.q) s =
    (ODE.radonSignedMeasureOfIntegrable (crit_qCont_integrableOn c)) s
  rw [radonMeasureOfLp_apply c.q hs,
    ODE.radonSignedMeasureOfIntegrable_apply (crit_qCont_integrableOn c) hs]
  exact setIntegral_congr_ae (MeasurableSet.subtype_image measurableSet_Icc hs)
    (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
      (Subtype.coe_image_subset (Icc (0 : ℝ) 1) s) c.hq_ae))

private lemma crit_linear_isMeasureDiffEqSol {p r : ℝ} (c : LpCriticalMaximizer p r)
    {w : ℝ → ℝ} {lam vel : ℝ} (hw_c2 : ContDiff ℝ 2 w) (hw0 : w 0 = 0) (hvel : vel = deriv w 0)
    (hw_ode : ∀ t ∈ Icc (0 : ℝ) 1, deriv (deriv w) t + lam * w t + c.qCont t * w t = 0) :
    let μ_q :=
      have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
      radonMeasureOfLp c.q
    ODE.IsMeasureDiffEqSol 0 1 (μ_q + lam • ODE.lebesgueIcc 0 1) 0 w (deriv w) 0 vel := by
  intro μ_q
  have hq_int := crit_qCont_integrableOn c
  have hlam_int : IntegrableOn (fun _ : ℝ ↦ lam) (Icc (0 : ℝ) 1) volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hsum_int : IntegrableOn (fun t ↦ c.qCont t + lam) (Icc (0 : ℝ) 1) volume :=
    hq_int.add hlam_int
  have hdw_c1 : ContDiff ℝ 1 (deriv w) :=
    contDiffOn_univ.mp ((hw_c2.contDiffOn).deriv_of_isOpen isOpen_univ (by norm_num))
  have hsol := ODE.isMeasureDiffEqSol_of_classical zero_le_one hsum_int IntervalIntegrable.zero
    (fun t _ ↦ ((hw_c2.differentiable (by decide) t).hasDerivAt).hasDerivWithinAt)
    hdw_c1.continuous.continuousOn
    (fun t ht ↦ (hdw_c1.differentiable one_ne_zero t).hasDerivAt.congr_deriv (by
      simp only [Pi.zero_apply]; linarith [hw_ode t (Ioo_subset_Icc_self ht)]))
  have hmeas_eq :
      ODE.radonSignedMeasureOfIntegrable hsum_int = μ_q + lam • ODE.lebesgueIcc 0 1 := by
    rw [ODE.radonSignedMeasureOfIntegrable_add hq_int hlam_int, ← radonMeasureOfLp_eq_qCont c]
    congr 1
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) volume :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    rw [ODE.lebesgueIcc_def, ← ODE.radonSignedMeasureOfIntegrable_smul lam h1 (h1.const_mul lam)]
    congr 1; funext t; ring
  rwa [hmeas_eq, hw0, ← hvel] at hsol

private lemma crit_y_isMeasureDiffEqSol {p r : ℝ} (c : LpCriticalMaximizer p r) :
    let μ_q :=
      have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
      radonMeasureOfLp c.q
    ODE.IsMeasureDiffEqSol 0 1 (μ_q + c.ξ • ODE.lebesgueIcc 0 1) 0 c.y (deriv c.y) 0 c.a :=
  crit_linear_isMeasureDiffEqSol c c.hy_contDiff c.hy_bc0 c.ha_eq c.hy_ode

private lemma crit_z_isMeasureDiffEqSol {p r : ℝ} (c : LpCriticalMaximizer p r) :
    let μ_q :=
      have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
      radonMeasureOfLp c.q
    ODE.IsMeasureDiffEqSol 0 1 (μ_q + c.η • ODE.lebesgueIcc 0 1) 0 c.z (deriv c.z) 0 c.b :=
  crit_linear_isMeasureDiffEqSol c c.hz_contDiff c.hz_bc0 c.hb_eq c.hz_ode

private lemma crit_u_isMeasureDiffEqSol {p r : ℝ} (c : LpCriticalMaximizer p r) :
    let μ_q :=
      have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr c.hp.le⟩
      radonMeasureOfLp c.q
    let α : ℝ := 2 * (1 + 1 / conjExp p)
    ODE.IsMeasureDiffEqSol 0 1 (α • μ_q) c.hFun c.uFun (deriv c.uFun) 0 0 := by
  intro μ_q α
  have ht2_ne : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hu_c2 : ContDiff ℝ 2 c.uFun := by
    have : c.uFun = fun t ↦ c.y t ^ 2 + c.z t ^ 2 := funext c.uFun_def
    rw [this]; exact (c.hy_contDiff.pow 2).add (c.hz_contDiff.pow 2)
  have hdu_c1 : ContDiff ℝ 1 (deriv c.uFun) :=
    contDiffOn_univ.mp ((hu_c2.contDiffOn).deriv_of_isOpen isOpen_univ (by norm_num))
  have hh_c := crit_hFun_continuousOn c
  have hq_int := crit_qCont_integrableOn c
  have haq_int : IntegrableOn (fun t ↦ α * c.qCont t) (Icc (0 : ℝ) 1) volume :=
    hq_int.const_mul α
  have hy0'_eq : derivWithin c.y (Icc (0 : ℝ) 1) 0 = c.a := by
    rw [((c.hy_contDiff.differentiable ht2_ne 0).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
    exact c.ha_eq.symm
  have hz0'_eq : derivWithin c.z (Icc (0 : ℝ) 1) 0 = c.b := by
    rw [((c.hz_contDiff.differentiable ht2_ne 0).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
    exact c.hb_eq.symm
  have hinh := inhomogeneous_ode_of_criticalSystem (ξ := c.ξ) (η := c.η) (one_lt_conjExp c.hp)
    c.hy_contDiff.contDiffOn c.hz_contDiff.contDiffOn c.hy_bc0 c.hz_bc0 hy0'_eq hz0'_eq
    (fun t ht ↦ by
      have h1 := c.hy_ode t (Ioo_subset_Icc_self ht)
      rw [c.hq_formula t (Ioo_subset_Icc_self ht)] at h1; linarith)
    (fun t ht ↦ by
      have h1 := c.hz_ode t (Ioo_subset_Icc_self ht)
      rw [c.hq_formula t (Ioo_subset_Icc_self ht)] at h1; linarith)
  have hsol := ODE.isMeasureDiffEqSol_of_classical zero_le_one haq_int
    (hh_c.intervalIntegrable_of_Icc zero_le_one)
    (fun t _ ↦ ((hu_c2.differentiable ht2_ne t).hasDerivAt).hasDerivWithinAt)
    hdu_c1.continuous.continuousOn
    (fun t ht ↦ by
      have hd2 := (hdu_c1.differentiable one_ne_zero t).hasDerivAt
      have hode := (hinh t ht).1
      have hq_val := c.hq_formula t (Ioo_subset_Icc_self ht)
      have hu_fn : c.uFun = fun s ↦ c.y s ^ 2 + c.z s ^ 2 := funext c.uFun_def
      refine hd2.congr_deriv ?_
      rw [hu_fn]
      simp only [c.hFun_def, hq_val, α] at hode ⊢
      linarith)
  have hmeas_eq : ODE.radonSignedMeasureOfIntegrable haq_int = α • μ_q := by
    rw [ODE.radonSignedMeasureOfIntegrable_smul α hq_int haq_int, ← radonMeasureOfLp_eq_qCont c]
  have hu0 : c.uFun 0 = 0 := by simp [c.uFun_def, c.hy_bc0, c.hz_bc0]
  have hdu0 : deriv c.uFun 0 = 0 := by
    have hfun : c.uFun = fun t ↦ c.y t ^ 2 + c.z t ^ 2 := funext c.uFun_def
    have hd : HasDerivAt c.uFun (2 * c.y 0 * deriv c.y 0 + 2 * c.z 0 * deriv c.z 0) 0 := by
      rw [hfun]
      convert (((c.hy_contDiff.differentiable ht2_ne 0).hasDerivAt.pow 2).add
        ((c.hz_contDiff.differentiable ht2_ne 0).hasDerivAt.pow 2)) using 1; ring
    rw [hd.deriv]; simp [c.hy_bc0, c.hz_bc0]
  rwa [hmeas_eq, hu0, hdu0] at hsol

private lemma integral_sq_pos_of_continuousOn_nonzero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hft₀ : f t₀ ≠ 0) :
    0 < ∫ t in Icc (0 : ℝ) 1, f t ^ 2 := by
  have hsq_pos : 0 < f t₀ ^ 2 := sq_pos_of_ne_zero hft₀
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp ((hf.pow 2) t₀ ht₀)
    (f t₀ ^ 2 / 2) (half_pos hsq_pos)
  let c : ℝ := max 0 (t₀ - δ / 2)
  let d : ℝ := min 1 (t₀ + δ / 2)
  have hcd : c < d := max_lt (lt_min zero_lt_one (by linarith [ht₀.1, hδ]))
    (lt_min (by linarith [ht₀.2, hδ]) (by linarith [hδ]))
  have hsub : Icc c d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hlow : ∀ t ∈ Icc c d, f t₀ ^ 2 / 2 ≤ f t ^ 2 := fun t ht ↦ by
    have hb := hδ_ball (hsub ht) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right 0 (t₀ - δ / 2)).trans ht.1,
        ht.2.trans (min_le_right 1 (t₀ + δ / 2))])
    dsimp only [Pi.pow_apply] at hb; rw [Real.dist_eq, abs_lt] at hb; linarith
  calc 0 < (d - c) * (f t₀ ^ 2 / 2) := mul_pos (sub_pos.mpr hcd) (half_pos hsq_pos)
    _ = ∫ _ in Icc c d, (f t₀ ^ 2 / 2) := by simp [hcd.le, smul_eq_mul]
    _ ≤ ∫ t in Icc c d, f t ^ 2 := setIntegral_mono_on
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
          (((hf.pow 2).integrableOn_Icc (μ := volume)).mono_set hsub) measurableSet_Icc hlow
    _ ≤ ∫ t in Icc (0 : ℝ) 1, f t ^ 2 := setIntegral_mono_set
          ((hf.pow 2).integrableOn_Icc (μ := volume))
          (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset

private lemma integral_sq_pos_of_mdeSol_zero_one (ν : RadonSignedMeasure (Icc (0 : ℝ) 1)) :
    0 < ∫ t in Icc (0 : ℝ) 1, (ODE.mdeSol 0 1 ν 0 0 1 t) ^ 2 := by
  let y := ODE.mdeSol 0 1 ν 0 0 1
  have hsol := ODE.mdeSol_spec zero_le_one ν IntervalIntegrable.zero 0 1
  have hne : ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0 := by
    by_contra! hall
    have hy0 : y 0 = 0 := hall 0 (left_mem_Icc.mpr zero_le_one)
    have hd := ODE.hasDerivWithinAt_right_at_left_of_isMeasureDiffEqSol zero_lt_one hsol
    change HasDerivWithinAt y (1 - y 0 * ν {x : Icc (0 : ℝ) 1 | x.1 = 0}) (Ici 0) 0 at hd
    rw [hy0, zero_mul, sub_zero] at hd
    have hd0 : HasDerivWithinAt y 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht; exact hall t ht) hy0
    linarith [hd.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)),
      hd0.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))]
  obtain ⟨t₀, ht₀, hyt₀⟩ := hne
  exact integral_sq_pos_of_continuousOn_nonzero hsol.continuousOn_y ht₀ hyt₀

private def toCMap (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ f x.1, hf.comp_continuous continuous_subtype_val fun x ↦ x.2⟩

private lemma tendstoUniformlyOn_iff_tendsto_toCMap {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_n : ∀ k, ContinuousOn (f_n k) (Icc (0 : ℝ) 1)) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn f_n f atTop (Icc (0 : ℝ) 1) ↔
      Tendsto (fun k ↦ toCMap (f_n k) (hf_n k)) atTop (𝓝 (toCMap f hf)) := by
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h (ε / 2) (half_pos hε)] with k hk
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro x
    have h1 : |f_n k x.1 - f x.1| < ε / 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hk x.1 x.2
    exact h1.trans (half_lt_self hε)
  · filter_upwards [h ε hε] with k hk t ht
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε] at hk
    simpa [Real.dist_eq, abs_sub_comm, toCMap] using hk ⟨t, ht⟩

private lemma tendsto_integral_sq_of_tendstoUniformlyOn {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_n : ∀ k, ContinuousOn (f_n k) (Icc (0 : ℝ) 1)) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hunif : TendstoUniformlyOn f_n f atTop (Icc (0 : ℝ) 1)) :
    Tendsto (fun k ↦ ∫ t in Icc (0 : ℝ) 1, f_n k t ^ 2) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) 1, f t ^ 2)) := by
  have hsq : Tendsto (fun k ↦ toCMap (f_n k) (hf_n k) ^ 2) atTop (𝓝 (toCMap f hf ^ 2)) :=
    ((tendstoUniformlyOn_iff_tendsto_toCMap hf_n hf).mp hunif).pow 2
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hsq ε hε] with k hk
  rw [dist_eq_norm] at hk
  have hint_n : IntegrableOn (fun t ↦ f_n k t ^ 2) (Icc (0 : ℝ) 1) volume :=
    ((hf_n k).pow 2).integrableOn_Icc (μ := volume)
  have hint_0 : IntegrableOn (fun t ↦ f t ^ 2) (Icc (0 : ℝ) 1) volume :=
    (hf.pow 2).integrableOn_Icc (μ := volume)
  rw [Real.dist_eq, ← integral_sub hint_n hint_0]
  calc |∫ t in Icc (0 : ℝ) 1, (f_n k t ^ 2 - f t ^ 2)|
      ≤ ∫ t in Icc (0 : ℝ) 1, |f_n k t ^ 2 - f t ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Icc (0 : ℝ) 1, ‖toCMap (f_n k) (hf_n k) ^ 2 - toCMap f hf ^ 2‖ := by
        refine setIntegral_mono_on (hint_n.sub hint_0).norm
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
          fun t ht ↦ ?_
        have h1 := (toCMap (f_n k) (hf_n k) ^ 2 - toCMap f hf ^ 2).norm_coe_le_norm ⟨t, ht⟩
        simpa [toCMap, Real.norm_eq_abs] using h1
    _ = ‖toCMap (f_n k) (hf_n k) ^ 2 - toCMap f hf ^ 2‖ := by simp
    _ < ε := hk

private lemma tendstoUniformlyOn_scalar_mul {c_n : ℕ → ℝ} {c : ℝ} {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_n : ∀ k, ContinuousOn (f_n k) (Icc (0 : ℝ) 1)) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hc : Tendsto c_n atTop (𝓝 c))
    (hunif : TendstoUniformlyOn f_n f atTop (Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun k t ↦ c_n k * f_n k t) (fun t ↦ c * f t) atTop (Icc (0 : ℝ) 1) :=
  (tendstoUniformlyOn_iff_tendsto_toCMap
    (fun k ↦ continuousOn_const.mul (hf_n k)) (continuousOn_const.mul hf)).mpr
    (hc.smul ((tendstoUniformlyOn_iff_tendsto_toCMap hf_n hf).mp hunif))

/-- Uniform convergence of quadratic combinations `u_n^2 + κ_n^2 v_n^2` to `u^2 + κ^2 v^2` on
`[0, 1]` when `u_n → u` and `v_n → v` uniformly on `[0, 1]` and `κ_n → κ`. -/
theorem tendstoUniformlyOn_add_mul_sq {u_n v_n : ℕ → ℝ → ℝ} {u v : ℝ → ℝ} {κ_n : ℕ → ℝ}
    {κ : ℝ} (hu_n : ∀ k, ContinuousOn (u_n k) (Icc (0 : ℝ) 1))
    (hv_n : ∀ k, ContinuousOn (v_n k) (Icc (0 : ℝ) 1))
    (hu_c : ContinuousOn u (Icc (0 : ℝ) 1)) (hv_c : ContinuousOn v (Icc (0 : ℝ) 1))
    (hu : TendstoUniformlyOn u_n u atTop (Icc (0 : ℝ) 1))
    (hv : TendstoUniformlyOn v_n v atTop (Icc (0 : ℝ) 1))
    (hκ : Tendsto κ_n atTop (𝓝 κ)) :
    TendstoUniformlyOn (fun k t ↦ u_n k t ^ 2 + κ_n k ^ 2 * v_n k t ^ 2)
      (fun t ↦ u t ^ 2 + κ ^ 2 * v t ^ 2) atTop (Icc (0 : ℝ) 1) := by
  have h1 : Tendsto
      (fun k ↦ toCMap (u_n k) (hu_n k) ^ 2 + (κ_n k ^ 2) • toCMap (v_n k) (hv_n k) ^ 2)
      atTop (𝓝 (toCMap u hu_c ^ 2 + (κ ^ 2) • toCMap v hv_c ^ 2)) :=
    (((tendstoUniformlyOn_iff_tendsto_toCMap hu_n hu_c).mp hu).pow 2).add
      ((hκ.pow 2).smul (((tendstoUniformlyOn_iff_tendsto_toCMap hv_n hv_c).mp hv).pow 2))
  exact (tendstoUniformlyOn_iff_tendsto_toCMap
    (fun k ↦ ((hu_n k).pow 2).add (continuousOn_const.mul ((hv_n k).pow 2)))
    ((hu_c.pow 2).add (continuousOn_const.mul (hv_c.pow 2)))).mpr h1


/-! ### 3. Extraction of `LimitingEigenpair r` (`Lemma ucs`, `Remark la9`, `Lemma nm1`,
`Lemma umu`) -/

private lemma mdeEigenvalue_zero_pos_of_nonpos {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)}
    (hμ_nonpos : μ ≤ 0) :
    0 < ODE.mdeEigenvalue zero_lt_one μ 0 := by
  obtain ⟨basis, eigvec, hval, heq, _, _⟩ := ODE.exists_mdeEigenbasis zero_lt_one μ
  let u₀ := eigvec 0
  have hu₀_norm : ‖TauCeti.W1p0.valueL u₀‖ = 1 := by
    rw [hval 0]; exact basis.orthonormal.1 0
  have hsturm := heq 0 u₀
  rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, ODE.sturmForm_def,
    real_inner_self_eq_norm_sq] at hsturm
  have hmde_le : ODE.mdeIntegral μ
      (fun t ↦ ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t) ^ 2) (Icc 0 1) ≤ 0 :=
    ODE.mdeIntegral_nonpos_of_nonpos hμ_nonpos measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hmde_eq : ODE.mdeIntegral μ
      (fun t ↦ ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) (Icc 0 1) =
      ODE.mdeIntegral μ
        (fun t ↦ ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t) ^ 2) (Icc 0 1) :=
    ODE.mdeIntegral_congr_Icc μ (fun _ _ ↦ (sq _).symm) (Icc 0 1)
  have hgrad_pos : 0 < ‖TauCeti.W1p.gradient u₀.1‖ := by
    by_contra! hle
    have hgrad0 : ‖TauCeti.W1p.gradient u₀.1‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hrep0 : ODE.h10RepL zero_lt_one u₀ = 0 := by
      have hag := ODE.agmon_h10RepL_sq_le zero_lt_one u₀
      rw [hgrad0, mul_zero] at hag
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hag (sq_nonneg _)))
    have h1 := ODE.inner_valueL_eq_intervalIntegral_h10RepL zero_lt_one u₀ u₀
    rw [real_inner_self_eq_norm_sq, hu₀_norm, hrep0] at h1
    simp at h1
  have hsq_pos : 0 < ‖TauCeti.W1p.gradient u₀.1‖ ^ 2 := sq_pos_of_pos hgrad_pos
  dsimp only [u₀] at hsturm hmde_le hmde_eq hsq_pos ⊢
  linarith

private lemma scale_mdeSol_zero_one {ν : RadonSignedMeasure (Icc (0 : ℝ) 1)} {w dw : ℝ → ℝ}
    {vel : ℝ} (hvel : 0 < vel) (hsol : ODE.IsMeasureDiffEqSol 0 1 ν 0 w dw 0 vel) :
    ∀ t ∈ Icc (0 : ℝ) 1, w t = vel * ODE.mdeSol 0 1 ν 0 0 1 t := by
  have hv_ne : vel ≠ 0 := hvel.ne'
  have hsol_sc : ODE.IsMeasureDiffEqSol 0 1 ν 0 ((1 / vel) • w) ((1 / vel) • dw) 0 1 := by
    rw [ODE.isMeasureDiffEqSol_def] at hsol ⊢
    refine ⟨hsol.1.const_smul _, IntervalIntegrable.zero, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · simp [hsol.2.2.1 t ht]
    · simp [hsol.2.2.2.1, inv_mul_cancel₀ hv_ne]
    · have h1 := hsol.2.2.2.2 t ht
      change dw t = vel - ODE.mdeIntegral ν w (Icc 0 t) + ∫ s in (0 : ℝ)..t, (0 : ℝ) at h1
      change ((1 / vel) • dw) t =
        1 - ODE.mdeIntegral ν ((1 / vel) • w) (Icc 0 t) + ∫ s in (0 : ℝ)..t, (0 : ℝ)
      simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_zero, add_zero] at h1 ⊢
      rw [h1, ODE.mdeIntegral_smul_fun]
      field_simp [hv_ne]
  have heq := ODE.eqOn_mdeSol_of_isMeasureDiffEqSol zero_le_one hsol_sc
  intro t ht
  have h1 := heq ht
  simp only [Pi.smul_apply, smul_eq_mul, one_div] at h1
  exact (inv_mul_eq_iff_eq_mul₀ hv_ne).mp h1

private lemma nodal_zero_of_limiting_z {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)}
    {z dz : ℝ → ℝ} {b : ℝ} (hb_pos : 0 < b)
    (hz_bc0 : z 0 = 0) (hz_bc1 : z 1 = 0)
    (hz_mde : ODE.IsMeasureDiffEqSol 0 1
      (μ + ODE.mdeEigenvalue zero_lt_one μ 1 • ODE.lebesgueIcc 0 1) 0 z dz 0 b)
    (hIz_pos : 0 < ∫ t in Icc (0 : ℝ) 1, z t ^ 2) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, z τ = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) τ, 0 < z t) ∧ (∀ t ∈ Ioo τ (1 : ℝ), z t < 0) := by
  obtain ⟨u_z, hu_rep, hw_form⟩ :=
    ODE.sturmForm_eq_zero_of_isMeasureDiffEqSol zero_lt_one hz_mde hz_bc1
  have hu_ne : u_z ≠ 0 := by
    intro h0
    have hz_zero : ∀ t ∈ Icc (0 : ℝ) 1, z t = 0 := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht0; · exact hz_bc0
      rcases ht.2.eq_or_lt with rfl | ht1; · exact hz_bc1
      simpa [h0] using (hu_rep ⟨t, ht⟩).symm
    have h0_int : ∫ t in Icc (0 : ℝ) 1, z t ^ 2 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hz_zero t ht]
    linarith
  have heig_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      ODE.sturmForm zero_lt_one μ u_z v =
        ODE.mdeEigenvalue zero_lt_one μ 1 *
          ⟪TauCeti.W1p0.valueL u_z, TauCeti.W1p0.valueL v⟫_ℝ := fun v ↦ by
    have h1 := hw_form v
    rw [ODE.sturmForm_add_smul_lebesgueIcc] at h1
    linarith
  have hz_eq_rep : EqOn (fun t ↦ ODE.h10RepL zero_lt_one u_z (Set.projIcc 0 1 zero_le_one t)) z
      (Icc (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only
    rw [Set.projIcc_of_mem zero_le_one ht, hu_rep ⟨t, ht⟩]
  have hsol_rep : ODE.IsMeasureDiffEqSol 0 1
      (μ + ODE.mdeEigenvalue zero_lt_one μ 1 • ODE.lebesgueIcc 0 1) 0
      (fun t ↦ ODE.h10RepL zero_lt_one u_z (Set.projIcc 0 1 zero_le_one t)) dz 0 b := by
    refine ⟨hz_mde.continuousOn_y.congr hz_eq_rep, IntervalIntegrable.zero,
      fun t ht ↦ (hz_eq_rep ht).trans (hz_mde.y_eq ht), hz_mde.2.2.2.1, fun t ht ↦ ?_⟩
    rw [hz_mde.dy_eq ht]
    congr 2
    exact (ODE.mdeIntegral_congr_Icc _ (fun s hs ↦ hz_eq_rep hs) (Icc 0 t)).symm
  obtain ⟨⟨τ, hτ_mem, hu_τ⟩, _, hsign⟩ :=
    ODE.mde_second_eigenfunction_unique_zero zero_lt_one μ hu_ne heig_eq
  obtain ⟨hpos_L, hneg_R⟩ := hsign τ hτ_mem hu_τ hsol_rep hb_pos
  refine ⟨τ, hτ_mem, (hu_rep ⟨τ, Ioo_subset_Icc_self hτ_mem⟩).symm.trans hu_τ,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← hu_rep ⟨t, ht.1.le, ht.2.le.trans hτ_mem.2.le⟩]; exact hpos_L t ht
  · rw [← hu_rep ⟨t, hτ_mem.1.le.trans ht.1.le, ht.2.le⟩]; exact hneg_R t ht

private lemma tendstoUniformlyOn_hFun_of_data {r : ℝ} {φ : ℕ → ℕ}
    (c : ∀ k, LpCriticalMaximizer (seqExp (φ k)) r) {ξ η a b : ℝ} {y z : ℝ → ℝ}
    (hy_c : ContinuousOn y (Icc (0 : ℝ) 1)) (hz_c : ContinuousOn z (Icc (0 : ℝ) 1))
    (hξ_lim : Tendsto (fun k ↦ (c k).ξ) atTop (𝓝 ξ))
    (hη_lim : Tendsto (fun k ↦ (c k).η) atTop (𝓝 η))
    (ha_lim : Tendsto (fun k ↦ (c k).a) atTop (𝓝 a))
    (hb_lim : Tendsto (fun k ↦ (c k).b) atTop (𝓝 b))
    (hy_unif : TendstoUniformlyOn (fun k ↦ (c k).y) y atTop (Icc (0 : ℝ) 1))
    (hz_unif : TendstoUniformlyOn (fun k ↦ (c k).z) z atTop (Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun k ↦ (c k).hFun)
      (fun t ↦ 2 * a ^ 2 + 2 * b ^ 2 - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2)
      atTop (Icc (0 : ℝ) 1) := by
  let h_lim : ℝ → ℝ := fun t ↦ 2 * a ^ 2 + 2 * b ^ 2 - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2
  have hh_lim_c : ContinuousOn h_lim (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.sub (continuousOn_const.mul (hy_c.pow 2))).sub
      (continuousOn_const.mul (hz_c.pow 2)))
  have hy_cm := (tendstoUniformlyOn_iff_tendsto_toCMap
    (fun k ↦ (c k).hy_contDiff.continuous.continuousOn) hy_c).mp hy_unif
  have hz_cm := (tendstoUniformlyOn_iff_tendsto_toCMap
    (fun k ↦ (c k).hz_contDiff.continuous.continuousOn) hz_c).mp hz_unif
  have hc_lim : Tendsto (fun k ↦ 2 * (c k).a ^ 2 + 2 * (c k).b ^ 2) atTop
      (𝓝 (2 * a ^ 2 + 2 * b ^ 2)) :=
    ((ha_lim.pow 2).const_mul 2).add ((hb_lim.pow 2).const_mul 2)
  have hcmap : Tendsto
      (fun k ↦ ((2 * (c k).a ^ 2 + 2 * (c k).b ^ 2) • (1 : C(Icc (0 : ℝ) 1, ℝ))) -
        (4 * (c k).ξ) • (toCMap (c k).y ((c k).hy_contDiff.continuous.continuousOn) ^ 2) -
        (4 * (c k).η) • (toCMap (c k).z ((c k).hz_contDiff.continuous.continuousOn) ^ 2))
      atTop
      (𝓝 (((2 * a ^ 2 + 2 * b ^ 2) • (1 : C(Icc (0 : ℝ) 1, ℝ))) -
        (4 * ξ) • (toCMap y hy_c ^ 2) - (4 * η) • (toCMap z hz_c ^ 2))) :=
    ((hc_lim.smul tendsto_const_nhds).sub ((hξ_lim.const_mul 4).smul (hy_cm.pow 2))).sub
      ((hη_lim.const_mul 4).smul (hz_cm.pow 2))
  have heq_k : ∀ k, toCMap (c k).hFun (crit_hFun_continuousOn (c k)) =
      ((2 * (c k).a ^ 2 + 2 * (c k).b ^ 2) • (1 : C(Icc (0 : ℝ) 1, ℝ))) -
        (4 * (c k).ξ) • (toCMap (c k).y ((c k).hy_contDiff.continuous.continuousOn) ^ 2) -
        (4 * (c k).η) • (toCMap (c k).z ((c k).hz_contDiff.continuous.continuousOn) ^ 2) :=
    fun k ↦ by ext x; simp [toCMap, (c k).hFun_def]
  have heq_0 : toCMap h_lim hh_lim_c =
      ((2 * a ^ 2 + 2 * b ^ 2) • (1 : C(Icc (0 : ℝ) 1, ℝ))) -
        (4 * ξ) • (toCMap y hy_c ^ 2) - (4 * η) • (toCMap z hz_c ^ 2) := by
    ext x; simp [toCMap, h_lim]
  exact (tendstoUniformlyOn_iff_tendsto_toCMap (fun k ↦ crit_hFun_continuousOn (c k))
    hh_lim_c).mpr (by simpa only [heq_k, heq_0] using hcmap)

private lemma mdeIntegral_u_and_inhom_mde {r : ℝ} (hr : 0 < r) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (c : ∀ k, LpCriticalMaximizer (seqExp (φ k)) r)
    {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)} (hμ_norm_le : ‖μ‖ ≤ r)
    (hweak : Tendsto (fun k ↦ ODE.toWeakDualIcc
      (have _ : Fact (1 ≤ ENNReal.ofReal (seqExp (φ k))) :=
         ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (φ k)).le⟩
       radonMeasureOfLp (c k).q)) atTop (𝓝 (ODE.toWeakDualIcc μ)))
    {ξ η a b : ℝ} {y z : ℝ → ℝ}
    (hy_c : ContinuousOn y (Icc (0 : ℝ) 1)) (hz_c : ContinuousOn z (Icc (0 : ℝ) 1))
    (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1)
    (hξ_lim : Tendsto (fun k ↦ (c k).ξ) atTop (𝓝 ξ))
    (hη_lim : Tendsto (fun k ↦ (c k).η) atTop (𝓝 η))
    (ha_lim : Tendsto (fun k ↦ (c k).a) atTop (𝓝 a))
    (hb_lim : Tendsto (fun k ↦ (c k).b) atTop (𝓝 b))
    (hy_unif : TendstoUniformlyOn (fun k ↦ (c k).y) y atTop (Icc (0 : ℝ) 1))
    (hz_unif : TendstoUniformlyOn (fun k ↦ (c k).z) z atTop (Icc (0 : ℝ) 1)) :
    ODE.mdeIntegral μ (fun t ↦ y t ^ 2 + z t ^ 2) (Icc 0 1) = -r ∧
      ‖μ‖ = r ∧
      ∃ du : ℝ → ℝ, ODE.IsMeasureDiffEqSol 0 1 ((2 : ℝ) • μ)
        (fun t ↦ 2 * a ^ 2 + 2 * b ^ 2 - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2)
        (fun t ↦ y t ^ 2 + z t ^ 2) du 0 0 := by
  let p : ℕ → ℝ := fun k ↦ seqExp (φ k)
  let μ_k : ℕ → RadonSignedMeasure (Icc (0 : ℝ) 1) := fun k ↦
    have _ : Fact (1 ≤ ENNReal.ofReal (p k)) :=
      ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (φ k)).le⟩
    radonMeasureOfLp (c k).q
  have hγ_top : Tendsto (fun k ↦ conjExp (p k)) atTop atTop :=
    tendsto_conjExp_seqExp.comp hφ.tendsto_atTop
  have hmde_u : ODE.mdeIntegral μ (fun t ↦ y t ^ 2 + z t ^ 2) (Icc 0 1) = -r := by
    let g_k : ℕ → C(Icc (0 : ℝ) 1, ℝ) := fun k ↦
      ⟨fun x ↦ (c k).y x.1 ^ 2 + (c k).z x.1 ^ 2,
        (((c k).hy_contDiff.continuous.pow 2).add ((c k).hz_contDiff.continuous.pow 2)).comp
          continuous_subtype_val⟩
    let g₀ : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ y x.1 ^ 2 + z x.1 ^ 2,
        ((hy_c.pow 2).add (hz_c.pow 2)).comp_continuous continuous_subtype_val fun x ↦ x.2⟩
    have hunif_u : TendstoUniformlyOn (fun k t ↦ (c k).y t ^ 2 + (c k).z t ^ 2)
        (fun t ↦ y t ^ 2 + z t ^ 2) atTop (Icc (0 : ℝ) 1) := by
      simpa using tendstoUniformlyOn_add_mul_sq
        (fun k ↦ (c k).hy_contDiff.continuous.continuousOn)
        (fun k ↦ (c k).hz_contDiff.continuous.continuousOn)
        hy_c hz_c hy_unif hz_unif (tendsto_const_nhds (x := (1 : ℝ)))
    have hg_lim : Tendsto g_k atTop (𝓝 g₀) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_u (ε / 2) (half_pos hε)] with k hk
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]; intro x
      have h1 : |(c k).y x.1 ^ 2 + (c k).z x.1 ^ 2 - (y x.1 ^ 2 + z x.1 ^ 2)| < ε / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using hk x.1 x.2
      exact h1.trans (half_lt_self hε)
    have hm_lim := ODE.tendsto_mdeIntegral_of_tendsto_weakDualIcc zero_lt_one hweak hg_lim
    rw [ODE.mdeIntegral_congr_Icc μ (g := fun t ↦ y t ^ 2 + z t ^ 2)
      (fun t ht ↦ by simp [g₀, Set.projIcc_of_mem zero_le_one ht]) (Icc 0 1)] at hm_lim
    have hm_k_eq : ∀ k, ODE.mdeIntegral (μ_k k)
        (fun t ↦ g_k k (Set.projIcc 0 1 zero_le_one t)) (Icc 0 1) = -(r ^ (p k)) := by
      intro k
      have _ : Fact (1 ≤ ENNReal.ofReal (p k)) :=
        ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (φ k)).le⟩
      rw [ODE.mdeIntegral_congr_Icc (μ_k k) (g := fun t ↦ (c k).y t ^ 2 + (c k).z t ^ 2)
        (fun t ht ↦ by simp [g_k, Set.projIcc_of_mem zero_le_one ht]) (Icc 0 1)]
      dsimp [μ_k]
      rw [radonMeasureOfLp_eq_qCont (c k),
        ODE.mdeIntegral_radonSignedMeasureOfIntegrable (crit_qCont_integrableOn (c k))
          (f := fun t ↦ (c k).y t ^ 2 + (c k).z t ^ 2)
          (((c k).hy_contDiff.continuous.continuousOn.pow 2).add
            ((c k).hz_contDiff.continuous.continuousOn.pow 2)) measurableSet_Icc,
        inter_self]
      have hsph := mem_lpSphere_iff.mp (c k).hq_sph
      rw [Lp.norm_def] at hsph
      have hp_pos : 0 < p k := zero_lt_one.trans (one_lt_seqExp (φ k))
      have hlp_int : ∫ t in Icc (0 : ℝ) 1, |(c k).qCont t| ^ (p k) = r ^ (p k) := by
        have h1 : (eLpNorm ((c k).q : ℝ → ℝ) (ENNReal.ofReal (p k))
            (volume.restrict (Icc (0 : ℝ) 1))).toReal =
            (∫ t in Icc (0 : ℝ) 1, |(c k).qCont t| ^ (p k)) ^ (p k)⁻¹ := by
          rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
            (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
            (Lp.aestronglyMeasurable (c k).q), ENNReal.toReal_ofReal hp_pos.le]
          congr 1; refine setIntegral_congr_ae measurableSet_Icc ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (c k).hq_ae] with t ht htIcc
          rw [ht htIcc, Real.norm_eq_abs]
        rw [h1] at hsph
        have hpow := congrArg (fun x : ℝ ↦ x ^ (p k)) hsph
        rwa [Real.rpow_inv_rpow
          (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hp_pos.ne'] at hpow
      have hprod_eq : ∫ t in Icc (0 : ℝ) 1, (c k).qCont t * ((c k).y t ^ 2 + (c k).z t ^ 2) =
          -(∫ t in Icc (0 : ℝ) 1, |(c k).qCont t| ^ (p k)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        have hu_nn : 0 ≤ (c k).y t ^ 2 + (c k).z t ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hrel_exp : (conjExp (p k) - 1) * p k = conjExp (p k) := by
          have hp1 : p k - 1 ≠ 0 := (sub_pos.mpr (one_lt_seqExp (φ k))).ne'
          rw [conjExp_def]
          exact (eq_div_iff hp1).mpr
            (by rw [mul_right_comm, sub_mul, div_mul_cancel₀ _ hp1]; ring)
        rw [(c k).hq_formula t ht, abs_neg, abs_of_nonneg (Real.rpow_nonneg hu_nn _),
          ← Real.rpow_mul hu_nn, hrel_exp]
        have h1 : -(((c k).y t ^ 2 + (c k).z t ^ 2) ^ (conjExp (p k) - 1)) *
            ((c k).y t ^ 2 + (c k).z t ^ 2) =
            -(((c k).y t ^ 2 + (c k).z t ^ 2) ^ (conjExp (p k) - 1) *
              ((c k).y t ^ 2 + (c k).z t ^ 2) ^ (1 : ℝ)) := by simp [Real.rpow_one]
        rw [h1, ← Real.rpow_add_of_nonneg hu_nn
          (sub_nonneg.mpr (one_lt_conjExp (one_lt_seqExp (φ k))).le) zero_le_one, sub_add_cancel]
      rw [hprod_eq, hlp_int]
    have hr_lim : Tendsto (fun k ↦ -(r ^ (p k))) atTop (𝓝 (-r)) := by
      have hp_lim : Tendsto p atTop (𝓝 1) :=
        (tendsto_nhdsWithin_iff.mp tendsto_seqExp_nhdsGT_one).1.comp hφ.tendsto_atTop
      simpa [Function.comp_def] using
        ((Real.continuousAt_const_rpow hr.ne').tendsto.comp hp_lim).neg
    exact tendsto_nhds_unique (hm_lim.congr hm_k_eq) hr_lim
  have hμ_norm : ‖μ‖ = r := by
    refine le_antisymm hμ_norm_le ?_
    have hbd := ODE.abs_mdeIntegral_le_of_bound μ (f := fun t ↦ y t ^ 2 + z t ^ 2)
      (S := Icc (0 : ℝ) 1) measurableSet_Icc (C := 1) zero_le_one
      fun t ht ↦ by
        rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hu_le t ht.1
    rw [hmde_u, abs_neg, abs_of_pos hr, one_mul] at hbd; exact hbd
  let h_lim : ℝ → ℝ := fun t ↦ 2 * a ^ 2 + 2 * b ^ 2 - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2
  let du : ℝ → ℝ := ODE.mdeSolDeriv 0 1 ((2 : ℝ) • μ) h_lim 0 0
  have hh_lim_c : ContinuousOn h_lim (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.sub (continuousOn_const.mul (hy_c.pow 2))).sub
      (continuousOn_const.mul (hz_c.pow 2)))
  have hu_sol_spec := ODE.mdeSol_spec zero_le_one ((2 : ℝ) • μ)
    (hh_lim_c.intervalIntegrable_of_Icc zero_le_one) 0 0
  refine ⟨hmde_u, hμ_norm, du, ?_⟩
  let α_k : ℕ → ℝ := fun k ↦ 2 * (1 + 1 / conjExp (p k))
  have hα_lim : Tendsto α_k atTop (𝓝 (2 : ℝ)) := by
    have h1 : Tendsto (fun k ↦ 2 * (1 + 1 / conjExp (p k))) atTop (𝓝 (2 * (1 + (0 : ℝ)))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hγ_top)).const_mul 2
    simpa [α_k] using h1
  have hweak_2μ : Tendsto (fun k ↦ ODE.toWeakDualIcc (α_k k • μ_k k)) atTop
      (𝓝 (ODE.toWeakDualIcc ((2 : ℝ) • μ))) := by
    rw [ODE.toWeakDualIcc_smul]
    simpa only [ODE.toWeakDualIcc_smul] using hα_lim.smul hweak
  have hh_unif : TendstoUniformlyOn (fun k ↦ (c k).hFun) h_lim atTop (Icc (0 : ℝ) 1) :=
    tendstoUniformlyOn_hFun_of_data c hy_c hz_c hξ_lim hη_lim ha_lim hb_lim hy_unif hz_unif
  have hh_L1 : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..1, |(c k).hFun s - h_lim s|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh_unif (ε / 2) (half_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
      fun _ _ ↦ abs_nonneg _)]
    calc ∫ s in (0 : ℝ)..1, |(c k).hFun s - h_lim s|
        ≤ ∫ _ in (0 : ℝ)..1, ε / 2 := intervalIntegral.integral_mono_on zero_le_one
            (((crit_hFun_continuousOn (c k)).sub hh_lim_c).abs.intervalIntegrable_of_Icc
              zero_le_one)
            intervalIntegrable_const fun s hs ↦ by
              have := hk s hs; rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
      _ = ε / 2 := by simp [smul_eq_mul]
      _ < ε := half_lt_self hε
  have hu_sol_lim := ODE.tendstoUniformlyOn_mdeSol_of_tendsto_weakDualIcc zero_le_one hweak_2μ
    (tendsto_const_nhds (x := (0 : ℝ))) (tendsto_const_nhds (x := (0 : ℝ)))
    (fun k ↦ (crit_hFun_continuousOn (c k)).intervalIntegrable_of_Icc zero_le_one)
    (hh_lim_c.intervalIntegrable_of_Icc zero_le_one) hh_L1
  have hu_eq_sol : EqOn (fun t ↦ y t ^ 2 + z t ^ 2)
      (ODE.mdeSol 0 1 ((2 : ℝ) • μ) h_lim 0 0) (Icc (0 : ℝ) 1) := fun t ht ↦ by
    have h1 : Tendsto (fun k ↦ (c k).uFun t) atTop (𝓝 (y t ^ 2 + z t ^ 2)) := by
      simpa [(c _).uFun_def] using ((hy_unif.tendsto_at ht).pow 2).add
        ((hz_unif.tendsto_at ht).pow 2)
    have h2 := hu_sol_lim.tendsto_at ht
    have hcongr : ∀ k, (c k).uFun t = ODE.mdeSol 0 1 (α_k k • μ_k k) (c k).hFun 0 0 t :=
      fun k ↦ ODE.eqOn_mdeSol_of_isMeasureDiffEqSol zero_le_one (crit_u_isMeasureDiffEqSol (c k)) ht
    exact tendsto_nhds_unique h1 (h2.congr fun k ↦ (hcongr k).symm)
  rw [ODE.isMeasureDiffEqSol_def] at hu_sol_spec ⊢
  refine ⟨(hy_c.pow 2).add (hz_c.pow 2),
    hu_sol_spec.2.1, fun t ht ↦ (hu_eq_sol ht).trans (hu_sol_spec.2.2.1 t ht),
    hu_sol_spec.2.2.2.1, fun t ht ↦ (hu_sol_spec.2.2.2.2 t ht).trans ?_⟩
  congr 1; congr 1
  exact ODE.mdeIntegral_congr_Icc ((2 : ℝ) • μ)
    (fun s hs ↦ (hu_eq_sol hs).symm) (Icc 0 t)

/-- **Unconditional existence of a `p → 1+` limiting eigenpair** (`Lemma ucs`, `Remark la9`,
`Lemma nm1`, `Lemma umu`, lines 622–800) for every `r > 0`. -/
theorem exists_limitingEigenpair {r : ℝ} (hr : 0 < r) : Nonempty (LimitingEigenpair r) := by
  let crit : ∀ {p : ℝ}, 1 < p → 0 < r → LpCriticalMaximizer p r :=
    fun hp hr' ↦ lpCriticalMaximizerOf hp hr'
  obtain ⟨φ, μ, hφ, hμ_nonpos, hμ_norm_le, hweak, hξ_lim, hη_lim⟩ :=
    exists_weakStar_subseq_of_lpCriticalMaximizer hr crit
  let p : ℕ → ℝ := fun k ↦ seqExp (φ k)
  let c : ∀ k, LpCriticalMaximizer (p k) r := fun k ↦ crit (one_lt_seqExp (φ k)) hr
  let μ_k : ℕ → RadonSignedMeasure (Icc (0 : ℝ) 1) := fun k ↦
    have _ : Fact (1 ≤ ENNReal.ofReal (p k)) :=
      ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (φ k)).le⟩
    radonMeasureOfLp (c k).q
  let ξ : ℝ := ODE.mdeEigenvalue zero_lt_one μ 0
  let η : ℝ := ODE.mdeEigenvalue zero_lt_one μ 1
  have hξη : ξ < η := ODE.mdeEigenvalue_zero_lt_one zero_lt_one μ
  have hξ_pos : 0 < ξ := mdeEigenvalue_zero_pos_of_nonpos hμ_nonpos
  let y_hat_k : ℕ → ℝ → ℝ := fun k ↦ ODE.mdeSol 0 1 (μ_k k + (c k).ξ • ODE.lebesgueIcc 0 1) 0 0 1
  let z_hat_k : ℕ → ℝ → ℝ := fun k ↦ ODE.mdeSol 0 1 (μ_k k + (c k).η • ODE.lebesgueIcc 0 1) 0 0 1
  let y_hat : ℝ → ℝ := ODE.mdeSol 0 1 (μ + ξ • ODE.lebesgueIcc 0 1) 0 0 1
  let z_hat : ℝ → ℝ := ODE.mdeSol 0 1 (μ + η • ODE.lebesgueIcc 0 1) 0 0 1
  have hyk_eq : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (c k).y t = (c k).a * y_hat_k k t := fun k ↦
    scale_mdeSol_zero_one (c k).ha_pos (crit_y_isMeasureDiffEqSol (c k))
  have hzk_eq : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (c k).z t = (c k).b * z_hat_k k t := fun k ↦
    scale_mdeSol_zero_one (c k).hb_pos (crit_z_isMeasureDiffEqSol (c k))
  have hweak_shift : ∀ {lam_n : ℕ → ℝ} {lam : ℝ}, Tendsto lam_n atTop (𝓝 lam) →
      Tendsto (fun k ↦ ODE.toWeakDualIcc (μ_k k + lam_n k • ODE.lebesgueIcc 0 1)) atTop
        (𝓝 (ODE.toWeakDualIcc (μ + lam • ODE.lebesgueIcc 0 1))) := by
    intro lam_n lam hlam
    simp_rw [ODE.toWeakDualIcc_add, ODE.toWeakDualIcc_smul]
    exact hweak.add (hlam.smul tendsto_const_nhds)
  have hyhat_unif : TendstoUniformlyOn y_hat_k y_hat atTop (Icc (0 : ℝ) 1) :=
    ODE.tendstoUniformlyOn_mdeSol_of_tendsto_weakDualIcc zero_le_one (hweak_shift hξ_lim)
      tendsto_const_nhds tendsto_const_nhds (fun _ ↦ IntervalIntegrable.zero)
      IntervalIntegrable.zero (by simp)
  have hzhat_unif : TendstoUniformlyOn z_hat_k z_hat atTop (Icc (0 : ℝ) 1) :=
    ODE.tendstoUniformlyOn_mdeSol_of_tendsto_weakDualIcc zero_le_one (hweak_shift hη_lim)
      tendsto_const_nhds tendsto_const_nhds (fun _ ↦ IntervalIntegrable.zero)
      IntervalIntegrable.zero (by simp)
  let Iy_k : ℕ → ℝ := fun k ↦ ∫ t in Icc (0 : ℝ) 1, y_hat_k k t ^ 2
  let Iz_k : ℕ → ℝ := fun k ↦ ∫ t in Icc (0 : ℝ) 1, z_hat_k k t ^ 2
  let Iy0 : ℝ := ∫ t in Icc (0 : ℝ) 1, y_hat t ^ 2
  let Iz0 : ℝ := ∫ t in Icc (0 : ℝ) 1, z_hat t ^ 2
  have hIy_pos : 0 < Iy0 := integral_sq_pos_of_mdeSol_zero_one _
  have hIz_pos : 0 < Iz0 := integral_sq_pos_of_mdeSol_zero_one _
  have hIy_lim : Tendsto Iy_k atTop (𝓝 Iy0) :=
    tendsto_integral_sq_of_tendstoUniformlyOn
      (fun _ ↦ ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1)
      (ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1) hyhat_unif
  have hIz_lim : Tendsto Iz_k atTop (𝓝 Iz0) :=
    tendsto_integral_sq_of_tendstoUniformlyOn
      (fun _ ↦ ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1)
      (ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1) hzhat_unif
  let κ_k : ℕ → ℝ := fun k ↦ (c k).b / (c k).a
  let κ : ℝ := Real.sqrt (Iy0 / Iz0)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (div_pos hIy_pos hIz_pos)
  have hκ_sq : ∀ k, κ_k k ^ 2 = Iy_k k / Iz_k k := by
    intro k
    have hl2 := (c k).hl2_eq
    have hy_int : ∫ t in Icc (0 : ℝ) 1, (c k).y t ^ 2 = (c k).a ^ 2 * Iy_k k := by
      rw [setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [hyk_eq k t ht, mul_pow]]
      exact MeasureTheory.integral_const_mul _ _
    have hz_int : ∫ t in Icc (0 : ℝ) 1, (c k).z t ^ 2 = (c k).b ^ 2 * Iz_k k := by
      rw [setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [hzk_eq k t ht, mul_pow]]
      exact MeasureTheory.integral_const_mul _ _
    rw [hy_int, hz_int] at hl2
    have hIz_ne : Iz_k k ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hl2
      exact mul_ne_zero (pow_ne_zero 2 (c k).ha_pos.ne')
        (integral_sq_pos_of_mdeSol_zero_one _).ne' hl2
    have ha_ne : (c k).a ^ 2 ≠ 0 := pow_ne_zero 2 (c k).ha_pos.ne'
    dsimp [κ_k]; rw [div_pow, div_eq_div_iff ha_ne hIz_ne]; linarith
  have hκ_lim : Tendsto κ_k atTop (𝓝 κ) :=
    ((hIy_lim.div hIz_lim hIz_pos.ne').sqrt).congr fun k ↦ by
      dsimp only [Pi.div_apply]
      rw [← hκ_sq k, Real.sqrt_sq (div_pos (c k).hb_pos (c k).ha_pos).le]
  let w_k : ℕ → ℝ → ℝ := fun k t ↦ y_hat_k k t ^ 2 + κ_k k ^ 2 * z_hat_k k t ^ 2
  let w : ℝ → ℝ := fun t ↦ y_hat t ^ 2 + κ ^ 2 * z_hat t ^ 2
  have hw_unif : TendstoUniformlyOn w_k w atTop (Icc (0 : ℝ) 1) :=
    tendstoUniformlyOn_add_mul_sq
      (fun _ ↦ ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1)
      (fun _ ↦ ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1)
      (ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1)
      (ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1)
      hyhat_unif hzhat_unif hκ_lim
  have hw_c : ContinuousOn w (Icc (0 : ℝ) 1) :=
    ((ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1).pow 2).add
      (continuousOn_const.mul
        ((ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1).pow 2))
  let Mw : ℝ := sSup ((fun t ↦ |w t|) '' Icc (0 : ℝ) 1)
  have hMw_pos : 0 < Mw := by
    have hbdd := (isCompact_Icc.image_of_continuousOn hw_c.abs).bddAbove
    have hw_int : ∫ t in Icc (0 : ℝ) 1, w t = 2 * Iy0 := by
      have hy_c : ContinuousOn (fun t ↦ y_hat t ^ 2) (Icc (0 : ℝ) 1) :=
        (ODE.continuousOn_mdeSol zero_le_one (μ + ξ • ODE.lebesgueIcc 0 1)
          IntervalIntegrable.zero 0 1).pow 2
      have hz_c : ContinuousOn (fun t ↦ z_hat t ^ 2) (Icc (0 : ℝ) 1) :=
        (ODE.continuousOn_mdeSol zero_le_one (μ + η • ODE.lebesgueIcc 0 1)
          IntervalIntegrable.zero 0 1).pow 2
      dsimp [w]
      rw [integral_add (hy_c.integrableOn_Icc (μ := volume))
          ((hz_c.integrableOn_Icc (μ := volume)).const_mul _),
        integral_const_mul, Real.sq_sqrt (div_pos hIy_pos hIz_pos).le]
      change Iy0 + Iy0 / Iz0 * Iz0 = 2 * Iy0
      rw [div_mul_cancel₀ _ hIz_pos.ne']; ring
    by_contra! hle
    have hw0 : ∀ t ∈ Icc (0 : ℝ) 1, w t = 0 := fun t ht ↦
      abs_eq_zero.mp (le_antisymm ((le_csSup hbdd ⟨t, ht, rfl⟩).trans hle) (abs_nonneg _))
    linarith [setIntegral_eq_zero_of_forall_eq_zero (μ := volume) hw0]
  have hγ_top : Tendsto (fun k ↦ conjExp (p k)) atTop atTop :=
    tendsto_conjExp_seqExp.comp hφ.tendsto_atTop
  have hwk_c : ∀ k, ContinuousOn (w_k k) (Icc (0 : ℝ) 1) := fun _ ↦
    ((ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1).pow 2).add
      (continuousOn_const.mul
        ((ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1).pow 2))
  have hNk_lim := tendsto_lpNorm_Icc_of_tendstoUniformlyOn hγ_top hwk_c hw_c hw_unif
  have ha_sq_lim : Tendsto (fun k ↦ (c k).a ^ 2) atTop (𝓝 (1 / Mw)) := by
    have hr_lim : Tendsto (fun k ↦ r ^ (p k - 1)) atTop (𝓝 (1 : ℝ)) := by
      have hp_lim : Tendsto (fun k ↦ p k - 1) atTop (𝓝 0) := by
        simpa using ((tendsto_nhdsWithin_iff.mp tendsto_seqExp_nhdsGT_one).1.comp
          hφ.tendsto_atTop).sub_const (1 : ℝ)
      simpa [Function.comp_def] using (Real.continuousAt_const_rpow hr.ne').tendsto.comp hp_lim
    have hrel : ∀ k, (c k).a ^ 2 * (∫ t in Icc (0 : ℝ) 1, |w_k k t| ^ conjExp (p k)) ^
        (1 / conjExp (p k)) = r ^ (p k - 1) := by
      intro k
      have hlp := (c k).hlpstar_norm
      have hγ_pos : 0 < conjExp (p k) := conjExp_pos (one_lt_seqExp (φ k))
      have hcongr : ∫ t in Icc (0 : ℝ) 1, ((c k).y t ^ 2 + (c k).z t ^ 2) ^ conjExp (p k) =
          ((c k).a ^ 2) ^ conjExp (p k) *
            ∫ t in Icc (0 : ℝ) 1, |w_k k t| ^ conjExp (p k) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        have hwk_nn : 0 ≤ w_k k t :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hfact : (c k).y t ^ 2 + (c k).z t ^ 2 = (c k).a ^ 2 * w_k k t := by
          rw [hyk_eq k t ht, hzk_eq k t ht]; dsimp [w_k, κ_k]; field_simp [(c k).ha_pos.ne']
        rw [hfact, abs_of_nonneg hwk_nn, Real.mul_rpow (sq_nonneg _) hwk_nn]
      rw [hcongr, Real.mul_rpow (Real.rpow_nonneg (sq_nonneg _) _)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div, Real.rpow_rpow_inv (sq_nonneg _) hγ_pos.ne', ← one_div] at hlp
      exact hlp
    refine (hr_lim.div hNk_lim hMw_pos.ne').congr' ?_
    filter_upwards [Metric.tendsto_nhds.mp hNk_lim (Mw / 2) (half_pos hMw_pos)] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    exact div_eq_of_eq_mul (by linarith) (hrel k).symm
  let a : ℝ := Real.sqrt (1 / Mw)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (one_div_pos.mpr hMw_pos)
  have ha_lim : Tendsto (fun k ↦ (c k).a) atTop (𝓝 a) :=
    (ha_sq_lim.sqrt).congr fun k ↦ Real.sqrt_sq (c k).ha_pos.le
  let b : ℝ := a * κ
  have hb_pos : 0 < b := mul_pos ha_pos hκ_pos
  have hb_lim : Tendsto (fun k ↦ (c k).b) atTop (𝓝 b) :=
    (ha_lim.mul hκ_lim).congr fun k ↦ by dsimp [κ_k]; field_simp [(c k).ha_pos.ne']
  let y : ℝ → ℝ := ODE.mdeSol 0 1 (μ + ξ • ODE.lebesgueIcc 0 1) 0 0 a
  let dy : ℝ → ℝ := ODE.mdeSolDeriv 0 1 (μ + ξ • ODE.lebesgueIcc 0 1) 0 0 a
  let z : ℝ → ℝ := ODE.mdeSol 0 1 (μ + η • ODE.lebesgueIcc 0 1) 0 0 b
  let dz : ℝ → ℝ := ODE.mdeSolDeriv 0 1 (μ + η • ODE.lebesgueIcc 0 1) 0 0 b
  have hy_mde :=
    ODE.mdeSol_spec zero_le_one (μ + ξ • ODE.lebesgueIcc 0 1) IntervalIntegrable.zero 0 a
  have hz_mde :=
    ODE.mdeSol_spec zero_le_one (μ + η • ODE.lebesgueIcc 0 1) IntervalIntegrable.zero 0 b
  have hy_eq_sc : EqOn y (fun t ↦ a * y_hat t) (Icc (0 : ℝ) 1) := fun t ht ↦ by
    have h1 := ODE.mdeSol_smul zero_le_one (μ + ξ • ODE.lebesgueIcc 0 1) a
      IntervalIntegrable.zero 0 1 ht
    simpa [y, y_hat, mul_zero, mul_one, Pi.smul_apply, smul_eq_mul] using h1
  have hz_eq_sc : EqOn z (fun t ↦ b * z_hat t) (Icc (0 : ℝ) 1) := fun t ht ↦ by
    have h1 := ODE.mdeSol_smul zero_le_one (μ + η • ODE.lebesgueIcc 0 1) b
      IntervalIntegrable.zero 0 1 ht
    simpa [z, z_hat, mul_zero, mul_one, Pi.smul_apply, smul_eq_mul] using h1
  have hy_unif : TendstoUniformlyOn (fun k ↦ (c k).y) y atTop (Icc (0 : ℝ) 1) := by
    have h1 := tendstoUniformlyOn_scalar_mul
      (fun _ ↦ ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1)
      (ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1) ha_lim hyhat_unif
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε] with k hk t ht; rw [hy_eq_sc ht, hyk_eq k t ht]; exact hk t ht
  have hz_unif : TendstoUniformlyOn (fun k ↦ (c k).z) z atTop (Icc (0 : ℝ) 1) := by
    have h1 := tendstoUniformlyOn_scalar_mul
      (fun _ ↦ ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1)
      (ODE.continuousOn_mdeSol zero_le_one _ IntervalIntegrable.zero 0 1) hb_lim hzhat_unif
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε] with k hk t ht; rw [hz_eq_sc ht, hzk_eq k t ht]; exact hk t ht
  have hy_bc0 : y 0 = 0 := by simpa using hy_mde.2.2.1 0 (left_mem_Icc.mpr zero_le_one)
  have hz_bc0 : z 0 = 0 := by simpa using hz_mde.2.2.1 0 (left_mem_Icc.mpr zero_le_one)
  have hy_bc1 : y 1 = 0 :=
    tendsto_nhds_unique (by
      have h1 := hy_unif.tendsto_at (right_mem_Icc.mpr zero_le_one)
      simp_rw [(c _).hy_bc1] at h1; exact h1) tendsto_const_nhds
  have hz_bc1 : z 1 = 0 :=
    tendsto_nhds_unique (by
      have h1 := hz_unif.tendsto_at (right_mem_Icc.mpr zero_le_one)
      simp_rw [(c _).hz_bc1] at h1; exact h1) tendsto_const_nhds
  have hy_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ y t := fun t ht ↦ by
    refine ge_of_tendsto' (hy_unif.tendsto_at ht) fun k ↦ ?_
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [(c k).hy_bc0]
    · rcases ht.2.eq_or_lt with rfl | ht1
      · simp [(c k).hy_bc1]
      · exact ((c k).hy_pos t ⟨ht0, ht1⟩).le
  have hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y t := by
    obtain ⟨u_e, hu_rep, hw_form⟩ :=
      ODE.sturmForm_eq_zero_of_isMeasureDiffEqSol zero_lt_one hy_mde hy_bc1
    have hu_ne : u_e ≠ 0 := by
      intro h0
      have hy_zero : ∀ t ∈ Icc (0 : ℝ) 1, y t = 0 := fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | ht0; · exact hy_bc0
        rcases ht.2.eq_or_lt with rfl | ht1; · exact hy_bc1
        simpa [h0] using (hu_rep ⟨t, ht⟩).symm
      have hyhat0 : ∀ t ∈ Icc (0 : ℝ) 1, y_hat t = 0 := fun t ht ↦ by
        have hsc := hy_eq_sc ht
        dsimp only at hsc
        rw [hy_zero t ht] at hsc
        exact (mul_eq_zero.mp hsc.symm).resolve_left ha_pos.ne'
      have h0_int : ∫ t in Icc (0 : ℝ) 1, y_hat t ^ 2 = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hyhat0 t ht]
      linarith [hIy_pos, h0_int]
    have heig_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        ODE.sturmForm zero_lt_one μ u_e v =
          ODE.mdeEigenvalue zero_lt_one μ 0 *
            ⟪TauCeti.W1p0.valueL u_e, TauCeti.W1p0.valueL v⟫_ℝ := fun v ↦ by
      have h1 := hw_form v
      rw [ODE.sturmForm_add_smul_lebesgueIcc] at h1
      dsimp [ξ] at h1; linarith
    rcases ODE.mde_groundState_pos_or_neg_on_Ioo zero_lt_one μ hu_ne heig_eq with hpos | hneg
    · exact fun t ht ↦ by simpa [hu_rep ⟨t, Ioo_subset_Icc_self ht⟩] using hpos t ht
    · exfalso
      have h1 := hneg (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [hu_rep ⟨1 / 2, by norm_num⟩] at h1
      linarith [hy_nonneg (1 / 2) ⟨by norm_num, by norm_num⟩]
  have hl2_eq : ∫ t in Icc (0 : ℝ) 1, y t ^ 2 = ∫ t in Icc (0 : ℝ) 1, z t ^ 2 :=
    tendsto_nhds_unique
      ((tendsto_integral_sq_of_tendstoUniformlyOn
        (fun k ↦ (c k).hy_contDiff.continuous.continuousOn)
        hy_mde.continuousOn_y hy_unif).congr fun k ↦ (c k).hl2_eq)
      (tendsto_integral_sq_of_tendstoUniformlyOn
        (fun k ↦ (c k).hz_contDiff.continuous.continuousOn)
        hz_mde.continuousOn_y hz_unif)
  have hIz_lim_pos : 0 < ∫ t in Icc (0 : ℝ) 1, z t ^ 2 := by
    rw [← hl2_eq]
    exact integral_sq_pos_of_continuousOn_nonzero hy_mde.continuousOn_y
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
      (hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩).ne'
  obtain ⟨τ, hτ_mem, hz_τ, hz_pos, hz_neg⟩ :=
    nodal_zero_of_limiting_z hb_pos hz_bc0 hz_bc1 hz_mde hIz_lim_pos
  have hu_eq_w : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 = (1 / Mw) * w t := fun t ht ↦ by
    rw [hy_eq_sc ht, hz_eq_sc ht]
    have ha2 : a ^ 2 = 1 / Mw := Real.sq_sqrt (one_div_pos.mpr hMw_pos).le
    dsimp [b, w]; linear_combination (y_hat t ^ 2 + κ ^ 2 * z_hat t ^ 2) * ha2
  have hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1 := fun t ht ↦ by
    rw [hu_eq_w t ht]
    have hw_nn : 0 ≤ w t := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hw_le : w t ≤ Mw := by
      have h1 : |w t| ≤ Mw :=
        le_csSup (isCompact_Icc.image_of_continuousOn hw_c.abs).bddAbove ⟨t, ht, rfl⟩
      rwa [abs_of_nonneg hw_nn] at h1
    calc (1 / Mw) * w t ≤ (1 / Mw) * Mw :=
          mul_le_mul_of_nonneg_left hw_le (one_div_nonneg.mpr hMw_pos.le)
      _ = 1 := one_div_mul_cancel hMw_pos.ne'
  have hsup_u : sSup ((fun t ↦ y t ^ 2 + z t ^ 2) '' Icc (0 : ℝ) 1) = 1 := by
    refine le_antisymm
      (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ hu_le t ht) ?_
    obtain ⟨t₀, ht₀, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hw_c.abs
    have hw_t₀ : |w t₀| = Mw := le_antisymm
      (le_csSup (isCompact_Icc.image_of_continuousOn hw_c.abs).bddAbove ⟨t₀, ht₀, rfl⟩)
      (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ ht₀_max ht)
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))] at hw_t₀
    have hu_t₀ : y t₀ ^ 2 + z t₀ ^ 2 = 1 := by
      rw [hu_eq_w t₀ ht₀, hw_t₀, one_div_mul_cancel hMw_pos.ne']
    have hu_c : ContinuousOn (fun t ↦ y t ^ 2 + z t ^ 2) (Icc (0 : ℝ) 1) :=
      (hy_mde.continuousOn_y.pow 2).add (hz_mde.continuousOn_y.pow 2)
    calc (1 : ℝ) = y t₀ ^ 2 + z t₀ ^ 2 := hu_t₀.symm
      _ ≤ sSup ((fun t ↦ y t ^ 2 + z t ^ 2) '' Icc (0 : ℝ) 1) :=
          le_csSup (isCompact_Icc.image_of_continuousOn hu_c).bddAbove ⟨t₀, ht₀, rfl⟩
  obtain ⟨hmde_u, hμ_norm, du, hu_mde⟩ :=
    mdeIntegral_u_and_inhom_mde hr hφ c hμ_norm_le hweak hy_mde.continuousOn_y
      hz_mde.continuousOn_y hu_le hξ_lim hη_lim ha_lim hb_lim hy_unif hz_unif
  exact ⟨{
    hr := hr, φ := φ, hφ := hφ, cSeq := c, μ := μ, hμ_nonpos := hμ_nonpos,
    ξ := ξ, η := η, a := a, b := b, τ := τ, y := y, z := z, dy := dy, dz := dz, du := du,
    hξ_eq := rfl, hη_eq := rfl, hξ_pos := hξ_pos, hξη := hξη, ha_pos := ha_pos, hb_pos := hb_pos,
    hy_bc0 := hy_bc0, hy_bc1 := hy_bc1, hdy0 := hy_mde.2.2.2.1,
    hz_bc0 := hz_bc0, hz_bc1 := hz_bc1, hdz0 := hz_mde.2.2.2.1,
    hy_mde := hy_mde, hz_mde := hz_mde, hy_pos := hy_pos,
    hτ_mem := hτ_mem, hz_τ := hz_τ, hz_pos := hz_pos, hz_neg := hz_neg,
    hl2_eq := hl2_eq, hu_le := hu_le, hsup_u := hsup_u, hmde_u := hmde_u, hμ_norm := hμ_norm,
    hu_mde := hu_mde, hweak_μ := hweak, hξ_lim := hξ_lim, hη_lim := hη_lim,
    ha_lim := ha_lim, hb_lim := hb_lim, hy_unif := hy_unif, hz_unif := hz_unif
  }⟩

/-- Canonical choice of a `LimitingEigenpair r` for `r > 0`. -/
def limitingEigenpairOf {r : ℝ} (hr : 0 < r) : LimitingEigenpair r :=
  Classical.choice (exists_limitingEigenpair hr)

/-- **`Lemma umu`** (`\label{ut}`, line 763): for any `LimitingEigenpair r`, the sum-of-squares
functions `(d.cSeq k).uFun` converge uniformly on `[0, 1]` to `y^2 + z^2`. -/
theorem limitingEigenpair_tendstoUniformlyOn_u {r : ℝ} (d : LimitingEigenpair r) :
    TendstoUniformlyOn (fun k ↦ (d.cSeq k).uFun) (fun t ↦ d.y t ^ 2 + d.z t ^ 2)
      atTop (Icc (0 : ℝ) 1) := by
  have heq : (fun k ↦ (d.cSeq k).uFun) =
      fun k t ↦ (d.cSeq k).y t ^ 2 + (d.cSeq k).z t ^ 2 := by
    funext k t
    exact (d.cSeq k).uFun_def t
  rw [heq]
  simpa only [one_pow, one_mul] using tendstoUniformlyOn_add_mul_sq
    (fun k ↦ (d.cSeq k).hy_contDiff.continuous.continuousOn)
    (fun k ↦ (d.cSeq k).hz_contDiff.continuous.continuousOn)
    d.hy_mde.continuousOn_y d.hz_mde.continuousOn_y d.hy_unif d.hz_unif
    (tendsto_const_nhds (x := (1 : ℝ)))

/-- **`Lemma umu`** (`\label{thz}`, line 765): for any `LimitingEigenpair r`, the forcing terms
`(d.cSeq k).hFun` converge uniformly on `[0, 1]` to
`2 a^2 + 2 b^2 - 4 \xi y^2 - 4 \eta z^2`. -/
theorem limitingEigenpair_tendstoUniformlyOn_h {r : ℝ} (d : LimitingEigenpair r) :
    TendstoUniformlyOn (fun k ↦ (d.cSeq k).hFun)
      (fun t ↦ 2 * d.a ^ 2 + 2 * d.b ^ 2 - 4 * d.ξ * d.y t ^ 2 - 4 * d.η * d.z t ^ 2)
      atTop (Icc (0 : ℝ) 1) :=
  tendstoUniformlyOn_hFun_of_data d.cSeq d.hy_mde.continuousOn_y d.hz_mde.continuousOn_y
    d.hξ_lim d.hη_lim d.ha_lim d.hb_lim d.hy_unif d.hz_unif

end

end

end Papers.arxiv_2603_06019

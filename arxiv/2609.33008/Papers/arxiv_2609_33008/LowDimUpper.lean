module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoer Shen, "A statistical theory for
   blind denoising: minimax estimation of the noise level from a single sample",
   arXiv:2609.33008, https://arxiv.org/abs/2609.33008v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33008.Likelihood

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz

/-!
# Low-Intrinsic-Dimensionality MLE Upper Bound and Norm Estimators

This module formalizes the low-dimensional upper bound and norm-estimator analysis from
`arXiv:2609.33008` (Section 3.1, Appendix B.3–B.4):

* **Uniform posterior-energy concentration**: self-contained
  proof that for any $P \in \mathcal{P}_{\mathrm{LD}}(k, R)$, $\lambda^\star \in \Lambda$, and
  $\eta \in (0, 1/2)$, with probability at least $1 - \eta$ under $Y \sim P_{\lambda^\star}$,
  $\sup_{\lambda \in \Lambda} |D_\lambda(Y) - d / \lambda^\star| \le B_\eta$.
* **MLE upper bound**: quadratic lower bound for
  `gaussianExcessLikelihood`, high-probability localization of `mleEstimator`, and worst-case MSE
  bound `ld_mle_mse_upper_bound`.
* **Norm-based estimators**: exact expectation of
  `rawNormVarStat`, single-Dirac bias counterexample, unbiasedness and exact variance of
  `uncenteredNormVarStat`, and the two-point variance counterexample showing that covering
  complexity $k$ does not control radial signal fluctuations.

## Source correspondence

* `arXiv:2609.33008`, `sections/03_main_results.tex`,
  `appendix/02_low_intrinsic.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_33008

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

/-! ### 1. Uniform posterior-energy concentration (`lem:ld-posterior-energy`) -/

section PosteriorEnergyConcentration

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 :=
  (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u)
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

private lemma continuous_posteriorQuadError {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) :
    Continuous (posteriorQuadError P lam) := by
  rw [show posteriorQuadError P lam = fun y ↦ (posteriorPartition P lam y)⁻¹ *
      ∫ x, Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) * ‖x - y‖ ^ 2 ∂P from funext fun y ↦ by
    rw [posteriorQuadError_def, integral_posteriorLaw P hlam.le y (fun x ↦ ‖x - y‖ ^ 2),
      smul_eq_mul]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [posteriorKernel_apply, smul_eq_mul])]
  refine ((continuous_posteriorPartition P hlam.le).inv₀ fun y ↦
    (posteriorPartition_pos P hlam.le y).ne').mul (continuous_of_dominated
    (F := fun y x ↦ Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) * ‖x - y‖ ^ 2) (bound := fun _ ↦ 2 / lam)
    (fun y ↦ (by fun_prop : Continuous fun x ↦
      Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) * ‖x - y‖ ^ 2).aestronglyMeasurable)
    (fun y ↦ .of_forall fun x ↦ ?_) (integrable_const _) (.of_forall fun x ↦ by fun_prop))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  have hm : (lam / 2) * (Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) * ‖x - y‖ ^ 2) =
      ((lam / 2) * ‖x - y‖ ^ 2) * Real.exp (-((lam / 2) * ‖x - y‖ ^ 2)) := by rw [neg_mul]; ring
  exact ((le_div_iff₀' (half_pos hlam)).mpr (hm ▸ mul_exp_neg_le_one _)).trans_eq (by ring)

private lemma badSet_posteriorQuadError_eq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {lamMin lamMax lamStar B : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    {y | ∃ lam ∈ precisionSet lamMin lamMax,
      B < |posteriorQuadError P lam y - (d : ℝ) / lamStar|} =
      {y | B < |posteriorQuadError P lamMin y - (d : ℝ) / lamStar|} ∪
        {y | B < |posteriorQuadError P lamMax y - (d : ℝ) / lamStar|} := by
  ext y; simp only [mem_ofPred_eq, mem_union]; refine ⟨fun ⟨lam, hlam, hgt⟩ ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    have hanti := antitoneOn_posteriorQuadError P y; have hl := mem_precisionSet_iff.mp hlam
    exact hgt.not_ge (abs_le.mpr
      ⟨by linarith only [(abs_le.mp hnot.2).1,
          hanti (hmin.trans_le hl.1) (hmin.trans_le hle) hl.2],
        by linarith only [(abs_le.mp hnot.1).2, hanti hmin (hmin.trans_le hl.1) hl.1]⟩)
  · rintro (h1 | h2)
    · exact ⟨lamMin, mem_precisionSet_iff.mpr ⟨le_rfl, hle⟩, h1⟩
    · exact ⟨lamMax, mem_precisionSet_iff.mpr ⟨hle, le_rfl⟩, h2⟩

private lemma measurableSet_badSet_posteriorQuadError {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {lamMin lamMax lamStar B : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    MeasurableSet {y | ∃ lam ∈ precisionSet lamMin lamMax,
      B < |posteriorQuadError P lam y - (d : ℝ) / lamStar|} := by
  rw [badSet_posteriorQuadError_eq P hmin hle]
  exact (measurableSet_lt measurable_const
    ((continuous_posteriorQuadError P hmin).sub continuous_const).abs.measurable).union
    (measurableSet_lt measurable_const
      ((continuous_posteriorQuadError P (hmin.trans_le hle)).sub continuous_const).abs.measurable)

private lemma one_le_log_inv_of_lt_quarter {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4) :
    1 ≤ Real.log (1 / δ) :=
  (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
    (Real.exp_one_lt_three.le.trans ((le_div_iff₀ hδ₀).mpr (by linarith only [hδ₁]))))

private lemma stdGaussian_norm_concentration {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {z : EuclideanSpace ℝ (Fin d) | Real.sqrt (2 * Real.log (8 / δ)) ≤
            |‖z‖ - ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂stdGaussian _|} ≤ δ / 4 ∧
      (∀ z : EuclideanSpace ℝ (Fin d),
        |‖z‖ - ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂stdGaussian _| <
          Real.sqrt (2 * Real.log (8 / δ)) →
          ‖z‖ ≤ Real.sqrt (d : ℝ) + Real.sqrt (6 * Real.log (1 / δ)) ∧
          |‖z‖ ^ 2 - (d : ℝ)| ≤
            6 * Real.sqrt ((d : ℝ) * Real.log (1 / δ)) + 6 * Real.log (1 / δ)) := by
  let E := EuclideanSpace ℝ (Fin d); let γ := ProbabilityTheory.stdGaussian E
  set ε₁ : ℝ := Real.sqrt (2 * Real.log (8 / δ)); set μ_norm : ℝ := ∫ w : E, ‖w‖ ∂γ
  have h4 : (4 : ℝ) < 1 / δ := (lt_div_iff₀ hδ₀).mpr (by linarith only [hδ₁])
  have hL1 : 1 ≤ Real.log (1 / δ) := one_le_log_inv_of_lt_quarter hδ₀ hδ₁
  have hlog8 : Real.log (8 / δ) ≤ 3 * Real.log (1 / δ) :=
    (Real.log_le_log (by positivity) (show 8 / δ ≤ (1 / δ) ^ 3 by
      rw [show (8 / δ : ℝ) = 8 * (1 / δ) by ring,
        show (1 / δ) ^ 3 = (1 / δ) ^ 2 * (1 / δ) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [h4]) (by positivity))).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hlog8_pos : 0 < Real.log (8 / δ) :=
    Real.log_pos (by rw [div_eq_mul_one_div]; linarith only [h4])
  have hlip : LipschitzWith 1 (fun z : E ↦ ‖z‖) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact abs_norm_sub_norm_le x y
  refine ⟨(ProbabilityTheory.measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith
    hlip (Real.sqrt_nonneg _)).trans_eq (by
      rw [Real.sq_sqrt (by positivity), NNReal.coe_one, one_pow, mul_one, neg_div,
        mul_div_cancel_left₀ _ two_ne_zero, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      ring), fun z hz ↦ ?_⟩
  have hmem : MemLp (fun w : E ↦ ‖w‖) 2 γ := (IsGaussian.memLp_two_id (μ := γ)).norm
  have hvar_le : variance (fun w : E ↦ ‖w‖) γ ≤ 1 := by
    simpa only [NNReal.coe_one, one_pow, mul_one] using
      (TauCeti.Probability.poincareInequality_stdGaussian E).variance_le_of_lipschitzWith
        zero_le_one hlip hmem
  have hvar_eq : variance (fun w : E ↦ ‖w‖) γ = (d : ℝ) - μ_norm ^ 2 := by
    rw [variance_eq_sub hmem, show ∫ w : E, ((fun u : E ↦ ‖u‖) ^ 2) w ∂γ = (d : ℝ) by
      simpa only [Pi.pow_apply, Fintype.card_fin] using
        (ProbabilityTheory.integral_norm_sq_stdGaussian (ι := Fin d))]
  have hμ_nonneg : 0 ≤ μ_norm := integral_nonneg fun _ ↦ norm_nonneg _
  have hμ_le : μ_norm ≤ Real.sqrt (d : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith only [variance_nonneg (fun w : E ↦ ‖w‖) γ, hvar_eq])
  have hμ_diff : |μ_norm ^ 2 - (d : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hvar_le, hvar_eq],
    by linarith only [variance_nonneg (fun w : E ↦ ‖w‖) γ, hvar_eq]⟩
  have hcross : 2 * Real.sqrt (d : ℝ) * ε₁ ≤ 5 * Real.sqrt ((d : ℝ) * Real.log (1 / δ)) := by
    have h1 : Real.sqrt (d : ℝ) * ε₁ ≤ Real.sqrt 6 * Real.sqrt ((d : ℝ) * Real.log (1 / δ)) := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by
        rw [show 6 * ((d : ℝ) * Real.log (1 / δ)) = (d : ℝ) * (6 * Real.log (1 / δ)) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith only [hlog8]) (by positivity))
    have h2 : 2 * Real.sqrt (6 : ℝ) ≤ 5 := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      two_ne_zero).mp (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    nlinarith only [h1, h2, Real.sqrt_nonneg ((d : ℝ) * Real.log (1 / δ))]
  have h1_le_sqrt : 1 ≤ Real.sqrt ((d : ℝ) * Real.log (1 / δ)) := Real.sqrt_one.symm.trans_le
    (Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hd) hL1))
  have hsqrt_le : ε₁ ≤ Real.sqrt (6 * Real.log (1 / δ)) :=
    Real.sqrt_le_sqrt (by linarith only [hlog8])
  refine ⟨by linarith only [(abs_lt.mp hz).2, hμ_le, hsqrt_le], ?_⟩
  have habs : |(‖z‖ - μ_norm) ^ 2 + 2 * μ_norm * (‖z‖ - μ_norm)| ≤
      |‖z‖ - μ_norm| ^ 2 + 2 * μ_norm * |‖z‖ - μ_norm| :=
    (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hμ_nonneg, sq_abs])
  have hbd1 : |‖z‖ - μ_norm| ^ 2 + 2 * μ_norm * |‖z‖ - μ_norm| ≤
      ε₁ ^ 2 + 2 * Real.sqrt (d : ℝ) * ε₁ := by
    nlinarith only [hz.le, hμ_le, hμ_nonneg, abs_nonneg (‖z‖ - μ_norm), Real.sqrt_nonneg (d : ℝ)]
  have htr := (abs_add_le _ _).trans (add_le_add habs hμ_diff)
  rw [← show ‖z‖ ^ 2 - (d : ℝ) =
    (‖z‖ - μ_norm) ^ 2 + 2 * μ_norm * (‖z‖ - μ_norm) + (μ_norm ^ 2 - (d : ℝ)) by ring] at htr
  linarith only [htr, hbd1, show ε₁ ^ 2 ≤ 6 * Real.log (1 / δ) by
    rw [Real.sq_sqrt (by positivity)]; linarith only [hlog8], hcross, h1_le_sqrt]

private lemma exists_partition_of_isLowDimPrior {d : ℕ} (hd : 1 ≤ d)
    {lamMin lamMax k R : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsLowDimPrior lamMin lamMax k R P) :
    ∃ (N : ℕ) (center : Fin N → EuclideanSpace ℝ (Fin d))
      (S : Fin N → Set (EuclideanSpace ℝ (Fin d))),
      1 ≤ N ∧ 1 + Real.log (N : ℝ) ≤ k ∧ (∀ m, MeasurableSet (S m)) ∧
      (⋃ m, S m) = P.support ∧
      (∀ m, ∀ x' ∈ S m, ‖x' - center m‖ ≤ lowDimResolution d lamMin lamMax) := by
  classical
  have hmax : 0 < lamMax := hmin.trans_le hle; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let r₀ : ℝ := lowDimResolution d lamMin lamMax; let r₀nn : ℝ≥0 := Real.toNNReal r₀
  have hr₀_pos : 0 < r₀ := by
    rw [show r₀ = lowDimResolution d lamMin lamMax from rfl, lowDimResolution_apply]; positivity
  obtain ⟨hProb, _, hcov_ne_top, hlog_le⟩ := (isLowDimPrior_def lamMin lamMax k R P).mp hP
  obtain ⟨Cset, _, hCfin, hCcover, hCencard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
  have hCne : Cset.Nonempty := hCcover.nonempty (Measure.nonempty_support hProb.ne_zero)
  let F_C : Finset (EuclideanSpace ℝ (Fin d)) := hCfin.toFinset; let N : ℕ := F_C.card
  have hk_bound : 1 + Real.log (N : ℝ) ≤ k := by
    have h1 : (N : ℕ∞) = Metric.coveringNumber r₀nn P.support := by
      rw [← hCencard, ← Set.encard_coe_eq_coe_finsetCard, hCfin.coe_toFinset]
    rwa [show N = (Metric.coveringNumber r₀nn P.support).toNat by rw [← h1, ENat.toNat_natCast]]
  let e : Fin N ≃ F_C := F_C.equivFin.symm; let center : Fin N → _ := fun m ↦ (e m).1
  have hsupp_cover : P.support ⊆ ⋃ m : Fin N, Metric.closedBall (center m) r₀ := fun x hx ↦ by
    obtain ⟨c₀, hc₀, hdist⟩ := by simpa only [mem_iUnion, exists_prop] using
      Metric.isCover_iff_subset_iUnion_closedBall.mp hCcover hx
    refine mem_iUnion.mpr ⟨e.symm ⟨c₀, hCfin.mem_toFinset.mpr hc₀⟩, ?_⟩
    rwa [show center (e.symm ⟨c₀, hCfin.mem_toFinset.mpr hc₀⟩) = c₀ from
      congrArg Subtype.val (e.apply_symm_apply _), ← Real.coe_toNNReal r₀ hr₀_pos.le]
  let S : Fin N → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ P.support ∩
    (Metric.closedBall (center m) r₀ \ ⋃ (i : Fin N) (_ : i < m), Metric.closedBall (center i) r₀)
  refine ⟨N, center, S, Finset.card_pos.mpr ⟨hCne.some, hCfin.mem_toFinset.mpr hCne.some_mem⟩,
    hk_bound, fun m ↦ isClosed_support.measurableSet.inter
      (Metric.isClosed_closedBall.measurableSet.diff (MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet)),
    subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦ ?_,
    fun m x' hx' ↦ by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx'.2.1⟩
  have hex : ∃ n : ℕ, ∃ hn : n < N, x ∈ Metric.closedBall (center ⟨n, hn⟩) r₀ := by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hsupp_cover hx); exact ⟨m.1, m.2, hm⟩
  let m₀ : Fin N := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  refine mem_iUnion.mpr ⟨m₀, hx, (Nat.find_spec hex).2, fun hx_prev ↦ ?_⟩
  obtain ⟨i, him, hxi⟩ := by simpa only [mem_iUnion, exists_prop] using hx_prev
  exact Nat.find_min hex (show i.1 < m₀.1 from him) ⟨i.2, hxi⟩

private lemma one_le_k_of_isLowDimPrior {d : ℕ} {lamMin lamMax k R : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsLowDimPrior lamMin lamMax k R P) :
    1 ≤ k := by
  obtain ⟨hProb, _, hne, hk⟩ := (isLowDimPrior_def lamMin lamMax k R P).mp hP
  have hpos : 0 < Metric.coveringNumber (Real.toNNReal (lowDimResolution d lamMin lamMax))
      P.support := Metric.coveringNumber_pos_iff.mpr (Measure.nonempty_support hProb.ne_zero)
  have h1 : 1 ≤ (Metric.coveringNumber (Real.toNNReal (lowDimResolution d lamMin lamMax))
      P.support).toNat := by
    by_contra h0; push Not at h0
    exact hpos.ne' (by rw [← ENat.natCast_toNat hne, Nat.lt_one_iff.mp h0]; rfl)
  linarith only [hk, Real.log_nonneg (Nat.one_le_cast.mpr h1)]

private lemma posteriorQuadError_le_of_partition_ge {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam) (Y : EuclideanSpace ℝ (Fin d)) {T₀ : ℝ}
    (hZ : Real.exp (-(lam / 2) * T₀) ≤ posteriorPartition P lam Y) :
    posteriorQuadError P lam Y ≤ T₀ + 2 / lam := by
  have _ := isProbabilityMeasure_posteriorLaw P hlam.le Y
  have hZ_pos := posteriorPartition_pos P hlam.le Y
  have hZ_inv_le : (posteriorPartition P lam Y)⁻¹ ≤ Real.exp ((lam / 2) * T₀) :=
    (show (lam / 2) * T₀ = -(-(lam / 2) * T₀) by ring) ▸
      Real.exp_neg _ ▸ inv_anti₀ (Real.exp_pos _) hZ
  have hq_int1 := integrable_norm_sub_pow_posteriorLaw P hlam 2 Y
  have hmax_int : Integrable (fun x' ↦ max 0 (‖x' - Y‖ ^ 2 - T₀)) (posteriorLaw P lam Y) := by
    simpa only [Pi.sup_def, Pi.sub_apply] using (integrable_const (0 : ℝ)).sup
      (hq_int1.sub (integrable_const T₀))
  have htail_pt : ∀ x', (posteriorPartition P lam Y)⁻¹ * posteriorKernel lam Y x' *
      max 0 (‖x' - Y‖ ^ 2 - T₀) ≤ 2 / lam := fun x' ↦ by
    rcases le_or_gt (‖x' - Y‖ ^ 2) T₀ with hxle | hxgt
    · rw [max_eq_left (sub_nonpos.mpr hxle), mul_zero]; positivity
    · set u : ℝ := ‖x' - Y‖ ^ 2 - T₀; have hu_pos : 0 < u := sub_pos.mpr hxgt
      rw [max_eq_right hu_pos.le, posteriorKernel_apply,
        show ‖x' - Y‖ ^ 2 = T₀ + u by dsimp [u]; ring]
      calc (posteriorPartition P lam Y)⁻¹ * Real.exp (-(lam / 2) * (T₀ + u)) * u
          ≤ Real.exp ((lam / 2) * T₀) * Real.exp (-(lam / 2) * (T₀ + u)) * u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ_inv_le (Real.exp_pos _).le)
              hu_pos.le
        _ = (2 / lam) * (((lam / 2) * u) * Real.exp (-((lam / 2) * u))) := by
            rw [← Real.exp_add, show (lam / 2) * T₀ + -(lam / 2) * (T₀ + u) =
              -((lam / 2) * u) by ring]; field_simp [hlam.ne']
        _ ≤ 2 / lam := (mul_le_mul_of_nonneg_left (mul_exp_neg_le_one _) (by positivity)).trans_eq
            (mul_one _)
  have htail_le : ∫ x', max 0 (‖x' - Y‖ ^ 2 - T₀) ∂(posteriorLaw P lam Y) ≤ 2 / lam := by
    have h_int_p : Integrable (fun x' ↦
        (posteriorPartition P lam Y)⁻¹ * posteriorKernel lam Y x' *
          max 0 (‖x' - Y‖ ^ 2 - T₀)) P := Integrable.of_bound
      (by simp_rw [funext (posteriorKernel_apply lam Y)]; exact (by fun_prop : Continuous fun x' :
        EuclideanSpace ℝ (Fin d) ↦ (posteriorPartition P lam Y)⁻¹ *
          Real.exp (-(lam / 2) * ‖x' - Y‖ ^ 2) * max 0 (‖x' - Y‖ ^ 2 - T₀)).aestronglyMeasurable)
      (2 / lam) (.of_forall fun x' ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hZ_pos.le)
          (by rw [posteriorKernel_apply]; exact (Real.exp_pos _).le)) (le_max_left _ _))]
        exact htail_pt x')
    rw [integral_posteriorLaw P hlam.le Y (fun x' ↦ max 0 (‖x' - Y‖ ^ 2 - T₀)), smul_eq_mul,
      ← integral_const_mul, show (fun x' ↦ (posteriorPartition P lam Y)⁻¹ *
        (posteriorKernel lam Y x' • max 0 (‖x' - Y‖ ^ 2 - T₀))) = fun x' ↦
          (posteriorPartition P lam Y)⁻¹ * posteriorKernel lam Y x' * max 0 (‖x' - Y‖ ^ 2 - T₀)
        from funext fun x' ↦ by simp only [smul_eq_mul]; ring]
    exact (integral_mono h_int_p (integrable_const _) htail_pt).trans_eq (by simp)
  calc posteriorQuadError P lam Y
      = ∫ x', ‖x' - Y‖ ^ 2 ∂(posteriorLaw P lam Y) := posteriorQuadError_def P lam Y
    _ ≤ ∫ x', (T₀ + max 0 (‖x' - Y‖ ^ 2 - T₀)) ∂(posteriorLaw P lam Y) :=
        integral_mono hq_int1 ((integrable_const T₀).add hmax_int) fun x' ↦
          le_add_of_sub_left_le (le_max_right _ _)
    _ = T₀ + ∫ x', max 0 (‖x' - Y‖ ^ 2 - T₀) ∂(posteriorLaw P lam Y) := by
        rw [integral_add (integrable_const _) hmax_int, integral_const, probReal_univ, one_smul]
    _ ≤ T₀ + 2 / lam := add_le_add le_rfl htail_le


private lemma posteriorQuadError_bounds_of_good_pair {d : ℕ} (hd : 1 ≤ d)
    {lamMin lamMax k : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {lamStar lam δ : ℝ} (hStar : lamStar ∈ precisionSet lamMin lamMax)
    (hlam : lam ∈ precisionSet lamMin lamMax) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4)
    {N : ℕ} (hN : 1 ≤ N) (hk : 1 + Real.log (N : ℝ) ≤ k)
    (center : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Fin N → Set (EuclideanSpace ℝ (Fin d))) (hS_meas : ∀ m, MeasurableSet (S m))
    (hS_union : (⋃ m, S m) = P.support)
    (hS_rad : ∀ m, ∀ x' ∈ S m, ‖x' - center m‖ ≤ lowDimResolution d lamMin lamMax)
    {x z : EuclideanSpace ℝ (Fin d)} {jStar : Fin N}
    (hx_mem : x ∈ S jStar) (hx_mass : δ / (4 * (N : ℝ)) ≤ P.real (S jStar))
    (hz_norm : ‖z‖ ≤ Real.sqrt (d : ℝ) + Real.sqrt (6 * Real.log (1 / δ)))
    (hz_sq : |‖z‖ ^ 2 - (d : ℝ)| ≤
      6 * Real.sqrt ((d : ℝ) * Real.log (1 / δ)) + 6 * Real.log (1 / δ))
    (hz_inner : ∀ m : Fin N,
      ⟪center m - x, z⟫ ≤ ‖center m - x‖ * Real.sqrt (2 * Real.log (4 * (N : ℝ) / δ))) :
    |posteriorQuadError P lam (x + Real.sqrt lamStar⁻¹ • z) - (d : ℝ) / lamStar| ≤
      (26 / lamMin) * (Real.sqrt ((d : ℝ) * Real.log (1 / δ)) + k + Real.log (1 / δ)) := by
  set Y : EuclideanSpace ℝ (Fin d) := x + Real.sqrt lamStar⁻¹ • z
  have hStar_mem := mem_precisionSet_iff.mp hStar; have hlam_mem := mem_precisionSet_iff.mp hlam
  have hStar_pos : 0 < lamStar := hmin.trans_le hStar_mem.1
  have hlam_pos : 0 < lam := hmin.trans_le hlam_mem.1
  have hmax_pos : 0 < lamMax := hmin.trans_le hle
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hd_real : (1 : ℝ) ≤ d := by norm_cast
  have hN_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hk_ge : 1 ≤ k := by linarith only [hk, Real.log_nonneg hN_ge]
  have h4 : (4 : ℝ) < 1 / δ := (lt_div_iff₀ hδ₀).mpr (by linarith only [hδ₁])
  have hL1 : 1 ≤ Real.log (1 / δ) := one_le_log_inv_of_lt_quarter hδ₀ hδ₁
  set L : ℝ := Real.log (1 / δ); set r₀ : ℝ := lowDimResolution d lamMin lamMax
  set t : ℝ := Real.sqrt (2 * Real.log (4 * (N : ℝ) / δ))
  have hr₀_nonneg : 0 ≤ r₀ := by dsimp only [r₀]; rw [lowDimResolution_apply]; positivity
  have hlog4N_le : Real.log (4 * (N : ℝ) / δ) ≤ k + 2 * L := by
    rw [show (4 * (N : ℝ) / δ : ℝ) = 4 * (N : ℝ) * (1 / δ) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith only [hk, Real.log_le_log (by norm_num) h4.le]
  have hlog4N_nonneg : 0 ≤ Real.log (4 * (N : ℝ) / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ₀]; linarith only [hδ₀, hδ₁, hN_ge])
  have ht_sq_le : t ^ 2 ≤ 2 * k + 4 * L := by
    rw [show t ^ 2 = 2 * Real.log (4 * (N : ℝ) / δ) from Real.sq_sqrt (by positivity)]
    linarith only [hlog4N_le]
  have hr₀_sq_le : r₀ ^ 2 ≤ lamMin⁻¹ := by
    dsimp only [r₀]; rw [lowDimResolution_apply, div_pow, mul_pow, Real.sq_sqrt hmin.le,
      Real.sq_sqrt hd_pos.le]
    refine (div_le_div_of_nonneg_left hmin.le (pow_pos hmin 2) ?_).trans_eq
      (by rw [sq, div_mul_cancel_left₀ hmin.ne'])
    exact (pow_le_pow_left₀ hmin.le hle 2).trans (le_mul_of_one_le_right (sq_nonneg _) hd_real)
  have hr₀_z_le : r₀ * Real.sqrt lamStar⁻¹ * ‖z‖ ≤ (4 * L) / lamMin := by
    have hr₀_lam : r₀ * Real.sqrt lamStar⁻¹ ≤ 1 / (lamMin * Real.sqrt (d : ℝ)) := by
      dsimp only [r₀]; rw [lowDimResolution_apply, Real.sqrt_inv]
      calc Real.sqrt lamMin / (lamMax * Real.sqrt (d : ℝ)) * (Real.sqrt lamStar)⁻¹
          = (Real.sqrt lamMin / Real.sqrt lamStar) * (lamMax * Real.sqrt (d : ℝ))⁻¹ := by ring
        _ ≤ 1 * (lamMin * Real.sqrt (d : ℝ))⁻¹ := mul_le_mul
            ((div_le_one (Real.sqrt_pos.mpr hStar_pos)).mpr (Real.sqrt_le_sqrt hStar_mem.1))
            (inv_anti₀ (mul_pos hmin (Real.sqrt_pos.mpr hd_pos))
              (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))) (by positivity) zero_le_one
        _ = 1 / (lamMin * Real.sqrt (d : ℝ)) := by ring
    have hz_lin : ‖z‖ ≤ Real.sqrt (d : ℝ) + 3 * L :=
      hz_norm.trans (add_le_add le_rfl (Real.sqrt_le_iff.mpr
        ⟨by positivity, by nlinarith only [hL1]⟩))
    have hdiv : 3 * L / Real.sqrt (d : ℝ) ≤ 3 * L :=
      div_le_self (by positivity) (by simpa using Real.sqrt_le_sqrt hd_real)
    refine (mul_le_mul hr₀_lam hz_lin (norm_nonneg _) (by positivity)).trans ?_
    rw [show 1 / (lamMin * Real.sqrt (d : ℝ)) * (Real.sqrt (d : ℝ) + 3 * L) =
        (1 + 3 * L / Real.sqrt (d : ℝ)) / lamMin by
      field_simp [hmin.ne', (Real.sqrt_pos.mpr hd_pos).ne']]
    exact div_le_div_of_nonneg_right (by linarith only [hdiv, hL1]) hmin.le
  have hlamStar_inv_le : lamStar⁻¹ ≤ lamMin⁻¹ := inv_anti₀ hmin hStar_mem.1
  have hz_energy_err : |lamStar⁻¹ * ‖z‖ ^ 2 - (d : ℝ) / lamStar| ≤
      (6 / lamMin) * (Real.sqrt ((d : ℝ) * L) + L) := by
    rw [show lamStar⁻¹ * ‖z‖ ^ 2 - (d : ℝ) / lamStar = lamStar⁻¹ * (‖z‖ ^ 2 - (d : ℝ)) by ring,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hStar_pos.le)]
    exact (mul_le_mul hlamStar_inv_le hz_sq (abs_nonneg _) (inv_nonneg.mpr hmin.le)).trans_eq
      (by ring)
  set B : ℝ := (26 / lamMin) * (Real.sqrt ((d : ℝ) * L) + k + L)
  have hB_cmp : ∀ {a b c : ℝ}, a ≤ 26 → b ≤ 26 → c ≤ 26 →
      (a * Real.sqrt ((d : ℝ) * L) + b * k + c * L) / lamMin ≤ B := fun ha hb hc ↦ by
    rw [show B = (26 * Real.sqrt ((d : ℝ) * L) + 26 * k + 26 * L) / lamMin by
      dsimp only [B]; ring]
    exact div_le_div_of_nonneg_right
      (by nlinarith only [Real.sqrt_nonneg ((d : ℝ) * L), hk_ge, hL1, ha, hb, hc]) hmin.le
  have h_pt_lower : ∀ m : Fin N, ∀ x' ∈ S m, (d : ℝ) / lamStar - B ≤ ‖x' - Y‖ ^ 2 := by
    intro m x' hx'
    have hstep1 : ‖center m - Y‖ ^ 2 - 2 * r₀ * ‖center m - Y‖ ≤ ‖x' - Y‖ ^ 2 := by
      have habs := (abs_real_inner_le_norm (center m - Y) (x' - center m)).trans
        (mul_le_mul_of_nonneg_left (hS_rad m x' hx') (norm_nonneg _))
      rw [show x' - Y = (center m - Y) + (x' - center m) by abel, norm_add_sq_real]
      linarith only [(abs_le.mp habs).1, sq_nonneg ‖x' - center m‖]
    have hcY_eq : center m - Y = (center m - x) - Real.sqrt lamStar⁻¹ • z := by
      dsimp only [Y]; abel
    have hcY_sq : ‖center m - Y‖ ^ 2 = ‖center m - x‖ ^ 2 -
        2 * Real.sqrt lamStar⁻¹ * ⟪center m - x, z⟫ + lamStar⁻¹ * ‖z‖ ^ 2 := by
      rw [hcY_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, Real.sq_sqrt (inv_pos.mpr hStar_pos).le]; ring
    have hcY_norm : ‖center m - Y‖ ≤ ‖center m - x‖ + Real.sqrt lamStar⁻¹ * ‖z‖ := by
      rw [hcY_eq]; exact (norm_sub_le _ _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    have him : 2 * Real.sqrt lamStar⁻¹ * ⟪center m - x, z⟫ ≤
        2⁻¹ * ‖center m - x‖ ^ 2 + 2 * lamStar⁻¹ * t ^ 2 := by
      have hm1 : 2 * Real.sqrt lamStar⁻¹ * ⟪center m - x, z⟫ ≤
          2 * ‖center m - x‖ * (Real.sqrt lamStar⁻¹ * t) := by
        linarith only [mul_le_mul_of_nonneg_left (hz_inner m)
          (by positivity : 0 ≤ 2 * Real.sqrt lamStar⁻¹)]
      nlinarith only [hm1, sq_nonneg (‖center m - x‖ - 2 * (Real.sqrt lamStar⁻¹ * t)),
        show (Real.sqrt lamStar⁻¹ * t) ^ 2 = lamStar⁻¹ * t ^ 2 by
          rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hStar_pos).le]]
    have h2rY : 2 * r₀ * ‖center m - Y‖ ≤
        2⁻¹ * ‖center m - x‖ ^ 2 + 2 * r₀ ^ 2 + 2 * r₀ * Real.sqrt lamStar⁻¹ * ‖z‖ := by
      have h_sq : 2 * r₀ * ‖center m - x‖ ≤ 2⁻¹ * ‖center m - x‖ ^ 2 + 2 * r₀ ^ 2 := by
        nlinarith only [sq_nonneg (‖center m - x‖ - 2 * r₀)]
      linarith only [mul_le_mul_of_nonneg_left hcY_norm (by positivity : 0 ≤ 2 * r₀), h_sq]
    have ht_term : 2 * lamStar⁻¹ * t ^ 2 ≤ (4 * k + 8 * L) / lamMin := by
      linarith only [mul_le_mul (mul_le_mul_of_nonneg_left hlamStar_inv_le zero_le_two) ht_sq_le
        (sq_nonneg _) (by positivity),
        show 2 * lamMin⁻¹ * (2 * k + 4 * L) = (4 * k + 8 * L) / lamMin by ring]
    have hr_term : 2 * r₀ ^ 2 ≤ (2 * k) / lamMin := ((mul_le_mul_of_nonneg_left hr₀_sq_le
      zero_le_two).trans (le_mul_of_one_le_right (by positivity) hk_ge)).trans_eq (by ring)
    have h2r0_z : 2 * r₀ * Real.sqrt lamStar⁻¹ * ‖z‖ ≤ (8 * L) / lamMin :=
      (show 2 * r₀ * Real.sqrt lamStar⁻¹ * ‖z‖ = 2 * (r₀ * Real.sqrt lamStar⁻¹ * ‖z‖) by
        ring).symm ▸ (mul_le_mul_of_nonneg_left hr₀_z_le zero_le_two).trans_eq (by ring)
    have hsum : (6 / lamMin) * (Real.sqrt ((d : ℝ) * L) + L) + (4 * k + 8 * L) / lamMin +
        (2 * k) / lamMin + (8 * L) / lamMin ≤ B :=
      (hB_cmp (a := 6) (b := 6) (c := 22) (by norm_num) (by norm_num) (by norm_num)).trans_eq'
        (by ring)
    linarith only [hstep1, hcY_sq, him, h2rY, (abs_le.mp hz_energy_err).1, ht_term, hr_term,
      h2r0_z, hsum]
  have h_post_lower : (d : ℝ) / lamStar - B ≤ posteriorQuadError P lam Y := by
    have _ := isProbabilityMeasure_posteriorLaw P hlam_pos.le Y
    have hsupp_ae : ∀ᵐ x' ∂(posteriorLaw P lam Y), x' ∈ P.support := ae_iff.mpr
      ((by rw [posteriorLaw_def]; exact withDensity_absolutelyContinuous _ _ :
        posteriorLaw P lam Y ≪ P) Measure.measure_compl_support)
    rw [posteriorQuadError_def, ← show ∫ _ : EuclideanSpace ℝ (Fin d), ((d : ℝ) / lamStar - B)
        ∂(posteriorLaw P lam Y) = (d : ℝ) / lamStar - B by
      rw [integral_const, probReal_univ, one_smul]]
    refine integral_mono_ae (integrable_const _)
      (integrable_norm_sub_pow_posteriorLaw P hlam_pos 2 Y)
      (hsupp_ae.mono fun x' hx' ↦ ?_)
    rw [← hS_union, mem_iUnion] at hx'; exact h_pt_lower _ _ hx'.choose_spec
  have hxY_norm : ‖x - Y‖ = Real.sqrt lamStar⁻¹ * ‖z‖ := by
    rw [show x - Y = -(Real.sqrt lamStar⁻¹ • z) by dsimp only [Y]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hxY_sq : ‖x - Y‖ ^ 2 = lamStar⁻¹ * ‖z‖ ^ 2 := by
    rw [hxY_norm, mul_pow, Real.sq_sqrt (inv_pos.mpr hStar_pos).le]
  set M₀ : ℝ := ‖x - Y‖ ^ 2 + 4 * r₀ * ‖x - Y‖ + 4 * r₀ ^ 2
  set T₀ : ℝ := M₀ + (2 / lam) * Real.log (4 * (N : ℝ) / δ)
  have hpart_T₀ : Real.exp (-(lam / 2) * T₀) ≤ posteriorPartition P lam Y := by
    have hker_int : Integrable (posteriorKernel lam Y) P :=
      Integrable.of_bound (by simp_rw [funext (posteriorKernel_apply lam Y)]; exact (by fun_prop :
        Continuous fun x' : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-(lam / 2) * ‖x' - Y‖ ^ 2)).aestronglyMeasurable) 1 (.of_forall fun x' ↦ by
        rw [Real.norm_of_nonneg (by rw [posteriorKernel_apply]; positivity),
          posteriorKernel_apply, Real.exp_le_one_iff]
        nlinarith only [sq_nonneg ‖x' - Y‖, hlam_pos])
    have hker_pt : ∀ x' ∈ S jStar, Real.exp (-(lam / 2) * M₀) ≤ posteriorKernel lam Y x' := by
      intro x' hx'
      have hdx : ‖x' - x‖ ≤ 2 * r₀ := by
        rw [show x' - x = (x' - center jStar) - (x - center jStar) by abel]
        exact (norm_sub_le _ _).trans
          (by linarith only [hS_rad jStar x' hx', hS_rad jStar x hx_mem])
      have hdY : ‖x' - Y‖ ≤ ‖x - Y‖ + 2 * r₀ := by
        rw [show x' - Y = (x' - x) + (x - Y) by abel]
        exact (norm_add_le _ _).trans (by linarith only [hdx])
      have hsqM : ‖x' - Y‖ ^ 2 ≤ M₀ := by
        dsimp only [M₀]; linarith only [pow_le_pow_left₀ (norm_nonneg _) hdY 2]
      rw [posteriorKernel_apply]; exact Real.exp_le_exp.mpr (by nlinarith only [hsqM, hlam_pos])
    rw [show -(lam / 2) * T₀ = -(lam / 2) * M₀ - Real.log (4 * (N : ℝ) / δ) by
        dsimp only [T₀]; field_simp [hlam_pos.ne']; ring,
      Real.exp_sub, Real.exp_log (by positivity), div_eq_inv_mul, inv_div]
    refine (mul_le_mul_of_nonneg_right hx_mass (Real.exp_pos _).le).trans ?_
    rw [← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on integrableOn_const hker_int.integrableOn (hS_meas jStar)
      hker_pt).trans ?_
    rw [posteriorPartition_def]; simp_rw [← posteriorKernel_apply]
    exact setIntegral_le_integral hker_int (.of_forall fun x' ↦ by
      rw [posteriorKernel_apply]; exact (Real.exp_pos _).le)
  have h1_lam : 2 / lam ≤ 2 / lamMin := div_le_div_of_nonneg_left zero_le_two hmin hlam_mem.1
  have h4r0 : 4 * r₀ ^ 2 ≤ (4 * k) / lamMin := ((mul_le_mul_of_nonneg_left hr₀_sq_le
    (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hk_ge)).trans_eq (by ring)
  have hlog_term : (2 / lam) * Real.log (4 * (N : ℝ) / δ) ≤ (2 * k + 4 * L) / lamMin :=
    (mul_le_mul h1_lam hlog4N_le hlog4N_nonneg (by positivity)).trans_eq (by ring)
  have h2lam : 2 / lam ≤ (2 * k) / lamMin :=
    h1_lam.trans ((le_mul_of_one_le_right (by positivity) hk_ge).trans_eq (by ring))
  have hsum_err : (6 / lamMin) * (Real.sqrt ((d : ℝ) * L) + L) + (16 * L) / lamMin +
      (4 * k) / lamMin + (2 * k + 4 * L) / lamMin + (2 * k) / lamMin ≤ B :=
    (hB_cmp (a := 6) (b := 8) (c := 26) (by norm_num) (by norm_num) le_rfl).trans_eq' (by ring)
  have hz_hi : ‖x - Y‖ ^ 2 ≤
      (d : ℝ) / lamStar + (6 / lamMin) * (Real.sqrt ((d : ℝ) * L) + L) := by
    rw [hxY_sq]; linarith only [(abs_le.mp hz_energy_err).2]
  have h4r₀_z : 4 * r₀ * ‖x - Y‖ ≤ (16 * L) / lamMin := by
    rw [hxY_norm]
    exact (show 4 * r₀ * (Real.sqrt lamStar⁻¹ * ‖z‖) = 4 * (r₀ * Real.sqrt lamStar⁻¹ * ‖z‖) by
      ring).symm ▸ (mul_le_mul_of_nonneg_left hr₀_z_le (by norm_num)).trans_eq (by ring)
  exact abs_le.mpr ⟨by linarith only [h_post_lower], by
    have hT₀ := posteriorQuadError_le_of_partition_ge P hlam_pos Y hpart_T₀
    dsimp only [T₀, M₀] at hT₀
    linarith only [hT₀, hz_hi, h4r₀_z, h4r0, hlog_term, h2lam, hsum_err]⟩

/-- **Uniform posterior-energy concentration**:
for any $P \in \mathcal{P}_{\mathrm{LD}}(k, R)$, $\lambda^\star \in \Lambda$, and
$\eta \in (0, 1/2)$, with probability at least $1 - \eta$ under $Y \sim P_{\lambda^\star}$,
$|D_\lambda(Y) - d/\lambda^\star| \le B_\eta$ uniformly over $\lambda \in \Lambda$. -/
theorem ld_posterior_energy_concentration :
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsLowDimPrior lamMin lamMax k R P →
      ∀ {lamStar : ℝ}, lamStar ∈ precisionSet lamMin lamMax →
      ∀ {η : ℝ}, 0 < η → η < 1 / 2 →
      (obsLaw P lamStar).real {y |
        ∃ lam ∈ precisionSet lamMin lamMax,
          (C / lamMin) *
            (Real.sqrt ((d : ℝ) * Real.log (2 / η)) + k + Real.log (2 / η)) <
            |posteriorQuadError P lam y - (d : ℝ) / lamStar|} ≤ η := by
  classical
  refine ⟨26, by norm_num, fun {d} hd {lamMin lamMax k R} hmin hle {P} hP {lamStar} hStar {η}
    hη₀ hη₁ ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d); let γ := ProbabilityTheory.stdGaussian E
  have hProb : IsProbabilityMeasure P := ((isLowDimPrior_def lamMin lamMax k R P).mp hP).1
  obtain ⟨N, center, S, hN, hk, hS_meas, hS_union, hS_rad⟩ :=
    exists_partition_of_isLowDimPrior hd hmin hle hP
  set δ : ℝ := η / 2; have hδ₀ : 0 < δ := half_pos hη₀
  have hδ₁ : δ < 1 / 4 := by dsimp only [δ]; linarith only [hη₁]
  have hinv_eq : 1 / δ = 2 / η := by dsimp only [δ]; ring
  set B : ℝ := (26 / lamMin) * (Real.sqrt ((d : ℝ) * Real.log (2 / η)) + k + Real.log (2 / η))
  have hStar_pos : 0 < lamStar := hmin.trans_le (mem_precisionSet_iff.mp hStar).1
  let I_thin : Finset (Fin N) := Finset.univ.filter (fun m ↦ P.real (S m) < δ / (4 * (N : ℝ)))
  let E_thin : Set E := P.supportᶜ ∪ ⋃ m ∈ I_thin, S m
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hE_thin_prob : P.real E_thin ≤ δ / 4 := by
    have hcompl0 : P.real P.supportᶜ = 0 := by
      rw [measureReal_def, Measure.measure_compl_support, ENNReal.toReal_zero]
    have hsum_le : ∑ m ∈ I_thin, P.real (S m) ≤ δ / 4 :=
      (Finset.sum_le_sum fun m hm ↦ (Finset.mem_filter.mp hm).2.le).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)))
          (by positivity)).trans_eq (by field_simp [hN0]))
    exact (measureReal_union_le _ _).trans (by
      linarith only [hcompl0, measureReal_biUnion_finset_le (μ := P) I_thin S, hsum_le])
  set ε₁ : ℝ := Real.sqrt (2 * Real.log (8 / δ)); set μ_norm : ℝ := ∫ w : E, ‖w‖ ∂γ
  let E_norm : Set E := {z | ε₁ ≤ |‖z‖ - μ_norm|}
  obtain ⟨hE_norm_prob, hz_good_imp⟩ := stdGaussian_norm_concentration hd hδ₀ hδ₁
  set t : ℝ := Real.sqrt (2 * Real.log (4 * (N : ℝ) / δ))
  let E_inner : Fin N → Set (E × E) := fun m ↦ {p | ‖center m - p.1‖ * t < ⟪center m - p.1, p.2⟫}
  have hE_inner_meas : ∀ m : Fin N, MeasurableSet (E_inner m) := fun m ↦
    measurableSet_lt (by fun_prop : Continuous fun p : E × E ↦ ‖center m - p.1‖ * t).measurable
      (by fun_prop : Continuous fun p : E × E ↦ ⟪center m - p.1, p.2⟫).measurable
  have hE_inner_prob : ∀ m : Fin N, (P.prod γ).real (E_inner m) ≤ δ / (4 * (N : ℝ)) := fun m ↦ by
    have hslice : ∀ x : E, γ (Prod.mk x ⁻¹' E_inner m) ≤ ENNReal.ofReal (δ / (4 * (N : ℝ))) := by
      intro x; by_cases h0 : center m - x = 0
      · rw [show Prod.mk x ⁻¹' E_inner m = ∅ by ext z; simp [E_inner, h0], measure_empty]
        exact bot_le
      · have hnorm_pos : 0 < ‖center m - x‖ := norm_pos_iff.mpr h0
        have hsub : Prod.mk x ⁻¹' E_inner m ⊆
            {z | ‖center m - x‖ * t ≤ ⟪center m - x, z⟫ - ∫ w : E, ⟪center m - x, w⟫ ∂γ} := by
          intro z hz; rw [mem_ofPred_eq, show ∫ w : E, ⟪center m - x, w⟫ ∂γ = 0 by
            simpa only [innerSL_apply_apply] using
              ProbabilityTheory.integral_strongDual_stdGaussian (innerSL ℝ (center m - x)),
            sub_zero]; exact (mem_ofPred_eq.mp hz).le
        have hlip : LipschitzWith ‖center m - x‖₊ (fun z : E ↦ ⟪center m - x, z⟫) :=
          LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
            rw [Real.dist_eq, ← inner_sub_right]
            exact (abs_real_inner_le_norm _ _).trans_eq (by rw [coe_nnNorm, dist_eq_norm])
        have hlog_pos : 0 ≤ Real.log (4 * (N : ℝ) / δ) := Real.log_nonneg (by
          rw [one_le_div hδ₀]; linarith only [hδ₀, hδ₁, (Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ N)])
        have hexp_eq : Real.exp (-(‖center m - x‖ * t) ^ 2 / (2 * (‖center m - x‖₊ : ℝ) ^ 2)) =
            δ / (4 * (N : ℝ)) := by
          rw [coe_nnNorm, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hlog_pos),
            show -(‖center m - x‖ ^ 2 * (2 * Real.log (4 * (N : ℝ) / δ))) /
                (2 * ‖center m - x‖ ^ 2) = -Real.log (4 * (N : ℝ) / δ) by
              field_simp [hnorm_pos.ne'], Real.exp_neg, Real.exp_log (by positivity), inv_div]
        rw [← ofReal_measureReal (s := Prod.mk x ⁻¹' E_inner m)]
        exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans
          ((ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
            hlip (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).trans_eq hexp_eq))
    rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / (4 * (N : ℝ))),
      Measure.prod_apply (hE_inner_meas m)]
    exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
      ((lintegral_mono hslice).trans_eq (by simp [hProb.measure_univ]))
  let E_bad_prod : Set (E × E) := (E_thin ×ˢ univ) ∪ (univ ×ˢ E_norm) ∪ (⋃ m : Fin N, E_inner m)
  have hE_bad_prod_prob : (P.prod γ).real E_bad_prod ≤ η := by
    have h1 : (P.prod γ).real (E_thin ×ˢ univ) ≤ δ / 4 := by
      rwa [measureReal_def, Measure.prod_prod, measure_univ, mul_one]
    have h2 : (P.prod γ).real (univ ×ˢ E_norm) ≤ δ / 4 := by
      rwa [measureReal_def, Measure.prod_prod, hProb.measure_univ, one_mul]
    have h3 : (P.prod γ).real (⋃ m : Fin N, E_inner m) ≤ δ / 4 :=
      (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun m _ ↦ hE_inner_prob m).trans
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN0]; rfl))
    linarith only [measureReal_union_le (μ := P.prod γ) (E_thin ×ˢ univ) (univ ×ˢ E_norm),
      measureReal_union_le (μ := P.prod γ) ((E_thin ×ˢ univ) ∪ (univ ×ˢ E_norm))
        (⋃ m : Fin N, E_inner m), h1, h2, h3, hη₀, show δ = η / 2 from rfl]
  let A_bad : Set E := {y | ∃ lam ∈ precisionSet lamMin lamMax,
    B < |posteriorQuadError P lam y - (d : ℝ) / lamStar|}
  let φ : E × E → E := fun p ↦ p.1 + Real.sqrt lamStar⁻¹ • p.2
  have hpre_sub : φ ⁻¹' A_bad ⊆ E_bad_prod := by
    intro ⟨x, z⟩ hp; by_contra hnot
    have hx_not : x ∉ E_thin := fun hx ↦ hnot (Or.inl (Or.inl ⟨hx, mem_univ _⟩))
    have hx_supp : x ∈ P.support := by by_contra hns; exact hx_not (Or.inl hns)
    rw [← hS_union, mem_iUnion] at hx_supp; obtain ⟨jStar, hjStar⟩ := hx_supp
    have hx_mass : δ / (4 * (N : ℝ)) ≤ P.real (S jStar) := by
      by_contra hlt
      exact hx_not (Or.inr (mem_iUnion₂.mpr ⟨jStar, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_le.mp hlt⟩, hjStar⟩))
    obtain ⟨hz1, hz2⟩ := hz_good_imp z
      (lt_of_not_ge fun h ↦ hnot (Or.inl (Or.inr ⟨mem_univ _, h⟩)))
    obtain ⟨lam, hlam, hgt⟩ := hp
    have hbd := posteriorQuadError_bounds_of_good_pair hd hmin hle hStar hlam hδ₀ hδ₁ hN hk
      center S hS_meas hS_union hS_rad hjStar hx_mass hz1 hz2
      (fun m ↦ not_lt.mp fun hm ↦ hnot (Or.inr (mem_iUnion.mpr ⟨m, hm⟩)))
    rw [hinv_eq] at hbd; exact hgt.not_ge hbd
  rw [obsLaw_eq_map_prod P hStar_pos]
  calc ((P.prod γ).map φ).real A_bad
      = (P.prod γ).real (φ ⁻¹' A_bad) := by
        rw [measureReal_def, Measure.map_apply (by fun_prop : Continuous φ).measurable
          (measurableSet_badSet_posteriorQuadError P hmin hle), measureReal_def]
    _ ≤ (P.prod γ).real E_bad_prod := measureReal_mono hpre_sub
    _ ≤ η := hE_bad_prod_prob

/-- **Uniform posterior-energy concentration** (`\label{lem:ld-posterior-energy}`,
high-probability complement form): for any $P \in \mathcal{P}_{\mathrm{LD}}(k, R)$,
$\lambda^\star \in \Lambda$, and $\eta \in (0, 1/2)$,
$\mathbb{P}_{\lambda^\star, P}(\sup_{\lambda \in \Lambda} |D_\lambda(Y) - d/\lambda^\star| \le
B_\eta) \ge 1 - \eta$. -/
theorem ld_posterior_energy_concentration_compl :
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsLowDimPrior lamMin lamMax k R P →
      ∀ {lamStar : ℝ}, lamStar ∈ precisionSet lamMin lamMax →
      ∀ {η : ℝ}, 0 < η → η < 1 / 2 →
      1 - η ≤ (obsLaw P lamStar).real {y |
        ∀ lam ∈ precisionSet lamMin lamMax,
          |posteriorQuadError P lam y - (d : ℝ) / lamStar| ≤
            (C / lamMin) *
              (Real.sqrt ((d : ℝ) * Real.log (2 / η)) + k + Real.log (2 / η))} := by
  obtain ⟨C, hC, hbad⟩ := ld_posterior_energy_concentration
  refine ⟨C, hC, fun {d} hd {lamMin lamMax k R} hmin hle {P} hP {lamStar} hStar {η} hη₀ hη₁ ↦ ?_⟩
  have _ : IsProbabilityMeasure P := ((isLowDimPrior_def lamMin lamMax k R P).mp hP).1
  set B : ℝ := (C / lamMin) * (Real.sqrt ((d : ℝ) * Real.log (2 / η)) + k + Real.log (2 / η))
  have hcompl_eq :
      {y | ∀ lam ∈ precisionSet lamMin lamMax,
        |posteriorQuadError P lam y - (d : ℝ) / lamStar| ≤ B} =
      {y | ∃ lam ∈ precisionSet lamMin lamMax,
        B < |posteriorQuadError P lam y - (d : ℝ) / lamStar|}ᶜ := by
    ext y; simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt]
  rw [hcompl_eq, measureReal_compl (measurableSet_badSet_posteriorQuadError P hmin hle),
    probReal_univ]
  linarith only [hbad hd hmin hle hP hStar hη₀ hη₁]

end PosteriorEnergyConcentration

/-! ### 2. MLE upper bound (`prop:ld-mle-upper`) -/

section MLEUpperBound

private lemma hasDerivAt_div_sub_log {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ x / a - 1 - Real.log (x / a)) (1 / a - 1 / u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x / a - 1) (1 / a) u := by
    simpa only [id_eq, one_div] using ((hasDerivAt_id u).div_const a).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (x / a)) (1 / u) u :=
    (by simpa only [id_eq] using ((hasDerivAt_id u).div_const a).log (div_pos hu ha).ne' :
      HasDerivAt (fun x : ℝ ↦ Real.log (x / a)) ((1 / a) / (u / a)) u).congr_deriv
      (by field_simp [hu.ne', ha.ne'])
  exact h1.sub h2

/-- Quadratic lower bound on the Gaussian reference excess likelihood: for
$0 < \lambda_{\min} \le \lambda_{\max}$ and $\lambda^\star, \lambda \in \Lambda$,
$\frac{d}{4 \lambda_{\max}^2} (\lambda - \lambda^\star)^2 \le \Psi_{\lambda^\star}(\lambda)$. -/
theorem gaussianExcessLikelihood_ge (d : ℕ) {lamMin lamMax lamStar lam : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (hStar : lamStar ∈ precisionSet lamMin lamMax)
    (hlam : lam ∈ precisionSet lamMin lamMax) :
    (d : ℝ) / (4 * lamMax ^ 2) * (lam - lamStar) ^ 2 ≤
      gaussianExcessLikelihood d lamStar lam := by
  have hStar_mem := mem_precisionSet_iff.mp hStar; have hlam_mem := mem_precisionSet_iff.mp hlam
  have hStar_pos : 0 < lamStar := hmin.trans_le hStar_mem.1
  have hmax_pos : 0 < lamMax := hmin.trans_le hle
  let g : ℝ → ℝ := fun u ↦
    u / lamStar - 1 - Real.log (u / lamStar) - (u - lamStar) ^ 2 / (2 * lamMax ^ 2)
  have hg_deriv : ∀ {u : ℝ}, 0 < u →
      HasDerivAt g ((u - lamStar) * (1 / (lamStar * u) - 1 / lamMax ^ 2)) u := fun {u} hu ↦ by
    have h3 : HasDerivAt (fun x : ℝ ↦ (x - lamStar) ^ 2 / (2 * lamMax ^ 2))
        ((u - lamStar) / lamMax ^ 2) u := by
      simpa only [id_eq, Pi.pow_apply] using
        ((((hasDerivAt_id u).sub_const lamStar).pow 2).div_const (2 * lamMax ^ 2)).congr_deriv
          (by norm_num; field_simp [hmax_pos.ne'])
    exact ((hasDerivAt_div_sub_log hStar_pos hu).sub h3).congr_deriv
      (by field_simp [hu.ne', hStar_pos.ne', hmax_pos.ne'])
  have hg_fac : ∀ {u : ℝ}, 0 < u → u ≤ lamMax → 0 ≤ 1 / (lamStar * u) - 1 / lamMax ^ 2 :=
    fun hu humax ↦ sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul hStar_mem.2 humax hu.le hmax_pos.le).trans_eq (sq lamMax).symm))
  have hg0 : g lamStar = 0 := by dsimp only [g]; rw [div_self hStar_pos.ne', Real.log_one]; ring
  have hg_nonneg : 0 ≤ g lam := by
    rcases le_total lam lamStar with hle_star | hge_star
    · rw [← hg0]
      exact (antitoneOn_of_deriv_nonpos (convex_Icc lamMin lamStar)
        (fun u hu ↦ (hg_deriv (hmin.trans_le hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hg_deriv (hmin.trans_le (interior_subset hu).1)).differentiableAt
          |>.differentiableWithinAt) fun u hu ↦ by
          rw [interior_Icc] at hu; rw [(hg_deriv (hmin.trans_le hu.1.le)).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2.le)
            (hg_fac (hmin.trans_le hu.1.le) (hu.2.le.trans hStar_mem.2)))
        ⟨hlam_mem.1, hle_star⟩ ⟨hStar_mem.1, le_rfl⟩ hle_star
    · rw [← hg0]
      exact (monotoneOn_of_deriv_nonneg (convex_Icc lamStar lamMax)
        (fun u hu ↦ (hg_deriv (hStar_pos.trans_le hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hg_deriv (hStar_pos.trans_le (interior_subset hu).1)).differentiableAt
          |>.differentiableWithinAt) fun u hu ↦ by
          rw [interior_Icc] at hu; rw [(hg_deriv (hStar_pos.trans_le hu.1.le)).deriv]
          exact mul_nonneg (sub_nonneg.mpr hu.1.le)
            (hg_fac (hStar_pos.trans_le hu.1.le) hu.2.le))
        ⟨le_rfl, hStar_mem.2⟩ ⟨hge_star, hlam_mem.2⟩ hge_star
  rw [gaussianExcessLikelihood_apply]
  exact (mul_le_mul_of_nonneg_left (show (lam - lamStar) ^ 2 / (2 * lamMax ^ 2) ≤
    lam / lamStar - 1 - Real.log (lam / lamStar) by dsimp only [g] at hg_nonneg; linarith)
    (by positivity : 0 ≤ (d : ℝ) / 2)).trans_eq' (by ring)

private lemma negLogLikelihood_sub_excess_eq_integral {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {lamMin lamMax lamStar lam : ℝ} (hmin : 0 < lamMin)
    (hStar : lamStar ∈ precisionSet lamMin lamMax) (hlam : lam ∈ precisionSet lamMin lamMax)
    (y : EuclideanSpace ℝ (Fin d)) :
    negLogLikelihood P lam y - negLogLikelihood P lamStar y -
        gaussianExcessLikelihood d lamStar lam =
      ∫ u in lamStar..lam, 2⁻¹ * (posteriorQuadError P u y - (d : ℝ) / lamStar) := by
  have hStar_mem := mem_precisionSet_iff.mp hStar; have hlam_mem := mem_precisionSet_iff.mp hlam
  have hStar_pos : 0 < lamStar := hmin.trans_le hStar_mem.1
  let f : ℝ → ℝ := fun u ↦ negLogLikelihood P u y - gaussianExcessLikelihood d lamStar u
  have hf_deriv : ∀ u ∈ uIcc lamStar lam,
      HasDerivAt f (2⁻¹ * (posteriorQuadError P u y - (d : ℝ) / lamStar)) u := fun u hu ↦ by
    have hu_pos : 0 < u :=
      hmin.trans_le (uIcc_subset_Icc (Set.mem_Icc.mpr hStar_mem) (Set.mem_Icc.mpr hlam_mem) hu).1
    have h2 : HasDerivAt (fun t ↦ gaussianExcessLikelihood d lamStar t)
        (((d : ℝ) / 2) * (1 / lamStar - 1 / u)) u := by
      simp_rw [funext (gaussianExcessLikelihood_apply d lamStar)]
      exact (hasDerivAt_div_sub_log hStar_pos hu_pos).const_mul ((d : ℝ) / 2)
    exact ((hasDerivAt_negLogLikelihood P hu_pos y).sub h2).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv
    (ContinuousOn.intervalIntegrable fun u hu ↦ (continuousAt_const.mul
      ((hasDerivAt_posteriorQuadError P (hmin.trans_le (uIcc_subset_Icc
        (Set.mem_Icc.mpr hStar_mem) (Set.mem_Icc.mpr hlam_mem) hu).1) y).continuousAt.sub
        continuousAt_const)).continuousWithinAt)
  have hpsi_star : gaussianExcessLikelihood d lamStar lamStar = 0 := by
    rw [gaussianExcessLikelihood_apply, div_self hStar_pos.ne', Real.log_one]; ring
  dsimp only [f] at hftc; rw [hpsi_star, sub_zero] at hftc; linarith

/-- High-probability localization for any constrained MLE
$\widehat{\lambda}_{\mathrm{MLE}, P}(Y) \in \arg\min_{\lambda \in \Lambda} \ell(\lambda \mid Y)$. -/
theorem ld_mle_prob_bound_of_isConstrainedMLE :
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsLowDimPrior lamMin lamMax k R P →
      ∀ {est : EuclideanSpace ℝ (Fin d) → ℝ}, IsConstrainedMLE P lamMin lamMax est →
      ∀ {lamStar : ℝ}, lamStar ∈ precisionSet lamMin lamMax →
      ∀ {η : ℝ}, 0 < η → η < 1 / 2 →
      (obsLaw P lamStar).real {y |
        (C * lamMax ^ 2 / lamMin) *
          (Real.sqrt (Real.log (2 / η) / (d : ℝ)) + (k + Real.log (2 / η)) / (d : ℝ)) <
          |est y - lamStar|} ≤ η := by
  obtain ⟨C₀, _, hconc⟩ := ld_posterior_energy_concentration
  refine ⟨2 * C₀, by positivity, fun {d} hd {lamMin lamMax k R} hmin hle {P} hP {est} hest
    {lamStar} hStar {η} hη₀ hη₁ ↦ ?_⟩
  have hProb : IsProbabilityMeasure P := ((isLowDimPrior_def lamMin lamMax k R P).mp hP).1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set B : ℝ := (C₀ / lamMin) * (Real.sqrt ((d : ℝ) * Real.log (2 / η)) + k + Real.log (2 / η))
  have hsub : {y | (2 * C₀ * lamMax ^ 2 / lamMin) * (Real.sqrt (Real.log (2 / η) / (d : ℝ)) +
      (k + Real.log (2 / η)) / (d : ℝ)) < |est y - lamStar|} ⊆
      {y | ∃ lam ∈ precisionSet lamMin lamMax,
        B < |posteriorQuadError P lam y - (d : ℝ) / lamStar|} := by
    intro y hy; by_contra hnot
    simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    let lamHat : ℝ := est y
    have hlamHat_mem :=
      ((isAdmissibleEstimator_def lamMin lamMax est).mp (isConstrainedMLE_iff.mp hest).1).2 y
    have hB_nonneg : 0 ≤ B := by
      have hlog : 0 ≤ Real.log (2 / η) :=
        Real.log_nonneg (by linarith only [(lt_div_iff₀ hη₀).mpr (by linarith : 4 * η < 2)])
      have hk0 : 0 ≤ k := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_k_of_isLowDimPrior hP)
      dsimp only [B]; positivity
    have hint_bd : |negLogLikelihood P lamHat y - negLogLikelihood P lamStar y -
        gaussianExcessLikelihood d lamStar lamHat| ≤ (2⁻¹ * B) * |lamHat - lamStar| := by
      rw [negLogLikelihood_sub_excess_eq_integral P hmin hStar hlamHat_mem y]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_).trans_eq'
        (by rw [Real.norm_eq_abs])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hnot u (mem_precisionSet_iff.mpr (uIcc_subset_Icc
        (Set.mem_Icc.mpr (mem_precisionSet_iff.mp hStar))
        (Set.mem_Icc.mpr (mem_precisionSet_iff.mp hlamHat_mem)) (uIoc_subset_uIcc hu))))
        (by norm_num)
    have hquad_le : (d : ℝ) / (4 * lamMax ^ 2) * |lamHat - lamStar| ^ 2 ≤
        (2⁻¹ * B) * |lamHat - lamStar| := by
      rw [sq_abs]; linarith only [(abs_le.mp hint_bd).1,
        gaussianExcessLikelihood_ge d hmin hle hStar hlamHat_mem,
        (isConstrainedMLE_iff.mp hest).2 y lamStar hStar]
    have hdiff_le : |lamHat - lamStar| ≤ (2 * lamMax ^ 2 / (d : ℝ)) * B := by
      rcases eq_or_lt_of_le (abs_nonneg (lamHat - lamStar)) with h0 | hpos
      · rw [← h0]; positivity
      · have hmax_pos : 0 < lamMax := hmin.trans_le hle
        exact (mul_le_mul_of_nonneg_left (show ((d : ℝ) / (4 * lamMax ^ 2)) *
          |lamHat - lamStar| ≤ 2⁻¹ * B by nlinarith only [hquad_le, hpos])
          (by positivity : 0 ≤ (4 * lamMax ^ 2) / (d : ℝ))).trans'
          (by field_simp [hd_pos.ne', hmax_pos.ne']; rfl) |>.trans_eq (by ring)
    have hsqrt_eq : Real.sqrt ((d : ℝ) * Real.log (2 / η)) / (d : ℝ) =
        Real.sqrt (Real.log (2 / η) / (d : ℝ)) := by
      rw [Real.sqrt_mul hd_pos.le, Real.sqrt_div' _ hd_pos.le,
        div_eq_div_iff hd_pos.ne' (Real.sqrt_pos.mpr hd_pos).ne', mul_right_comm,
        Real.mul_self_sqrt hd_pos.le, mul_comm]
    exact (mem_ofPred_eq.mp hy).not_ge ((show (2 * lamMax ^ 2 / (d : ℝ)) * B =
      (2 * C₀ * lamMax ^ 2 / lamMin) * (Real.sqrt (Real.log (2 / η) / (d : ℝ)) +
        (k + Real.log (2 / η)) / (d : ℝ)) by dsimp only [B]; rw [← hsqrt_eq]; ring) ▸ hdiff_le)
  exact (measureReal_mono hsub).trans (hconc hd hmin hle hP hStar hη₀ hη₁)

/-- High-probability localization of the canonical constrained MLE. -/
theorem ld_mle_prob_bound :
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsLowDimPrior lamMin lamMax k R P →
      ∀ {lamStar : ℝ}, lamStar ∈ precisionSet lamMin lamMax →
      ∀ {η : ℝ}, 0 < η → η < 1 / 2 →
      (obsLaw P lamStar).real {y |
        (C * lamMax ^ 2 / lamMin) *
          (Real.sqrt (Real.log (2 / η) / (d : ℝ)) + (k + Real.log (2 / η)) / (d : ℝ)) <
          |mleEstimator P lamMin lamMax y - lamStar|} ≤ η := by
  obtain ⟨C, hC, hbound⟩ := ld_mle_prob_bound_of_isConstrainedMLE
  refine ⟨C, hC, fun {d} hd {lamMin lamMax k R} hmin hle {P} hP {lamStar} hStar {η} hη₀ hη₁ ↦ ?_⟩
  have _ : IsProbabilityMeasure P := ((isLowDimPrior_def lamMin lamMax k R P).mp hP).1
  exact hbound hd hmin hle hP (isConstrainedMLE_mleEstimator P hmin hle) hStar hη₀ hη₁

/-- **MLE upper bound**: for every
$P \in \mathcal{P}_{\mathrm{LD}}(k, R)$, every constrained MLE
$\widehat{\lambda}_{\mathrm{MLE}, P}(Y) \in \arg\min_{\lambda \in \Lambda} \ell(\lambda \mid Y)$
satisfies `estimatorSupRisk P lamMin lamMax est ≲ min Δ_Λ² (...)`. -/
theorem ld_mle_mse_upper_bound_of_isConstrainedMLE :
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsLowDimPrior lamMin lamMax k R P →
      ∀ {est : EuclideanSpace ℝ (Fin d) → ℝ}, IsConstrainedMLE P lamMin lamMax est →
      estimatorSupRisk P lamMin lamMax est ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C * (lamMax ^ 4 / lamMin ^ 2) *
            (Real.log (2 * (d : ℝ)) / (d : ℝ) +
              (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2)) := by
  obtain ⟨C₁, _, hprob⟩ := ld_mle_prob_bound_of_isConstrainedMLE
  refine ⟨18 * C₁ ^ 2 + 1, by positivity, fun {d} hd {lamMin lamMax k R} hmin hle {P} hP {est}
    hest ↦ ?_⟩
  have hProb : IsProbabilityMeasure P := ((isLowDimPrior_def lamMin lamMax k R P).mp hP).1
  have hest_adm := (isAdmissibleEstimator_def lamMin lamMax est).mp (isConstrainedMLE_iff.mp hest).1
  have hm_mle : Measurable est := hest_adm.1
  have hest_mem : ∀ y, est y ∈ precisionSet lamMin lamMax := hest_adm.2
  have hmax : 0 < lamMax := hmin.trans_le hle
  refine le_min (estimatorSupRisk_le_precisionWidth_sq P hle hest_mem) ?_
  rw [estimatorSupRisk_def]
  refine csSup_le (Nonempty.image _ ⟨lamMin, mem_precisionSet_iff.mpr ⟨le_rfl, hle⟩⟩) ?_
  rintro _ ⟨lamStar, hStar, rfl⟩; dsimp only
  have hk_ge : 1 ≤ k := one_le_k_of_isLowDimPrior hP
  have hwidth_le : precisionWidth lamMin lamMax ^ 2 ≤ lamMax ^ 4 / lamMin ^ 2 := by
    rw [precisionWidth_apply]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hle) (by linarith) 2).trans
      ((by field_simp [hmax.ne'] : lamMax ^ 2 = lamMax ^ 4 / lamMax ^ 2).le.trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hmin.le hle 2)))
  by_cases hd1 : d = 1
  · subst hd1
    have hbr_ge : 1 ≤ Real.log (2 * ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) +
        (k + Real.log (2 * ((1 : ℕ) : ℝ))) ^ 2 / ((1 : ℕ) : ℝ) ^ 2 := by
      simp only [Nat.cast_one, mul_one, div_one, one_pow]
      nlinarith only [hk_ge, Real.log_nonneg one_le_two]
    exact ((estimatorMSE_le_precisionWidth_sq P hStar hest_mem).trans hwidth_le).trans
      ((le_mul_of_one_le_left (by positivity) (by linarith only [sq_nonneg C₁])).trans
        (le_mul_of_one_le_right (by positivity) hbr_ge))
  · have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    set η : ℝ := ((d : ℝ) ^ 3)⁻¹; have hη₀ : 0 < η := by positivity
    have hη₁ : η < 1 / 2 := by
      dsimp only [η]; rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      nlinarith only [hd_real, show (4 : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith only [hd_real]]
    have hlog_bd : Real.log (2 / η) ≤ 3 * Real.log (2 * (d : ℝ)) :=
      (Real.log_le_log (by positivity) (show 2 / η ≤ (2 * (d : ℝ)) ^ 3 by
        dsimp only [η]; rw [div_inv_eq_mul, mul_pow]; nlinarith only [pow_pos hd_pos 3])).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have hlog2d_nonneg : 0 ≤ Real.log (2 * (d : ℝ)) :=
      Real.log_nonneg (by linarith only [hd_real])
    set r : ℝ := (C₁ * lamMax ^ 2 / lamMin) *
      (Real.sqrt (Real.log (2 / η) / (d : ℝ)) + (k + Real.log (2 / η)) / (d : ℝ))
    let G_bad : Set (EuclideanSpace ℝ (Fin d)) :=
      {y | r < |est y - lamStar|}
    have hG_bad_meas : MeasurableSet G_bad := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hm_mle.sub_const lamStar))
    have hf_det : ∀ y, (est y - lamStar) ^ 2 ≤
        precisionWidth lamMin lamMax ^ 2 := fun y ↦ by
      have h1 := mem_precisionSet_iff.mp (hest_mem y)
      have h2 := mem_precisionSet_iff.mp hStar; rw [precisionWidth_apply, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
    have hmse_le : estimatorMSE P lamStar est ≤
        r ^ 2 + precisionWidth lamMin lamMax ^ 2 * η := by
      have hf_int : Integrable (fun y ↦ (est y - lamStar) ^ 2)
          (obsLaw P lamStar) := Integrable.of_bound
        ((hm_mle.sub_const lamStar).pow_const 2).aestronglyMeasurable
        (precisionWidth lamMin lamMax ^ 2) (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf_det y)
      have hind_int : Integrable (G_bad.indicator fun _ ↦ precisionWidth lamMin lamMax ^ 2)
          (obsLaw P lamStar) := (integrable_const _).indicator hG_bad_meas
      rw [estimatorMSE_def]
      calc ∫ y, (est y - lamStar) ^ 2 ∂(obsLaw P lamStar)
          ≤ ∫ y, (r ^ 2 + G_bad.indicator (fun _ ↦ precisionWidth lamMin lamMax ^ 2) y)
              ∂(obsLaw P lamStar) :=
            integral_mono hf_int ((integrable_const _).add hind_int) fun y ↦ by
              by_cases hy : y ∈ G_bad
              · rw [Set.indicator_of_mem hy]; linarith only [hf_det y, sq_nonneg r]
              · rw [Set.indicator_of_notMem hy, add_zero, ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hy) 2
        _ = r ^ 2 + precisionWidth lamMin lamMax ^ 2 * (obsLaw P lamStar).real G_bad := by
            rw [integral_add (integrable_const _) hind_int, integral_const, probReal_univ,
              one_smul, integral_indicator hG_bad_meas, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ r ^ 2 + precisionWidth lamMin lamMax ^ 2 * η := by
            gcongr; exact hprob hd hmin hle hP hest hStar hη₀ hη₁
    have hlog_eta_nonneg : 0 ≤ Real.log (2 / η) := Real.log_nonneg
      (by linarith only [(lt_div_iff₀ hη₀).mpr (by linarith only [hη₁] : 4 * η < 2)])
    have ha_sq : Real.sqrt (Real.log (2 / η) / (d : ℝ)) ^ 2 ≤
        3 * (Real.log (2 * (d : ℝ)) / (d : ℝ)) := by
      rw [Real.sq_sqrt (by positivity)]
      exact (div_le_div_of_nonneg_right hlog_bd hd_pos.le).trans_eq (by ring)
    have hb_sq : ((k + Real.log (2 / η)) / (d : ℝ)) ^ 2 ≤
        9 * ((k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2) := by
      rw [div_pow]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (by linarith only [hk_ge, hlog_eta_nonneg]) (by linarith only [hk_ge, hlog_bd] :
          k + Real.log (2 / η) ≤ 3 * (k + Real.log (2 * (d : ℝ)))) 2)
        (sq_nonneg _)).trans_eq (by ring)
    have hr_sq_le : r ^ 2 ≤ 18 * C₁ ^ 2 * (lamMax ^ 4 / lamMin ^ 2) *
        (Real.log (2 * (d : ℝ)) / (d : ℝ) +
          (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2) := by
      have hab : (Real.sqrt (Real.log (2 / η) / (d : ℝ)) +
          (k + Real.log (2 / η)) / (d : ℝ)) ^ 2 ≤ 18 * (Real.log (2 * (d : ℝ)) / (d : ℝ) +
            (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2) := by
        nlinarith only [sq_nonneg (Real.sqrt (Real.log (2 / η) / (d : ℝ)) -
          (k + Real.log (2 / η)) / (d : ℝ)), ha_sq, hb_sq]
      rw [show r ^ 2 = (C₁ ^ 2 * (lamMax ^ 4 / lamMin ^ 2)) *
        (Real.sqrt (Real.log (2 / η) / (d : ℝ)) + (k + Real.log (2 / η)) / (d : ℝ)) ^ 2 by
          dsimp only [r]; ring]
      exact (mul_le_mul_of_nonneg_left hab (by positivity)).trans_eq (by ring)
    have hη_le : η ≤ Real.log (2 * (d : ℝ)) / (d : ℝ) +
        (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2 := by
      have hinv : η ≤ ((d : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith only [hd_real])
      have hdiv_ge : ((d : ℝ) ^ 2)⁻¹ ≤ (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2 := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [hk_ge, hlog2d_nonneg]) (sq_nonneg _)
      linarith only [hinv, hdiv_ge, div_nonneg hlog2d_nonneg hd_pos.le]
    refine hmse_le.trans ((add_le_add hr_sq_le
      (mul_le_mul hwidth_le hη_le hη₀.le (by positivity))).trans_eq (by ring))

/-- **MLE upper bound**: for every
$P \in \mathcal{P}_{\mathrm{LD}}(k, R)$, the canonical constrained MLE satisfies
`estimatorSupRisk P lamMin lamMax (mleEstimator P lamMin lamMax) ≲ min Δ_Λ² (...)`. -/
theorem ld_mle_mse_upper_bound :
    ∃ C > 0, ∀ {d : ℕ}, 1 ≤ d → ∀ {lamMin lamMax k R : ℝ},
      0 < lamMin → lamMin ≤ lamMax →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))}, IsLowDimPrior lamMin lamMax k R P →
      estimatorSupRisk P lamMin lamMax (mleEstimator P lamMin lamMax) ≤
        min (precisionWidth lamMin lamMax ^ 2)
          (C * (lamMax ^ 4 / lamMin ^ 2) *
            (Real.log (2 * (d : ℝ)) / (d : ℝ) +
              (k + Real.log (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := ld_mle_mse_upper_bound_of_isConstrainedMLE
  refine ⟨C, hC, fun {d} hd {lamMin lamMax k R} hmin hle {P} hP ↦ ?_⟩
  have _ : IsProbabilityMeasure P := ((isLowDimPrior_def lamMin lamMax k R P).mp hP).1
  exact hbound hd hmin hle hP (isConstrainedMLE_mleEstimator P hmin hle)

end MLEUpperBound

/-! ### 3. Norm-based estimators (`app:norm-estimators`) -/

section NormEstimators

private lemma integrable_norm_sq_obsLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P)
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (obsLaw P lam) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + Real.sqrt lam⁻¹ • p.2
  rw [obsLaw_eq_map_prod P hlam, integrable_map_measure
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2).aestronglyMeasurable
    (by fun_prop : Continuous φ).measurable.aemeasurable]
  refine (((hP.norm.integrable_sq.comp_fst γ).const_mul 2).add
    (((IsGaussian.memLp_two_id (μ := γ)).norm.integrable_sq.comp_snd P).const_mul
      (2 * lam⁻¹))).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply, id_eq]
  have h1 : ‖φ p‖ ≤ ‖p.1‖ + Real.sqrt lam⁻¹ * ‖p.2‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2, Real.sq_sqrt (inv_pos.mpr hlam).le,
    sq_nonneg (‖p.1‖ - Real.sqrt lam⁻¹ * ‖p.2‖)]

/-- Expectation of the raw squared-norm variance statistic:
$\mathbb{E}_{\lambda, P}[\widetilde{a}_{\mathrm{raw}}] = \lambda^{-1} + \mathbb{E}_P\|X\|^2 / d$.
-/
theorem rawNormVarStat_expectation {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P) {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, rawNormVarStat y ∂(obsLaw P lam) = lam⁻¹ + (∫ x, ‖x‖ ^ 2 ∂P) / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  simp_rw [funext (rawNormVarStat_apply (d := d))]; rw [integral_div]
  have hid := integral_norm_sub_sq_obsLaw P hP 0 hlam
  simp only [sub_zero] at hid; rw [hid]; field_simp [hd0]; ring

/-- Single-Dirac bias example for `rawNormVarStat`:
$P = \delta_\theta$ with $\|\theta\| \le R$ belongs to $\mathcal{P}_{\mathrm{LD}}(k, R)$ for
every $k \ge 1$, while $\mathbb{E}_{\lambda, P}[\widetilde{a}_{\mathrm{raw}}] - \lambda^{-1} =
\|\theta\|^2 / d$. -/
theorem rawNormVarStat_dirac_bias {d : ℕ} (hd : 1 ≤ d)
    {lamMin lamMax k R lam : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ R) :
    IsLowDimPrior lamMin lamMax k R (Measure.dirac θ) ∧
      (∫ y, rawNormVarStat y ∂(obsLaw (Measure.dirac θ) lam)) - lam⁻¹ = ‖θ‖ ^ 2 / (d : ℝ) := by
  have hsupp_sub : (Measure.dirac θ).support ⊆ {θ} := Measure.support_subset_of_isClosed
    isClosed_singleton (by
      rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]; simp)
  refine ⟨?_, ?_⟩
  · rw [isLowDimPrior_iff_exists_nat]
    refine ⟨inferInstance, hsupp_sub.trans fun x hx ↦ ?_, 1,
      (Metric.coveringNumber_le_encard_self _).trans
        ((encard_le_encard hsupp_sub).trans_eq (encard_singleton θ)), by simp [hk]⟩
    rw [mem_singleton_iff.mp hx, Metric.mem_closedBall, dist_zero_right]; exact hθ
  · have hdirac_mem : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 (Measure.dirac θ) :=
      MemLp.of_bound aestronglyMeasurable_id ‖θ‖ (by
        rw [ae_dirac_iff (measurableSet_le measurable_id.norm measurable_const)]; simp)
    rw [rawNormVarStat_expectation hd _ hdirac_mem hlam, integral_dirac _ θ]; ring

/-- Unbiasedness of the uncentered energy-corrected norm statistic: $\mathbb{E}_{\lambda,
P}[\widetilde{a}_P(Y)] = \lambda^{-1}$. -/
theorem uncenteredNormVarStat_expectation {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 2 P) {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, uncenteredNormVarStat P y ∂(obsLaw P lam) = lam⁻¹ := by
  have hraw_int : Integrable (rawNormVarStat (d := d)) (obsLaw P lam) :=
    ((integrable_norm_sq_obsLaw P hP hlam).div_const (d : ℝ)).congr
      (.of_forall fun y ↦ (rawNormVarStat_apply y).symm)
  rw [show ∫ y, uncenteredNormVarStat P y ∂(obsLaw P lam) =
      ∫ y, (rawNormVarStat y - (∫ x, ‖x‖ ^ 2 ∂P) / (d : ℝ)) ∂(obsLaw P lam) from
    integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [uncenteredNormVarStat_apply, rawNormVarStat_apply]; ring),
    integral_sub hraw_int (integrable_const _), integral_const, probReal_univ, one_smul,
    rawNormVarStat_expectation hd P hP hlam]; ring

/-- Exact variance of the uncentered energy-corrected norm statistic:
$\mathrm{Var}_{\lambda, P}(\widetilde{a}_P(Y)) =
(\mathrm{Var}_P(\|X\|^2) + 4 \lambda^{-1} \mathbb{E}_P\|X\|^2 + 2 \lambda^{-2} d) / d^2$. -/
theorem uncenteredNormVarStat_variance {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (hP : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 4 P) {lam : ℝ} (hlam : 0 < lam) :
    variance (uncenteredNormVarStat P) (obsLaw P lam) =
      (variance (fun x ↦ ‖x‖ ^ 2) P + 4 * lam⁻¹ * ∫ x, ‖x‖ ^ 2 ∂P +
        2 * (lam⁻¹) ^ 2 * (d : ℝ)) / (d : ℝ) ^ 2 := by
  rw [show uncenteredNormVarStat P = fun y ↦ (d : ℝ)⁻¹ * (‖y‖ ^ 2 + (-(∫ x, ‖x‖ ^ 2 ∂P))) from
      funext fun y ↦ by rw [uncenteredNormVarStat_apply]; ring,
    variance_const_mul, variance_add_const (by fun_prop : Continuous fun y :
      EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2).aestronglyMeasurable]
  have hvar := variance_norm_sub_sq_obsLaw P hP 0 hlam
  simp only [sub_zero] at hvar; rw [hvar]; ring

/-- Two-point variance counterexample for `uncenteredNormVarStat`:
for $P = \frac{1}{2} \delta_0 + \frac{1}{2} \delta_u$ with $\|u\| = r \le R$ and
$1 + \log 2 \le k$, $P \in \mathcal{P}_{\mathrm{LD}}(k, R)$ while
$\mathrm{Var}_{\lambda, P}(\widetilde{a}_P(Y)) =
\frac{r^4}{4 d^2} + \frac{2 \lambda^{-1} r^2}{d^2} + \frac{2 \lambda^{-2}}{d}$. -/
theorem uncenteredNormVarStat_two_point_counterexample {d : ℕ} (hd : 1 ≤ d)
    {lamMin lamMax k R r lam : ℝ} (hk : 1 + Real.log 2 ≤ k) (hr : r ≤ R) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = r) :
    let P_mix : Measure (EuclideanSpace ℝ (Fin d)) :=
      (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac u
    IsLowDimPrior lamMin lamMax k R P_mix ∧
      variance (uncenteredNormVarStat P_mix) (obsLaw P_mix lam) =
        r ^ 4 / (4 * (d : ℝ) ^ 2) + 2 * lam⁻¹ * r ^ 2 / (d : ℝ) ^ 2 +
          2 * (lam⁻¹) ^ 2 / (d : ℝ) := by
  intro P_mix
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hr_nonneg : 0 ≤ r := hu ▸ norm_nonneg u
  have hProb : IsProbabilityMeasure P_mix := ⟨by
    dsimp only [P_mix]
    simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
    norm_cast; norm_num⟩
  have hmc : MeasurableSet ({0, u} : Set (EuclideanSpace ℝ (Fin d)))ᶜ :=
    ({0, u} : Set _).toFinite.measurableSet.compl
  have hnull : P_mix ({0, u} : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
    dsimp only [P_mix]
    rw [add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
      Measure.dirac_apply' _ hmc, Measure.dirac_apply' _ hmc]; simp
  have hsupp_sub : P_mix.support ⊆ ({0, u} : Set (EuclideanSpace ℝ (Fin d))) :=
    Measure.support_subset_of_isClosed ({0, u} : Set _).toFinite.isClosed (mem_ae_iff.mpr hnull)
  have hlow : IsLowDimPrior lamMin lamMax k R P_mix := by
    rw [isLowDimPrior_iff_exists_nat]
    refine ⟨hProb, hsupp_sub.trans ?_, 2, (Metric.coveringNumber_le_encard_self _).trans
      ((encard_le_encard hsupp_sub).trans ((Set.encard_insert_le _ 0).trans (by
        rw [Set.encard_singleton]; norm_num))), by simpa using hk⟩
    rintro x (rfl | rfl) <;> simp [Metric.mem_closedBall, dist_zero_right, hr_nonneg.trans hr,
      hu, hr]
  have hP4 : MemLp (id : EuclideanSpace ℝ (Fin d) → _) 4 P_mix := MemLp.of_bound
    aestronglyMeasurable_id r (by
      filter_upwards [ae_iff.mpr hnull] with x hx
      rcases hx with rfl | rfl <;> simp [hr_nonneg, hu])
  have hint_P_mix : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫ x, f x ∂P_mix = 2⁻¹ * f 0 + 2⁻¹ * f u := fun f ↦ by
    have hi : ∀ x, Integrable f ((2⁻¹ : ℝ≥0) • Measure.dirac x) := fun x ↦
      (integrable_dirac (by norm_num)).smul_measure ENNReal.coe_ne_top
    dsimp only [P_mix]
    rw [integral_add_measure (hi 0) (hi u), integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, integral_dirac _ 0, integral_dirac _ u]
    simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat]
  have hE2 : ∫ x, ‖x‖ ^ 2 ∂P_mix = r ^ 2 / 2 := by rw [hint_P_mix]; simp [hu]; ring
  have hmem2 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) 2 P_mix := MemLp.of_bound
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2).aestronglyMeasurable
    (r ^ 2) (by
      filter_upwards [ae_iff.mpr hnull] with x hx
      rcases hx with rfl | rfl <;> simp [hr_nonneg, hu])
  have hV2 : variance (fun x ↦ ‖x‖ ^ 2) P_mix = r ^ 4 / 4 := by
    rw [variance_eq_sub hmem2, hE2,
      show ∫ x, ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ^ 2) x ∂P_mix = r ^ 4 / 2 by
        rw [hint_P_mix]; simp [hu]; ring]; ring
  refine ⟨hlow, ?_⟩
  rw [uncenteredNormVarStat_variance P_mix hP4 hlam, hV2, hE2]; field_simp [hd0]; ring

end NormEstimators

end Papers.arxiv_2609_33008

end

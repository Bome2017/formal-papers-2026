module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2608_00201.AsymptoticConsistency

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Asymptotic Normality, Weighted MSE, and Stopping-Time Inference for the M2PL MLE

Building on `Papers.«arxiv-2608.00201».AsymptoticConsistency`, this module formalizes:

1. **Theorem 4.2, Part 2 (Asymptotic Normality)**:
   `Papers.«arxiv-2608.00201».m2plMLE_tendstoInDistribution_multivariateGaussian` shows that
   `√(T r) • (θ_hat (T r) - θ_star)` converges in distribution to `multivariateGaussian 0 I_infty⁻¹`
   under `AssCompact`, `AssEigenGrowth`, `AssInfoStabilization`, and `AssUniformBounds`.
2. **Theorem 4.2, Part 3 (Asymptotic `WMSE_δ`) and `\eqref{e:wa-optimal}` / R1 / R2
   specializations**:
   `Papers.«arxiv-2608.00201».m2plMLE_tendsto_wmse`,
   `Papers.«arxiv-2608.00201».m2plMLE_tendsto_wmse_of_weightedAOpt`,
   `Papers.«arxiv-2608.00201».m2plMLE_normality_r1`, and
   `Papers.«arxiv-2608.00201».m2plMLE_normality_r2`.
3. **Remarks 4.5 & 4.6 (Plug-In Studentized Inference and Variable-Length Stopping Time)**:
   `Papers.«arxiv-2608.00201».m2plMLE_plugin_tendstoInDistribution_stdGaussian`,
   `Papers.«arxiv-2608.00201».m2plVarLengthEstWMSE`, `Papers.«arxiv-2608.00201».m2plStoppingTime`,
   `Papers.«arxiv-2608.00201».isStoppingTime_m2plStoppingTime`, and
   `Papers.«arxiv-2608.00201».ae_ne_top_m2plStoppingTime`.

## Main declarations

- `Papers.«arxiv-2608.00201».m2plMLE_tendstoInDistribution_multivariateGaussian`.
- `Papers.«arxiv-2608.00201».m2plMLE_tendsto_wmse`,
  `Papers.«arxiv-2608.00201».m2plMLE_tendsto_wmse_of_weightedAOpt`.
- `Papers.«arxiv-2608.00201».m2plMLE_normality_r1`,
`Papers.«arxiv-2608.00201».m2plMLE_normality_r2`.
- `Papers.«arxiv-2608.00201».m2plMLE_plugin_tendstoInDistribution_stdGaussian`.
- `Papers.«arxiv-2608.00201».m2plVarLengthEstWMSE`, `Papers.«arxiv-2608.00201».m2plStoppingTime`,
  `Papers.«arxiv-2608.00201».isStoppingTime_m2plStoppingTime`,
  `Papers.«arxiv-2608.00201».ae_ne_top_m2plStoppingTime`.

## Source correspondence

From `main.tex` (`arXiv:2608.00201v1`):
- `\label{thm:normality}` (Parts 2--3):
  `m2plMLE_tendstoInDistribution_multivariateGaussian`, `m2plMLE_tendsto_wmse`,
  `m2plMLE_tendsto_wmse_of_weightedAOpt`, `m2plMLE_normality_r1`, `m2plMLE_normality_r2`.
- `\label{rem:variable}` and plug-in studentized normality:
  `m2plMLE_plugin_tendstoInDistribution_stdGaussian`, `m2plVarLengthEstWMSE`,
  `m2plStoppingTime`, `isStoppingTime_m2plStoppingTime`, `ae_ne_top_m2plStoppingTime`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal Gradient InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2608_00201

open ProbabilityTheory

/-! ### 1. Score CLT and Integrated Hessian Slutsky Helpers -/

section Helpers

private lemma sum_Icc_one_eq_sum_range_an {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (n : ℕ) :
    ∑ s ∈ Finset.Icc 1 n, f s = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma abs_boolInd_sub_m2plProb_le_one {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (j_val : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    |(if y then (1 : ℝ) else 0) - m2plProb α b j_val θ| ≤ 1 := by
  have hp0 := m2plProb_pos α b j_val θ
  have hp1 := m2plProb_lt_one α b j_val θ
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_pos hp0]; exact hp1.le
  · simp only [↓reduceIte, abs_of_pos (sub_pos.mpr hp1)]; linarith

private lemma sq_boolInd_sub_m2plProb_le_one {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (j_val : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    ((if y then (1 : ℝ) else 0) - m2plProb α b j_val θ) ^ 2 ≤ 1 := by
  have h := abs_le.mp (abs_boolInd_sub_m2plProb_le_one α b j_val θ y)
  nlinarith [h.1, h.2]

private lemma measurable_eval_countable_continuous {Ω J E : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (f : J → E → ℝ) (hf : ∀ ja, Continuous (f ja))
    {j : Ω → J} (hj : Measurable[m] j) {θ : Ω → E} (hθ : Measurable[m] θ) :
    Measurable[m] (fun ω ↦ f (j ω) (θ ω)) := by
  intro S hS
  rw [show (fun ω ↦ f (j ω) (θ ω)) ⁻¹' S =
      ⋃ ja : J, (j ⁻¹' {ja}) ∩ (θ ⁻¹' (f ja ⁻¹' S)) by ext ω; simp]
  exact @MeasurableSet.iUnion _ _ m _ _ fun ja ↦
    (hj (measurableSet_singleton ja)).inter (hθ ((hf ja).measurable hS))

private lemma ae_tendsto_inv_smul_m2plCumInfo_at_thetaStar
    {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {α : J → EuclideanSpace ℝ ι} {b : J → ℝ}
    {θ_star : EuclideanSpace ℝ ι} {j : ℕ → Ω → J} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} {I_infty : Matrix ι ι ℝ}
    (hT_pos : ∀ r, 1 ≤ T r) (hUnif : AssUniformBounds α b)
    (hStab : AssInfoStabilization α b P j T θ_hat I_infty)
    (hCons : ∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun r ↦ (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star) atTop (𝓝 I_infty) := by
  obtain ⟨C_α, _, _, _, hα_bdd, _⟩ := assUniformBounds_iff.mp hUnif
  filter_upwards [(assInfoStabilization_iff.mp hStab).2, hCons] with ω hω_stab hω_cons
  have hdiff_zero : Tendsto (fun r ↦
      ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star) -
        ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ ?_
    rw [Metric.tendsto_nhds]; intro ε hε
    have hnorm_lim : Tendsto (fun r ↦ ‖θ_star - θ_hat (T r) ω‖) atTop (𝓝 0) := by
      simpa only [← dist_eq_norm, dist_comm θ_star] using tendsto_iff_dist_tendsto_zero.mp hω_cons
    have hbound_lim : Tendsto (fun r ↦ (1 / 4 : ℝ) * C_α ^ 3 * ‖θ_star - θ_hat (T r) ω‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hnorm_lim.const_mul ((1 / 4 : ℝ) * C_α ^ 3)
    filter_upwards [(Metric.tendsto_nhds.mp hbound_lim) ε hε] with r hr_bnd
    simp only [Real.dist_eq, Matrix.zero_apply, sub_zero] at hr_bnd ⊢
    have hT_pos_r : (0 : ℝ) < (T r : ℝ) := Nat.cast_pos.mpr (hT_pos r)
    have hle : |(((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star) -
        ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))) a c| ≤
        (1 / 4 : ℝ) * C_α ^ 3 * ‖θ_star - θ_hat (T r) ω‖ := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, m2plCumInfo_def,
        Matrix.sum_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hT_pos_r.le)]
      calc (T r : ℝ)⁻¹ * |∑ s ∈ Finset.Icc 1 (T r),
            (m2plItemInfo α b (j s ω) θ_star a c -
              m2plItemInfo α b (j s ω) (θ_hat (T r) ω) a c)|
          ≤ (T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
              |(m2plItemInfo α b (j s ω) θ_star -
                m2plItemInfo α b (j s ω) (θ_hat (T r) ω)) a c| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hT_pos_r.le)
        _ ≤ (T r : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc 1 (T r),
              ((1 / 4 : ℝ) * C_α ^ 3 * ‖θ_star - θ_hat (T r) ω‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
              (inv_nonneg.mpr hT_pos_r.le)
            exact (abs_m2plItemInfo_sub_apply_le α b (j s ω) θ_star (θ_hat (T r) ω) a c).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
                  (hα_bdd (j s ω)) 3) (by positivity)) (norm_nonneg _))
        _ = (1 / 4 : ℝ) * C_α ^ 3 * ‖θ_star - θ_hat (T r) ω‖ := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel,
              ← mul_assoc, inv_mul_cancel₀ hT_pos_r.ne', one_mul]
    exact hle.trans_lt ((le_abs_self _).trans_lt hr_bnd)
  simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hω_stab

open scoped Gradient in
private lemma m2plScore_tendstoInDistribution_multivariateGaussian
    {Ω J ι : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ ι} {b : J → ℝ}
    {θ_star : EuclideanSpace ℝ ι} {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} {I_infty : Matrix ι ι ℝ}
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hUnif : AssUniformBounds α b) (hStab : AssInfoStabilization α b P j T θ_hat I_infty)
    (hCons : ∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) :
    TendstoInDistribution
      (fun r ω ↦ (Real.sqrt (T r : ℝ))⁻¹ •
        ∇ (m2plTotalLogLik α b (j · ω) (Y · ω) (T r)) θ_star)
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) (multivariateGaussian 0 I_infty) := by
  have ⟨C_α, _, _, _, hα_bdd, _⟩ := assUniformBounds_iff.mp hUnif
  have ⟨hI_pd, _⟩ := assInfoStabilization_iff.mp hStab
  let U : ℕ → Ω → EuclideanSpace ℝ ι := fun r ω ↦
    (Real.sqrt (T r : ℝ))⁻¹ • ∇ (m2plTotalLogLik α b (j · ω) (Y · ω) (T r)) θ_star
  have hU_eq : ∀ r ω, U r ω = (Real.sqrt (T r : ℝ))⁻¹ • ∑ s ∈ Finset.Icc 1 (T r),
      ((if Y s ω then (1 : ℝ) else 0) - m2plProb α b (j s ω) θ_star) • α (j s ω) :=
    fun r ω ↦ by simp only [U, m2plTotalLogLik_gradient]
  have hU_meas : ∀ r, AEMeasurable (U r) P := fun r ↦ by
    have heq : U r = fun ω ↦ (Real.sqrt (T r : ℝ))⁻¹ • ∑ s ∈ Finset.Icc 1 (T r),
        ((if Y s ω then (1 : ℝ) else 0) - m2plProb α b (j s ω) θ_star) • α (j s ω) :=
      funext (hU_eq r)
    have hsum_m : Measurable (fun ω ↦ ∑ s ∈ Finset.Icc 1 (T r),
        ((if Y s ω then (1 : ℝ) else 0) - m2plProb α b (j s ω) θ_star) • α (j s ω)) := by
      refine Finset.measurable_sum _ fun s hs ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hj_m : Measurable (j s) := (hproc s hs1).1.mono (ℱ.le (s - 1)) le_rfl
      have hY_m : Measurable (Y s) := (hproc s hs1).2.1.mono (ℱ.le s) le_rfl
      exact ((measurable_const.ite (hY_m (measurableSet_singleton true)) measurable_const).sub
        ((measurable_of_countable (fun a ↦ m2plProb α b a θ_star)).comp hj_m)).smul
        ((measurable_of_countable α).comp hj_m)
    rw [heq]
    exact (hsum_m.const_smul (Real.sqrt (T r : ℝ))⁻¹).aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hI_pd.posSemidef hU_meas HasLaw.id]
  intro u
  rw [inner_zero_left]
  let v : ℝ≥0 := ⟨u.ofLp ⬝ᵥ I_infty.mulVec u.ofLp, hI_pd.posSemidef.dotProduct_mulVec_nonneg u.ofLp⟩
  let ξ : ℕ → ℕ → Ω → ℝ := fun r k ω ↦ (Real.sqrt (T r : ℝ))⁻¹ *
    ((if Y (k + 1) ω then (1 : ℝ) else 0) - m2plProb α b (j (k + 1) ω) θ_star) *
      ⟪α (j (k + 1) ω), u⟫_ℝ
  have hξ_sum_eq : (fun r ω ↦ ∑ k ∈ Finset.range (T r), ξ r k ω) = fun r ω ↦ ⟪U r ω, u⟫_ℝ := by
    ext r ω
    rw [hU_eq, real_inner_smul_left, sum_inner, Finset.mul_sum, sum_Icc_one_eq_sum_range_an]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [ξ]; rw [real_inner_smul_left]; ring
  have hξ_bdd : ∀ r k ω, |ξ r k ω| ≤ (Real.sqrt (T r : ℝ))⁻¹ * (C_α * ‖u‖) := fun r k ω ↦ by
    have hcoeff := abs_boolInd_sub_m2plProb_le_one α b (j (k + 1) ω) θ_star (Y (k + 1) ω)
    have hcs : |⟪α (j (k + 1) ω), u⟫_ℝ| ≤ C_α * ‖u‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hα_bdd (j (k + 1) ω)) (norm_nonneg _))
    calc |ξ r k ω| = (Real.sqrt (T r : ℝ))⁻¹ *
            (|(if Y (k + 1) ω then (1 : ℝ) else 0) - m2plProb α b (j (k + 1) ω) θ_star| *
              |⟪α (j (k + 1) ω), u⟫_ℝ|) := by
          simp only [ξ, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
      _ ≤ (Real.sqrt (T r : ℝ))⁻¹ * (1 * (C_α * ‖u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hcoeff hcs (abs_nonneg _) zero_le_one)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (Real.sqrt (T r : ℝ))⁻¹ * (C_α * ‖u‖) := by ring
  have hξ_mda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ) T (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun r k _ ↦ by
      have hj_meas : Measurable[ℱ k] (j (k + 1)) := by
        simpa only [Nat.add_sub_cancel] using (hproc (k + 1) (Nat.succ_pos k)).1
      have hY_meas : Measurable[ℱ (k + 1)] (Y (k + 1)) := (hproc (k + 1) (Nat.succ_pos k)).2.1
      let H : Ω → ℝ := fun ω ↦ (Real.sqrt (T r : ℝ))⁻¹ * ⟪α (j (k + 1) ω), u⟫_ℝ
      let e : Ω → ℝ := fun ω ↦
        (if Y (k + 1) ω then (1 : ℝ) else 0) - m2plProb α b (j (k + 1) ω) θ_star
      have hH_sm : StronglyMeasurable[ℱ k] H := by
        let _ : MeasurableSpace Ω := ℱ k
        exact (measurable_const.mul
          ((measurable_of_countable (fun a ↦ ⟪α a, u⟫_ℝ)).comp hj_meas)).stronglyMeasurable
      have he_sm : StronglyMeasurable[ℱ (k + 1)] e := by
        let _ : MeasurableSpace Ω := ℱ (k + 1)
        exact ((measurable_const.ite (hY_meas (measurableSet_singleton true)) measurable_const).sub
          ((measurable_of_countable (fun a ↦ m2plProb α b a θ_star)).comp
            (hj_meas.mono (ℱ.mono (Nat.le_succ k)) le_rfl))).stronglyMeasurable
      have hξ_sm : StronglyMeasurable[ℱ (k + 1)] (ξ r k) := by
        have heq : ξ r k = fun ω ↦ H ω * e ω := by ext ω; dsimp [ξ, H, e]; ring
        rw [heq]; exact (hH_sm.mono (ℱ.mono (Nat.le_succ k))).mul he_sm
      have hξ_mem : MemLp (ξ r k) 2 P :=
        MemLp.of_bound (hξ_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable
          ((Real.sqrt (T r : ℝ))⁻¹ * (C_α * ‖u‖))
          (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hξ_bdd r k ω)
      have he_int : Integrable e P := Integrable.of_bound
        (he_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_boolInd_sub_m2plProb_le_one α b _ _ _)
      have hp_sm : StronglyMeasurable[ℱ k] (fun ω ↦ m2plProb α b (j (k + 1) ω) θ_star) := by
        let _ : MeasurableSpace Ω := ℱ k
        exact ((measurable_of_countable (fun a ↦ m2plProb α b a θ_star)).comp
          hj_meas).stronglyMeasurable
      have he_ce : P[e | ℱ k] =ᵐ[P] 0 := by
        have hY_int : Integrable (fun ω ↦ if Y (k + 1) ω then (1 : ℝ) else 0) P :=
          Integrable.of_bound (by
            let _ : MeasurableSpace Ω := m0
            exact (measurable_const.ite ((hY_meas.mono (ℱ.le (k + 1)) le_rfl)
              (measurableSet_singleton true)) measurable_const).aestronglyMeasurable) 1
            (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
        have hp_int : Integrable (fun ω ↦ m2plProb α b (j (k + 1) ω) θ_star) P :=
          Integrable.of_bound (hp_sm.mono (ℱ.le k)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (m2plProb_pos α b _ _)]
            exact (m2plProb_lt_one α b _ _).le)
        filter_upwards [condExp_sub hY_int hp_int (ℱ k),
          (hproc (k + 1) (Nat.succ_pos k)).2.2] with ω hsub hpω
        simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
        have hself : P[fun ω' ↦ m2plProb α b (j (k + 1) ω') θ_star | ℱ k] ω =
            m2plProb α b (j (k + 1) ω) θ_star :=
          congrFun (condExp_of_stronglyMeasurable (ℱ.le k) hp_sm hp_int) ω
        change P[(fun ω ↦ if Y (k + 1) ω = true then 1 else 0) -
          (fun ω ↦ m2plProb α b (j (k + 1) ω) θ_star) | ℱ k] ω = 0
        rw [hsub, hself]
        change P[fun ω' ↦ if Y (k + 1) ω' then (1 : ℝ) else 0 | ℱ (k + 1 - 1)] ω - _ = 0
        rw [hpω, sub_self]
      have hξ_eq : ξ r k = H * e := by ext ω; dsimp [ξ, H, e, Pi.mul_apply]; ring
      refine ⟨hξ_sm, hξ_mem, hξ_mem.integrable one_le_two, ?_⟩
      rw [hξ_eq]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hH_sm
          (hξ_eq ▸ hξ_mem.integrable one_le_two) he_int, he_ce] with ω hpull h0
      simp only [Pi.mul_apply, Pi.zero_apply] at hpull h0 ⊢
      rw [hpull, h0, mul_zero]
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun r ↦ P.real {ω | ε ≤ |rowPredictableQuadVar ξ (fun _ ↦ ℱ) T (fun _ ↦ P) r ω -
        (v : ℝ)|}) atTop (𝓝 0) := by
    intro ε hε
    have hce_step : ∀ r k, k < T r → P[fun ω' ↦ ξ r k ω' ^ 2 | ℱ k] =ᵐ[P] fun ω ↦
        (T r : ℝ)⁻¹ * (m2plScalarFisher α b (j (k + 1) ω) θ_star * ⟪α (j (k + 1) ω), u⟫_ℝ ^ 2) := by
      intro r k hk
      have hj_meas : Measurable[ℱ k] (j (k + 1)) := by
        simpa only [Nat.add_sub_cancel] using (hproc (k + 1) (Nat.succ_pos k)).1
      let W : Ω → ℝ := fun ω ↦ (T r : ℝ)⁻¹ * ⟪α (j (k + 1) ω), u⟫_ℝ ^ 2
      let Z2 : Ω → ℝ := fun ω ↦
        ((if Y (k + 1) ω then (1 : ℝ) else 0) - m2plProb α b (j (k + 1) ω) θ_star) ^ 2
      have hW_sm : StronglyMeasurable[ℱ k] W := by
        let _ : MeasurableSpace Ω := ℱ k
        exact (measurable_const.mul
          (((measurable_of_countable (fun a ↦ ⟪α a, u⟫_ℝ)).comp hj_meas).pow_const
            2)).stronglyMeasurable
      have hZ2_int : Integrable Z2 P := by
        have hY_m : Measurable (Y (k + 1)) := (hproc (k + 1) (Nat.succ_pos k)).2.1.mono
          (ℱ.le (k + 1)) le_rfl
        have hZ2_m : Measurable Z2 :=
          ((measurable_const.ite (hY_m (measurableSet_singleton true)) measurable_const).sub
            ((measurable_of_countable (fun a ↦ m2plProb α b a θ_star)).comp
              (hj_meas.mono (ℱ.le k) le_rfl))).pow_const 2
        refine Integrable.of_bound hZ2_m.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_boolInd_sub_m2plProb_le_one α b (j (k + 1) ω) θ_star (Y (k + 1) ω)
      have hWZ2_eq : (fun ω' ↦ ξ r k ω' ^ 2) = W * Z2 := by
        ext ω
        have hsqrt_sq : (Real.sqrt (T r : ℝ))⁻¹ ^ 2 = (T r : ℝ)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc ξ r k ω ^ 2
            = (Real.sqrt (T r : ℝ))⁻¹ ^ 2 * ⟪α (j (k + 1) ω), u⟫_ℝ ^ 2 *
                ((if Y (k + 1) ω then (1 : ℝ) else 0) -
                  m2plProb α b (j (k + 1) ω) θ_star) ^ 2 := by
              dsimp only [ξ]; ring
          _ = (W * Z2) ω := by dsimp only [W, Z2, Pi.mul_apply]; rw [hsqrt_sq]
      let g2 : J → Bool → ℝ := fun a y_b ↦
        ((if y_b then (1 : ℝ) else 0) - m2plProb α b a θ_star) ^ 2
      have hg2_int : ∀ y_b : Bool, Integrable (fun ω ↦ g2 (j (k + 1) ω) y_b) P := fun y_b ↦ by
        refine Integrable.of_bound (((measurable_of_countable (g2 · y_b)).comp
          (hj_meas.mono (ℱ.le k) le_rfl)).aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_boolInd_sub_m2plProb_le_one α b (j (k + 1) ω) θ_star y_b
      have hce_z2 := condExp_adaptive_binary hproc (Nat.succ_pos k) (g := g2)
        (fun _ ↦ measurable_of_countable _) hg2_int
      have hce_z2' : P[Z2 | ℱ k] =ᵐ[P] fun ω ↦ m2plScalarFisher α b (j (k + 1) ω) θ_star := by
        rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hce_z2
        refine hce_z2.trans (ae_of_all _ fun ω ↦ ?_)
        dsimp only [g2]; rw [m2plScalarFisher_def]; simp only [↓reduceIte, Bool.false_eq_true]; ring
      rw [hWZ2_eq]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hW_sm
          (hWZ2_eq ▸ hξ_mda.integrable_sq r hk) hZ2_int, hce_z2'] with ω hpull hz
      simp only [Pi.mul_apply] at hpull ⊢
      rw [hpull, hz]; dsimp only [W]; ring
    have hall_ce : ∀ᵐ ω ∂P, ∀ r : ℕ, ∀ k < T r, P[fun ω' ↦ ξ r k ω' ^ 2 | ℱ k] ω =
        (T r : ℝ)⁻¹ * (m2plScalarFisher α b (j (k + 1) ω) θ_star * ⟪α (j (k + 1) ω), u⟫_ℝ ^ 2) :=
      ae_all_iff.mpr fun r ↦ (ae_all_iff.mpr fun k : Fin (T r) ↦ hce_step r k.1 k.2).mono
        fun ω hω k hk ↦ hω ⟨k, hk⟩
    have hV_ae : ∀ᵐ ω ∂P,
        Tendsto (fun r ↦ rowPredictableQuadVar ξ (fun _ ↦ ℱ) T (fun _ ↦ P) r ω)
          atTop (𝓝 (v : ℝ)) := by
      filter_upwards [hall_ce, ae_tendsto_inv_smul_m2plCumInfo_at_thetaStar
        hT_pos hUnif hStab hCons] with ω hω_ce hω_info
      have hcont_quad : Continuous (fun M : Matrix ι ι ℝ ↦ ⟪u, M.toEuclideanLin u⟫_ℝ) := by
        have heq : (fun M : Matrix ι ι ℝ ↦ ⟪u, M.toEuclideanLin u⟫_ℝ) =
            fun M ↦ ∑ i : ι, ∑ k : ι, u.ofLp i * (M i k * u.ofLp k) := by
          ext M; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
            Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [heq]
        exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
          continuous_const.mul ((Continuous.matrix_elem continuous_id i k).mul continuous_const)
      have hlim_u := hcont_quad.continuousAt.tendsto.comp hω_info
      have hv_eq : ⟪u, I_infty.toEuclideanLin u⟫_ℝ = (v : ℝ) := by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]; rfl
      rw [hv_eq] at hlim_u
      refine hlim_u.congr fun r ↦ ?_
      dsimp only [Function.comp_def]
      rw [map_smul, LinearMap.smul_apply, real_inner_smul_right,
        inner_toEuclideanLin_m2plCumInfo, sum_Icc_one_eq_sum_range_an, Finset.mul_sum,
        rowPredictableQuadVar_def]
      exact Finset.sum_congr rfl fun k hk ↦ (hω_ce r k (Finset.mem_range.mp hk)).symm
    have ht_meas := tendsto_measureReal_dist_ge_of_tendsto_ae
      (fun r ↦ (integrable_rowPredictableQuadVar ξ (fun _ ↦ ℱ) T (fun _ ↦ P) r).aemeasurable)
      hV_ae hε
    simpa only [Real.dist_eq] using ht_meas
  have hCondL : IsCondLindebergArray ξ (fun _ ↦ ℱ) T (fun _ ↦ P) := by
    rw [isCondLindebergArray_iff]
    intro ε hε δ hδ
    have hrad_lim : Tendsto (fun r ↦ (Real.sqrt (T r : ℝ))⁻¹ * (C_α * ‖u‖)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r ↦ (Real.sqrt (T r : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp hT_top))
      simpa only [zero_mul] using h1.mul_const (C_α * ‖u‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hrad_lim).2 ε hε] with r hr_lt
    have hall0 : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range (T r), P[fun ω' ↦ (ξ r k ω') ^ 2 *
        Set.indicator {ω'' | ε < |ξ r k ω''|} 1 ω' | ℱ k] ω = 0 := by
      have hzero : ∀ k : Fin (T r), P[fun ω' ↦ (ξ r k.1 ω') ^ 2 *
          Set.indicator {ω'' | ε < |ξ r k.1 ω''|} 1 ω' | ℱ k.1] =ᵐ[P] 0 := fun k ↦ by
        have hfn0 : (fun ω' ↦ (ξ r k.1 ω') ^ 2 *
            Set.indicator {ω'' | ε < |ξ r k.1 ω''|} 1 ω') = 0 := by
          ext ω'; simp [not_lt.mpr ((hξ_bdd r k.1 ω').trans hr_lt.le)]
        rw [hfn0, condExp_zero]
      refine (ae_all_iff.mpr hzero).mono fun ω hω ↦ Finset.sum_eq_zero fun k hk ↦
        hω ⟨k, Finset.mem_range.mp hk⟩
    have hnull : P {ω | δ ≤ ∑ k ∈ Finset.range (T r), P[fun ω' ↦ (ξ r k ω') ^ 2 *
        Set.indicator {ω'' | ε < |ξ r k ω''|} 1 ω' | ℱ k] ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hall0)
      intro h0
      simp only [Set.mem_ofPred_eq] at hω
      rw [h0] at hω
      exact not_le_of_gt hδ hω
    simp [Measure.real, hnull]
  exact hξ_sum_eq ▸ (hξ_mda.tendstoInDistribution_sum_of_condLindeberg hV_prob hCondL
    (HasLaw.id (μ := gaussianReal 0 v)))

private def m2plAvgInfoSegment {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)
    (θ_star : EuclideanSpace ℝ ι) (seq : ℕ → J) (t : ℕ)
    (θ_hat : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (t : ℝ)⁻¹ • Matrix.of fun a c ↦
    ∫ u in (0 : ℝ)..1, m2plCumInfo α b seq t (θ_star + u • (θ_hat - θ_star)) a c

private lemma m2plAvgInfoSegment_toEuclideanLin {J ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)
    (θ_star : EuclideanSpace ℝ ι) (seq : ℕ → J) {t : ℕ} (ht : 1 ≤ t)
    (θ_hat : EuclideanSpace ℝ ι) :
    (t : ℝ) • (m2plAvgInfoSegment α b θ_star seq t θ_hat).toEuclideanLin (θ_hat - θ_star) =
      ∫ u in (0 : ℝ)..1,
        (m2plCumInfo α b seq t (θ_star + u • (θ_hat - θ_star))).toEuclideanLin
          (θ_hat - θ_star) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  set v := θ_hat - θ_star
  have hcont_M : Continuous (fun u : ℝ ↦ m2plCumInfo α b seq t (θ_star + u • v)) :=
    (continuous_m2plCumInfo α b seq t).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hint_fn : ∀ a c : ι, IntervalIntegrable
      (fun u : ℝ ↦ m2plCumInfo α b seq t (θ_star + u • v) a c * v c) volume 0 1 := fun a c ↦
    ((Continuous.matrix_elem hcont_M a c).mul continuous_const).intervalIntegrable 0 1
  have hint_vec : IntervalIntegrable
      (fun u : ℝ ↦ (m2plCumInfo α b seq t (θ_star + u • v)).toEuclideanLin v) volume 0 1 := by
    have hlin : Continuous (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin v) :=
      ((LinearMap.applyₗ v).comp ((Matrix.toEuclideanLin
        (m := ι) (n := ι) (𝕜 := ℝ)).toLinearMap)).continuous_of_finiteDimensional
    exact (hlin.comp hcont_M).intervalIntegrable 0 1
  ext a
  simp only [m2plAvgInfoSegment, map_smul, LinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ ht_pos.ne', one_smul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.toLp_apply]
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) a).intervalIntegral_comp_comm hint_vec
  change _ = (EuclideanSpace.proj (𝕜 := ℝ) a)
    (∫ u in (0 : ℝ)..1, (m2plCumInfo α b seq t (θ_star + u • v)).toEuclideanLin v)
  rw [← hproj]
  have h_pt : (fun u : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) a)
      ((m2plCumInfo α b seq t (θ_star + u • v)).toEuclideanLin v)) =
      fun u : ℝ ↦ ∑ c : ι, m2plCumInfo α b seq t (θ_star + u • v) a c * v c := by
    ext u; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [h_pt, intervalIntegral.integral_finsetSum fun c _ ↦ hint_fn a c]
  exact Finset.sum_congr rfl fun c _ ↦ (intervalIntegral.integral_mul_const _ _).symm

private lemma continuous_m2plAvgScalarFisher {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (θ_star : EuclideanSpace ℝ ι) (ja : J) :
    Continuous (fun θ : EuclideanSpace ℝ ι ↦
      ∫ u in (0 : ℝ)..1, m2plScalarFisher α b ja (θ_star + u • (θ - θ_star))) := by
  rw [Metric.continuous_iff]; intro θ ε hε
  by_cases hα0 : ‖α ja‖ = 0
  · refine ⟨1, zero_lt_one, fun θ' _ ↦ ?_⟩
    have h0 : (∫ u in (0 : ℝ)..1, m2plScalarFisher α b ja (θ_star + u • (θ' - θ_star))) =
        ∫ u in (0 : ℝ)..1, m2plScalarFisher α b ja (θ_star + u • (θ - θ_star)) := by
      congr 1; ext u; simp [m2plScalarFisher_def, m2plProb_def, norm_eq_zero.mp hα0]
    simpa [Real.dist_eq, h0] using hε
  · have hα_pos : 0 < ‖α ja‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα0)
    refine ⟨ε / ‖α ja‖, div_pos hε hα_pos, fun θ' hθ' ↦ ?_⟩
    have hint1 : IntervalIntegrable (fun u : ℝ ↦
        m2plScalarFisher α b ja (θ_star + u • (θ' - θ_star))) volume 0 1 :=
      ((continuous_m2plScalarFisher α b ja).comp
        (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun u : ℝ ↦
        m2plScalarFisher α b ja (θ_star + u • (θ - θ_star))) volume 0 1 :=
      ((continuous_m2plScalarFisher α b ja).comp
        (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
    have hdiff_eq : (∫ u in (0 : ℝ)..1, m2plScalarFisher α b ja (θ_star + u • (θ' - θ_star))) -
        (∫ u in (0 : ℝ)..1, m2plScalarFisher α b ja (θ_star + u • (θ - θ_star))) =
        ∫ u in (0 : ℝ)..1, (m2plScalarFisher α b ja (θ_star + u • (θ' - θ_star)) -
          m2plScalarFisher α b ja (θ_star + u • (θ - θ_star))) :=
      (intervalIntegral.integral_sub hint1 hint2).symm
    have hle : |∫ u in (0 : ℝ)..1, (m2plScalarFisher α b ja (θ_star + u • (θ' - θ_star)) -
        m2plScalarFisher α b ja (θ_star + u • (θ - θ_star)))| ≤
        (1 / 4 : ℝ) * ‖α ja‖ * ‖θ' - θ‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        ((intervalIntegral.integral_mono_on zero_le_one (hint1.sub hint2).norm
          intervalIntegrable_const fun u hu ↦ ?_).trans_eq (by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]))
      rw [Real.norm_eq_abs]
      refine (abs_m2plScalarFisher_sub_le α b ja _ _).trans ?_
      have hdiff : (θ_star + u • (θ' - θ_star)) - (θ_star + u • (θ - θ_star)) =
          u • (θ' - θ) := by module
      rw [hdiff, norm_smul, Real.norm_of_nonneg hu.1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hu.2) (by positivity)
    have hdist : ‖θ' - θ‖ < ε / ‖α ja‖ := by simpa [dist_eq_norm] using hθ'
    rw [Real.dist_eq, hdiff_eq]
    calc |∫ u in (0 : ℝ)..1, _| ≤ (1 / 4 : ℝ) * ‖α ja‖ * ‖θ' - θ‖ := hle
      _ ≤ ‖α ja‖ * ‖θ' - θ‖ := by nlinarith [norm_nonneg (α ja), norm_nonneg (θ' - θ)]
      _ < ‖α ja‖ * (ε / ‖α ja‖) := mul_lt_mul_of_pos_left hdist hα_pos
      _ = ε := mul_div_cancel₀ _ hα0

private lemma m2plAvgInfoSegment_apply {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (θ_star : EuclideanSpace ℝ ι)
    (seq : ℕ → J) (t : ℕ) (θ_hat : EuclideanSpace ℝ ι) (a c : ι) :
    m2plAvgInfoSegment α b θ_star seq t θ_hat a c =
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, (α (seq s) a * α (seq s) c) *
        ∫ u in (0 : ℝ)..1, m2plScalarFisher α b (seq s) (θ_star + u • (θ_hat - θ_star)) := by
  simp only [m2plAvgInfoSegment, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, m2plCumInfo_def,
    Matrix.sum_apply, m2plItemInfo_apply]
  congr 1
  have hint : ∀ s ∈ Finset.Icc 1 t, IntervalIntegrable (fun u : ℝ ↦
      m2plScalarFisher α b (seq s) (θ_star + u • (θ_hat - θ_star)) *
        (α (seq s) a * α (seq s) c)) volume 0 1 := fun s _ ↦
    (((continuous_m2plScalarFisher α b (seq s)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).mul
        continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [intervalIntegral.integral_mul_const, mul_comm]

private lemma measurable_m2plAvgInfoSegment {Ω J ι : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (θ_star : EuclideanSpace ℝ ι)
    {j : ℕ → Ω → J} (hj : ∀ s, 1 ≤ s → Measurable[m] (j s))
    {t : ℕ} {θ_hat : Ω → EuclideanSpace ℝ ι} (hθ : Measurable[m] θ_hat) :
    Measurable[m] (fun ω ↦ m2plAvgInfoSegment α b θ_star (j · ω) t (θ_hat ω)) := by
  rw [@Matrix.measurable_iff ι ι ℝ _ Ω m]; intro a c
  have heq : (fun ω ↦ m2plAvgInfoSegment α b θ_star (j · ω) t (θ_hat ω) a c) =
      fun ω ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, (α (j s ω) a * α (j s ω) c) *
        ∫ u in (0 : ℝ)..1, m2plScalarFisher α b (j s ω) (θ_star + u • (θ_hat ω - θ_star)) :=
    funext fun ω ↦ m2plAvgInfoSegment_apply α b θ_star (j · ω) t (θ_hat ω) a c
  rw [heq]
  let _ : MeasurableSpace Ω := m
  refine measurable_const.mul (Finset.measurable_sum _ fun s hs ↦ ?_)
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  exact ((measurable_of_countable (fun ja ↦ α ja a * α ja c)).comp (hj s hs1)).mul
    (measurable_eval_countable_continuous m
      (fun ja θ ↦ ∫ u in (0 : ℝ)..1, m2plScalarFisher α b ja (θ_star + u • (θ - θ_star)))
      (continuous_m2plAvgScalarFisher α b θ_star) (hj s hs1) hθ)

private lemma ae_tendsto_m2plAvgInfoSegment
    {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {α : J → EuclideanSpace ℝ ι} {b : J → ℝ}
    {θ_star : EuclideanSpace ℝ ι} {j : ℕ → Ω → J} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} {I_infty : Matrix ι ι ℝ}
    (hT_pos : ∀ r, 1 ≤ T r) (hUnif : AssUniformBounds α b)
    (hStab : AssInfoStabilization α b P j T θ_hat I_infty)
    (hCons : ∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun r ↦ m2plAvgInfoSegment α b θ_star (j · ω) (T r) (θ_hat (T r) ω))
      atTop (𝓝 I_infty) := by
  obtain ⟨C_α, _, _, _, hα_bdd, _⟩ := assUniformBounds_iff.mp hUnif
  filter_upwards [(assInfoStabilization_iff.mp hStab).2, hCons] with ω hω_stab hω_cons
  have hdiff_zero : Tendsto (fun r ↦
      m2plAvgInfoSegment α b θ_star (j · ω) (T r) (θ_hat (T r) ω) -
        ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ ?_
    rw [Metric.tendsto_nhds]; intro ε hε
    have hnorm_lim : Tendsto (fun r ↦ ‖θ_hat (T r) ω - θ_star‖) atTop (𝓝 0) := by
      simpa only [← dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hω_cons
    have hbound_lim : Tendsto (fun r ↦ (1 / 4 : ℝ) * C_α ^ 3 * ‖θ_hat (T r) ω - θ_star‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hnorm_lim.const_mul ((1 / 4 : ℝ) * C_α ^ 3)
    filter_upwards [(Metric.tendsto_nhds.mp hbound_lim) ε hε] with r hr_bnd
    simp only [Real.dist_eq, Matrix.zero_apply, sub_zero] at hr_bnd ⊢
    have hT_pos_r : (0 : ℝ) < (T r : ℝ) := Nat.cast_pos.mpr (hT_pos r)
    have hint1 : IntervalIntegrable (fun u : ℝ ↦
        m2plCumInfo α b (j · ω) (T r) (θ_star + u • (θ_hat (T r) ω - θ_star)) a c) volume 0 1 :=
      (Continuous.matrix_elem ((continuous_m2plCumInfo α b (j · ω) (T r)).comp
        (continuous_const.add (continuous_id.smul continuous_const))) a c).intervalIntegrable 0 1
    have h_entry : (m2plAvgInfoSegment α b θ_star (j · ω) (T r) (θ_hat (T r) ω) -
        ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))) a c =
        (T r : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1,
          (m2plCumInfo α b (j · ω) (T r) (θ_star + u • (θ_hat (T r) ω - θ_star)) a c -
            m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω) a c) := by
      simp only [m2plAvgInfoSegment, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, ← mul_sub]
      congr 1
      rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hint_sub : IntervalIntegrable (fun u : ℝ ↦
        (m2plCumInfo α b (j · ω) (T r) (θ_star + u • (θ_hat (T r) ω - θ_star)) -
          m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω)) a c) volume 0 1 :=
      hint1.sub intervalIntegrable_const
    have h_int_le : |∫ u in (0 : ℝ)..1,
        (m2plCumInfo α b (j · ω) (T r) (θ_star + u • (θ_hat (T r) ω - θ_star)) a c -
          m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω) a c)| ≤
        (T r : ℝ) * ((1 / 4 : ℝ) * C_α ^ 3 * ‖θ_hat (T r) ω - θ_star‖) := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        ((intervalIntegral.integral_mono_on zero_le_one hint_sub.norm intervalIntegrable_const
          fun u hu ↦ ?_).trans_eq (by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]))
      rw [Real.norm_eq_abs]
      simp only [Matrix.sub_apply, m2plCumInfo_def, Matrix.sum_apply, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s ∈ Finset.Icc 1 (T r),
            |(m2plItemInfo α b (j s ω) (θ_star + u • (θ_hat (T r) ω - θ_star)) -
              m2plItemInfo α b (j s ω) (θ_hat (T r) ω)) a c|
          ≤ ∑ _ ∈ Finset.Icc 1 (T r),
              ((1 / 4 : ℝ) * C_α ^ 3 * ‖θ_hat (T r) ω - θ_star‖) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have hdiff_u : (θ_star + u • (θ_hat (T r) ω - θ_star)) - θ_hat (T r) ω =
                (-(1 - u)) • (θ_hat (T r) ω - θ_star) := by module
            have hnorm_u : ‖(θ_star + u • (θ_hat (T r) ω - θ_star)) - θ_hat (T r) ω‖ ≤
                ‖θ_hat (T r) ω - θ_star‖ := by
              rw [hdiff_u, norm_smul, Real.norm_eq_abs, abs_neg,
                abs_of_nonneg (sub_nonneg.mpr hu.2)]
              exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])
            exact (abs_m2plItemInfo_sub_apply_le α b (j s ω) _ _ a c).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hα_bdd (j s ω)) 3) (by positivity))
                hnorm_u (norm_nonneg _) (by positivity))
        _ = (T r : ℝ) * ((1 / 4 : ℝ) * C_α ^ 3 * ‖θ_hat (T r) ω - θ_star‖) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have hle : |(m2plAvgInfoSegment α b θ_star (j · ω) (T r) (θ_hat (T r) ω) -
        ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))) a c| ≤
        (1 / 4 : ℝ) * C_α ^ 3 * ‖θ_hat (T r) ω - θ_star‖ := by
      rw [h_entry, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos_r.le)]
      calc (T r : ℝ)⁻¹ * |∫ u in (0 : ℝ)..1, _|
          ≤ (T r : ℝ)⁻¹ * ((T r : ℝ) * ((1 / 4 : ℝ) * C_α ^ 3 * ‖θ_hat (T r) ω - θ_star‖)) :=
            mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hT_pos_r.le)
        _ = (1 / 4 : ℝ) * C_α ^ 3 * ‖θ_hat (T r) ω - θ_star‖ := by
            rw [← mul_assoc, inv_mul_cancel₀ hT_pos_r.ne', one_mul]
    exact hle.trans_lt ((le_abs_self _).trans_lt hr_bnd)
  simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hω_stab

open scoped Gradient in
private lemma ae_eventually_m2plAvgInfoSegment_mul_eq
    {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {α : J → EuclideanSpace ℝ ι} {b : J → ℝ} {Θ : Set (EuclideanSpace ℝ ι)}
    {θ_star : EuclideanSpace ℝ ι} {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι}
    (hT_pos : ∀ r, 1 ≤ T r) (hθ_int : θ_star ∈ interior Θ)
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω))
    (hCons : ∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) :
    ∀ᵐ ω ∂P, ∀ᶠ r : ℕ in atTop,
      (m2plAvgInfoSegment α b θ_star (j · ω) (T r) (θ_hat (T r) ω)).toEuclideanLin
        (Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)) =
      (Real.sqrt (T r : ℝ))⁻¹ • ∇ (m2plTotalLogLik α b (j · ω) (Y · ω) (T r)) θ_star := by
  filter_upwards [hCons] with ω hω
  filter_upwards [hω.eventually (isOpen_interior.mem_nhds hθ_int)] with r hr_int
  have hgrad_hat : ∇ (m2plTotalLogLik α b (j · ω) (Y · ω) (T r)) (θ_hat (T r) ω) = 0 :=
    gradient_m2plTotalLogLik_eq_zero_of_isMaxOn_interior α b (j · ω) (Y · ω) (T r)
      (hθ_hat_mle r ω).2 hr_int
  have hftc := m2plTotalLogLik_grad_sub_eq_neg_integral α b (j · ω) (Y · ω) (T r)
    θ_star (θ_hat (T r) ω)
  rw [hgrad_hat, zero_sub, ← m2plAvgInfoSegment_toEuclideanLin α b θ_star (j · ω)
    (hT_pos r) (θ_hat (T r) ω)] at hftc
  have hscore_eq : ∇ (m2plTotalLogLik α b (j · ω) (Y · ω) (T r)) θ_star =
      (T r : ℝ) • (m2plAvgInfoSegment α b θ_star (j · ω) (T r) (θ_hat (T r) ω)).toEuclideanLin
        (θ_hat (T r) ω - θ_star) := by
    simpa only [neg_neg] using congrArg Neg.neg hftc
  have hT_pos_r : (0 : ℝ) < (T r : ℝ) := Nat.cast_pos.mpr (hT_pos r)
  have hsqrt_pos : 0 < Real.sqrt (T r : ℝ) := Real.sqrt_pos.mpr hT_pos_r
  have hsq : (T r : ℝ) = Real.sqrt (T r : ℝ) * Real.sqrt (T r : ℝ) :=
    (Real.mul_self_sqrt hT_pos_r.le).symm
  have hscale : (Real.sqrt (T r : ℝ))⁻¹ * (T r : ℝ) = Real.sqrt (T r : ℝ) := by
    nth_rw 2 [hsq]; rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  rw [hscore_eq, map_smul, smul_smul, hscale]

end Helpers

/-! ### 2. Theorem 4.2 (Parts 2 & 3) and R1/R2 Specializations -/

section AsymptoticNormalityTheorem

/-- **Theorem 4.2, Part 2 (Asymptotic Normality)**: under `AssCompact`, `AssEigenGrowth`,
`AssInfoStabilization`, and `AssUniformBounds`, `√(T r) • (θ_hat (T r) - θ_star)` converges in
distribution to `multivariateGaussian 0 I_infty⁻¹`. -/
theorem m2plMLE_tendstoInDistribution_multivariateGaussian
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {I_infty : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hStab : AssInfoStabilization α b P j T θ_hat I_infty)
    (hUnif : AssUniformBounds α b)
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    TendstoInDistribution
      (fun r ω ↦ Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star))
      atTop (id : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
      (fun _ ↦ P) (multivariateGaussian 0 I_infty⁻¹) := by
  have ⟨hI_pd, _⟩ := assInfoStabilization_iff.mp hStab
  have hθ_int := (assCompact_iff.mp hCompact).2.2.2
  have hCons := m2plMLE_tendsto_ae_of_eigenGrowth hproc hT_top hT_pos hCompact hEigen hUnif
    hθ_hat_mle
  have hScore := m2plScore_tendstoInDistribution_multivariateGaussian hproc hT_top hT_pos hUnif
    hStab hCons
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := fun r ω ↦
    Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := fun r ω ↦
    (Real.sqrt (T r : ℝ))⁻¹ • ∇ (m2plTotalLogLik α b (j · ω) (Y · ω) (T r)) θ_star
  let C : ℕ → Ω → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ := fun r ω ↦
    m2plAvgInfoSegment α b θ_star (j · ω) (T r) (θ_hat (T r) ω)
  have hV_meas : ∀ r, AEMeasurable (V r) P := fun r ↦
    (((hθ_hat_meas r).sub_const θ_star).const_smul (Real.sqrt (T r : ℝ))).aemeasurable
  have hC_meas : ∀ r, AEMeasurable (C r) P := fun r ↦
    (measurable_m2plAvgInfoSegment m0 α b θ_star
      (fun s hs ↦ (hproc s hs).1.mono (ℱ.le (s - 1)) le_rfl) (hθ_hat_meas r)).aemeasurable
  let A₀ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ := (1 : ℝ)⁻¹ • (CFC.sqrt I_infty)⁻¹
  have hcov : A₀ * I_infty * A₀ᵀ = 1 := by
    dsimp only [A₀]
    rw [inv_one, one_smul, hI_pd.inv_cfc_sqrt_transpose, hI_pd.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt]
  have hU_white : TendstoInDistribution
      (fun r ω ↦ ((1 : ℝ)⁻¹ • (CFC.sqrt I_infty)⁻¹).toEuclideanLin (U r ω))
      atTop (id : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
      (fun _ ↦ P) (multivariateGaussian 0 1) :=
    tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae hI_pd.posSemidef hScore
      HasLaw.id (fun _ ↦ aemeasurable_const) (ae_of_all _ fun _ ↦ tendsto_const_nhds)
      (hcov.symm ▸ HasLaw.id)
  have hV_clt := tendstoInDistribution_of_ae_eventually_mul_eq (σ := (1 : ℝ)) zero_lt_one hI_pd
    hV_meas hC_meas (ae_tendsto_m2plAvgInfoSegment hT_pos hUnif hStab hCons)
    (ae_eventually_m2plAvgInfoSegment_mul_eq hT_pos hθ_int hθ_hat_mle hCons)
    hU_white HasLaw.id HasLaw.id
  simpa only [one_pow, one_smul] using hV_clt

section WMSEHelpers

private lemma m2plMLE_norm_pow_four_bound
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_pos : ∀ r, 1 ≤ T r) (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat) (hUnif : AssUniformBounds α b)
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    ∃ M₄ : ℝ, 0 ≤ M₄ ∧ ∃ r₀ : ℕ,
      (∀ r, Integrable (fun ω ↦ ‖Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)‖ ^ 4) P) ∧
      (∀ r ≥ r₀, ∫ ω, ‖Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)‖ ^ 4 ∂P ≤ M₄) := by
  have ⟨_, hΘ_comp, hΘ_conv, hθ_int⟩ := assCompact_iff.mp hCompact
  have ⟨C_α, _, hCα_nn, _, hα_bdd, hb_bdd⟩ := assUniformBounds_iff.mp hUnif
  obtain ⟨m₁, m₂, hm₁_pos, hm₁₂, _, hm_bounds⟩ :=
    exists_m2plScalarFisher_bounds_of_compact α b hΘ_comp hα_bdd hb_bdd
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos hm₁₂
  obtain ⟨c, hc_pos, r₀, hr⟩ := assEigenGrowth_iff.mp hEigen
  let c_lo : ℝ := (m₁ / m₂) * c
  have hclo_pos : 0 < c_lo := by positivity
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := fun r ω ↦
    Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := fun r ω ↦
    (Real.sqrt (T r : ℝ))⁻¹ • ∑ s ∈ Finset.Icc 1 (T r),
      ((if Y s ω then (1 : ℝ) else 0) - m2plProb α b (j s ω) θ_star) • α (j s ω)
  have hV_int : ∀ r, Integrable (fun ω ↦ ‖V r ω‖ ^ 4) P := fun r ↦ by
    obtain ⟨R, hR⟩ := hΘ_comp.isBounded.exists_norm_le
    refine Integrable.of_bound
      (((((hθ_hat_meas r).sub_const θ_star).const_smul (Real.sqrt (T r : ℝ))).norm.pow_const
        4).aestronglyMeasurable)
      ((Real.sqrt (T r : ℝ) * (max R 0 + ‖θ_star‖)) ^ 4) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
    dsimp only [V]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((hR _ (hθ_hat_mle r ω).1).trans (le_max_left _ _)) le_rfl))
      (Real.sqrt_nonneg _)
  refine ⟨(2 / c_lo) ^ 4 * (7 * C_α ^ 4), by positivity, r₀, hV_int, fun r hr0 ↦ ?_⟩
  have hU_mom4 := integral_norm_pow_four_sum_weighted_bernoulli_le hproc
    (measurable_of_countable α).stronglyMeasurable hα_bdd (hT_pos r)
  have hV_le_U : ∀ᵐ ω ∂P, ‖V r ω‖ ^ 4 ≤ (2 / c_lo) ^ 4 * ‖U r ω‖ ^ 4 := by
    filter_upwards [hr r hr0] with ω hω
    have hray : ∀ θ ∈ Θ, ∀ v : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N),
        c_lo * ‖v‖ ^ 2 ≤
          ⟪v, ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ).toEuclideanLin v⟫_ℝ :=
      fun θ hθ v ↦ m2plCumInfo_rayleigh_lower_of_minEigenvalue α b (j · ω) (T r) hω
        hm₁_pos hm₂_pos (fun a ↦ (hm_bounds a (θ_hat (T r) ω) (hθ_hat_mle r ω).1).2)
        (fun a ↦ (hm_bounds a θ hθ).1)
        (fun a ↦ (hm_bounds a (θ_hat (T r) ω) (hθ_hat_mle r ω).1).1)
        (fun a ↦ (hm_bounds a θ hθ).2) v
    have hsc := m2plTotalLogLik_strongConcave_bound_of_rayleigh α b hΘ_conv (j · ω) (Y · ω)
      (hT_pos r) hclo_pos hray (interior_subset hθ_int) (hθ_hat_mle r ω)
    have hT_pos_r : (0 : ℝ) < (T r : ℝ) := Nat.cast_pos.mpr (hT_pos r)
    have hsqrt_pos : 0 < Real.sqrt (T r : ℝ) := Real.sqrt_pos.mpr hT_pos_r
    have hgrad_eq : Real.sqrt (T r : ℝ) * ‖∇ (m2plAvgLogLik α b (j · ω) (Y · ω) (T r)) θ_star‖ =
        ‖U r ω‖ := by
      have hcancel : Real.sqrt (T r : ℝ) * (T r : ℝ)⁻¹ = (Real.sqrt (T r : ℝ))⁻¹ := by
        calc Real.sqrt (T r : ℝ) * (T r : ℝ)⁻¹
            = Real.sqrt (T r : ℝ) * (Real.sqrt (T r : ℝ) * Real.sqrt (T r : ℝ))⁻¹ := by
              rw [Real.mul_self_sqrt hT_pos_r.le]
          _ = (Real.sqrt (T r : ℝ))⁻¹ := by field_simp [hsqrt_pos.ne']
      rw [m2plAvgLogLik_gradient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos_r.le),
        ← mul_assoc, hcancel]
      dsimp only [U]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    have hV_le : ‖V r ω‖ ≤ (2 / c_lo) * ‖U r ω‖ := by
      dsimp only [V]
      rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le, ← hgrad_eq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hsc hsqrt_pos.le
    calc ‖V r ω‖ ^ 4 ≤ ((2 / c_lo) * ‖U r ω‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hV_le 4
      _ = (2 / c_lo) ^ 4 * ‖U r ω‖ ^ 4 := by ring
  have hU_int4 : Integrable (fun ω ↦ (2 / c_lo) ^ 4 * ‖U r ω‖ ^ 4) P := by
    refine Integrable.const_mul (Integrable.of_bound ?_
        (((Real.sqrt (T r : ℝ))⁻¹ * (T r : ℝ) * C_α) ^ 4) (ae_of_all _ fun ω ↦ ?_)) _
    · have hsum_m : Measurable (fun ω ↦ ∑ s ∈ Finset.Icc 1 (T r),
          ((if Y s ω then (1 : ℝ) else 0) - m2plProb α b (j s ω) θ_star) • α (j s ω)) := by
        refine Finset.measurable_sum _ fun s hs ↦ ?_
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hj_m : Measurable (j s) := (hproc s hs1).1.mono (ℱ.le (s - 1)) le_rfl
        have hY_m : Measurable (Y s) := (hproc s hs1).2.1.mono (ℱ.le s) le_rfl
        exact ((measurable_const.ite (hY_m (measurableSet_singleton true)) measurable_const).sub
          ((measurable_of_countable (fun a ↦ m2plProb α b a θ_star)).comp hj_m)).smul
          ((measurable_of_countable α).comp hj_m)
      have hU_m : Measurable (U r) := hsum_m.const_smul (Real.sqrt (T r : ℝ))⁻¹
      exact (hU_m.norm.pow_const 4).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
      dsimp only [U]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
      calc ∑ s ∈ Finset.Icc 1 (T r),
            ‖((if Y s ω then (1 : ℝ) else 0) - m2plProb α b (j s ω) θ_star) • α (j s ω)‖
          ≤ ∑ _ ∈ Finset.Icc 1 (T r), C_α := Finset.sum_le_sum fun s _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact (mul_le_of_le_one_left (norm_nonneg _)
                (abs_boolInd_sub_m2plProb_le_one α b (j s ω) θ_star (Y s ω))).trans
                (hα_bdd (j s ω))
        _ = (T r : ℝ) * C_α := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  calc ∫ ω, ‖V r ω‖ ^ 4 ∂P
      ≤ ∫ ω, (2 / c_lo) ^ 4 * ‖U r ω‖ ^ 4 ∂P := integral_mono_ae (hV_int r) hU_int4 hV_le_U
    _ = (2 / c_lo) ^ 4 * ∫ ω, ‖U r ω‖ ^ 4 ∂P := integral_const_mul _ _
    _ ≤ (2 / c_lo) ^ 4 * (7 * C_α ^ 4) := mul_le_mul_of_nonneg_left hU_mom4 (by positivity)

private lemma wmse_parts_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d_I d_N : ℕ} {t : ℕ} (ht : 1 ≤ t) (δ : ℝ)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} (hθ_meas : Measurable θ_hat)
    (hV_int4 : Integrable (fun ω ↦ ‖Real.sqrt (t : ℝ) • (θ_hat ω - θ_star)‖ ^ 4) P) :
    (t : ℝ) * m2plWMSE P δ θ_hat θ_star =
      ∫ ω, (‖intentionalPart (Real.sqrt (t : ℝ) • (θ_hat ω - θ_star))‖ ^ 2 +
        δ * ‖nuisancePart (Real.sqrt (t : ℝ) • (θ_hat ω - θ_star))‖ ^ 2) ∂P := by
  let V : Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := fun ω ↦
    Real.sqrt (t : ℝ) • (θ_hat ω - θ_star)
  have hV_meas : Measurable V := (hθ_meas.sub_const θ_star).const_smul (Real.sqrt (t : ℝ))
  have hV_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P :=
    ((integrable_const (1 : ℝ)).add hV_int4).mono' (hV_meas.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change ‖V ω‖ ^ 2 ≤ 1 + ‖V ω‖ ^ 4
        nlinarith [sq_nonneg (‖V ω‖ ^ 2 - 1)])
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hI_int : Integrable (fun ω ↦ ‖m2plIntentionalPart (θ_hat ω - θ_star)‖ ^ 2) P := by
    have h_eq : (fun ω ↦ ‖m2plIntentionalPart (θ_hat ω - θ_star)‖ ^ 2) =
        fun ω ↦ (t : ℝ)⁻¹ * ‖intentionalPart (V ω)‖ ^ 2 := by
      ext ω
      have hp : intentionalPart (V ω) =
          Real.sqrt (t : ℝ) • m2plIntentionalPart (θ_hat ω - θ_star) := rfl
      rw [hp, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt ht_pos.le, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
    rw [h_eq]
    refine (hV_sq.const_mul (t : ℝ)⁻¹).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (measurable_const.mul (((((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (EuclideanSpace.proj (Sum.inl i)).continuous)).norm.pow 2).measurable).comp
        hV_meas)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht_pos.le)
      rw [norm_sq_eq_add_parts]; linarith [sq_nonneg ‖nuisancePart (V ω)‖]
  have hN_int : Integrable (fun ω ↦ ‖m2plNuisancePart (θ_hat ω - θ_star)‖ ^ 2) P := by
    have h_eq : (fun ω ↦ ‖m2plNuisancePart (θ_hat ω - θ_star)‖ ^ 2) =
        fun ω ↦ (t : ℝ)⁻¹ * ‖nuisancePart (V ω)‖ ^ 2 := by
      ext ω
      have hp : nuisancePart (V ω) =
          Real.sqrt (t : ℝ) • m2plNuisancePart (θ_hat ω - θ_star) := rfl
      rw [hp, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt ht_pos.le, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
    rw [h_eq]
    refine (hV_sq.const_mul (t : ℝ)⁻¹).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (measurable_const.mul (((((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (EuclideanSpace.proj (Sum.inr i)).continuous)).norm.pow 2).measurable).comp
        hV_meas)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht_pos.le)
      rw [norm_sq_eq_add_parts]; linarith [sq_nonneg ‖intentionalPart (V ω)‖]
  rw [m2plWMSE_def, m2plMSEI_def, m2plMSEN_def, ← integral_const_mul δ,
    ← integral_add hI_int (hN_int.const_mul δ), ← integral_const_mul (t : ℝ)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hp1 : intentionalPart (V ω) = Real.sqrt (t : ℝ) • m2plIntentionalPart (θ_hat ω - θ_star) :=
    rfl
  have hp2 : nuisancePart (V ω) = Real.sqrt (t : ℝ) • m2plNuisancePart (θ_hat ω - θ_star) := rfl
  change (t : ℝ) * (‖m2plIntentionalPart (θ_hat ω - θ_star)‖ ^ 2 +
      δ * ‖m2plNuisancePart (θ_hat ω - θ_star)‖ ^ 2) =
    ‖intentionalPart (V ω)‖ ^ 2 + δ * ‖nuisancePart (V ω)‖ ^ 2
  rw [hp1, hp2, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt ht_pos.le]
  ring

private lemma gaussian_weighted_parts_integral_eq {d_I d_N : ℕ}
    {I_infty : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hI : I_infty.PosDef) (δ : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N),
      (‖intentionalPart x‖ ^ 2 + δ * ‖nuisancePart x‖ ^ 2) ∂(multivariateGaussian 0 I_infty⁻¹) =
      weightedAOptCriterion δ I_infty⁻¹ := by
  have hmean0 : ∫ y : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N), y
      ∂(multivariateGaussian 0 I_infty⁻¹) = 0 := by
    simp
  have hpt : (fun x : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) ↦
        ‖intentionalPart x‖ ^ 2 + δ * ‖nuisancePart x‖ ^ 2) =
      fun x ↦ ⟪(weightSqDiag d_I d_N δ).toEuclideanLin (x - ∫ y, y
        ∂(multivariateGaussian 0 I_infty⁻¹)),
        x - ∫ y, y ∂(multivariateGaussian 0 I_infty⁻¹)⟫_ℝ := by
    ext x; rw [hmean0, sub_zero, real_inner_comm]
    exact norm_sq_add_smul_parts_eq_inner_weightSqDiag δ x
  rw [hpt, TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (multivariateGaussian 0 I_infty⁻¹) IsGaussian.memLp_two_id (weightSqDiag d_I d_N δ),
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hI.inv.posSemidef,
    ← weightedAOptCriterion_eq_trace_mul δ hI.inv.posSemidef]

end WMSEHelpers

/-- **Theorem 4.2, Part 3 (Asymptotic `WMSE_δ`)**: for every `δ ∈ (0, 1]`, under `AssCompact`,
`AssEigenGrowth`, `AssInfoStabilization`, and `AssUniformBounds`,
`(T r) * m2plWMSE P δ (θ_hat (T r)) θ_star → weightedAOptCriterion δ I_infty⁻¹`. -/
theorem m2plMLE_tendsto_wmse
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {I_infty : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hStab : AssInfoStabilization α b P j T θ_hat I_infty)
    (hUnif : AssUniformBounds α b)
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    Tendsto (fun r ↦ (T r : ℝ) * m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star)
      atTop (𝓝 (weightedAOptCriterion δ I_infty⁻¹)) := by
  have hI_pd := (assInfoStabilization_iff.mp hStab).1
  obtain ⟨M₄, _, r₀, hV_int4, hV_mom4⟩ := m2plMLE_norm_pow_four_bound hproc hT_pos hCompact
    hEigen hUnif hθ_hat_meas hθ_hat_mle
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := fun r ω ↦
    Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)
  have hV_meas : ∀ r, Measurable (V r) := fun r ↦
    ((hθ_hat_meas r).sub_const θ_star).const_smul (Real.sqrt (T r : ℝ))
  let g : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → ℝ≥0 := fun x ↦
    ⟨‖intentionalPart x‖ ^ 2 + δ * ‖nuisancePart x‖ ^ 2,
      add_nonneg (sq_nonneg _) (mul_nonneg hδ0.le (sq_nonneg _))⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) ↦ ‖intentionalPart x‖ ^ 2) :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (EuclideanSpace.proj (Sum.inl i)).continuous)).norm.pow 2
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) ↦ ‖nuisancePart x‖ ^ 2) :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (EuclideanSpace.proj (Sum.inr i)).continuous)).norm.pow 2
    exact h1.add (continuous_const.mul h2)
  have hg_le_sq : ∀ x : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N), (g x : ℝ) ≤ ‖x‖ ^ 2 := fun x ↦ by
    change ‖intentionalPart x‖ ^ 2 + δ * ‖nuisancePart x‖ ^ 2 ≤ ‖x‖ ^ 2
    rw [norm_sq_eq_add_parts]; nlinarith [sq_nonneg ‖nuisancePart x‖]
  have hclt := m2plMLE_tendstoInDistribution_multivariateGaussian hproc hT_top hT_pos hCompact
    hEigen hStab hUnif hθ_hat_meas hθ_hat_mle
  let μs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) := fun r ↦
    ProbabilityMeasure.toFiniteMeasure
      ⟨P.map (V r), (Measure.isProbabilityMeasure_map_iff (hV_meas r).aemeasurable).mpr
        inferInstance⟩
  let μ : FiniteMeasure (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :=
    ProbabilityMeasure.toFiniteMeasure ⟨multivariateGaussian 0 I_infty⁻¹, inferInstance⟩
  have hμs_lim : Tendsto μs atTop (𝓝 μ) := by
    change Tendsto (ProbabilityMeasure.toFiniteMeasure ∘ fun r ↦
        ⟨P.map (V r), (Measure.isProbabilityMeasure_map_iff (hV_meas r).aemeasurable).mpr
          inferInstance⟩) atTop (𝓝 μ)
    simpa only [μ, Measure.map_id] using
      (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hclt.tendsto
  have hsq_bnd : ∀ᶠ r in atTop,
      ∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(μs r : Measure _) ≤ (M₄.toNNReal : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop r₀] with r hr0
    have hmap_eq : (μs r : Measure _) = P.map (V r) := rfl
    rw [hmap_eq, lintegral_map ((hg_cont.measurable.coe_nnreal_ennreal).pow_const 2) (hV_meas r)]
    have hle_ofReal : ∫⁻ ω, (g (V r ω) : ℝ≥0∞) ^ 2 ∂P ≤ ∫⁻ ω, ENNReal.ofReal (‖V r ω‖ ^ 4) ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      rw [← ENNReal.coe_pow, ENNReal.ofReal_eq_coe_nnreal (pow_nonneg (norm_nonneg _) 4),
        ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_pow]
      calc (g (V r ω) : ℝ) ^ 2 ≤ (‖V r ω‖ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (g (V r ω)).2 (hg_le_sq (V r ω)) 2
        _ = ‖V r ω‖ ^ 4 := by ring
    refine hle_ofReal.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hV_int4 r) (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hV_mom4 r hr0)
  have hlin := TauCeti.tendsto_lintegral_of_sq_bound hg_cont hμs_lim hsq_bnd
  have hμ_int : Integrable (fun x : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) ↦ (g x : ℝ))
      (multivariateGaussian 0 I_infty⁻¹) := by
    have hnorm2 : Integrable (fun x : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) ↦ ‖x‖ ^ 2)
        (multivariateGaussian 0 I_infty⁻¹) :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
    refine hnorm2.mono' (continuous_subtype_val.comp hg_cont).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (g x))]
    exact hg_le_sq x
  have hfinite : ∫⁻ x, (g x : ℝ≥0∞) ∂(multivariateGaussian 0 I_infty⁻¹) ≠ ⊤ := by
    have hfi := hμ_int.hasFiniteIntegral.ne
    convert hfi using 2
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg (g x)),
      ENNReal.ofReal_coe_nnreal]
  have hreal := (ENNReal.continuousAt_toReal hfinite).tendsto.comp hlin
  have h_lhs : ∀ r, (T r : ℝ) * m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star =
      (∫⁻ x, (g x : ℝ≥0∞) ∂(μs r : Measure _)).toReal := fun r ↦ by
    rw [wmse_parts_integral_eq (hT_pos r) δ (hθ_hat_meas r) (hV_int4 r)]
    have hmap_eq : (μs r : Measure _) = P.map (V r) :=
      (ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure _).trans
        (ProbabilityMeasure.coe_mk _ _)
    have h_it := integral_toReal (μ := P) (f := fun a ↦ (g (V r a) : ℝ≥0∞))
      (hg_cont.measurable.coe_nnreal_ennreal.comp (hV_meas r)).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)
    rw [hmap_eq, lintegral_map hg_cont.measurable.coe_nnreal_ennreal (hV_meas r), ← h_it]
    rfl
  have h_rhs : (∫⁻ x, (g x : ℝ≥0∞) ∂(multivariateGaussian 0 I_infty⁻¹)).toReal =
      weightedAOptCriterion δ I_infty⁻¹ := by
    have h_it := integral_toReal (μ := multivariateGaussian 0 I_infty⁻¹)
      (f := fun x ↦ (g x : ℝ≥0∞)) hg_cont.measurable.coe_nnreal_ennreal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)
    rw [← h_it]
    exact gaussian_weighted_parts_integral_eq hI_pd δ
  have hres := hreal.congr' (Eventually.of_forall fun r ↦ (h_lhs r).symm)
  change Tendsto (fun r ↦ (T r : ℝ) * m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star) atTop
    (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂(multivariateGaussian 0 I_infty⁻¹)).toReal) at hres
  rwa [h_rhs] at hres

/-- **Theorem 4.2, Part 3 (`\eqref{e:wa-optimal}` specialization)**: asymptotic `WMSE_δ` under
the weighted A-optimal item-selection rule `IsWeightedAOptSelection`. -/
theorem m2plMLE_tendsto_wmse_of_weightedAOpt
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {pool : Set J} {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {I_infty : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hWA : IsWeightedAOptSelection α b δ pool j θ_hat)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hStab : AssInfoStabilization α b P j T θ_hat I_infty)
    (hUnif : AssUniformBounds α b)
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    (∀ t, 1 ≤ t → ∀ ω, j t ω ∈ pool) ∧
      Tendsto (fun r ↦ (T r : ℝ) * m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star)
        atTop (𝓝 (weightedAOptCriterion δ I_infty⁻¹)) :=
  ⟨fun t ht ω ↦ ((isWeightedAOptSelection_iff.mp hWA) t ht ω).1.1,
    m2plMLE_tendsto_wmse hδ0 hδ1 hproc hT_top hT_pos hCompact hEigen hStab hUnif
      hθ_hat_meas hθ_hat_mle⟩

/-- **R1 Feasibility Specialization of Theorem 4.2**: under `AssR1` with `M` item types
(`α = α₀ ∘ τ`, `b = b₀ ∘ τ`), `AssUniformBounds` is deduced automatically and test-length
feasibility `T r ≤ J_size r / M` holds alongside consistency, asymptotic normality, and
asymptotic `WMSE_δ`. -/
theorem m2plMLE_normality_r1
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N M : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    (τ : J → Fin M) (α₀ : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b₀ : Fin M → ℝ)
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    (hα : α = α₀ ∘ τ) (hb : b = b₀ ∘ τ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {J_size T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {I_infty : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hR1 : AssR1 M J_size T)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hStab : AssInfoStabilization α b P j T θ_hat I_infty)
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    (∀ r, T r ≤ J_size r / M) ∧
    (∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) ∧
    TendstoInDistribution
      (fun r ω ↦ Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star))
      atTop (id : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
      (fun _ ↦ P) (multivariateGaussian 0 I_infty⁻¹) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Tendsto (fun r ↦ (T r : ℝ) * m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star)
        atTop (𝓝 (weightedAOptCriterion δ I_infty⁻¹))) := by
  have hUnif := assUniformBounds_of_finiteTypes τ α₀ b₀ hα hb
  exact ⟨fun r ↦ hR1.testLength_le_div r,
    m2plMLE_tendsto_ae_of_eigenGrowth hproc hT_top hT_pos hCompact hEigen hUnif hθ_hat_mle,
    m2plMLE_tendstoInDistribution_multivariateGaussian hproc hT_top hT_pos hCompact hEigen
      hStab hUnif hθ_hat_meas hθ_hat_mle,
    fun δ hδ0 hδ1 ↦ m2plMLE_tendsto_wmse (δ := δ) hδ0 hδ1 hproc hT_top hT_pos hCompact hEigen
      hStab hUnif hθ_hat_meas hθ_hat_mle⟩

/-- **R2 Feasibility Specialization of Theorem 4.2**: under `AssR2`, test-length feasibility
`T r ≤ J_size r` holds alongside consistency, asymptotic normality, and asymptotic `WMSE_δ`. -/
theorem m2plMLE_normality_r2
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {J_size T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {I_infty : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hR2 : AssR2 J_size T)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hStab : AssInfoStabilization α b P j T θ_hat I_infty)
    (hUnif : AssUniformBounds α b)
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    (∀ r, T r ≤ J_size r) ∧
    (∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) ∧
    TendstoInDistribution
      (fun r ω ↦ Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star))
      atTop (id : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
      (fun _ ↦ P) (multivariateGaussian 0 I_infty⁻¹) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Tendsto (fun r ↦ (T r : ℝ) * m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star)
        atTop (𝓝 (weightedAOptCriterion δ I_infty⁻¹))) :=
  ⟨fun r ↦ hR2.testLength_le_poolSize r,
    m2plMLE_tendsto_ae_of_eigenGrowth hproc hT_top hT_pos hCompact hEigen hUnif hθ_hat_mle,
    m2plMLE_tendstoInDistribution_multivariateGaussian hproc hT_top hT_pos hCompact hEigen
      hStab hUnif hθ_hat_meas hθ_hat_mle,
    fun δ hδ0 hδ1 ↦ m2plMLE_tendsto_wmse (δ := δ) hδ0 hδ1 hproc hT_top hT_pos hCompact hEigen
      hStab hUnif hθ_hat_meas hθ_hat_mle⟩

end AsymptoticNormalityTheorem

/-! ### 3. Remarks 4.5 & 4.6: Plug-In Inference and Variable-Length Stopping Time -/

section Remarks45And46

private lemma measurable_m2plCumInfo_eval {Ω J ι : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)
    {t : ℕ} {j : ℕ → Ω → J} (hj : ∀ s ∈ Finset.Icc 1 t, Measurable[m] (j s))
    {θ : Ω → EuclideanSpace ℝ ι} (hθ : Measurable[m] θ) :
    Measurable[m] (fun ω ↦ m2plCumInfo α b (j · ω) t (θ ω)) := by
  rw [@Matrix.measurable_iff ι ι ℝ _ Ω m]; intro a c
  have heq : (fun ω ↦ m2plCumInfo α b (j · ω) t (θ ω) a c) =
      fun ω ↦ ∑ s ∈ Finset.Icc 1 t, m2plItemInfo α b (j s ω) (θ ω) a c := by
    ext ω; simp [m2plCumInfo_def, Matrix.sum_apply]
  rw [heq]
  let _ : MeasurableSpace Ω := m
  exact Finset.measurable_sum _ fun s hs ↦
    measurable_eval_countable_continuous m (fun ja θ₀ ↦ m2plItemInfo α b ja θ₀ a c)
      (fun ja ↦ Continuous.matrix_elem (continuous_m2plItemInfo α b ja) a c) (hj s hs) hθ

/-- **Remark 4.6 (Plug-in studentized asymptotic normality)**: substituting the empirical scaled
Fisher information `(T r)⁻¹ • Λ_{T r}(θ_hat (T r))` for `I_infty` yields
`√((T r)⁻¹ • Λ_{T r}(θ_hat (T r))) • (√(T r) • (θ_hat (T r) - θ_star)) → N(0, I)` in
distribution. -/
theorem m2plMLE_plugin_tendstoInDistribution_stdGaussian
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {I_infty : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hStab : AssInfoStabilization α b P j T θ_hat I_infty)
    (hUnif : AssUniformBounds α b)
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    TendstoInDistribution
      (fun r ω ↦ (CFC.sqrt ((T r : ℝ)⁻¹ •
        m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))).toEuclideanLin
          (Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)))
      atTop (id : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
      (fun _ ↦ P) (multivariateGaussian 0 1) := by
  have ⟨hI_pd, hStab_lim⟩ := assInfoStabilization_iff.mp hStab
  have hθ_int := (assCompact_iff.mp hCompact).2.2.2
  have hCons := m2plMLE_tendsto_ae_of_eigenGrowth hproc hT_top hT_pos hCompact hEigen hUnif
    hθ_hat_mle
  have hScore := m2plScore_tendstoInDistribution_multivariateGaussian hproc hT_top hT_pos hUnif
    hStab hCons
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := fun r ω ↦
    Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star)
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := fun r ω ↦
    (Real.sqrt (T r : ℝ))⁻¹ • ∇ (m2plTotalLogLik α b (j · ω) (Y · ω) (T r)) θ_star
  let C : ℕ → Ω → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ := fun r ω ↦
    m2plAvgInfoSegment α b θ_star (j · ω) (T r) (θ_hat (T r) ω)
  let M_hat : ℕ → Ω → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ := fun r ω ↦
    (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω)
  have hV_meas : ∀ r, AEMeasurable (V r) P := fun r ↦
    (((hθ_hat_meas r).sub_const θ_star).const_smul (Real.sqrt (T r : ℝ))).aemeasurable
  have hC_meas : ∀ r, AEMeasurable (C r) P := fun r ↦
    (measurable_m2plAvgInfoSegment m0 α b θ_star
      (fun s hs ↦ (hproc s hs).1.mono (ℱ.le (s - 1)) le_rfl) (hθ_hat_meas r)).aemeasurable
  have hM_hat_meas : ∀ r, AEMeasurable (M_hat r) P := fun r ↦
    ((measurable_m2plCumInfo_eval m0 α b (t := T r)
      (fun s hs ↦ (hproc s (Finset.mem_Icc.mp hs).1).1.mono (ℱ.le (s - 1)) le_rfl)
      (hθ_hat_meas r)).const_smul (T r : ℝ)⁻¹).aemeasurable
  have hM_hat_herm : ∀ᵐ ω ∂P, ∀ᶠ r : ℕ in atTop, (M_hat r ω).IsHermitian :=
    ae_of_all _ fun ω ↦ Eventually.of_forall fun r ↦
      (m2plCumInfo_isHermitian α b (j · ω) (T r) (θ_hat (T r) ω)).smul (star_trivial _)
  let A₀ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ := (1 : ℝ)⁻¹ • (CFC.sqrt I_infty)⁻¹
  have hcov : A₀ * I_infty * A₀ᵀ = 1 := by
    dsimp only [A₀]
    rw [inv_one, one_smul, hI_pd.inv_cfc_sqrt_transpose, hI_pd.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt]
  have hU_white : TendstoInDistribution
      (fun r ω ↦ ((1 : ℝ)⁻¹ • (CFC.sqrt I_infty)⁻¹).toEuclideanLin (U r ω))
      atTop (id : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
      (fun _ ↦ P) (multivariateGaussian 0 1) :=
    tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae hI_pd.posSemidef hScore
      HasLaw.id (fun _ ↦ aemeasurable_const) (ae_of_all _ fun _ ↦ tendsto_const_nhds)
      (hcov.symm ▸ HasLaw.id)
  have hplug := tendstoInDistribution_inv_sigma_sqrt_hat_of_ae_eventually_mul_eq (σ := (1 : ℝ))
    zero_lt_one hI_pd hV_meas hC_meas (ae_tendsto_m2plAvgInfoSegment hT_pos hUnif hStab hCons)
    (ae_eventually_m2plAvgInfoSegment_mul_eq hT_pos hθ_int hθ_hat_mle hCons)
    hU_white HasLaw.id hM_hat_meas hM_hat_herm hStab_lim
  simpa only [inv_one, one_smul] using hplug

/-- Plug-in finite-sample weighted MSE estimate (`\label{rem:variable}`):
`\widehat{WMSE}_δ(θ̂_t) = t⁻¹ * (tr((I_hat_t⁻¹)_{II}) + δ * tr((I_hat_t⁻¹)_{NN}))`,
where `I_hat_t = t⁻¹ • Λ_t(θ̂_t)`. -/
def m2plVarLengthEstWMSE {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (seq : ℕ → J) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (δ : ℝ) : ℝ :=
  let I_hat := (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ
  (t : ℝ)⁻¹ * ((I_hat⁻¹).toBlocks₁₁.trace + δ * (I_hat⁻¹).toBlocks₂₂.trace)

theorem m2plVarLengthEstWMSE_def {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (seq : ℕ → J) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (δ : ℝ) :
    m2plVarLengthEstWMSE α b seq t θ δ =
      let I_hat := (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ
      (t : ℝ)⁻¹ * ((I_hat⁻¹).toBlocks₁₁.trace + δ * (I_hat⁻¹).toBlocks₂₂.trace) := rfl

theorem m2plVarLengthEstWMSE_eq_weightedAOpt {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (seq : ℕ → J) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (δ : ℝ)
    (hpd : ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ).PosDef) :
    m2plVarLengthEstWMSE α b seq t θ δ =
      (t : ℝ)⁻¹ * weightedAOptCriterion δ ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ)⁻¹ := by
  rw [m2plVarLengthEstWMSE_def, weightedAOptCriterion_eq_trace_blocks δ hpd.inv.posSemidef]

/-- Variable-length MCAT stopping time (`\label{rem:variable}`):
`T_{δ, τ} = inf {t ≥ 1 : I_hat_t.PosDef ∧ \widehat{WMSE}_δ(θ̂_t) ≤ τ}` in `WithTop ℕ`. -/
def m2plStoppingTime {Ω J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (j : ℕ → Ω → J) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (δ τ : ℝ) : Ω → WithTop ℕ :=
  hittingAfter
    (fun (t : ℕ) ω ↦ if 1 ≤ t then ((t : ℝ)⁻¹ • m2plCumInfo α b (j · ω) t (θ_hat t ω),
      m2plVarLengthEstWMSE α b (j · ω) t (θ_hat t ω) δ) else (0, τ + 1))
    {p | p.1.PosDef ∧ p.2 ≤ τ} 1

theorem m2plStoppingTime_def {Ω J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (j : ℕ → Ω → J) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (δ τ : ℝ) :
    m2plStoppingTime α b j θ_hat δ τ =
      hittingAfter
        (fun (t : ℕ) ω ↦ if 1 ≤ t then ((t : ℝ)⁻¹ • m2plCumInfo α b (j · ω) t (θ_hat t ω),
          m2plVarLengthEstWMSE α b (j · ω) t (θ_hat t ω) δ) else (0, τ + 1))
        {p | p.1.PosDef ∧ p.2 ≤ τ} 1 := rfl

theorem m2plStoppingTime_le_iff {Ω J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (j : ℕ → Ω → J) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (δ τ : ℝ) (i : ℕ) (ω : Ω) :
    m2plStoppingTime α b j θ_hat δ τ ω ≤ i ↔
      ∃ t ∈ Set.Icc 1 i,
        ((t : ℝ)⁻¹ • m2plCumInfo α b (j · ω) t (θ_hat t ω)).PosDef ∧
          m2plVarLengthEstWMSE α b (j · ω) t (θ_hat t ω) δ ≤ τ := by
  rw [m2plStoppingTime_def]
  refine hittingAfter_le_iff.trans ?_
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  simp [ht.1]

/-- **Remark 4.5 (`isStoppingTime_m2plStoppingTime`)**: `T_{δ, τ}` is an `ℱ`-stopping time
whenever `θ_hat` is adapted (`Measurable[ℱ t] (θ_hat t)` for `1 ≤ t`). -/
theorem isStoppingTime_m2plStoppingTime
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ}
    {ℱ : Filtration ℕ m0}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (j : ℕ → Ω → J) (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (hj : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s))
    (hθ : ∀ t, 1 ≤ t → Measurable[ℱ t] (θ_hat t))
    (δ τ : ℝ) :
    IsStoppingTime ℱ (m2plStoppingTime α b j θ_hat δ τ) := by
  have hS_meas : MeasurableSet
      {p : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ × ℝ | p.1.PosDef ∧ p.2 ≤ τ} :=
    (TauCeti.measurableSet_setOfPred_posDef.preimage measurable_fst).inter
      (measurableSet_Iic.preimage measurable_snd)
  rw [m2plStoppingTime_def]
  refine Adapted.isStoppingTime_hittingAfter (f := ℱ) ?_ hS_meas
  intro t
  by_cases ht : 1 ≤ t
  · have hm_cum : Measurable[ℱ t] (fun ω ↦ m2plCumInfo α b (j · ω) t (θ_hat t ω)) :=
      measurable_m2plCumInfo_eval (ℱ t) α b (t := t)
        (fun s hs ↦ by
          have hle : s - 1 ≤ t := by have := (Finset.mem_Icc.mp hs).2; omega
          exact (hj s (Finset.mem_Icc.mp hs).1).mono (ℱ.mono hle) le_rfl)
        (hθ t ht)
    have hI_meas : Measurable[ℱ t]
        (fun ω ↦ (t : ℝ)⁻¹ • m2plCumInfo α b (j · ω) t (θ_hat t ω)) := by
      let _ : MeasurableSpace Ω := ℱ t
      exact hm_cum.const_smul (t : ℝ)⁻¹
    have hM_toBlocks11 : Continuous (fun M : Matrix (Fin d_I ⊕ Fin d_N)
        (Fin d_I ⊕ Fin d_N) ℝ ↦ M.toBlocks₁₁.trace) := by
      unfold Matrix.trace Matrix.toBlocks₁₁; fun_prop
    have hM_toBlocks22 : Continuous (fun M : Matrix (Fin d_I ⊕ Fin d_N)
        (Fin d_I ⊕ Fin d_N) ℝ ↦ M.toBlocks₂₂.trace) := by
      unfold Matrix.trace Matrix.toBlocks₂₂; fun_prop
    have hW_meas : Measurable[ℱ t]
        (fun ω ↦ m2plVarLengthEstWMSE α b (j · ω) t (θ_hat t ω) δ) := by
      let _ : MeasurableSpace Ω := ℱ t
      have hinv : Measurable (fun ω ↦ ((t : ℝ)⁻¹ • m2plCumInfo α b (j · ω) t (θ_hat t ω))⁻¹) :=
        TauCeti.measurable_matrix_inv.comp hI_meas
      exact measurable_const.mul ((hM_toBlocks11.measurable.comp hinv).add
        (measurable_const.mul (hM_toBlocks22.measurable.comp hinv)))
    have hproc_eq : (fun ω ↦ if 1 ≤ t then ((t : ℝ)⁻¹ • m2plCumInfo α b (j · ω) t (θ_hat t ω),
        m2plVarLengthEstWMSE α b (j · ω) t (θ_hat t ω) δ) else (0, τ + 1)) = fun ω ↦
        ((t : ℝ)⁻¹ • m2plCumInfo α b (j · ω) t (θ_hat t ω),
          m2plVarLengthEstWMSE α b (j · ω) t (θ_hat t ω) δ) := by
      ext ω <;> simp [ht]
    dsimp only; rw [hproc_eq]
    let _ : MeasurableSpace Ω := ℱ t
    exact hI_meas.prodMk hW_meas
  · have hproc_eq : (fun ω ↦ if 1 ≤ t then ((t : ℝ)⁻¹ • m2plCumInfo α b (j · ω) t (θ_hat t ω),
        m2plVarLengthEstWMSE α b (j · ω) t (θ_hat t ω) δ) else (0, τ + 1)) =
        fun _ ↦ (0, τ + 1) := by
      ext ω <;> simp [ht]
    dsimp only; rw [hproc_eq]
    let _ : MeasurableSpace Ω := ℱ t
    exact measurable_const

/-- **Remark 4.5 (`ae_ne_top_m2plStoppingTime`)**: under `AssEigenGrowth`, `T_{δ, τ} < ∞` almost
surely for every threshold `τ > 0` and weight `δ ∈ [0, 1]`. -/
theorem ae_ne_top_m2plStoppingTime
    {Ω J : Type*} {m0 : MeasurableSpace Ω} {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (j : ℕ → Ω → J) {T : ℕ → ℕ}
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    {δ τ : ℝ} (hδ0 : 0 ≤ δ) (hτ : 0 < τ) :
    ∀ᵐ ω ∂P, m2plStoppingTime α b j θ_hat δ τ ω ≠ ⊤ := by
  obtain ⟨c, hc_pos, r₀, hr⟩ := assEigenGrowth_iff.mp hEigen
  let bound : ℝ := ((d_I : ℝ) + δ * (d_N : ℝ)) * c⁻¹
  have hbound_nn : 0 ≤ bound := by positivity
  have h_lim : Tendsto (fun r ↦ (T r : ℝ)⁻¹ * bound) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ (T r : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hT_top)
    simpa only [zero_mul] using h1.mul_const bound
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp ((tendsto_order.mp h_lim).2 τ hτ)
  let r := max r₀ r₁
  filter_upwards [hr r (le_max_left _ _)] with ω hω
  rw [m2plStoppingTime_def, ne_eq, hittingAfter_eq_top_iff]
  push Not
  obtain ⟨hpd, htr1, htr2⟩ := m2plCumInfo_posDef_and_inv_trace_blocks_le α b (j · ω) (T r)
    (θ_hat (T r) ω) hc_pos hω
  refine ⟨T r, hT_pos r, ?_⟩
  simp only [Set.mem_ofPred_eq, hT_pos r, ↓reduceIte, hpd, true_and]
  have hwmse_le : m2plVarLengthEstWMSE α b (j · ω) (T r) (θ_hat (T r) ω) δ ≤
      (T r : ℝ)⁻¹ * bound := by
    rw [m2plVarLengthEstWMSE_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc _ ≤ (d_I : ℝ) * c⁻¹ + δ * ((d_N : ℝ) * c⁻¹) :=
          add_le_add htr1 (mul_le_mul_of_nonneg_left htr2 hδ0)
      _ = bound := by dsimp [bound]; ring
  exact hwmse_le.trans (hr₁ r (le_max_right _ _)).le

end Remarks45And46

end Papers.arxiv_2608_00201

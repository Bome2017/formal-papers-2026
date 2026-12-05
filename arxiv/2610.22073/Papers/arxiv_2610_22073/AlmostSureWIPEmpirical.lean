module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22073.AlmostSureWIPBase

import PaperLib.Probability.FunctionalLimit.Modulus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Independence.InfinitePi

/-!
# Empirical ASWIP Convergence for Rescaled Glued Brownian Motion

Proves the test-function almost sure weak invariance principle (`brownian_aswip_test_fun`) for
bounded Lipschitz functionals of `brownianScaled` and upgrades it via Prokhorov tightness and
characteristic functions to weak empirical convergence (`ae_tendsto_brownianScaled_empiricalProb`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace Papers.arxiv_2610_22073

private lemma log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)

/-! ### 5. Test-Function ASWIP for Rescaled Glued Brownian Motion -/

section BrownianASWIPTestFun

private lemma hasLaw_brownianScaled {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (brownianScaled k) stdWienerMeasure stdWienerInfinitePi := by
  let B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ (Real.sqrt k)⁻¹ * gluedWienerProcess ((k : ℝ≥0) * t) ω
  have hB_cont (ω : ℕ → C(unitInterval, ℝ)) : Continuous (fun t : ℝ≥0 ↦ B t ω) :=
    continuous_const.mul
      ((continuous_gluedWienerProcess ω).comp (continuous_const.mul continuous_id))
  have hB_gauss : IsGaussianProcess B stdWienerInfinitePi := ⟨fun I ↦ by
    let L : (I.image ((k : ℝ≥0) * ·) → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun := fun x i ↦ (Real.sqrt k)⁻¹ * x ⟨(k : ℝ≥0) * i.1, Finset.mem_image_of_mem _ i.2⟩
        map_add' := fun x y ↦ by ext i; simp [mul_add]
        map_smul' := fun c x ↦ by ext i; simp; ring }
    have hG := (isWienerMeasure_wienerMeasure 1).isGaussianProcess_gluedWienerProcess.hasGaussianLaw
      (I.image ((k : ℝ≥0) * ·))
    rw [← stdWienerInfinitePi_def] at hG
    exact (hG.map L).congr (.of_forall fun ω ↦ by ext i; simp [L, B])⟩
  have hB_mean (t : ℝ≥0) : ∫ ω, B t ω ∂stdWienerInfinitePi = 0 := by
    simp [B, integral_const_mul, (hasLaw_gluedWienerProcess ((k : ℝ≥0) * t)).integral_eq,
      integral_id_gaussianReal]
  have hB_cov (s t : ℝ≥0) (hst : s ≤ t) : cov[B s, B t; stdWienerInfinitePi] = (s : ℝ) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hcov := (isWienerMeasure_wienerMeasure 1).covariance_gluedWienerProcess_of_le
      (mul_le_mul_right hst (k : ℝ≥0))
    rw [← stdWienerInfinitePi_def] at hcov
    change cov[fun ω ↦ (Real.sqrt k)⁻¹ * gluedWienerProcess ((k : ℝ≥0) * s) ω,
      fun ω ↦ (Real.sqrt k)⁻¹ * gluedWienerProcess ((k : ℝ≥0) * t) ω; stdWienerInfinitePi] = s
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
    simp only [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast]
    rw [← mul_assoc, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hk_pos.le]
    field_simp [hk_pos.ne']
  rw [show brownianScaled k = unitIntervalRestrict B hB_cont from by
    ext ω t; simp only [brownianScaled_apply, unitIntervalRestrict_apply, B]; congr 2]
  exact hasLaw_unitIntervalRestrict_stdWienerMeasure
    (hB_gauss.isPreBrownianReal_of_covariance hB_mean hB_cov) hB_cont

private def brownianTail (j k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := (Real.sqrt k)⁻¹ *
    (gluedWienerProcess (max (j : ℝ≥0) ((k : ℝ≥0) * unitInterval.toNNReal t)) ω -
      gluedWienerProcess (j : ℝ≥0) ω)
  continuous_toFun := continuous_const.mul (((continuous_gluedWienerProcess ω).comp
    (continuous_const.max (continuous_const.mul unitInterval.toNNReal_continuous))).sub
    continuous_const)

private lemma brownianTail_apply (j k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) (t : unitInterval) :
    brownianTail j k ω t = (Real.sqrt k)⁻¹ *
      (gluedWienerProcess (max (j : ℝ≥0) ((k : ℝ≥0) * unitInterval.toNNReal t)) ω -
        gluedWienerProcess (j : ℝ≥0) ω) := rfl

lemma measurable_brownianScaled (k : ℕ) : Measurable (brownianScaled k) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun _ _ ↦
    (measurable_gluedWienerProcess _).const_mul _

private lemma measurable_brownianTail (j k : ℕ) : Measurable (brownianTail j k) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun _ _ ↦
    ((measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _)).const_mul _

private lemma gluedWienerProcess_eq_trunc_lt {j : ℕ} {t : ℝ≥0} (ht : t ≤ (j : ℝ≥0))
    (ω : ℕ → C(unitInterval, ℝ)) :
    gluedWienerProcess t ω = gluedWienerProcess t (fun r ↦ if r < j then ω r else 0) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [gluedWienerProcess_natCast, gluedWienerProcess_natCast]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr]
  · have hfl : ⌊(t : ℝ)⌋₊ < j := (Nat.floor_lt t.coe_nonneg).mpr (by exact_mod_cast hlt)
    rw [gluedWienerProcess_def, gluedWienerProcess_def]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun r hr ↦ by
      simp [(Finset.mem_range.mp hr).trans hfl]) (by simp [hfl])

private lemma gluedWienerProcess_sub_eq_trunc_ge {j : ℕ} {u : ℝ≥0} (hu : (j : ℝ≥0) ≤ u)
    (ω : ℕ → C(unitInterval, ℝ)) :
    gluedWienerProcess u ω - gluedWienerProcess (j : ℝ≥0) ω =
      gluedWienerProcess u (fun r ↦ if j ≤ r then ω r else 0) -
        gluedWienerProcess (j : ℝ≥0) (fun r ↦ if j ≤ r then ω r else 0) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp
  · have hj_fl : j ≤ ⌊(u : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast hlt.le)
    have hexpand (η : ℕ → C(unitInterval, ℝ)) :
        gluedWienerProcess u η - gluedWienerProcess (j : ℝ≥0) η =
          ∑ r ∈ Finset.Ico j ⌊(u : ℝ)⌋₊, (η r 1 - η r 0) +
            (η ⌊(u : ℝ)⌋₊ ⟨(u : ℝ) - (⌊(u : ℝ)⌋₊ : ℝ),
              ⟨sub_nonneg.mpr (Nat.floor_le u.coe_nonneg),
                sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (u : ℝ)).le⟩⟩ - η ⌊(u : ℝ)⌋₊ 0) := by
      rw [gluedWienerProcess_def u η, gluedWienerProcess_natCast j η]
      linarith [Finset.sum_range_add_sum_Ico (fun r ↦ η r 1 - η r 0) hj_fl]
    rw [hexpand ω, hexpand (fun r ↦ if j ≤ r then ω r else 0)]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun r hr ↦ by
      simp [(Finset.mem_Ico.mp hr).1]) (by simp [hj_fl])

private lemma indepFun_brownianScaled_brownianTail (j k : ℕ) :
    IndepFun (brownianScaled j) (brownianTail j k) stdWienerInfinitePi := by
  let Φ₁ : (↥(Set.Iio j) → C(unitInterval, ℝ)) → C(unitInterval, ℝ) :=
    fun η ↦ brownianScaled j (fun r ↦ if hr : r < j then η ⟨r, hr⟩ else 0)
  let Φ₂ : (↥(Set.Ici j) → C(unitInterval, ℝ)) → C(unitInterval, ℝ) :=
    fun η ↦ brownianTail j k (fun r ↦ if hr : j ≤ r then η ⟨r, hr⟩ else 0)
  have hΦ₁ : Measurable Φ₁ := (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun _ _ ↦
    ((measurable_gluedWienerProcess _).comp (measurable_pi_iff.mpr fun r ↦ by
      by_cases hr : r < j <;> simp [hr, measurable_pi_apply])).const_mul _
  have hΦ₂ : Measurable Φ₂ := (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun _ _ ↦
    let hc : Measurable (fun (η : ↥(Set.Ici j) → C(unitInterval, ℝ)) r ↦
        if hr : j ≤ r then η ⟨r, hr⟩ else 0) :=
      measurable_pi_iff.mpr fun r ↦ by by_cases hr : j ≤ r <;> simp [hr, measurable_pi_apply]
    (((measurable_gluedWienerProcess _).comp hc).sub
      ((measurable_gluedWienerProcess _).comp hc)).const_mul _
  have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)))
    (Set.Iio_disjoint_Ici le_rfl)).comp hΦ₁ hΦ₂
  have h1 : Φ₁ ∘ (Set.Iio j).domRestrict = brownianScaled j := by
    ext ω t
    simp only [Function.comp_apply, Φ₁, brownianScaled_apply, Set.domRestrict_apply, dite_eq_ite]
    rw [← gluedWienerProcess_eq_trunc_lt (mul_le_of_le_one_right zero_le
      (NNReal.coe_le_coe.mp (by rw [unitInterval.coe_toNNReal]; exact t.2.2))) ω]
  have h2 : Φ₂ ∘ (Set.Ici j).domRestrict = brownianTail j k := by
    ext ω t
    simp only [Function.comp_apply, Φ₂, brownianTail_apply, Set.domRestrict_apply, dite_eq_ite]
    rw [← gluedWienerProcess_sub_eq_trunc_ge (le_max_left _ _) ω]
  rwa [← stdWienerInfinitePi_def, h1, h2] at hind

private lemma dist_brownianScaled_brownianTail_le (j k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) :
    dist (brownianScaled k ω) (brownianTail j k ω) ≤
      (Real.sqrt k)⁻¹ * brownianSup (j : ℝ≥0) ω := by
  rw [ContinuousMap.dist_le (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (brownianSup_nonneg j ω))]
  intro t; rw [Real.dist_eq, brownianScaled_apply, brownianTail_apply]
  rcases le_total ((k : ℝ≥0) * unitInterval.toNNReal t) (j : ℝ≥0) with huj | hju
  · rw [max_eq_left huj, sub_self, mul_zero, sub_zero, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_gluedWienerProcess_le_brownianSup huj ω) (by positivity)
  · rw [max_eq_right hju, ← mul_sub, sub_sub_cancel, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_gluedWienerProcess_le_brownianSup le_rfl ω) (by positivity)

private lemma abs_integral_mul_centered_brownianScaled_le
    {G : C(unitInterval, ℝ) → ℝ} (hG_bd : ∀ γ, |G γ| ≤ 2) {L : ℝ≥0} (hG_lip : LipschitzWith L G)
    (hG_mean : ∫ γ, G γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) = 0)
    {j k : ℕ} (hj : 1 ≤ j) (_hk : 1 ≤ k) :
    |∫ ω, G (brownianScaled j ω) * G (brownianScaled k ω) ∂stdWienerInfinitePi| ≤
      2 * (L : ℝ) * brownianSupConst * Real.sqrt j / Real.sqrt k := by
  have hm_G := hG_lip.continuous.measurable
  have hm_j := hm_G.comp (measurable_brownianScaled j)
  have hm_tail := hm_G.comp (measurable_brownianTail j k)
  have hmean_j : ∫ ω, (G ∘ brownianScaled j) ω ∂stdWienerInfinitePi = 0 := by
    rw [show (fun ω ↦ (G ∘ brownianScaled j) ω) = fun ω ↦ G (brownianScaled j ω) from rfl,
      ← integral_map (measurable_brownianScaled j).aemeasurable hm_G.aestronglyMeasurable,
      (hasLaw_brownianScaled hj).map_eq, hG_mean]
  have hind_zero :
      ∫ ω, G (brownianScaled j ω) * G (brownianTail j k ω) ∂stdWienerInfinitePi = 0 := by
    change ∫ ω, (G ∘ brownianScaled j * G ∘ brownianTail j k) ω ∂stdWienerInfinitePi = 0
    rw [((indepFun_brownianScaled_brownianTail j k).comp hm_G hm_G).integral_mul_eq_mul_integral
      hm_j.aestronglyMeasurable hm_tail.aestronglyMeasurable, hmean_j, zero_mul]
  have hbd4 {h : (ℕ → C(unitInterval, ℝ)) → ℝ} (hm : Measurable h) (hh : ∀ ω, |h ω| ≤ 2) :
      Integrable (fun ω ↦ G (brownianScaled j ω) * h ω) stdWienerInfinitePi :=
    Integrable.of_bound (hm_j.mul hm).aestronglyMeasurable 4 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hG_bd _) (hh ω) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hint_k : Integrable (fun ω ↦ G (brownianScaled j ω) * G (brownianScaled k ω))
      stdWienerInfinitePi := hbd4 (hm_G.comp (measurable_brownianScaled k)) (fun _ ↦ hG_bd _)
  have hint_t : Integrable (fun ω ↦ G (brownianScaled j ω) * G (brownianTail j k ω))
      stdWienerInfinitePi := hbd4 hm_tail (fun _ ↦ hG_bd _)
  have hdiff : ∫ ω, G (brownianScaled j ω) * G (brownianScaled k ω) ∂stdWienerInfinitePi =
      ∫ ω, G (brownianScaled j ω) * (G (brownianScaled k ω) - G (brownianTail j k ω))
        ∂stdWienerInfinitePi := by
    rw [show (fun ω ↦ G (brownianScaled j ω) * (G (brownianScaled k ω) - G (brownianTail j k ω))) =
        fun ω ↦ G (brownianScaled j ω) * G (brownianScaled k ω) -
          G (brownianScaled j ω) * G (brownianTail j k ω) from funext fun _ ↦ by ring,
      integral_sub hint_k hint_t, hind_zero, sub_zero]
  have hpt (ω : ℕ → C(unitInterval, ℝ)) :
      ‖G (brownianScaled j ω) * (G (brownianScaled k ω) - G (brownianTail j k ω))‖ ≤
        2 * (L : ℝ) * (Real.sqrt k)⁻¹ * brownianSup (j : ℝ≥0) ω := by
    rw [Real.norm_eq_abs, abs_mul]
    have hlip := hG_lip.dist_le_mul (brownianScaled k ω) (brownianTail j k ω)
    rw [Real.dist_eq] at hlip
    exact (mul_le_mul (hG_bd _) (hlip.trans (mul_le_mul_of_nonneg_left
      (dist_brownianScaled_brownianTail_le j k ω) L.coe_nonneg)) (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hint_k.sub hint_t).congr (.of_forall fun _ ↦ by simp [mul_sub])).norm
    ((integrable_brownianSup j).const_mul (2 * (L : ℝ) * (Real.sqrt k)⁻¹)) hpt).trans ?_)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_brownianSup_le hj) (by positivity)).trans_eq
    (by rw [div_eq_mul_inv]; ring)

private lemma sum_inv_sqrt_Icc_le : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, (Real.sqrt j)⁻¹ ≤ 2 * Real.sqrt k
  | 0 => by simp
  | k + 1 => by
      have ih := sum_inv_sqrt_Icc_le k; rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk1_pos : (0 : ℝ) < Real.sqrt (k + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      have hk1_sq : Real.sqrt (k + 1 : ℕ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hprod := le_of_sq_le_sq (show (2 * Real.sqrt (k + 1 : ℕ) * Real.sqrt k) ^ 2 ≤
          (2 * (k : ℝ) + 1) ^ 2 by nlinarith [hk1_sq, Real.sq_sqrt (Nat.cast_nonneg k)])
        (by positivity)
      linarith [(inv_le_iff_one_le_mul₀ hk1_pos).mpr (by nlinarith :
        1 ≤ 2 * (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) * Real.sqrt (k + 1 : ℕ))]

private lemma integral_sq_centered_brownianAvg_le
    {G : C(unitInterval, ℝ) → ℝ} (hG_bd : ∀ γ, |G γ| ≤ 2) {L : ℝ≥0} (hG_lip : LipschitzWith L G)
    (hG_mean : ∫ γ, G γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) = 0)
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ ω, ((Real.log n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * G (brownianScaled k ω)) ^ 2
        ∂stdWienerInfinitePi ≤ 24 * (L : ℝ) * brownianSupConst / Real.log n := by
  have hC_nn : 0 ≤ brownianSupConst := brownianSupConst_pos.le
  let a (k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ := (k : ℝ)⁻¹ * G (brownianScaled k ω)
  have ha_int (j k : ℕ) : Integrable (fun ω ↦ a j ω * a k ω) stdWienerInfinitePi := by
    have hm (r : ℕ) : Measurable (a r) :=
      (hG_lip.continuous.measurable.comp (measurable_brownianScaled r)).const_mul _
    have hbd (r : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : |a r ω| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · exact (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hr))
          (hG_bd _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact Integrable.of_bound ((hm j).mul (hm k)).aestronglyMeasurable 4 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hbd j ω) (hbd k ω) (abs_nonneg _) zero_le_two).trans (by norm_num))
  simp_rw [show (fun ω ↦ ((Real.log n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ *
      G (brownianScaled k ω)) ^ 2) = fun ω ↦ ((Real.log n)⁻¹) ^ 2 *
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, a j ω * a k ω from funext fun ω ↦ by
    rw [mul_pow, sq (∑ k ∈ Finset.Icc 1 n, a k ω), Finset.sum_mul]
    exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _)]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ ha_int j k]
  simp_rw [integral_finsetSum _ fun k _ ↦ ha_int _ k]
  let c : ℝ := 2 * (L : ℝ) * brownianSupConst
  let f (j k : ℕ) : ℝ :=
    if j ≤ k then c * (Real.sqrt j)⁻¹ * ((k : ℝ)⁻¹ * (Real.sqrt k)⁻¹) else 0
  have hordered {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
      |∫ ω, a j ω * a k ω ∂stdWienerInfinitePi| ≤
        c * (Real.sqrt j)⁻¹ * ((k : ℝ)⁻¹ * (Real.sqrt k)⁻¹) := by
    have h1 : (j : ℝ)⁻¹ * Real.sqrt j = (Real.sqrt j)⁻¹ := by
      field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)).ne']; rw [Real.sq_sqrt (by positivity)]
    have hm_int : ∫ ω, a j ω * a k ω ∂stdWienerInfinitePi = (j : ℝ)⁻¹ * (k : ℝ)⁻¹ *
        ∫ ω, G (brownianScaled j ω) * G (brownianScaled k ω) ∂stdWienerInfinitePi := by
      simp_rw [show (fun ω ↦ a j ω * a k ω) = fun ω ↦ ((j : ℝ)⁻¹ * (k : ℝ)⁻¹) *
        (G (brownianScaled j ω) * G (brownianScaled k ω)) from funext fun _ ↦ by dsimp [a]; ring]
      exact integral_const_mul _ _
    rw [hm_int, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (abs_integral_mul_centered_brownianScaled_le hG_bd hG_lip
      hG_mean hj hk) (by positivity)).trans_eq (by dsimp [c]; rw [← h1, div_eq_mul_inv]; ring)
  have hpair (j k : ℕ) (hj : j ∈ Finset.Icc 1 n) (hk : k ∈ Finset.Icc 1 n) :
      ∫ ω, a j ω * a k ω ∂stdWienerInfinitePi ≤ f j k + f k j := by
    have hj1 := (Finset.mem_Icc.mp hj).1; have hk1 := (Finset.mem_Icc.mp hk).1
    have hf0 {p q} : 0 ≤ f p q := by dsimp only [f]; split_ifs <;> positivity
    rcases le_total j k with hjk | hkj
    · have : f j k = _ := ite_eq_left_iff.mpr fun h ↦ absurd hjk h
      linarith [(le_abs_self _).trans (hordered hj1 hk1), hf0 (p := k) (q := j)]
    · have hcomm : ∫ ω, a j ω * a k ω ∂stdWienerInfinitePi =
          ∫ ω, a k ω * a j ω ∂stdWienerInfinitePi := by congr 1; ext ω; ring
      have : f k j = _ := ite_eq_left_iff.mpr fun h ↦ absurd hkj h
      linarith [hcomm ▸ (le_abs_self _).trans (hordered hk1 hj1), hf0 (p := j) (q := k)]
  have hsum_le : (∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
      ∫ ω, a j ω * a k ω ∂stdWienerInfinitePi) ≤
      2 * ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, f j k := by
    refine (Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hpair j k hj hk).trans_eq ?_
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.Icc 1 n) (t := Finset.Icc 1 n) (f := f)]; ring
  have hinner (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      ∑ j ∈ Finset.Icc 1 n, f j k ≤ 2 * c * (k : ℝ)⁻¹ := by
    have hk1 := (Finset.mem_Icc.mp hk).1; have hkn := (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hkn), show (∑ j ∈ Finset.Icc 1 k, f j k) =
        c * ((k : ℝ)⁻¹ * (Real.sqrt k)⁻¹) * ∑ j ∈ Finset.Icc 1 k, (Real.sqrt j)⁻¹ from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [f, (Finset.mem_Icc.mp hj).2, ↓reduceIte]; ring]
    · exact (mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le k) (by positivity)).trans_eq
        (by field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)).ne'])
    · intro j hj hnot; exact ite_eq_right_iff.mpr fun hle ↦
        absurd (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hle⟩) hnot
  have hlog_pos := log_pos_of_two_le hn
  have h3log : harmonicSum n ≤ 3 * Real.log n := by
    linarith [harmonicSum_le_log_add_one (n := n) (by omega), one_le_two_mul_log hn]
  refine (mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun k hk ↦ hinner k hk).trans (show ∑ k ∈ Finset.Icc 1 n,
      2 * c * (k : ℝ)⁻¹ ≤ 2 * c * (3 * Real.log n) from by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h3log (by positivity)))
    zero_le_two)) (sq_nonneg _)).trans_eq ?_
  dsimp [c]; field_simp [hlog_pos.ne']; ring

/-- **Test-function ASWIP for rescaled glued Brownian motion**: for every bounded Lipschitz
functional `F : C(unitInterval, ℝ) → ℝ` (`|F γ| ≤ 1`, `LipschitzWith L F`), the logarithmic
empirical averages of `F (brownianScaled k ω)` converge `stdWienerInfinitePi`-almost surely to
`∫ γ, F γ ∂stdWienerMeasure`. -/
theorem brownian_aswip_test_fun
    (F : C(unitInterval, ℝ) → ℝ) (hF_bd : ∀ γ, |F γ| ≤ 1)
    {L : ℝ≥0} (hF : LipschitzWith L F) :
    ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * F (brownianScaled k ω))
        atTop (nhds (∫ γ, F γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)))) := by
  have hC_nn : 0 ≤ brownianSupConst := brownianSupConst_pos.le
  let μF : ℝ := ∫ γ, F γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ))
  let G : C(unitInterval, ℝ) → ℝ := fun γ ↦ F γ - μF
  have hF_int : Integrable F (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
    Integrable.of_bound hF.continuous.aestronglyMeasurable 1
      (.of_forall fun γ ↦ by simpa [Real.norm_eq_abs] using hF_bd γ)
  have hμF_bd : |μF| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _).trans ((integral_mono
      hF_int.norm (integrable_const 1) fun γ ↦ by simpa [Real.norm_eq_abs] using hF_bd γ).trans_eq
      (by simp))
  have hG_bd (γ : C(unitInterval, ℝ)) : |G γ| ≤ 2 := by linarith [abs_sub (F γ) μF, hF_bd γ, hμF_bd]
  have hG_lip : LipschitzWith L G :=
    LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ by simpa [G, Real.dist_eq] using hF.dist_le_mul γ₁ γ₂
  have hG_mean : ∫ γ, G γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) = 0 := by
    dsimp only [G]; rw [integral_sub hF_int (integrable_const μF), integral_const, probReal_univ,
      one_smul, sub_self]
  let S (n : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
    (Real.log n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * G (brownianScaled k ω)
  have hS_sub : ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun m : ℕ ↦ S (dyadicLogIdx m) ω) atTop (𝓝 0) := by
    have hε (r : ℕ) : ∀ᵐ ω ∂stdWienerInfinitePi,
        ∀ᶠ m : ℕ in atTop, |S (dyadicLogIdx m) ω| < 1 / (r + 1 : ℝ) := by
      let C : ℝ := 24 * (L : ℝ) * brownianSupConst * (r + 1 : ℝ) ^ 2
      let A (m : ℕ) : Set (ℕ → C(unitInterval, ℝ)) :=
        {ω | 1 / (r + 1 : ℝ) ≤ |S (dyadicLogIdx m) ω|}
      have hmeas (m : ℕ) : stdWienerInfinitePi (A m) ≤ ENNReal.ofReal (C / (m + 2 : ℝ) ^ 2) := by
        have hlog_pos := log_pos_of_two_le (two_le_dyadicLogIdx m)
        let f := S (dyadicLogIdx m)
        have hf_meas : Measurable f := (Finset.measurable_sum _ fun k _ ↦
          (hG_lip.continuous.measurable.comp (measurable_brownianScaled k)).const_mul _).const_mul _
        have hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) stdWienerInfinitePi := Integrable.of_bound
          (hf_meas.pow_const 2).aestronglyMeasurable
          (((Real.log (dyadicLogIdx m))⁻¹ * (2 * dyadicLogIdx m : ℝ)) ^ 2) (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            dsimp only [f, S]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlog_pos.le)]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_card_nsmul _ _ 2 fun k hk ↦ by
                rw [abs_mul, abs_of_nonneg (by positivity)]
                exact (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast
                  (Finset.mem_Icc.mp hk).1)) (hG_bd _) (abs_nonneg _) zero_le_one).trans
                  (by norm_num)).trans_eq (by simp [Nat.card_Icc]; ring))) (by positivity))
        have hmark := mul_meas_ge_le_integral_of_nonneg (μ := stdWienerInfinitePi)
          (f := fun ω ↦ (f ω) ^ 2) (.of_forall fun _ ↦ sq_nonneg _) hf_sq ((1 / (r + 1 : ℝ)) ^ 2)
        have hsub : A m ⊆ {ω | (1 / (r + 1 : ℝ)) ^ 2 ≤ (f ω) ^ 2} := fun ω hω ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (by positivity)
            (show 1 / (r + 1 : ℝ) ≤ |f ω| from hω) 2
        have hint_le := (integral_sq_centered_brownianAvg_le hG_bd hG_lip hG_mean
          (two_le_dyadicLogIdx m)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (sq_le_log_dyadicLogIdx m))
        have hr_pos : (0 : ℝ) < (1 / (r + 1 : ℝ)) ^ 2 := by positivity
        rw [← MeasureTheory.ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal <| ((measureReal_mono hsub).trans
          ((le_div_iff₀' hr_pos).mpr hmark)).trans ((div_le_div_of_nonneg_right hint_le
          hr_pos.le).trans_eq (by dsimp only [C]; field_simp))
      filter_upwards [ae_eventually_not_mem_of_measure_le_div_sq A C (by positivity) hmeas]
        with ω hω; filter_upwards [hω] with m hm using lt_of_not_ge hm
    rw [← ae_all_iff] at hε; filter_upwards [hε] with ω hω
    rw [Metric.tendsto_atTop]; intro ε hε_pos; obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε_pos
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hω r)
    exact ⟨M, fun m hm ↦ by simpa [Real.dist_eq] using (hM m hm).trans hr⟩
  filter_upwards [hS_sub] with ω hω_sub
  have hS_zero : Tendsto (fun n : ℕ ↦ S n ω) atTop (𝓝 0) := by
    have hex (n : ℕ) : ∃ k, n < dyadicLogIdx k :=
      ⟨n + 1, (Nat.lt_succ_self n).trans_le (strictMono_dyadicLogIdx.id_le (n + 1))⟩
    let mFn (n : ℕ) : ℕ := Nat.find (hex n) - 1
    have hm_le {n : ℕ} (_hn : dyadicLogIdx 0 ≤ n) : dyadicLogIdx (mFn n) ≤ n :=
      le_of_not_gt (Nat.find_min (hex n) (Nat.sub_lt (Nat.pos_of_ne_zero fun h0 ↦ by
        have := Nat.find_spec (hex n); rw [h0] at this; omega) one_pos))
    have hm_lt (n : ℕ) : n < dyadicLogIdx (mFn n + 1) := by
      rcases eq_or_ne (Nat.find (hex n)) 0 with hk0 | _
      · exact (hk0 ▸ Nat.find_spec (hex n)).trans_le (strictMono_dyadicLogIdx.monotone (by omega))
      · rw [show mFn n + 1 =
        Nat.find (hex n) by dsimp only [mFn]; omega]; exact Nat.find_spec (hex n)
    have hm_atTop : Tendsto mFn atTop atTop := tendsto_atTop_atTop.mpr fun M ↦
      ⟨dyadicLogIdx M, fun n hn ↦ by
        by_contra hnot
        linarith [hm_lt n, strictMono_dyadicLogIdx.monotone (show mFn n + 1 ≤ M by omega)]⟩
    let err (m : ℕ) : ℝ := 2 * (harmonicSum (dyadicLogIdx (m + 1)) -
      harmonicSum (dyadicLogIdx m)) / Real.log (dyadicLogIdx m)
    have herr_lim : Tendsto (fun m ↦ |S (dyadicLogIdx m) ω| + err m) atTop (𝓝 0) := by
      simpa [err, mul_div_assoc] using
        hω_sub.abs.add (tendsto_harmonicSum_dyadicLogIdx_sub_div.const_mul 2)
    have hbound : ∀ᶠ n : ℕ in atTop, ‖S n ω‖ ≤ |S (dyadicLogIdx (mFn n)) ω| + err (mFn n) := by
      filter_upwards [Filter.Ici_mem_atTop (dyadicLogIdx 0)] with n (hn : dyadicLogIdx 0 ≤ n)
      have hn_m := hm_le hn; have hn_succ := (hm_lt n).le
      have hlog_m := log_pos_of_two_le (two_le_dyadicLogIdx (mFn n))
      have hlog_n : Real.log (dyadicLogIdx (mFn n)) ≤ Real.log n := Real.log_le_log
        (by have := two_le_dyadicLogIdx (mFn n); positivity) (by exact_mod_cast hn_m)
      have hlog_n_pos : 0 < Real.log n := hlog_m.trans_le hlog_n
      have h1m : 1 ≤ dyadicLogIdx (mFn n) := by have := two_le_dyadicLogIdx (mFn n); omega
      have htail : |∑ k ∈ Finset.Icc (dyadicLogIdx (mFn n) + 1) n,
          (k : ℝ)⁻¹ * G (brownianScaled k ω)| ≤
          2 * (harmonicSum (dyadicLogIdx (mFn n + 1)) - harmonicSum (dyadicLogIdx (mFn n))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g :=
          fun k : ℕ ↦ 2 * (k : ℝ)⁻¹) fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
            exact mul_le_mul_of_nonneg_right (hG_bd _) (by positivity)).trans ?_)
        rw [← Finset.mul_sum, show harmonicSum (dyadicLogIdx (mFn n + 1)) -
            harmonicSum (dyadicLogIdx (mFn n)) =
            ∑ k ∈ Finset.Icc (dyadicLogIdx (mFn n) + 1) (dyadicLogIdx (mFn n + 1)), (k : ℝ)⁻¹ from
          sum_Icc_sub_sum_Icc h1m (strictMono_dyadicLogIdx (Nat.lt_succ_self (mFn n))).le _]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right hn_succ) fun _ _ _ ↦ by positivity) zero_le_two
      have hS_eq : S n ω = (Real.log (dyadicLogIdx (mFn n)) / Real.log n) *
          S (dyadicLogIdx (mFn n)) ω + (Real.log n)⁻¹ *
          ∑ k ∈ Finset.Icc (dyadicLogIdx (mFn n) + 1) n, (k : ℝ)⁻¹ * G (brownianScaled k ω) := by
        dsimp only [S]; rw [show ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * G (brownianScaled k ω) =
            ∑ k ∈ Finset.Icc 1 (dyadicLogIdx (mFn n)), (k : ℝ)⁻¹ * G (brownianScaled k ω) +
              ∑ k ∈ Finset.Icc (dyadicLogIdx (mFn n) + 1) n, (k : ℝ)⁻¹ * G (brownianScaled k ω)
          from by linarith [sum_Icc_sub_sum_Icc h1m hn_m fun k ↦
            (k : ℝ)⁻¹ * G (brownianScaled k ω)], mul_add]
        congr 1; field_simp [hlog_m.ne', hlog_n_pos.ne']
      rw [Real.norm_eq_abs, hS_eq]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul _ (S _ _), abs_mul (Real.log n)⁻¹,
        abs_of_nonneg (div_nonneg hlog_m.le hlog_n_pos.le),
        abs_of_nonneg (inv_nonneg.mpr hlog_n_pos.le)]
      exact (add_le_add (mul_le_mul_of_nonneg_right ((div_le_one hlog_n_pos).mpr hlog_n)
        (abs_nonneg _)) (mul_le_mul ((inv_le_inv₀ hlog_n_pos hlog_m).mpr hlog_n) htail
        (abs_nonneg _) (inv_nonneg.mpr hlog_m.le))).trans_eq
        (by dsimp only [err]; rw [one_mul, div_eq_mul_inv]; ring)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound (herr_lim.comp hm_atTop))
  rw [show (fun n : ℕ ↦ (Real.log n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * F (brownianScaled k ω)) =
      fun n : ℕ ↦ S n ω + (harmonicSum n / Real.log n) * μF from by
    ext n; dsimp only [S, G]; rw [harmonicSum_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub]; ring]
  simpa using hS_zero.add (tendsto_harmonicSum_div_log.mul_const μF)

end BrownianASWIPTestFun

/-! ### 6. Weak Empirical Convergence for Rescaled Glued Brownian Motion -/

section BrownianASWIP

lemma finsetSum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (B : Set α) : (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Normalized harmonic empirical measure `(H_n)⁻¹ ∑_{k=1}^n k⁻¹ δ_{x_k}` on `C([0, 1], ℝ)`. -/
@[expose] def empiricalProbMeasure (x : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    Measure C(unitInterval, ℝ) :=
  if n = 0 then Measure.dirac 0
  else ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal ((harmonicSum n)⁻¹ * (k : ℝ)⁻¹) • Measure.dirac (x k)

lemma empiricalProbMeasure_zero (x : ℕ → C(unitInterval, ℝ)) :
    empiricalProbMeasure x 0 = Measure.dirac 0 := by
  simp [empiricalProbMeasure]

lemma empiricalProbMeasure_of_ne_zero (x : ℕ → C(unitInterval, ℝ)) {n : ℕ} (hn : n ≠ 0) :
    empiricalProbMeasure x n = ∑ k ∈ Finset.Icc 1 n,
      ENNReal.ofReal ((harmonicSum n)⁻¹ * (k : ℝ)⁻¹) • Measure.dirac (x k) := by
  simp [empiricalProbMeasure, hn]

lemma isProbabilityMeasure_empiricalProbMeasure (x : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    IsProbabilityMeasure (empiricalProbMeasure x n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [empiricalProbMeasure] using
      (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : C(unitInterval, ℝ))))
  · refine ⟨?_⟩; simp only [empiricalProbMeasure, hn, ↓reduceIte, finsetSum_measure_apply,
      smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hH := harmonicSum_pos (Nat.pos_of_ne_zero hn)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hH.le)
      (by positivity)), ← Finset.mul_sum]
    change ENNReal.ofReal ((harmonicSum n)⁻¹ * harmonicSum n) = 1
    rw [inv_mul_cancel₀ hH.ne', ENNReal.ofReal_one]

/-- Normalized harmonic empirical probability measure `empiricalProbMeasure` as a
`ProbabilityMeasure`. -/
@[expose] def empiricalProb (x : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨empiricalProbMeasure x n, isProbabilityMeasure_empiricalProbMeasure x n⟩

lemma coe_empiricalProb (x : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    (empiricalProb x n : Measure C(unitInterval, ℝ)) = empiricalProbMeasure x n := by
  unfold empiricalProb; rfl

lemma integral_empiricalProb (x : ℕ → C(unitInterval, ℝ)) {n : ℕ} (hn : 1 ≤ n)
    {f : C(unitInterval, ℝ) → ℝ} (_hf : Continuous f) :
    ∫ γ, f γ ∂(empiricalProb x n : Measure C(unitInterval, ℝ)) =
      (harmonicSum n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * f (x k) := by
  have hn0 : n ≠ 0 := by omega
  have hH_nn : 0 ≤ (harmonicSum n)⁻¹ := inv_nonneg.mpr (harmonicSum_pos hn).le
  simp only [empiricalProb, ProbabilityMeasure.coe_mk, empiricalProbMeasure, hn0, ↓reduceIte]
  rw [integral_finsetSum_measure fun _ _ ↦ (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, smul_eq_mul, integral_dirac]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ENNReal.toReal_ofReal (mul_nonneg hH_nn (by positivity)), mul_assoc]

private lemma tendsto_empiricalProb_integral_of_log {x : ℕ → C(unitInterval, ℝ)}
    {f : C(unitInterval, ℝ) → ℝ} (hf : Continuous f) {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * f (x k))
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ∫ γ, f γ ∂(empiricalProb x n : Measure C(unitInterval, ℝ)))
      atTop (𝓝 L) := by
  have hdiv := ((tendsto_harmonicSum_div_log.inv₀ one_ne_zero).congr fun _ ↦ inv_div _ _).mul h
  rw [inv_one, one_mul] at hdiv; refine hdiv.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 2] with n (hn : 2 ≤ n)
  rw [integral_empiricalProb x (by omega : 1 ≤ n) hf]
  field_simp [(log_pos_of_two_le hn).ne', (harmonicSum_pos (by omega : 1 ≤ n)).ne']

/-- Logarithmic empirical average `(log n)⁻¹ ∑_{k=1}^n k⁻¹ δ_{x_k}` as a `FiniteMeasure`. -/
@[expose] def empiricalFinite (x : ℕ → C(unitInterval, ℝ)) (n : ℕ) :
    FiniteMeasure C(unitInterval, ℝ) :=
  ((Real.log n)⁻¹).toNNReal • ∑ k ∈ Finset.Icc 1 n,
    ((k : ℝ)⁻¹).toNNReal • ⟨Measure.dirac (x k), inferInstance⟩

lemma empiricalFinite_eq (x : ℕ → C(unitInterval, ℝ)) :
    empiricalFinite x = fun n : ℕ ↦ ((Real.log n)⁻¹).toNNReal • ∑ k ∈ Finset.Icc 1 n,
      ((k : ℝ)⁻¹).toNNReal • ⟨Measure.dirac (x k), inferInstance⟩ := by
  unfold empiricalFinite; rfl

lemma tendsto_empiricalFinite_of_tendsto_empiricalProb {x : ℕ → C(unitInterval, ℝ)}
    {μ : ProbabilityMeasure C(unitInterval, ℝ)} (h : Tendsto (empiricalProb x) atTop (𝓝 μ)) :
    Tendsto (empiricalFinite x) atTop (𝓝 μ.toFiniteMeasure) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have hmul := tendsto_harmonicSum_div_log.mul
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) f)
  rw [one_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 2] with n (hn : 2 ≤ n)
  have hlog := log_pos_of_two_le hn; have hH := harmonicSum_pos (by omega : 1 ≤ n)
  have hcoe : (empiricalFinite x n : Measure C(unitInterval, ℝ)) =
      (((Real.log n)⁻¹).toNNReal : ℝ≥0∞) • ∑ k ∈ Finset.Icc 1 n,
        (((k : ℝ)⁻¹).toNNReal : ℝ≥0∞) • Measure.dirac (x k) := by
    simp only [empiricalFinite, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_sum]; rfl
  rw [hcoe, integral_smul_measure, integral_finsetSum_measure fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top]
  simp only [integral_smul_measure, smul_eq_mul, integral_dirac, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (inv_nonneg.mpr hlog.le),
    Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg _)),
    integral_empiricalProb x (by omega : 1 ≤ n) f.continuous, div_eq_mul_inv]
  field_simp [hH.ne', hlog.ne']

private def ratUnitSet : Set unitInterval :=
  {t : unitInterval | (t : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)}

private lemma dense_ratUnitSet : Dense ratUnitSet := by
  rw [dense_iff_inter_open]; rintro U hU ⟨t, htU⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV (t : ℝ) htU
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · exact ⟨t, htU, ⟨(1 : ℚ), by simp [ht1]⟩⟩
  · obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_min ht1 (lt_add_of_pos_right (t : ℝ) hδ))
    refine ⟨⟨q, ⟨t.2.1.trans hqt.le, hq_lt.le.trans (min_le_left _ _)⟩⟩,
      hball (Metric.mem_ball.mpr ?_), q, rfl⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqt)]; linarith [hq_lt.trans_le (min_le_right _ _)]

private lemma countable_ratUnitFinset :
    Countable {J : Finset unitInterval // (↑J : Set unitInterval) ⊆ ratUnitSet} := by
  classical
  have hD : Countable ratUnitSet :=
    ((Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.coe_injective).to_subtype
  let φ : {J : Finset unitInterval // (↑J : Set unitInterval) ⊆ ratUnitSet} → Finset ratUnitSet :=
    fun J ↦ J.1.subtype (· ∈ ratUnitSet)
  exact Function.Injective.countable (f := φ) fun J₁ J₂ h ↦ Subtype.ext (Finset.ext fun t ↦
    ⟨fun ht ↦ Finset.mem_subtype.mp (h ▸ Finset.mem_subtype.mpr ht : (⟨t, J₁.2 ht⟩ : _) ∈ φ J₂),
     fun ht ↦ Finset.mem_subtype.mp (h.symm ▸ Finset.mem_subtype.mpr ht :
       (⟨t, J₂.2 ht⟩ : _) ∈ φ J₁)⟩)

private def modTest (r m : ℕ) (γ : C(unitInterval, ℝ)) : ℝ :=
  min 1 (max 0 ((r : ℝ) * γ.modulusOfContinuity (1 / (m + 1 : ℝ)) - 1))

private lemma abs_modTest_le_one (r m : ℕ) (γ : C(unitInterval, ℝ)) : |modTest r m γ| ≤ 1 := by
  rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]; exact min_le_left _ _

private lemma lipschitzWith_modTest (r m : ℕ) : LipschitzWith (2 * r) (modTest r m) :=
  ((LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ by
    have h := (ContinuousMap.lipschitzWith_two_modulusOfContinuity (E := ℝ)
      (1 / (m + 1 : ℝ))).dist_le_mul γ₁ γ₂
    rw [Real.dist_eq] at h ⊢
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)).trans_eq (by push_cast; ring)).const_max
    0).const_min 1

private def linEval (J : Finset unitInterval) (q : J → ℚ) (γ : C(unitInterval, ℝ)) : ℝ :=
  ∑ j : J, (q j : ℝ) * γ j.1

private lemma lipschitzWith_linEval (J : Finset unitInterval) (q : J → ℚ) :
    LipschitzWith (∑ j : J, ‖(q j : ℝ)‖₊) (linEval J q) :=
  LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ by
    rw [Real.dist_eq, linEval, linEval, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun j ↦
      ‖(q j : ℝ)‖ * dist γ₁ γ₂) fun j _ ↦ by
        rw [← mul_sub, abs_mul, ← Real.norm_eq_abs, ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist j.1)
          (norm_nonneg _)).trans_eq (by push_cast [coe_nnNorm]; rw [Finset.sum_mul]))

lemma ae_tendsto_brownianScaled_empiricalProb :
    ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (empiricalProb (fun k ↦ brownianScaled k ω)) atTop (𝓝 stdWienerMeasure) := by
  have hmod : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ (p : ℕ × ℕ),
      Tendsto (fun n ↦ ∫ γ, modTest p.1 p.2 γ ∂(empiricalProb (fun k ↦ brownianScaled k ω) n :
        Measure C(unitInterval, ℝ))) atTop
        (𝓝 (∫ γ, modTest p.1 p.2 γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)))) :=
    ae_all_iff.mpr fun p ↦ (brownian_aswip_test_fun (modTest p.1 p.2) (abs_modTest_le_one p.1 p.2)
      (lipschitzWith_modTest p.1 p.2)).mono fun _ hω ↦
      tendsto_empiricalProb_integral_of_log (lipschitzWith_modTest p.1 p.2).continuous hω
  have htrig : ∀ᵐ ω ∂stdWienerInfinitePi,
      ∀ (s : Σ J : {J : Finset unitInterval // (↑J : Set unitInterval) ⊆ ratUnitSet}, J.1 → ℚ),
        Tendsto (fun n ↦ ∫ γ, Real.cos (linEval s.1.1 s.2 γ)
          ∂(empiricalProb (fun k ↦ brownianScaled k ω) n : Measure C(unitInterval, ℝ))) atTop
          (𝓝 (∫ γ, Real.cos (linEval s.1.1 s.2 γ)
            ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)))) ∧
        Tendsto (fun n ↦ ∫ γ, Real.sin (linEval s.1.1 s.2 γ)
          ∂(empiricalProb (fun k ↦ brownianScaled k ω) n : Measure C(unitInterval, ℝ))) atTop
          (𝓝 (∫ γ, Real.sin (linEval s.1.1 s.2 γ)
            ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)))) := by
    have := countable_ratUnitFinset; rw [ae_all_iff]; rintro ⟨J, q⟩
    filter_upwards [brownian_aswip_test_fun (fun γ ↦ Real.cos (linEval J.1 q γ))
        (fun _ ↦ Real.abs_cos_le_one _) (Real.lipschitzWith_cos.comp (lipschitzWith_linEval J.1 q)),
      brownian_aswip_test_fun (fun γ ↦ Real.sin (linEval J.1 q γ))
        (fun _ ↦ Real.abs_sin_le_one _) (Real.lipschitzWith_sin.comp (lipschitzWith_linEval J.1 q))]
      with _ hc hs
    exact ⟨tendsto_empiricalProb_integral_of_log
        (Real.continuous_cos.comp (lipschitzWith_linEval J.1 q).continuous) hc,
      tendsto_empiricalProb_integral_of_log
        (Real.continuous_sin.comp (lipschitzWith_linEval J.1 q).continuous) hs⟩
  filter_upwards [hmod, htrig] with ω hω_mod hω_trig
  have htight : IsTightMeasureSet (Set.range fun n ↦
      (empiricalProb (fun k ↦ brownianScaled k ω) n : Measure C(unitInterval, ℝ))) := by
    rw [isTightMeasureSet_continuousMap_unitInterval_iff_eval_zero_and_modulus]
    refine ⟨(isTightMeasureSet_singleton (μ := Measure.dirac (0 : ℝ))).subset ?_, ?_⟩
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; rw [Set.mem_singleton_iff]; refine Measure.ext fun s hs ↦ ?_
      dsimp only; rw [Measure.map_apply (continuous_eval_const (0 : unitInterval)).measurable hs]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [empiricalProb, empiricalProbMeasure,
          (continuous_eval_const (0 : unitInterval)).measurable hs]; rfl
      · have hev (k : ℕ) : (Measure.dirac (brownianScaled k ω))
            ((fun γ : C(unitInterval, ℝ) ↦ γ 0) ⁻¹' s) = s.indicator (1 : ℝ → ℝ≥0∞) 0 := by
          have h0 : brownianScaled k ω 0 = 0 := by
            simp [brownianScaled_apply, gluedWienerProcess_zero]
          by_cases hs0 : (0 : ℝ) ∈ s <;> simp [Measure.dirac_apply',
            (continuous_eval_const (0 : unitInterval)).measurable hs, h0, hs0]
        have hH := harmonicSum_pos (Nat.pos_of_ne_zero hn)
        simp only [empiricalProb, ProbabilityMeasure.coe_mk, empiricalProbMeasure, hn, ↓reduceIte,
          finsetSum_measure_apply, smul_apply, smul_eq_mul, hev, ← Finset.sum_mul]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hH.le)
          (by positivity)), ← Finset.mul_sum, ← harmonicSum_def,
          inv_mul_cancel₀ hH.ne', ENNReal.ofReal_one, one_mul, Measure.dirac_apply' _ hs]
    · intro η hη ε hε; rcases eq_or_lt_of_le (le_top : ε ≤ ⊤) with rfl | hε_top
      · exact ⟨1, one_pos, fun _ _ ↦ le_top⟩
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top.ne
      obtain ⟨r, hr⟩ := exists_nat_gt (2 / η)
      have hr_pos : (0 : ℝ) < r := (div_pos zero_lt_two hη).trans hr
      have hr_ge : 2 / (r : ℝ) ≤ η := by rw [div_le_iff₀ hr_pos]; nlinarith [(div_lt_iff₀ hη).mp hr]
      obtain ⟨δ', hδ'_pos, hδ'⟩ :=
        (isTightMeasureSet_continuousMap_unitInterval_iff_eval_zero_and_modulus.mp
          (isTightMeasureSet_singleton (μ := (stdWienerMeasure : Measure C(unitInterval, ℝ))))).2
        (1 / (r : ℝ)) (by positivity) (ENNReal.ofReal (ε.toReal / 4))
        (ENNReal.ofReal_pos.mpr (by positivity))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ'_pos
      have hmod_int (μ : Measure C(unitInterval, ℝ)) [IsProbabilityMeasure μ] :
          Integrable (modTest r m) μ := Integrable.of_bound
        (lipschitzWith_modTest r m).continuous.aestronglyMeasurable 1
        (.of_forall fun γ ↦ by simpa [Real.norm_eq_abs] using abs_modTest_le_one r m γ)
      have hW_int :
          ∫ γ, modTest r m γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) ≤ ε.toReal / 4 := by
        let B : Set C(unitInterval, ℝ) := {γ' | 1 / (r : ℝ) ≤ γ'.modulusOfContinuity δ'}
        have hB : MeasurableSet B :=
          measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity δ')
        refine (integral_mono (hmod_int _) ((integrable_const 1).indicator hB) fun γ ↦ ?_).trans ?_
        · by_cases hmem : γ ∈ B
          · rw [Set.indicator_of_mem hmem]; exact (le_abs_self _).trans (abs_modTest_le_one r m γ)
          · rw [Set.indicator_of_notMem hmem]
            have hlt := (ContinuousMap.modulusOfContinuity_mono γ hm.le).trans_lt
              (lt_of_not_ge hmem)
            have h1 : (r : ℝ) * γ.modulusOfContinuity (1 / (m + 1 : ℝ)) < 1 :=
              (mul_lt_mul_of_pos_left hlt hr_pos).trans_eq (mul_one_div_cancel hr_pos.ne')
            rw [modTest, max_eq_left (sub_nonpos.mpr h1.le), min_eq_right zero_le_one]
        · change ∫ γ, B.indicator (1 : C(unitInterval, ℝ) → ℝ) γ
            ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)) ≤ _
          rw [integral_indicator_one hB, measureReal_def]
          simpa [B, measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε.toReal / 4)]
            using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hδ' _ rfl)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hω_mod (r, m)) (ε.toReal / 4) (by positivity)
      have hfin (n : ℕ) : ∃ δ > 0, (empiricalProb (fun k ↦ brownianScaled k ω) n :
          Measure C(unitInterval, ℝ)) {γ | η ≤ γ.modulusOfContinuity δ} ≤ ε :=
        (isTightMeasureSet_continuousMap_unitInterval_iff_eval_zero_and_modulus.mp
          (isTightMeasureSet_singleton (μ := (empiricalProb (fun k ↦ brownianScaled k ω) n :
            Measure C(unitInterval, ℝ))))).2 η hη ε hε |> fun ⟨δ, hδ0, hδ⟩ ↦ ⟨δ, hδ0, hδ _ rfl⟩
      choose δ_fin hδ_fin_pos hδ_fin using hfin
      let δ₀ : ℝ := Finset.inf' (insert N₀ (Finset.range N₀)) ⟨N₀, Finset.mem_insert_self _ _⟩
        fun n ↦ if n < N₀ then δ_fin n else 1 / (m + 1 : ℝ)
      refine ⟨δ₀, (Finset.lt_inf'_iff _).mpr fun n _ ↦ by
        split_ifs <;> [exact hδ_fin_pos n; positivity], ?_⟩
      rintro _ ⟨n, rfl⟩; by_cases hn : n < N₀
      · have hle : δ₀ ≤ δ_fin n := (Finset.inf'_le _ (Finset.mem_insert_of_mem
          (Finset.mem_range.mpr hn))).trans (by simp [hn])
        exact (measure_mono (show {γ : C(unitInterval, ℝ) | η ≤ γ.modulusOfContinuity δ₀} ⊆
          {γ | η ≤ γ.modulusOfContinuity (δ_fin n)} from fun γ hγ ↦
          hγ.trans (ContinuousMap.modulusOfContinuity_mono γ hle))).trans (hδ_fin n)
      · have hle : δ₀ ≤ 1 / (m + 1 : ℝ) :=
          (Finset.inf'_le _ (Finset.mem_insert_self _ _)).trans (by simp)
        let A : Set C(unitInterval, ℝ) :=
          {γ | 2 / (r : ℝ) ≤ γ.modulusOfContinuity (1 / (m + 1 : ℝ))}
        have hA : MeasurableSet A :=
          measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity _)
        have hprob_bd := (integral_indicator_one hA).symm.trans_le (integral_mono
          ((integrable_const 1).indicator hA)
          (hmod_int (empiricalProb (fun k ↦ brownianScaled k ω) n : Measure C(unitInterval, ℝ)))
          fun γ ↦ by
            by_cases hmem : γ ∈ A
            · rw [Set.indicator_of_mem hmem, Pi.one_apply]
              have h2 : (2 : ℝ) ≤ (r : ℝ) * γ.modulusOfContinuity (1 / (m + 1 : ℝ)) := by
                have := (div_le_iff₀ hr_pos).mp hmem; linarith
              rw [modTest, max_eq_right (by linarith), min_eq_left (by linarith)]
            · rw [Set.indicator_of_notMem hmem]; exact le_min zero_le_one (le_max_left _ _))
        have hclose := hN₀ n (not_lt.mp hn); rw [Real.dist_eq] at hclose; dsimp only at hclose
        have hss : {γ : C(unitInterval, ℝ) | η ≤ γ.modulusOfContinuity δ₀} ⊆ A := fun γ hγ ↦
          hr_ge.trans (hγ.trans (ContinuousMap.modulusOfContinuity_mono γ hle))
        rw [← ENNReal.ofReal_toReal hε_top.ne, ← MeasureTheory.ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal ((measureReal_mono hss).trans (hprob_bd.trans
          (by linarith [(abs_lt.mp hclose).2, hW_int])))
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto htight fun φ ν hφ hν ↦ ?_
  rw [ProbabilityMeasure.eq_iff_forall_finset_subset_dense_map_evalFinset_eq dense_ratUnitSet]
  intro J hJ
  let π : C(unitInterval, ℝ) → EuclideanSpace ℝ J := WithLp.toLp 2 ∘ ContinuousMap.evalFinset J
  have hπ_cont : Continuous π :=
    (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).comp (ContinuousMap.continuous_evalFinset J)
  have hchar : charFun ((ν : Measure C(unitInterval, ℝ)).map π) =
      charFun ((stdWienerMeasure : Measure C(unitInterval, ℝ)).map π) := by
    have hdense : DenseRange (fun q : J → ℚ ↦ WithLp.toLp 2 (fun j : J ↦ (q j : ℝ))) :=
      (Function.Surjective.denseRange fun y ↦ ⟨WithLp.ofLp y, rfl⟩).comp
        (DenseRange.piMap fun _ ↦ Rat.denseRange_cast) (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ))
    refine Continuous.ext_on hdense continuous_charFun continuous_charFun ?_
    rintro _ ⟨q, rfl⟩; let ξ : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j : J ↦ (q j : ℝ))
    have hre_im (μ : ProbabilityMeasure C(unitInterval, ℝ)) :
        (charFun ((μ : Measure C(unitInterval, ℝ)).map π) ξ).re =
          ∫ γ, Real.cos (linEval J q γ) ∂(μ : Measure C(unitInterval, ℝ)) ∧
        (charFun ((μ : Measure C(unitInterval, ℝ)).map π) ξ).im =
          ∫ γ, Real.sin (linEval J q γ) ∂(μ : Measure C(unitInterval, ℝ)) := by
      have hinner (γ : C(unitInterval, ℝ)) : ⟪π γ, ξ⟫ = linEval J q γ := by
        simp only [π, ξ, Function.comp_apply, EuclideanSpace.inner_toLp_toLp, star_trivial,
          dotProduct, ContinuousMap.evalFinset_apply, linEval]
      have hpt (γ : C(unitInterval, ℝ)) : Complex.exp (↑⟪π γ, ξ⟫ * Complex.I) =
          (Real.cos (linEval J q γ) : ℂ) + (Real.sin (linEval J q γ) : ℂ) * Complex.I := by
        simp [hinner γ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [charFun_apply, integral_map hπ_cont.measurable.aemeasurable (by fun_prop)]
      have hint_exp : Integrable (fun γ ↦ Complex.exp (↑⟪π γ, ξ⟫ * Complex.I))
          (μ : Measure C(unitInterval, ℝ)) := Integrable.of_bound (by fun_prop) 1
        (.of_forall fun γ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      change Complex.reCLM _ = _ ∧ Complex.imCLM _ = _
      rw [← Complex.reCLM.integral_comp_comm hint_exp, ← Complex.imCLM.integral_comp_comm hint_exp]
      exact ⟨integral_congr_ae (.of_forall fun γ ↦ by
          dsimp only; rw [hpt γ]; simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring),
        integral_congr_ae (.of_forall fun γ ↦ by
          dsimp only; rw [hpt γ]; simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)⟩
    let bcf (g : C(unitInterval, ℝ) → ℝ) (hg : Continuous g) (hbd : ∀ γ, |g γ| ≤ 1) :=
      BoundedContinuousFunction.ofNormedAddCommGroup g hg 1 fun γ ↦
        (Real.norm_eq_abs _).trans_le (hbd γ)
    rw [Complex.ext_iff, (hre_im ν).1, (hre_im ν).2,
      (hre_im stdWienerMeasure).1, (hre_im stdWienerMeasure).2]
    exact ⟨tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν)
        (bcf _ (Real.continuous_cos.comp (lipschitzWith_linEval J q).continuous)
          fun _ ↦ Real.abs_cos_le_one _)) ((hω_trig ⟨⟨J, hJ⟩, q⟩).1.comp hφ.tendsto_atTop),
      tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν)
        (bcf _ (Real.continuous_sin.comp (lipschitzWith_linEval J q).continuous)
          fun _ ↦ Real.abs_sin_le_one _)) ((hω_trig ⟨⟨J, hJ⟩, q⟩).2.comp hφ.tendsto_atTop)⟩
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    show (ContinuousMap.evalFinset J : C(unitInterval, ℝ) → (J → ℝ)) = WithLp.ofLp ∘ π from rfl,
    ← Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ)).measurable hπ_cont.measurable,
    ← Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ)).measurable hπ_cont.measurable,
    Measure.ext_of_charFun hchar]

end BrownianASWIP

end Papers.arxiv_2610_22073

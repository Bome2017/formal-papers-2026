module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.TruncatedNormalFormDefs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Section 5.2 Truncated Stochastic Normal-Form Equation: Global Existence (`LEM:main`, Part 1)

This module proves the subinterval contraction bound (`truncNF_extStep_diff_le`, eq. (5.22)
`\label{R6}`), the single-subinterval fixed-point extension step (`exists_truncNF_subinterval_step`,
eqs. (5.20)–(5.21) `\label{R3}`–`\label{R5}`), and iterative global-on-$[0, T]$ existence of
adapted continuous solutions in $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$ (`exists_truncNF_sol`,
**Lemma 5.4** `\label{LEM:main}` Part 1).

## Main declarations

* `Papers.arxiv_2610_29935.truncNF_extStep_diff_le`: subinterval contraction bound eq. (5.22).
* `Papers.arxiv_2610_29935.exists_truncNF_subinterval_step`: subinterval extension step on
  `[t₁, t₂]`.
* `Papers.arxiv_2610_29935.exists_truncNF_sol`: global existence on $[0, T]$ in
  $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$ for every $K \ge K_*(R)$ and `M : Option ℕ`.

## Source correspondence

* Section 5.2, eqs. (5.17)–(5.22) (`\label{R2}`–`\label{R6}`) and Lemma 5.4
  of `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2610_29935

/-! ### Section 3: Subinterval Contraction Step and Iterative Global Existence on `[0, T]` -/

section SubintervalExistence

private lemma sq_sum5_le (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (a₁ + a₂ + a₃ + a₄ + a₅) ^ 2 ≤
      5 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
    sq_nonneg (a₁ - a₅), sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄),
    sq_nonneg (a₂ - a₅), sq_nonneg (a₃ - a₄), sq_nonneg (a₃ - a₅),
    sq_nonneg (a₄ - a₅)]

/-- Subinterval contraction difference bound: if `v₁, v₂` agree on `[0, t₁]` and
`Y_i t ω = u_prev (min t t₁) ω + (RHS(v_i) (max (min t t₂) t₁) ω - RHS(v_i) t₁ ω)`, then
`E[sup_{t ≤ T} ‖Y₁ t - Y₂ t‖^2] ≤
  [1/20 + 5(t₂-t₁)^2 L_D^2 + 20(t₂-t₁) L_Γ^2] E[sup_{t ≤ T} ‖v₁ t - v₂ t‖^2]`. -/
theorem truncNF_extStep_diff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} {R : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K) (M : Option ℕ)
    {T t₁ t₂ : ℝ≥0} (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (u₀ : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    (Ψinter u_prev : ℝ≥0 → Ω → RealHSpaceZero 0)
    {v₁ v₂ I2_1 I31_1 I32_1 I2_2 I31_2 I32_2 : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hv₁ : HasContinuousSupMoment ℱ P T 2 v₁) (hv₂ : HasContinuousSupMoment ℱ P T 2 v₂)
    (hpast₁ : ∀ s ≤ t₁, ∀ ω, v₁ s ω = u_prev s ω)
    (hpast₂ : ∀ s ≤ t₁, ∀ ω, v₂ s ω = u_prev s ω)
    (hI2_1 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma2 K M (r : ℝ) (truncProc R v₁ r ω) ((zeroMeanInclusion 0).comp Φ)) I2_1)
    (hI31_1 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma31 K M (r : ℝ) (truncProc R v₁ r ω) (truncProc R v₁ r ω)
        ((zeroMeanInclusion 0).comp Φ)) I31_1)
    (hI32_1 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma32 K M (r : ℝ) (truncProc R v₁ r ω) (truncProc R v₁ r ω)
        ((zeroMeanInclusion 0).comp Φ)) I32_1)
    (hI2_2 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma2 K M (r : ℝ) (truncProc R v₂ r ω) ((zeroMeanInclusion 0).comp Φ)) I2_2)
    (hI31_2 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma31 K M (r : ℝ) (truncProc R v₂ r ω) (truncProc R v₂ r ω)
        ((zeroMeanInclusion 0).comp Φ)) I31_2)
    (hI32_2 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma32 K M (r : ℝ) (truncProc R v₂ r ω) (truncProc R v₂ r ω)
        ((zeroMeanInclusion 0).comp Φ)) I32_2)
    {Y₁ Y₂ : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hY₁ : HasContinuousSupMoment ℱ P T 2 Y₁) (hY₂ : HasContinuousSupMoment ℱ P T 2 Y₂)
    (hY₁_eq : ∀ t ≤ T, ∀ ω, Y₁ t ω = u_prev (min t t₁) ω +
      (truncNFRhs K M R u₀ ((zeroMeanInclusion 0).comp Φ) Ψinter I2_1 I31_1 I32_1 v₁
          (max (min t t₂) t₁) ω -
        truncNFRhs K M R u₀ ((zeroMeanInclusion 0).comp Φ) Ψinter I2_1 I31_1 I32_1 v₁ t₁ ω))
    (hY₂_eq : ∀ t ≤ T, ∀ ω, Y₂ t ω = u_prev (min t t₁) ω +
      (truncNFRhs K M R u₀ ((zeroMeanInclusion 0).comp Φ) Ψinter I2_2 I31_2 I32_2 v₂
          (max (min t t₂) t₁) ω -
        truncNFRhs K M R u₀ ((zeroMeanInclusion 0).comp Φ) Ψinter I2_2 I31_2 I32_2 v₂ t₁ ω)) :
    ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Y₁ t ω - Y₂ t ω‖) '' Iic T) ^ 2 ∂P ≤
      (1 / 20 + 5 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ 2 * (truncNFDriftLip R K Φ) ^ 2 +
        20 * ((t₂ : ℝ) - (t₁ : ℝ)) * truncNFNoiseLipSq R Φ) *
        ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖v₁ t ω - v₂ t ω‖) '' Iic T) ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Φ0 := (zeroMeanInclusion 0).comp Φ
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  have hK1 : 1 ≤ K := (one_le_truncNFModThreshold R).trans hK
  let S_v : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖v₁ t ω - v₂ t ω‖) '' Iic T)
  have hSv_int : Integrable (fun ω ↦ S_v ω ^ 2) P :=
    (hv₁.sub hv₂).memLp_sSup_norm.integrable_sq
  have hSv_nn : ∀ ω, 0 ≤ S_v ω := fun ω ↦
    Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
  have hrun_le : ∀ r ≤ T, ∀ ω,
      runningSupNorm (fun s ↦ v₁ s ω - v₂ s ω) r ≤ S_v ω := fun r hr ω ↦ by
    refine runningSupNorm_le_of_le (hSv_nn ω) fun s hs ↦ ?_
    exact norm_le_sSup_image_Iic (hs.trans hr) ((hv₁.sub hv₂).continuousOn_path ω)
  let S2 : Ω → ℝ := fun ω ↦
    sSup ((fun q : ℝ≥0 ↦ ‖(I2_1 q ω - I2_2 q ω) - (I2_1 t₁ ω - I2_2 t₁ ω)‖) '' Icc t₁ t₂)
  let S31 : Ω → ℝ := fun ω ↦
    sSup ((fun q : ℝ≥0 ↦ ‖(I31_1 q ω - I31_2 q ω) - (I31_1 t₁ ω - I31_2 t₁ ω)‖) '' Icc t₁ t₂)
  let S32 : Ω → ℝ := fun ω ↦
    sSup ((fun q : ℝ≥0 ↦ ‖(I32_1 q ω - I32_2 q ω) - (I32_1 t₁ ω - I32_2 t₁ ω)‖) '' Icc t₁ t₂)
  have hS_meas (I_a I_b : ℝ≥0 → Ω → RealHSpaceZero 0)
      (ha : HasContinuousSupMoment ℱ P T 2 I_a) (hb : HasContinuousSupMoment ℱ P T 2 I_b) :
      Integrable (fun ω ↦ sSup ((fun q : ℝ≥0 ↦
        ‖(I_a q ω - I_b q ω) - (I_a t₁ ω - I_b t₁ ω)‖) '' Icc t₁ t₂) ^ 2) P := by
    let Δ := fun r ω ↦ (I_a (min (max r t₁) t₂) ω - I_b (min (max r t₁) t₂) ω) -
      (I_a t₁ ω - I_b t₁ ω)
    have hΔ_a : ∀ r ≤ T, StronglyMeasurable[ℱ r] (Δ r) := fun r hr ↦ by
      by_cases hr1 : r ≤ t₁
      · have hz : Δ r = fun _ ↦ 0 := funext fun ω ↦ by
          dsimp only [Δ]
          rw [max_eq_right hr1, min_eq_left ht₁₂, sub_self]
        rw [hz]; exact stronglyMeasurable_const
      · have hgt : t₁ < r := lt_of_not_ge hr1
        have hm1 : min (max r t₁) t₂ ≤ r := (min_le_left _ _).trans (max_le le_rfl hgt.le)
        have hmT : min (max r t₁) t₂ ≤ T := (min_le_right _ _).trans ht₂T
        exact (((ha.stronglyAdapted hmT).sub (hb.stronglyAdapted hmT)).mono (ℱ.mono hm1)).sub
          (((ha.stronglyAdapted (ht₁₂.trans ht₂T)).sub
            (hb.stronglyAdapted (ht₁₂.trans ht₂T))).mono (ℱ.mono hgt.le))
    have hΔ_c : ∀ ω, ContinuousOn (fun r ↦ Δ r ω) (Iic T) := fun ω ↦
      (((ha.continuousOn_path ω).sub (hb.continuousOn_path ω)).comp
        ((continuous_id.max continuous_const).min continuous_const).continuousOn
        fun _ _ ↦ (min_le_right _ _).trans ht₂T).sub continuousOn_const
    have hm := (measurable_sSup_norm_image_Iic
      (fun r hr ↦ (hΔ_a r hr).mono (ℱ.le r)) hΔ_c).pow_const 2
    have hheq : (fun ω ↦ sSup ((fun q : ℝ≥0 ↦
          ‖(I_a q ω - I_b q ω) - (I_a t₁ ω - I_b t₁ ω)‖) '' Icc t₁ t₂) ^ 2) =
        fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖Δ r ω‖) '' Iic T) ^ 2 := by
      funext ω; congr 2; ext x; simp only [mem_image, mem_Icc, mem_Iic]
      constructor
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        exact ⟨q, hq2.trans ht₂T, by simp [Δ, max_eq_left hq1, min_eq_left hq2]⟩
      · rintro ⟨r, _, rfl⟩
        exact ⟨min (max r t₁) t₂,
          ⟨le_min (le_max_right r t₁) ht₁₂, min_le_right _ _⟩, rfl⟩
    rw [hheq]
    have hdom := ((ha.sub hb).memLp_sSup_norm.integrable_sq).const_mul 4
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsup_le : sSup ((fun r : ℝ≥0 ↦ ‖Δ r ω‖) '' Iic T) ≤
        2 * sSup ((fun r : ℝ≥0 ↦ ‖I_a r ω - I_b r ω‖) '' Iic T) := by
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨r, _, rfl⟩
      have h1 := norm_le_sSup_image_Iic ((min_le_right (max r t₁) t₂).trans ht₂T)
        ((ha.sub hb).continuousOn_path ω)
      have h2 := norm_le_sSup_image_Iic (ht₁₂.trans ht₂T) ((ha.sub hb).continuousOn_path ω)
      exact (norm_sub_le _ _).trans (by linarith)
    have hnn : 0 ≤ sSup ((fun r : ℝ≥0 ↦ ‖Δ r ω‖) '' Iic T) :=
      Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    exact (pow_le_pow_left₀ hnn hsup_le 2).trans_eq (by ring)
  have hS2_int := hS_meas I2_1 I2_2 hI2_1.hasContinuousSupMoment hI2_2.hasContinuousSupMoment
  have hS31_int := hS_meas I31_1 I31_2 hI31_1.hasContinuousSupMoment hI31_2.hasContinuousSupMoment
  have hS32_int := hS_meas I32_1 I32_2 hI32_1.hasContinuousSupMoment hI32_2.hasContinuousSupMoment
  let LD := truncNFDriftLip R K Φ
  have hLD_nn : 0 ≤ LD := truncNFDriftLip_nonneg R K Φ
  have hpt_bound : ∀ ω,
      sSup ((fun t : ℝ≥0 ↦ ‖Y₁ t ω - Y₂ t ω‖) '' Iic T) ^ 2 ≤
        5 * (((1 / 10 : ℝ) * S_v ω) ^ 2 + (((t₂ : ℝ) - (t₁ : ℝ)) * LD * S_v ω) ^ 2 +
          S2 ω ^ 2 + S31 ω ^ 2 + S32 ω ^ 2) := by
    intro ω
    have hS2_nn : 0 ≤ S2 ω := Real.sSup_nonneg fun _ hy ↦ by
      rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    have hS31_nn : 0 ≤ S31 ω := Real.sSup_nonneg fun _ hy ↦ by
      rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    have hS32_nn : 0 ≤ S32 ω := Real.sSup_nonneg fun _ hy ↦ by
      rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    have hdt_nn : 0 ≤ (t₂ : ℝ) - (t₁ : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 ht₁₂)
    have hsup_le : sSup ((fun t : ℝ≥0 ↦ ‖Y₁ t ω - Y₂ t ω‖) '' Iic T) ≤
        (1 / 10 : ℝ) * S_v ω + ((t₂ : ℝ) - (t₁ : ℝ)) * LD * S_v ω +
          S2 ω + S31 ω + S32 ω := by
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hY₁_eq t ht ω, hY₂_eq t ht ω]
      set t' : ℝ≥0 := max (min t t₂) t₁
      have ht₁_le_t' : t₁ ≤ t' := le_max_right _ _
      have ht'_le_t₂ : t' ≤ t₂ := max_le (min_le_right t t₂) ht₁₂
      have ht'_le_T : t' ≤ T := ht'_le_t₂.trans ht₂T
      have htr_t1 : truncProc R v₁ t₁ ω = truncProc R v₂ t₁ ω :=
        truncProc_eq_of_eq_on_Iic R fun s hs ↦ (hpast₁ s hs ω).trans (hpast₂ s hs ω).symm
      have htr_0 : truncProc R v₁ 0 ω = truncProc R v₂ 0 ω :=
        truncProc_eq_of_eq_on_Iic R fun s hs ↦
          (hpast₁ s (hs.trans (zero_le : (0 : ℝ≥0) ≤ t₁)) ω).trans
            (hpast₂ s (hs.trans (zero_le : (0 : ℝ≥0) ≤ t₁)) ω).symm
      have hc_d1 := continuousOn_nfDrift_curve_Icc le_rfl hK1 M hΦ0
        (truncProc_continuousOn (R := R) hv₁.continuousOn_path ω)
      have hc_d2 := continuousOn_nfDrift_curve_Icc le_rfl hK1 M hΦ0
        (truncProc_continuousOn (R := R) hv₂.continuousOn_path ω)
      have hdr_sub : ((∫ r in Icc (0 : ℝ) t', nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω)) -
          ∫ r in Icc (0 : ℝ) t₁, nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω)) -
          ((∫ r in Icc (0 : ℝ) t', nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω)) -
            ∫ r in Icc (0 : ℝ) t₁, nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω)) =
          (∫ r in Icc (0 : ℝ) t', (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
              nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω))) -
            ∫ r in Icc (0 : ℝ) t₁, (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
              nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω)) := by
        rw [integral_sub
            (hc_d1.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht'_le_T))).integrableOn_Icc
            (hc_d2.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht'_le_T))).integrableOn_Icc,
          integral_sub
            (hc_d1.mono (Icc_subset_Icc_right
              (NNReal.coe_le_coe.2 (ht₁₂.trans ht₂T)))).integrableOn_Icc
            (hc_d2.mono (Icc_subset_Icc_right
              (NNReal.coe_le_coe.2 (ht₁₂.trans ht₂T)))).integrableOn_Icc]
        abel
      have halg : (u_prev (min t t₁) ω +
            (truncNFRhs K M R u₀ Φ0 Ψinter I2_1 I31_1 I32_1 v₁ t' ω -
              truncNFRhs K M R u₀ Φ0 Ψinter I2_1 I31_1 I32_1 v₁ t₁ ω)) -
          (u_prev (min t t₁) ω +
            (truncNFRhs K M R u₀ Φ0 Ψinter I2_2 I31_2 I32_2 v₂ t' ω -
              truncNFRhs K M R u₀ Φ0 Ψinter I2_2 I31_2 I32_2 v₂ t₁ ω)) =
          (nfBoundary K M (t' : ℝ) (truncProc R v₁ t' ω) -
            nfBoundary K M (t' : ℝ) (truncProc R v₂ t' ω)) +
          (((∫ r in Icc (0 : ℝ) t', nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω)) -
              ∫ r in Icc (0 : ℝ) t₁, nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω)) -
            ((∫ r in Icc (0 : ℝ) t', nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω)) -
              ∫ r in Icc (0 : ℝ) t₁, nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω))) +
          ((I2_1 t' ω - I2_2 t' ω) - (I2_1 t₁ ω - I2_2 t₁ ω)) +
          ((I31_1 t' ω - I31_2 t' ω) - (I31_1 t₁ ω - I31_2 t₁ ω)) +
          ((I32_1 t' ω - I32_2 t' ω) - (I32_1 t₁ ω - I32_2 t₁ ω)) := by
        unfold truncNFRhs
        rw [htr_t1, htr_0]
        abel
      rw [halg, hdr_sub]
      have hb_le : ‖nfBoundary K M (t' : ℝ) (truncProc R v₁ t' ω) -
          nfBoundary K M (t' : ℝ) (truncProc R v₂ t' ω)‖ ≤ (1 / 10 : ℝ) * S_v ω :=
        (norm_nfBoundary_truncProc_sub_le hR hK M ht'_le_T
          hv₁.continuousOn_path hv₂.continuousOn_path ω).trans
          (mul_le_mul_of_nonneg_left (hrun_le t' ht'_le_T ω) (by norm_num))
      have hd_le : ‖(∫ r in Icc (0 : ℝ) t', (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
            nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω))) -
          ∫ r in Icc (0 : ℝ) t₁, (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
            nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω))‖ ≤
          ((t₂ : ℝ) - (t₁ : ℝ)) * LD * S_v ω := by
        refine (norm_setIntegral_Icc_sub_Icc_le ht₁_le_t' ht'_le_t₂ ht₂T
          (hc_d1.sub hc_d2) (mul_nonneg hLD_nn (hSv_nn ω)) fun r hr ↦ ?_).trans_eq (by ring)
        have hr0 : 0 ≤ r := (NNReal.coe_nonneg t₁).trans hr.1
        have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht'_le_T
        have h1 := norm_nfDrift_truncProc_sub_le hR hK1 M hrT hΦ
          hv₁.continuousOn_path hv₂.continuousOn_path ω
        rw [Real.coe_toNNReal r hr0] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hrun_le r.toNNReal hrT ω) hLD_nn)
      have h_in_Icc : t' ∈ Icc t₁ t₂ := ⟨ht₁_le_t', ht'_le_t₂⟩
      have hcomp_Icc : IsCompact (Icc t₁ t₂) := isCompact_Icc
      have hsub_Icc : Icc t₁ t₂ ⊆ Iic T := fun _ hq ↦ hq.2.trans ht₂T
      have hi2_le : ‖(I2_1 t' ω - I2_2 t' ω) - (I2_1 t₁ ω - I2_2 t₁ ω)‖ ≤ S2 ω :=
        le_csSup (hcomp_Icc.image_of_continuousOn
          ((((hI2_1.hasContinuousSupMoment.sub hI2_2.hasContinuousSupMoment).continuousOn_path ω
            ).sub continuousOn_const).mono hsub_Icc).norm).bddAbove
          ⟨t', h_in_Icc, rfl⟩
      have hi31_le : ‖(I31_1 t' ω - I31_2 t' ω) - (I31_1 t₁ ω - I31_2 t₁ ω)‖ ≤ S31 ω :=
        le_csSup (hcomp_Icc.image_of_continuousOn
          ((((hI31_1.hasContinuousSupMoment.sub hI31_2.hasContinuousSupMoment).continuousOn_path ω
            ).sub continuousOn_const).mono hsub_Icc).norm).bddAbove
          ⟨t', h_in_Icc, rfl⟩
      have hi32_le : ‖(I32_1 t' ω - I32_2 t' ω) - (I32_1 t₁ ω - I32_2 t₁ ω)‖ ≤ S32 ω :=
        le_csSup (hcomp_Icc.image_of_continuousOn
          ((((hI32_1.hasContinuousSupMoment.sub hI32_2.hasContinuousSupMoment).continuousOn_path ω
            ).sub continuousOn_const).mono hsub_Icc).norm).bddAbove
          ⟨t', h_in_Icc, rfl⟩
      have ht1 := norm_add_le
        ((nfBoundary K M (t' : ℝ) (truncProc R v₁ t' ω) -
            nfBoundary K M (t' : ℝ) (truncProc R v₂ t' ω)) +
          (((∫ r in Icc (0 : ℝ) t', (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
              nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω))) -
            ∫ r in Icc (0 : ℝ) t₁, (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
              nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω)))) +
          ((I2_1 t' ω - I2_2 t' ω) - (I2_1 t₁ ω - I2_2 t₁ ω)) +
          ((I31_1 t' ω - I31_2 t' ω) - (I31_1 t₁ ω - I31_2 t₁ ω)))
        ((I32_1 t' ω - I32_2 t' ω) - (I32_1 t₁ ω - I32_2 t₁ ω))
      have ht2 := norm_add_le
        ((nfBoundary K M (t' : ℝ) (truncProc R v₁ t' ω) -
            nfBoundary K M (t' : ℝ) (truncProc R v₂ t' ω)) +
          (((∫ r in Icc (0 : ℝ) t', (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
              nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω))) -
            ∫ r in Icc (0 : ℝ) t₁, (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
              nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω)))) +
          ((I2_1 t' ω - I2_2 t' ω) - (I2_1 t₁ ω - I2_2 t₁ ω)))
        ((I31_1 t' ω - I31_2 t' ω) - (I31_1 t₁ ω - I31_2 t₁ ω))
      have ht3 := norm_add_le
        ((nfBoundary K M (t' : ℝ) (truncProc R v₁ t' ω) -
            nfBoundary K M (t' : ℝ) (truncProc R v₂ t' ω)) +
          (((∫ r in Icc (0 : ℝ) t', (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
              nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω))) -
            ∫ r in Icc (0 : ℝ) t₁, (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
              nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω)))))
        ((I2_1 t' ω - I2_2 t' ω) - (I2_1 t₁ ω - I2_2 t₁ ω))
      have ht4 := norm_add_le
        (nfBoundary K M (t' : ℝ) (truncProc R v₁ t' ω) -
          nfBoundary K M (t' : ℝ) (truncProc R v₂ t' ω))
        (((∫ r in Icc (0 : ℝ) t', (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
            nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω))) -
          ∫ r in Icc (0 : ℝ) t₁, (nfDrift K M r Φ0 (truncProc R v₁ r.toNNReal ω) -
            nfDrift K M r Φ0 (truncProc R v₂ r.toNNReal ω))))
      linarith
    have hnnY : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Y₁ t ω - Y₂ t ω‖) '' Iic T) :=
      Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    exact (pow_le_pow_left₀ hnnY hsup_le 2).trans (sq_sum5_le _ _ _ _ _)
  let C2 : ℝ := constGamma2 * truncOpLipConst * Φ.hilbertSchmidtNorm
  let C31 : ℝ := 4 * constGamma31 * max R 0 * truncOpLipConst * Φ.hilbertSchmidtNorm
  let C32 : ℝ := 4 * constGamma32 * max R 0 * truncOpLipConst * Φ.hilbertSchmidtNorm
  have hB_int (c : ℝ) : Integrable (fun ω ↦ (c * S_v ω) ^ 2) P := by
    have heq : (fun ω ↦ (c * S_v ω) ^ 2) = fun ω ↦ c ^ 2 * S_v ω ^ 2 := funext fun _ ↦ by ring
    rw [heq]; exact hSv_int.const_mul (c ^ 2)
  have hB_int_eq (c : ℝ) : (∫ ω, (c * S_v ω) ^ 2 ∂P) = c ^ 2 * ∫ ω, S_v ω ^ 2 ∂P := by
    have heq : (fun ω ↦ (c * S_v ω) ^ 2) = fun ω ↦ c ^ 2 * S_v ω ^ 2 := funext fun _ ↦ by ring
    rw [heq, integral_const_mul]
  have hΦ_nn := ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ
  have hdoob2 := integral_sq_sSup_Icc_sub_le hβ ht₁₂ ht₂T (hI2_1.wSub hβ hI2_2) (hB_int C2)
    fun ω r hr ↦ ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M (hr.2.trans ht₂T) hΦ
      hv₁.continuousOn_path hv₂.continuousOn_path ω).1).trans
      (mul_le_mul_of_nonneg_left (hrun_le r (hr.2.trans ht₂T) ω)
        (show 0 ≤ C2 from mul_nonneg (mul_nonneg constGamma2_pos.le truncOpLipConst_pos.le) hΦ_nn))
  have hdoob31 := integral_sq_sSup_Icc_sub_le hβ ht₁₂ ht₂T (hI31_1.wSub hβ hI31_2) (hB_int C31)
    fun ω r hr ↦ ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M (hr.2.trans ht₂T) hΦ
      hv₁.continuousOn_path hv₂.continuousOn_path ω).2.1).trans
      (mul_le_mul_of_nonneg_left (hrun_le r (hr.2.trans ht₂T) ω)
        (show 0 ≤ C31 from mul_nonneg (mul_nonneg (mul_nonneg
          (by positivity [constGamma31_pos]) (le_max_right R 0)) truncOpLipConst_pos.le) hΦ_nn))
  have hdoob32 := integral_sq_sSup_Icc_sub_le hβ ht₁₂ ht₂T (hI32_1.wSub hβ hI32_2) (hB_int C32)
    fun ω r hr ↦ ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M (hr.2.trans ht₂T) hΦ
      hv₁.continuousOn_path hv₂.continuousOn_path ω).2.2).trans
      (mul_le_mul_of_nonneg_left (hrun_le r (hr.2.trans ht₂T) ω)
        (show 0 ≤ C32 from mul_nonneg (mul_nonneg (mul_nonneg
          (by positivity [constGamma32_pos]) (le_max_right R 0)) truncOpLipConst_pos.le) hΦ_nn))
  rw [hB_int_eq C2] at hdoob2
  rw [hB_int_eq C31] at hdoob31
  rw [hB_int_eq C32] at hdoob32
  have hY_int : Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Y₁ t ω - Y₂ t ω‖) '' Iic T) ^ 2) P :=
    (hY₁.sub hY₂).memLp_sSup_norm.integrable_sq
  have hrhs_int := (((((hB_int (1 / 10)).fun_add (hB_int (((t₂ : ℝ) - (t₁ : ℝ)) * LD))).fun_add
    hS2_int).fun_add hS31_int).fun_add hS32_int).const_mul 5
  have hm := integral_mono hY_int hrhs_int hpt_bound
  rw [integral_const_mul,
    integral_add ((((hB_int _).fun_add (hB_int _)).fun_add hS2_int).fun_add hS31_int) hS32_int,
    integral_add (((hB_int _).fun_add (hB_int _)).fun_add hS2_int) hS31_int,
    integral_add ((hB_int _).fun_add (hB_int _)) hS2_int,
    integral_add (hB_int _) (hB_int _),
    hB_int_eq (1 / 10), hB_int_eq (((t₂ : ℝ) - (t₁ : ℝ)) * LD)] at hm
  change ∫ ω, S2 ω ^ 2 ∂P ≤ _ at hdoob2
  change ∫ ω, S31 ω ^ 2 ∂P ≤ _ at hdoob31
  change ∫ ω, S32 ω ^ 2 ∂P ≤ _ at hdoob32
  have hnoise_eq : C2 ^ 2 + C31 ^ 2 + C32 ^ 2 = truncNFNoiseLipSq R Φ := by
    dsimp only [C2, C31, C32, truncNFNoiseLipSq]; ring
  linarith [hm, hdoob2, hdoob31, hdoob32,
    show 4 * ((t₂ : ℝ) - (t₁ : ℝ)) * (C2 ^ 2 * ∫ ω, S_v ω ^ 2 ∂P) +
        4 * ((t₂ : ℝ) - (t₁ : ℝ)) * (C31 ^ 2 * ∫ ω, S_v ω ^ 2 ∂P) +
        4 * ((t₂ : ℝ) - (t₁ : ℝ)) * (C32 ^ 2 * ∫ ω, S_v ω ^ 2 ∂P) =
      4 * ((t₂ : ℝ) - (t₁ : ℝ)) * truncNFNoiseLipSq R Φ * ∫ ω, S_v ω ^ 2 ∂P by
        rw [← hnoise_eq]; ring,
    show 5 * ((1 / 10 : ℝ) ^ 2 * ∫ ω, S_v ω ^ 2 ∂P +
          (((t₂ : ℝ) - (t₁ : ℝ)) * LD) ^ 2 * ∫ ω, S_v ω ^ 2 ∂P +
          4 * ((t₂ : ℝ) - (t₁ : ℝ)) * truncNFNoiseLipSq R Φ * ∫ ω, S_v ω ^ 2 ∂P) =
      (1 / 20 + 5 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ 2 * LD ^ 2 +
        20 * ((t₂ : ℝ) - (t₁ : ℝ)) * truncNFNoiseLipSq R Φ) * ∫ ω, S_v ω ^ 2 ∂P by ring]

/-- Single subinterval extension step (`\mathcal{A}_{t_2, t_1}^{\bm{u}}`): given `u_prev` solving
eq. (5.17) a.s. on `[0, t₁]` and small step `t₂ - t₁`, constructs `u_next` agreeing with `u_prev`
on `[0, t₁]` and solving eq. (5.17) a.s. on `[0, t₂]`. -/
theorem exists_truncNF_subinterval_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} {R : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K) (M : Option ℕ)
    {T t₁ t₂ : ℝ≥0} (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (u₀ : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    (hsmall : 5 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ 2 * (truncNFDriftLip R K Φ) ^ 2 +
      20 * ((t₂ : ℝ) - (t₁ : ℝ)) * truncNFNoiseLipSq R Φ ≤ 1 / 8)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0} (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {u_prev : ℝ≥0 → Ω → RealHSpaceZero 0} (hprev_sup : HasContinuousSupMoment ℱ P T 2 u_prev)
    (hprev_sol : ∃ I2p I31p I32p : ℝ≥0 → Ω → RealHSpaceZero 0,
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma2 K M (r : ℝ) (truncProc R u_prev r ω)
          ((zeroMeanInclusion 0).comp Φ)) I2p ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma31 K M (r : ℝ) (truncProc R u_prev r ω) (truncProc R u_prev r ω)
          ((zeroMeanInclusion 0).comp Φ)) I31p ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma32 K M (r : ℝ) (truncProc R u_prev r ω) (truncProc R u_prev r ω)
          ((zeroMeanInclusion 0).comp Φ)) I32p ∧
      (∀ᵐ ω ∂P, ∀ t ≤ t₁,
        u_prev t ω = truncNFRhs K M R u₀ ((zeroMeanInclusion 0).comp Φ)
          Ψinter I2p I31p I32p u_prev t ω)) :
    ∃ u_next I2n I31n I32n : ℝ≥0 → Ω → RealHSpaceZero 0,
      HasContinuousSupMoment ℱ P T 2 u_next ∧
      (∀ s ≤ t₁, ∀ ω, u_next s ω = u_prev s ω) ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma2 K M (r : ℝ) (truncProc R u_next r ω)
          ((zeroMeanInclusion 0).comp Φ)) I2n ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma31 K M (r : ℝ) (truncProc R u_next r ω) (truncProc R u_next r ω)
          ((zeroMeanInclusion 0).comp Φ)) I31n ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma32 K M (r : ℝ) (truncProc R u_next r ω) (truncProc R u_next r ω)
          ((zeroMeanInclusion 0).comp Φ)) I32n ∧
      (∀ᵐ ω ∂P, ∀ t ≤ t₂,
        u_next t ω = truncNFRhs K M R u₀ ((zeroMeanInclusion 0).comp Φ)
          Ψinter I2n I31n I32n u_next t ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Φ0 := (zeroMeanInclusion 0).comp Φ
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  have hK1 : 1 ≤ K := (one_le_truncNFModThreshold R).trans hK
  have hΨ_sup : HasContinuousSupMoment ℱ P T 2 Ψinter :=
    (isStochConvInterZero_iff.1 hΨ).hasContinuousSupMoment
  let Carrier := {v : ℝ≥0 → Ω → RealHSpaceZero 0 //
    HasContinuousSupMoment ℱ P T 2 v ∧ ∀ s ≤ t₁, ∀ ω, v s ω = u_prev s ω}
  have hex_step : ∀ v : Carrier, ∃ (v' I2 I31 I32 : ℝ≥0 → Ω → RealHSpaceZero 0),
      HasContinuousSupMoment ℱ P T 2 v' ∧
      (∀ s ≤ t₁, ∀ ω, v' s ω = u_prev s ω) ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma2 K M (r : ℝ) (truncProc R v.1 r ω) Φ0) I2 ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma31 K M (r : ℝ) (truncProc R v.1 r ω) (truncProc R v.1 r ω) Φ0) I31 ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma32 K M (r : ℝ) (truncProc R v.1 r ω) (truncProc R v.1 r ω) Φ0) I32 ∧
      (∀ t ≤ T, ∀ ω, v' t ω = u_prev (min t t₁) ω +
        (truncNFRhs K M R u₀ Φ0 Ψinter I2 I31 I32 v.1 (max (min t t₂) t₁) ω -
          truncNFRhs K M R u₀ Φ0 Ψinter I2 I31 I32 v.1 t₁ ω)) := by
    intro v
    obtain ⟨I2, I31, I32, hI2, hI31, hI32⟩ := exists_truncNF_wiener hβ K M hR hΦ0
      (fun t ht ↦ v.2.1.stronglyAdapted ht) v.2.1.continuousOn_path
    let RHS := truncNFRhs K M R u₀ Φ0 Ψinter I2 I31 I32 v.1
    have hRHS_sup := hasContinuousSupMoment_truncNFRhs hK1 M hR u₀ hΦ0 hΨ_sup
      hI2.hasContinuousSupMoment hI31.hasContinuousSupMoment hI32.hasContinuousSupMoment
      (fun t ht ↦ v.2.1.stronglyAdapted ht) v.2.1.continuousOn_path
    let v' : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦
      u_prev (min t t₁) ω + (RHS (max (min t t₂) t₁) ω - RHS t₁ ω)
    have hpast' : ∀ s ≤ t₁, ∀ ω, v' s ω = u_prev s ω := fun s hs ω ↦ by
      dsimp only [v']
      rw [min_eq_left hs, min_eq_left (hs.trans ht₁₂), max_eq_right hs, sub_self, add_zero]
    have hv'_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (v' t) := fun t ht ↦ by
      by_cases ht1 : t ≤ t₁
      · have heq : v' t = u_prev t := funext (hpast' t ht1)
        rw [heq]; exact hprev_sup.stronglyAdapted ht
      · have hgt : t₁ < t := lt_of_not_ge ht1
        have hm1 : min t t₁ ≤ t := min_le_left t t₁
        have hm1T : min t t₁ ≤ T := (min_le_right t t₁).trans (ht₁₂.trans ht₂T)
        have hm2 : max (min t t₂) t₁ ≤ t := max_le (min_le_left t t₂) hgt.le
        have hm2T : max (min t t₂) t₁ ≤ T := (max_le (min_le_right t t₂) ht₁₂).trans ht₂T
        exact ((hprev_sup.stronglyAdapted hm1T).mono (ℱ.mono hm1)).add
          (((hRHS_sup.stronglyAdapted hm2T).mono (ℱ.mono hm2)).sub
            ((hRHS_sup.stronglyAdapted (ht₁₂.trans ht₂T)).mono (ℱ.mono hgt.le)))
    have hv'_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v' t ω) (Iic T) := fun ω ↦
      ((hprev_sup.continuousOn_path ω).comp (continuous_id.min continuous_const).continuousOn
        fun _ _ ↦ (min_le_right _ _).trans (ht₁₂.trans ht₂T)).add
        (((hRHS_sup.continuousOn_path ω).comp
          ((continuous_id.min continuous_const).max continuous_const).continuousOn
          fun _ _ ↦ (max_le (min_le_right _ _) ht₁₂).trans ht₂T).sub continuousOn_const)
    have hv'_sup : HasContinuousSupMoment ℱ P T 2 v' := by
      refine ⟨hv'_adapt, hv'_cont, ?_⟩
      have hm := measurable_sSup_norm_image_Iic
        (fun t ht ↦ (hv'_adapt t ht).mono (ℱ.le t)) hv'_cont
      refine (hprev_sup.memLp_sSup_norm.add
        (hRHS_sup.memLp_sSup_norm.const_smul (2 : ℝ))).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖v' t ω‖) '' Iic T) :=
        Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, _, rfl⟩
      dsimp only [v', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := norm_le_sSup_image_Iic ((min_le_right t t₁).trans (ht₁₂.trans ht₂T))
        (hprev_sup.continuousOn_path ω)
      have h2 := norm_le_sSup_image_Iic ((max_le (min_le_right t t₂) ht₁₂).trans ht₂T)
        (hRHS_sup.continuousOn_path ω)
      have h3 := norm_le_sSup_image_Iic (ht₁₂.trans ht₂T) (hRHS_sup.continuousOn_path ω)
      have ht_a := norm_add_le (u_prev (min t t₁) ω) (RHS (max (min t t₂) t₁) ω - RHS t₁ ω)
      have ht_b := norm_sub_le (RHS (max (min t t₂) t₁) ω) (RHS t₁ ω)
      linarith
    exact ⟨v', I2, I31, I32, hv'_sup, hpast', hI2, hI31, hI32, fun _ _ _ ↦ rfl⟩
  let stepFn : Carrier → Carrier := fun v ↦
    ⟨(hex_step v).choose, (hex_step v).choose_spec.choose_spec.choose_spec.choose_spec.1,
      (hex_step v).choose_spec.choose_spec.choose_spec.choose_spec.2.1⟩
  let seq : ℕ → Carrier :=
    Nat.rec ⟨u_prev, hprev_sup, fun _ _ _ ↦ rfl⟩ (fun _ s ↦ stepFn s)
  let Vseq : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0 := fun k ↦ (seq k).1
  have hV_sup (k : ℕ) : HasContinuousSupMoment ℱ P T 2 (Vseq k) := (seq k).2.1
  have hV_past (k : ℕ) : ∀ s ≤ t₁, ∀ ω, Vseq k s ω = u_prev s ω := (seq k).2.2
  let I2seq : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0 := fun k ↦
    (hex_step (seq k)).choose_spec.choose
  let I31seq : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0 := fun k ↦
    (hex_step (seq k)).choose_spec.choose_spec.choose
  let I32seq : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0 := fun k ↦
    (hex_step (seq k)).choose_spec.choose_spec.choose_spec.choose
  have hI2seq (k : ℕ) :=
    (hex_step (seq k)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hI31seq (k : ℕ) :=
    (hex_step (seq k)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hI32seq (k : ℕ) :=
    (hex_step (seq k)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hV_step (k : ℕ) : ∀ t ≤ T, ∀ ω,
      Vseq (k + 1) t ω = u_prev (min t t₁) ω +
        (truncNFRhs K M R u₀ Φ0 Ψinter (I2seq k) (I31seq k) (I32seq k) (Vseq k)
            (max (min t t₂) t₁) ω -
          truncNFRhs K M R u₀ Φ0 Ψinter (I2seq k) (I31seq k) (I32seq k) (Vseq k) t₁ ω) :=
    (hex_step (seq k)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  let D : ℕ → ℝ := fun k ↦
    ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Vseq (k + 1) t ω - Vseq k t ω‖) '' Iic T) ^ 2 ∂P
  have hD_step (k : ℕ) : D (k + 1) ≤ (1 / 4 : ℝ) * D k := by
    have h1 := truncNF_extStep_diff_le hβ hR hK M ht₁₂ ht₂T u₀ hΦ Ψinter u_prev
      (hV_sup (k + 1)) (hV_sup k) (hV_past (k + 1)) (hV_past k)
      (hI2seq (k + 1)) (hI31seq (k + 1)) (hI32seq (k + 1))
      (hI2seq k) (hI31seq k) (hI32seq k)
      (hV_sup (k + 2)) (hV_sup (k + 1)) (hV_step (k + 1)) (hV_step k)
    have hD_nn : 0 ≤ D k := integral_nonneg fun _ ↦ sq_nonneg _
    have hfac : 1 / 20 + 5 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ 2 * (truncNFDriftLip R K Φ) ^ 2 +
        20 * ((t₂ : ℝ) - (t₁ : ℝ)) * truncNFNoiseLipSq R Φ ≤ 1 / 4 := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hfac hD_nn)
  have hD0_nn : 0 ≤ D 0 := integral_nonneg fun _ ↦ sq_nonneg _
  have hD_pow : ∀ k : ℕ, D k ≤ D 0 * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc D (k + 1) ≤ (1 / 4 : ℝ) * D k := hD_step k
        _ ≤ (1 / 4 : ℝ) * (D 0 * (1 / 4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = D 0 * (1 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  let Sk : ℕ → Ω → ℝ := fun k ω ↦
    sSup ((fun t : ℝ≥0 ↦ ‖Vseq (k + 1) t ω - Vseq k t ω‖) '' Iic T)
  let Eset : ℕ → Set Ω := fun k ↦ {ω | (3 / 4 : ℝ) ^ k ≤ Sk k ω}
  have hsum_P : ∑' k : ℕ, P (Eset k) ≠ ⊤ := by
    have hE_le (k : ℕ) : P (Eset k) ≤ ENNReal.ofReal (D 0 * (4 / 9 : ℝ) ^ k) := by
      have hSk_int : Integrable (fun ω ↦ Sk k ω ^ 2) P :=
        ((hV_sup (k + 1)).sub (hV_sup k)).memLp_sSup_norm.integrable_sq
      have hsub : Eset k ⊆ {ω | (9 / 16 : ℝ) ^ k ≤ Sk k ω ^ 2} := fun ω hω ↦ by
        have hsq : ((3 / 4 : ℝ) ^ k) ^ 2 ≤ Sk k ω ^ 2 :=
          pow_le_pow_left₀ (by positivity) hω 2
        have hp : ((3 / 4 : ℝ) ^ k) ^ 2 = (9 / 16 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rwa [hp] at hsq
      have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hSk_int ((9 / 16 : ℝ) ^ k)
      have hpos : (0 : ℝ) < (9 / 16 : ℝ) ^ k := by positivity
      have hreal : P.real (Eset k) ≤ D 0 * (4 / 9 : ℝ) ^ k := by
        have h1 := measureReal_mono hsub (measure_ne_top P _)
        have h2 : P.real {ω | (9 / 16 : ℝ) ^ k ≤ Sk k ω ^ 2} ≤
            (D 0 * (1 / 4 : ℝ) ^ k) / (9 / 16 : ℝ) ^ k :=
          (le_div_iff₀' hpos).2 (hmark.trans (hD_pow k))
        refine h1.trans (h2.trans_eq ?_)
        rw [mul_div_assoc, ← div_pow]; norm_num
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Eset k))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsumR : Summable (fun k : ℕ ↦ D 0 * (4 / 9 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (D 0)
    have hne : ∑' k : ℕ, ENNReal.ofReal (D 0 * (4 / 9 : ℝ) ^ k) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumR]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne (tsum_le_tsum hE_le)
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ Eset k := ae_eventually_notMem hsum_P
  let good : Set Ω := {ω | ∃ N : ℕ, ∀ k ≥ N, Sk k ω < (3 / 4 : ℝ) ^ k}
  have hPgoodc : P goodᶜ = 0 := by
    change P {ω | ¬ ∃ N : ℕ, ∀ k ≥ N, Sk k ω < (3 / 4 : ℝ) ^ k} = 0
    rw [← ae_iff]
    refine hbc.mono fun ω hω ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    exact ⟨N, fun k hk ↦ lt_of_not_ge (hN k hk)⟩
  let bad : Set Ω := toMeasurable P goodᶜ
  have hbad_meas : MeasurableSet bad := measurableSet_toMeasurable P goodᶜ
  have hPbad : P bad = 0 := by rw [measure_toMeasurable, hPgoodc]
  have hbad_F0 : MeasurableSet[ℱ 0] bad := hβ.measurableSet_zero_of_null hbad_meas hPbad
  let u_next : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦
    if ω ∈ bad then u_prev t ω else limUnder atTop (fun k ↦ Vseq k t ω)
  have hgood_of_nbad {ω : Ω} (hω : ω ∉ bad) : ∃ N : ℕ, ∀ k ≥ N, Sk k ω < (3 / 4 : ℝ) ^ k :=
    not_not.1 fun hng ↦ hω (subset_toMeasurable P goodᶜ hng)
  have htail_dist {ω : Ω} (hω : ω ∉ bad) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, ∀ t ≤ T,
        ‖Vseq m t ω - Vseq n t ω‖ ≤ 4 * (3 / 4 : ℝ) ^ n := by
    obtain ⟨N, hN⟩ := hgood_of_nbad hω
    refine ⟨N, fun n hn m hnm t ht ↦ ?_⟩
    have htele : Vseq m t ω - Vseq n t ω =
        ∑ j ∈ Finset.Ico n m, (Vseq (j + 1) t ω - Vseq j t ω) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hm_eq : n + (m - n) = m := Nat.add_sub_cancel' hnm
      conv_lhs => rw [← hm_eq]
      generalize m - n = d
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ, ← ihd, show n + (d + 1) = n + d + 1 by omega]; abel
    rw [htele]
    calc ‖∑ j ∈ Finset.Ico n m, (Vseq (j + 1) t ω - Vseq j t ω)‖
        ≤ ∑ j ∈ Finset.Ico n m, ‖Vseq (j + 1) t ω - Vseq j t ω‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico n m, (3 / 4 : ℝ) ^ j :=
          Finset.sum_le_sum fun j hj ↦
            (norm_le_sSup_image_Iic ht
              (((hV_sup (j + 1)).continuousOn_path ω).sub ((hV_sup j).continuousOn_path ω))).trans
              (hN j (hn.trans (Finset.mem_Ico.1 hj).1)).le
      _ ≤ 4 * (3 / 4 : ℝ) ^ n := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hfac : ∑ k ∈ Finset.range (m - n), (3 / 4 : ℝ) ^ (n + k) =
              (3 / 4 : ℝ) ^ n * ∑ k ∈ Finset.range (m - n), (3 / 4 : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_add _ n k
          rw [hfac, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
          have hdiv : ((3 / 4 : ℝ) ^ (m - n) - 1) / (3 / 4 - 1) =
              4 - 4 * (3 / 4 : ℝ) ^ (m - n) := by ring
          rw [hdiv]
          have hnn1 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n := by positivity
          have hnn2 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (m - n) := by positivity
          nlinarith
  have hlim_pt {ω : Ω} (hω : ω ∉ bad) {t : ℝ≥0} (ht : t ≤ T) :
      Tendsto (fun k ↦ Vseq k t ω) atTop (𝓝 (u_next t ω)) := by
    have hcauchy : CauchySeq (fun k ↦ Vseq k t ω) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := htail_dist hω
      obtain ⟨N₂, hN₂⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0)).const_mul 4).eventually
        (Iio_mem_nhds (by simpa using hε)) |>.exists_forall_of_atTop
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      rcases le_total n m with hnm | hmn
      · rw [dist_eq_norm]
        exact (hN₁ n ((le_max_left _ _).trans hn) m hnm t ht).trans_lt
          (hN₂ n ((le_max_right _ _).trans hn))
      · rw [dist_comm, dist_eq_norm]
        exact (hN₁ m ((le_max_left _ _).trans hm) n hmn t ht).trans_lt
          (hN₂ m ((le_max_right _ _).trans hm))
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have heq : u_next t ω = y := by simp only [u_next, hω, ↓reduceIte, hy.limUnder_eq]
    rwa [heq]
  have hunif_lim : ∀ {ω : Ω}, ω ∉ bad →
      Tendsto (fun n ↦ sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq n t ω‖) '' Iic T)) atTop (𝓝 0) := by
    intro ω hω
    obtain ⟨N, hN⟩ := htail_dist hω
    have hbd_ev : ∀ n ≥ N, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq n t ω‖) '' Iic T) ≤
        4 * (3 / 4 : ℝ) ^ n := fun n hn ↦ by
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact le_of_tendsto (((hlim_pt hω ht).sub tendsto_const_nhds).norm)
        (eventually_atTop.2 ⟨n, fun m hnm ↦ hN n hn m hnm t ht⟩)
    have hzero : Tendsto (fun n : ℕ ↦ 4 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0)).const_mul 4
    exact squeeze_zero'
      (Eventually.of_forall fun _ ↦ Real.sSup_nonneg fun _ hy ↦ by
        rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _)
      (eventually_atTop.2 ⟨N, hbd_ev⟩) hzero
  have hnext_past : ∀ s ≤ t₁, ∀ ω, u_next s ω = u_prev s ω := fun s hs ω ↦ by
    by_cases hω : ω ∈ bad
    · simp [u_next, hω]
    · have hc : Tendsto (fun k : ℕ ↦ Vseq k s ω) atTop (𝓝 (u_prev s ω)) :=
        tendsto_const_nhds.congr fun k ↦ (hV_past k s hs ω).symm
      exact tendsto_nhds_unique (hlim_pt hω (hs.trans (ht₁₂.trans ht₂T))) hc
  have hnext_cont (ω : Ω) : ContinuousOn (fun t ↦ u_next t ω) (Iic T) := by
    by_cases hω : ω ∈ bad
    · exact (hprev_sup.continuousOn_path ω).congr fun t _ ↦ by simp [u_next, hω]
    · have htunif : TendstoUniformlyOn (fun k t ↦ Vseq k t ω) (fun t ↦ u_next t ω)
          atTop (Iic T) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := htail_dist hω
        obtain ⟨N₂, hN₂⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
          Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0)).const_mul 4).eventually
          (Iio_mem_nhds (by simpa using hε)) |>.exists_forall_of_atTop
        refine eventually_atTop.2 ⟨max N N₂, fun n hn t ht ↦ ?_⟩
        rw [dist_eq_norm]
        exact (le_of_tendsto (((hlim_pt hω ht).sub tendsto_const_nhds).norm)
          (eventually_atTop.2 ⟨n, fun m hnm ↦
            hN n ((le_max_left _ _).trans hn) m hnm t ht⟩)).trans_lt
          (hN₂ n ((le_max_right _ _).trans hn))
      exact htunif.continuousOn
        (Eventually.of_forall fun k ↦ (hV_sup k).continuousOn_path ω).frequently
  have hnext_adapt (t : ℝ≥0) (ht : t ≤ T) : StronglyMeasurable[ℱ t] (u_next t) := by
    let Yk : ℕ → Ω → RealHSpaceZero 0 := fun k ω ↦
      if ω ∈ bad then u_prev t ω else Vseq k t ω
    have hYk_sm (k : ℕ) : StronglyMeasurable[ℱ t] (Yk k) := by
      have heq : Yk k = bad.piecewise (u_prev t) (Vseq k t) := rfl
      rw [heq]
      exact StronglyMeasurable.piecewise (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) bad hbad_F0)
        (hprev_sup.stronglyAdapted ht) ((hV_sup k).stronglyAdapted ht)
    refine stronglyMeasurable_of_tendsto atTop hYk_sm ?_
    rw [tendsto_pi_nhds]; intro ω
    by_cases hω : ω ∈ bad
    · simp only [Yk, u_next, hω, ↓reduceIte]; exact tendsto_const_nhds
    · simpa only [Yk, hω, ↓reduceIte] using hlim_pt hω ht
  obtain ⟨I2n, I31n, I32n, hI2n, hI31n, hI32n⟩ := exists_truncNF_wiener hβ K M hR hΦ0
    hnext_adapt hnext_cont
  have hRHSn_sup := hasContinuousSupMoment_truncNFRhs hK1 M hR u₀ hΦ0 hΨ_sup
    hI2n.hasContinuousSupMoment hI31n.hasContinuousSupMoment hI32n.hasContinuousSupMoment
    hnext_adapt hnext_cont
  -- Show E[sup_{t ≤ T} ‖u_next t - Vseq n t‖^2] → 0 by Fatou (`lintegral_liminf_le'`)
  let Rn : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq n t ω‖) '' Iic T)
  have hRn_meas (n : ℕ) : Measurable (Rn n) :=
    measurable_sSup_norm_image_Iic
      (fun t ht ↦ ((hnext_adapt t ht).sub ((hV_sup n).stronglyAdapted ht)).mono (ℱ.le t))
      (fun ω ↦ (hnext_cont ω).sub ((hV_sup n).continuousOn_path ω))
  have hRn_bd (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (Rn n ω ^ 2) ∂P ≤
      ENNReal.ofReal (8 * D 0 * (1 / 4 : ℝ) ^ n) := by
    let Rnm : ℕ → Ω → ℝ := fun m ω ↦
      sSup ((fun t : ℝ≥0 ↦ ‖Vseq (n + m) t ω - Vseq n t ω‖) '' Iic T)
    have hRnm_meas (m : ℕ) : Measurable (Rnm m) :=
      measurable_sSup_norm_image_Iic
        (fun t ht ↦ (((hV_sup (n + m)).stronglyAdapted ht).sub
          ((hV_sup n).stronglyAdapted ht)).mono (ℱ.le t))
        (fun ω ↦ ((hV_sup (n + m)).continuousOn_path ω).sub ((hV_sup n).continuousOn_path ω))
    have hnbad_ae : ∀ᵐ ω ∂P, ω ∉ bad := by rw [ae_iff]; simpa using hPbad
    have hRnm_lim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ ENNReal.ofReal (Rnm m ω ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (Rn n ω ^ 2))) := by
      filter_upwards [hnbad_ae] with ω hω
      refine (ENNReal.continuous_ofReal.tendsto _).comp (((continuous_pow 2).tendsto _).comp ?_)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (by simpa only [Function.comp_def, add_comm] using
          (hunif_lim hω).comp (tendsto_add_atTop_nat n))
      rw [Real.norm_eq_abs]
      have h1 : Rnm m ω ≤ Rn n ω + Rn (n + m) ω := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have htri : ‖Vseq (n + m) t ω - Vseq n t ω‖ ≤
            ‖u_next t ω - Vseq n t ω‖ + ‖u_next t ω - Vseq (n + m) t ω‖ := by
          have : Vseq (n + m) t ω - Vseq n t ω =
              (u_next t ω - Vseq n t ω) - (u_next t ω - Vseq (n + m) t ω) := by abel
          rw [this]; exact norm_sub_le _ _
        exact htri.trans (add_le_add
          (norm_le_sSup_image_Iic ht ((hnext_cont ω).sub ((hV_sup n).continuousOn_path ω)))
          (norm_le_sSup_image_Iic ht ((hnext_cont ω).sub ((hV_sup (n + m)).continuousOn_path ω))))
      have h2 : Rn n ω ≤ Rnm m ω + Rn (n + m) ω := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have htri : ‖u_next t ω - Vseq n t ω‖ ≤
            ‖Vseq (n + m) t ω - Vseq n t ω‖ + ‖u_next t ω - Vseq (n + m) t ω‖ := by
          have : u_next t ω - Vseq n t ω =
              (Vseq (n + m) t ω - Vseq n t ω) + (u_next t ω - Vseq (n + m) t ω) := by abel
          rw [this]; exact norm_add_le _ _
        exact htri.trans (add_le_add
          (norm_le_sSup_image_Iic ht
            (((hV_sup (n + m)).continuousOn_path ω).sub ((hV_sup n).continuousOn_path ω)))
          (norm_le_sSup_image_Iic ht ((hnext_cont ω).sub ((hV_sup (n + m)).continuousOn_path ω))))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hRnm_int_le (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (Rnm m ω ^ 2) ∂P ≤
        ENNReal.ofReal (8 * D 0 * (1 / 4 : ℝ) ^ n) := by
      have hpt (ω : Ω) : Rnm m ω ^ 2 ≤
          2 * ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * Sk (n + k) ω ^ 2 := by
        have htele : Rnm m ω ≤ ∑ k ∈ Finset.range m, Sk (n + k) ω := by
          refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
          rintro _ ⟨t, ht, rfl⟩
          have hsum_eq : Vseq (n + m) t ω - Vseq n t ω =
              ∑ k ∈ Finset.range m, (Vseq (n + k + 1) t ω - Vseq (n + k) t ω) := by
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, ← ihm, show n + (m + 1) = n + m + 1 by omega]; abel
          dsimp only; rw [hsum_eq]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
            norm_le_sSup_image_Iic ht (((hV_sup (n + k + 1)).continuousOn_path ω).sub
              ((hV_sup (n + k)).continuousOn_path ω)))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
          (fun k ↦ (1 / Real.sqrt 2) ^ k) (fun k ↦ (Real.sqrt 2) ^ k * Sk (n + k) ω)
        have hprod : ∑ k ∈ Finset.range m,
            (1 / Real.sqrt 2) ^ k * ((Real.sqrt 2) ^ k * Sk (n + k) ω) =
            ∑ k ∈ Finset.range m, Sk (n + k) ω :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← mul_assoc, ← mul_pow, one_div_mul_cancel (Real.sqrt_ne_zero'.2 two_pos),
              one_pow, one_mul]
        have hsq1 : ∑ k ∈ Finset.range m, ((1 / Real.sqrt 2) ^ k) ^ 2 =
            ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow, Real.sq_sqrt zero_le_two]
        have hsq2 : ∑ k ∈ Finset.range m, ((Real.sqrt 2) ^ k * Sk (n + k) ω) ^ 2 =
            ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * Sk (n + k) ω ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt zero_le_two]
        have hgeom : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
          linarith [show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ m by ring]
        rw [hprod, hsq1, hsq2] at hcs
        have hnn : 0 ≤ Rnm m ω := Real.sSup_nonneg fun _ hy ↦ by
          rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
        exact (pow_le_pow_left₀ hnn htele 2).trans
          (hcs.trans (mul_le_mul_of_nonneg_right hgeom
            (Finset.sum_nonneg fun _ _ ↦ by positivity)))
      have hRnm_int : Integrable (fun ω ↦ Rnm m ω ^ 2) P :=
        ((hV_sup (n + m)).sub (hV_sup n)).memLp_sSup_norm.integrable_sq
      have hSk_i (k : ℕ) : Integrable (fun ω ↦ Sk (n + k) ω ^ 2) P :=
        ((hV_sup (n + k + 1)).sub (hV_sup (n + k))).memLp_sSup_norm.integrable_sq
      have hle_real : ∫ ω, Rnm m ω ^ 2 ∂P ≤ 8 * D 0 * (1 / 4 : ℝ) ^ n := by
        calc ∫ ω, Rnm m ω ^ 2 ∂P
            ≤ ∫ ω, 2 * ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * Sk (n + k) ω ^ 2 ∂P :=
              integral_mono hRnm_int
                ((integrable_finsetSum _ fun k _ ↦ (hSk_i k).const_mul _).const_mul 2) hpt
          _ = 2 * ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * D (n + k) := by
              rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hSk_i k).const_mul _]
              congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
          _ ≤ 2 * ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * (D 0 * (1 / 4 : ℝ) ^ (n + k)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hD_pow (n + k)) (by positivity)) zero_le_two
          _ = (2 * D 0 * (1 / 4 : ℝ) ^ n) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [pow_add]
              have h24 : (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
                rw [← mul_pow]; norm_num
              calc 2 * ((2 : ℝ) ^ k * (D 0 * ((1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ k)))
                  = 2 * D 0 * (1 / 4 : ℝ) ^ n * ((2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
                _ = 2 * D 0 * (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := by rw [h24]
          _ ≤ 8 * D 0 * (1 / 4 : ℝ) ^ n := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
              have hd : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) ≤ 4 := by
                linarith [show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ m by ring]
              calc (2 * D 0 * (1 / 4 : ℝ) ^ n) * (((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1))
                  ≤ (2 * D 0 * (1 / 4 : ℝ) ^ n) * 4 :=
                    mul_le_mul_of_nonneg_left hd (by positivity)
                _ = 8 * D 0 * (1 / 4 : ℝ) ^ n := by ring
      rw [← ofReal_integral_eq_lintegral_ofReal hRnm_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle_real
    have heq_l : ∫⁻ ω, ENNReal.ofReal (Rn n ω ^ 2) ∂P =
        ∫⁻ ω, liminf (fun m ↦ ENNReal.ofReal (Rnm m ω ^ 2)) atTop ∂P :=
      lintegral_congr_ae (hRnm_lim.mono fun _ hω ↦ hω.liminf_eq.symm)
    rw [heq_l]
    exact (lintegral_liminf_le fun m ↦ ((hRnm_meas m).pow_const 2).ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hRnm_int_le).frequently)
  have hRn_int (n : ℕ) : Integrable (fun ω ↦ Rn n ω ^ 2) P :=
    ⟨((hRn_meas n).pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact (hRn_bd n).trans_lt ENNReal.ofReal_lt_top⟩
  have hl2_lim : Tendsto (fun n : ℕ ↦
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq n t ω‖) '' Iic T) ^ 2 ∂P) atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun n : ℕ ↦ 8 * D 0 * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0)).const_mul (8 * D 0)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hrhs_lim
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (hRn_int n) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hRn_bd n
  have hnext_sup : HasContinuousSupMoment ℱ P T 2 u_next := by
    refine ⟨hnext_adapt, hnext_cont, ?_⟩
    have hm := measurable_sSup_norm_image_Iic
      (fun t ht ↦ (hnext_adapt t ht).mono (ℱ.le t)) hnext_cont
    have hR0_mem : MemLp (Rn 0) 2 P :=
      (memLp_two_iff_integrable_sq (hRn_meas 0).aestronglyMeasurable).2 (hRn_int 0)
    refine (hR0_mem.add (hV_sup 0).memLp_sSup_norm).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω‖) '' Iic T) :=
      Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := norm_le_sSup_image_Iic ht ((hnext_cont ω).sub ((hV_sup 0).continuousOn_path ω))
    have h2 := norm_le_sSup_image_Iic ht ((hV_sup 0).continuousOn_path ω)
    have htri : ‖u_next t ω‖ ≤ ‖u_next t ω - Vseq 0 t ω‖ + ‖Vseq 0 t ω‖ := by
      simpa using norm_add_le (u_next t ω - Vseq 0 t ω) (Vseq 0 t ω)
    exact htri.trans (add_le_add h1 h2)
  -- Identify u_next with the extension step of u_next itself via L^2 limit
  let Y_next : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦
    u_prev (min t t₁) ω +
      (truncNFRhs K M R u₀ Φ0 Ψinter I2n I31n I32n u_next (max (min t t₂) t₁) ω -
        truncNFRhs K M R u₀ Φ0 Ψinter I2n I31n I32n u_next t₁ ω)
  have hYnext_sup : HasContinuousSupMoment ℱ P T 2 Y_next := by
    have hpast_y : ∀ s ≤ t₁, ∀ ω, Y_next s ω = u_prev s ω := fun s hs ω ↦ by
      dsimp only [Y_next]
      rw [min_eq_left hs, min_eq_left (hs.trans ht₁₂), max_eq_right hs, sub_self, add_zero]
    have had_y : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Y_next t) := fun t ht ↦ by
      by_cases ht1 : t ≤ t₁
      · have heq : Y_next t = u_prev t := funext (hpast_y t ht1)
        rw [heq]; exact hprev_sup.stronglyAdapted ht
      · have hgt : t₁ < t := lt_of_not_ge ht1
        exact ((hprev_sup.stronglyAdapted ((min_le_right t t₁).trans (ht₁₂.trans ht₂T))).mono
          (ℱ.mono (min_le_left t t₁))).add
          (((hRHSn_sup.stronglyAdapted ((max_le (min_le_right t t₂) ht₁₂).trans ht₂T)).mono
            (ℱ.mono (max_le (min_le_left t t₂) hgt.le))).sub
            ((hRHSn_sup.stronglyAdapted (ht₁₂.trans ht₂T)).mono (ℱ.mono hgt.le)))
    have hco_y : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ Y_next t ω) (Iic T) := fun ω ↦
      ((hprev_sup.continuousOn_path ω).comp (continuous_id.min continuous_const).continuousOn
        fun _ _ ↦ (min_le_right _ _).trans (ht₁₂.trans ht₂T)).add
        (((hRHSn_sup.continuousOn_path ω).comp
          ((continuous_id.min continuous_const).max continuous_const).continuousOn
          fun _ _ ↦ (max_le (min_le_right _ _) ht₁₂).trans ht₂T).sub continuousOn_const)
    refine ⟨had_y, hco_y, ?_⟩
    have hm := measurable_sSup_norm_image_Iic (fun t ht ↦ (had_y t ht).mono (ℱ.le t)) hco_y
    refine (hprev_sup.memLp_sSup_norm.add
      (hRHSn_sup.memLp_sSup_norm.const_smul (2 : ℝ))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Y_next t ω‖) '' Iic T) :=
      Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨t, _, rfl⟩
    dsimp only [Y_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := norm_le_sSup_image_Iic ((min_le_right t t₁).trans (ht₁₂.trans ht₂T))
      (hprev_sup.continuousOn_path ω)
    have h2 := norm_le_sSup_image_Iic ((max_le (min_le_right t t₂) ht₁₂).trans ht₂T)
      (hRHSn_sup.continuousOn_path ω)
    have h3 := norm_le_sSup_image_Iic (ht₁₂.trans ht₂T) (hRHSn_sup.continuousOn_path ω)
    linarith [norm_add_le (u_prev (min t t₁) ω)
      (truncNFRhs K M R u₀ Φ0 Ψinter I2n I31n I32n u_next (max (min t t₂) t₁) ω -
        truncNFRhs K M R u₀ Φ0 Ψinter I2n I31n I32n u_next t₁ ω),
      norm_sub_le (truncNFRhs K M R u₀ Φ0 Ψinter I2n I31n I32n u_next (max (min t t₂) t₁) ω)
        (truncNFRhs K M R u₀ Φ0 Ψinter I2n I31n I32n u_next t₁ ω)]
  have hdiff_zero : ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Y_next t ω‖) '' Iic T) ^ 2 ∂P = 0 := by
    have hle_k (k : ℕ) :
        ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Y_next t ω‖) '' Iic T) ^ 2 ∂P ≤
          2 * (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq (k + 1) t ω‖) '' Iic T) ^ 2 ∂P) +
            (1 / 2 : ℝ) *
              ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq k t ω‖) '' Iic T) ^ 2 ∂P := by
      have hstep_k := truncNF_extStep_diff_le hβ hR hK M ht₁₂ ht₂T u₀ hΦ Ψinter u_prev
        hnext_sup (hV_sup k) hnext_past (hV_past k)
        hI2n hI31n hI32n (hI2seq k) (hI31seq k) (hI32seq k)
        hYnext_sup (hV_sup (k + 1)) (fun _ _ _ ↦ rfl) (hV_step k)
      have hfac : 1 / 20 + 5 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ 2 * (truncNFDriftLip R K Φ) ^ 2 +
          20 * ((t₂ : ℝ) - (t₁ : ℝ)) * truncNFNoiseLipSq R Φ ≤ 1 / 4 := by linarith
      have hstep_k' : ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Y_next t ω - Vseq (k + 1) t ω‖) '' Iic T) ^ 2 ∂P ≤
          (1 / 4 : ℝ) *
            ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq k t ω‖) '' Iic T) ^ 2 ∂P :=
        hstep_k.trans (mul_le_mul_of_nonneg_right hfac (integral_nonneg fun _ ↦ sq_nonneg _))
      have hi0 := (hnext_sup.sub hYnext_sup).memLp_sSup_norm.integrable_sq
      have hi1 := (hnext_sup.sub (hV_sup (k + 1))).memLp_sSup_norm.integrable_sq
      have hi2 := (hYnext_sup.sub (hV_sup (k + 1))).memLp_sSup_norm.integrable_sq
      have hpt : ∀ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Y_next t ω‖) '' Iic T) ^ 2 ≤
          2 * sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq (k + 1) t ω‖) '' Iic T) ^ 2 +
            2 * sSup ((fun t : ℝ≥0 ↦ ‖Y_next t ω - Vseq (k + 1) t ω‖) '' Iic T) ^ 2 := fun ω ↦ by
        have hsup : sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Y_next t ω‖) '' Iic T) ≤
            sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq (k + 1) t ω‖) '' Iic T) +
              sSup ((fun t : ℝ≥0 ↦ ‖Y_next t ω - Vseq (k + 1) t ω‖) '' Iic T) := by
          refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
          rintro _ ⟨t, ht, rfl⟩
          have htri : ‖u_next t ω - Y_next t ω‖ ≤
              ‖u_next t ω - Vseq (k + 1) t ω‖ + ‖Y_next t ω - Vseq (k + 1) t ω‖ := by
            have : u_next t ω - Y_next t ω =
                (u_next t ω - Vseq (k + 1) t ω) - (Y_next t ω - Vseq (k + 1) t ω) := by abel
            rw [this]; exact norm_sub_le _ _
          exact htri.trans (add_le_add
            (norm_le_sSup_image_Iic ht
              ((hnext_cont ω).sub ((hV_sup (k + 1)).continuousOn_path ω)))
            (norm_le_sSup_image_Iic ht
              ((hYnext_sup.continuousOn_path ω).sub ((hV_sup (k + 1)).continuousOn_path ω))))
        have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Y_next t ω‖) '' Iic T) :=
          Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
        have hsq := pow_le_pow_left₀ hnn hsup 2
        nlinarith [sq_nonneg (sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq (k + 1) t ω‖) '' Iic T) -
          sSup ((fun t : ℝ≥0 ↦ ‖Y_next t ω - Vseq (k + 1) t ω‖) '' Iic T))]
      have hm := integral_mono hi0 ((hi1.const_mul 2).fun_add (hi2.const_mul 2)) hpt
      rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
        integral_const_mul] at hm
      linarith
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        2 * (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq (k + 1) t ω‖) '' Iic T) ^ 2 ∂P) +
          (1 / 2 : ℝ) *
            ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_next t ω - Vseq k t ω‖) '' Iic T) ^ 2 ∂P)
        atTop (𝓝 0) := by
      have h1 := (hl2_lim.comp (tendsto_add_atTop_nat 1)).const_mul 2
      have h2 := hl2_lim.const_mul (1 / 2 : ℝ)
      simpa using h1.add h2
    exact le_antisymm (ge_of_tendsto hlim_rhs (Eventually.of_forall hle_k))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_eq_Y : ∀ᵐ ω ∂P, ∀ t ≤ T, u_next t ω = Y_next t ω := by
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hnext_sup.sub hYnext_sup).memLp_sSup_norm.integrable_sq).1 hdiff_zero
    filter_upwards [hae0] with ω hω t ht
    have hle := norm_le_sSup_image_Iic (f := fun r : ℝ≥0 ↦ u_next r ω - Y_next r ω) ht
      ((hnext_cont ω).sub (hYnext_sup.continuousOn_path ω))
    have hs0 : sSup ((fun r : ℝ≥0 ↦ ‖u_next r ω - Y_next r ω‖) '' Iic T) = 0 :=
      sq_eq_zero_iff.1 hω
    rw [hs0] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  -- Identify RHS(u_next) at `t₁` with `u_prev t₁` using `u_next = u_prev` on `[0, t₁]`
  obtain ⟨I2p, I31p, I32p, hI2p, hI31p, hI32p, hprev_ae⟩ := hprev_sol
  have hτ1_le : ∀ _ : Ω, t₁ ≤ T := fun _ ↦ ht₁₂.trans ht₂T
  have hτ1_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω : Ω | t₁ ≤ r} := fun r _ ↦ by
    by_cases h : t₁ ≤ r
    · rw [show {ω : Ω | t₁ ≤ r} = univ from eq_univ_of_forall fun _ ↦ h]
      exact @MeasurableSet.univ Ω (ℱ r)
    · rw [show {ω : Ω | t₁ ≤ r} = ∅ from eq_empty_of_forall_notMem fun _ hr ↦ h hr]
      exact @MeasurableSet.empty Ω (ℱ r)
  have htr_past : ∀ r ≤ t₁, ∀ ω, truncProc R u_next r ω = truncProc R u_prev r ω :=
    fun r hr ω ↦ truncProc_eq_of_eq_on_Iic R fun s hs ↦ hnext_past s (hs.trans hr) ω
  have hI2_t1 : ∀ᵐ ω ∂P, ∀ s ≤ t₁, I2n s ω = I2p s ω := by
    have hae := (hI2n.stopped hβ hτ1_le hτ1_stop).ae_forall_eq_of_ae_eq hβ
      (hI2p.stopped hβ hτ1_le hτ1_stop) (Eventually.of_forall fun ω ↦
        Eventually.of_forall fun s ↦ by
          split_ifs with h
          · rw [htr_past s.toNNReal h ω]
          · rfl)
    filter_upwards [hae] with ω hω s hs
    simpa only [min_eq_left hs] using hω s (hs.trans (ht₁₂.trans ht₂T))
  have hI31_t1 : ∀ᵐ ω ∂P, ∀ s ≤ t₁, I31n s ω = I31p s ω := by
    have hae := (hI31n.stopped hβ hτ1_le hτ1_stop).ae_forall_eq_of_ae_eq hβ
      (hI31p.stopped hβ hτ1_le hτ1_stop) (Eventually.of_forall fun ω ↦
        Eventually.of_forall fun s ↦ by
          split_ifs with h
          · rw [htr_past s.toNNReal h ω]
          · rfl)
    filter_upwards [hae] with ω hω s hs
    simpa only [min_eq_left hs] using hω s (hs.trans (ht₁₂.trans ht₂T))
  have hI32_t1 : ∀ᵐ ω ∂P, ∀ s ≤ t₁, I32n s ω = I32p s ω := by
    have hae := (hI32n.stopped hβ hτ1_le hτ1_stop).ae_forall_eq_of_ae_eq hβ
      (hI32p.stopped hβ hτ1_le hτ1_stop) (Eventually.of_forall fun ω ↦
        Eventually.of_forall fun s ↦ by
          split_ifs with h
          · rw [htr_past s.toNNReal h ω]
          · rfl)
    filter_upwards [hae] with ω hω s hs
    simpa only [min_eq_left hs] using hω s (hs.trans (ht₁₂.trans ht₂T))
  refine ⟨u_next, I2n, I31n, I32n, hnext_sup, hnext_past, hI2n, hI31n, hI32n, ?_⟩
  filter_upwards [hae_eq_Y, hprev_ae, hI2_t1, hI31_t1, hI32_t1] with
    ω hYω hpω h2ω h31ω h32ω t ht
  have hRHS_past_eq : ∀ s ≤ t₁,
      truncNFRhs K M R u₀ Φ0 Ψinter I2n I31n I32n u_next s ω =
        truncNFRhs K M R u₀ Φ0 Ψinter I2p I31p I32p u_prev s ω := fun s hs ↦ by
    unfold truncNFRhs
    rw [htr_past s hs ω, htr_past 0 (zero_le : (0 : ℝ≥0) ≤ t₁) ω,
      h2ω s hs, h31ω s hs, h32ω s hs]
    congr 5
    exact setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
      rw [htr_past r.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs) ω]
  by_cases ht1 : t ≤ t₁
  · rw [hnext_past t ht1 ω, hpω t ht1, ← hRHS_past_eq t ht1]
  · have hgt : t₁ < t := lt_of_not_ge ht1
    rw [hYω t (ht.trans ht₂T)]
    dsimp only [Y_next]
    rw [min_eq_right hgt.le, min_eq_left ht, max_eq_left hgt.le,
      hpω t₁ le_rfl, ← hRHS_past_eq t₁ le_rfl, add_sub_cancel]

/-- **Global-on-$[0, T]$ existence (`exists_truncNF_sol`, Lemma 5.4 `\label{LEM:main}` Part 1)**:
for any $R > 0$, $K \ge K_*(R)$, `M : Option ℕ`, $T \ge 0$, $u_0 \in L^2_0(\mathbb{T})$, and
Hilbert–Schmidt $\Phi : L^2(\mathbb{T}) \to L^2_0(\mathbb{T})$ with interaction stochastic
convolution $\bm{\Psi}$, there exists an adapted continuous process $\bm{u}$ in
$L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$ solving eq. (5.17) (`IsTruncStochNFSolOn`) on
$[0, T]$. -/
theorem exists_truncNF_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} {R : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K) (M : Option ℕ)
    (T : ℝ≥0) (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    ∃ bm_u : ℝ≥0 → Ω → RealHSpaceZero 0,
      HasContinuousSupMoment ℱ P T 2 bm_u ∧
      IsTruncStochNFSolOn ℱ P β K M R T u₀ Φ Ψinter bm_u := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Φ0 := (zeroMeanInclusion 0).comp Φ
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  let LD := truncNFDriftLip R K Φ
  let LΓ2 := truncNFNoiseLipSq R Φ
  have hLD_nn : 0 ≤ LD := truncNFDriftLip_nonneg R K Φ
  have hLΓ_nn : 0 ≤ LΓ2 := truncNFNoiseLipSq_nonneg R Φ
  -- Explicit step bound δ_* > 0 so 5 * δ^2 * LD^2 + 20 * δ * LΓ2 ≤ 1/8 for 0 ≤ δ ≤ δ_*
  let denom : ℝ := 80 * LD + 320 * LΓ2 + 1
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let δ_star : ℝ := 1 / denom
  have hδ_pos : 0 < δ_star := div_pos one_pos hdenom_pos
  let N_steps : ℕ := Nat.ceil ((T : ℝ) / δ_star) + 1
  have hN_pos_nat : 0 < N_steps := by dsimp [N_steps]; omega
  have hN_pos : 0 < (N_steps : ℝ) := Nat.cast_pos.2 hN_pos_nat
  have hN_ne_nn : (N_steps : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN_pos_nat.ne'
  let grid : ℕ → ℝ≥0 := fun m ↦ ((m : ℝ≥0) / (N_steps : ℝ≥0)) * T
  have hgrid_0 : grid 0 = 0 := by simp [grid]
  have hgrid_N : grid N_steps = T := by
    dsimp only [grid]
    rw [div_self hN_ne_nn, one_mul]
  have hgrid_le {m : ℕ} (hm : m ≤ N_steps) : grid m ≤ T := by
    dsimp only [grid]
    exact mul_le_of_le_one_left (zero_le : (0 : ℝ≥0) ≤ T)
      ((div_le_one (Nat.cast_pos.2 hN_pos_nat)).2 (Nat.cast_le.2 hm))
  have hgrid_mono {m : ℕ} : grid m ≤ grid (m + 1) := by
    dsimp only [grid]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ m))
        (zero_le : (0 : ℝ≥0) ≤ (N_steps : ℝ≥0))) (zero_le : (0 : ℝ≥0) ≤ T)
  have hstep_small (m : ℕ) :
      5 * ((grid (m + 1) : ℝ) - (grid m : ℝ)) ^ 2 * LD ^ 2 +
        20 * ((grid (m + 1) : ℝ) - (grid m : ℝ)) * LΓ2 ≤ 1 / 8 := by
    have hdiff_eq : (grid (m + 1) : ℝ) - (grid m : ℝ) = (T : ℝ) / (N_steps : ℝ) := by
      dsimp only [grid]
      push_cast
      field_simp [hN_pos.ne']
      ring
    rw [hdiff_eq]
    set δ : ℝ := (T : ℝ) / (N_steps : ℝ)
    have hδ_nn : 0 ≤ δ := div_nonneg (NNReal.coe_nonneg T) hN_pos.le
    have hδ_le : δ ≤ δ_star := by
      have hceil : (T : ℝ) / δ_star ≤ (N_steps : ℝ) := by
        dsimp only [N_steps]; push_cast
        linarith [Nat.le_ceil ((T : ℝ) / δ_star)]
      have h1 : (T : ℝ) ≤ δ_star * (N_steps : ℝ) :=
        ((div_le_iff₀ hδ_pos).1 hceil).trans_eq (mul_comm _ _)
      exact (div_le_iff₀ hN_pos).2 h1
    have hδ_LD : δ * LD ≤ 1 / 80 := by
      calc δ * LD ≤ δ_star * LD := mul_le_mul_of_nonneg_right hδ_le hLD_nn
        _ = LD / denom := by dsimp [δ_star]; ring
        _ ≤ 1 / 80 := (div_le_iff₀ hdenom_pos).2 (by dsimp [denom]; linarith)
    have hδ_LΓ : δ * LΓ2 ≤ 1 / 320 := by
      calc δ * LΓ2 ≤ δ_star * LΓ2 := mul_le_mul_of_nonneg_right hδ_le hLΓ_nn
        _ = LΓ2 / denom := by dsimp [δ_star]; ring
        _ ≤ 1 / 320 := (div_le_iff₀ hdenom_pos).2 (by dsimp [denom]; linarith)
    have h1 : 5 * δ ^ 2 * LD ^ 2 ≤ 5 * (1 / 80 : ℝ) ^ 2 := by
      have hsq : (δ * LD) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hδ_nn hLD_nn) hδ_LD 2
      calc 5 * δ ^ 2 * LD ^ 2 = 5 * (δ * LD) ^ 2 := by ring
        _ ≤ 5 * (1 / 80 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    have h2 : 20 * δ * LΓ2 ≤ 20 * (1 / 320 : ℝ) := by
      calc 20 * δ * LΓ2 = 20 * (δ * LΓ2) := by ring
        _ ≤ 20 * (1 / 320 : ℝ) := mul_le_mul_of_nonneg_left hδ_LΓ (by norm_num)
    linarith [h1, h2, (by norm_num : 5 * (1 / 80 : ℝ) ^ 2 + 20 * (1 / 320 : ℝ) ≤ 1 / 8)]
  have hind : ∀ m ≤ N_steps, ∃ u_m I2m I31m I32m : ℝ≥0 → Ω → RealHSpaceZero 0,
      HasContinuousSupMoment ℱ P T 2 u_m ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma2 K M (r : ℝ) (truncProc R u_m r ω) Φ0) I2m ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma31 K M (r : ℝ) (truncProc R u_m r ω) (truncProc R u_m r ω) Φ0) I31m ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma32 K M (r : ℝ) (truncProc R u_m r ω) (truncProc R u_m r ω) Φ0) I32m ∧
      (∀ᵐ ω ∂P, ∀ t ≤ grid m,
        u_m t ω = truncNFRhs K M R u₀ Φ0 Ψinter I2m I31m I32m u_m t ω) := by
    intro m hm
    induction m with
    | zero =>
      let u0_p : ℝ≥0 → Ω → RealHSpaceZero 0 := fun _ _ ↦ u₀
      have hu0_sup : HasContinuousSupMoment ℱ P T 2 u0_p := by
        refine ⟨fun _ _ ↦ stronglyMeasurable_const, fun _ ↦ continuousOn_const, ?_⟩
        have heq : (fun _ : Ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖u₀‖) '' Iic T)) = fun _ ↦ ‖u₀‖ := by
          funext _; rw [(nonempty_Iic (a := T)).image_const ‖u₀‖, csSup_singleton]
        rw [heq]; exact memLp_const ‖u₀‖
      obtain ⟨I2_0, I31_0, I32_0, hI2_0, hI31_0, hI32_0⟩ := exists_truncNF_wiener hβ K M hR hΦ0
        (fun t ht ↦ hu0_sup.stronglyAdapted ht) hu0_sup.continuousOn_path
      refine ⟨u0_p, I2_0, I31_0, I32_0, hu0_sup, hI2_0, hI31_0, hI32_0, ?_⟩
      refine Eventually.of_forall fun ω t ht ↦ ?_
      rw [hgrid_0] at ht
      have ht0 : t = 0 := le_zero_iff.1 ht
      rw [ht0]
      exact (truncNFRhs_zero K M R u₀ Φ0
        ((isStochConvInterZero_iff.1 hΨ).eval_zero ω)
        (hI2_0.eval_zero ω) (hI31_0.eval_zero ω) (hI32_0.eval_zero ω)).symm
    | succ m ihm =>
      obtain ⟨u_m, I2m, I31m, I32m, hum_sup, hI2m, hI31m, hI32m, hum_sol⟩ :=
        ihm (Nat.le_of_succ_le hm)
      obtain ⟨u_next, I2n, I31n, I32n, hnext_sup, _, hI2n, hI31n, hI32n, hnext_sol⟩ :=
        exists_truncNF_subinterval_step hβ hR hK M hgrid_mono (hgrid_le hm)
          u₀ hΦ (hstep_small m) hΨ hum_sup ⟨I2m, I31m, I32m, hI2m, hI31m, hI32m, hum_sol⟩
      exact ⟨u_next, I2n, I31n, I32n, hnext_sup, hI2n, hI31n, hI32n, hnext_sol⟩
  obtain ⟨bm_u, I2, I31, I32, hbm_sup, hI2, hI31, hI32, hbm_sol⟩ := hind N_steps le_rfl
  rw [hgrid_N] at hbm_sol
  exact ⟨bm_u, hbm_sup, I2, I31, I32, hI2, hI31, hI32, hbm_sol⟩

end SubintervalExistence

end Papers.arxiv_2610_29935

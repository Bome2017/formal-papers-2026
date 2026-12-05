module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.Method

import all Papers.arxiv_2608_18391.Method
import TauCeti.Probability.Moments.Azuma
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalProbability

/-!
# Online Sliding-Window 1-Bit MLE Consistency and Mean-Square Rate

Step 1 of `thm:wadd` from Liyan Xie and Martina Cardone, *Quickest Change Detection in Parametric
Models With 1-Bit Measurements* (`arXiv:2608.18391v1`), proving uniform `O(1 / w)` conditional
MSE bounds (`aquteEst_cond_mse_le`, `condExp_aquteEst_sq_sub_le`) under `(A1)`–`(A5)`
(`ITW_Final_Final.tex`, `sec:MainResult`, `eq:BoundExpDiffTheSquare`).
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Smoothness, Log-Likelihood Derivatives, and Uniform Bounds -/

private noncomputable def cdfProd (P_X : ℝ → Measure ℝ) (p : ℝ × ℝ) : ℝ := cdf (P_X p.1) p.2

private noncomputable def d1Cdf (P_X : ℝ → Measure ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (cdfProd P_X) p (1, 0)

private noncomputable def d2Cdf (P_X : ℝ → Measure ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (d1Cdf P_X) p (1, 0)

private noncomputable def d3Cdf (P_X : ℝ → Measure ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (d2Cdf P_X) p (1, 0)

private lemma measurable_dir (f : ℝ × ℝ → ℝ) (θ : ℝ) :
    Measurable (fun τ ↦ fderiv ℝ f (θ, τ) (1, 0)) :=
  (measurable_fderiv_apply_const ℝ f (1, 0)).comp (measurable_const.prodMk measurable_id)

private lemma contDiffOn_dir {m : WithTop ℕ∞} (n : WithTop ℕ∞) (hmn : n + 1 ≤ m)
    {g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hg : ContDiffOn ℝ m g U) :
    ContDiffOn ℝ n (fun p ↦ fderiv ℝ g p (1, 0)) U :=
  (ContinuousLinearMap.contDiff _ : ContDiff ℝ n
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ))).comp_contDiffOn (hg.fderiv_of_isOpen hU hmn)

private lemma hasDerivAt_section {g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) {θ τ : ℝ} (hmem : (θ, τ) ∈ U) :
    HasDerivAt (fun t ↦ g (t, τ)) (fderiv ℝ g (θ, τ) (1, 0)) θ :=
  ((hg.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ τ))

private noncomputable def bitLogLik (P_X : ℝ → Measure ℝ) (b : ℤ) (θ τ : ℝ) : ℝ :=
  Real.log (bitProb P_X b θ τ)

private noncomputable def bitLogLikDeriv1 (P_X : ℝ → Measure ℝ) (b : ℤ) (θ τ : ℝ) : ℝ :=
  if b = 1 then d1Cdf P_X (θ, τ) / cdfProd P_X (θ, τ)
  else if b = -1 then -d1Cdf P_X (θ, τ) / (1 - cdfProd P_X (θ, τ)) else 0

private noncomputable def bitLogLikDeriv2 (P_X : ℝ → Measure ℝ) (b : ℤ) (θ τ : ℝ) : ℝ :=
  if b = 1 then
    (d2Cdf P_X (θ, τ) * cdfProd P_X (θ, τ) - d1Cdf P_X (θ, τ) ^ 2) / cdfProd P_X (θ, τ) ^ 2
  else if b = -1 then
    (-d2Cdf P_X (θ, τ) * (1 - cdfProd P_X (θ, τ)) - d1Cdf P_X (θ, τ) ^ 2) /
      (1 - cdfProd P_X (θ, τ)) ^ 2
  else 0

private noncomputable def bitLogLikDeriv3 (P_X : ℝ → Measure ℝ) (b : ℤ) (θ τ : ℝ) : ℝ :=
  if b = 1 then
    (d3Cdf P_X (θ, τ) * cdfProd P_X (θ, τ) ^ 2 -
      3 * d1Cdf P_X (θ, τ) * d2Cdf P_X (θ, τ) * cdfProd P_X (θ, τ) +
      2 * d1Cdf P_X (θ, τ) ^ 3) / cdfProd P_X (θ, τ) ^ 3
  else if b = -1 then
    (-d3Cdf P_X (θ, τ) * (1 - cdfProd P_X (θ, τ)) ^ 2 -
      3 * d1Cdf P_X (θ, τ) * d2Cdf P_X (θ, τ) * (1 - cdfProd P_X (θ, τ)) -
      2 * d1Cdf P_X (θ, τ) ^ 3) / (1 - cdfProd P_X (θ, τ)) ^ 3
  else 0

private lemma measurable_bitLogLik (P_X : ℝ → Measure ℝ) (b : ℤ) (θ : ℝ) :
    Measurable (fun τ ↦ bitLogLik P_X b θ τ) := by
  have hmc : Measurable (fun τ ↦ cdf (P_X θ) τ) := (monotone_cdf (P_X θ)).measurable
  by_cases hb1 : b = 1
  · subst hb1; simpa only [bitLogLik, bitProb_one] using hmc.log
  · by_cases hb2 : b = -1
    · subst hb2; simpa only [bitLogLik, bitProb_neg_one] using (hmc.const_sub 1).log
    · simp only [bitLogLik, bitProb_of_ne hb1 hb2, Real.log_zero]; exact measurable_const

private lemma measurable_bitLogLikDeriv1 (P_X : ℝ → Measure ℝ) (b : ℤ) (θ : ℝ) :
    Measurable (fun τ ↦ bitLogLikDeriv1 P_X b θ τ) := by
  have hmc := (monotone_cdf (P_X θ)).measurable; have hm1 := measurable_dir (cdfProd P_X) θ
  dsimp only [bitLogLikDeriv1]; split_ifs
  exacts [hm1.div hmc, hm1.neg.div (measurable_const.sub hmc), measurable_const]

private lemma measurable_bitLogLikDeriv2 (P_X : ℝ → Measure ℝ) (b : ℤ) (θ : ℝ) :
    Measurable (fun τ ↦ bitLogLikDeriv2 P_X b θ τ) := by
  have hmc := (monotone_cdf (P_X θ)).measurable
  have hm1 := measurable_dir (cdfProd P_X) θ; have hm2 := measurable_dir (d1Cdf P_X) θ
  dsimp only [bitLogLikDeriv2]; split_ifs
  · exact ((hm2.mul hmc).sub (hm1.pow_const 2)).div (hmc.pow_const 2)
  · exact ((hm2.neg.mul (measurable_const.sub hmc)).sub (hm1.pow_const 2)).div
      ((measurable_const.sub hmc).pow_const 2)
  · exact measurable_const

private lemma continuousOn_bitLogLik_and_derivs {P_X : ℝ → Measure ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hq : ContDiffOn ℝ 3 (cdfProd P_X) U)
    (h01 : ∀ p ∈ U, cdfProd P_X p ∈ Set.Ioo 0 1) (b : ℤ) (hb : b = 1 ∨ b = -1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bitLogLik P_X b p.1 p.2) U ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ bitLogLikDeriv1 P_X b p.1 p.2) U ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ bitLogLikDeriv2 P_X b p.1 p.2) U ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ bitLogLikDeriv3 P_X b p.1 p.2) U := by
  have h1 := contDiffOn_dir 2 (by norm_num) hU hq; have h2 := contDiffOn_dir 1 (by norm_num) hU h1
  have ⟨hq0, hq1, hq2, hq3⟩ : ContinuousOn (cdfProd P_X) U ∧ ContinuousOn (d1Cdf P_X) U ∧
      ContinuousOn (d2Cdf P_X) U ∧ ContinuousOn (d3Cdf P_X) U :=
    ⟨hq.continuousOn, h1.continuousOn, h2.continuousOn,
      (contDiffOn_dir 0 (by norm_num) hU h2).continuousOn⟩
  rcases hb with rfl | rfl
  · have hnz : ∀ p ∈ U, cdfProd P_X p ≠ 0 := fun p hp ↦ (h01 p hp).1.ne'
    refine ⟨(hq0.log hnz).congr fun p _ ↦ by simp [bitLogLik, cdfProd], ?_, ?_, ?_⟩ <;>
      simp only [bitLogLikDeriv1, bitLogLikDeriv2, bitLogLikDeriv3, ite_true] <;>
      fun_prop (disch := intro p hp; simp [hnz p hp])
  · have hnz : ∀ p ∈ U, 1 - cdfProd P_X p ≠ 0 := fun p hp ↦ (sub_pos.mpr (h01 p hp).2).ne'
    refine ⟨((continuousOn_const.sub hq0).log hnz).congr fun p _ ↦ by simp [bitLogLik, cdfProd],
      ?_, ?_, ?_⟩ <;> simp only [bitLogLikDeriv1, bitLogLikDeriv2, bitLogLikDeriv3,
        show (-1 : ℤ) ≠ 1 by norm_num, ite_false, ite_true] <;>
      fun_prop (disch := intro p hp; simp [hnz p hp])

private lemma hasDerivAt_bitLogLik_order {P_X : ℝ → Measure ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hq : ContDiffOn ℝ 3 (cdfProd P_X) U)
    (h01 : ∀ p ∈ U, cdfProd P_X p ∈ Set.Ioo 0 1) {b : ℤ} (hb : b = 1 ∨ b = -1)
    {θ τ : ℝ} (hmem : (θ, τ) ∈ U) :
    HasDerivAt (fun t ↦ bitLogLik P_X b t τ) (bitLogLikDeriv1 P_X b θ τ) θ ∧
      HasDerivAt (fun t ↦ bitLogLikDeriv1 P_X b t τ) (bitLogLikDeriv2 P_X b θ τ) θ ∧
      HasDerivAt (fun t ↦ bitLogLikDeriv2 P_X b t τ) (bitLogLikDeriv3 P_X b θ τ) θ := by
  have hcd1 := contDiffOn_dir 2 (by norm_num) hU hq
  have hd0 := hasDerivAt_section hU (hq.of_le (by norm_num)) hmem
  have hd1 : HasDerivAt (fun t ↦ d1Cdf P_X (t, τ)) (d2Cdf P_X (θ, τ)) θ :=
    hasDerivAt_section hU (hcd1.of_le (by norm_num)) hmem
  have hd2 : HasDerivAt (fun t ↦ d2Cdf P_X (t, τ)) (d3Cdf P_X (θ, τ)) θ :=
    hasDerivAt_section hU (contDiffOn_dir 1 (by norm_num) hU hcd1) hmem
  have hq0 := h01 (θ, τ) hmem
  rcases hb with rfl | rfl
  · have hqne : cdfProd P_X (θ, τ) ≠ 0 := hq0.1.ne'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [bitLogLikDeriv1, bitLogLikDeriv2, bitLogLikDeriv3, ite_true]
    · simpa [bitLogLik, d1Cdf, cdfProd] using hd0.log hqne
    · refine (hd1.div hd0 hqne).congr_deriv ?_; dsimp only [d1Cdf]; field_simp
    · refine (((hd2.mul hd0).sub (hd1.pow 2)).div (hd0.pow 2) (pow_ne_zero 2 hqne)).congr_deriv
        (by simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, d1Cdf]; field_simp; ring)
  · have h1q : 1 - cdfProd P_X (θ, τ) ≠ 0 := (sub_pos.mpr hq0.2).ne'
    have hd1q := (hasDerivAt_const θ 1).sub hd0
    refine ⟨?_, ?_, ?_⟩ <;> simp only [bitLogLikDeriv1, bitLogLikDeriv2, bitLogLikDeriv3,
      show (-1 : ℤ) ≠ 1 by norm_num, ite_false, ite_true]
    · rw [show (fun t ↦ bitLogLik P_X (-1) t τ) = fun t ↦ Real.log (1 - cdfProd P_X (t, τ)) from
        funext fun t ↦ by simp [bitLogLik, cdfProd]]
      exact (hd1q.log h1q).congr_deriv (by simp only [Pi.sub_apply, d1Cdf]; ring)
    · refine (hd1.neg.div hd1q h1q).congr_deriv
        (by simp only [Pi.sub_apply, Pi.neg_apply, d1Cdf]; field_simp; ring)
    · refine (((hd2.neg.mul hd1q).sub (hd1.pow 2)).div (hd1q.pow 2)
        (pow_ne_zero 2 h1q)).congr_deriv
        (by simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, d1Cdf]
            field_simp; ring)

private lemma exists_bitLogLikDeriv_bound {U' K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U') (f : ℤ → ℝ → ℝ → ℝ)
    (hf : ∀ b : ℤ, b = 1 ∨ b = -1 → ContinuousOn (fun p : ℝ × ℝ ↦ f b p.1 p.2) U') :
    ∃ M > 0, ∀ p ∈ K, ∀ b : ℤ, b = 1 ∨ b = -1 → |f b p.1 p.2| ≤ M := by
  have bnd : ∀ b : ℤ, b = 1 ∨ b = -1 → ∃ M > 0, ∀ p ∈ K, |f b p.1 p.2| ≤ M := fun b hb ↦ by
    obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hKne ((hf b hb).mono hKU).abs
    exact ⟨max |f b p₀.1 p₀.2| 1, by positivity, fun _ hp ↦ (hp₀ hp).trans (le_max_left _ _)⟩
  obtain ⟨Ma, hMa_pos, hMa⟩ := bnd 1 (Or.inl rfl); obtain ⟨Mb, _, hMb⟩ := bnd (-1) (Or.inr rfl)
  exact ⟨max Ma Mb, lt_of_lt_of_le hMa_pos (le_max_left _ _), fun p hp _ hb ↦ by
    rcases hb with rfl | rfl
    exacts [(hMa p hp).trans (le_max_left _ _), (hMb p hp).trans (le_max_right _ _)]⟩

private lemma exists_refined_open_and_ball {P_X : ℝ → Measure ℝ} {Θ₁ : Set ℝ} {θ₁ τ_min τ_max : ℝ}
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) :
    ∃ (U' : Set (ℝ × ℝ)) (δ r₀ : ℝ), IsOpen U' ∧ δ ∈ Set.Ioo 0 (1 / 2) ∧ 0 < r₀ ∧
      Θ₁ ×ˢ Set.Icc τ_min τ_max ⊆ U' ∧ ContDiffOn ℝ 3 (cdfProd P_X) U' ∧
      (∀ p ∈ U', cdfProd P_X p ∈ Set.Ioo 0 1) ∧
      (∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max,
        δ ≤ cdfProd P_X (θ, τ) ∧ cdfProd P_X (θ, τ) ≤ 1 - δ) ∧
      Metric.ball θ₁ r₀ ⊆ interior Θ₁ ∧ Metric.ball θ₁ r₀ ×ˢ Set.Icc τ_min τ_max ⊆ U' := by
  rcases hA1 with ⟨_, hθ₁_int⟩; rcases hA2 with ⟨U, hU_open, hU_sub, hU_cd⟩
  rcases hA3 with ⟨δ, hδ_mem, hδ_bnd⟩
  let U' : Set (ℝ × ℝ) := U ∩ (cdfProd P_X) ⁻¹' Set.Ioo (δ / 2) (1 - δ / 2)
  have hU'_open : IsOpen U' := (hU_cd.continuousOn).isOpen_inter_preimage hU_open isOpen_Ioo
  have hU'_sub : Θ₁ ×ˢ Set.Icc τ_min τ_max ⊆ U' := fun ⟨θ, τ⟩ ⟨hθ, hτ⟩ ↦
    ⟨hU_sub ⟨hθ, hτ⟩, ⟨by dsimp [cdfProd]; linarith [(hδ_bnd θ hθ τ hτ).1, hδ_mem.1],
      by dsimp [cdfProd]; linarith [(hδ_bnd θ hθ τ hτ).2, hδ_mem.1]⟩⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_interior θ₁ hθ₁_int
  obtain ⟨V, W, hV_open, _, hV_sub, hW_sub, hVW_sub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc (a := τ_min) (b := τ_max)) hU'_open fun p hp ↦
      hU'_sub ⟨by rw [Set.mem_singleton_iff.mp hp.1]; exact interior_subset hθ₁_int, hp.2⟩
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hV_open θ₁ (hV_sub (Set.mem_singleton θ₁))
  refine ⟨U', δ, min r₁ r₂, hU'_open, hδ_mem, lt_min hr₁_pos hr₂_pos, hU'_sub,
    hU_cd.mono Set.inter_subset_left,
    fun _ hp ↦ ⟨by linarith [hp.2.1, hδ_mem.1], by linarith [hp.2.2, hδ_mem.1]⟩, hδ_bnd,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub, fun ⟨_, _⟩ ⟨hθ, hτ⟩ ↦
      hVW_sub ⟨hr₂_sub ((Metric.ball_subset_ball (min_le_right _ _)) hθ), hW_sub hτ⟩⟩

/-! ### 2. Conditioned Measure `P[|A]`, Shifted Martingales, and `L²` Orthogonality -/

private def shiftFiltration {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (w : ℕ) : Filtration ℕ m0 where
  seq n := ℱ (w + n); mono' _ _ h := ℱ.mono (Nat.add_le_add_left h w); le' n := ℱ.le (w + n)

private lemma isProbabilityMeasure_changeMeasure_zero (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    [IsProbabilityMeasure (P_X θ₁)] : IsProbabilityMeasure (changeMeasure P_X θ₀ θ₁ 0) := by
  rw [changeMeasure_zero]; infer_instance

private lemma measurable_thresh_bit_fn {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (t : ℕ) {m : MeasurableSpace (ℕ → ℝ)}
    (hmτ : @Measurable _ ℝ m _ (threshSeq π t)) (hmb : @Measurable _ ℤ m _ (bitSeq π t))
    (φ : ℝ → ℤ → ℝ) (hφ1 : Measurable (fun τ ↦ φ τ 1)) (hφ2 : Measurable (fun τ ↦ φ τ (-1))) :
    @Measurable _ ℝ m _ (fun ω ↦ φ (threshSeq π t ω) (bitSeq π t ω)) := by
  let _ : MeasurableSpace (ℕ → ℝ) := m
  rw [show (fun ω ↦ φ (threshSeq π t ω) (bitSeq π t ω)) = fun ω ↦ if bitSeq π t ω = 1 then
      φ (threshSeq π t ω) 1 else if bitSeq π t ω = -1 then φ (threshSeq π t ω) (-1) else 0 from
    funext fun ω ↦ by rcases bitSeq_eq_one_or_neg_one π t ω with hb | hb <;> simp [hb]]
  exact Measurable.ite (hmb (measurableSet_singleton 1)) (hφ1.comp hmτ)
    (Measurable.ite (hmb (measurableSet_singleton (-1))) (hφ2.comp hmτ) measurable_const)

private lemma condExp_cond_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {k s : ℕ} (hks : k ≤ s)
    {A : Set Ω} (hA : MeasurableSet[ℱ k] A) (hAne : P A ≠ 0)
    {f : Ω → ℝ} (hf_int : Integrable f P) (hce : P[f | ℱ s] =ᵐ[P] 0) :
    (P[|A])[f | ℱ s] =ᵐ[P[|A]] 0 := by
  let μ := P[|A]; have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hAne
  have hf_μ : Integrable f μ := hf_int.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hAne)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hf_μ (fun _ _ _ ↦ integrableOn_zero)
    (fun S hS _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hSA := hS.inter (ℱ.mono hks A hA)
  have hint : ∫ ω in S, f ω ∂μ = (P A)⁻¹.toReal * ∫ ω in S ∩ A, f ω ∂P := by
    change ∫ ω in S, f ω ∂((P A)⁻¹ • P.restrict A) = _
    rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
      Measure.restrict_restrict (ℱ.le s S hS)]
  rw [integral_zero, hint, ← setIntegral_condExp (ℱ.le s) hf_int hSA,
    setIntegral_congr_ae (ℱ.le s _ hSA) (hce.mono fun _ hω _ ↦ hω)]; simp

private lemma integral_sq_sum_martingale_diff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hZ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k))
    (hZ_bdd : ∀ k ω, |Z k ω| ≤ M) (hZ_mart : ∀ k, μ[Z k | ℱ k] =ᵐ[μ] 0) (w : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range w, Z k ω) ^ 2 ∂μ ≤ (w : ℝ) * M ^ 2 := by
  have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦ Integrable.of_bound
    ((hZ_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable M
    (ae_of_all _ fun ω ↦ by simpa using hZ_bdd k ω)
  have hprod_int : ∀ i j, Integrable (fun ω ↦ Z i ω * Z j ω) μ := fun i j ↦
    Integrable.of_bound (((hZ_sm i).mono (ℱ.le _)).mul
      ((hZ_sm j).mono (ℱ.le _))).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hZ_bdd i ω) (hZ_bdd j ω) (abs_nonneg _) hM)
  have hcross : ∀ {i j : ℕ}, i < j → ∫ ω, Z i ω * Z j ω ∂μ = 0 := fun {i j} hij ↦ by
    have hce : μ[fun ω ↦ Z i ω * Z j ω | ℱ j] =ᵐ[μ] 0 := by
      have hpull := condExp_smul_of_aestronglyMeasurable_left (m := ℱ j) (μ := μ)
        ((hZ_sm i).mono (ℱ.mono (Nat.succ_le_of_lt hij))).aestronglyMeasurable
        (hprod_int i j) (hZ_int j)
      filter_upwards [hpull, hZ_mart j] with ω hω1 hω2
      simp only [Pi.zero_apply] at hω2 ⊢
      have hω1' : μ[fun ω' ↦ Z i ω' * Z j ω' | ℱ j] ω = Z i ω * μ[Z j | ℱ j] ω := hω1
      rw [hω1', hω2, mul_zero]
    rw [← integral_condExp (ℱ.le j) (f := fun ω ↦ Z i ω * Z j ω), integral_congr_ae hce]; simp
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  refine (Finset.sum_le_sum fun i hi ↦ (?_ : _ ≤ M ^ 2)).trans_eq (by simp [sq])
  rw [integral_finsetSum _ fun j _ ↦ hprod_int i j, Finset.sum_eq_single i]
  · exact (integral_mono (hprod_int i i) (integrable_const (M ^ 2))
      fun ω ↦ by have ⟨_, _⟩ := abs_le.mp (hZ_bdd i ω); nlinarith).trans_eq (by simp)
  · exact fun j _ hij ↦ (lt_or_gt_of_ne hij).elim
      (fun hlt ↦ by simpa only [mul_comm] using hcross hlt) (fun hgt ↦ hcross hgt)
  · exact fun hni ↦ absurd hi hni

private lemma azuma_ge_le_shifted {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {D : ℕ → Ω → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t))
    (h_bound : ∀ t ω, |D t ω| ≤ c) (h_mart : ∀ t, μ[D t | ℱ t] =ᵐ[μ] 0)
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, D t ω} ≤
      Real.exp (-ε ^ 2 / (2 * (n : ℝ) * c ^ 2)) := by
  let Y : ℕ → Ω → ℝ := fun i ↦ match i with | 0 => fun _ ↦ 0 | t + 1 => D t
  let b : ℕ → ℝ≥0 := fun i ↦ match i with | 0 => 0 | _ + 1 => NNReal.mk c hc
  simpa only [show ∀ ω, ∑ i ∈ Finset.range (n + 1), Y i ω = ∑ t ∈ Finset.range n, D t ω from
      fun ω ↦ by rw [Finset.sum_range_succ']; simp [Y],
    show ∑ i ∈ Finset.range (n + 1), (b i : ℝ) ^ 2 = (n : ℝ) * c ^ 2 from
      by rw [Finset.sum_range_succ']; simp [b], mul_assoc] using
    TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences (μ := μ)
      (Y := Y) (b := b)
      (fun i ↦ match i with | 0 => stronglyMeasurable_const | t + 1 => h_adapted t)
      (n + 1) (fun i _ ↦ match i with
        | 0 => ae_of_all _ fun _ ↦ by simp [Y, b] | k + 1 => ae_of_all _ (h_bound k))
      (by simp [Y]) (fun i _ ↦ h_mart i) hε

private lemma shifted_bitSeq_meas_and_mart (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ)
    (θ₀ θ₁ τ_min τ_max : ℝ) [IsProbabilityMeasure (P_X θ₁)] (hle : τ_min ≤ τ_max)
    (w : ℕ) (init : QuantizationPolicy τ_min τ_max) {n : ℕ} {A : Set (ℕ → ℝ)}
    (hA : MeasurableSet[bitFiltration (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w)] A)
    (hAne : changeMeasure P_X θ₀ θ₁ 0 A ≠ 0) (φ : ℝ → ℤ → ℝ) (g : ℝ → ℝ)
    (hφ1 : Measurable (fun τ ↦ φ τ 1)) (hφ2 : Measurable (fun τ ↦ φ τ (-1)))
    (hg : Measurable g) (Bφ Bg : ℝ)
    (hBφ : ∀ τ ∈ Set.Icc τ_min τ_max, ∀ b : ℤ, b = 1 ∨ b = -1 → |φ τ b| ≤ Bφ)
    (hBg : ∀ τ ∈ Set.Icc τ_min τ_max, |g τ| ≤ Bg)
    (hzero : ∀ τ ∈ Set.Icc τ_min τ_max,
      cdf (P_X θ₁) τ * φ τ 1 + (1 - cdf (P_X θ₁) τ) * φ τ (-1) + g τ = 0) :
    let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
    let ℱ : Filtration ℕ inferInstance := shiftFiltration (bitFiltration π) (n - w)
    let D : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦
      φ (threshSeq π (n - w + k) ω) (bitSeq π (n - w + k) ω) + g (threshSeq π (n - w + k) ω)
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)) ∧ (∀ k ω, |D k ω| ≤ Bφ + Bg) ∧
      (∀ k, (P[|A])[D k | ℱ k] =ᵐ[P[|A]] 0) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
  have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero P_X θ₀ θ₁
  let ℱ : Filtration ℕ inferInstance := shiftFiltration (bitFiltration π) (n - w)
  let D : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦
    φ (threshSeq π (n - w + k) ω) (bitSeq π (n - w + k) ω) + g (threshSeq π (n - w + k) ω)
  refine ⟨fun k ↦ ?_, fun k ω ↦ (abs_add_le _ _).trans (add_le_add
    (hBφ _ (threshSeq_mem_Icc π _ ω) _ (bitSeq_eq_one_or_neg_one π _ ω))
    (hBg _ (threshSeq_mem_Icc π _ ω))), fun k ↦ ?_⟩
  · let _ : MeasurableSpace (ℕ → ℝ) := ℱ (k + 1)
    have hmτ : Measurable[ℱ (k + 1)] (threshSeq π (n - w + k)) :=
      (measurable_threshSeq_filtration π _).mono ((bitFiltration π).mono (Nat.le_succ _)) le_rfl
    exact ((measurable_thresh_bit_fn π _ hmτ (measurable_bitSeq_succ π _) φ hφ1 hφ2).add
      (hg.comp hmτ)).stronglyMeasurable
  · let τk := threshSeq π (n - w + k); let bk := bitSeq π (n - w + k)
    have hτm := measurable_threshSeq π (n - w + k)
    have hφ_int : Integrable (fun ω ↦ φ (τk ω) (bk ω)) P := Integrable.of_bound
      (measurable_thresh_bit_fn π _ hτm (measurable_bitSeq π _) φ hφ1 hφ2).aestronglyMeasurable
      Bφ (ae_of_all _ fun ω ↦
        Real.norm_eq_abs _ ▸ hBφ _ (threshSeq_mem_Icc π _ ω) _ (bitSeq_eq_one_or_neg_one π _ ω))
    have hmcdf : Measurable (fun τ ↦ cdf (P_X θ₁) τ) := (monotone_cdf (P_X θ₁)).measurable
    have hce_int : Integrable (fun ω ↦
        cdf (P_X θ₁) (τk ω) * φ (τk ω) 1 + (1 - cdf (P_X θ₁) (τk ω)) * φ (τk ω) (-1)) P :=
      Integrable.of_bound (((hmcdf.comp hτm).mul (hφ1.comp hτm)).add
        ((measurable_const.sub (hmcdf.comp hτm)).mul (hφ2.comp hτm))).aestronglyMeasurable
        Bφ (ae_of_all _ fun ω ↦ by
          have hq0 := cdf_nonneg (P_X θ₁) (τk ω); have hq1 := cdf_le_one (P_X θ₁) (τk ω)
          have h1 := abs_le.mp (hBφ (τk ω) (threshSeq_mem_Icc π _ ω) 1 (Or.inl rfl))
          have h2 := abs_le.mp (hBφ (τk ω) (threshSeq_mem_Icc π _ ω) (-1) (Or.inr rfl))
          rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith)
    have hce_φ : P[fun ω ↦ φ (τk ω) (bk ω) | ℱ k] =ᵐ[P] fun ω ↦
        cdf (P_X θ₁) (τk ω) * φ (τk ω) 1 + (1 - cdf (P_X θ₁) (τk ω)) * φ (τk ω) (-1) := by
      simpa only [ℱ, shiftFiltration, P, τk, bk, ← changeMeasure_zero (θ₀ := θ₀)] using
        condExp_bitSeq_fn_infinitePi (fun _ ↦ P_X θ₁) π (n - w + k) φ hφ1 hφ2
          (changeMeasure_zero P_X θ₀ θ₁ ▸ hφ_int) (changeMeasure_zero P_X θ₀ θ₁ ▸ hce_int)
    have hg_sm : StronglyMeasurable[ℱ k] (fun ω ↦ g (τk ω)) :=
      (hg.comp (measurable_threshSeq_filtration π (n - w + k))).stronglyMeasurable
    have hg_int : Integrable (fun ω ↦ g (τk ω)) P := Integrable.of_bound
      (hg_sm.mono ((bitFiltration π).le _)).aestronglyMeasurable Bg
      (ae_of_all _ fun ω ↦ Real.norm_eq_abs _ ▸ hBg _ (threshSeq_mem_Icc π _ ω))
    have hce_P : P[D k | ℱ k] =ᵐ[P] 0 := by
      have hce_g := condExp_of_stronglyMeasurable (ℱ.le k) hg_sm hg_int
      filter_upwards [condExp_add hφ_int hg_int (ℱ k), hce_φ] with ω hω1 hω2
      change P[(fun ω' ↦ φ (τk ω') (bk ω')) + (fun ω' ↦ g (τk ω')) | ℱ k] ω = 0
      rw [hω1, Pi.add_apply, hω2, congr_fun hce_g ω]
      exact hzero _ (threshSeq_mem_Icc π (n - w + k) ω)
    exact condExp_cond_eq_zero (Nat.zero_le k) hA hAne (hφ_int.add hg_int) hce_P

/-! ### 3. Exponential Consistency and Hessian Concentration via Conditional Azuma -/

private lemma aquteEst_mem_and_max (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} (θ₀ : ℝ)
    {θ₁ τ_min τ_max : ℝ} (hA1 : AssumptionA1 Θ₁ θ₁)
    (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max) (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max)
    (hle : τ_min ≤ τ_max) (w : ℕ) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    let π := aqutePolicy P_X Θ₁ θ₀ w hle init
    let τ_win : Fin w → ℝ := fun i ↦ threshSeq π (n - w + i.1) ω
    let b_win : Fin w → ℤ := fun i ↦ bitSeq π (n - w + i.1) ω
    aquteEst P_X Θ₁ θ₀ w hle init n ω ∈ Θ₁ ∧
      ∀ θ' ∈ Θ₁, windowLogLikSum P_X w τ_win b_win θ' ≤
        windowLogLikSum P_X w τ_win b_win (aquteEst P_X Θ₁ θ₀ w hle init n ω) := by
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let τ_win : Fin w → ℝ := fun i ↦ threshSeq π (n - w + i.1) ω
  let b_win : Fin w → ℤ := fun i ↦ bitSeq π (n - w + i.1) ω
  rcases hA2 with ⟨U, _, hU_sub, hU_cd⟩; rcases hA3 with ⟨δ, hδ_mem, hδ_bnd⟩
  have hcont_sum : ContinuousOn (windowLogLikSum P_X w τ_win b_win) Θ₁ := by
    rw [funext (windowLogLikSum_def P_X w τ_win b_win)]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.log ?_ fun θ hθ ↦ ?_
    · have hq : ContinuousOn (fun θ ↦ cdf (P_X θ) (τ_win i)) Θ₁ :=
        hU_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun θ hθ ↦ hU_sub ⟨hθ, threshSeq_mem_Icc π (n - w + i.1) ω⟩
      rcases bitSeq_eq_one_or_neg_one π (n - w + i.1) ω with hb | hb
      · exact hq.congr fun θ _ ↦ by simp [b_win, hb]
      · exact ((continuousOn_const (c := (1 : ℝ))).sub hq).congr fun θ _ ↦ by simp [b_win, hb]
    · have hq := hδ_bnd θ hθ (τ_win i) (threshSeq_mem_Icc π (n - w + i.1) ω)
      rcases bitSeq_eq_one_or_neg_one π (n - w + i.1) ω with hb | hb <;>
        · simp [b_win, hb]; linarith [hδ_mem.1]
  obtain ⟨θ_max, hθ_mem, hθ_max⟩ := hA1.1.exists_isMaxOn ⟨θ₁, interior_subset hA1.2⟩ hcont_sum
  exact ⟨aquteMLE_mem ⟨θ_max, hθ_mem, hθ_max⟩,
    fun _ hθ' ↦ aquteMLE_max ⟨θ_max, hθ_mem, hθ_max⟩ hθ'⟩

private lemma abs_log_le_neg_log {δ a : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha1 : δ ≤ a) (ha2 : a ≤ 1 - δ) : |Real.log a| ≤ -Real.log δ := by
  have : 0 ≤ -Real.log δ := neg_nonneg.mpr (Real.log_nonpos hδ.1.le (by linarith [hδ.2]))
  exact abs_le.mpr ⟨by linarith [Real.log_le_log hδ.1 ha1],
    by linarith [Real.log_le_log (hδ.1.trans_le ha1) (show a ≤ 1 by linarith [hδ.1, ha2]),
      Real.log_one]⟩

private lemma bitLogLik_abs_le {P_X : ℝ → Measure ℝ} {θ τ δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hq : δ ≤ cdf (P_X θ) τ ∧ cdf (P_X θ) τ ≤ 1 - δ) {b : ℤ} (hb : b = 1 ∨ b = -1) :
    |bitLogLik P_X b θ τ| ≤ -Real.log δ := by
  rcases hb with rfl | rfl
  · simpa [bitLogLik] using abs_log_le_neg_log hδ hq.1 hq.2
  · simpa [bitLogLik] using abs_log_le_neg_log hδ (by linarith [hq.2]) (by linarith [hq.1])

private lemma klDistance_abs_le_of_Icc {P_X : ℝ → Measure ℝ} {θ u τ δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hq1 : δ ≤ cdf (P_X θ) τ ∧ cdf (P_X θ) τ ≤ 1 - δ)
    (hq2 : δ ≤ cdf (P_X u) τ ∧ cdf (P_X u) τ ≤ 1 - δ) :
    |klDistance P_X θ u τ| ≤ 4 * (-Real.log δ) := by
  have hlog_div : ∀ a b : ℝ, δ ≤ a → a ≤ 1 - δ → δ ≤ b → b ≤ 1 - δ →
      |Real.log (a / b)| ≤ 2 * (-Real.log δ) := fun a b ha1 ha2 hb1 hb2 ↦ by
    rw [Real.log_div (hδ.1.trans_le ha1).ne' (hδ.1.trans_le hb1).ne']
    exact (abs_sub _ _).trans
      (by linarith [abs_log_le_neg_log hδ ha1 ha2, abs_log_le_neg_log hδ hb1 hb2])
  let q1 := cdf (P_X θ) τ; let q2 := cdf (P_X u) τ
  have hL1 := abs_le.mp (hlog_div q1 q2 hq1.1 hq1.2 hq2.1 hq2.2)
  have hL2 := abs_le.mp (hlog_div (1 - q1) (1 - q2) (by linarith [hq1.2]) (by linarith [hq1.1])
    (by linarith [hq2.2]) (by linarith [hq2.1]))
  have hq1_0 : 0 ≤ q1 := hδ.1.le.trans hq1.1; have hq1_1 : q1 ≤ 1 := by linarith [hδ.1, hq1.2]
  rw [klDistance_def, binaryKLDiv_def, abs_le]; constructor <;> nlinarith

private lemma exists_ball_bitLogLik_close {P_X : ℝ → Measure ℝ} {U' : Set (ℝ × ℝ)}
    (hU' : IsOpen U') (hq : ContDiffOn ℝ 3 (cdfProd P_X) U')
    (h01 : ∀ p ∈ U', cdfProd P_X p ∈ Set.Ioo 0 1) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max)
    {u η : ℝ} (hu : ∀ τ ∈ Set.Icc τ_min τ_max, (u, τ) ∈ U') (hη : 0 < η) :
    ∃ r > 0, ∀ θ ∈ Metric.ball u r, ∀ τ ∈ Set.Icc τ_min τ_max, ∀ b : ℤ, b = 1 ∨ b = -1 →
      |bitLogLik P_X b θ τ - bitLogLik P_X b u τ| ≤ η := by
  have hpoint : ∀ τ ∈ Set.Icc τ_min τ_max, ∃ ρ > 0,
      ∀ θ ∈ Metric.ball u ρ, ∀ τ' ∈ Metric.ball τ ρ, ∀ b : ℤ, b = 1 ∨ b = -1 →
        |bitLogLik P_X b θ τ' - bitLogLik P_X b u τ| < η / 2 := fun τ hτ ↦ by
    let hc := fun b hb ↦ Metric.continuousAt_iff.mp
      ((continuousOn_bitLogLik_and_derivs hU' hq h01 b hb).1.continuousAt
        (hU'.mem_nhds (hu τ hτ))) (η / 2) (by positivity)
    obtain ⟨ρ₁, hρ₁, hb1⟩ := hc 1 (Or.inl rfl); obtain ⟨ρ₂, hρ₂, hb2⟩ := hc (-1) (Or.inr rfl)
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun θ hθ τ' hτ' b hb ↦ ?_⟩
    have hdist : dist (θ, τ') (u, τ) < min ρ₁ ρ₂ := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hθ, Metric.mem_ball.mp hτ'⟩
    rcases hb with rfl | rfl
    exacts [hb1 (hdist.trans_le (min_le_left _ _)), hb2 (hdist.trans_le (min_le_right _ _))]
  choose ρ hρ_pos hρ_bd using fun τ : Set.Icc τ_min τ_max ↦ hpoint τ.1 τ.2
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun τ : Set.Icc τ_min τ_max ↦ Metric.ball τ.1 (ρ τ)) (fun _ ↦ Metric.isOpen_ball)
    fun τ hτ ↦ Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hρ_pos ⟨τ, hτ⟩)⟩
  have ht_ne : t.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simpa [h] using ht_cov ⟨le_rfl, hle⟩
  refine ⟨t.inf' ht_ne ρ, (Finset.lt_inf'_iff ht_ne).mpr fun τ _ ↦ hρ_pos τ,
    fun θ hθ τ hτ b hb ↦ ?_⟩
  obtain ⟨τ₀, hτ₀_mem, hτ_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hτ)
  linarith [abs_sub_le (bitLogLik P_X b θ τ) (bitLogLik P_X b u τ₀.1) (bitLogLik P_X b u τ),
    hρ_bd τ₀ θ ((Metric.ball_subset_ball (Finset.inf'_le ρ hτ₀_mem)) hθ) τ hτ_ball b hb,
    (abs_sub_comm (bitLogLik P_X b u τ) _).symm ▸
      hρ_bd τ₀ u (Metric.mem_ball_self (hρ_pos τ₀)) τ hτ_ball b hb]

private lemma exists_aquteEst_tail_exp_bound (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ)
    (θ₀ θ₁ τ_min τ_max : ℝ) [IsProbabilityMeasure (P_X θ₁)]
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA4 : AssumptionA4 P_X Θ₁ τ_min τ_max)
    (hle : τ_min ≤ τ_max) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c₁ : ℝ), 0 < c₁ ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (n : ℕ), w ≤ n →
        let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
        ∀ (A : Set (ℕ → ℝ)), MeasurableSet[bitFiltration π (n - w)] A → P A ≠ 0 →
          (P[|A]).real {ω | ε ≤ |aquteEst P_X Θ₁ θ₀ w hle init n ω - θ₁|} ≤
            (m : ℝ) * Real.exp (-c₁ * (w : ℝ)) := by
  obtain ⟨U', δ, _, hU'_open, hδ_mem, _, hU'_sub, hU'_cd, hU'_01, hδ_bnd, _, _⟩ :=
    exists_refined_open_and_ball hA1 hA2 hA3
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hA1.2
  let Kε : Set ℝ := Θ₁ ∩ {u : ℝ | ε ≤ |u - θ₁|}
  rcases Kε.eq_empty_or_nonempty with hKε_emp | hKε_ne
  · refine ⟨0, 1, zero_lt_one, fun w _ init n _ A _ _ ↦ ?_⟩
    rw [show {ω | ε ≤ |aquteEst P_X Θ₁ θ₀ w hle init n ω - θ₁|} = ∅ from
      Set.eq_empty_of_forall_notMem fun ω hge ↦
        hKε_emp.subset ⟨(aquteEst_mem_and_max P_X θ₀ hA1 hA2 hA3 hle w init n ω).1, hge⟩]; simp
  · obtain ⟨cε, hcε_pos, hcε_bd⟩ := hA4 ε hε
    choose r hr_pos hr_bd using fun u : Kε ↦ exists_ball_bitLogLik_close hU'_open hU'_cd hU'_01
      hle (fun τ hτ ↦ hU'_sub ⟨u.2.1, hτ⟩) (by positivity : 0 < cε / 4)
    obtain ⟨J, hJ_cov⟩ := (hA1.1.inter_right
      (isClosed_Ici.preimage (continuous_id.sub continuous_const).abs)).elim_finite_subcover
      (fun u : Kε ↦ Metric.ball u.1 (r u)) (fun _ ↦ Metric.isOpen_ball)
      fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr_pos ⟨u, hu⟩)⟩
    have hlog_nn : 0 ≤ -Real.log δ :=
      neg_nonneg.mpr (Real.log_nonpos hδ_mem.1.le (by linarith [hδ_mem.2]))
    let Bφ : ℝ := 2 * (-Real.log δ); let Bg : ℝ := 4 * (-Real.log δ) + 1
    let c₁ : ℝ := ((3 / 4 : ℝ) * cε) ^ 2 / (2 * (Bφ + Bg) ^ 2)
    refine ⟨J.card, c₁, by positivity, fun w hw init n hn A hA hAne ↦ ?_⟩
    let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
    have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero P_X θ₀ θ₁
    have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hAne
    let E : Kε → Set (ℕ → ℝ) := fun u ↦ {ω | (3 / 4 : ℝ) * (w : ℝ) * cε ≤ ∑ k ∈ Finset.range w,
      ((bitLogLik P_X (bitSeq π (n - w + k) ω) u.1 (threshSeq π (n - w + k) ω) -
        bitLogLik P_X (bitSeq π (n - w + k) ω) θ₁ (threshSeq π (n - w + k) ω)) +
       klDistance P_X θ₁ u.1 (threshSeq π (n - w + k) ω))}
    have hsub_union : {ω | ε ≤ |aquteEst P_X Θ₁ θ₀ w hle init n ω - θ₁|} ⊆ ⋃ u ∈ J, E u := by
      intro ω hω; let θhat := aquteEst P_X Θ₁ θ₀ w hle init n ω
      let τs := fun k ↦ threshSeq π (n - w + k) ω; let bs := fun k ↦ bitSeq π (n - w + k) ω
      obtain ⟨hmem_θ, hmax_θ⟩ := aquteEst_mem_and_max P_X θ₀ hA1 hA2 hA3 hle w init n ω
      obtain ⟨u, huJ, hu_ball⟩ := Set.mem_iUnion₂.mp (hJ_cov ⟨hmem_θ, hω⟩)
      have hmax0 := hmax_θ θ₁ hθ₁_mem
      change ∑ i : Fin w, bitLogLik P_X (bs i.1) θ₁ (τs i.1) ≤
        ∑ i : Fin w, bitLogLik P_X (bs i.1) θhat (τs i.1) at hmax0
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ bitLogLik P_X (bs k) θ₁ (τs k)) w,
        Fin.sum_univ_eq_sum_range (fun k ↦ bitLogLik P_X (bs k) θhat (τs k)) w] at hmax0
      have hsum_step : ∑ k ∈ Finset.range w,
          (bitLogLik P_X (bs k) θhat (τs k) - bitLogLik P_X (bs k) θ₁ (τs k) + 3 / 4 * cε) ≤
          ∑ k ∈ Finset.range w, ((bitLogLik P_X (bs k) u.1 (τs k) -
            bitLogLik P_X (bs k) θ₁ (τs k)) + klDistance P_X θ₁ u.1 (τs k)) :=
        Finset.sum_le_sum fun k _ ↦ by
          linarith [(abs_le.mp (hr_bd u _ hu_ball (τs k) (threshSeq_mem_Icc π _ ω)
            (bs k) (bitSeq_eq_one_or_neg_one π _ ω))).2,
            hcε_bd θ₁ hθ₁_mem u.1 u.2.1 (τs k) (threshSeq_mem_Icc π _ ω) u.2.2]
      refine Set.mem_iUnion₂.mpr ⟨u, huJ, ?_⟩; change (3 / 4 : ℝ) * (w : ℝ) * cε ≤ _
      dsimp only [bs, τs] at hmax0 hsum_step
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hsum_step ⊢
      linarith [show (3 / 4 : ℝ) * (w : ℝ) * cε = (w : ℝ) * (3 / 4 * cε) by ring]
    have hazuma_u : ∀ u ∈ J, (P[|A]).real (E u) ≤ Real.exp (-c₁ * (w : ℝ)) := fun u _ ↦ by
      let φ : ℝ → ℤ → ℝ := fun τ b ↦ bitLogLik P_X b u.1 τ - bitLogLik P_X b θ₁ τ
      let g : ℝ → ℝ := fun τ ↦ klDistance P_X θ₁ u.1 τ
      have hg_meas : Measurable g := by
        have m1 := (monotone_cdf (P_X θ₁)).measurable
        have mu := (monotone_cdf (P_X u.1)).measurable
        simp only [g, klDistance_def, binaryKLDiv_def]
        exact (m1.mul (m1.div mu).log).add ((measurable_const.sub m1).mul
          ((measurable_const.sub m1).div (measurable_const.sub mu)).log)
      have hzero : ∀ τ ∈ Set.Icc τ_min τ_max,
          cdf (P_X θ₁) τ * φ τ 1 + (1 - cdf (P_X θ₁) τ) * φ τ (-1) + g τ = 0 := fun τ hτ ↦ by
        have h1q := hδ_bnd θ₁ hθ₁_mem τ hτ; have huq := hδ_bnd u.1 u.2.1 τ hτ
        dsimp only [cdfProd] at h1q huq
        simp only [φ, g, klDistance_def, binaryKLDiv_def, bitLogLik, bitProb_one, bitProb_neg_one]
        rw [Real.log_div (hδ_mem.1.trans_le h1q.1).ne' (hδ_mem.1.trans_le huq.1).ne',
          Real.log_div (by linarith [h1q.2, hδ_mem.1] : 0 < 1 - cdf (P_X θ₁) τ).ne'
            (by linarith [huq.2, hδ_mem.1] : 0 < 1 - cdf (P_X u.1) τ).ne']; ring
      have hmφ : ∀ b, Measurable (fun τ ↦ φ τ b) := fun b ↦
        (measurable_bitLogLik P_X b u.1).sub (measurable_bitLogLik P_X b θ₁)
      obtain ⟨hD_sm, hD_bdd, hD_mart⟩ := shifted_bitSeq_meas_and_mart P_X Θ₁ θ₀ θ₁ τ_min τ_max
        hle w init hA hAne φ g (hmφ 1) (hmφ (-1)) hg_meas Bφ Bg
        (fun τ hτ b hb ↦ (abs_sub _ _).trans (by
          dsimp [Bφ]; linarith [bitLogLik_abs_le hδ_mem (hδ_bnd u.1 u.2.1 τ hτ) hb,
            bitLogLik_abs_le hδ_mem (hδ_bnd θ₁ hθ₁_mem τ hτ) hb]))
        (fun τ hτ ↦ (klDistance_abs_le_of_Icc hδ_mem (hδ_bnd θ₁ hθ₁_mem τ hτ)
          (hδ_bnd u.1 u.2.1 τ hτ)).trans (by dsimp [Bg]; linarith)) hzero
      simpa only [E, φ, g, show -((3 / 4 : ℝ) * (w : ℝ) * cε) ^ 2 /
          (2 * (w : ℝ) * (Bφ + Bg) ^ 2) = -c₁ * (w : ℝ) by
            simp only [c₁]; field_simp [(Nat.cast_pos.mpr hw).ne']] using
        azuma_ge_le_shifted (by positivity : 0 ≤ Bφ + Bg) hD_sm hD_bdd hD_mart w
          (by positivity : 0 ≤ (3 / 4 : ℝ) * (w : ℝ) * cε)
    exact (measureReal_mono hsub_union (measure_ne_top _ _)).trans <|
      (measureReal_biUnion_finset_le J E).trans ((Finset.sum_le_sum hazuma_u).trans_eq (by simp))

private lemma aqute_neg_hessian_tail_exp_bound (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ)
    (θ₀ θ₁ τ_min τ_max : ℝ) [IsProbabilityMeasure (P_X θ₁)]
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA5 : AssumptionA5 P_X θ₁ τ_min τ_max)
    (hle : τ_min ≤ τ_max) :
    ∃ (I₀ c₂ : ℝ), 0 < I₀ ∧ 0 < c₂ ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (n : ℕ), w ≤ n →
        let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
        ∀ (A : Set (ℕ → ℝ)), MeasurableSet[bitFiltration π (n - w)] A → P A ≠ 0 →
          (P[|A]).real {ω | (w : ℝ)⁻¹ * ∑ k ∈ Finset.range w,
              (-bitLogLikDeriv2 P_X (bitSeq π (n - w + k) ω) θ₁ (threshSeq π (n - w + k) ω)) <
                3 * I₀ / 4} ≤ Real.exp (-c₂ * (w : ℝ)) := by
  obtain ⟨U', _, _, hU'_open, _, _, hU'_sub, hU'_cd, h01', _, _, _⟩ :=
    exists_refined_open_and_ball hA1 hA2 hA3
  rcases hA5 with ⟨I₀, hI₀_pos, hI₀_bd⟩; have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hA1.2
  obtain ⟨M₂, _, hM₂⟩ := exists_bitLogLikDeriv_bound (hA1.1.prod isCompact_Icc)
    ⟨(θ₁, τ_min), hθ₁_mem, le_rfl, hle⟩ hU'_sub (bitLogLikDeriv2 P_X)
    fun b hb ↦ (continuousOn_bitLogLik_and_derivs hU'_open hU'_cd h01' b hb).2.2.1
  let c₂ : ℝ := (I₀ / 4) ^ 2 / (2 * (M₂ + M₂) ^ 2)
  refine ⟨I₀, c₂, hI₀_pos, by positivity, fun w hw init n hn A hA hAne ↦ ?_⟩
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
  have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero P_X θ₀ θ₁
  have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hAne
  let fisher : ℝ → ℝ := fun τ ↦
    (d1Cdf P_X (θ₁, τ)) ^ 2 / (cdf (P_X θ₁) τ * (1 - cdf (P_X θ₁) τ))
  have hfisher_ge : ∀ τ ∈ Set.Icc τ_min τ_max, I₀ ≤ fisher τ := fun τ hτ ↦ by
    have hd : deriv (fun θ ↦ (cdf (P_X θ)) τ) θ₁ = d1Cdf P_X (θ₁, τ) :=
      (hasDerivAt_section hU'_open (hU'_cd.of_le (by norm_num)) (hU'_sub ⟨hθ₁_mem, hτ⟩)).deriv
    simpa only [fisher, hd] using hI₀_bd τ hτ
  have hzero : ∀ τ ∈ Set.Icc τ_min τ_max,
      cdf (P_X θ₁) τ * bitLogLikDeriv2 P_X 1 θ₁ τ +
        (1 - cdf (P_X θ₁) τ) * bitLogLikDeriv2 P_X (-1) θ₁ τ + fisher τ = 0 := fun τ hτ ↦ by
    have hq := h01' (θ₁, τ) (hU'_sub ⟨hθ₁_mem, hτ⟩); dsimp only [cdfProd] at hq
    simp only [fisher, bitLogLikDeriv2, ite_true, show (-1 : ℤ) ≠ 1 by norm_num, ite_false,
      cdfProd]
    field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']; ring
  have hfisher_bd : ∀ τ ∈ Set.Icc τ_min τ_max, |fisher τ| ≤ M₂ := fun τ hτ ↦ by
    have hq := h01' (θ₁, τ) (hU'_sub ⟨hθ₁_mem, hτ⟩); dsimp only [cdfProd] at hq
    have h1 := abs_le.mp (hM₂ (θ₁, τ) ⟨hθ₁_mem, hτ⟩ 1 (Or.inl rfl))
    have h2 := abs_le.mp (hM₂ (θ₁, τ) ⟨hθ₁_mem, hτ⟩ (-1) (Or.inr rfl))
    rw [abs_le]; constructor <;> nlinarith [hq.1, hq.2, hzero τ hτ]
  have hfisher_meas : Measurable fisher := ((measurable_dir (cdfProd P_X) θ₁).pow_const 2).div
    ((monotone_cdf (P_X θ₁)).measurable.mul (measurable_const.sub (monotone_cdf _).measurable))
  obtain ⟨hD_sm, hD_bdd, hD_mart⟩ := shifted_bitSeq_meas_and_mart P_X Θ₁ θ₀ θ₁ τ_min τ_max
    hle w init hA hAne (fun τ b ↦ bitLogLikDeriv2 P_X b θ₁ τ) fisher
    (measurable_bitLogLikDeriv2 P_X 1 θ₁) (measurable_bitLogLikDeriv2 P_X (-1) θ₁)
    hfisher_meas M₂ M₂ (fun τ hτ b hb ↦ hM₂ (θ₁, τ) ⟨hθ₁_mem, hτ⟩ b hb) hfisher_bd hzero
  have hsub : {ω | (w : ℝ)⁻¹ * ∑ k ∈ Finset.range w, (-bitLogLikDeriv2 P_X
      (bitSeq π (n - w + k) ω) θ₁ (threshSeq π (n - w + k) ω)) < 3 * I₀ / 4} ⊆
      {ω | (w : ℝ) * (I₀ / 4) ≤ ∑ k ∈ Finset.range w, (bitLogLikDeriv2 P_X
        (bitSeq π (n - w + k) ω) θ₁ (threshSeq π (n - w + k) ω) +
        fisher (threshSeq π (n - w + k) ω))} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; rw [inv_mul_lt_iff₀ (Nat.cast_pos.mpr hw)] at hω
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hω ⊢
    have hfish_sum : (w : ℝ) * I₀ ≤ ∑ k ∈ Finset.range w, fisher (threshSeq π (n - w + k) ω) :=
      (by simp : (w : ℝ) * I₀ = ∑ _k ∈ Finset.range w, I₀).trans_le
        (Finset.sum_le_sum fun k _ ↦ hfisher_ge _ (threshSeq_mem_Icc π _ ω))
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans <| by
    simpa only [show -((w : ℝ) * (I₀ / 4)) ^ 2 / (2 * (w : ℝ) * (M₂ + M₂) ^ 2) =
      -c₂ * (w : ℝ) by simp only [c₂]; field_simp [(Nat.cast_pos.mpr hw).ne']] using
      azuma_ge_le_shifted (by positivity : 0 ≤ M₂ + M₂) hD_sm hD_bdd hD_mart w
        (by positivity : 0 ≤ (w : ℝ) * (I₀ / 4))

/-! ### 4. Good-Event Taylor Bound and Final Conditional MSE Theorems -/

private lemma exists_mvt_ball_center {f f' : ℝ → ℝ} {θ₁ r₀ θ_hat : ℝ}
    (hderiv : ∀ x ∈ Metric.ball θ₁ r₀, HasDerivAt f (f' x) x)
    (hclose : |θ_hat - θ₁| < r₀) (hne : θ_hat ≠ θ₁) :
    ∃ ξ ∈ Metric.ball θ₁ r₀, f θ_hat - f θ₁ = f' ξ * (θ_hat - θ₁) ∧
      |ξ - θ₁| ≤ |θ_hat - θ₁| := by
  have h1 := abs_lt.mp hclose
  have mvt : ∀ {a b}, a < b → -r₀ < a - θ₁ → b - θ₁ < r₀ →
      ∃ ξ ∈ Metric.ball θ₁ r₀, f b - f a = f' ξ * (b - a) ∧ a < ξ ∧ ξ < b :=
    fun {a b} hab ha hb ↦ by
      have hIcc : Set.Icc a b ⊆ Metric.ball θ₁ r₀ := fun x hx ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope f f' hab
        (fun x hx ↦ (hderiv x (hIcc hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hderiv x (hIcc (Set.Ioo_subset_Icc_self hx)))
      exact ⟨ξ, hIcc (Set.Ioo_subset_Icc_self hξ),
        ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hs).symm, hξ⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨ξ, hξb, _, _, hb⟩ := mvt hlt h1.1 (by linarith [h1.2])
    exact ⟨ξ, hξb, by linarith,
      by rw [abs_of_neg (sub_neg.mpr hb), abs_of_neg (sub_neg.mpr hlt)]; linarith⟩
  · obtain ⟨ξ, hξb, h1', ha, _⟩ := mvt hlt (by linarith [h1.1]) h1.2
    exact ⟨ξ, hξb, h1',
      by rw [abs_of_pos (sub_pos.mpr ha), abs_of_pos (sub_pos.mpr hlt)]; linarith⟩

private lemma good_event_sq_sub_le {P_X : ℝ → Measure ℝ} {Θ₁ : Set ℝ} {θ₁ τ_min τ_max : ℝ}
    {U' : Set (ℝ × ℝ)} (hU' : IsOpen U') (hq : ContDiffOn ℝ 3 (cdfProd P_X) U')
    (h01 : ∀ p ∈ U', cdfProd P_X p ∈ Set.Ioo 0 1)
    {r₀ I₀ M₃ : ℝ} (hr₀ : 0 < r₀) (hI₀ : 0 < I₀) (hM₃ : 0 < M₃)
    (hball_int : Metric.ball θ₁ r₀ ⊆ interior Θ₁)
    (hball_U' : Metric.ball θ₁ r₀ ×ˢ Set.Icc τ_min τ_max ⊆ U')
    (hM₃_bd : ∀ θ ∈ Metric.ball θ₁ r₀, ∀ τ ∈ Set.Icc τ_min τ_max, ∀ b : ℤ, b = 1 ∨ b = -1 →
      |bitLogLikDeriv3 P_X b θ τ| ≤ M₃)
    {w : ℕ} (hw : 0 < w) {τ_win : Fin w → ℝ} {b_win : Fin w → ℤ}
    (hτ_win : ∀ i, τ_win i ∈ Set.Icc τ_min τ_max)
    (hb_win : ∀ i, b_win i = 1 ∨ b_win i = -1) {θ_hat : ℝ}
    (hmax : ∀ θ ∈ Θ₁,
      windowLogLikSum P_X w τ_win b_win θ ≤ windowLogLikSum P_X w τ_win b_win θ_hat)
    (hclose1 : |θ_hat - θ₁| < r₀) (hclose2 : |θ_hat - θ₁| < I₀ / (4 * M₃))
    (hhess : 3 * I₀ / 4 ≤ -(w : ℝ)⁻¹ * ∑ i : Fin w, bitLogLikDeriv2 P_X (b_win i) θ₁ (τ_win i)) :
    (θ_hat - θ₁) ^ 2 ≤ (4 / I₀ ^ 2) *
      ((w : ℝ)⁻¹ * ∑ i : Fin w, bitLogLikDeriv1 P_X (b_win i) θ₁ (τ_win i)) ^ 2 := by
  by_cases heq : θ_hat = θ₁; · subst heq; rw [sub_self, zero_pow two_ne_zero]; positivity
  · let S := fun (f : ℤ → ℝ → ℝ → ℝ) θ ↦ (w : ℝ)⁻¹ * ∑ i : Fin w, f (b_win i) θ (τ_win i)
    let L := S (bitLogLik P_X); let L1 := S (bitLogLikDeriv1 P_X)
    let L2 := S (bitLogLikDeriv2 P_X)
    have hder : ∀ θ ∈ Metric.ball θ₁ r₀, HasDerivAt L (L1 θ) θ ∧
        HasDerivAt L1 (L2 θ) θ ∧ HasDerivAt L2 (S (bitLogLikDeriv3 P_X) θ) θ := fun θ hθ ↦ by
      let h := fun i ↦ hasDerivAt_bitLogLik_order hU' hq h01 (hb_win i) (hball_U' ⟨hθ, hτ_win i⟩)
      exact ⟨by simpa [L, L1, S] using (HasDerivAt.sum fun i _ ↦ (h i).1).const_mul (w : ℝ)⁻¹,
        by simpa [L1, L2, S] using (HasDerivAt.sum fun i _ ↦ (h i).2.1).const_mul (w : ℝ)⁻¹,
        by simpa [L2, S] using (HasDerivAt.sum fun i _ ↦ (h i).2.2).const_mul (w : ℝ)⁻¹⟩
    have hθ_ball : θ_hat ∈ Metric.ball θ₁ r₀ := by rwa [Metric.mem_ball, Real.dist_eq]
    have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    have hL1_zero : L1 θ_hat = 0 := by
      refine IsLocalMax.hasDerivAt_eq_zero ?_ (hder θ_hat hθ_ball).1
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior θ_hat (hball_int hθ_ball)
      exact Metric.eventually_nhds_iff.mpr ⟨ρ, hρ, fun θ hθ ↦ mul_le_mul_of_nonneg_left
        (hmax θ (interior_subset (hρ_sub hθ))) (inv_nonneg.mpr hw_pos.le)⟩
    obtain ⟨ξ, hξ_ball, hξ_mvt, hξ_dist⟩ :=
      exists_mvt_ball_center (fun x hx ↦ (hder x hx).2.1) hclose1 heq
    have hL2_diff : |L2 ξ - L2 θ₁| ≤ M₃ * |ξ - θ₁| := by
      have hbd : ∀ x ∈ Metric.ball θ₁ r₀, ‖deriv L2 x‖ ≤ M₃ := fun x hx ↦ by
        rw [(hder x hx).2.2.deriv, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hw_pos.le)]
        exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ hM₃_bd x hx (τ_win i) (hτ_win i) (b_win i) (hb_win i)))
          (by positivity)).trans_eq (by simp [Finset.sum_const, hw_pos.ne'])
      simpa only [Real.norm_eq_abs] using (convex_ball θ₁ r₀).norm_image_sub_le_of_norm_deriv_le
        (fun x hx ↦ (hder x hx).2.2.differentiableAt) hbd (Metric.mem_ball_self hr₀) hξ_ball
    have hL2_ξ : I₀ / 2 ≤ -L2 ξ := by
      have h1 : |L2 ξ - L2 θ₁| ≤ I₀ / 4 := hL2_diff.trans <| (mul_le_mul_of_nonneg_left
        (hξ_dist.trans hclose2.le) hM₃.le).trans_eq (by field_simp)
      linarith [(abs_le.mp h1).2,
        show 3 * I₀ / 4 ≤ -L2 θ₁ by simpa only [L2, S, neg_mul] using hhess]
    have hsq : (I₀ / 2) ^ 2 * (θ_hat - θ₁) ^ 2 ≤ (L1 θ₁) ^ 2 := by
      rw [show L1 θ₁ = (-L2 ξ) * (θ_hat - θ₁) by linarith, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [hI₀]) hL2_ξ) (sq_nonneg _)
    exact le_of_eq_of_le (by field_simp; ring)
      (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 / I₀ ^ 2))

private lemma integrable_aquteEst_sq_sub {P_X : ℝ → Measure ℝ} {Θ₁ : Set ℝ}
    (θ₀ : ℝ) {θ₁ τ_min τ_max : ℝ} [IsProbabilityMeasure (P_X θ₁)]
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hle : τ_min ≤ τ_max)
    {w : ℕ} (init : QuantizationPolicy τ_min τ_max) {n : ℕ} (hn : w ≤ n) :
    Integrable (fun ω ↦ (aquteEst P_X Θ₁ θ₀ w hle init n ω - θ₁) ^ 2)
      (changeMeasure P_X θ₀ θ₁ 0) := by
  obtain ⟨R, hD⟩ := hA1.1.isBounded.subset_closedBall θ₁
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  have : IsProbabilityMeasure (changeMeasure P_X θ₀ θ₁ 0) :=
    isProbabilityMeasure_changeMeasure_zero P_X θ₀ θ₁
  refine Integrable.of_bound ((((measurable_aquteEst_filtration P_X Θ₁ θ₀ w hle init hn).mono
    ((bitFiltration π).le n) le_rfl).sub measurable_const).pow_const 2).aestronglyMeasurable
    (R ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]; nlinarith [abs_le.mp (Real.dist_eq _ θ₁ ▸
    Metric.mem_closedBall.mp (hD (aquteEst_mem_and_max P_X θ₀ hA1 hA2 hA3 hle w init n ω).1))]

/-- Uniform conditional mean-squared error bound `O(1 / w)` for the sliding-window 1-bit MLE
`aquteEst` under `(A1)`–`(A5)` (Step 1 of `thm:wadd`, `eq:BoundExpDiffTheSquare`). -/
theorem aquteEst_cond_mse_le
    (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    [IsProbabilityMeasure (P_X θ₁)]
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA4 : AssumptionA4 P_X Θ₁ τ_min τ_max)
    (hA5 : AssumptionA5 P_X θ₁ τ_min τ_max) (hle : τ_min ≤ τ_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (n : ℕ), w ≤ n →
        let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
        ∀ (A : Set (ℕ → ℝ)), MeasurableSet[bitFiltration π (n - w)] A →
          ∫ ω in A, (aquteEst P_X Θ₁ θ₀ w hle init n ω - θ₁) ^ 2 ∂P ≤
            (C / (w : ℝ)) * P.real A := by
  obtain ⟨U', _, r₀, hU'_open, _, hr₀_pos, hU'_sub, hU'_cd, h01', _, hball_int, hball_U'⟩ :=
    exists_refined_open_and_ball hA1 hA2 hA3
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hA1.2
  have hIcc_U' : Set.Icc (θ₁ - r₀ / 2) (θ₁ + r₀ / 2) ×ˢ Set.Icc τ_min τ_max ⊆ U' :=
    fun _ ⟨hθ, hτ⟩ ↦ hball_U' ⟨Metric.mem_ball.mpr (Real.dist_eq _ _ ▸
      abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩), hτ⟩
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_bitLogLikDeriv_bound (hA1.1.prod isCompact_Icc)
    ⟨(θ₁, τ_min), hθ₁_mem, le_rfl, hle⟩ hU'_sub (bitLogLikDeriv1 P_X)
    fun b hb ↦ (continuousOn_bitLogLik_and_derivs hU'_open hU'_cd h01' b hb).2.1
  obtain ⟨M₃, hM₃_pos, hM₃⟩ := exists_bitLogLikDeriv_bound (isCompact_Icc.prod isCompact_Icc)
    ⟨(θ₁, τ_min), ⟨by linarith, by linarith⟩, le_rfl, hle⟩ hIcc_U' (bitLogLikDeriv3 P_X)
    fun b hb ↦ (continuousOn_bitLogLik_and_derivs hU'_open hU'_cd h01' b hb).2.2.2
  obtain ⟨I₀, c₂, hI₀_pos, hc₂_pos, hhess_tail⟩ :=
    aqute_neg_hessian_tail_exp_bound P_X Θ₁ θ₀ θ₁ τ_min τ_max hA1 hA2 hA3 hA5 hle
  obtain ⟨m, c₁, hc₁_pos, hest_tail⟩ := exists_aquteEst_tail_exp_bound P_X Θ₁ θ₀ θ₁ τ_min τ_max
    hA1 hA2 hA3 hA4 hle (by positivity : 0 < min (r₀ / 2) (I₀ / (8 * M₃)))
  obtain ⟨R, hD⟩ := hA1.1.isBounded.subset_closedBall θ₁
  let C : ℝ := 4 * M₁ ^ 2 / I₀ ^ 2 + R ^ 2 * ((m : ℝ) / c₁ + 1 / c₂)
  refine ⟨C, by positivity, fun w hw init n hn A hA ↦ ?_⟩
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
  let θhat := aquteEst P_X Θ₁ θ₀ w hle init n
  have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero P_X θ₀ θ₁
  by_cases hA0 : P A = 0
  · rw [Measure.restrict_eq_zero.mpr hA0, integral_zero_measure, measureReal_def, hA0]; simp
  have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hA0
  have hscore_zero : ∀ τ ∈ Set.Icc τ_min τ_max,
      cdf (P_X θ₁) τ * bitLogLikDeriv1 P_X 1 θ₁ τ +
        (1 - cdf (P_X θ₁) τ) * bitLogLikDeriv1 P_X (-1) θ₁ τ + 0 = 0 := fun τ hτ ↦ by
    have hq := h01' (θ₁, τ) (hU'_sub ⟨hθ₁_mem, hτ⟩); dsimp only [cdfProd] at hq
    simp only [bitLogLikDeriv1, ite_true, show (-1 : ℤ) ≠ 1 by norm_num, ite_false, cdfProd]
    field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']; ring
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦
    bitLogLikDeriv1 P_X (bitSeq π (n - w + k) ω) θ₁ (threshSeq π (n - w + k) ω)
  obtain ⟨hZ_sm, hZ_bdd, hZ_mart⟩ := shifted_bitSeq_meas_and_mart P_X Θ₁ θ₀ θ₁ τ_min τ_max
    hle w init hA hA0 (fun τ b ↦ bitLogLikDeriv1 P_X b θ₁ τ) (fun _ ↦ 0)
    (measurable_bitLogLikDeriv1 P_X 1 θ₁) (measurable_bitLogLikDeriv1 P_X (-1) θ₁)
    measurable_const M₁ 0 (fun τ hτ b hb ↦ hM₁ (θ₁, τ) ⟨hθ₁_mem, hτ⟩ b hb)
    (fun _ _ ↦ by rw [abs_zero]) hscore_zero
  dsimp only at hZ_sm hZ_bdd hZ_mart; simp only [add_zero] at hZ_sm hZ_bdd hZ_mart
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hL2_int : Integrable (fun ω ↦ (4 / I₀ ^ 2) * ((w : ℝ)⁻¹ * ∑ k ∈ Finset.range w, Z k ω) ^ 2)
      (P[|A]) := by
    refine Integrable.of_bound (StronglyMeasurable.aestronglyMeasurable <|
      stronglyMeasurable_const.mul ((Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        (hZ_sm k).mono ((bitFiltration π).le _)).const_mul _ |>.pow 2))
      ((4 / I₀ ^ 2) * M₁ ^ 2) (ae_of_all _ fun ω ↦ ?_)
    have hsb : |(w : ℝ)⁻¹ * ∑ k ∈ Finset.range w, Z k ω| ≤ M₁ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦ hZ_bdd k ω)) (by positivity)).trans_eq
        (by simp [Finset.sum_const, hw_pos.ne'])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_le.mp hsb]) (by positivity)
  have hscore_mse : ∫ ω, (4 / I₀ ^ 2) * ((w : ℝ)⁻¹ * ∑ k ∈ Finset.range w, Z k ω) ^ 2 ∂(P[|A]) ≤
      (4 * M₁ ^ 2 / I₀ ^ 2) / (w : ℝ) := by
    simp_rw [mul_pow, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (integral_sq_sum_martingale_diff_le hM₁_pos.le hZ_sm hZ_bdd hZ_mart w)
      (by positivity)) (by positivity)).trans_eq (by field_simp)
  let B₁ : Set (ℕ → ℝ) := {ω | min (r₀ / 2) (I₀ / (8 * M₃)) ≤ |θhat ω - θ₁|}
  let B₂ : Set (ℕ → ℝ) := {ω | (w : ℝ)⁻¹ * ∑ k ∈ Finset.range w,
    (-bitLogLikDeriv2 P_X (bitSeq π (n - w + k) ω) θ₁ (threshSeq π (n - w + k) ω)) < 3 * I₀ / 4}
  have hB₁_meas : MeasurableSet B₁ := measurableSet_le measurable_const <|
    continuous_abs.measurable.comp (((measurable_aquteEst_filtration P_X Θ₁ θ₀ w hle init hn).mono
      ((bitFiltration π).le n) le_rfl).sub measurable_const)
  have hB₂_meas : MeasurableSet B₂ := measurableSet_lt ((Finset.measurable_sum _ fun k _ ↦
    measurable_thresh_bit_fn π (n - w + k) (measurable_threshSeq π _) (measurable_bitSeq π _)
      (fun τ b ↦ -bitLogLikDeriv2 P_X b θ₁ τ) (measurable_bitLogLikDeriv2 P_X 1 θ₁).neg
      (measurable_bitLogLikDeriv2 P_X (-1) θ₁).neg).const_mul _) measurable_const
  have hpt : ∀ ω, (θhat ω - θ₁) ^ 2 ≤
      (4 / I₀ ^ 2) * ((w : ℝ)⁻¹ * ∑ k ∈ Finset.range w, Z k ω) ^ 2 +
        (B₁ ∪ B₂).indicator (fun _ ↦ R ^ 2) ω := fun ω ↦ by
    by_cases hω : ω ∈ B₁ ∪ B₂
    · rw [Set.indicator_of_mem hω]
      have := abs_le.mp (Real.dist_eq _ θ₁ ▸ Metric.mem_closedBall.mp
        (hD (aquteEst_mem_and_max P_X θ₀ hA1 hA2 hA3 hle w init n ω).1))
      exact le_add_of_nonneg_of_le (by positivity) (by nlinarith)
    · rw [Set.indicator_of_notMem hω, add_zero]; rw [Set.mem_union, not_or] at hω
      have hlt1 : |θhat ω - θ₁| < min (r₀ / 2) (I₀ / (8 * M₃)) := lt_of_not_ge hω.1
      have hhess : 3 * I₀ / 4 ≤ -(w : ℝ)⁻¹ * ∑ i : Fin w,
          bitLogLikDeriv2 P_X (bitSeq π (n - w + i.1) ω) θ₁ (threshSeq π (n - w + i.1) ω) := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ bitLogLikDeriv2 P_X (bitSeq π (n - w + k) ω) θ₁
          (threshSeq π (n - w + k) ω)) w]
        simpa only [Finset.sum_neg_distrib, mul_neg, neg_mul] using
          (le_of_not_gt hω.2 : 3 * I₀ / 4 ≤ _)
      exact (good_event_sq_sub_le hU'_open hU'_cd h01' (half_pos hr₀_pos) hI₀_pos hM₃_pos
        ((Metric.ball_subset_ball (by linarith)).trans hball_int)
        (fun p hp ↦ hball_U' ⟨Metric.ball_subset_ball (by linarith) hp.1, hp.2⟩)
        (fun θ hθ τ hτ b hb ↦ hM₃ (θ, τ) ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ; exact ⟨by linarith, by linarith⟩,
          hτ⟩ b hb)
        hw (fun i ↦ threshSeq_mem_Icc π _ ω) (fun i ↦ bitSeq_eq_one_or_neg_one π _ ω)
        (fun θ hθ ↦ (aquteEst_mem_and_max P_X θ₀ hA1 hA2 hA3 hle w init n ω).2 θ hθ)
        (hlt1.trans_le (min_le_left _ _))
        (hlt1.trans_le ((min_le_right _ _).trans (by gcongr; norm_num))) hhess).trans_eq
        (by rw [Fin.sum_univ_eq_sum_range (fun k ↦ Z k ω) w])
  have hexp_le : ∀ c : ℝ, 0 < c → Real.exp (-c * (w : ℝ)) ≤ (1 / c) / (w : ℝ) := fun c hc ↦ by
    rw [neg_mul, Real.exp_neg, show (1 / c) / (w : ℝ) = (c * (w : ℝ))⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c * (w : ℝ))])
  have hbad_meas : (P[|A]).real (B₁ ∪ B₂) ≤ ((m : ℝ) / c₁ + 1 / c₂) / (w : ℝ) :=
    (measureReal_union_le B₁ B₂).trans <| (add_le_add (hest_tail w hw init n hn A hA hA0)
      (hhess_tail w hw init n hn A hA hA0)).trans <| (add_le_add (mul_le_mul_of_nonneg_left
        (hexp_le c₁ hc₁_pos) (Nat.cast_nonneg _)) (hexp_le c₂ hc₂_pos)).trans_eq (by ring)
  have hind_int : Integrable ((B₁ ∪ B₂).indicator (fun _ ↦ R ^ 2)) (P[|A]) :=
    (integrable_const (R ^ 2)).indicator (hB₁_meas.union hB₂_meas)
  have hint_cond : Integrable (fun ω ↦ (θhat ω - θ₁) ^ 2) (P[|A]) :=
    (integrable_aquteEst_sq_sub θ₀ hA1 hA2 hA3 hle init hn).integrableOn.smul_measure
      (ENNReal.inv_ne_top.mpr hA0)
  have hcond_mse : ∫ ω, (θhat ω - θ₁) ^ 2 ∂(P[|A]) ≤ C / (w : ℝ) := by
    refine (integral_mono hint_cond (hL2_int.add hind_int) hpt).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hL2_int hind_int, integral_indicator (hB₁_meas.union hB₂_meas),
      setIntegral_const, smul_eq_mul, mul_comm]
    exact (add_le_add hscore_mse (mul_le_mul_of_nonneg_left hbad_meas (sq_nonneg _))).trans_eq
      (by simp only [C]; ring)
  have hcond_eq : (P.real A)⁻¹ * ∫ ω in A, (θhat ω - θ₁) ^ 2 ∂P =
      ∫ ω, (θhat ω - θ₁) ^ 2 ∂(P[|A]) := by
    change _ = ∫ ω, _ ∂((P A)⁻¹ • P.restrict A)
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def]
  have hPA_pos : 0 < P.real A := ENNReal.toReal_pos hA0 (measure_ne_top P A)
  rw [← hcond_eq, inv_mul_le_iff₀ hPA_pos] at hcond_mse; simpa [mul_comm] using hcond_mse

/-- Almost-everywhere `ℱ_{n - w}`-conditional mean-squared error bound `O(1 / w)` for the
sliding-window 1-bit MLE `aquteEst` under `(A1)`–`(A5)` (Step 1 of `thm:wadd`). -/
theorem condExp_aquteEst_sq_sub_le
    (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    [IsProbabilityMeasure (P_X θ₁)]
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA4 : AssumptionA4 P_X Θ₁ τ_min τ_max)
    (hA5 : AssumptionA5 P_X θ₁ τ_min τ_max) (hle : τ_min ≤ τ_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (n : ℕ), w ≤ n →
        let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
        P[fun ω ↦ (aquteEst P_X Θ₁ θ₀ w hle init n ω - θ₁) ^ 2 | bitFiltration π (n - w)]
          ≤ᵐ[P] fun _ ↦ C / (w : ℝ) := by
  obtain ⟨C, hC_pos, hmse⟩ :=
    aquteEst_cond_mse_le P_X Θ₁ θ₀ θ₁ τ_min τ_max hA1 hA2 hA3 hA4 hA5 hle
  refine ⟨C, hC_pos, fun w hw init n hn ↦ ?_⟩
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init; let P := changeMeasure P_X θ₀ θ₁ 0
  have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero P_X θ₀ θ₁
  let f : (ℕ → ℝ) → ℝ := fun ω ↦ (aquteEst P_X Θ₁ θ₀ w hle init n ω - θ₁) ^ 2
  let m := bitFiltration π (n - w); have hm : m ≤ MeasurableSpace.pi := (bitFiltration π).le _
  refine ae_of_ae_trim hm <| @ae_le_of_forall_setIntegral_le (ℕ → ℝ) m (P.trim hm) (P[f | m])
    (fun _ ↦ C / (w : ℝ)) (integrable_condExp.trim hm stronglyMeasurable_condExp)
    (integrable_const _) fun A hA _ ↦ ?_
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hA,
    setIntegral_condExp hm (integrable_aquteEst_sq_sub θ₀ hA1 hA2 hA3 hle init hn) hA]
  exact (hmse w hw init n hn A hA).trans_eq <| by
    simp [P, measureReal_def, trim_measurableSet_eq hm hA, mul_comm]

end Papers.arxiv_2608_18391

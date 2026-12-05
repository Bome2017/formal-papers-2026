module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.GradientSampler

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Gradient Sampler Bias Bound and Second-Moment Counterexample

Formalization of Algorithm 4 (`alg:gradientSampler`) bias bound (`lem:gradientSamplerBiasBound`)
and the 2-point `d = 1` counterexample (`counterexample_pointwise_survivalProb_in_goodEvent`) to the
pointwise survival-probability bound asserted at `main.tex` L4846–4852 in the proof of
`lem:secondMomentBoundAux`, from Section 3.3 and Appendix D of *Linear Regression with Unknown
Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), proved under standard Lean axioms (see
`GradientSamplerSecondMoment` for `secondMomentBoundAux_of_radius` and `gradientSecondMomentBound`).

## Main declarations

- `Papers.«arxiv-2602.12534».gradientSamplerBiasBound_of_radius`
- `Papers.«arxiv-2602.12534».gradientSamplerBiasBound`
- `Papers.«arxiv-2602.12534».gradientSamplerBiasBound_of_le_one_third`
- `Papers.«arxiv-2602.12534».counterexample_pointwise_survivalProb_in_goodEvent`

## Source correspondence

- `lem:gradientSamplerBiasBound`: `gradientSamplerBiasBound_of_radius`, `gradientSamplerBiasBound`,
  `gradientSamplerBiasBound_of_le_one_third`
- `lem:secondMomentBoundAux`: `counterexample_pointwise_survivalProb_in_goodEvent` (repaired bound
  and `lem:gradientSecondMomentBound` in `GradientSamplerSecondMoment`)

## Implementation notes

- `lem:gradientSamplerBiasBound` (`main.tex` L4737): passing expectations from
  $\mathcal{D}_{\mathrm{obs}}$ to $\mathcal{D}$ via Cauchy–Schwarz incurs an extra factor of
  $1/\sqrt{\alpha}$, turning $\alpha^{-5/4}$ into $\alpha^{-7/4}$. Moreover, small-parameter regimes
  ($\Lambda < 1$ or $\varepsilon \in [1/3, \alpha)$) require explicit uncollapsed additive terms
  (`gradientSamplerBiasBound`), with the collapsed form for $\varepsilon \le 1/3$, $1 \le \Lambda$
  provided in `gradientSamplerBiasBound_of_le_one_third`.
- `lem:secondMomentBoundAux` (`main.tex` L4846–4852): the proof asserts that
  $\mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[p_{S^\star}(x)] \ge \alpha$ implies
  $p_S(x) \ge \alpha - \sqrt{\varepsilon} \ge \alpha^2 / 2$ pointwise for all
  $x \in \mathcal{A} = \{x \mid p_{S^\star \triangle S}(x) \le \sqrt{\varepsilon}\}$. This
  pointwise claim is false under all standing assumptions, as witnessed by
  `counterexample_pointwise_survivalProb_in_goodEvent`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma integrable_integral_compProd {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ]
    {κ : Kernel α β} [IsSFiniteKernel κ] {f : α × β → E} (hf : Integrable f (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ∫ y, f (x, y) ∂(κ x)) μ := by
  rw [Measure.compProd] at hf; simpa using hf.integral_compProd

/-! ### Section 1: Gradient Bias Bound (`lem:gradientSamplerBiasBound`) -/

section GradientBiasBound

private lemma integral_sub_integral_truncatedNormal_sdiff {d : ℕ} (wStar x : Euc d)
    {SStar S : Set ℝ} (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hxSStar : 0 < survivalProb x wStar SStar) (hI_x : 0 < survivalProb x wStar (SStar ∩ S)) :
    (∫ y : ℝ, y • x ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) -
        (∫ y : ℝ, y • x ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (SStar ∩ S))) =
      (-((survivalProb x wStar (SStar \ S) / survivalProb x wStar SStar) *
          ∫ y : ℝ, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (SStar ∩ S)))) • x +
        ∫ y : ℝ, (SStar \ S).indicator (fun z ↦ z • x) y
          ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar) := by
  let I := SStar ∩ S; let E := SStar \ S
  have hE : MeasurableSet E := hSStar.diff hS; have hI : MeasurableSet I := hSStar.inter hS
  have := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hxSStar
  have := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hI_x
  have hsub_y : ∫ y : ℝ, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar) -
      ∫ y : ℝ, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 I) =
      -((survivalProb x wStar E / survivalProb x wStar SStar) *
          ∫ y : ℝ, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 I)) +
        ∫ y : ℝ, E.indicator (fun z ↦ z) y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar) := by
    rw [integral_truncatedNormalMeasure_eq_indicator ⟪wStar, x⟫_ℝ hSStar (fun z ↦ z),
      integral_truncatedNormalMeasure_eq_indicator ⟪wStar, x⟫_ℝ hI (fun z ↦ z),
      integral_truncatedNormalMeasure_eq_indicator ⟪wStar, x⟫_ℝ hSStar (E.indicator (fun z ↦ z))]
    have hdisj : Disjoint I E := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hSStar_disj : SStar = I ∪ E := by ext z; simp [I, E]
    have hg1 : Integrable (fun z : ℝ ↦ z * gaussianPDFReal ⟪wStar, x⟫_ℝ 1 z) := by
      have h1 := (memLp_id_gaussianReal (μ := ⟪wStar, x⟫_ℝ) (v := 1) 1).integrable le_rfl
      rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at h1
      exact h1.congr (ae_of_all _ fun z ↦ mul_comm _ z)
    have hind_E : (fun z : ℝ ↦ SStar.indicator
        (fun z ↦ E.indicator (fun w ↦ w) z * gaussianPDFReal ⟪wStar, x⟫_ℝ 1 z) z) =
        E.indicator (fun z ↦ z * gaussianPDFReal ⟪wStar, x⟫_ℝ 1 z) := by
      ext z; by_cases hzE : z ∈ E <;> [simp [hzE, hzE.1];
        by_cases hzS : z ∈ SStar <;> simp [hzE, hzS]]
    have hsum_abc : (gaussianReal ⟪wStar, x⟫_ℝ 1).real SStar =
        (gaussianReal ⟪wStar, x⟫_ℝ 1).real I + (gaussianReal ⟪wStar, x⟫_ℝ 1).real E := by
      rw [hSStar_disj]; exact measureReal_union hdisj hE
    rw [show (fun z : ℝ ↦ SStar.indicator (fun z ↦ z * gaussianPDFReal ⟪wStar, x⟫_ℝ 1 z) z) =
        fun z ↦ I.indicator (fun z ↦ z * gaussianPDFReal ⟪wStar, x⟫_ℝ 1 z) z +
          E.indicator (fun z ↦ z * gaussianPDFReal ⟪wStar, x⟫_ℝ 1 z) z from
        funext fun z ↦ by rw [hSStar_disj, Set.indicator_union_of_disjoint hdisj],
      integral_add (hg1.indicator hI) (hg1.indicator hE), hind_E, survivalProb_def,
      survivalProb_def, hsum_abc]
    have hb_pos : 0 < (gaussianReal ⟪wStar, x⟫_ℝ 1).real I := hI_x
    have ha_pos : 0 < (gaussianReal ⟪wStar, x⟫_ℝ 1).real I +
        (gaussianReal ⟪wStar, x⟫_ℝ 1).real E := by rw [← hsum_abc]; exact hxSStar
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  rw [integral_smul_const, integral_smul_const, ← sub_smul, hsub_y, add_smul]
  congr 1; rw [show E.indicator (fun z ↦ z • x) = fun z ↦ E.indicator (fun w ↦ w) z • x by
    ext z; by_cases hz : z ∈ E <;> simp [hz], integral_smul_const]

private lemma norm_integral_truncatedModel_sub_idealPosGrad_le {d : ℕ}
    {D : Measure (Euc d)} [IsProbabilityMeasure D] {wStar : Euc d} {SStar S : Set ℝ}
    {α Λ M σ ε R_S : ℝ} (hd : 0 < d) (hS_meas : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hsg : IsSubGaussianFeature D σ) (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hS_sub : S ⊆ Set.Icc (-R_S) R_S) (hRS : 0 ≤ R_S) :
    let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖∫ x, x ∂D‖ ^ 2)
    ‖(∫ q : Euc d × ℝ, q.2 • q.1 ∂(truncatedModelMeasure D wStar SStar)) -
        ∫ q : Euc d × ℝ, q.2 • q.1 ∂(idealPosGradMeasure D wStar SStar S)‖ ≤
      R_S * Real.sqrt (2 * Real.sqrt (ε / α)) * (Λ * Real.sqrt d / Real.sqrt α) +
        Real.sqrt (2 * Real.sqrt (ε / α)) *
          (Real.sqrt d * (Real.sqrt 8 * K + 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖)) := by
  intro K; let Dobs := obsFeatureMeasure D wStar SStar; have hZ := hmass.expectedSurvivalProb_pos
  have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hZ
  have := isProbabilityMeasure_truncatedModelMeasure D wStar hSStar hZ
  have hSS := gaussianReal_zero_one_inter_pos_of_symmDiff_le hS_meas hSStar hmass hε_lt hS_close
  let D_hat := truncatedModelMeasure D wStar SStar; let Q_hat := idealPosGradMeasure D wStar SStar S
  have hint_Dhat := integrable_truncatedModelMeasure_smul hSStar hmass hsg
  have hint_Qhat := integrable_smul_compProd_truncatedNormalKernel wStar wStar hSStar
    (hSStar.inter hS_meas) (by rwa [inter_comm]) hmom
  let E := SStar \ S; let I := SStar ∩ S
  have hE_meas := hSStar.diff hS_meas; have hI_meas := hSStar.inter hS_meas
  let pE : Euc d → ℝ := fun x ↦ survivalProb x wStar E / survivalProb x wStar SStar
  have hpE_prob := integral_survivalProb_sdiff_div_le hS_meas hSStar hmass hε_pos hS_close
  have hpE_m : Measurable pE :=
    (measurable_survivalProb wStar hE_meas).div (measurable_survivalProb wStar hSStar)
  have hpE_nn : ∀ x, 0 ≤ pE x := fun _ ↦
    div_nonneg (survivalProb_nonneg _ _ _) (survivalProb_nonneg _ _ _)
  have hpE_le1 : ∀ x, pE x ≤ 1 := fun x ↦ by
    rcases eq_or_lt_of_le (survivalProb_nonneg x wStar SStar) with hp0 | hp_pos
    · simp [pE, ← hp0]
    · exact (div_le_one hp_pos).mpr (survivalProb_mono x wStar Set.sdiff_subset)
  have hD_hat_E : D_hat.real (Set.univ ×ˢ E) ≤ 2 * Real.sqrt (ε / α) := by
    rw [show D_hat.real (Set.univ ×ˢ E) =
        ∫ q : Euc d × ℝ, (Set.univ ×ˢ E).indicator (fun _ ↦ (1 : ℝ)) q ∂D_hat by
        rw [integral_indicator (MeasurableSet.univ.prod hE_meas), setIntegral_const, smul_eq_mul,
          mul_one],
      integral_truncatedModelMeasure_eq D wStar hSStar
        ((integrable_const (1 : ℝ)).indicator (MeasurableSet.univ.prod hE_meas))]
    refine (integral_congr_ae ((survivalProb_pos_ae_obsFeatureMeasure D wStar hSStar).mono
      fun x _ ↦ ?_)).le.trans hpE_prob
    rw [show (fun y : ℝ ↦ (Set.univ ×ˢ E).indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
      E.indicator (fun _ ↦ (1 : ℝ)) by ext y; by_cases hy : y ∈ E <;> simp [hy],
      integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one,
      truncatedNormalMeasure_def, cond_real_of_subset hE_meas Set.sdiff_subset]
    simp only [survivalProb_def]
  let f1 : Euc d → Euc d := fun x ↦
    (-(pE x * ∫ y : ℝ, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 I))) • x
  have hf1_norm : ∀ x : Euc d, ‖f1 x‖ ≤ R_S * (pE x * ‖x‖) := fun x ↦ by
    have hI_x : 0 < survivalProb x wStar I := by
      rw [show I = S ∩ SStar from inter_comm _ _]
      exact gaussianReal_real_pos_of_zero_one_pos (hS_meas.inter hSStar) hSS _
    have := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hI_x
    have hbd_y : |∫ y : ℝ, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 I)| ≤ R_S :=
      abs_integral_le_integral_abs.trans <|
        (integral_mono_ae ((memLp_id_truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 I 1).integrable
          le_rfl).abs (integrable_const R_S) ((ae_mem_truncatedNormalMeasure ⟪wStar, x⟫_ℝ
            hI_meas).mono fun _ hy ↦ abs_le.mpr (hS_sub hy.2))).trans_eq (by simp)
    dsimp only [f1]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hpE_nn x)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd_y (hpE_nn x))
      (norm_nonneg x)).trans_eq (by ring)
  have hpart1_int : Integrable f1 Dobs :=
    ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm).const_mul R_S).mono'
      ((hpE_m.mul (measurable_integral_id_truncatedNormalMeasure wStar
        hI_meas)).neg.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (hf1_norm x).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg x) (hpE_le1 x)) hRS))
  have hpart2_int : Integrable (fun q : Euc d × ℝ ↦
      (Set.univ ×ˢ E).indicator (fun p : Euc d × ℝ ↦ p.2 • p.1) q) D_hat :=
    hint_Dhat.indicator (MeasurableSet.univ.prod hE_meas)
  have hdiff_eq : (∫ q : Euc d × ℝ, q.2 • q.1 ∂D_hat) - ∫ q : Euc d × ℝ, q.2 • q.1 ∂Q_hat =
      (∫ x : Euc d, f1 x ∂Dobs) +
        ∫ q : Euc d × ℝ, (Set.univ ×ˢ E).indicator (fun p : Euc d × ℝ ↦ p.2 • p.1) q ∂D_hat := by
    have hpart2_c := hpart2_int; dsimp only [D_hat, Q_hat] at hint_Dhat hpart2_c ⊢
    rw [truncatedModelMeasure_def] at hint_Dhat hpart2_c ⊢
    rw [idealPosGradMeasure_def, Measure.integral_compProd hint_Dhat,
      Measure.integral_compProd hint_Qhat, Measure.integral_compProd hpart2_c,
      ← integral_sub (integrable_integral_compProd hint_Dhat)
        (integrable_integral_compProd hint_Qhat),
      ← integral_add hpart1_int (integrable_integral_compProd hpart2_c)]
    refine integral_congr_ae ((survivalProb_pos_ae_obsFeatureMeasure D wStar hSStar).mono
      fun x hx ↦ ?_)
    have hI_x : 0 < (gaussianReal ⟪wStar, x⟫_ℝ 1).real I := by
      rw [show I = S ∩ SStar from inter_comm _ _]
      exact gaussianReal_real_pos_of_zero_one_pos (hS_meas.inter hSStar) hSS _
    have hx' : 0 < (gaussianReal ⟪wStar, x⟫_ℝ 1).real SStar := by
      simpa only [survivalProb_def] using hx
    dsimp only [Pi.sub_apply, Pi.add_apply, f1]
    rw [truncatedNormalKernel_eq_of_pos wStar x hx', truncatedNormalKernel_eq_of_pos wStar x hI_x,
      show (fun y : ℝ ↦ (Set.univ ×ˢ E).indicator (fun p : Euc d × ℝ ↦ p.2 • p.1) (x, y)) =
        E.indicator (fun z ↦ z • x) by ext y; by_cases hy : y ∈ E <;> simp [hy]]
    exact integral_sub_integral_truncatedNormal_sdiff wStar x hS_meas hSStar hx hI_x
  have hbd1 : ‖∫ x : Euc d, f1 x ∂Dobs‖ ≤
      R_S * Real.sqrt (2 * Real.sqrt (ε / α)) * (Λ * Real.sqrt d / Real.sqrt α) := by
    have hint_pEx : Integrable (fun x : Euc d ↦ pE x * ‖x‖) Dobs :=
      (integrable_obsFeatureMeasure hSStar hmom.integrable_norm).mono'
        (hpE_m.aestronglyMeasurable.mul continuous_norm.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hpE_nn x) (norm_nonneg x))]
          exact mul_le_of_le_one_left (norm_nonneg x) (hpE_le1 x))
    have hint_pE2 : Integrable (fun x : Euc d ↦ pE x ^ 2) Dobs :=
      Integrable.of_mem_Icc 0 1 (hpE_m.pow_const 2).aemeasurable
        (ae_of_all _ fun x ↦ ⟨sq_nonneg _, pow_le_one₀ (hpE_nn x) (hpE_le1 x)⟩)
    have hpE2_bd : ∫ x : Euc d, pE x ^ 2 ∂Dobs ≤ 2 * Real.sqrt (ε / α) :=
      (integral_mono hint_pE2 (Integrable.of_mem_Icc 0 1 hpE_m.aemeasurable
        (ae_of_all _ fun x ↦ ⟨hpE_nn x, hpE_le1 x⟩))
        fun x ↦ by nlinarith only [hpE_nn x, hpE_le1 x]).trans hpE_prob
    have hx2_bd : Real.sqrt (∫ x : Euc d, ‖x‖ ^ 2 ∂Dobs) ≤ Λ * Real.sqrt d / Real.sqrt α :=
      (Real.sqrt_le_sqrt (integral_norm_sq_obsFeatureMeasure_le hSStar hmass hmom)).trans_eq <| by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hmom.1,
          mul_comm (Real.sqrt d)]
    have hcs := integral_mul_le_sqrt_mul_sqrt hint_pE2
      (integrable_obsFeatureMeasure hSStar hmom.integrable_norm_sq) hint_pEx
    rw [abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (hpE_nn x) (norm_nonneg x))] at hcs
    exact (((norm_integral_le_integral_norm _).trans (integral_mono hpart1_int.norm
      (hint_pEx.const_mul R_S) hf1_norm)).trans_eq (integral_const_mul _ _)).trans
      ((mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hpE2_bd) hx2_bd
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hRS).trans_eq (by ring))
  have hbd2 : ‖∫ q : Euc d × ℝ, (Set.univ ×ˢ E).indicator (fun p : Euc d × ℝ ↦ p.2 • p.1) q
      ∂D_hat‖ ≤ Real.sqrt (2 * Real.sqrt (ε / α)) *
        (Real.sqrt d * (Real.sqrt 8 * K + 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖)) := by
    let indE : Euc d × ℝ → ℝ := (Set.univ ×ˢ E).indicator (fun _ ↦ (1 : ℝ))
    have htr := memLp_two_and_integral_norm_sq_truncatedModelMeasure_le hSStar hmass hsg
    have hint_ind2 : Integrable (fun q : Euc d × ℝ ↦ indE q ^ 2) D_hat :=
      Integrable.of_mem_Icc 0 1 ((measurable_const.indicator
        (MeasurableSet.univ.prod hE_meas)).pow_const 2).aemeasurable
        (ae_of_all _ fun q ↦ by by_cases hq : q ∈ Set.univ ×ˢ E <;> simp [indE, hq])
    have hcs := integral_mul_le_sqrt_mul_sqrt hint_ind2 htr.1.norm.integrable_sq
      (hpart2_int.norm.congr (ae_of_all _ fun q ↦ by
        by_cases hq : q ∈ Set.univ ×ˢ E <;> simp [indE, hq]))
    rw [abs_of_nonneg (integral_nonneg fun q ↦ mul_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) q) (norm_nonneg _)),
      show ∫ q : Euc d × ℝ, indE q ^ 2 ∂D_hat = D_hat.real (Set.univ ×ˢ E) by
        rw [show (fun q : Euc d × ℝ ↦ indE q ^ 2) = fun q ↦
            (Set.univ ×ˢ E).indicator (fun _ ↦ (1 : ℝ)) q by
          ext q; by_cases hq : q ∈ Set.univ ×ˢ E <;> simp [indE, hq],
          integral_indicator (MeasurableSet.univ.prod hE_meas), setIntegral_const, smul_eq_mul,
          mul_one]] at hcs
    have h1_sqd : 1 ≤ Real.sqrt d := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast hd : (1 : ℝ) ≤ (d : ℝ))
    have hK_nn : 0 ≤ K := by
      have := Real.log_nonneg ((one_le_div hmass.1).mpr hmass.2.1)
      have := zero_lt_one.trans_le hsg.1; positivity
    have hm_nn : 0 ≤ 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖ := by
      have := hmom.1; have := hmass.1; positivity
    have hsqrt_q : Real.sqrt (∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂D_hat) ≤
        Real.sqrt d * (Real.sqrt 8 * K + 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖) := by
      have hsum_le : ∫ q : Euc d × ℝ, ‖q.2 • q.1‖ ^ 2 ∂D_hat ≤
          (Real.sqrt d * Real.sqrt 8 * K + ‖obsCrossMoment D wStar SStar‖) ^ 2 := by
        refine htr.2.trans ?_; simp only [add_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
        linarith only [show 0 ≤ 2 * (Real.sqrt d * Real.sqrt 8 * K) *
          ‖obsCrossMoment D wStar SStar‖ by positivity]
      have h1 := (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by positivity))
      have h2 := (norm_obsCrossMoment_le hSStar hmass hmom).trans
        (le_mul_of_one_le_left hm_nn h1_sqd)
      exact (h1.trans (add_le_add le_rfl h2)).trans_eq (by ring)
    exact ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun q ↦
      by by_cases hq : q ∈ Set.univ ×ˢ E <;> simp [hq]))).trans
      (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hD_hat_E) hsqrt_q (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)))
  rw [hdiff_eq]; exact (norm_add_le _ _).trans (add_le_add hbd1 hbd2)

/-- **Radius-explicit `lem:gradientSamplerBiasBound`**: explicit upper bound on the
gradient sampler bias $\left\|\mathbb{E}[g(w)] - \nabla \widetilde{\mathcal{L}}_S(w)\right\|_2$
for any clipped union of $k_S$ closed intervals $S \subseteq [-R_S, R_S]$. -/
theorem gradientSamplerBiasBound_of_radius {d kS : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {l r : Fin kS → ℝ}
    {α Λ M σ ε ζ R_S : ℝ} (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hsg : IsSubGaussianFeature D σ) (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S) (hζ : 0 < ζ)
    (w : EuclideanSpace ℝ (Fin d)) :
    let S := ⋃ i : Fin kS, Set.Icc (l i) (r i)
    let μ := ∫ x, x ∂D
    let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
    ‖(∫ ξ, gradientSamplerVec l r ζ w ξ ∂(gradientSamplerSeedMeasure D wStar SStar)) -
        gradPerturbedNLL D wStar SStar S w‖ ≤
      2 * R_S * ζ * (Λ * Real.sqrt d / Real.sqrt α) +
        R_S * Real.sqrt (2 * Real.sqrt (ε / α)) * (Λ * Real.sqrt d / Real.sqrt α) +
        Real.sqrt (2 * Real.sqrt (ε / α)) *
          (Real.sqrt d * (Real.sqrt 8 * K + 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖)) := by
  intro S μ K
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim (∫ ξ, _ ∂_) (0 : Euc 0), Subsingleton.elim (gradPerturbedNLL _ _ _ _ _) 0,
      sub_zero, norm_zero]; simp
  · have hZ_pos := hmass.expectedSurvivalProb_pos
    have := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hZ_pos
    have := isProbabilityMeasure_truncatedModelMeasure D wStar hSStar hZ_pos
    have := isProbabilityMeasure_gradientSamplerObsMeasure D wStar w hSStar hZ_pos l r ζ
    have hSS := gaussianReal_zero_one_inter_pos_of_symmDiff_le hS_meas hSStar hmass hε_lt hS_close
    have hS0 : 0 < (gaussianReal 0 1).real S :=
      hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
    have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      have h' : S = ∅ := h; rw [h', measureReal_empty] at hS0; exact lt_irrefl 0 hS0
    have hRS : 0 ≤ R_S := by
      obtain ⟨z0, hz0⟩ := hS_ne; linarith only [(hS_sub hz0).1, (hS_sub hz0).2]
    have hint_Dtilde : Integrable (fun q : Euc d × ℝ ↦ q.2 • q.1)
        (gradientSamplerObsMeasure D wStar w SStar l r ζ) :=
      (memLp_two_smul_gradientSamplerObsMeasure hSStar hmass hmom l r ζ w).integrable
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hint_Qtilde :=
      integrable_smul_compProd_truncatedNormalKernel wStar w hSStar hS_meas hS0 hmom
    have hdecomp : (∫ ξ, gradientSamplerVec l r ζ w ξ ∂(gradientSamplerSeedMeasure D wStar SStar)) -
        gradPerturbedNLL D wStar SStar S w =
        ((∫ q : Euc d × ℝ, q.2 • q.1 ∂(gradientSamplerObsMeasure D wStar w SStar l r ζ)) -
          ∫ q : Euc d × ℝ, q.2 • q.1 ∂(idealModelGradMeasure D wStar w SStar S)) -
        ((∫ q : Euc d × ℝ, q.2 • q.1 ∂(truncatedModelMeasure D wStar SStar)) -
          ∫ q : Euc d × ℝ, q.2 • q.1 ∂(idealPosGradMeasure D wStar SStar S)) := by
      rw [integral_gradientSamplerVec_eq hSStar hmass hmom hsg,
        gradPerturbedNLL_eq_integral_idealMeasures hS_meas hSStar hSS hmom]; abel
    have hterm1 : ‖(∫ q : Euc d × ℝ, q.2 • q.1
          ∂(gradientSamplerObsMeasure D wStar w SStar l r ζ)) -
        ∫ q : Euc d × ℝ, q.2 • q.1 ∂(idealModelGradMeasure D wStar w SStar S)‖ ≤
          2 * R_S * ζ * (Λ * Real.sqrt d / Real.sqrt α) := by
      rw [gradientSamplerObsMeasure_def, idealModelGradMeasure_def,
        Measure.integral_compProd hint_Dtilde, Measure.integral_compProd hint_Qtilde,
        ← integral_sub (integrable_integral_compProd hint_Dtilde)
          (integrable_integral_compProd hint_Qtilde)]
      have hpt : ∀ x : Euc d, ‖(∫ z : ℝ, z • x ∂(dgtTruncatedGaussianKernel l r w ζ x)) -
          ∫ z : ℝ, z • x ∂(truncatedNormalKernel w S x)‖ ≤ (2 * R_S * ζ) * ‖x‖ := fun x ↦ by
        have hx := gaussianReal_real_pos_of_zero_one_pos hS_meas hS0 ⟪w, x⟫_ℝ
        have := isProbabilityMeasure_truncatedNormalMeasure_of_pos _ hx
        rw [dgtTruncatedGaussianKernel_apply, truncatedNormalKernel_eq_of_pos w x hx,
          integral_smul_const, integral_smul_const, ← sub_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((abs_integral_id_sub_le_of_ae_mem_Icc_tvDist hRS
          ((ae_iff.mpr (dgtTruncatedGaussianMeasure_compl_eq_zero l r ⟪w, x⟫_ℝ ζ hS_ne)).mono
            fun _ hz ↦ hS_sub hz)
          ((ae_mem_truncatedNormalMeasure ⟪w, x⟫_ℝ hS_meas).mono fun _ hz ↦ hS_sub hz)).trans
          (mul_le_mul_of_nonneg_left (dgtTruncatedGaussianSampler_spec l r hx hζ).2.1
            (by positivity))) (norm_nonneg x)
      exact (norm_integral_le_integral_norm _).trans <|
        ((integral_mono ((integrable_integral_compProd hint_Dtilde).sub
          (integrable_integral_compProd hint_Qtilde)).norm
          ((integrable_obsFeatureMeasure hSStar hmom.integrable_norm).const_mul _) hpt).trans_eq
          (integral_const_mul _ _)).trans
        (mul_le_mul_of_nonneg_left (integral_norm_obsFeatureMeasure_le hSStar hmass hmom)
          (by positivity))
    have hterm2 := norm_integral_truncatedModel_sub_idealPosGrad_le hd hS_meas hSStar hmass hmom hsg
      hε_pos hε_lt hS_close hS_sub hRS
    rw [hdecomp]; exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- **Unconditional `lem:gradientSamplerBiasBound` (`main.tex` L2487–2503, L4635–4749)**:
unconditional bias bound for Algorithm 4 valid for all `Λ ≥ 0` and all `0 < ε < α`. -/
theorem gradientSamplerBiasBound {d kS : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {l r : Fin kS → ℝ}
    {α Λ M σ ε ζ R_S C_R : ℝ} (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hsg : IsSubGaussianFeature D σ) (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S)
    (hCR : 0 ≤ C_R)
    (hR_S_le : R_S ≤ C_R * (8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + ‖wStar‖) *
      (‖∫ x, x ∂D‖ + σ + Λ / α) * Real.sqrt (1 + Real.log (1 / ε))))
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ Real.sqrt ε) (w : EuclideanSpace ℝ (Fin d)) :
    let S := ⋃ i : Fin kS, Set.Icc (l i) (r i)
    let μ := ∫ x, x ∂D
    ‖(∫ ξ, gradientSamplerVec l r ζ w ξ ∂(gradientSamplerSeedMeasure D wStar SStar)) -
        gradPerturbedNLL D wStar SStar S w‖ ≤
      200 * (1 + C_R) * (1 + ‖wStar‖) * (1 + Real.log (1 / α)) *
        (σ ^ 2 + ‖μ‖ ^ 2 + (σ + ‖μ‖) * Λ + Λ + Λ ^ 2) *
        (1 / α ^ (7 / 4 : ℝ)) * Real.sqrt d * ε ^ (1 / 4 : ℝ) *
        Real.sqrt (1 + Real.log (1 / ε)) := by
  intro S μ
  have hbase := gradientSamplerBiasBound_of_radius hSStar hmass hmom hsg hε_pos hε_lt hS_close
    hS_sub hζ_pos w
  have hα0 := hmass.1; have hα1 := hmass.2.1; have hε1 := hε_lt.trans_le hα1
  have hΛ := hmom.1; have hσ := hsg.1
  have h1α_ge : 1 ≤ 1 + Real.log (1 / α) :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hα0).mpr hα1))
  have hsq1α_le : Real.sqrt (1 + Real.log (1 / α)) ≤ 1 + Real.log (1 / α) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h1α_ge]⟩
  have h1_le_sq1ε : 1 ≤ Real.sqrt (1 + Real.log (1 / ε)) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hε_pos).mpr hε1.le)))
  have hinv : ∀ a b : ℝ, a ≤ b → 1 / α ^ a ≤ 1 / α ^ b := fun _ _ hab ↦
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hα0 _)
      (Real.rpow_le_rpow_of_exponent_ge hα0 hα1 hab)
  have h74 : α * α ^ (3 / 4 : ℝ) = α ^ (7 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one α]; rw [← Real.rpow_add hα0]; norm_num
  have h54 : α * α ^ (1 / 4 : ℝ) = α ^ (5 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one α]; rw [← Real.rpow_add hα0]; norm_num
  have h34 : α ^ (1 / 4 : ℝ) * Real.sqrt α = α ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα0]; norm_num
  have hζ_rpow : ζ ≤ ε ^ (1 / 4 : ℝ) := hζ_le.trans <| by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1.le (by norm_num)
  have hrt_eq : Real.sqrt (2 * Real.sqrt (ε / α)) =
      Real.sqrt 2 * (ε ^ (1 / 4 : ℝ) / α ^ (1 / 4 : ℝ)) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div hε_pos.le, Real.sqrt_eq_rpow ε,
      Real.sqrt_eq_rpow α, Real.sqrt_eq_rpow (ε ^ (1 / 2 : ℝ) / α ^ (1 / 2 : ℝ)),
      Real.div_rpow (Real.rpow_nonneg hε_pos.le _) (Real.rpow_nonneg hα0.le _),
      ← Real.rpow_mul hε_pos.le, ← Real.rpow_mul hα0.le]; norm_num
  have hrt2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  let Q := (1 + ‖wStar‖) * (1 + Real.log (1 / α))
  let R0 := σ ^ 2 + ‖μ‖ ^ 2 + (σ + ‖μ‖) * Λ + Λ + Λ ^ 2
  let P := Q * R0 * (1 / α ^ (7 / 4 : ℝ)) * Real.sqrt d * ε ^ (1 / 4 : ℝ) *
    Real.sqrt (1 + Real.log (1 / ε))
  have ht12 : 2 * R_S * ζ * (Λ * Real.sqrt d / Real.sqrt α) +
      R_S * Real.sqrt (2 * Real.sqrt (ε / α)) * (Λ * Real.sqrt d / Real.sqrt α) ≤
      28 * C_R * P := by
    have hinv12 : 1 / Real.sqrt α ≤ 1 / α ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact hinv (1 / 2) (3 / 4) (by norm_num)
    have hcoeff : (2 * ζ + Real.sqrt (2 * Real.sqrt (ε / α))) / Real.sqrt α ≤
        (7 / 2 : ℝ) * (ε ^ (1 / 4 : ℝ) / α ^ (3 / 4 : ℝ)) := by
      have h1 : 2 * ζ / Real.sqrt α ≤ 2 * (ε ^ (1 / 4 : ℝ) / α ^ (3 / 4 : ℝ)) := by
        rw [mul_div_assoc, div_eq_mul_inv ζ, div_eq_mul_inv (ε ^ (1 / 4 : ℝ))]
        have h1' : (Real.sqrt α)⁻¹ ≤ (α ^ (3 / 4 : ℝ))⁻¹ := by simpa only [one_div] using hinv12
        gcongr
      have h2 : Real.sqrt (2 * Real.sqrt (ε / α)) / Real.sqrt α ≤
          (3 / 2 : ℝ) * (ε ^ (1 / 4 : ℝ) / α ^ (3 / 4 : ℝ)) := by
        rw [hrt_eq, show Real.sqrt 2 * (ε ^ (1 / 4 : ℝ) / α ^ (1 / 4 : ℝ)) / Real.sqrt α =
          Real.sqrt 2 * (ε ^ (1 / 4 : ℝ) / α ^ (3 / 4 : ℝ)) by rw [← h34]; ring]
        exact mul_le_mul_of_nonneg_right hrt2_le (by positivity)
      rw [add_div]; exact (add_le_add h1 h2).trans_eq (by ring)
    have hLam_bd : (‖μ‖ + σ + Λ / α) * Λ * (1 / α ^ (3 / 4 : ℝ)) ≤
        R0 * (1 / α ^ (7 / 4 : ℝ)) := by
      have h37 := mul_le_mul_of_nonneg_left (hinv (3 / 4) (7 / 4) (by norm_num))
        (by positivity : 0 ≤ (σ + ‖μ‖) * Λ)
      have hpoly : (σ + ‖μ‖) * Λ + Λ ^ 2 ≤ R0 := by
        dsimp only [R0]; linarith only [sq_nonneg σ, sq_nonneg ‖μ‖, hΛ]
      calc (‖μ‖ + σ + Λ / α) * Λ * (1 / α ^ (3 / 4 : ℝ))
          = (σ + ‖μ‖) * Λ * (1 / α ^ (3 / 4 : ℝ)) + Λ ^ 2 * (1 / α ^ (7 / 4 : ℝ)) := by
            rw [← h74]; ring
        _ ≤ ((σ + ‖μ‖) * Λ + Λ ^ 2) * (1 / α ^ (7 / 4 : ℝ)) := by linarith only [h37]
        _ ≤ R0 * (1 / α ^ (7 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    have ha1 := mul_le_mul_of_nonneg_left hsq1α_le (by positivity : 0 ≤ 28 * C_R * (1 + ‖wStar‖))
    have ha2 := mul_le_mul ha1 hLam_bd (by positivity) (by positivity)
    calc 2 * R_S * ζ * (Λ * Real.sqrt d / Real.sqrt α) +
          R_S * Real.sqrt (2 * Real.sqrt (ε / α)) * (Λ * Real.sqrt d / Real.sqrt α)
        = R_S * ((2 * ζ + Real.sqrt (2 * Real.sqrt (ε / α))) / Real.sqrt α * (Λ * Real.sqrt d)) :=
          by ring
      _ ≤ (C_R * (8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + ‖wStar‖) *
            (‖μ‖ + σ + Λ / α) * Real.sqrt (1 + Real.log (1 / ε)))) *
            (((7 / 2 : ℝ) * (ε ^ (1 / 4 : ℝ) / α ^ (3 / 4 : ℝ))) * (Λ * Real.sqrt d)) :=
          mul_le_mul hR_S_le (mul_le_mul_of_nonneg_right hcoeff (by positivity))
            (by positivity) (by positivity)
      _ = (28 * C_R * (1 + ‖wStar‖) * Real.sqrt (1 + Real.log (1 / α)) *
            ((‖μ‖ + σ + Λ / α) * Λ * (1 / α ^ (3 / 4 : ℝ)))) *
            (Real.sqrt d * ε ^ (1 / 4 : ℝ) * Real.sqrt (1 + Real.log (1 / ε))) := by ring
      _ ≤ (28 * C_R * (1 + ‖wStar‖) * (1 + Real.log (1 / α)) * (R0 * (1 / α ^ (7 / 4 : ℝ)))) *
            (Real.sqrt d * ε ^ (1 / 4 : ℝ) * Real.sqrt (1 + Real.log (1 / ε))) :=
          mul_le_mul_of_nonneg_right ha2 (by positivity)
      _ = 28 * C_R * P := by dsimp only [P, Q]; ring
  let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
  have ht3 : Real.sqrt (2 * Real.sqrt (ε / α)) *
      (Real.sqrt d * (Real.sqrt 8 * K + 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖)) ≤ 198 * P := by
    have hK_le : K ≤ 48 * Q * (σ ^ 2 + ‖μ‖ ^ 2) := by
      have h1 : σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2 ≤
          (1 + Real.log (1 / α)) * (σ ^ 2 + ‖μ‖ ^ 2) := by nlinarith only [sq_nonneg ‖μ‖, h1α_ge]
      dsimp only [K, Q]; exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    have hrt16 : Real.sqrt 2 * Real.sqrt 8 = 4 := by
      rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 8 = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
      h1α_ge
    have hw_le : ‖wStar‖ ≤ Q :=
      (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity) h1α_ge)
    have hi57 : 1 / α ^ (5 / 4 : ℝ) ≤ 1 / α ^ (7 / 4 : ℝ) := hinv (5 / 4) (7 / 4) (by norm_num)
    have hp1 : Real.sqrt 2 * Real.sqrt 8 * K * (1 / α ^ (1 / 4 : ℝ)) ≤
        192 * (σ ^ 2 + ‖μ‖ ^ 2) * Q * (1 / α ^ (7 / 4 : ℝ)) := by
      rw [hrt16]; exact (mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by norm_num))
        (hinv (1 / 4) (7 / 4) (by norm_num)) (by positivity) (by positivity)).trans_eq (by ring)
    have hp2 : Real.sqrt 2 * (3 * Λ / (2 * α)) * (1 / α ^ (1 / 4 : ℝ)) ≤
        3 * Λ * Q * (1 / α ^ (7 / 4 : ℝ)) := by
      rw [show Real.sqrt 2 * (3 * Λ / (2 * α)) * (1 / α ^ (1 / 4 : ℝ)) =
        (Real.sqrt 2 * (3 / 2)) * (Λ * (1 / α ^ (5 / 4 : ℝ))) by rw [← h54]; ring]
      exact (mul_le_mul (by linarith only [hrt2_le]) (mul_le_mul_of_nonneg_left hi57 hΛ)
        (by positivity) zero_le_three).trans ((le_mul_of_one_le_left (by positivity) hQ1).trans_eq
          (by ring))
    have hp3 : Real.sqrt 2 * ((Λ ^ 2 / α) * ‖wStar‖) * (1 / α ^ (1 / 4 : ℝ)) ≤
        2 * Λ ^ 2 * Q * (1 / α ^ (7 / 4 : ℝ)) := by
      rw [show Real.sqrt 2 * ((Λ ^ 2 / α) * ‖wStar‖) * (1 / α ^ (1 / 4 : ℝ)) =
        Real.sqrt 2 * ((Λ ^ 2 * ‖wStar‖) * (1 / α ^ (5 / 4 : ℝ))) by rw [← h54]; ring]
      exact (mul_le_mul (by linarith only [hrt2_le]) (mul_le_mul (mul_le_mul_of_nonneg_left hw_le
        (sq_nonneg Λ)) hi57 (by positivity) (by positivity)) (by positivity) zero_le_two).trans_eq
          (by ring)
    have hpoly3 : 192 * (σ ^ 2 + ‖μ‖ ^ 2) + 3 * Λ + 2 * Λ ^ 2 ≤ 198 * R0 := by
      have hmul_nn : 0 ≤ (σ + ‖μ‖) * Λ := by positivity
      dsimp only [R0]; linarith only [sq_nonneg ‖μ‖, sq_nonneg σ, hΛ, sq_nonneg Λ, hmul_nn]
    have hbr_le : Real.sqrt 2 * (Real.sqrt 8 * K + 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖) *
        (1 / α ^ (1 / 4 : ℝ)) ≤ 198 * R0 * Q * (1 / α ^ (7 / 4 : ℝ)) :=
      (calc Real.sqrt 2 * (Real.sqrt 8 * K + 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖) *
            (1 / α ^ (1 / 4 : ℝ))
          = Real.sqrt 2 * Real.sqrt 8 * K * (1 / α ^ (1 / 4 : ℝ)) +
            Real.sqrt 2 * (3 * Λ / (2 * α)) * (1 / α ^ (1 / 4 : ℝ)) +
            Real.sqrt 2 * ((Λ ^ 2 / α) * ‖wStar‖) * (1 / α ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (192 * (σ ^ 2 + ‖μ‖ ^ 2) + 3 * Λ + 2 * Λ ^ 2) * (Q * (1 / α ^ (7 / 4 : ℝ))) :=
          (add_le_add (add_le_add hp1 hp2) hp3).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hpoly3 (by positivity)).trans_eq (by ring))
    rw [hrt_eq, show Real.sqrt 2 * (ε ^ (1 / 4 : ℝ) / α ^ (1 / 4 : ℝ)) * (Real.sqrt d *
        (Real.sqrt 8 * K + 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖)) =
      (Real.sqrt 2 * (Real.sqrt 8 * K + 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖) *
        (1 / α ^ (1 / 4 : ℝ))) * Real.sqrt d * ε ^ (1 / 4 : ℝ) by ring]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbr_le (Real.sqrt_nonneg d))
      (Real.rpow_nonneg hε_pos.le _)).trans (le_mul_of_one_le_right (by positivity)
        h1_le_sq1ε)).trans_eq (by dsimp only [P]; ring)
  have hP_nn : 0 ≤ P := by positivity
  have hsum : 28 * C_R * P + 198 * P ≤ 200 * (1 + C_R) * P :=
    (mul_le_mul_of_nonneg_right (by linarith only [hCR] : 28 * C_R + 198 ≤ 200 * (1 + C_R))
      hP_nn).trans_eq' (by ring)
  exact (hbase.trans (add_le_add ht12 ht3)).trans (hsum.trans_eq (by dsimp only [P, Q, R0]; ring))

/-- Collapsed **`lem:gradientSamplerBiasBound`** for $\varepsilon \le 1/3$ and
$1 \le \Lambda$. -/
theorem gradientSamplerBiasBound_of_le_one_third {d kS : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {l r : Fin kS → ℝ}
    {α Λ M σ ε ζ R_S C_R : ℝ} (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hsg : IsSubGaussianFeature D σ) (hε_pos : 0 < ε) (hε_lt : ε < α) (hε_le : ε ≤ 1 / 3)
    (hΛ : 1 ≤ Λ)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S)
    (hCR : 0 ≤ C_R)
    (hR_S_le : R_S ≤ C_R * (8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + ‖wStar‖) *
      (‖∫ x, x ∂D‖ + σ + Λ / α) * Real.sqrt (1 + Real.log (1 / ε))))
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ Real.sqrt ε) (w : EuclideanSpace ℝ (Fin d)) :
    let S := ⋃ i : Fin kS, Set.Icc (l i) (r i)
    let μ := ∫ x, x ∂D
    ‖(∫ ξ, gradientSamplerVec l r ζ w ξ ∂(gradientSamplerSeedMeasure D wStar SStar)) -
        gradPerturbedNLL D wStar SStar S w‖ ≤
      1500 * (1 + C_R) * (1 + ‖wStar‖) * (σ ^ 2 + ‖μ‖ ^ 2) * (1 + Real.log (1 / α)) *
        (Λ ^ 2 / α ^ (7 / 4 : ℝ)) * Real.sqrt d * ε ^ (1 / 4 : ℝ) *
        Real.sqrt (Real.log (1 / ε)) := by
  intro S μ
  have hbase := gradientSamplerBiasBound hSStar hmass hmom hsg hε_pos hε_lt hS_close hS_sub hCR
    hR_S_le hζ_pos hζ_le w
  have hσ := hsg.1; have hα0 := hmass.1
  have hlog3 : 1 ≤ Real.log (1 / ε) := by
    have h3 : Real.exp 1 ≤ 1 / ε := Real.exp_one_lt_three.le.trans ((le_div_iff₀ hε_pos).mpr
      (by linarith only [hε_le]))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hsq_log : Real.sqrt (1 + Real.log (1 / ε)) ≤ (3 / 2 : ℝ) * Real.sqrt (Real.log (1 / ε)) :=
    (Real.sqrt_le_sqrt (by linarith only [hlog3] :
      1 + Real.log (1 / ε) ≤ (9 / 4 : ℝ) * Real.log (1 / ε))).trans_eq <| by
      rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  have hpoly : σ ^ 2 + ‖μ‖ ^ 2 + (σ + ‖μ‖) * Λ + Λ + Λ ^ 2 ≤
      (9 / 2 : ℝ) * (σ ^ 2 + ‖μ‖ ^ 2) * Λ ^ 2 := by
    have h1s : 1 ≤ σ ^ 2 + ‖μ‖ ^ 2 := by nlinarith only [sq_nonneg ‖μ‖, hσ]
    have h1L : 1 ≤ Λ ^ 2 := by nlinarith only [hΛ]
    have hL : Λ ≤ Λ ^ 2 := by nlinarith only [hΛ]
    have hsm : σ + ‖μ‖ ≤ (3 / 2 : ℝ) * (σ ^ 2 + ‖μ‖ ^ 2) := by
      nlinarith only [sq_nonneg (‖μ‖ - 1), hσ]
    have hsmΛ : (σ + ‖μ‖) * Λ ≤ (3 / 2 : ℝ) * (σ ^ 2 + ‖μ‖ ^ 2) * Λ ^ 2 :=
      (mul_le_mul hsm hL (by positivity) (by positivity)).trans_eq (by ring)
    nlinarith only [hsmΛ, le_mul_of_one_le_right (by positivity : 0 ≤ σ ^ 2 + ‖μ‖ ^ 2) h1L,
      le_mul_of_one_le_left (by positivity : 0 ≤ Λ) h1s,
      (le_mul_of_one_le_left (by positivity : 0 ≤ Λ) h1s).trans
        (mul_le_mul_of_nonneg_left hL (by positivity)),
      le_mul_of_one_le_left (sq_nonneg Λ) h1s]
  have hLα : 0 ≤ 1 + Real.log (1 / α) := by
    linarith only [Real.log_nonneg ((one_le_div hα0).mpr hmass.2.1)]
  have h1 : 200 * (1 + C_R) * (1 + ‖wStar‖) * (1 + Real.log (1 / α)) *
      (σ ^ 2 + ‖μ‖ ^ 2 + (σ + ‖μ‖) * Λ + Λ + Λ ^ 2) * (1 / α ^ (7 / 4 : ℝ)) * Real.sqrt d *
      ε ^ (1 / 4 : ℝ) * Real.sqrt (1 + Real.log (1 / ε)) ≤
      200 * (1 + C_R) * (1 + ‖wStar‖) * (1 + Real.log (1 / α)) *
        ((9 / 2 : ℝ) * (σ ^ 2 + ‖μ‖ ^ 2) * Λ ^ 2) * (1 / α ^ (7 / 4 : ℝ)) * Real.sqrt d *
        ε ^ (1 / 4 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt (Real.log (1 / ε))) := by gcongr
  have hnn : 0 ≤ (1 + C_R) * (1 + ‖wStar‖) * (σ ^ 2 + ‖μ‖ ^ 2) * (1 + Real.log (1 / α)) *
      (Λ ^ 2 / α ^ (7 / 4 : ℝ)) * Real.sqrt d * ε ^ (1 / 4 : ℝ) *
      Real.sqrt (Real.log (1 / ε)) := by positivity
  exact (hbase.trans h1).trans <| (le_of_eq (by ring)).trans <|
    (mul_le_mul_of_nonneg_right (by norm_num : (1350 : ℝ) ≤ 1500) hnn).trans_eq (by ring)

end GradientBiasBound

/-! ### Section 2: Counterexample to Pointwise Survival Lower Bound (`lem:secondMomentBoundAux`) -/

section PointwiseSurvivalCounterexample

/-- Counterexample refuting the pointwise claim in `lem:secondMomentBoundAux`
(`main.tex` L4846–4852): on `d = 1` with $w^\star = u_0$, $S = S^\star = [-1, 1]$, and
$\mathcal{D} = \frac{9}{10}\delta_{u_0} + \frac{1}{10}\delta_{10 u_0}$, all standing assumptions
(`HasSurvivalMass`, `IsSubGaussianFeature`, `HasFeatureMomentBounds`,
`HasIdentifiableObsSecondMoment`, `IsUnionOfIntervals`) and
$\mathcal{D}_y(w^\star; S^\star \triangle S) \le \varepsilon$ hold, and $x_1 = 10 u_0$ lies in the
good set $\mathcal{A} = \{x \mid p_{S^\star \triangle S}(x) \le \sqrt{\varepsilon}\}$ with
$\mathcal{D}_{\mathrm{obs}}(\{x_1\}) > 0$, yet $p_S(x_1) < \alpha - \sqrt{\varepsilon}$ and
$p_S(x_1) < \alpha^2 / 2$. -/
theorem counterexample_pointwise_survivalProb_in_goodEvent :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure D)
      (wStar x₁ : EuclideanSpace ℝ (Fin 1)) (SStar S : Set ℝ) (α σ Λ M ρ ε : ℝ),
      0 < α ∧ α < 1 ∧ 1 ≤ σ ∧ 0 ≤ Λ ∧ 0 ≤ M ∧ 0 < ρ ∧ 0 < ε ∧ ε < α ^ 2 / 4 ∧
      IsUnionOfIntervals 1 SStar ∧
      HasSurvivalMass D wStar SStar α ∧
      IsSubGaussianFeature D σ ∧
      HasFeatureMomentBounds D Λ M ∧
      HasIdentifiableObsSecondMoment D wStar SStar ρ ∧
      responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε ∧
      0 < (obsFeatureMeasure D wStar SStar).real {x₁} ∧
      survivalProb x₁ wStar (symmDiff SStar S) ≤ Real.sqrt ε ∧
      survivalProb x₁ wStar S < α - Real.sqrt ε ∧
      survivalProb x₁ wStar S < α ^ 2 / 2 := by
  let u₀ : Euc 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let x₁ : Euc 1 := (10 : ℝ) • u₀
  let D : Measure (Euc 1) :=
    ENNReal.ofReal (9 / 10 : ℝ) • Measure.dirac u₀ +
      ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac x₁
  have hD_univ : D Set.univ = 1 := by
    simp only [D, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hprobD : IsProbabilityMeasure D := ⟨hD_univ⟩
  let S₀ : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hS₀_meas : MeasurableSet S₀ := measurableSet_Icc
  have hu₀_norm : ‖u₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hx₁_norm : ‖x₁‖ = 10 := by simp [x₁, hu₀_norm, norm_smul]
  have hx₁_inner : ⟪u₀, x₁⟫_ℝ = 10 := by simp [x₁, inner_smul_right, hu₀_norm]
  have hp_u₀_ge : (1 / 6 : ℝ) ≤ survivalProb u₀ u₀ S₀ := by
    rw [survivalProb_def, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
      gaussianReal_real_eq_integral_indicator 1 hS₀_meas]
    have hI01 : Icc (0 : ℝ) 1 ⊆ S₀ := fun z ⟨h0, h1⟩ ↦ ⟨by linarith only [h0], h1⟩
    have hsqrt_le : Real.sqrt (2 * π) ≤ 3 :=
      (Real.sqrt_le_sqrt (by linarith [Real.pi_lt_d2] : 2 * π ≤ 3 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hinv_ge : (3 : ℝ)⁻¹ ≤ (Real.sqrt (2 * π))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    have hmono := integral_mono_of_nonneg (f := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 6 : ℝ)))
      (ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) z)
      ((integrable_gaussianPDFReal 1 1).indicator hS₀_meas) (ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hI01 hz),
            gaussianPDFReal_def, NNReal.coe_one, mul_one]
          have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(z - 1) ^ 2 / 2) := by
            have h1 : (-1 / 2 : ℝ) ≤ -(z - 1) ^ 2 / 2 := by nlinarith only [hz.1, hz.2]
            linarith only [Real.add_one_le_exp (-(z - 1) ^ 2 / 2), h1]
          calc (1 / 6 : ℝ) = (3 : ℝ)⁻¹ * (1 / 2) := by norm_num
            _ ≤ (Real.sqrt (2 * π))⁻¹ * Real.exp (-(z - 1) ^ 2 / 2) :=
              mul_le_mul hinv_ge hexp (by norm_num) (by positivity)
            _ = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(z - 1) ^ 2 / (2 * 1)) := by rw [mul_one]
        · rw [Set.indicator_of_notMem hz]
          exact Set.indicator_nonneg (fun y _ ↦ gaussianPDFReal_nonneg 1 1 y) z)
    have hvol : ∫ z : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 6 : ℝ)) z = 1 / 6 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
    linarith only [hmono, hvol]
  have hp_x₁_pos : 0 < survivalProb x₁ u₀ S₀ := by
    rw [survivalProb_def, hx₁_inner, gaussianReal_real_eq_integral_indicator 10 hS₀_meas]
    have hmono := integral_mono_of_nonneg
      (f := S₀.indicator (fun _ ↦ gaussianPDFReal 10 1 (-1)))
      (ae_of_all _ fun z ↦ Set.indicator_nonneg
        (fun _ _ ↦ (gaussianPDFReal_pos 10 1 (-1) one_ne_zero).le) z)
      ((integrable_gaussianPDFReal 10 1).indicator hS₀_meas) (ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ S₀
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
            nlinarith only [hz.1, hz.2]) (by positivity)
        · simp [hz])
    have hvol : ∫ z : ℝ, S₀.indicator (fun _ ↦ gaussianPDFReal 10 1 (-1)) z =
        2 * gaussianPDFReal 10 1 (-1) := by
      rw [integral_indicator hS₀_meas, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      ring
    linarith only [hmono, hvol,
      mul_pos (zero_lt_two' ℝ) (gaussianPDFReal_pos 10 1 (-1) one_ne_zero)]
  have hp_x₁_lt : survivalProb x₁ u₀ S₀ < 1 / 1000 := by
    rw [survivalProb_def, hx₁_inner, gaussianReal_real_eq_integral_indicator 10 hS₀_meas]
    have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (2 * π) :=
      (Real.sqrt_sq zero_le_two).symm.trans_le (Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three]))
    have hinv_le : (Real.sqrt (2 * π))⁻¹ ≤ 1 / 2 :=
      (inv_anti₀ zero_lt_two hsqrt_ge).trans_eq (by norm_num)
    have hexp40 : Real.exp (-40 : ℝ) < 1 / 2000 := by
      have h2 : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le 40
      rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) h2).trans_lt (by norm_num)
    have hint_rhs : Integrable (S₀.indicator (fun _ ↦ (1 / 2 : ℝ) * Real.exp (-40))) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator hS₀_meas
    have hmono := integral_mono ((integrable_gaussianPDFReal 10 1).indicator hS₀_meas)
      hint_rhs fun z ↦ by
        by_cases hz : z ∈ S₀
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
            gaussianPDFReal_def, NNReal.coe_one, mul_one]
          exact mul_le_mul hinv_le (Real.exp_le_exp.mpr <| by nlinarith only [hz.1, hz.2])
            (Real.exp_nonneg _) (by positivity)
        · simp [hz]
    have hvol : ∫ z : ℝ, S₀.indicator (fun _ ↦ (1 / 2 : ℝ) * Real.exp (-40)) z =
        Real.exp (-40) := by
      rw [integral_indicator hS₀_meas, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      ring
    linarith only [hmono, hvol, hexp40]
  have hint_D_vec : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (g : Euc 1 → E),
      Integrable g D ∧ ∫ x, g x ∂D = (9 / 10 : ℝ) • g u₀ + (1 / 10 : ℝ) • g x₁ := by
    intro E _ _ _ g
    have h1 : Integrable g (ENNReal.ofReal (9 / 10 : ℝ) • Measure.dirac u₀) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable g (ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac x₁) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨h1.add_measure h2, ?_⟩
    dsimp only [D]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
  have hint_D : ∀ (g : Euc 1 → ℝ),
      ∫ x, g x ∂D = (9 / 10 : ℝ) * g u₀ + (1 / 10 : ℝ) * g x₁ := fun g ↦ by
    simpa [smul_eq_mul] using (hint_D_vec g).2
  have hmass : HasSurvivalMass D u₀ S₀ (3 / 20) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [expectedSurvivalProb_def, hint_D]
    linarith only [hp_u₀_ge, survivalProb_nonneg x₁ u₀ S₀]
  have hZ := hmass.expectedSurvivalProb_pos
  have hZ_le := expectedSurvivalProb_le_one D u₀ hS₀_meas
  have hD_norm : ∀ v : Euc 1, ⟪u₀, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    have heq : ‖v‖ ^ 2 = ⟪u₀, v⟫_ℝ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u₀, EuclideanSpace.inner_single_left, sq_abs]
    exact heq.symm
  have hsg : IsSubGaussianFeature D 20 := by
    obtain ⟨hμ_int, hμ_val⟩ := hint_D_vec (id : Euc 1 → Euc 1)
    refine ⟨by norm_num, hμ_int, fun v hv ↦ ?_⟩
    set μ := ∫ x, x ∂D
    have hμ_eq : μ = (19 / 10 : ℝ) • u₀ := by
      rw [show μ = (9 / 10 : ℝ) • u₀ + (1 / 10 : ℝ) • x₁ from hμ_val]
      simp only [x₁, smul_smul]; ext i; simp; ring
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith only [hsq, Real.exp_nonneg (1 / 2 : ℝ)]
    have hbd_pt : ∀ x : Euc 1, ‖x - μ‖ ≤ 10 →
        ENNReal.ofReal (Real.exp ((|⟪x - μ, v⟫_ℝ| / 20) ^ (2 : ℝ))) ≤ 2 := fun x hx ↦ by
      have hcs : |⟪x - μ, v⟫_ℝ| ≤ 10 := (abs_real_inner_le_norm (x - μ) v).trans (by
        simpa [hv] using hx)
      have hdiv : (|⟪x - μ, v⟫_ℝ| / 20) ^ (2 : ℝ) ≤ 1 / 2 := by
        rw [Real.rpow_two, div_pow, sq_abs]
        have hsq : ⟪x - μ, v⟫_ℝ ^ 2 ≤ 100 :=
          (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hcs 2 |>.trans_eq (by norm_num))
        linarith only [hsq]
      exact (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr hdiv).trans hexp_half)).trans_eq
        (by norm_num)
    refine psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two (by norm_num)
      ((by fun_prop : Continuous fun x : Euc 1 ↦ ⟪x - μ, v⟫_ℝ).aestronglyMeasurable) ?_
    have hu_bd : ‖u₀ - μ‖ ≤ 10 := by
      rw [hμ_eq, show u₀ - (19 / 10 : ℝ) • u₀ = (1 - 19 / 10 : ℝ) • u₀ by rw [sub_smul, one_smul],
        norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs]; norm_num
    have hx_bd : ‖x₁ - μ‖ ≤ 10 := by
      rw [hμ_eq, show x₁ = (10 : ℝ) • u₀ from rfl, ← sub_smul, norm_smul, hu₀_norm, mul_one,
        Real.norm_eq_abs]; norm_num
    have hadd : ∫⁻ x, ENNReal.ofReal (Real.exp ((|⟪x - μ, v⟫_ℝ| / 20) ^ (2 : ℝ))) ∂D =
        ENNReal.ofReal (9 / 10 : ℝ) *
          ENNReal.ofReal (Real.exp ((|⟪u₀ - μ, v⟫_ℝ| / 20) ^ (2 : ℝ))) +
        ENNReal.ofReal (1 / 10 : ℝ) *
          ENNReal.ofReal (Real.exp ((|⟪x₁ - μ, v⟫_ℝ| / 20) ^ (2 : ℝ))) := by
      dsimp only [D]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop), smul_eq_mul,
        smul_eq_mul]
    rw [hadd]
    calc ENNReal.ofReal (9 / 10 : ℝ) *
            ENNReal.ofReal (Real.exp ((|⟪u₀ - μ, v⟫_ℝ| / 20) ^ (2 : ℝ))) +
          ENNReal.ofReal (1 / 10 : ℝ) *
            ENNReal.ofReal (Real.exp ((|⟪x₁ - μ, v⟫_ℝ| / 20) ^ (2 : ℝ)))
        ≤ ENNReal.ofReal (9 / 10 : ℝ) * 2 + ENNReal.ofReal (1 / 10 : ℝ) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hbd_pt u₀ hu_bd) zero_le)
            (mul_le_mul_of_nonneg_left (hbd_pt x₁ hx_bd) zero_le)
      _ = 2 := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hmom : HasFeatureMomentBounds D 10 10 := by
    have hmem_bd : ∀ (v : Euc 1) (p : ℝ≥0∞), p ≠ ⊤ → MemLp (fun x ↦ ⟪x, v⟫_ℝ) p D := by
      intro v p hp
      have hbad : ∀ x ∈ ({u₀, x₁} : Set (Euc 1)), ¬ (10 * ‖v‖ < ‖⟪x, v⟫_ℝ‖) := by
        intro x hx; rw [not_lt, Real.norm_eq_abs]
        rcases hx with rfl | rfl
        · exact (abs_real_inner_le_norm u₀ v).trans (by rw [hu₀_norm]; linarith [norm_nonneg v])
        · exact (abs_real_inner_le_norm x₁ v).trans (by rw [hx₁_norm])
      have hmeas_b : MeasurableSet {x : Euc 1 | 10 * ‖v‖ < ‖⟪x, v⟫_ℝ‖} :=
        measurableSet_lt measurable_const (by fun_prop)
      refine MemLp.of_bound (by fun_prop) (10 * ‖v‖) ?_
      rw [ae_iff]; simp only [not_le]
      dsimp only [D]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas_b]
      rw [Set.indicator_of_notMem (hbad u₀ (Or.inl rfl)),
        Set.indicator_of_notMem (hbad x₁ (Or.inr rfl))]
      simp
    refine ⟨by norm_num, by norm_num, fun v ↦ hmem_bd v 2 (by norm_num),
      fun v ↦ hmem_bd v 4 (by norm_num), fun v hv ↦ ⟨?_, ?_⟩⟩ <;>
    · rw [hint_D]
      have h1 : ⟪u₀, v⟫_ℝ ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm u₀ v).trans (by rw [hu₀_norm, hv, mul_one])) 2).trans_eq
            (by norm_num)
      have h2 : ⟪x₁, v⟫_ℝ ^ 2 ≤ 100 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm x₁ v).trans (by rw [hx₁_norm, hv, mul_one])) 2).trans_eq
            (by norm_num)
      nlinarith only [h1, h2, sq_nonneg (⟪u₀, v⟫_ℝ ^ 2), sq_nonneg (⟪x₁, v⟫_ℝ ^ 2)]
  have hcons : HasIdentifiableObsSecondMoment D u₀ S₀ (1 / 3) := by
    refine ⟨by norm_num, fun v ↦ ?_⟩
    rw [integral_obsFeatureMeasure_real D u₀ hS₀_meas, hint_D]
    have hnn2 : 0 ≤ survivalProb x₁ u₀ S₀ * ⟪x₁, v⟫_ℝ ^ 2 :=
      mul_nonneg (survivalProb_nonneg x₁ u₀ S₀) (sq_nonneg _)
    have hdiv : (9 / 10 : ℝ) * (survivalProb u₀ u₀ S₀ * ⟪u₀, v⟫_ℝ ^ 2) ≤
        (9 / 10 : ℝ) * (survivalProb u₀ u₀ S₀ * ⟪u₀, v⟫_ℝ ^ 2) +
          (1 / 10 : ℝ) * (survivalProb x₁ u₀ S₀ * ⟪x₁, v⟫_ℝ ^ 2) := by linarith only [hnn2]
    calc (1 / 3 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤ (3 / 20 : ℝ) * ⟪u₀, v⟫_ℝ ^ 2 := by
          rw [hD_norm]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ ≤ (9 / 10 : ℝ) * (survivalProb u₀ u₀ S₀ * ⟪u₀, v⟫_ℝ ^ 2) := by
          nlinarith only [hp_u₀_ge, sq_nonneg ⟪u₀, v⟫_ℝ]
      _ ≤ ((9 / 10 : ℝ) * (survivalProb u₀ u₀ S₀ * ⟪u₀, v⟫_ℝ ^ 2) +
            (1 / 10 : ℝ) * (survivalProb x₁ u₀ S₀ * ⟪x₁, v⟫_ℝ ^ 2)) /
            expectedSurvivalProb D u₀ S₀ :=
          (le_div_iff₀ hZ).mpr (by
            have hnn1 : 0 ≤ (9 / 10 : ℝ) * (survivalProb u₀ u₀ S₀ * ⟪u₀, v⟫_ℝ ^ 2) :=
              mul_nonneg (by norm_num) (mul_nonneg (survivalProb_nonneg _ _ _) (sq_nonneg _))
            nlinarith only [hdiv, hZ_le, hnn1])
  have hobs_pos : 0 < (obsFeatureMeasure D u₀ S₀).real {x₁} := by
    have := isProbabilityMeasure_obsFeatureMeasure D u₀ hS₀_meas hZ
    rw [show (obsFeatureMeasure D u₀ S₀).real {x₁} =
        ∫ x, ({x₁} : Set (Euc 1)).indicator (fun _ ↦ (1 : ℝ)) x ∂(obsFeatureMeasure D u₀ S₀) by
      rw [integral_indicator (measurableSet_singleton x₁), setIntegral_const, smul_eq_mul, mul_one],
      integral_obsFeatureMeasure_real D u₀ hS₀_meas, hint_D]
    have hne : u₀ ∉ ({x₁} : Set (Euc 1)) := Set.notMem_singleton_iff.mpr fun heq ↦ by
      have := congrArg norm heq; rw [hu₀_norm, hx₁_norm] at this; norm_num at this
    rw [Set.indicator_of_notMem hne, Set.indicator_of_mem (Set.mem_singleton x₁)]
    simp only [mul_zero, mul_one, zero_add]
    exact div_pos (mul_pos (by norm_num) hp_x₁_pos) hZ
  have hsqrt_eps : Real.sqrt (1 / 200) ≤ 1 / 10 :=
    (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have hmarg0 : responseMarginalMass D u₀ u₀ S₀ (symmDiff S₀ S₀) ≤ 1 / 200 := by
    have := isProbabilityMeasure_obsFeatureMeasure D u₀ hS₀_meas hZ
    simp only [responseMarginalMass_def, symmDiff_self, bot_eq_empty, survivalProb_empty,
      integral_zero]; norm_num
  have hsurv0 : survivalProb x₁ u₀ (symmDiff S₀ S₀) ≤ Real.sqrt (1 / 200) := by
    simp only [symmDiff_self, bot_eq_empty, survivalProb_empty]; positivity
  exact ⟨D, hprobD, u₀, x₁, S₀, S₀, 3 / 20, 20, 10, 10, 1 / 3, 1 / 200,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ⟨fun _ ↦ S₀, fun _ ↦ Set.ordConnected_Icc, by rw [Set.iUnion_const]⟩,
    hmass, hsg, hmom, hcons, hmarg0, hobs_pos, hsurv0, by linarith only [hp_x₁_lt, hsqrt_eps],
    by linarith only [hp_x₁_lt]⟩

end PointwiseSurvivalCounterexample

end Papers.arxiv_2602_12534

end

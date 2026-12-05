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

public import Papers.arxiv_2610_29935.NoiseOperators

/-!
# Section 4.2 Stochastic Estimates (Lemmas 4.8–4.9), Tail Decay (`JJ2`), and Increment Bounds

This module proves the full-generality stopped maximal inequalities of Section 4.2 (**Lemma 4.8
`LEM:R2`** and **Lemma 4.9 `LEM:I3`**, both `\label{SS5}` and the difference estimate `\label{SS6}`)
without any artificial deterministic $L^\infty_\omega$ envelope assumption, the high-frequency tail
estimate eq. (5.6), and subinterval $[t_1, t_2] \subseteq [0, T]$ Doob $L^2$
increment bounds.

## Main declarations

* `Papers.arxiv_2610_29935.stoppedSupNorm`: stopped supremum norm $\|u(\omega)\|_{C_\tau H^s}$.
* `Papers.arxiv_2610_29935.integral_sq_sSup_Icc_sub_le`: subinterval $[t_1, t_2]$ Doob $L^2$
  increment bound.
* `Papers.arxiv_2610_29935.exists_stopped_stochInt_opGamma2`,
  `Papers.arxiv_2610_29935.lemma_R2_opGamma2`,
  `Papers.arxiv_2610_29935.lemma_R2_opGamma2_sub` (Lemma 4.8).
* `Papers.arxiv_2610_29935.stopped_stochInt_opGamma2_sub_trunc_le` (eq. (5.6) `JJ2`).
* `Papers.arxiv_2610_29935.exists_stopped_stochInt_opGamma31`,
  `Papers.arxiv_2610_29935.exists_stopped_stochInt_opGamma32`,
  `Papers.arxiv_2610_29935.lemma_I3_opGamma31_sub`,
  `Papers.arxiv_2610_29935.lemma_I3_opGamma32_sub`,
  `Papers.arxiv_2610_29935.lemma_I3_opGamma31`,
  `Papers.arxiv_2610_29935.lemma_I3_opGamma32` (Lemma 4.9).

## Source correspondence

* Section 4.2, Section 5.1, and Section 5.2 of `SKdVNF_arXiv.tex`
  (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Stopped Maximal Inequalities (Lemmas 4.8–4.9), Tail (`JJ2`), and Increments -/

section MaximalInequalities

private lemma measurable_min_stop_se {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (ht : t ≤ T) {τ : Ω → ℝ≥0}
    (hτ : ∀ s ≤ T, MeasurableSet[ℱ s] {ω | τ ω ≤ s}) :
    @Measurable Ω ℝ≥0 (ℱ t) inferInstance (fun ω ↦ min t (τ ω)) := by
  refine measurable_of_Iic fun c ↦ ?_
  change MeasurableSet[ℱ t] {ω : Ω | min t (τ ω) ≤ c}
  by_cases htc : t ≤ c
  · have huniv : {ω : Ω | min t (τ ω) ≤ c} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (min_le_left t (τ ω)).trans htc
    rw [huniv]; exact MeasurableSet.univ
  · have hct : c < t := lt_of_not_ge htc
    have heq : {ω : Ω | min t (τ ω) ≤ c} = {ω : Ω | τ ω ≤ c} := by
      ext ω; simp only [Set.mem_ofPred, min_le_iff, htc, false_or]
    rw [heq]; exact ℱ.mono hct.le _ (hτ c (hct.le.trans ht))

/-- Stopped supremum norm $\|u(\omega)\|_{C_\tau H^s} = \sup_{t \in [0, \tau(\omega)]} \|u(t,
\omega)\|_{H^s}$. -/
def stoppedSupNorm {Ω : Type*} {s : ℝ} (u : ℝ≥0 → Ω → RealHSpaceZero s)
    (τ : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic (τ ω))

theorem stoppedSupNorm_nonneg {Ω : Type*} {s : ℝ} (u : ℝ≥0 → Ω → RealHSpaceZero s)
    (τ : Ω → ℝ≥0) (ω : Ω) : 0 ≤ stoppedSupNorm u τ ω := by
  unfold stoppedSupNorm
  refine Real.sSup_nonneg fun y hy ↦ ?_
  rcases hy with ⟨_, _, rfl⟩
  exact norm_nonneg _

theorem stoppedSupNorm_eq_sSup_min {Ω : Type*} {s : ℝ} {T : ℝ≥0}
    (u : ℝ≥0 → Ω → RealHSpaceZero s) {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T) (ω : Ω) :
    stoppedSupNorm u τ ω = sSup ((fun t : ℝ≥0 ↦ ‖u (min t (τ ω)) ω‖) '' Iic T) := by
  unfold stoppedSupNorm
  congr 1; ext y
  simp only [mem_image, mem_Iic]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht.trans (hτ_le ω), by rw [min_eq_left ht]⟩
  · rintro ⟨t, _, rfl⟩
    exact ⟨min t (τ ω), min_le_right t (τ ω), rfl⟩

theorem norm_le_stoppedSupNorm {Ω : Type*} {s : ℝ} {T : ℝ≥0}
    {u : ℝ≥0 → Ω → RealHSpaceZero s}
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T) {ω : Ω} {r : ℝ≥0} (hr : r ≤ τ ω) :
    ‖u r ω‖ ≤ stoppedSupNorm u τ ω := by
  unfold stoppedSupNorm
  have hcomp : IsCompact (Iic (τ ω)) := by rw [← Icc_bot]; exact isCompact_Icc
  have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖u t ω‖) '' Iic (τ ω)) :=
    (hcomp.image_of_continuousOn
      ((hcont ω).mono (Iic_subset_Iic.2 (hτ_le ω))).norm).bddAbove
  exact le_csSup hbdd ⟨r, hr, rfl⟩

theorem stoppedSupNorm_sub_le_add {Ω : Type*} {s : ℝ} {T : ℝ≥0}
    {u v : ℝ≥0 → Ω → RealHSpaceZero s}
    (hu : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hv : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T))
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T) (ω : Ω) :
    stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ≤
      stoppedSupNorm u τ ω + stoppedSupNorm v τ ω := by
  unfold stoppedSupNorm
  refine csSup_le ⟨‖u 0 ω - v 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ τ ω), rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  calc ‖u r ω - v r ω‖ ≤ ‖u r ω‖ + ‖v r ω‖ := norm_sub_le _ _
    _ ≤ stoppedSupNorm u τ ω + stoppedSupNorm v τ ω :=
        add_le_add (norm_le_stoppedSupNorm hu hτ_le hr) (norm_le_stoppedSupNorm hv hτ_le hr)

theorem measurable_stoppedSupNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] {s : ℝ} {T : ℝ≥0}
    {u : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r}) :
    Measurable (stoppedSupNorm u τ) := by
  have huR_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ zeroMeanInclusion s (u r ω)) :=
    (isStronglyProgressiveOn_of_adapted_continuous P hadapt hcont).comp_continuous
      (zeroMeanInclusion s).continuous
  have hadapt_min : ∀ t ≤ T, StronglyMeasurable[mΩ]
      (fun ω ↦ zeroMeanInclusion s (u (min t (τ ω)) ω)) := by
    intro t ht
    have hm_pair : @Measurable Ω (Iic t × Ω) (ℱ t)
        (Subtype.instMeasurableSpace.prod (ℱ t))
        (fun ω ↦ (⟨min t (τ ω), min_le_left t (τ ω)⟩, ω)) :=
      ((measurable_min_stop_se ht hτ_stop).subtype_mk).prodMk (@measurable_id Ω (ℱ t))
    exact ((huR_prog t ht).comp_measurable hm_pair).mono (ℱ.le t)
  have hcont_min : ∀ ω, ContinuousOn
      (fun t : ℝ≥0 ↦ zeroMeanInclusion s (u (min t (τ ω)) ω)) (Iic T) := fun ω ↦
    (zeroMeanInclusion s).continuous.comp_continuousOn
      ((hcont ω).comp (continuous_id.min continuous_const).continuousOn
        fun t _ ↦ (min_le_right t (τ ω)).trans (hτ_le ω))
  have hm := measurable_sSup_norm_image_Iic (T := T) hadapt_min hcont_min
  have heq : stoppedSupNorm u τ =
      fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖zeroMeanInclusion s (u (min t (τ ω)) ω)‖) '' Iic T) := by
    funext ω
    rw [stoppedSupNorm_eq_sSup_min u hτ_le ω]
    rfl
  rwa [heq]

private lemma aestronglyMeasurable_eval_of_prog_se {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Iic T × Ω) inferInstance
      (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      measurable_const
  refine ((hf T le_rfl).comp_measurable hφ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  dsimp only [Function.comp_apply, φ]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

/-- Generic stopped-integrand existence and Doob $L^2$ maximal bound. -/
theorem exists_and_sq_sSup_le_of_stopped_hs_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {s : ℝ} {T : ℝ≥0}
    {G : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] RealHSpaceZero s)}
    (hG_prog : IsStronglyProgressiveOn ℱ T G)
    (hG_hs : ∀ r ≤ T, ∀ ω, (G r ω).IsHilbertSchmidt)
    {τ : Ω → ℝ≥0} (_hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
    {B : Ω → ℝ} (hB_nn : ∀ ω, 0 ≤ B ω) (hB_meas : Measurable B)
    (hB_sq_int : Integrable (fun ω ↦ B ω ^ 2) P)
    (hG_bd : ∀ ω, ∀ r ≤ τ ω, (G r ω).hilbertSchmidtNorm ≤ B ω) :
    (∃ I : ℝ≥0 → Ω → RealHSpaceZero s,
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then G r ω else 0) I) ∧
      ∀ I : ℝ≥0 → Ω → RealHSpaceZero s,
        IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun r ω ↦ if r ≤ τ ω then G r ω else 0) I →
        Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ^ 2) P ∧
          ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ^ 2 ∂P ≤
            4 * (T : ℝ) * ∫ ω, B ω ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Gτ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] RealHSpaceZero s) :=
    fun r ω ↦ if r ≤ τ ω then G r ω else 0
  have hGτ_prog : IsStronglyProgressiveOn ℱ T Gτ :=
    isStronglyProgressiveOn_indicator_le_stop hG_prog hτ_stop
  have hGτ_hs : ∀ r ≤ T, ∀ ω, (Gτ r ω).IsHilbertSchmidt := fun r hr ω ↦ by
    by_cases h : r ≤ τ ω
    · simp only [Gτ, h, ↓reduceIte]; exact hG_hs r hr ω
    · simp only [Gτ, h, ↓reduceIte]; exact ContinuousLinearMap.isHilbertSchmidt_zero
  have hGτ_le : ∀ r ≤ T, ∀ ω, (Gτ r ω).hilbertSchmidtNorm ^ 2 ≤ B ω ^ 2 := fun r _ ω ↦ by
    by_cases h : r ≤ τ ω
    · simp only [Gτ, h, ↓reduceIte]
      exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (hG_bd ω r h) 2
    · simp only [Gτ, h, ↓reduceIte, ContinuousLinearMap.hilbertSchmidtNorm_zero,
        zero_pow two_ne_zero]
      exact sq_nonneg (B ω)
  have hsq_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq realFourierBasis hGτ_prog hGτ_hs
  have h_on : ∀ ω,
      IntegrableOn (fun r : ℝ ↦ (Gτ r.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) := by
    intro ω
    refine (integrableOn_const (C := B ω ^ 2) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
      (aestronglyMeasurable_eval_of_prog_se hsq_prog ω)
      (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hGτ_le r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2) ω
  have hint_le : ∀ ω,
      ∫ r in Icc (0 : ℝ) T, (Gτ r.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        (T : ℝ) * B ω ^ 2 := by
    intro ω
    calc ∫ r in Icc (0 : ℝ) T, (Gτ r.toNNReal ω).hilbertSchmidtNorm ^ 2
        ≤ ∫ _ in Icc (0 : ℝ) T, B ω ^ 2 :=
          setIntegral_mono_on (h_on ω)
            (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
            fun r hr ↦ hGτ_le r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2) ω
      _ = (T : ℝ) * B ω ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (NNReal.coe_nonneg T)]
          ring
  have h_int : Integrable
      (fun ω ↦ ∫ r in Icc (0 : ℝ) T, (Gτ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ ∫ r in Icc (0 : ℝ) T, (Gτ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      (hsq_prog.stronglyMeasurable_indicator_Icc.integral_prod_left'
        (μ := volume.restrict (Icc (0 : ℝ) T))).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
          dsimp only; rw [Set.indicator_of_mem hr])
    refine (hB_sq_int.const_mul (T : ℝ)).mono' hsm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact hint_le ω
  have hex : ∃ I, IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T Gτ I := by
    obtain ⟨I, hI, _, _, _⟩ :=
      hβ.exists_isCylindricalHSWienerIntegral realFourierBasis T hGτ_prog hGτ_hs
        (Eventually.of_forall h_on) h_int
    exact ⟨I, hI⟩
  refine ⟨hex, fun I hI ↦ ⟨hI.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq, ?_⟩⟩
  have hdoob := hI.integral_sq_sSup_norm_le hβ
  have hmono : ∫ ω, (∫ r in Icc (0 : ℝ) T, (Gτ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤
      (T : ℝ) * ∫ ω, B ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_mono h_int (hB_sq_int.const_mul (T : ℝ)) hint_le
  have _ := hB_nn; have _ := hB_meas
  linarith

/-- **Subinterval $[t_1, t_2]$ increment Doob $L^2$ bound** (supporting Lemma 5.4 `\label{R5}`):
for any cylindrical Wiener integral `I` on `[0, T]` and `t₁ ≤ t₂ ≤ T`, if
`(G r ω).hilbertSchmidtNorm ≤ B ω` on `[t₁, t₂]`, then
`E[sup_{t ∈ [t₁, t₂]} ‖I t - I t₁‖ ^ 2] ≤ 4 * (t₂ - t₁) * E[B ^ 2]`. -/
theorem integral_sq_sSup_Icc_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {s : ℝ} {T t₁ t₂ : ℝ≥0}
    (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    {G : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] RealHSpaceZero s)}
    {I : ℝ≥0 → Ω → RealHSpaceZero s}
    (hI : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T G I)
    {B : Ω → ℝ} (hB_sq_int : Integrable (fun ω ↦ B ω ^ 2) P)
    (hG_bd : ∀ ω, ∀ r ∈ Icc t₁ t₂, (G r ω).hilbertSchmidtNorm ≤ B ω) :
    ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω - I t₁ ω‖) '' Icc t₁ t₂) ^ 2 ∂P ≤
      4 * ((t₂ : ℝ) - (t₁ : ℝ)) * ∫ ω, B ω ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hI_inc := hI.indicator_Ioc_comp_left hβ ht₁₂ ht₂T
    (L := fun _ ↦ ContinuousLinearMap.id ℝ (RealHSpaceZero s))
    stronglyMeasurable_const zero_le_one
    (fun _ ↦ ContinuousLinearMap.norm_id_le)
  have hdoob := hI_inc.integral_sq_sSup_norm_le hβ
  have hsup_le : ∀ ω,
      sSup ((fun t : ℝ≥0 ↦ ‖I t ω - I t₁ ω‖) '' Icc t₁ t₂) ^ 2 ≤
        sSup ((fun t : ℝ≥0 ↦ ‖(ContinuousLinearMap.id ℝ (RealHSpaceZero s))
          (I (min (max t t₁) t₂) ω - I t₁ ω)‖) '' Iic T) ^ 2 := by
    intro ω
    have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖I t ω - I t₁ ω‖) '' Icc t₁ t₂) := by
      refine Real.sSup_nonneg fun y hy ↦ ?_
      rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    refine pow_le_pow_left₀ hnn ?_ 2
    have hcomp : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖(ContinuousLinearMap.id ℝ (RealHSpaceZero s))
        (I (min (max t t₁) t₂) ω - I t₁ ω)‖) '' Iic T) :=
      (hcomp.image_of_continuousOn
        (hI_inc.hasContinuousSupMoment.continuousOn_path ω).norm).bddAbove
    refine csSup_le ⟨‖I t₁ ω - I t₁ ω‖, t₁, ⟨le_rfl, ht₁₂⟩, rfl⟩ ?_
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hm : min (max t t₁) t₂ = t := by rw [max_eq_left ht1, min_eq_left ht2]
    exact le_csSup hbdd ⟨t, ht2.trans ht₂T, by simp [hm]⟩
  have h_lhs_le :
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω - I t₁ ω‖) '' Icc t₁ t₂) ^ 2 ∂P ≤
        ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖(ContinuousLinearMap.id ℝ (RealHSpaceZero s))
          (I (min (max t t₁) t₂) ω - I t₁ ω)‖) '' Iic T) ^ 2 ∂P := by
    by_cases hint : Integrable
        (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I t ω - I t₁ ω‖) '' Icc t₁ t₂) ^ 2) P
    · exact integral_mono hint
        hI_inc.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq hsup_le
    · rw [integral_undef hint]
      exact integral_nonneg fun _ ↦ sq_nonneg _
  have h_rhs_le :
      ∫ ω, (∫ r in Icc (0 : ℝ) T,
        (if r.toNNReal ∈ Ioc t₁ t₂ then
          (ContinuousLinearMap.id ℝ (RealHSpaceZero s)).comp (G r.toNNReal ω)
          else 0).hilbertSchmidtNorm ^ 2) ∂P ≤
        ((t₂ : ℝ) - (t₁ : ℝ)) * ∫ ω, B ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae hI_inc.integrable_integral_hilbertSchmidtNorm_sq
      (hB_sq_int.const_mul ((t₂ : ℝ) - (t₁ : ℝ))) ?_
    filter_upwards [hI_inc.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    let f : ℝ → ℝ := fun r ↦
      (if r.toNNReal ∈ Ioc t₁ t₂ then
        (ContinuousLinearMap.id ℝ (RealHSpaceZero s)).comp (G r.toNNReal ω)
        else 0).hilbertSchmidtNorm ^ 2
    have hsub : Ioc (t₁ : ℝ) (t₂ : ℝ) ⊆ Icc (0 : ℝ) T := fun r hr ↦
      ⟨(NNReal.coe_nonneg t₁).trans hr.1.le, hr.2.trans (NNReal.coe_le_coe.2 ht₂T)⟩
    have heq_ind : ∀ r ∈ Icc (0 : ℝ) T, f r = (Ioc (t₁ : ℝ) (t₂ : ℝ)).indicator
        (fun u ↦ (G u.toNNReal ω).hilbertSchmidtNorm ^ 2) r := by
      intro r _
      have hiff : r.toNNReal ∈ Ioc t₁ t₂ ↔ r ∈ Ioc (t₁ : ℝ) (t₂ : ℝ) := by
        simp only [mem_Ioc, Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]
      by_cases hm : r ∈ Ioc (t₁ : ℝ) (t₂ : ℝ)
      · have hm' : r.toNNReal ∈ Ioc t₁ t₂ := hiff.2 hm
        dsimp only [f]
        simp only [hm', ↓reduceIte, ContinuousLinearMap.id_comp]
        rw [Set.indicator_of_mem hm]
      · have hm' : r.toNNReal ∉ Ioc t₁ t₂ := fun h ↦ hm (hiff.1 h)
        dsimp only [f]
        simp only [hm', ↓reduceIte, ContinuousLinearMap.hilbertSchmidtNorm_zero,
          zero_pow two_ne_zero]
        rw [Set.indicator_of_notMem hm]
    have hint_eq : ∫ r in Icc (0 : ℝ) T, f r =
        ∫ r in Ioc (t₁ : ℝ) (t₂ : ℝ), (G r.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_Icc heq_ind,
        setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub]
    have hf_ioc : IntegrableOn (fun u : ℝ ↦ (G u.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Ioc (t₁ : ℝ) (t₂ : ℝ)) := by
      refine (hω.mono_set hsub).congr_fun ?_ measurableSet_Ioc
      intro r hr
      have hm' : r.toNNReal ∈ Ioc t₁ t₂ :=
        ⟨Real.lt_toNNReal_iff_coe_lt.2 hr.1, Real.toNNReal_le_iff_le_coe.2 hr.2⟩
      dsimp only [f]
      simp only [hm', ↓reduceIte, ContinuousLinearMap.id_comp]
    rw [hint_eq]
    calc ∫ r in Ioc (t₁ : ℝ) (t₂ : ℝ), (G r.toNNReal ω).hilbertSchmidtNorm ^ 2
        ≤ ∫ _ in Ioc (t₁ : ℝ) (t₂ : ℝ), B ω ^ 2 :=
          setIntegral_mono_on hf_ioc
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun r hr ↦ pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
              (hG_bd ω r.toNNReal
                ⟨(Real.lt_toNNReal_iff_coe_lt.2 hr.1).le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩) 2
      _ = ((t₂ : ℝ) - (t₁ : ℝ)) * B ω ^ 2 := by
          rw [setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le (NNReal.coe_le_coe.2 ht₁₂)]
  linarith

/-- Existence of the stopped $\mathcal{I}^{(2)}(u, \Phi)(t \wedge \tau)$ cylindrical Wiener integral
and **Lemma 4.8 (`LEM:R2`)** in full generality: holds for ANY adapted continuous process `u` on
`[0, T]` and ANY stopping time `τ ≤ T` satisfying $\mathbb{E}[\|u\|_{C_\tau H^s}^2] < \infty$. -/
theorem exists_stopped_stochInt_opGamma2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {s : ℝ} (K : ℝ) (M : Option ℕ) {T : ℝ≥0}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
    {u : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hu_int : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 2) P) :
    (∃ I : ℝ≥0 → Ω → RealHSpaceZero s,
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (u r ω) Φ else 0) I) ∧
      ∀ I : ℝ≥0 → Ω → RealHSpaceZero s,
        IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (u r ω) Φ else 0) I →
        Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ^ 2) P ∧
          ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ^ 2 ∂P ≤
            (4 * constGamma2 ^ 2) * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
              ∫ ω, stoppedSupNorm u τ ω ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let CΦ : ℝ := constGamma2 * Φ.hilbertSchmidtNorm
  have hCΦ_nn : 0 ≤ CΦ :=
    mul_nonneg constGamma2_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  have hm_sup := measurable_stoppedSupNorm P hadapt hcont hτ_le hτ_stop
  have hB_int : Integrable (fun ω ↦ (CΦ * stoppedSupNorm u τ ω) ^ 2) P := by
    have heq : (fun ω ↦ (CΦ * stoppedSupNorm u τ ω) ^ 2) =
        fun ω ↦ CΦ ^ 2 * stoppedSupNorm u τ ω ^ 2 := funext fun ω ↦ by ring
    rw [heq]; exact hu_int.const_mul (CΦ ^ 2)
  obtain ⟨hex, hbd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
    (isStronglyProgressiveOn_opGamma2 P K M hΦ hadapt hcont)
    (fun r _ ω ↦ isHilbertSchmidt_opGamma2 K M (r : ℝ) (u r ω) hΦ)
    hτ_le hτ_stop
    (fun ω ↦ mul_nonneg hCΦ_nn (stoppedSupNorm_nonneg u τ ω))
    (hm_sup.const_mul CΦ)
    hB_int
    (fun ω r hr ↦ (hilbertSchmidtNorm_opGamma2_le K M (r : ℝ) (u r ω) hΦ).trans
      (mul_le_mul_of_nonneg_left (norm_le_stoppedSupNorm hcont hτ_le hr) hCΦ_nn))
  refine ⟨hex, fun I hI ↦ ⟨(hbd I hI).1, (hbd I hI).2.trans_eq ?_⟩⟩
  have heq : (∫ ω, (CΦ * stoppedSupNorm u τ ω) ^ 2 ∂P) =
      CΦ ^ 2 * ∫ ω, stoppedSupNorm u τ ω ^ 2 ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [heq]; dsimp only [CΦ]; ring

/-- Difference bound for $\mathcal{I}^{(2)}(u, \Phi) - \mathcal{I}^{(2)}(v, \Phi)$ by linearity. -/
theorem lemma_R2_opGamma2_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {s : ℝ} (K : ℝ) (M : Option ℕ) {T : ℝ≥0}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
    {u v : ℝ≥0 → Ω → RealHSpaceZero s}
    (hu_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hu_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hv_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (v t))
    (hv_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T))
    (hd_int : Integrable (fun ω ↦ stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2) P)
    {Iu Iv : ℝ≥0 → Ω → RealHSpaceZero s}
    (hIu : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (u r ω) Φ else 0) Iu)
    (hIv : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (v r ω) Φ else 0) Iv) :
    ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Iu t ω - Iv t ω‖) '' Iic T) ^ 2 ∂P ≤
      (4 * constGamma2 ^ 2) * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
        ∫ ω, stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2 ∂P := by
  have hsub : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (u r ω - v r ω) Φ else 0)
      (fun t ω ↦ Iu t ω - Iv t ω) := by
    refine (hIu.wSub hβ hIv).congr_integrand fun r _ ω ↦ ?_
    by_cases h : r ≤ τ ω
    · simp only [h, ↓reduceIte, opGamma2_sub_u]
    · simp [h]
  exact ((exists_stopped_stochInt_opGamma2 hβ K M hΦ hτ_le hτ_stop
    (fun t ht ↦ (hu_a t ht).sub (hv_a t ht))
    (fun ω ↦ (hu_c ω).sub (hv_c ω)) hd_int).2 _ hsub).2

/-- **Lemma 4.8 (`LEM:R2`)**: Headline existential-constant statement of eq. (4.34).
-/
theorem lemma_R2_opGamma2 :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
      (_hβ : IsNormalCylindricalBrownian ℱ β P) {s K : ℝ} (_hs : 0 ≤ s) (_hK : 0 ≤ K)
      (M : Option ℕ) {T : ℝ≥0}
      {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (_hΦ : Φ.IsHilbertSchmidt)
      {τ : Ω → ℝ≥0} (_hτ_le : ∀ ω, τ ω ≤ T)
      (_hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
      {u : ℝ≥0 → Ω → RealHSpaceZero s}
      (_hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
      (_hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
      (_hu_int : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 2) P)
      {I : ℝ≥0 → Ω → RealHSpaceZero s}
      (_hI : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (u r ω) Φ else 0) I),
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ^ 2 ∂P ≤
        C * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 * ∫ ω, stoppedSupNorm u τ ω ^ 2 ∂P := by
  refine ⟨4 * constGamma2 ^ 2, mul_pos (by norm_num) (pow_pos constGamma2_pos 2), ?_⟩
  intro Ω mΩ ℱ P β hβ s K _hs _hK M T Φ hΦ τ hτ_le hτ_stop u hadapt hcont hu_int I hI
  exact ((exists_stopped_stochInt_opGamma2 hβ K M hΦ hτ_le hτ_stop hadapt hcont hu_int).2 I hI).2

/-- Stopped existence and high-frequency tail estimate eq. (5.6) for
$\Gamma^{(2)} - \Gamma^{(2)}_N$. -/
theorem stopped_stochInt_opGamma2_sub_trunc_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (N : ℕ) (K : ℝ) (M : Option ℕ) {T : ℝ≥0}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ : Φ.IsHilbertSchmidt)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hu_int : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 2) P) :
    (∃ IN : ℝ≥0 → Ω → RealHSpaceZero 0,
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then opGamma2Trunc N K M (r : ℝ) (u r ω) Φ else 0) IN) ∧
      ∀ {I IN : ℝ≥0 → Ω → RealHSpaceZero 0},
        IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (u r ω) Φ else 0) I →
        IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun r ω ↦ if r ≤ τ ω then opGamma2Trunc N K M (r : ℝ) (u r ω) Φ else 0) IN →
        ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω - IN t ω‖) '' Iic T) ^ 2 ∂P ≤
          (4 * constGamma2Tail ^ 2) * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (T : ℝ) *
            Φ.hilbertSchmidtNorm ^ 2 * ∫ ω, stoppedSupNorm u τ ω ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hm_sup := measurable_stoppedSupNorm P hadapt hcont hτ_le hτ_stop
  set CN : ℝ := (constGamma2 + constGamma2Tail) * Φ.hilbertSchmidtNorm
  have hCN_nn : 0 ≤ CN := mul_nonneg (add_nonneg constGamma2_pos.le constGamma2Tail_pos.le)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  have hBN_int : Integrable (fun ω ↦ (CN * stoppedSupNorm u τ ω) ^ 2) P := by
    have heq : (fun ω ↦ (CN * stoppedSupNorm u τ ω) ^ 2) =
        fun ω ↦ CN ^ 2 * stoppedSupNorm u τ ω ^ 2 := funext fun ω ↦ by ring
    rw [heq]; exact hu_int.const_mul (CN ^ 2)
  obtain ⟨hexN, _⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
    (isStronglyProgressiveOn_opGamma2Trunc P N K M hΦ hadapt hcont)
    (fun r _ ω ↦ isHilbertSchmidt_opGamma2Trunc N K M (r : ℝ) (u r ω) hΦ)
    hτ_le hτ_stop
    (fun ω ↦ mul_nonneg hCN_nn (stoppedSupNorm_nonneg u τ ω))
    (hm_sup.const_mul CN) hBN_int
    (fun ω r hr ↦ by
      have h1 := hilbertSchmidtNorm_comp_left_le hΦ (opGamma2TruncLeft N K M (r : ℝ) (u r ω))
      have h2 := mul_le_mul_of_nonneg_right (norm_opGamma2TruncLeft_le N K M (r : ℝ) (u r ω))
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
      exact (h1.trans (h2.trans_eq (by dsimp only [CN]; ring))).trans
        (mul_le_mul_of_nonneg_left (norm_le_stoppedSupNorm hcont hτ_le hr) hCN_nn))
  set CT : ℝ := constGamma2Tail * ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * Φ.hilbertSchmidtNorm
  have hCT_nn : 0 ≤ CT := mul_nonneg
    (mul_nonneg constGamma2Tail_pos.le (Real.rpow_nonneg (by positivity) _))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  have hBT_int : Integrable (fun ω ↦ (CT * stoppedSupNorm u τ ω) ^ 2) P := by
    have heq : (fun ω ↦ (CT * stoppedSupNorm u τ ω) ^ 2) =
        fun ω ↦ CT ^ 2 * stoppedSupNorm u τ ω ^ 2 := funext fun ω ↦ by ring
    rw [heq]; exact hu_int.const_mul (CT ^ 2)
  obtain ⟨_, hdiff_bd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
    ((isStronglyProgressiveOn_opGamma2 P K M hΦ hadapt hcont).sub
      (isStronglyProgressiveOn_opGamma2Trunc P N K M hΦ hadapt hcont))
    (fun r _ ω ↦ (isHilbertSchmidt_opGamma2 K M (r : ℝ) (u r ω) hΦ).sub
      (isHilbertSchmidt_opGamma2Trunc N K M (r : ℝ) (u r ω) hΦ))
    hτ_le hτ_stop
    (fun ω ↦ mul_nonneg hCT_nn (stoppedSupNorm_nonneg u τ ω))
    (hm_sup.const_mul CT) hBT_int
    (fun ω r hr ↦ (hilbertSchmidtNorm_opGamma2_sub_trunc_le N K M (r : ℝ) (u r ω) hΦ).trans
      (mul_le_mul_of_nonneg_left (norm_le_stoppedSupNorm hcont hτ_le hr) hCT_nn))
  refine ⟨hexN, fun {I IN} hI hIN ↦ ?_⟩
  have hsub : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then
        opGamma2 K M (r : ℝ) (u r ω) Φ - opGamma2Trunc N K M (r : ℝ) (u r ω) Φ else 0)
      (fun t ω ↦ I t ω - IN t ω) := by
    refine (hI.wSub hβ hIN).congr_integrand fun r _ ω ↦ ?_
    by_cases h : r ≤ τ ω <;> simp [h]
  refine ((hdiff_bd _ hsub).2).trans_eq ?_
  have heq : (∫ ω, (CT * stoppedSupNorm u τ ω) ^ 2 ∂P) =
      CT ^ 2 * ∫ ω, stoppedSupNorm u τ ω ^ 2 ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  have hpow : (((N : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ^ 2 = ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    norm_num
  rw [heq]; dsimp only [CT]
  rw [mul_pow, mul_pow, hpow]; ring

/-- Existence of the stopped $\mathcal{I}^{(3), 1}(u, \Phi)(t \wedge \tau)$ cylindrical Wiener
integral and **Lemma 4.9 (`LEM:I3`, eq. (4.39) `\label{SS5}`)** for $k = 1$. -/
theorem exists_stopped_stochInt_opGamma31 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {s : ℝ} (K : ℝ) (M : Option ℕ) {T : ℝ≥0}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
    {u : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hu_int4 : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 4) P) :
    (∃ I : ℝ≥0 → Ω → RealHSpaceZero s,
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then opGamma31 K M (r : ℝ) (u r ω) (u r ω) Φ else 0) I) ∧
      ∀ I : ℝ≥0 → Ω → RealHSpaceZero s,
        IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun r ω ↦ if r ≤ τ ω then opGamma31 K M (r : ℝ) (u r ω) (u r ω) Φ else 0) I →
        Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ^ 2) P ∧
          ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ^ 2 ∂P ≤
            (4 * constGamma31 ^ 2) * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
              ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let CΦ : ℝ := constGamma31 * Φ.hilbertSchmidtNorm
  have hCΦ_nn : 0 ≤ CΦ :=
    mul_nonneg constGamma31_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  have hm_sup := measurable_stoppedSupNorm P hadapt hcont hτ_le hτ_stop
  have hB_int : Integrable (fun ω ↦ (CΦ * stoppedSupNorm u τ ω ^ 2) ^ 2) P := by
    have heq : (fun ω ↦ (CΦ * stoppedSupNorm u τ ω ^ 2) ^ 2) =
        fun ω ↦ CΦ ^ 2 * stoppedSupNorm u τ ω ^ 4 := funext fun ω ↦ by ring
    rw [heq]; exact hu_int4.const_mul (CΦ ^ 2)
  obtain ⟨hex, hbd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
    (isStronglyProgressiveOn_opGamma31_diag P K M hΦ hadapt hcont)
    (fun r _ ω ↦ isHilbertSchmidt_opGamma31 K M (r : ℝ) (u r ω) (u r ω) hΦ)
    hτ_le hτ_stop
    (fun ω ↦ mul_nonneg hCΦ_nn (sq_nonneg _))
    ((hm_sup.pow_const 2).const_mul CΦ)
    hB_int
    (fun ω r hr ↦ by
      have h1 := hilbertSchmidtNorm_opGamma31_le K M (r : ℝ) (u r ω) (u r ω) hΦ
      have hle := norm_le_stoppedSupNorm hcont hτ_le hr
      have hsq : ‖u r ω‖ * ‖u r ω‖ ≤ stoppedSupNorm u τ ω ^ 2 := by
        simpa [sq] using mul_le_mul hle hle (norm_nonneg _) (stoppedSupNorm_nonneg u τ ω)
      exact (h1.trans_eq (by dsimp only [CΦ]; ring)).trans (mul_le_mul_of_nonneg_left hsq hCΦ_nn))
  refine ⟨hex, fun I hI ↦ ⟨(hbd I hI).1, (hbd I hI).2.trans_eq ?_⟩⟩
  have heq : (∫ ω, (CΦ * stoppedSupNorm u τ ω ^ 2) ^ 2 ∂P) =
      CΦ ^ 2 * ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [heq]; dsimp only [CΦ]; ring

/-- Existence of the stopped $\mathcal{I}^{(3), 2}(u, \Phi)(t \wedge \tau)$ cylindrical Wiener
integral and **Lemma 4.9 (`LEM:I3`, eq. (4.39) `\label{SS5}`)** for $k = 2$. -/
theorem exists_stopped_stochInt_opGamma32 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {s : ℝ} (K : ℝ) (M : Option ℕ) {T : ℝ≥0}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
    {u : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hu_int4 : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 4) P) :
    (∃ I : ℝ≥0 → Ω → RealHSpaceZero s,
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then opGamma32 K M (r : ℝ) (u r ω) (u r ω) Φ else 0) I) ∧
      ∀ I : ℝ≥0 → Ω → RealHSpaceZero s,
        IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun r ω ↦ if r ≤ τ ω then opGamma32 K M (r : ℝ) (u r ω) (u r ω) Φ else 0) I →
        Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ^ 2) P ∧
          ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ^ 2 ∂P ≤
            (4 * constGamma32 ^ 2) * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
              ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let CΦ : ℝ := constGamma32 * Φ.hilbertSchmidtNorm
  have hCΦ_nn : 0 ≤ CΦ :=
    mul_nonneg constGamma32_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  have hm_sup := measurable_stoppedSupNorm P hadapt hcont hτ_le hτ_stop
  have hB_int : Integrable (fun ω ↦ (CΦ * stoppedSupNorm u τ ω ^ 2) ^ 2) P := by
    have heq : (fun ω ↦ (CΦ * stoppedSupNorm u τ ω ^ 2) ^ 2) =
        fun ω ↦ CΦ ^ 2 * stoppedSupNorm u τ ω ^ 4 := funext fun ω ↦ by ring
    rw [heq]; exact hu_int4.const_mul (CΦ ^ 2)
  obtain ⟨hex, hbd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
    (isStronglyProgressiveOn_opGamma32_diag P K M hΦ hadapt hcont)
    (fun r _ ω ↦ isHilbertSchmidt_opGamma32 K M (r : ℝ) (u r ω) (u r ω) hΦ)
    hτ_le hτ_stop
    (fun ω ↦ mul_nonneg hCΦ_nn (sq_nonneg _))
    ((hm_sup.pow_const 2).const_mul CΦ)
    hB_int
    (fun ω r hr ↦ by
      have h1 := hilbertSchmidtNorm_opGamma32_le K M (r : ℝ) (u r ω) (u r ω) hΦ
      have hle := norm_le_stoppedSupNorm hcont hτ_le hr
      have hsq : ‖u r ω‖ * ‖u r ω‖ ≤ stoppedSupNorm u τ ω ^ 2 := by
        simpa [sq] using mul_le_mul hle hle (norm_nonneg _) (stoppedSupNorm_nonneg u τ ω)
      exact (h1.trans_eq (by dsimp only [CΦ]; ring)).trans (mul_le_mul_of_nonneg_left hsq hCΦ_nn))
  refine ⟨hex, fun I hI ↦ ⟨(hbd I hI).1, (hbd I hI).2.trans_eq ?_⟩⟩
  have heq : (∫ ω, (CΦ * stoppedSupNorm u τ ω ^ 2) ^ 2 ∂P) =
      CΦ ^ 2 * ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [heq]; dsimp only [CΦ]; ring

private lemma integrable_sum_sq_mul_diff_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] {s : ℝ} {T : ℝ≥0}
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
    {u v : ℝ≥0 → Ω → RealHSpaceZero s}
    (hu_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hu_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hu_int4 : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 4) P)
    (hv_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (v t))
    (hv_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T))
    (hv_int4 : Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 4) P) :
    Integrable (fun ω ↦ (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
      stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2) P := by
  have hm_u := measurable_stoppedSupNorm P hu_a hu_c hτ_le hτ_stop
  have hm_v := measurable_stoppedSupNorm P hv_a hv_c hτ_le hτ_stop
  have hm_d := measurable_stoppedSupNorm P
    (fun t ht ↦ (hu_a t ht).sub (hv_a t ht))
    (fun ω ↦ (hu_c ω).sub (hv_c ω)) hτ_le hτ_stop
  have hm_prod : Measurable (fun ω ↦ (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
      stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2) :=
    ((hm_u.pow_const 2).add (hm_v.pow_const 2)).mul (hm_d.pow_const 2)
  refine ((hu_int4.const_mul 4).add (hv_int4.const_mul 4)).mono'
    hm_prod.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  set U := stoppedSupNorm u τ ω
  set V := stoppedSupNorm v τ ω
  set W := stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω
  have hW_nn : 0 ≤ W := stoppedSupNorm_nonneg _ τ ω
  have hW_le : W ≤ U + V := stoppedSupNorm_sub_le_add hu_c hv_c hτ_le ω
  rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg U) (sq_nonneg V)) (sq_nonneg W))]
  have hW2 : W ^ 2 ≤ 2 * (U ^ 2 + V ^ 2) := by
    have h1 : W ^ 2 ≤ (U + V) ^ 2 := pow_le_pow_left₀ hW_nn hW_le 2
    nlinarith [sq_nonneg (U - V)]
  have hmul : (U ^ 2 + V ^ 2) * W ^ 2 ≤ 2 * (U ^ 2 + V ^ 2) ^ 2 :=
    (mul_le_mul_of_nonneg_left hW2 (add_nonneg (sq_nonneg U) (sq_nonneg V))).trans_eq (by ring)
  have hsum4 : 2 * (U ^ 2 + V ^ 2) ^ 2 ≤ 4 * U ^ 4 + 4 * V ^ 4 := by
    nlinarith [sq_nonneg (U ^ 2 - V ^ 2)]
  exact hmul.trans hsum4

/-- **Lemma 4.9 (`LEM:I3`, difference bound eq. (4.41) `\label{SS6}`)** for $k = 1$ in full
generality ($\mathbb{E}[\|u\|_{C_\tau H^s}^4], \mathbb{E}[\|v\|_{C_\tau H^s}^4] < \infty$). -/
theorem lemma_I3_opGamma31_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {s : ℝ} (K : ℝ) (M : Option ℕ) {T : ℝ≥0}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
    {u v : ℝ≥0 → Ω → RealHSpaceZero s}
    (hu_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hu_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hu_int4 : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 4) P)
    (hv_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (v t))
    (hv_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T))
    (hv_int4 : Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 4) P)
    {Iu Iv : ℝ≥0 → Ω → RealHSpaceZero s}
    (hIu : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma31 K M (r : ℝ) (u r ω) (u r ω) Φ else 0) Iu)
    (hIv : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma31 K M (r : ℝ) (v r ω) (v r ω) Φ else 0) Iv) :
    Integrable (fun ω ↦ (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2) P ∧
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Iu t ω - Iv t ω‖) '' Iic T) ^ 2 ∂P ≤
        (8 * constGamma31 ^ 2) * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
          ∫ ω, (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
            stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hint_rhs := integrable_sum_sq_mul_diff_sq P hτ_le hτ_stop hu_a hu_c hu_int4
    hv_a hv_c hv_int4
  have hm_u := measurable_stoppedSupNorm P hu_a hu_c hτ_le hτ_stop
  have hm_v := measurable_stoppedSupNorm P hv_a hv_c hτ_le hτ_stop
  have hm_d := measurable_stoppedSupNorm P
    (fun t ht ↦ (hu_a t ht).sub (hv_a t ht)) (fun ω ↦ (hu_c ω).sub (hv_c ω)) hτ_le hτ_stop
  let CΦ : ℝ := constGamma31 * Φ.hilbertSchmidtNorm
  have hCΦ_nn : 0 ≤ CΦ :=
    mul_nonneg constGamma31_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  let B : Ω → ℝ := fun ω ↦ CΦ * (stoppedSupNorm u τ ω + stoppedSupNorm v τ ω) *
    stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω
  have hB_meas : Measurable B := ((hm_u.add hm_v).const_mul CΦ).mul hm_d
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦ mul_nonneg
    (mul_nonneg hCΦ_nn (add_nonneg (stoppedSupNorm_nonneg u τ ω) (stoppedSupNorm_nonneg v τ ω)))
    (stoppedSupNorm_nonneg _ τ ω)
  have hB_le : ∀ ω, B ω ^ 2 ≤ 2 * CΦ ^ 2 *
      ((stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2) := fun ω ↦ by
    dsimp only [B]
    have h2 : (stoppedSupNorm u τ ω + stoppedSupNorm v τ ω) ^ 2 ≤
        2 * (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) := by
      nlinarith [sq_nonneg (stoppedSupNorm u τ ω - stoppedSupNorm v τ ω)]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg CΦ))
      (sq_nonneg (stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω))
    linarith [show (CΦ * (stoppedSupNorm u τ ω + stoppedSupNorm v τ ω) *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω) ^ 2 =
      CΦ ^ 2 * (stoppedSupNorm u τ ω + stoppedSupNorm v τ ω) ^ 2 *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2 by ring]
  have hB_sq_int : Integrable (fun ω ↦ B ω ^ 2) P :=
    (hint_rhs.const_mul (2 * CΦ ^ 2)).mono' (hB_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg (B ω))]; exact hB_le ω)
  obtain ⟨_, hdiff_bd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
    ((isStronglyProgressiveOn_opGamma31_diag P K M hΦ hu_a hu_c).sub
      (isStronglyProgressiveOn_opGamma31_diag P K M hΦ hv_a hv_c))
    (fun r _ ω ↦ (isHilbertSchmidt_opGamma31 K M (r : ℝ) (u r ω) (u r ω) hΦ).sub
      (isHilbertSchmidt_opGamma31 K M (r : ℝ) (v r ω) (v r ω) hΦ))
    hτ_le hτ_stop hB_nn hB_meas hB_sq_int
    (fun ω r hr ↦ by
      have h1 := hilbertSchmidtNorm_opGamma31_diag_sub_le K M (r : ℝ) (u r ω) (v r ω) hΦ
      have hsum : ‖u r ω‖ + ‖v r ω‖ ≤ stoppedSupNorm u τ ω + stoppedSupNorm v τ ω :=
        add_le_add (norm_le_stoppedSupNorm hu_c hτ_le hr) (norm_le_stoppedSupNorm hv_c hτ_le hr)
      have hd : ‖u r ω - v r ω‖ ≤ stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω :=
        norm_le_stoppedSupNorm (fun ω' ↦ (hu_c ω').sub (hv_c ω')) hτ_le hr
      refine h1.trans ?_
      dsimp only [B, CΦ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsum hCΦ_nn) hd (norm_nonneg _)
        (mul_nonneg hCΦ_nn (add_nonneg (stoppedSupNorm_nonneg _ _ _)
          (stoppedSupNorm_nonneg _ _ _))))
  have hsub : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then
        opGamma31 K M (r : ℝ) (u r ω) (u r ω) Φ -
          opGamma31 K M (r : ℝ) (v r ω) (v r ω) Φ else 0)
      (fun t ω ↦ Iu t ω - Iv t ω) := by
    refine (hIu.wSub hβ hIv).congr_integrand fun r _ ω ↦ ?_
    by_cases h : r ≤ τ ω <;> simp [h]
  refine ⟨hint_rhs, ((hdiff_bd _ hsub).2).trans ?_⟩
  have hint_mono : ∫ ω, B ω ^ 2 ∂P ≤ 2 * CΦ ^ 2 *
      ∫ ω, (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_mono hB_sq_int (hint_rhs.const_mul (2 * CΦ ^ 2)) hB_le
  have hmul := mul_le_mul_of_nonneg_left hint_mono
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (NNReal.coe_nonneg T))
  exact hmul.trans_eq (by dsimp only [CΦ]; ring)

/-- **Lemma 4.9 (`LEM:I3`, difference bound eq. (4.41) `\label{SS6}`)** for $k = 2$ in full
generality ($\mathbb{E}[\|u\|_{C_\tau H^s}^4], \mathbb{E}[\|v\|_{C_\tau H^s}^4] < \infty$). -/
theorem lemma_I3_opGamma32_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {s : ℝ} (K : ℝ) (M : Option ℕ) {T : ℝ≥0}
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
    {u v : ℝ≥0 → Ω → RealHSpaceZero s}
    (hu_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hu_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    (hu_int4 : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 4) P)
    (hv_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (v t))
    (hv_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T))
    (hv_int4 : Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 4) P)
    {Iu Iv : ℝ≥0 → Ω → RealHSpaceZero s}
    (hIu : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma32 K M (r : ℝ) (u r ω) (u r ω) Φ else 0) Iu)
    (hIv : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma32 K M (r : ℝ) (v r ω) (v r ω) Φ else 0) Iv) :
    Integrable (fun ω ↦ (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2) P ∧
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Iu t ω - Iv t ω‖) '' Iic T) ^ 2 ∂P ≤
        (8 * constGamma32 ^ 2) * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
          ∫ ω, (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
            stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hint_rhs := integrable_sum_sq_mul_diff_sq P hτ_le hτ_stop hu_a hu_c hu_int4
    hv_a hv_c hv_int4
  have hm_u := measurable_stoppedSupNorm P hu_a hu_c hτ_le hτ_stop
  have hm_v := measurable_stoppedSupNorm P hv_a hv_c hτ_le hτ_stop
  have hm_d := measurable_stoppedSupNorm P
    (fun t ht ↦ (hu_a t ht).sub (hv_a t ht)) (fun ω ↦ (hu_c ω).sub (hv_c ω)) hτ_le hτ_stop
  let CΦ : ℝ := constGamma32 * Φ.hilbertSchmidtNorm
  have hCΦ_nn : 0 ≤ CΦ :=
    mul_nonneg constGamma32_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  let B : Ω → ℝ := fun ω ↦ CΦ * (stoppedSupNorm u τ ω + stoppedSupNorm v τ ω) *
    stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω
  have hB_meas : Measurable B := ((hm_u.add hm_v).const_mul CΦ).mul hm_d
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦ mul_nonneg
    (mul_nonneg hCΦ_nn (add_nonneg (stoppedSupNorm_nonneg u τ ω) (stoppedSupNorm_nonneg v τ ω)))
    (stoppedSupNorm_nonneg _ τ ω)
  have hB_le : ∀ ω, B ω ^ 2 ≤ 2 * CΦ ^ 2 *
      ((stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2) := fun ω ↦ by
    dsimp only [B]
    have h2 : (stoppedSupNorm u τ ω + stoppedSupNorm v τ ω) ^ 2 ≤
        2 * (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) := by
      nlinarith [sq_nonneg (stoppedSupNorm u τ ω - stoppedSupNorm v τ ω)]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg CΦ))
      (sq_nonneg (stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω))
    linarith [show (CΦ * (stoppedSupNorm u τ ω + stoppedSupNorm v τ ω) *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω) ^ 2 =
      CΦ ^ 2 * (stoppedSupNorm u τ ω + stoppedSupNorm v τ ω) ^ 2 *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2 by ring]
  have hB_sq_int : Integrable (fun ω ↦ B ω ^ 2) P :=
    (hint_rhs.const_mul (2 * CΦ ^ 2)).mono' (hB_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg (B ω))]; exact hB_le ω)
  obtain ⟨_, hdiff_bd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
    ((isStronglyProgressiveOn_opGamma32_diag P K M hΦ hu_a hu_c).sub
      (isStronglyProgressiveOn_opGamma32_diag P K M hΦ hv_a hv_c))
    (fun r _ ω ↦ (isHilbertSchmidt_opGamma32 K M (r : ℝ) (u r ω) (u r ω) hΦ).sub
      (isHilbertSchmidt_opGamma32 K M (r : ℝ) (v r ω) (v r ω) hΦ))
    hτ_le hτ_stop hB_nn hB_meas hB_sq_int
    (fun ω r hr ↦ by
      have h1 := hilbertSchmidtNorm_opGamma32_diag_sub_le K M (r : ℝ) (u r ω) (v r ω) hΦ
      have hsum : ‖u r ω‖ + ‖v r ω‖ ≤ stoppedSupNorm u τ ω + stoppedSupNorm v τ ω :=
        add_le_add (norm_le_stoppedSupNorm hu_c hτ_le hr) (norm_le_stoppedSupNorm hv_c hτ_le hr)
      have hd : ‖u r ω - v r ω‖ ≤ stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω :=
        norm_le_stoppedSupNorm (fun ω' ↦ (hu_c ω').sub (hv_c ω')) hτ_le hr
      refine h1.trans ?_
      dsimp only [B, CΦ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsum hCΦ_nn) hd (norm_nonneg _)
        (mul_nonneg hCΦ_nn (add_nonneg (stoppedSupNorm_nonneg _ _ _)
          (stoppedSupNorm_nonneg _ _ _))))
  have hsub : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then
        opGamma32 K M (r : ℝ) (u r ω) (u r ω) Φ -
          opGamma32 K M (r : ℝ) (v r ω) (v r ω) Φ else 0)
      (fun t ω ↦ Iu t ω - Iv t ω) := by
    refine (hIu.wSub hβ hIv).congr_integrand fun r _ ω ↦ ?_
    by_cases h : r ≤ τ ω <;> simp [h]
  refine ⟨hint_rhs, ((hdiff_bd _ hsub).2).trans ?_⟩
  have hint_mono : ∫ ω, B ω ^ 2 ∂P ≤ 2 * CΦ ^ 2 *
      ∫ ω, (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
        stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_mono hB_sq_int (hint_rhs.const_mul (2 * CΦ ^ 2)) hB_le
  have hmul := mul_le_mul_of_nonneg_left hint_mono
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (NNReal.coe_nonneg T))
  exact hmul.trans_eq (by dsimp only [CΦ]; ring)

/-- **Lemma 4.9 (`LEM:I3`, $k = 1$)**: Headline existential-constant statement of eqs. (4.39) &
(4.41) for $\mathcal{I}^{(3), 1}$. -/
theorem lemma_I3_opGamma31 :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
      (_hβ : IsNormalCylindricalBrownian ℱ β P) {s K : ℝ} (_hs : 0 ≤ s) (_hK : 0 ≤ K)
      (M : Option ℕ) {T : ℝ≥0}
      {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (_hΦ : Φ.IsHilbertSchmidt)
      {τ : Ω → ℝ≥0} (_hτ_le : ∀ ω, τ ω ≤ T)
      (_hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
      {u v : ℝ≥0 → Ω → RealHSpaceZero s}
      (_hu_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
      (_hu_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
      (_hu_int4 : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 4) P)
      (_hv_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (v t))
      (_hv_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T))
      (_hv_int4 : Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 4) P)
      {Iu Iv : ℝ≥0 → Ω → RealHSpaceZero s}
      (_hIu : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then opGamma31 K M (r : ℝ) (u r ω) (u r ω) Φ else 0) Iu)
      (_hIv : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then opGamma31 K M (r : ℝ) (v r ω) (v r ω) Φ else 0) Iv),
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Iu t ω‖) '' Iic T) ^ 2 ∂P ≤
        C * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 * ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P ∧
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Iu t ω - Iv t ω‖) '' Iic T) ^ 2 ∂P ≤
        C * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
          ∫ ω, (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
            stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2 ∂P := by
  refine ⟨8 * constGamma31 ^ 2, mul_pos (by norm_num) (pow_pos constGamma31_pos 2), ?_⟩
  intro Ω mΩ ℱ P β hβ s K _hs _hK M T Φ hΦ τ hτ_le hτ_stop u v hu_a hu_c hu_int4
    hv_a hv_c hv_int4 Iu Iv hIu hIv
  refine ⟨?_, ?_⟩
  · have h1 := ((exists_stopped_stochInt_opGamma31 hβ K M hΦ hτ_le hτ_stop hu_a hu_c hu_int4).2
      Iu hIu).2
    have hnn : 0 ≤ (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
        ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P :=
      mul_nonneg (mul_nonneg (NNReal.coe_nonneg T) (sq_nonneg _))
        (integral_nonneg fun _ ↦ pow_nonneg (stoppedSupNorm_nonneg _ _ _) 4)
    have hle : (4 * constGamma31 ^ 2) * ((T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
        ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P) ≤
        (8 * constGamma31 ^ 2) * ((T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
          ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg constGamma31]) hnn
    linarith
  · exact (lemma_I3_opGamma31_sub hβ K M hΦ hτ_le hτ_stop hu_a hu_c hu_int4
      hv_a hv_c hv_int4 hIu hIv).2

/-- **Lemma 4.9 (`LEM:I3`, $k = 2$)**: Headline existential-constant statement of eqs. (4.39) &
(4.41) for $\mathcal{I}^{(3), 2}$. -/
theorem lemma_I3_opGamma32 :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
      (_hβ : IsNormalCylindricalBrownian ℱ β P) {s K : ℝ} (_hs : 0 ≤ s) (_hK : 0 ≤ K)
      (M : Option ℕ) {T : ℝ≥0}
      {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (_hΦ : Φ.IsHilbertSchmidt)
      {τ : Ω → ℝ≥0} (_hτ_le : ∀ ω, τ ω ≤ T)
      (_hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τ ω ≤ r})
      {u v : ℝ≥0 → Ω → RealHSpaceZero s}
      (_hu_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
      (_hu_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
      (_hu_int4 : Integrable (fun ω ↦ stoppedSupNorm u τ ω ^ 4) P)
      (_hv_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (v t))
      (_hv_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T))
      (_hv_int4 : Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 4) P)
      {Iu Iv : ℝ≥0 → Ω → RealHSpaceZero s}
      (_hIu : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then opGamma32 K M (r : ℝ) (u r ω) (u r ω) Φ else 0) Iu)
      (_hIv : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ if r ≤ τ ω then opGamma32 K M (r : ℝ) (v r ω) (v r ω) Φ else 0) Iv),
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Iu t ω‖) '' Iic T) ^ 2 ∂P ≤
        C * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 * ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P ∧
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Iu t ω - Iv t ω‖) '' Iic T) ^ 2 ∂P ≤
        C * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
          ∫ ω, (stoppedSupNorm u τ ω ^ 2 + stoppedSupNorm v τ ω ^ 2) *
            stoppedSupNorm (fun t ω' ↦ u t ω' - v t ω') τ ω ^ 2 ∂P := by
  refine ⟨8 * constGamma32 ^ 2, mul_pos (by norm_num) (pow_pos constGamma32_pos 2), ?_⟩
  intro Ω mΩ ℱ P β hβ s K _hs _hK M T Φ hΦ τ hτ_le hτ_stop u v hu_a hu_c hu_int4
    hv_a hv_c hv_int4 Iu Iv hIu hIv
  refine ⟨?_, ?_⟩
  · have h1 := ((exists_stopped_stochInt_opGamma32 hβ K M hΦ hτ_le hτ_stop hu_a hu_c hu_int4).2
      Iu hIu).2
    have hnn : 0 ≤ (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
        ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P :=
      mul_nonneg (mul_nonneg (NNReal.coe_nonneg T) (sq_nonneg _))
        (integral_nonneg fun _ ↦ pow_nonneg (stoppedSupNorm_nonneg _ _ _) 4)
    have hle : (4 * constGamma32 ^ 2) * ((T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
        ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P) ≤
        (8 * constGamma32 ^ 2) * ((T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 *
          ∫ ω, stoppedSupNorm u τ ω ^ 4 ∂P) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg constGamma32]) hnn
    linarith
  · exact (lemma_I3_opGamma32_sub hβ K M hΦ hτ_le hτ_stop hu_a hu_c hu_int4
      hv_a hv_c hv_int4 hIu hIv).2

end MaximalInequalities

end Papers.arxiv_2610_29935

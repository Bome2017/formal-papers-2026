module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.DominatingQueue

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform Second-Order Workload Expansion

This module establishes the uniform light-traffic workload expansion (`\label{thm:expansion}`,
`\eqref{eq:expansion}`, `\eqref{eq:remainder}`, `\eqref{eq:unitexpansion}`) for Cox-modulated
single-server queues under a finite second service moment `b₂ = 𝔼[B²] < ∞`.

## Main declarations

- `serviceResidualKernel`: residual service kernel `k_B(u) = 𝔼[(B - u)_+]`
  (`\eqref{eq:kernelintro}`).
- `secondOrderCoeff`: second-order workload coefficient
  `A_B(c) = b₁ ∫₀^∞ k_B(u) 𝔼[F(0) F(-cu)] du` (`\eqref{eq:coefficient}`).
- `workloadExpansion_bounded`: second-order workload expansion for bounded service times.
- `workloadExpansion`: uniform second-order workload expansion `\label{thm:expansion}` under
  finite second service moment `b₂ < ∞` (`\eqref{eq:expansion}`, `\eqref{eq:remainder}`).
- `workloadExpansion_unit`: unit-service specialization `B ≡ 1` (`\eqref{eq:unitexpansion}`).

## Source correspondence

- `main.tex`, Section 1.2 (`\eqref{eq:kernelintro}`) and Section 2
  (`\label{thm:expansion}`, `\eqref{eq:expansion}`, `\eqref{eq:remainder}`,
  `\eqref{eq:unitexpansion}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

namespace Papers.arxiv_2609_25084

section Kernels

/-- Service residual kernel `k_B(u) = 𝔼[(B - u)_+]` (`\eqref{eq:kernelintro}`). -/
@[expose] def serviceResidualKernel (ν_B : Measure ℝ) (u : ℝ) : ℝ :=
  ∫ b, max 0 (b - u) ∂ν_B

theorem serviceResidualKernel_def :
    serviceResidualKernel = fun ν_B u ↦ ∫ b, max 0 (b - u) ∂ν_B := rfl

theorem serviceResidualKernel_apply (ν_B : Measure ℝ) (u : ℝ) :
    serviceResidualKernel ν_B u = ∫ b, max 0 (b - u) ∂ν_B := rfl

theorem serviceResidualKernel_nonneg (ν_B : Measure ℝ) (u : ℝ) :
    0 ≤ serviceResidualKernel ν_B u :=
  integral_nonneg fun _ ↦ le_max_left _ _

lemma integrable_max_zero_sub {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B) (u : ℝ) :
    Integrable (fun b : ℝ ↦ max 0 (b - u)) ν_B := by
  have hm : Measurable fun b : ℝ ↦ max 0 (b - u) :=
    measurable_const.max (measurable_id.sub measurable_const)
  refine (hb₁_int.norm.add (integrable_const |u|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with b
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  have h1 : b - u ≤ |b| + |u| := by
    linarith [le_abs_self b, neg_abs_le u]
  exact max_le (add_nonneg (abs_nonneg b) (abs_nonneg u)) h1

lemma integrable_sq_imp_integrable_id {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B) :
    Integrable (fun b : ℝ ↦ b) ν_B := by
  refine ((integrable_const (1 : ℝ)).add hb₂_int).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards with b
  rw [Real.norm_eq_abs]
  dsimp
  nlinarith [sq_nonneg (|b| - 1), abs_nonneg b, sq_abs b]

theorem serviceResidualKernel_le_mean {ν_B : Measure ℝ}
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) (hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B)
    {u : ℝ} (hu : 0 ≤ u) :
    serviceResidualKernel ν_B u ≤ ∫ b, b ∂ν_B := by
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ le_max_left _ _) hb₁_int ?_
  filter_upwards [hB_nn] with b hb
  exact max_le hb (by linarith)

theorem serviceResidualKernel_eq_zero_of_ge {ν_B : Measure ℝ} {B_max u : ℝ}
    (hB_le : ∀ᵐ b ∂ν_B, b ≤ B_max) (hu : B_max ≤ u) :
    serviceResidualKernel ν_B u = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hB_le] with b hb
  exact max_eq_left (by linarith)

theorem measurable_serviceResidualKernel (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] :
    Measurable (serviceResidualKernel ν_B) := by
  have hsm : StronglyMeasurable (Function.uncurry fun (u b : ℝ) ↦ max 0 (b - u)) :=
    (continuous_const.max (continuous_snd.sub continuous_fst)).stronglyMeasurable
  exact hsm.integral_prod_right'.measurable

private lemma lintegral_serviceResidualKernel_Ioi {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B) :
    (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (serviceResidualKernel ν_B u)) =
      ENNReal.ofReal ((∫ b, b ^ 2 ∂ν_B) / 2) := by
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  let μ_u : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hm_enn : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 - p.1)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_snd.sub measurable_fst))
  have hinner_u (u : ℝ) :
      (∫⁻ b, ENNReal.ofReal (max 0 (b - u)) ∂ν_B) =
        ENNReal.ofReal (serviceResidualKernel ν_B u) := by
    rw [serviceResidualKernel_apply,
      ofReal_integral_eq_lintegral_ofReal (integrable_max_zero_sub hb₁_int u)
        (ae_of_all _ fun _ ↦ le_max_left _ _)]
  have hinner_b (b : ℝ) (hb : 0 ≤ b) :
      (∫⁻ u, ENNReal.ofReal (max 0 (b - u)) ∂μ_u) = ENNReal.ofReal (b ^ 2 / 2) := by
    have hint_u : IntegrableOn (fun u : ℝ ↦ max 0 (b - u)) (Set.Ioi (0 : ℝ)) volume := by
      have hsupp : (Set.Ioi (0 : ℝ)).indicator (fun u ↦ max 0 (b - u)) =
          (Set.Ioc (0 : ℝ) b).indicator (fun u ↦ b - u) := by
        ext u; rw [Set.indicator_apply, Set.indicator_apply]
        by_cases hu0 : 0 < u
        · by_cases hub : u ≤ b
          · simp [hu0, hub, sub_nonneg.mpr hub]
          · have hlt : b < u := lt_of_not_ge hub
            simp [hu0, hub, sub_nonpos.mpr hlt.le]
        · simp [hu0]
      rw [← integrable_indicator_iff measurableSet_Ioi, hsupp,
        integrable_indicator_iff measurableSet_Ioc]
      exact (continuous_const.sub continuous_id).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ le_max_left _ _)]
    congr 1
    have hsplit : (∫ u in Set.Ioi (0 : ℝ), max 0 (b - u)) =
        ∫ u in Set.Ioc (0 : ℝ) b, (b - u) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext u; rw [Set.indicator_apply, Set.indicator_apply]
      by_cases hu0 : 0 < u
      · by_cases hub : u ≤ b
        · simp [hu0, hub, sub_nonneg.mpr hub]
        · have hlt : b < u := lt_of_not_ge hub
          simp [hu0, hub, sub_nonpos.mpr hlt.le]
      · simp [hu0]
    rw [hsplit, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  change (∫⁻ u, ENNReal.ofReal (serviceResidualKernel ν_B u) ∂μ_u) = _
  simp_rw [← hinner_u]
  rw [lintegral_lintegral_swap hm_enn.aemeasurable]
  have hae_b : (fun b : ℝ ↦ ∫⁻ u, ENNReal.ofReal (max 0 (b - u)) ∂μ_u) =ᵐ[ν_B]
      fun b : ℝ ↦ ENNReal.ofReal (b ^ 2 / 2) :=
    hB_nn.mono fun b hb ↦ hinner_b b hb
  rw [lintegral_congr_ae hae_b,
    ← ofReal_integral_eq_lintegral_ofReal (hb₂_int.div_const 2)
      (ae_of_all _ fun b ↦ div_nonneg (sq_nonneg b) zero_le_two),
    integral_div]

theorem integrableOn_serviceResidualKernel {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B) :
    IntegrableOn (serviceResidualKernel ν_B) (Set.Ioi (0 : ℝ)) volume := by
  refine ⟨(measurable_serviceResidualKernel ν_B).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have heq_n : (∫⁻ u in Set.Ioi (0 : ℝ), ‖serviceResidualKernel ν_B u‖ₑ) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (serviceResidualKernel ν_B u) :=
    lintegral_congr fun u ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (serviceResidualKernel_nonneg ν_B u)]
  rw [heq_n, lintegral_serviceResidualKernel_Ioi hB_nn hb₂_int]
  exact ENNReal.ofReal_lt_top

/-- Total mass of the residual service kernel on `(0, ∞)` is `b₂ / 2` (`\eqref{eq:shotmean}`). -/
theorem integral_serviceResidualKernel_eq {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B) :
    ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u = (∫ b, b ^ 2 ∂ν_B) / 2 := by
  have hb₂_nn : 0 ≤ ∫ b, b ^ 2 ∂ν_B := integral_nonneg fun _ ↦ sq_nonneg _
  have h_enn : ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u) =
      ENNReal.ofReal ((∫ b, b ^ 2 ∂ν_B) / 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_serviceResidualKernel hB_nn hb₂_int)
      (ae_of_all _ fun u ↦ serviceResidualKernel_nonneg ν_B u),
      lintegral_serviceResidualKernel_Ioi hB_nn hb₂_int]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun u ↦ serviceResidualKernel_nonneg ν_B u)
    (div_nonneg hb₂_nn zero_le_two)).mp h_enn

@[simp]
theorem serviceResidualKernel_dirac_one (u : ℝ) :
    serviceResidualKernel (Measure.dirac (1 : ℝ)) u = max 0 (1 - u) := by
  simp [serviceResidualKernel_apply]

/-- Second-order workload expansion coefficient
`A_B(c) = b₁ ∫₀^∞ k_B(u) 𝔼[F(0) F(-cu)] du` (`\eqref{eq:kernelintro}`, `\eqref{eq:coefficient}`). -/
@[expose] def secondOrderCoeff {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (ν_B : Measure ℝ) (F : ℝ → Ω_F → ℝ) (c : ℝ) : ℝ :=
  (∫ b, b ∂ν_B) *
    ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u * ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F

theorem secondOrderCoeff_def {Ω_F : Type*} [MeasurableSpace Ω_F] :
    (secondOrderCoeff : Measure Ω_F → Measure ℝ → (ℝ → Ω_F → ℝ) → ℝ → ℝ) =
      fun P_F ν_B F c ↦ (∫ b, b ∂ν_B) *
        ∫ u in Set.Ioi (0 : ℝ),
          serviceResidualKernel ν_B u * ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F := rfl

theorem secondOrderCoeff_dirac_one {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (F : ℝ → Ω_F → ℝ) (c : ℝ) :
    secondOrderCoeff P_F (Measure.dirac (1 : ℝ)) F c =
      ∫ u in (0 : ℝ)..1, (1 - u) * ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F := by
  dsimp [secondOrderCoeff]
  simp only [integral_dirac, one_mul, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [serviceResidualKernel_dirac_one]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext u
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases hu0 : 0 < u
  · by_cases hu1 : u ≤ 1
    · simp [hu0, hu1, sub_nonneg.mpr hu1]
    · have hlt : 1 < u := lt_of_not_ge hu1
      simp [hu0, hu1, sub_nonpos.mpr hlt.le]
  · simp [hu0]

end Kernels

section ExpansionBounded

/-- Second-order cross-moment identity `𝔼[ε F(0) S(0)] = ε² ∫₀^∞ k_B(u) 𝔼[F(0) F(-cu)] du`
for the parallel-server component of the retained Cox workload. -/
private theorem integral_mul_retainedParallelWorkload_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ)
    (hFS_int : Integrable (fun ω ↦ ε * F 0 ω.1 * retainedParallelWorkload F M c 0 ω)
      (coxMeasure P_F ν_B (ε * M))) :
    (∫ ω, ε * F 0 ω.1 * retainedParallelWorkload F M c 0 ω ∂coxMeasure P_F ν_B (ε * M)) =
      ε ^ 2 * ∫ u in Set.Ioi (0 : ℝ),
        serviceResidualKernel ν_B u * ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F := by
  let P := coxMeasure P_F ν_B (ε * M)
  let P_raw : Measure (Measure ((ℝ × ℝ) × ℝ≥0)) := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have _ : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  have hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B := by
    refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable (B_max ^ 2) ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg b)]
    exact pow_le_pow_left₀ hb.1 hb.2 2
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  have hk_int := integrableOn_serviceResidualKernel (hB_supp.mono fun _ hb ↦ hb.1) hb₂_int
  have hae_intVal := ae_fullMarkedConfig_isIntegerValued P_F ν_B (ε * M)
  have hae_ret_intVal : ∀ᵐ ω ∂P, (retainedMarkedConfig F M c ω).IsIntegerValued := by
    have hraw0 := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      (coxRawIntensity ν_B (ε * M))
    have hraw_int : ∀ᵐ ξ_raw ∂P_raw, ξ_raw.IsIntegerValued := hraw0.ae_isIntegerValued
    have hae_snd := (Measure.quasiMeasurePreserving_snd (μ := P_F) (ν := P_raw)).ae hraw_int
    filter_upwards [hae_snd] with ω hξ
    rw [retainedMarkedConfig_def]
    exact hξ.restrict.map
  have hae_marks := ae_fullMarkedConfig_marks_mem P_F ν_B (ε * M) B_max hB_supp
  have hae_fin0 := ae_reichWorkloadENN_fullMarkedConfig_lt_top
    P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab
  let μ_u : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hm_ind : Measurable fun p : ℝ × ℝ ↦
      (Set.Iic (0 : ℝ) ×ˢ Set.univ).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 + p.1))) p :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.max (measurable_snd.add measurable_fst))).indicator
      (measurableSet_Iic.prod MeasurableSet.univ)
  have hcond_S (ω₁ : Ω_F) :
      (∫⁻ ξ_raw, parallelWorkloadENN (retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw) =
        ENNReal.ofReal (ε * ∫ u in Set.Ioi (0 : ℝ),
          serviceResidualKernel ν_B u * F (-c * u) ω₁) := by
    have hN := isPoissonRandomMeasure_retainedMarkedConfig_cond
      hF_stat.measurable hM hε (c := c) ν_B ω₁
    have heq_l :
        (∫⁻ ξ_raw, parallelWorkloadENN (retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw) =
          ∫⁻ ξ_raw, ∫⁻ p, (Set.Iic (0 : ℝ) ×ˢ Set.univ).indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 + p.1))) p
            ∂(retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw := by
      refine lintegral_congr fun ξ_raw ↦ ?_
      rw [parallelWorkloadENN_apply,
        lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
    rw [heq_l, hN.lintegral_lintegral_eq hm_ind, lintegral_prod _ hm_ind.aemeasurable]
    have hinner_t (t : ℝ) :
        (∫⁻ b, (Set.Iic (0 : ℝ) ×ˢ Set.univ).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 + p.1))) (t, b) ∂ν_B) =
        (Set.Iic (0 : ℝ)).indicator
          (fun t ↦ ENNReal.ofReal (serviceResidualKernel ν_B (-t))) t := by
      simp only [Set.indicator_apply]
      by_cases ht : t ∈ Set.Iic (0 : ℝ)
      · simp only [Set.mem_prod, ht, Set.mem_univ, and_self, ↓reduceIte,
          serviceResidualKernel_apply, sub_neg_eq_add]
        have hint_b : Integrable (fun b : ℝ ↦ max 0 (b + t)) ν_B :=
          (integrable_max_zero_sub hb₁_int (-t)).congr
            (ae_of_all _ fun b ↦ by simp [sub_neg_eq_add])
        rw [ofReal_integral_eq_lintegral_ofReal hint_b (ae_of_all _ fun _ ↦ le_max_left _ _)]
      · simp [ht]
    simp_rw [hinner_t]
    have hf_den : Measurable fun t : ℝ ↦ ENNReal.ofReal (ε * F (c * t) ω₁) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (hF_stat.measurable.comp ((measurable_const.mul measurable_id).prodMk measurable_const)))
    have hg_ker : Measurable fun t : ℝ ↦ ENNReal.ofReal (serviceResidualKernel ν_B (-t)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_serviceResidualKernel ν_B).comp measurable_neg)
    rw [lintegral_indicator measurableSet_Iic,
      restrict_withDensity measurableSet_Iic,
      lintegral_withDensity_eq_lintegral_mul _ hf_den hg_ker]
    have h1 := Measure.measurePreserving_neg (volume : Measure ℝ)
    have himg : (Neg.neg '' Set.Ici (0 : ℝ) : Set ℝ) = Set.Iic (0 : ℝ) := by
      ext u; simp
    have hchange :
        (∫⁻ t in Set.Iic (0 : ℝ),
          ((fun t ↦ ENNReal.ofReal (ε * F (c * t) ω₁)) *
            (fun t ↦ ENNReal.ofReal (serviceResidualKernel ν_B (-t)))) t ∂volume) =
        ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (ε * (serviceResidualKernel ν_B u * F (-c * u) ω₁)) ∂volume := by
      calc (∫⁻ t in Set.Iic (0 : ℝ),
            ((fun t ↦ ENNReal.ofReal (ε * F (c * t) ω₁)) *
              (fun t ↦ ENNReal.ofReal (serviceResidualKernel ν_B (-t)))) t ∂volume)
          = ∫⁻ t in Neg.neg '' Set.Ici (0 : ℝ),
              ENNReal.ofReal (ε * F (c * t) ω₁) *
                ENNReal.ofReal (serviceResidualKernel ν_B (-t)) ∂volume := by
              rw [himg]; rfl
        _ = ∫⁻ u in Set.Ici (0 : ℝ),
              ENNReal.ofReal (ε * F (c * -u) ω₁) *
                ENNReal.ofReal (serviceResidualKernel ν_B (- -u)) ∂volume :=
              (h1.setLIntegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
                (fun t : ℝ ↦ ENNReal.ofReal (ε * F (c * t) ω₁) *
                  ENNReal.ofReal (serviceResidualKernel ν_B (-t))) (Set.Ici (0 : ℝ))).symm
        _ = ∫⁻ u in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (ε * (serviceResidualKernel ν_B u * F (-c * u) ω₁)) ∂volume := by
              rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
              refine setLIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
              rw [neg_neg, ← ENNReal.ofReal_mul (mul_nonneg hε (hF_nonneg _ _))]
              have hc : c * -u = -c * u := by ring
              rw [hc]
              congr 1; ring
    rw [hchange]
    have hint_u : IntegrableOn
        (fun u : ℝ ↦ serviceResidualKernel ν_B u * F (-c * u) ω₁) (Set.Ioi (0 : ℝ)) volume := by
      refine (hk_int.const_mul M).mono'
        (((measurable_serviceResidualKernel ν_B).mul
          (hF_stat.measurable.comp
            ((measurable_const.mul measurable_id).prodMk measurable_const))).aestronglyMeasurable)
        ?_
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (serviceResidualKernel_nonneg ν_B u),
        abs_of_nonneg (hF_nonneg _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hF_le _ _) (serviceResidualKernel_nonneg ν_B u)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_u.const_mul ε)
      (ae_of_all _ fun u ↦ mul_nonneg hε
        (mul_nonneg (serviceResidualKernel_nonneg ν_B u) (hF_nonneg _ _))),
      integral_const_mul]
  have hae_S_fin : ∀ᵐ ω ∂P, parallelWorkloadENN (retainedMarkedConfig F M c ω) ≠ ⊤ := by
    filter_upwards [hae_ret_intVal, hae_intVal, hae_marks, hae_fin0]
      with ω hintA ⟨_, hlocV⟩ hmarksV hfinV
    have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le ω
    have hD := (workloadExcess_nonneg_of_isIntegerValued hintA
      ((reichWorkloadENN_mono hle).trans_lt hfinV) (fun L ↦ (hle _).trans_lt (hlocV _ _))
      ⟨B_max, hB_pos.le, ae_mono hle hmarksV⟩).1
    exact hD.ne
  have hprod_F : Integrable
      (Function.uncurry fun (ω₁ : Ω_F) (u : ℝ) ↦
        ε * F 0 ω₁ * (serviceResidualKernel ν_B u * F (-c * u) ω₁))
      (P_F.prod μ_u) := by
    have hm_p : Measurable
        (Function.uncurry fun (ω₁ : Ω_F) (u : ℝ) ↦
          ε * F 0 ω₁ * (serviceResidualKernel ν_B u * F (-c * u) ω₁)) :=
      (measurable_const.mul ((hF_stat.measurable_eval 0).comp measurable_fst)).mul
        (((measurable_serviceResidualKernel ν_B).comp measurable_snd).mul
          (hF_stat.measurable.comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)))
    have hb_p : Integrable
        (Function.uncurry fun (_ : Ω_F) (u : ℝ) ↦ ε * M ^ 2 * serviceResidualKernel ν_B u)
        (P_F.prod μ_u) := by
      have h1 : Integrable (fun u : ℝ ↦ ε * M ^ 2 * serviceResidualKernel ν_B u) μ_u :=
        hk_int.const_mul (ε * M ^ 2)
      simpa [Function.uncurry_def] using h1.comp_snd P_F
    refine hb_p.mono' hm_p.aestronglyMeasurable (ae_of_all _ fun ⟨ω₁, u⟩ ↦ ?_)
    dsimp [Function.uncurry]
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hε, abs_of_nonneg (hF_nonneg _ _),
      abs_of_nonneg (serviceResidualKernel_nonneg _ _), abs_of_nonneg (hF_nonneg _ _)]
    have h1 : F 0 ω₁ ≤ M := hF_le _ _
    have h2 : F (-c * u) ω₁ ≤ M := hF_le _ _
    have hk_nn := serviceResidualKernel_nonneg ν_B u
    calc ε * F 0 ω₁ * (serviceResidualKernel ν_B u * F (-c * u) ω₁)
        = (ε * serviceResidualKernel ν_B u) * (F 0 ω₁ * F (-c * u) ω₁) := by ring
      _ ≤ (ε * serviceResidualKernel ν_B u) * (M * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (hF_nonneg _ _) hM.le)
            (mul_nonneg hε hk_nn)
      _ = ε * M ^ 2 * serviceResidualKernel ν_B u := by ring
  have h_enn : ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedParallelWorkload F M c 0 ω ∂P) =
      ENNReal.ofReal (ε ^ 2 * ∫ u in Set.Ioi (0 : ℝ),
        serviceResidualKernel ν_B u * ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFS_int
      (ae_of_all _ fun ω ↦ mul_nonneg (mul_nonneg hε (hF_nonneg _ _))
        (by rw [retainedParallelWorkload_def]; exact parallelWorkload_nonneg _))]
    have hae_l : (fun ω : CoxSampleSpace Ω_F ↦
          ENNReal.ofReal (ε * F 0 ω.1 * retainedParallelWorkload F M c 0 ω)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (ε * F 0 ω.1) *
          parallelWorkloadENN (retainedMarkedConfig F M c ω) := by
      filter_upwards [hae_S_fin] with ω hfin
      rw [retainedParallelWorkload_def, Measure.markedShift_zero, parallelWorkload_apply,
        ENNReal.ofReal_mul (mul_nonneg hε (hF_nonneg _ _)), ENNReal.ofReal_toReal hfin]
    rw [lintegral_congr_ae hae_l]
    have hm_ω : AEMeasurable (fun ω : CoxSampleSpace Ω_F ↦
        ENNReal.ofReal (ε * F 0 ω.1) * parallelWorkloadENN (retainedMarkedConfig F M c ω)) P :=
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((hF_stat.measurable_eval 0).comp measurable_fst))).aemeasurable).mul
        (measurable_parallelWorkloadENN.comp_aemeasurable
          (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c))
    dsimp only [P] at hm_ω ⊢
    rw [coxMeasure_def, lintegral_prod _ hm_ω]
    have hinner_ω₁ (ω₁ : Ω_F) :
        (∫⁻ ξ_raw, ENNReal.ofReal (ε * F 0 ω₁) *
          parallelWorkloadENN (retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw) =
        ENNReal.ofReal (ε * F 0 ω₁ *
          (ε * ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u * F (-c * u) ω₁)) := by
      have hm_f : Measurable (fun ξ_raw ↦
          parallelWorkloadENN (retainedMarkedConfig F M c (ω₁, ξ_raw))) :=
        measurable_parallelWorkloadENN.comp
          (measurable_retainedMarkedConfig_snd hF_stat.measurable M c ω₁)
      rw [lintegral_const_mul _ hm_f,
        hcond_S ω₁, ← ENNReal.ofReal_mul (mul_nonneg hε (hF_nonneg _ _))]
    rw [lintegral_congr fun ω₁ ↦ hinner_ω₁ ω₁]
    have hnn_ω₁ (ω₁ : Ω_F) :
        0 ≤ ε * F 0 ω₁ *
          (ε * ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u * F (-c * u) ω₁) :=
      mul_nonneg (mul_nonneg hε (hF_nonneg _ _))
        (mul_nonneg hε (setIntegral_nonneg measurableSet_Ioi fun u _ ↦
          mul_nonneg (serviceResidualKernel_nonneg _ _) (hF_nonneg _ _)))
    have hint_ω₁ : Integrable
        (fun ω₁ : Ω_F ↦ ε * F 0 ω₁ *
          (ε * ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u * F (-c * u) ω₁)) P_F := by
      have h1 := hprod_F.integral_prod_left.const_mul ε
      refine h1.congr (ae_of_all _ fun ω₁ ↦ ?_)
      dsimp [Function.uncurry, μ_u]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ω₁ (ae_of_all _ hnn_ω₁)]
    congr 1
    have hrew : (∫ ω₁ : Ω_F, ε * F 0 ω₁ *
          (ε * ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u * F (-c * u) ω₁) ∂P_F) =
        ε * ∫ ω₁ : Ω_F, (∫ u in Set.Ioi (0 : ℝ),
          ε * F 0 ω₁ * (serviceResidualKernel ν_B u * F (-c * u) ω₁)) ∂P_F := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω₁ ↦ ?_)
      dsimp only
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [hrew, integral_integral_swap hprod_F]
    dsimp [Function.uncurry, μ_u]
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω₁ ↦ by ring)
  have h_lhs_nn : 0 ≤ ∫ ω, ε * F 0 ω.1 * retainedParallelWorkload F M c 0 ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (mul_nonneg hε (hF_nonneg _ _))
      (by rw [retainedParallelWorkload_def]; exact parallelWorkload_nonneg _)
  have h_rhs_nn : 0 ≤ ε ^ 2 * ∫ u in Set.Ioi (0 : ℝ),
      serviceResidualKernel ν_B u * ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F :=
    mul_nonneg (sq_nonneg ε) (setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      mul_nonneg (serviceResidualKernel_nonneg _ _)
        (integral_nonneg fun ω₁ ↦ mul_nonneg (hF_nonneg _ _) (hF_nonneg _ _)))
  exact (ENNReal.ofReal_eq_ofReal_iff h_lhs_nn h_rhs_nn).mp h_enn

/-- Uniform second-order workload expansion (`\label{thm:expansion}`) for bounded service marks
`0 ≤ B ≤ B_max`. -/
theorem workloadExpansion_bounded {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) :
    ∃ R : ℝ,
      meanWorkload P_F ν_B F M ε c =
        (ε * (∫ ω₁, F 0 ω₁ ∂P_F) * (∫ b, b ^ 2 ∂ν_B)) / 2 +
          ε ^ 2 * secondOrderCoeff P_F ν_B F c + R ∧
      0 ≤ R ∧
      R ≤ (ε ^ 3 * M ^ 3 * (∫ b, b ∂ν_B) ^ 2 * (∫ b, b ^ 2 ∂ν_B)) /
            (2 * (1 - ε * M * (∫ b, b ∂ν_B))) := by
  let P := coxMeasure P_F ν_B (ε * M)
  let P_raw : Measure (Measure ((ℝ × ℝ) × ℝ≥0)) := (coxRawIntensity ν_B (ε * M)).poissonLaw
  have _ : IsProbabilityMeasure P_raw := by dsimp [P_raw]; infer_instance
  let a : ℝ := ∫ ω₁, F 0 ω₁ ∂P_F
  let b₁ : ℝ := ∫ b, b ∂ν_B
  let b₂ : ℝ := ∫ b, b ^ 2 ∂ν_B
  have hb₁_nn : 0 ≤ b₁ := integral_nonneg_of_ae (hB_supp.mono fun _ hb ↦ hb.1)
  have hb₂_nn : 0 ≤ b₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B := by
    refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable (B_max ^ 2) ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg b)]
    exact pow_le_pow_left₀ hb.1 hb.2 2
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  have hbal := stationary_workload_balance P_F ν_B hB_pos hB_supp hε hM hstab hF_stat
    hF_nonneg hF_le c
  have hV_int : Integrable (retainedWorkload F M c 0) P := by
    simpa only [pow_one] using integrable_retainedWorkload_pow
      P_F ν_B hB_pos hB_supp hε hM hstab hF_stat.measurable hF_le c 0 1
  have hFV_int : Integrable (fun ω ↦ ε * F 0 ω.1 * retainedWorkload F M c 0 ω) P := by
    refine (hV_int.const_mul (ε * M)).mono'
      (((measurable_const.mul ((hF_stat.measurable_eval 0).comp measurable_fst)).aemeasurable.mul
        hV_int.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hε,
      abs_of_nonneg (hF_nonneg 0 ω.1), abs_of_nonneg (retainedWorkload_nonneg F M c 0 ω)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF_le _ _) hε)
      (retainedWorkload_nonneg F M c 0 ω)
  have hae_intVal := ae_fullMarkedConfig_isIntegerValued P_F ν_B (ε * M)
  have hae_ret_intVal : ∀ᵐ ω ∂P, (retainedMarkedConfig F M c ω).IsIntegerValued := by
    have hraw0 := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      (coxRawIntensity ν_B (ε * M))
    have hraw_int : ∀ᵐ ξ_raw ∂P_raw, ξ_raw.IsIntegerValued := hraw0.ae_isIntegerValued
    have hae_snd := (Measure.quasiMeasurePreserving_snd (μ := P_F) (ν := P_raw)).ae hraw_int
    filter_upwards [hae_snd] with ω hξ
    rw [retainedMarkedConfig_def]
    exact hξ.restrict.map
  have hae_marks := ae_fullMarkedConfig_marks_mem P_F ν_B (ε * M) B_max hB_supp
  have hae_fin0 := ae_reichWorkloadENN_fullMarkedConfig_lt_top
    P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab
  have hS_le_V : ∀ᵐ ω ∂P, retainedParallelWorkload F M c 0 ω ≤ retainedWorkload F M c 0 ω := by
    dsimp [P]
    filter_upwards [hae_ret_intVal, hae_intVal, hae_marks, hae_fin0]
      with ω hintA ⟨_, hlocV⟩ hmarksV hfinV
    have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le ω
    have hD := (workloadExcess_nonneg_of_isIntegerValued hintA
      ((reichWorkloadENN_mono hle).trans_lt hfinV)
      (fun L ↦ (hle _).trans_lt (hlocV _ _))
      ⟨B_max, hB_pos.le, ae_mono hle hmarksV⟩).2
    rw [workloadExcess_apply] at hD
    rw [retainedParallelWorkload_def, retainedWorkload_zero, Measure.markedShift_zero]
    linarith
  have hm_S : AEMeasurable (retainedParallelWorkload F M c 0) P := by
    have heq : (retainedParallelWorkload F M c 0 : CoxSampleSpace Ω_F → ℝ) =
        parallelWorkload ∘ retainedMarkedConfig F M c := by
      ext ω; simp [retainedParallelWorkload_def]
    rw [heq]
    exact measurable_parallelWorkload.comp_aemeasurable
      (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c)
  have hS_int : Integrable (retainedParallelWorkload F M c 0) P := by
    refine hV_int.mono' hm_S.aestronglyMeasurable ?_
    filter_upwards [hS_le_V] with ω hle
    rw [retainedParallelWorkload_def, Real.norm_eq_abs, abs_of_nonneg (parallelWorkload_nonneg _)]
    exact hle
  have hFS_int : Integrable (fun ω ↦ ε * F 0 ω.1 * retainedParallelWorkload F M c 0 ω) P := by
    refine (hS_int.const_mul (ε * M)).mono'
      (((measurable_const.mul ((hF_stat.measurable_eval 0).comp measurable_fst)).aemeasurable.mul
        hS_int.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [retainedParallelWorkload_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hε,
      abs_of_nonneg (hF_nonneg 0 ω.1), abs_of_nonneg (parallelWorkload_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF_le _ _) hε)
      (parallelWorkload_nonneg _)
  have hFS_eq := integral_mul_retainedParallelWorkload_eq
    P_F ν_B hB_pos hB_supp hε hM hstab hF_stat hF_nonneg hF_le c hFS_int
  let R : ℝ := b₁ * ∫ ω, ε * F 0 ω.1 * workloadExcess (retainedMarkedConfig F M c ω) ∂P
  have hD_eq_diff : (fun ω : CoxSampleSpace Ω_F ↦
        ε * F 0 ω.1 * workloadExcess (retainedMarkedConfig F M c ω)) =
      fun ω ↦ ε * F 0 ω.1 * retainedWorkload F M c 0 ω -
        ε * F 0 ω.1 * retainedParallelWorkload F M c 0 ω := by
    ext ω
    rw [workloadExcess_apply, retainedWorkload_zero, retainedParallelWorkload_def,
      Measure.markedShift_zero]
    ring
  have hFD_int : Integrable
      (fun ω ↦ ε * F 0 ω.1 * workloadExcess (retainedMarkedConfig F M c ω)) P :=
    (hFV_int.sub hFS_int).congr (ae_of_all _ fun ω ↦ (congrFun hD_eq_diff ω).symm)
  have hR_nonneg : 0 ≤ R := by
    refine mul_nonneg hb₁_nn (integral_nonneg_of_ae ?_)
    filter_upwards [hae_ret_intVal, hae_intVal, hae_marks, hae_fin0]
      with ω hintA ⟨_, hlocV⟩ hmarksV hfinV
    have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le ω
    have hD_nn := (workloadExcess_nonneg_of_isIntegerValued hintA
      ((reichWorkloadENN_mono hle).trans_lt hfinV) (fun L ↦ (hle _).trans_lt (hlocV _ _))
      ⟨B_max, hB_pos.le, ae_mono hle hmarksV⟩).2
    exact mul_nonneg (mul_nonneg hε (hF_nonneg _ _)) hD_nn
  have hD_hat_int :
      Integrable (fun ω : CoxSampleSpace Ω_F ↦ workloadExcess (fullMarkedConfig ω)) P := by
    have heq : (fun ω : CoxSampleSpace Ω_F ↦ workloadExcess (fullMarkedConfig ω)) =
        fun ω ↦ fullWorkload 0 ω - fullParallelWorkload 0 ω := by
      ext ω
      rw [workloadExcess_apply, fullWorkload_zero, fullParallelWorkload_def,
        Measure.markedShift_zero]
    rw [heq]
    have hV_hat : Integrable (fullWorkload 0) P := by
      simpa only [pow_one] using integrable_fullWorkload_pow
        P_F ν_B hB_pos hB_supp (mul_nonneg hε hM.le) hstab 0 1
    have hS_hat : Integrable (fullParallelWorkload 0) P := by
      have hm_Sh : Measurable (fullParallelWorkload 0 : CoxSampleSpace Ω_F → ℝ) := by
        have h : (fullParallelWorkload 0 : CoxSampleSpace Ω_F → ℝ) =
            parallelWorkload ∘ fullMarkedConfig := by
          ext ω; simp [fullParallelWorkload_def]
        rw [h]; exact measurable_parallelWorkload.comp measurable_fullMarkedConfig
      refine hV_hat.mono' hm_Sh.aestronglyMeasurable ?_
      filter_upwards [hae_intVal, hae_marks, hae_fin0] with ω ⟨hintV, hlocV⟩ hmarksV hfinV
      have hD := (workloadExcess_nonneg_of_isIntegerValued hintV hfinV (fun L ↦ hlocV _ _)
        ⟨B_max, hB_pos.le, hmarksV⟩).2
      rw [workloadExcess_apply] at hD
      rw [fullParallelWorkload_def, fullWorkload_zero, Measure.markedShift_zero,
        Real.norm_eq_abs, abs_of_nonneg (parallelWorkload_nonneg _)]
      linarith
    exact hV_hat.sub hS_hat
  have hR_upper : R ≤ (ε ^ 3 * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁)) := by
    have hint_le : (∫ ω, ε * F 0 ω.1 * workloadExcess (retainedMarkedConfig F M c ω) ∂P) ≤
        (ε * M) * ∫ ω, workloadExcess (fullMarkedConfig ω) ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_ae hFD_int (hD_hat_int.const_mul (ε * M)) ?_
      filter_upwards [hae_ret_intVal, hae_intVal, hae_marks, hae_fin0]
        with ω hintA ⟨hintV, hlocV⟩ hmarksV hfinV
      have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le ω
      have hdom := workloadExcess_thinning_bounds hle hintA hintV
        hfinV (fun L ↦ hlocV _ _) ⟨B_max, hB_pos.le, hmarksV⟩
      have hD_nn := (workloadExcess_nonneg_of_isIntegerValued hintA
        ((reichWorkloadENN_mono hle).trans_lt hfinV) (fun L ↦ (hle _).trans_lt (hlocV _ _))
        ⟨B_max, hB_pos.le, ae_mono hle hmarksV⟩).2
      exact (mul_le_mul_of_nonneg_left hdom.2.2 (mul_nonneg hε hM.le)).trans'
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF_le _ _) hε) hD_nn)
    have hmeanD := integral_fullWorkloadExcess_eq P_F ν_B hB_pos hB_supp
      (mul_nonneg hε hM.le) hstab
    calc R = b₁ * ∫ ω, ε * F 0 ω.1 * workloadExcess (retainedMarkedConfig F M c ω) ∂P := rfl
      _ ≤ b₁ * ((ε * M) * ∫ ω, workloadExcess (fullMarkedConfig ω) ∂P) :=
            mul_le_mul_of_nonneg_left hint_le hb₁_nn
      _ = (ε ^ 3 * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁)) := by
            rw [hmeanD]; dsimp [b₁, b₂]; ring
  have hsplit_int : (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) =
      (∫ ω, ε * F 0 ω.1 * retainedParallelWorkload F M c 0 ω ∂P) +
        ∫ ω, ε * F 0 ω.1 * workloadExcess (retainedMarkedConfig F M c ω) ∂P := by
    rw [← integral_add hFS_int hFD_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have h := congrFun hD_eq_diff ω
    linarith
  have heq_main :
      meanWorkload P_F ν_B F M ε c =
        (ε * (∫ ω₁, F 0 ω₁ ∂P_F) * (∫ b, b ^ 2 ∂ν_B)) / 2 +
          ε ^ 2 * secondOrderCoeff P_F ν_B F c + R := by
    dsimp only [P, a, b₁, b₂, R] at hbal hFS_eq hsplit_int ⊢
    rw [meanWorkload_def, secondOrderCoeff_def, hbal, hsplit_int, hFS_eq]
    ring
  exact ⟨R, heq_main, hR_nonneg, hR_upper⟩

end ExpansionBounded

section TruncationAndGeneral

/-- Almost surely under `coxMeasure P_F ν_B ρ`, every point `(t, b)` in `fullMarkedConfig ω`
has nonnegative mark `0 ≤ b` whenever `ν_B` is concentrated on `[0, ∞)`. -/
theorem ae_fullMarkedConfig_marks_nonneg {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ)
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) :
    ∀ᵐ ω ∂(coxMeasure P_F ν_B ρ),
      ∀ᵐ p ∂(fullMarkedConfig ω), 0 ≤ p.2 := by
  have hP := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B ρ
  let E : Set (ℝ × ℝ) := {p | ¬ (0 ≤ p.2)}
  have hE : MeasurableSet E := (measurableSet_le measurable_const measurable_snd).compl
  have h0 : ∫⁻ ω, ∫⁻ p, E.indicator 1 p ∂(fullMarkedConfig ω) ∂(coxMeasure P_F ν_B ρ) = 0 := by
    rw [hP.lintegral_lintegral_eq (measurable_one.indicator hE), lintegral_smul_measure,
      smul_eq_mul, lintegral_indicator_one hE]
    have hprod0 : (volume.prod ν_B) E = 0 := by
      have hE_eq : E = Set.univ ×ˢ {b : ℝ | ¬ (0 ≤ b)} := by
        ext ⟨t, b⟩; simp [E]
      rw [hE_eq, Measure.prod_prod, ae_iff.mp hB_nn, mul_zero]
    rw [hprod0, mul_zero]
  have hmeas : Measurable fun ω : CoxSampleSpace Ω_F ↦
      ∫⁻ p, E.indicator 1 p ∂(fullMarkedConfig ω) :=
    (Measure.measurable_lintegral (measurable_one.indicator hE)).comp measurable_fullMarkedConfig
  have hae := lintegral_eq_zero_iff hmeas |>.mp h0
  filter_upwards [hae] with ω hω
  rw [lintegral_indicator_one hE] at hω
  exact ae_iff.mpr hω

/-- Service-time distribution truncated above at level `r`: `ν_B.map (fun b ↦ min b r)`. -/
@[expose] def truncServiceMeasure (r : ℝ) (ν_B : Measure ℝ) : Measure ℝ :=
  ν_B.map (fun b ↦ min b r)

theorem truncServiceMeasure_def (r : ℝ) (ν_B : Measure ℝ) :
    truncServiceMeasure r ν_B = ν_B.map (fun b ↦ min b r) := rfl

/-- Marked point configuration with service marks truncated above at `r`:
`A.map (fun p ↦ (p.1, min p.2 r))`. -/
@[expose] def truncMarkConfig (r : ℝ) (A : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  A.map (fun p : ℝ × ℝ ↦ (p.1, min p.2 r))

theorem measurable_truncMarkConfig (r : ℝ) : Measurable (truncMarkConfig r) :=
  Measure.measurable_map _ (measurable_fst.prodMk (measurable_snd.min measurable_const))

theorem reichWorkloadENN_truncMarkConfig_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (A : Measure (ℝ × ℝ)) :
    reichWorkloadENN (truncMarkConfig r₁ A) ≤ reichWorkloadENN (truncMarkConfig r₂ A) := by
  rw [reichWorkloadENN_apply, reichWorkloadENN_apply]
  refine iSup_mono fun u ↦ tsub_le_tsub_right ?_ _
  rw [ennrealWorkIoc_apply, ennrealWorkIoc_apply]
  dsimp [truncMarkConfig]
  rw [setLIntegral_map (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)
      (g := fun p : ℝ × ℝ ↦ (p.1, min p.2 r₁))
      (measurableSet_Ioc.prod MeasurableSet.univ)
      (ENNReal.measurable_ofReal.comp measurable_snd)
      (measurable_fst.prodMk (measurable_snd.min measurable_const)),
    setLIntegral_map (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)
      (g := fun p : ℝ × ℝ ↦ (p.1, min p.2 r₂))
      (measurableSet_Ioc.prod MeasurableSet.univ)
      (ENNReal.measurable_ofReal.comp measurable_snd)
      (measurable_fst.prodMk (measurable_snd.min measurable_const))]
  refine setLIntegral_mono' (measurableSet_Ioc.prod MeasurableSet.univ) fun p _ ↦ ?_
  exact ENNReal.ofReal_le_ofReal (min_le_min_left p.2 hr)

theorem iSup_reichWorkloadENN_truncMarkConfig (A : Measure (ℝ × ℝ))
    (hmarks : ∀ᵐ p ∂A, 0 ≤ p.2) :
    (⨆ n : ℕ, reichWorkloadENN (truncMarkConfig ((n + 1 : ℕ) : ℝ) A)) =
      reichWorkloadENN A := by
  have heq_n (n : ℕ) :
      reichWorkloadENN (truncMarkConfig ((n + 1 : ℕ) : ℝ) A) =
        ⨆ u : ℝ≥0,
          (∫⁻ p in Set.Ioc (-↑u) 0 ×ˢ Set.univ,
            ENNReal.ofReal (min p.2 ((n + 1 : ℕ) : ℝ)) ∂A) - ENNReal.ofReal ↑u := by
    rw [reichWorkloadENN_apply]
    refine iSup_congr fun u ↦ ?_
    rw [ennrealWorkIoc_apply]
    dsimp [truncMarkConfig]
    rw [setLIntegral_map (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)
      (g := fun p : ℝ × ℝ ↦ (p.1, min p.2 ((n + 1 : ℕ) : ℝ)))
      (measurableSet_Ioc.prod MeasurableSet.univ)
      (ENNReal.measurable_ofReal.comp measurable_snd)
      (measurable_fst.prodMk (measurable_snd.min measurable_const))]
    rfl
  simp_rw [heq_n]
  rw [reichWorkloadENN_apply, iSup_comm]
  refine iSup_congr fun u ↦ ?_
  have hmono : Monotone fun (n : ℕ) (p : ℝ × ℝ) ↦
      ENNReal.ofReal (min p.2 ((n + 1 : ℕ) : ℝ)) := by
    intro m n hmn p
    exact ENNReal.ofReal_le_ofReal
      (min_le_min_left p.2 (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hm_n (n : ℕ) : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (min p.2 ((n + 1 : ℕ) : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.min measurable_const)
  have hsup_int :
      (⨆ n : ℕ, ∫⁻ p in Set.Ioc (-↑u) 0 ×ˢ Set.univ,
        ENNReal.ofReal (min p.2 ((n + 1 : ℕ) : ℝ)) ∂A) =
      ennrealWorkIoc A (-↑u) 0 := by
    rw [← lintegral_iSup hm_n hmono, ennrealWorkIoc_apply]
    refine setLIntegral_congr_fun_ae (measurableSet_Ioc.prod MeasurableSet.univ) ?_
    filter_upwards [hmarks] with p hp _
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · obtain ⟨n, hn⟩ := exists_nat_ge p.2
      have hle : p.2 ≤ ((n + 1 : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.le_succ n)
      calc ENNReal.ofReal p.2
          = ENNReal.ofReal (min p.2 ((n + 1 : ℕ) : ℝ)) := by rw [min_eq_left hle]
        _ ≤ ⨆ k : ℕ, ENNReal.ofReal (min p.2 ((k + 1 : ℕ) : ℝ)) :=
              le_iSup (f := fun k : ℕ ↦ ENNReal.ofReal (min p.2 ((k + 1 : ℕ) : ℝ))) n
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ tsub_le_tsub_right ?_ _
    rw [← hsup_int]
    exact le_iSup (f := fun k : ℕ ↦ ∫⁻ p in Set.Ioc (-↑u) 0 ×ˢ Set.univ,
      ENNReal.ofReal (min p.2 ((k + 1 : ℕ) : ℝ)) ∂A) n
  · rw [← hsup_int, ENNReal.iSup_sub]

theorem map_coxRawIntensity_trunc (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ r : ℝ) :
    (coxRawIntensity ν_B ρ).map (fun q : (ℝ × ℝ) × ℝ≥0 ↦ ((q.1.1, min q.1.2 r), q.2)) =
      coxRawIntensity (truncServiceMeasure r ν_B) ρ := by
  rw [coxRawIntensity_def, coxRawIntensity_def]
  unfold truncServiceMeasure
  have hm1 : Measurable fun b : ℝ ↦ min b r := measurable_id.min measurable_const
  have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1, min p.2 r) :=
    measurable_fst.prodMk (measurable_snd.min measurable_const)
  have h1 : (volume.prod ν_B).map (fun p : ℝ × ℝ ↦ (p.1, min p.2 r)) =
      volume.prod (ν_B.map fun b ↦ min b r) := by
    have heq : (fun p : ℝ × ℝ ↦ (p.1, min p.2 r)) = Prod.map id (fun b : ℝ ↦ min b r) := rfl
    rw [heq, ← Measure.map_prod_map volume ν_B measurable_id hm1, Measure.map_id]
  have h2 : (ENNReal.ofReal ρ • (volume.prod ν_B)).map (fun p : ℝ × ℝ ↦ (p.1, min p.2 r)) =
      ENNReal.ofReal ρ • (volume.prod (ν_B.map fun b ↦ min b r)) := by
    rw [Measure.map_smul, h1]
    exact hm2.aemeasurable
  have : Fact (ENNReal.ofReal ρ ≠ ⊤) := ⟨ENNReal.ofReal_ne_top⟩
  have heq3 : (fun q : (ℝ × ℝ) × ℝ≥0 ↦ ((q.1.1, min q.1.2 r), q.2)) =
      Prod.map (fun p : ℝ × ℝ ↦ (p.1, min p.2 r)) id := rfl
  rw [heq3, ← Measure.map_prod_map (ENNReal.ofReal ρ • (volume.prod ν_B)) TauCeti.nnvolume
    hm2 measurable_id, h2, Measure.map_id]

theorem isProbabilityMeasure_truncServiceMeasure (r : ℝ) (ν_B : Measure ℝ)
    [IsProbabilityMeasure ν_B] :
    IsProbabilityMeasure (truncServiceMeasure r ν_B) :=
  ⟨by
    rw [truncServiceMeasure,
      Measure.map_apply (f := fun b : ℝ ↦ min b r)
        (measurable_id.min measurable_const) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

local instance instIsProbTruncService (r : ℝ) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] :
    IsProbabilityMeasure (truncServiceMeasure r ν_B) :=
  isProbabilityMeasure_truncServiceMeasure r ν_B

theorem identDistrib_trunc_fullMarkedConfig {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ r : ℝ) :
    IdentDistrib
      (fun ω : CoxSampleSpace Ω_F ↦ truncMarkConfig r (fullMarkedConfig ω))
      (fullMarkedConfig : CoxSampleSpace Ω_F → Measure (ℝ × ℝ))
      (coxMeasure P_F ν_B ρ) (coxMeasure P_F (truncServiceMeasure r ν_B) ρ) := by
  let tr : (ℝ × ℝ) × ℝ≥0 → (ℝ × ℝ) × ℝ≥0 := fun q ↦ ((q.1.1, min q.1.2 r), q.2)
  have hm_tr : Measurable tr :=
    (measurable_fst.fst.prodMk (measurable_fst.snd.min measurable_const)).prodMk measurable_snd
  have hraw_map : ((coxRawIntensity ν_B ρ).poissonLaw).map (Measure.map tr) =
      (coxRawIntensity (truncServiceMeasure r ν_B) ρ).poissonLaw := by
    have hP0 := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (coxRawIntensity ν_B ρ)
    have hP1 := hP0.map hm_tr
    rw [map_coxRawIntensity_trunc] at hP1
    simpa only [id_eq, Measure.map_id] using
      (hP1.identDistrib (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _)).map_eq
  have hp1 : MeasurePreserving (Prod.snd : CoxSampleSpace Ω_F → Measure ((ℝ × ℝ) × ℝ≥0))
      (coxMeasure P_F ν_B ρ) (coxRawIntensity ν_B ρ).poissonLaw :=
    MeasureTheory.measurePreserving_snd
  have hp2 : MeasurePreserving (Prod.snd : CoxSampleSpace Ω_F → Measure ((ℝ × ℝ) × ℝ≥0))
      (coxMeasure P_F (truncServiceMeasure r ν_B) ρ)
      (coxRawIntensity (truncServiceMeasure r ν_B) ρ).poissonLaw :=
    MeasureTheory.measurePreserving_snd
  let g_raw : Measure ((ℝ × ℝ) × ℝ≥0) → Measure (ℝ × ℝ) := fun ξ ↦
    (ξ.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst
  have hg_raw : Measurable g_raw := by
    have hA : MeasurableSet {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1} :=
      measurableSet_le measurable_snd.coe_nnreal_ennreal measurable_const
    exact (Measure.measurable_map Prod.fst measurable_fst).comp
      (Measure.measurable_measure.mpr fun E hE ↦ by
        simpa only [Measure.restrict_apply hE, Function.comp_def] using
          Measure.measurable_coe (hE.inter hA))
  refine {
    aemeasurable_fst :=
      ((measurable_truncMarkConfig r).comp measurable_fullMarkedConfig).aemeasurable
    aemeasurable_snd := measurable_fullMarkedConfig.aemeasurable
    map_eq := ?_
  }
  have hf1 : (fun ω : CoxSampleSpace Ω_F ↦ truncMarkConfig r (fullMarkedConfig ω)) =
      (g_raw ∘ Measure.map tr) ∘ Prod.snd := by
    ext ω E hE
    dsimp [truncMarkConfig, fullMarkedConfig, g_raw, Function.comp_def]
    have hpre : tr ⁻¹' {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1} =
        {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1} := by
      ext q; simp [tr]
    rw [Measure.map_apply (measurable_fst.prodMk (measurable_snd.min measurable_const)) hE,
      Measure.map_apply measurable_fst
        ((measurable_fst.prodMk (measurable_snd.min measurable_const)) hE),
      Measure.restrict_apply
        (measurable_fst ((measurable_fst.prodMk (measurable_snd.min measurable_const)) hE)),
      Measure.map_apply measurable_fst hE,
      Measure.restrict_apply (measurable_fst hE),
      Measure.map_apply hm_tr ((measurable_fst hE).inter
        (measurableSet_le measurable_snd.coe_nnreal_ennreal measurable_const)),
      Set.preimage_inter, hpre]
    rfl
  have hf2 : (fullMarkedConfig : CoxSampleSpace Ω_F → Measure (ℝ × ℝ)) = g_raw ∘ Prod.snd := by
    ext ω; simp [fullMarkedConfig, g_raw]
  have hm_map_tr : Measurable (fun μ : Measure ((ℝ × ℝ) × ℝ≥0) ↦ Measure.map tr μ) :=
    Measure.measurable_map tr hm_tr
  rw [hf1, hf2,
    ← Measure.map_map (hg_raw.comp hm_map_tr) measurable_snd,
    ← Measure.map_map hg_raw measurable_snd, hp1.map_eq, hp2.map_eq,
    ← Measure.map_map hg_raw hm_map_tr, hraw_map]

theorem identDistrib_pair_trunc_retainedMarkedConfig {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ)
    {F : ℝ → Ω_F → ℝ} (hF_meas : Measurable (Function.uncurry F))
    {M : ℝ} (hM : 0 < M) (hF_le : ∀ t ω, F t ω ≤ M) (c r : ℝ) :
    IdentDistrib
      (fun ω : CoxSampleSpace Ω_F ↦ (ω.1, truncMarkConfig r (retainedMarkedConfig F M c ω)))
      (fun ω : CoxSampleSpace Ω_F ↦ (ω.1, retainedMarkedConfig F M c ω))
      (coxMeasure P_F ν_B ρ) (coxMeasure P_F (truncServiceMeasure r ν_B) ρ) := by
  let tr : (ℝ × ℝ) × ℝ≥0 → (ℝ × ℝ) × ℝ≥0 := fun q ↦ ((q.1.1, min q.1.2 r), q.2)
  have hm_tr : Measurable tr :=
    (measurable_fst.fst.prodMk (measurable_fst.snd.min measurable_const)).prodMk measurable_snd
  have hraw_map : ((coxRawIntensity ν_B ρ).poissonLaw).map (Measure.map tr) =
      (coxRawIntensity (truncServiceMeasure r ν_B) ρ).poissonLaw := by
    have hP0 := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (coxRawIntensity ν_B ρ)
    have hP1 := hP0.map hm_tr
    rw [map_coxRawIntensity_trunc] at hP1
    simpa only [id_eq, Measure.map_id] using
      (hP1.identDistrib (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _)).map_eq
  let ψ : CoxSampleSpace Ω_F → CoxSampleSpace Ω_F := fun ω ↦ (ω.1, ω.2.map tr)
  have hψ_meas : Measurable ψ :=
    measurable_fst.prodMk ((Measure.measurable_map tr hm_tr).comp measurable_snd)
  have hψ_mp : MeasurePreserving ψ
      (coxMeasure P_F ν_B ρ) (coxMeasure P_F (truncServiceMeasure r ν_B) ρ) := by
    have hprod : (coxMeasure P_F ν_B ρ).map ψ =
        P_F.prod (coxRawIntensity (truncServiceMeasure r ν_B) ρ).poissonLaw := by
      have hψ_eq : ψ = Prod.map id (Measure.map tr) := rfl
      rw [coxMeasure_def, hψ_eq, ← Measure.map_prod_map P_F (coxRawIntensity ν_B ρ).poissonLaw
        measurable_id (Measure.measurable_map tr hm_tr),
        Measure.map_id, hraw_map]
    exact ⟨hψ_meas, hprod⟩
  have hcomp :
      (fun ω : CoxSampleSpace Ω_F ↦ (ω.1, truncMarkConfig r (retainedMarkedConfig F M c ω))) =
      (fun ω : CoxSampleSpace Ω_F ↦ (ω.1, retainedMarkedConfig F M c ω)) ∘ ψ := by
    funext ω
    refine Prod.ext rfl ?_
    ext E hE
    dsimp [truncMarkConfig, ψ, Function.comp_def]
    rw [retainedMarkedConfig_def, retainedMarkedConfig_def]
    have hpre : tr ⁻¹' {p : (ℝ × ℝ) × ℝ≥0 |
        (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (F (c * p.1.1) ω.1 / M)} =
        {p : (ℝ × ℝ) × ℝ≥0 |
        (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (F (c * p.1.1) ω.1 / M)} := by
      ext q; simp [tr]
    have hA : MeasurableSet {p : (ℝ × ℝ) × ℝ≥0 |
        (p.2 : ℝ≥0∞) ≤ ENNReal.ofReal (F (c * p.1.1) ω.1 / M)} :=
      measurableSet_le measurable_snd.coe_nnreal_ennreal
        (ENNReal.measurable_ofReal.comp ((hF_meas.comp
          ((measurable_const.mul measurable_fst.fst).prodMk measurable_const)).div_const M))
    rw [Measure.map_apply
          (measurable_fst.prodMk (measurable_snd.min measurable_const)) hE,
        Measure.map_apply measurable_fst
          ((measurable_fst.prodMk (measurable_snd.min measurable_const)) hE),
        Measure.restrict_apply
          (measurable_fst
            ((measurable_fst.prodMk (measurable_snd.min measurable_const)) hE)),
        Measure.map_apply measurable_fst hE,
        Measure.restrict_apply (measurable_fst hE),
        Measure.map_apply hm_tr ((measurable_fst hE).inter hA),
        Set.preimage_inter, hpre]
    rfl
  rw [hcomp]
  have hm_pair : AEMeasurable
      (fun ω : CoxSampleSpace Ω_F ↦ (ω.1, retainedMarkedConfig F M c ω))
      (coxMeasure P_F (truncServiceMeasure r ν_B) ρ) :=
    measurable_fst.aemeasurable.prodMk
      (aemeasurable_retainedMarkedConfig P_F (truncServiceMeasure r ν_B) ρ hF_meas hM hF_le c)
  have hm_pair' : AEMeasurable
      (fun ω : CoxSampleSpace Ω_F ↦ (ω.1, retainedMarkedConfig F M c ω))
      ((coxMeasure P_F ν_B ρ).map ψ) := by
    rw [hψ_mp.map_eq]
    exact hm_pair
  exact {
    aemeasurable_fst := hm_pair'.comp_measurable hψ_meas
    aemeasurable_snd := hm_pair
    map_eq := by
      rw [← AEMeasurable.map_map_of_aemeasurable hm_pair' hψ_meas.aemeasurable, hψ_mp.map_eq]
  }

theorem identDistrib_trunc_retainedMarkedConfig {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] (ρ : ℝ)
    {F : ℝ → Ω_F → ℝ} (hF_meas : Measurable (Function.uncurry F))
    {M : ℝ} (hM : 0 < M) (hF_le : ∀ t ω, F t ω ≤ M) (c r : ℝ) :
    IdentDistrib
      (fun ω : CoxSampleSpace Ω_F ↦ truncMarkConfig r (retainedMarkedConfig F M c ω))
      (retainedMarkedConfig F M c : CoxSampleSpace Ω_F → Measure (ℝ × ℝ))
      (coxMeasure P_F ν_B ρ) (coxMeasure P_F (truncServiceMeasure r ν_B) ρ) :=
  (identDistrib_pair_trunc_retainedMarkedConfig P_F ν_B ρ hF_meas hM hF_le c r).comp
    measurable_snd

/-- Uniform second-order workload expansion (`\label{thm:expansion}`, `\eqref{eq:expansion}`,
`\eqref{eq:remainder}`) under only a finite second service moment `b₂ = 𝔼[B²] < ∞`. -/
theorem workloadExpansion {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) :
    ∃ R : ℝ,
      meanWorkload P_F ν_B F M ε c =
        (ε * (∫ ω₁, F 0 ω₁ ∂P_F) * (∫ b, b ^ 2 ∂ν_B)) / 2 +
          ε ^ 2 * secondOrderCoeff P_F ν_B F c + R ∧
      0 ≤ R ∧
      R ≤ (ε ^ 3 * M ^ 3 * (∫ b, b ∂ν_B) ^ 2 * (∫ b, b ^ 2 ∂ν_B)) /
            (2 * (1 - ε * M * (∫ b, b ∂ν_B))) := by
  let P := coxMeasure P_F ν_B (ε * M)
  let a : ℝ := ∫ ω₁, F 0 ω₁ ∂P_F
  let b₁ : ℝ := ∫ b, b ∂ν_B
  let b₂ : ℝ := ∫ b, b ^ 2 ∂ν_B
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  have hb₂_nn : 0 ≤ b₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hk_int := integrableOn_serviceResidualKernel hB_nn hb₂_int
  let r (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)
  let ν_n (n : ℕ) : Measure ℝ := truncServiceMeasure (r n) ν_B
  have hm_min (n : ℕ) : Measurable (fun b : ℝ ↦ min b (r n)) := measurable_id.min measurable_const
  have hr_pos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hsupp_n (n : ℕ) : ∀ᵐ b ∂(ν_n n), b ∈ Set.Icc (0 : ℝ) (r n) := by
    dsimp [ν_n, truncServiceMeasure]
    refine (ae_map_iff (hm_min n).aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [hB_nn] with b hb
    exact ⟨le_min hb (hr_pos n).le, min_le_right _ _⟩
  have hb₁_n_le (n : ℕ) : (∫ b, b ∂(ν_n n)) ≤ b₁ := by
    dsimp [ν_n, truncServiceMeasure]
    have h1 := integral_map (μ := ν_B) (hm_min n).aemeasurable measurable_id.aestronglyMeasurable
    dsimp only [id_eq] at h1
    rw [h1]
    exact integral_mono_ae ((hb₁_int.norm.add (integrable_const (r n))).mono'
      (hm_min n).aestronglyMeasurable
      (hB_nn.mono fun b hb ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hb (hr_pos n).le)]
        exact (min_le_left _ _).trans
          ((le_abs_self b).trans (le_add_of_nonneg_right (hr_pos n).le))))
      hb₁_int (ae_of_all _ fun b ↦ min_le_left _ _)
  have hstab_n (n : ℕ) : ε * M * (∫ b, b ∂(ν_n n)) < 1 :=
    (mul_le_mul_of_nonneg_left (hb₁_n_le n) (mul_nonneg hε hM.le)).trans_lt hstab
  -- Convergence of moments `b_{1,n} → b₁`, `b_{2,n} → b₂`, and `A_{B ∧ n}(c) → A_B(c)`.
  have hb₁_tendsto : Tendsto (fun n : ℕ ↦ ∫ b, b ∂(ν_n n)) atTop (𝓝 b₁) := by
    have heq (n : ℕ) : (∫ b, b ∂(ν_n n)) = ∫ b, min b (r n) ∂ν_B := by
      dsimp [ν_n, truncServiceMeasure]
      exact integral_map (hm_min n).aemeasurable measurable_id.aestronglyMeasurable
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun b ↦ |b|)
      (fun n ↦ (hm_min n).aestronglyMeasurable)
      hb₁_int.norm
      (fun n ↦ hB_nn.mono fun b hb ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hb (hr_pos n).le)]
        exact (min_le_left _ _).trans (le_abs_self b))
      (hB_nn.mono fun b _ ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : b ≤ r n := hN.trans (by dsimp [r]; exact_mod_cast Nat.le_add_right_of_le hn)
    exact min_eq_left hle
  have hb₂_tendsto : Tendsto (fun n : ℕ ↦ ∫ b, b ^ 2 ∂(ν_n n)) atTop (𝓝 b₂) := by
    have heq (n : ℕ) : (∫ b, b ^ 2 ∂(ν_n n)) = ∫ b, (min b (r n)) ^ 2 ∂ν_B := by
      dsimp [ν_n, truncServiceMeasure]
      exact integral_map (hm_min n).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun b ↦ b ^ 2)
      (fun n ↦ ((hm_min n).pow_const 2).aestronglyMeasurable)
      hb₂_int
      (fun n ↦ hB_nn.mono fun b hb ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_min hb (hr_pos n).le) (min_le_left _ _) 2)
      (hB_nn.mono fun b _ ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : b ≤ r n := hN.trans (by dsimp [r]; exact_mod_cast Nat.le_add_right_of_le hn)
    rw [min_eq_left hle]
  have hk_n_le (n : ℕ) (u : ℝ) :
      serviceResidualKernel (ν_n n) u ≤ serviceResidualKernel ν_B u := by
    rw [serviceResidualKernel_apply, serviceResidualKernel_apply]
    dsimp [ν_n, truncServiceMeasure]
    have h1 := integral_map (μ := ν_B) (f := fun b : ℝ ↦ max 0 (b - u)) (hm_min n).aemeasurable
      (measurable_const.max (measurable_id.sub measurable_const)).aestronglyMeasurable
    rw [h1]
    refine integral_mono_ae
      ((integrable_max_zero_sub hb₁_int u).mono'
        (measurable_const.max ((hm_min n).sub measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun b ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le_max_left 0 (sub_le_sub_right (min_le_left _ _) u)))
      (integrable_max_zero_sub hb₁_int u)
      (ae_of_all _ fun b ↦ max_le_max_left 0 (sub_le_sub_right (min_le_left _ _) u))
  have hk_n_tendsto (u : ℝ) :
      Tendsto (fun n : ℕ ↦ serviceResidualKernel (ν_n n) u) atTop
        (𝓝 (serviceResidualKernel ν_B u)) := by
    have heq (n : ℕ) : serviceResidualKernel (ν_n n) u = ∫ b, max 0 (min b (r n) - u) ∂ν_B := by
      rw [serviceResidualKernel_apply]
      dsimp [ν_n, truncServiceMeasure]
      exact integral_map (hm_min n).aemeasurable
        (measurable_const.max (measurable_id.sub measurable_const)).aestronglyMeasurable
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun b ↦ max 0 (b - u))
      (fun n ↦ (measurable_const.max ((hm_min n).sub measurable_const)).aestronglyMeasurable)
      (integrable_max_zero_sub hb₁_int u)
      (fun n ↦ ae_of_all _ fun b ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le_max_left 0 (sub_le_sub_right (min_le_left _ _) u))
      (ae_of_all _ fun b ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : b ≤ r n := hN.trans (by dsimp [r]; exact_mod_cast Nat.le_add_right_of_le hn)
    rw [min_eq_left hle]
  have hm_corr : Measurable fun u : ℝ ↦ ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F := by
    have hm_pair : Measurable fun q : ℝ × Ω_F ↦ F 0 q.2 * F (-c * q.1) q.2 :=
      ((hF_stat.measurable_eval 0).comp measurable_snd).mul
        (hF_stat.measurable.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
    exact hm_pair.stronglyMeasurable.integral_prod_right'.measurable
  have hA_tendsto :
      Tendsto (fun n : ℕ ↦ secondOrderCoeff P_F (ν_n n) F c) atTop
        (𝓝 (secondOrderCoeff P_F ν_B F c)) := by
    dsimp [secondOrderCoeff]
    refine hb₁_tendsto.mul ?_
    refine tendsto_integral_of_dominated_convergence
      (fun u ↦ M ^ 2 * serviceResidualKernel ν_B u)
      (fun n ↦ ((measurable_serviceResidualKernel (ν_n n)).mul hm_corr).aestronglyMeasurable)
      (hk_int.const_mul (M ^ 2))
      (fun n ↦ ae_of_all _ fun u ↦ ?_)
      (ae_of_all _ fun u ↦ (hk_n_tendsto u).mul_const _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (serviceResidualKernel_nonneg _ _),
      abs_of_nonneg (integral_nonneg fun ω₁ ↦ mul_nonneg (hF_nonneg _ _) (hF_nonneg _ _))]
    have hcorr_le : (∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F) ≤ M ^ 2 := by
      have h1 : (∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F) ≤ ∫ _ : Ω_F, M ^ 2 ∂P_F := by
        refine integral_mono_of_nonneg
          (ae_of_all _ fun ω₁ ↦ mul_nonneg (hF_nonneg _ _) (hF_nonneg _ _))
          (integrable_const (M ^ 2))
          (ae_of_all _ fun ω₁ ↦ by
            have h0_nn := hF_nonneg 0 ω₁
            have h0_le := hF_le 0 ω₁
            have hu_nn := hF_nonneg (-c * u) ω₁
            have hu_le := hF_le (-c * u) ω₁
            nlinarith)
      simpa using h1
    calc serviceResidualKernel (ν_n n) u * (∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F)
        ≤ serviceResidualKernel ν_B u * M ^ 2 :=
          mul_le_mul (hk_n_le n u) hcorr_le
            (integral_nonneg fun ω₁ ↦ mul_nonneg (hF_nonneg _ _) (hF_nonneg _ _))
            (serviceResidualKernel_nonneg ν_B u)
      _ = M ^ 2 * serviceResidualKernel ν_B u := mul_comm _ _
  -- Monotone convergence of `meanWorkload P_F (ν_n n) F M ε c → meanWorkload P_F ν_B F M ε c`.
  have hae_marks_V := ae_fullMarkedConfig_marks_nonneg P_F ν_B (ε * M) hB_nn
  have hV_hat_lint :
      (∫⁻ ω, reichWorkloadENN (fullMarkedConfig ω) ∂P) =
        ENNReal.ofReal ((ε * M * b₂) / (2 * (1 - ε * M * b₁))) := by
    have hmono : Monotone fun (n : ℕ) (ω : CoxSampleSpace Ω_F) ↦
        reichWorkloadENN (truncMarkConfig (r n) (fullMarkedConfig ω)) := by
      intro m n hmn ω
      exact reichWorkloadENN_truncMarkConfig_mono
        (by dsimp [r]; exact_mod_cast Nat.add_le_add_right hmn 1) _
    have hm_n (n : ℕ) : Measurable fun ω : CoxSampleSpace Ω_F ↦
        reichWorkloadENN (truncMarkConfig (r n) (fullMarkedConfig ω)) :=
      measurable_reichWorkloadENN.comp
        ((measurable_truncMarkConfig (r n)).comp measurable_fullMarkedConfig)
    have hsup_ae : ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ reichWorkloadENN (truncMarkConfig (r n) (fullMarkedConfig ω)))
          atTop (𝓝 (reichWorkloadENN (fullMarkedConfig ω))) := by
      filter_upwards [hae_marks_V] with ω hmarks
      rw [← iSup_reichWorkloadENN_truncMarkConfig (fullMarkedConfig ω) hmarks]
      exact tendsto_atTop_iSup fun m n hmn ↦ hmono hmn ω
    have hterm_n (n : ℕ) :
        (∫⁻ ω, reichWorkloadENN (truncMarkConfig (r n) (fullMarkedConfig ω)) ∂P) =
          ENNReal.ofReal ((ε * M * (∫ b, b ^ 2 ∂(ν_n n))) /
            (2 * (1 - ε * M * (∫ b, b ∂(ν_n n))))) := by
      have hid := identDistrib_trunc_fullMarkedConfig P_F ν_B (ε * M) (r n)
      have hl := (hid.comp measurable_reichWorkloadENN).lintegral_eq
      dsimp [Function.comp_def] at hl
      refine hl.trans ?_
      let Pn := coxMeasure P_F (ν_n n) (ε * M)
      have hpk := integral_fullWorkload_eq_pk P_F (ν_n n) (hr_pos n) (hsupp_n n)
        (mul_nonneg hε hM.le) (hstab_n n)
      have hae_fin_n := ae_reichWorkloadENN_fullMarkedConfig_lt_top
        P_F (ν_n n) (hr_pos n) (hsupp_n n) (mul_nonneg hε hM.le) (hstab_n n)
      have hV_int_n : Integrable (fullWorkload 0) Pn := by
        simpa only [pow_one] using integrable_fullWorkload_pow
          P_F (ν_n n) (hr_pos n) (hsupp_n n) (mul_nonneg hε hM.le) (hstab_n n) 0 1
      rw [← hpk, ofReal_integral_eq_lintegral_ofReal hV_int_n
        (ae_of_all _ fun ω ↦ fullWorkload_nonneg 0 ω)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_fin_n] with ω hfin
      rw [fullWorkload_zero, reichWorkload_apply, ENNReal.ofReal_toReal hfin.ne]
    have hlim_rhs :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((ε * M * (∫ b, b ^ 2 ∂(ν_n n))) /
            (2 * (1 - ε * M * (∫ b, b ∂(ν_n n)))))) atTop
          (𝓝 (ENNReal.ofReal ((ε * M * b₂) / (2 * (1 - ε * M * b₁))))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine ((tendsto_const_nhds.mul hb₂_tendsto).div
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hb₁_tendsto)))
        ?_).congr fun _ ↦ rfl
      have hden_pos : 0 < 1 - ε * M * b₁ := sub_pos.mpr hstab
      positivity
    exact tendsto_nhds_unique
      (lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hm_n n).aemeasurable)
        (ae_of_all _ fun ω m n hmn ↦ hmono hmn ω) hsup_ae)
      (hlim_rhs.congr fun n ↦ (hterm_n n).symm)
  have hae_fin_V : ∀ᵐ ω ∂P, reichWorkloadENN (retainedMarkedConfig F M c ω) < ⊤ := by
    have hae_full : ∀ᵐ ω ∂P, reichWorkloadENN (fullMarkedConfig ω) < ⊤ := by
      refine ae_lt_top (measurable_reichWorkloadENN.comp measurable_fullMarkedConfig) ?_
      rw [hV_hat_lint]; exact ENNReal.ofReal_ne_top
    filter_upwards [hae_full] with ω hfin
    exact (reichWorkloadENN_mono
      (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω)).trans_lt hfin
  have hw_tendsto :
      Tendsto (fun n : ℕ ↦ meanWorkload P_F (ν_n n) F M ε c) atTop
        (𝓝 (meanWorkload P_F ν_B F M ε c)) := by
    have hmono : Monotone fun (n : ℕ) (ω : CoxSampleSpace Ω_F) ↦
        reichWorkloadENN (truncMarkConfig (r n) (retainedMarkedConfig F M c ω)) := by
      intro m n hmn ω
      exact reichWorkloadENN_truncMarkConfig_mono
        (by dsimp [r]; exact_mod_cast Nat.add_le_add_right hmn 1) _
    have hm_n (n : ℕ) : AEMeasurable (fun ω : CoxSampleSpace Ω_F ↦
        reichWorkloadENN (truncMarkConfig (r n) (retainedMarkedConfig F M c ω))) P :=
      measurable_reichWorkloadENN.comp_aemeasurable
        ((measurable_truncMarkConfig (r n)).comp_aemeasurable
          (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c))
    have hsup_ae : ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦
            reichWorkloadENN (truncMarkConfig (r n) (retainedMarkedConfig F M c ω)))
          atTop (𝓝 (reichWorkloadENN (retainedMarkedConfig F M c ω))) := by
      filter_upwards [hae_marks_V] with ω hmarks
      have hmarksA : ∀ᵐ p ∂(retainedMarkedConfig F M c ω), 0 ≤ p.2 :=
        ae_mono (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω) hmarks
      rw [← iSup_reichWorkloadENN_truncMarkConfig (retainedMarkedConfig F M c ω) hmarksA]
      exact tendsto_atTop_iSup fun m n hmn ↦ hmono hmn ω
    have hterm_n (n : ℕ) :
        (∫⁻ ω, reichWorkloadENN (truncMarkConfig (r n) (retainedMarkedConfig F M c ω)) ∂P) =
          ENNReal.ofReal (meanWorkload P_F (ν_n n) F M ε c) := by
      have hid := identDistrib_trunc_retainedMarkedConfig
        P_F ν_B (ε * M) hF_stat.measurable hM hF_le c (r n)
      have hl := (hid.comp measurable_reichWorkloadENN).lintegral_eq
      dsimp [Function.comp_def] at hl
      refine hl.trans ?_
      let Pn := coxMeasure P_F (ν_n n) (ε * M)
      have hV_int_n : Integrable (retainedWorkload F M c 0) Pn := by
        simpa only [pow_one] using integrable_retainedWorkload_pow
          P_F (ν_n n) (hr_pos n) (hsupp_n n) hε hM (hstab_n n) hF_stat.measurable hF_le c 0 1
      have hae_fin_n : ∀ᵐ ω ∂Pn, reichWorkloadENN (retainedMarkedConfig F M c ω) < ⊤ := by
        filter_upwards [ae_reichWorkloadENN_fullMarkedConfig_lt_top
          P_F (ν_n n) (hr_pos n) (hsupp_n n) (mul_nonneg hε hM.le) (hstab_n n)] with ω hfin
        exact (reichWorkloadENN_mono
          (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω)).trans_lt hfin
      rw [meanWorkload_def, ofReal_integral_eq_lintegral_ofReal hV_int_n
        (ae_of_all _ fun ω ↦ retainedWorkload_nonneg F M c 0 ω)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_fin_n] with ω hfin
      rw [retainedWorkload_zero, reichWorkload_apply, ENNReal.ofReal_toReal hfin.ne]
    have hlim_lhs :
        (∫⁻ ω, reichWorkloadENN (retainedMarkedConfig F M c ω) ∂P) =
          ENNReal.ofReal (meanWorkload P_F ν_B F M ε c) := by
      have hV_le_hat :
          (∫⁻ ω, reichWorkloadENN (retainedMarkedConfig F M c ω) ∂P) ≤
            ∫⁻ ω, reichWorkloadENN (fullMarkedConfig ω) ∂P :=
        lintegral_mono fun ω ↦
          reichWorkloadENN_mono (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω)
      have hV_ne_top : (∫⁻ ω, reichWorkloadENN (retainedMarkedConfig F M c ω) ∂P) ≠ ⊤ :=
        ((hV_le_hat.trans_eq hV_hat_lint).trans_lt ENNReal.ofReal_lt_top).ne
      have hV_int : Integrable (retainedWorkload F M c 0) P := by
        refine ⟨((measurable_reichWorkloadAt 0).comp_aemeasurable
          (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M)
            hF_stat.measurable hM hF_le c)).aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        have heq_n : (∫⁻ ω, ‖retainedWorkload F M c 0 ω‖ₑ ∂P) =
            ∫⁻ ω, reichWorkloadENN (retainedMarkedConfig F M c ω) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_fin_V] with ω hfin
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (retainedWorkload_nonneg F M c 0 ω),
            retainedWorkload_zero, reichWorkload_apply, ENNReal.ofReal_toReal hfin.ne]
        rw [heq_n]
        exact lt_top_iff_ne_top.mpr hV_ne_top
      rw [meanWorkload_def, ofReal_integral_eq_lintegral_ofReal hV_int
        (ae_of_all _ fun ω ↦ retainedWorkload_nonneg F M c 0 ω)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_fin_V] with ω hfin
      rw [retainedWorkload_zero, reichWorkload_apply, ENNReal.ofReal_toReal hfin.ne]
    have ht := lintegral_tendsto_of_tendsto_of_monotone hm_n
      (ae_of_all _ fun ω m n hmn ↦ hmono hmn ω) hsup_ae
    simp_rw [hterm_n] at ht
    rw [hlim_lhs] at ht
    have ht2 := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp ht
    have hmw_nn : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        0 ≤ meanWorkload P_F ν F M ε c := fun ν _ ↦
      integral_nonneg (retainedWorkload_nonneg F M c 0)
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hmw_nn _)] using ht2
  -- Pass to the limit in `workloadExpansion_bounded` for `ν_n`.
  let R : ℝ :=
    meanWorkload P_F ν_B F M ε c - (ε * a * b₂) / 2 - ε ^ 2 * secondOrderCoeff P_F ν_B F c
  let R_n (n : ℕ) : ℝ :=
    meanWorkload P_F (ν_n n) F M ε c - (ε * a * (∫ b, b ^ 2 ∂(ν_n n))) / 2 -
      ε ^ 2 * secondOrderCoeff P_F (ν_n n) F c
  have hRn_bounds (n : ℕ) :
      0 ≤ R_n n ∧
      R_n n ≤ (ε ^ 3 * M ^ 3 * (∫ b, b ∂(ν_n n)) ^ 2 * (∫ b, b ^ 2 ∂(ν_n n))) /
            (2 * (1 - ε * M * (∫ b, b ∂(ν_n n)))) := by
    obtain ⟨Rn', heq', h0', h1'⟩ := workloadExpansion_bounded P_F (ν_n n) (hr_pos n) (hsupp_n n)
      hε hM (hstab_n n) hF_stat hF_nonneg hF_le c
    have hRn_eq : R_n n = Rn' := by
      dsimp [R_n, a] at heq' ⊢
      linarith
    rw [hRn_eq]
    exact ⟨h0', h1'⟩
  have hRn_tendsto : Tendsto R_n atTop (𝓝 R) := by
    dsimp [R_n, R]
    refine (hw_tendsto.sub ((tendsto_const_nhds.mul hb₂_tendsto).div_const 2)).sub
      (tendsto_const_nhds.mul hA_tendsto)
  have hU_tendsto :
      Tendsto (fun n : ℕ ↦ (ε ^ 3 * M ^ 3 * (∫ b, b ∂(ν_n n)) ^ 2 * (∫ b, b ^ 2 ∂(ν_n n))) /
          (2 * (1 - ε * M * (∫ b, b ∂(ν_n n))))) atTop
        (𝓝 ((ε ^ 3 * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁)))) := by
    refine (((tendsto_const_nhds.mul (hb₁_tendsto.pow 2)).mul hb₂_tendsto).div
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hb₁_tendsto)))
      ?_).congr fun _ ↦ rfl
    have hden_pos : 0 < 1 - ε * M * b₁ := sub_pos.mpr hstab
    positivity
  exact ⟨R, by dsimp [R, a, b₁, b₂]; linarith,
    ge_of_tendsto' hRn_tendsto (fun n ↦ (hRn_bounds n).1),
    le_of_tendsto_of_tendsto' hRn_tendsto hU_tendsto (fun n ↦ (hRn_bounds n).2)⟩

/-- Unit-service specialization (`B ≡ 1`) of `workloadExpansion` (`\eqref{eq:unitexpansion}`). -/
theorem workloadExpansion_unit {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M) (hstab : ε * M < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) :
    ∃ R : ℝ,
      meanWorkload P_F (Measure.dirac (1 : ℝ)) F M ε c =
        (ε * (∫ ω₁, F 0 ω₁ ∂P_F)) / 2 +
          (ε ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F) + R ∧
      0 ≤ R ∧
      R ≤ (ε ^ 3 * M ^ 3) / (2 * (1 - ε * M)) := by
  have hb₁ : (∫ b : ℝ, b ∂Measure.dirac 1) = 1 := by simp
  have hb₂ : (∫ b : ℝ, b ^ 2 ∂Measure.dirac 1) = 1 := by simp
  obtain ⟨R, heq, h0, h1⟩ := workloadExpansion_bounded P_F (Measure.dirac (1 : ℝ))
    zero_lt_one ((ae_dirac_iff measurableSet_Icc).mpr ⟨zero_le_one, le_rfl⟩)
    hε hM (by simpa [hb₁] using hstab) hF_stat hF_nonneg hF_le c
  rw [hb₂, secondOrderCoeff_dirac_one] at heq
  rw [hb₁, hb₂] at h1
  exact ⟨R, by simp only [mul_one] at heq; rw [heq], h0,
    by simpa [mul_one, one_pow] using h1⟩

end TruncationAndGeneral

end Papers.arxiv_2609_25084

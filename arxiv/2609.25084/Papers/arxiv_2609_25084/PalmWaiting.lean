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

public import Papers.arxiv_2609_25084.WorkloadExpansion

/-!
# Quantitative Sign Test and Arrival-Palm Waiting Identity

This module establishes the quantitative light-traffic sign test (`\label{cor:signtest}`,
`\eqref{eq:signlower}`, `\eqref{eq:epsthreshold}`), constructs the arrival-Palm measure
`arrivalMarkedPalmMeasure` and normalized arrival-Palm probability law `arrivalPalmLaw` of the
stationary Cox arrival process via `ProbabilityTheory.markedPalmMeasure`, defines the arrival-Palm
mean waiting time `palmWaitingMean` genuinely as the arrival-Palm expectation of the pre-arrival
workload `preArrivalWorkload`, proves the marked-compensation / Palm identity
`palmWaitingMean_eq` (`\eqref{eq:palm}`) together with the window-`(0, T]` expected pre-arrival
workload sum identity `integral_preArrivalWorkload_Ioc_eq` (`Section 8`), and derives the
arrival-Palm waiting-time balance and speed-comparison identities (`\label{prop:palm}`,
`\eqref{eq:palmbalance}`) under a finite second service moment `b₂ = 𝔼[B²] < ∞`.

## Main declarations

- `signTest`: quantitative sign test `\label{cor:signtest}` (`\eqref{eq:signlower}`,
  `\eqref{eq:epsthreshold}`).
- `arrivalMarkedPalmMeasure`, `arrivalPalmLaw`: Matthes–Mecke arrival-Palm measure and normalized
  arrival-Palm probability law of the thinned Cox marked arrival process.
- `palmWaitingMean`: arrival-Palm mean waiting time `d_ε(c)`, defined as the expectation of
  `fun q ↦ preArrivalWorkload q.2 0` under `arrivalPalmLaw`.
- `palmWaitingMean_eq`: marked-compensation / Palm identity
  `d_ε(c) = 𝔼[λ_{ε,c}(0) V(0)] / (ε a)` (`\eqref{eq:palm}`).
- `integral_preArrivalWorkload_Ioc_eq`: window-`(0, T]` expected pre-arrival workload sum identity
  `𝔼[∑_{0 < T_i ≤ T} V(T_i-)] = T ε a d_ε(c) = T 𝔼[λ_{ε,c}(0) V(0)]` (`Section 8`).
- `palm_waiting_balance`: exact Palm waiting identity `w_ε(c) = ε a b₂ / 2 + ε a b₁ d_ε(c)` and
  speed-comparison identity `d_ε(c₂) - d_ε(c₁) = (w_ε(c₂) - w_ε(c₁)) / (ε a b₁)`
  (`\label{prop:palm}`, `\eqref{eq:palmbalance}`).
- `palm_sojourn_comparison`: mean sojourn-time speed comparison (`Section 8`).

## Source correspondence

- `main.tex`, Section 2 (`\label{cor:signtest}`,
  `\eqref{eq:signlower}`, `\eqref{eq:epsthreshold}`) and Section 8 (`\label{sec:palm}`,
  `\eqref{eq:palm}`, `\label{prop:palm}`, `\eqref{eq:palmbalance}`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

namespace Papers.arxiv_2609_25084

section SignTestAndPalm

/-- Quantitative sign test (`\label{cor:signtest}`, `\eqref{eq:signlower}`,
`\eqref{eq:epsthreshold}`): whenever `Δ = A_B(c₂) - A_B(c₁) > 0`,
`w_ε(c₂) - w_ε(c₁) ≥ ε² (Δ - ε M³ b₁² b₂ / (2 (1 - ε M b₁)))`, which is strictly positive
for `0 < ε < 2 Δ / (M³ b₁² b₂ + 2 Δ M b₁)`. -/
theorem signTest {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    (hb₁_pos : 0 < ∫ b, b ∂ν_B)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c₁ c₂ : ℝ) :
    let Δ := secondOrderCoeff P_F ν_B F c₂ - secondOrderCoeff P_F ν_B F c₁
    let b₁ := ∫ b, b ∂ν_B
    let b₂ := ∫ b, b ^ 2 ∂ν_B
    ε ^ 2 * (Δ - (ε * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁))) ≤
      meanWorkload P_F ν_B F M ε c₂ - meanWorkload P_F ν_B F M ε c₁ ∧
    (0 < Δ → 0 < ε → ε < (2 * Δ) / (M ^ 3 * b₁ ^ 2 * b₂ + 2 * Δ * M * b₁) →
      meanWorkload P_F ν_B F M ε c₁ < meanWorkload P_F ν_B F M ε c₂) := by
  intro Δ b₁ b₂
  obtain ⟨R₁, heq₁, _, hR₁_le⟩ := workloadExpansion P_F ν_B hB_nn hb₂_int
    hε hM hstab hF_stat hF_nonneg hF_le c₁
  obtain ⟨R₂, heq₂, hR₂_nn, _⟩ := workloadExpansion P_F ν_B hB_nn hb₂_int
    hε hM hstab hF_stat hF_nonneg hF_le c₂
  have hdiff : meanWorkload P_F ν_B F M ε c₂ - meanWorkload P_F ν_B F M ε c₁ =
      ε ^ 2 * Δ + (R₂ - R₁) := by
    dsimp [Δ, b₁, b₂] at heq₁ heq₂ ⊢
    linarith
  have hlow : ε ^ 2 * (Δ - (ε * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁))) ≤
      meanWorkload P_F ν_B F M ε c₂ - meanWorkload P_F ν_B F M ε c₁ := by
    rw [hdiff]
    have hrem : -(ε ^ 3 * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁)) ≤ R₂ - R₁ := by
      dsimp [b₁, b₂] at hR₁_le ⊢
      rw [neg_div]
      linarith
    have hring : ε ^ 2 * (Δ - (ε * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁))) =
        ε ^ 2 * Δ + -(ε ^ 3 * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁)) := by ring
    linarith
  refine ⟨hlow, fun hΔ hε_pos hε_lt ↦ ?_⟩
  have hb₂_nn : 0 ≤ b₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hden_pos : 0 < 1 - ε * M * b₁ := sub_pos.mpr hstab
  have htot_den : 0 < M ^ 3 * b₁ ^ 2 * b₂ + 2 * Δ * M * b₁ := by positivity
  rw [lt_div_iff₀ htot_den] at hε_lt
  have hpos_br : 0 < Δ - (ε * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁)) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hε_pos (mul_pos hM hb₁_pos)]
  have hstrict : 0 < ε ^ 2 * (Δ - (ε * M ^ 3 * b₁ ^ 2 * b₂) / (2 * (1 - ε * M * b₁))) :=
    mul_pos (sq_pos_of_pos hε_pos) hpos_br
  linarith

/-! ### Arrival-Palm law and pre-arrival workload expectation (`Section 8`) -/

/-- Matthes–Mecke marked arrival-Palm measure of the retained Cox marked configuration
`retainedMarkedConfig F M c` under `coxMeasure P_F ν_B (ε * M)` over the unit window `(0, 1]`. -/
@[expose] def arrivalMarkedPalmMeasure {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (F : ℝ → Ω_F → ℝ) (M ε c : ℝ) : Measure (ℝ × Measure (ℝ × ℝ)) :=
  ProbabilityTheory.markedPalmMeasure
    (coxMeasure P_F ν_B (ε * M)) (retainedMarkedConfig F M c) volume (Set.Ioc (0 : ℝ) 1)

theorem arrivalMarkedPalmMeasure_def {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (F : ℝ → Ω_F → ℝ) (M ε c : ℝ) :
    arrivalMarkedPalmMeasure P_F ν_B F M ε c =
      ProbabilityTheory.markedPalmMeasure
        (coxMeasure P_F ν_B (ε * M)) (retainedMarkedConfig F M c) volume
        (Set.Ioc (0 : ℝ) 1) := rfl

/-- Normalized arrival-Palm probability distribution of a typical arriving customer's mark and
shifted arrival configuration in the stationary Cox queue (`Section 8`). -/
@[expose] def arrivalPalmLaw {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (F : ℝ → Ω_F → ℝ) (M ε c : ℝ) : Measure (ℝ × Measure (ℝ × ℝ)) :=
  (arrivalMarkedPalmMeasure P_F ν_B F M ε c Set.univ)⁻¹ •
    arrivalMarkedPalmMeasure P_F ν_B F M ε c

theorem arrivalPalmLaw_def {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (F : ℝ → Ω_F → ℝ) (M ε c : ℝ) :
    arrivalPalmLaw P_F ν_B F M ε c =
      (arrivalMarkedPalmMeasure P_F ν_B F M ε c Set.univ)⁻¹ •
        arrivalMarkedPalmMeasure P_F ν_B F M ε c := rfl

/-- Arrival-Palm mean waiting time `d_ε(c)` of a typical arriving customer (`Section 8`,
`\eqref{eq:palm}`), defined as the expectation of the pre-arrival workload
`fun q ↦ preArrivalWorkload q.2 0` under the normalized arrival-Palm law `arrivalPalmLaw`. -/
@[expose] def palmWaitingMean {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (F : ℝ → Ω_F → ℝ) (M ε c : ℝ) : ℝ :=
  ∫ q, preArrivalWorkload q.2 0 ∂(arrivalPalmLaw P_F ν_B F M ε c)

theorem palmWaitingMean_def {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (F : ℝ → Ω_F → ℝ) (M ε c : ℝ) :
    palmWaitingMean P_F ν_B F M ε c =
      ∫ q, preArrivalWorkload q.2 0 ∂(arrivalPalmLaw P_F ν_B F M ε c) := rfl

/-! ### Measurability, truncation, and marked-compensation helpers -/

private def spatialCover (n : ℕ) : Set ℝ :=
  Set.Ioc (-(n : ℝ)) (n : ℝ)

private lemma measurableSet_spatialCover (n : ℕ) : MeasurableSet (spatialCover n) :=
  measurableSet_Ioc

private lemma iUnion_spatialCover : (⋃ n, spatialCover n) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, spatialCover, Set.mem_Ioc, Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge (|t| + 1)
  exact ⟨n, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

private lemma preArrivalWorkloadENN_markedShift_zero (A : Measure (ℝ × ℝ)) (t : ℝ) :
    preArrivalWorkloadENN (A.markedShift t) 0 = preArrivalWorkloadENN A t := by
  rw [preArrivalWorkloadENN_apply, preArrivalWorkloadENN_eq_markedShift]
  refine iSup_congr fun u ↦ ?_
  by_cases hu : 0 < u <;> simp [hu]

private lemma preArrivalWorkload_markedShift_zero (A : Measure (ℝ × ℝ)) (t : ℝ) :
    preArrivalWorkload (A.markedShift t) 0 = preArrivalWorkload A t := by
  rw [preArrivalWorkload_apply, preArrivalWorkload_apply, preArrivalWorkloadENN_markedShift_zero]

private def preArrivalENNTrunc (p : ℝ × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  {q : ℝ × Measure (ℝ × ℝ) | ∀ n, q.2 (spatialCover n ×ˢ Set.univ) < ∞}.indicator
    (fun q ↦ preArrivalWorkloadENN q.2 q.1) p

private lemma measurable_preArrivalENNTrunc : Measurable preArrivalENNTrunc := by
  let S : Set (ℝ × Measure (ℝ × ℝ)) := {q | ∀ n, q.2 (spatialCover n ×ˢ Set.univ) < ∞}
  have heq : preArrivalENNTrunc =
      fun p ↦ preArrivalWorkloadENN (S.indicator (fun q ↦ q.2.markedShift q.1) p) 0 := by
    ext p
    dsimp [preArrivalENNTrunc]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem hp, preArrivalWorkloadENN_markedShift_zero]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, preArrivalWorkloadENN_zero_measure]
  rw [heq]
  exact (measurable_preArrivalWorkloadENN 0).comp
    (Measure.measurable_indicator_forall_lt_top_markedShift
      measurableSet_spatialCover iUnion_spatialCover)

private lemma preArrivalENNTrunc_eq {t : ℝ} {A : Measure (ℝ × ℝ)}
    (hfin : ∀ n, A (spatialCover n ×ˢ Set.univ) < ∞) :
    preArrivalENNTrunc (t, A) = preArrivalWorkloadENN A t :=
  indicator_of_mem (s := {q : ℝ × Measure (ℝ × ℝ) | ∀ n, q.2 (spatialCover n ×ˢ Set.univ) < ∞})
    hfin (fun q ↦ preArrivalWorkloadENN q.2 q.1)

private lemma preArrivalWorkloadENN_add_dirac_self' (A : Measure (ℝ × ℝ)) (p : ℝ × ℝ) :
    preArrivalWorkloadENN (A + Measure.dirac p) p.1 = preArrivalWorkloadENN A p.1 := by
  rw [preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio,
    preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio]
  congr 2
  rw [Measure.restrict_add]
  have hzero : (Measure.dirac p).restrict (Set.Iio p.1 ×ˢ Set.univ) = 0 := by
    rw [Measure.restrict_eq_zero,
      Measure.dirac_apply' _ (measurableSet_Iio.prod MeasurableSet.univ),
      Set.indicator_of_notMem]
    rintro ⟨hlt, _⟩
    exact lt_irrefl p.1 hlt
  rw [hzero, add_zero]

private lemma markedPalmMeasure_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M₁ M₂ : Ω → Measure (ℝ × ℝ)} (h : M₁ =ᵐ[P] M₂)
    (μG : Measure ℝ) (B : Set ℝ) :
    ProbabilityTheory.markedPalmMeasure P M₁ μG B =
      ProbabilityTheory.markedPalmMeasure P M₂ μG B := by
  rw [ProbabilityTheory.markedPalmMeasure_def, ProbabilityTheory.markedPalmMeasure_def]
  congr 1
  exact Measure.bind_congr_right (h.mono fun ω hω ↦ by simp [hω])

private lemma truncMarkConfig_markedShift (r : ℝ) (A : Measure (ℝ × ℝ)) (t : ℝ) :
    (truncMarkConfig r A).markedShift t = truncMarkConfig r (A.markedShift t) := by
  have hdef (B : Measure (ℝ × ℝ)) :
      truncMarkConfig r B = B.map (fun p : ℝ × ℝ ↦ (p.1, min p.2 r)) := rfl
  have hm1 : Measurable fun p : ℝ × ℝ ↦ (p.1, min p.2 r) :=
    measurable_fst.prodMk (measurable_snd.min measurable_const)
  have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - t, p.2) :=
    (measurable_fst.sub_const t).prodMk measurable_snd
  rw [hdef, Measure.markedShift_def, Measure.map_map hm2 hm1,
    hdef, Measure.markedShift_def, Measure.map_map hm1 hm2]
  rfl

private lemma ae_retainedMarkedConfig_cover_lt_top {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (F : ℝ → Ω_F → ℝ) {M : ℝ} (ε c : ℝ) (hM : 0 < M) (hF_le : ∀ t ω, F t ω ≤ M) :
    ∀ᵐ ω ∂(coxMeasure P_F ν_B (ε * M)),
      ∀ n, retainedMarkedConfig F M c ω (spatialCover n ×ˢ Set.univ) < ∞ := by
  filter_upwards [ae_fullMarkedConfig_isIntegerValued P_F ν_B (ε * M)] with ω ⟨_, hloc⟩ n
  exact (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω _).trans_lt (hloc _ _)

private lemma lintegral_retainedMarkedConfig_Ioc_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ ω, retainedMarkedConfig F M c ω (Set.Ioc (0 : ℝ) T ×ˢ Set.univ)
        ∂(coxMeasure P_F ν_B (ε * M))) =
      ENNReal.ofReal (T * (ε * ∫ ω₁, F 0 ω₁ ∂P_F)) := by
  let P := coxMeasure P_F ν_B (ε * M)
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  let W_T : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) T ×ˢ Set.univ
  have hWT : MeasurableSet W_T := measurableSet_Ioc.prod MeasurableSet.univ
  have hae_A := aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c
  let A_mk := hae_A.mk (retainedMarkedConfig F M c)
  have hA_mk_meas : Measurable A_mk := hae_A.measurable_mk
  have hm_WT : Measurable fun ω : CoxSampleSpace Ω_F ↦ A_mk ω W_T :=
    (Measure.measurable_coe hWT).comp hA_mk_meas
  have hae_eq : (fun ω ↦ retainedMarkedConfig F M c ω W_T) =ᵐ[P] fun ω ↦ A_mk ω W_T :=
    hae_A.ae_eq_mk.mono fun ω hω ↦ by dsimp only; rw [hω]
  rw [lintegral_congr_ae hae_eq]
  dsimp only [P]
  rw [coxMeasure_def, lintegral_prod _ hm_WT.aemeasurable]
  have hae_pair := Measure.ae_ae_of_ae_prod hae_A.ae_eq_mk
  have hcond_eq : (fun ω₁ : Ω_F ↦ ∫⁻ ξ_raw, A_mk (ω₁, ξ_raw) W_T ∂P_raw) =ᵐ[P_F]
      fun ω₁ : Ω_F ↦ ∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (ε * F (c * t) ω₁) := by
    filter_upwards [hae_pair] with ω₁ hω₁
    have h1 : (∫⁻ ξ_raw, A_mk (ω₁, ξ_raw) W_T ∂P_raw) =
        ∫⁻ ξ_raw, retainedMarkedConfig F M c (ω₁, ξ_raw) W_T ∂P_raw :=
      lintegral_congr_ae (hω₁.mono fun _ h ↦ by dsimp only [A_mk]; rw [← h])
    rw [h1]
    have hpois := isPoissonRandomMeasure_retainedMarkedConfig_cond (c := c)
      hF_stat.measurable hM hε ν_B ω₁
    have hind : (∫⁻ ξ_raw, retainedMarkedConfig F M c (ω₁, ξ_raw) W_T ∂P_raw) =
        ∫⁻ ξ_raw, ∫⁻ p, W_T.indicator 1 p ∂(retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw :=
      lintegral_congr fun ξ_raw ↦ (lintegral_indicator_one hWT).symm
    rw [hind, hpois.lintegral_lintegral_eq (measurable_one.indicator hWT),
      lintegral_indicator_one hWT, Measure.prod_prod, measure_univ, mul_one,
      withDensity_apply _ measurableSet_Ioc]
  rw [lintegral_congr_ae hcond_eq]
  have hm_prod : Measurable fun q : Ω_F × ℝ ↦ ENNReal.ofReal (ε * F (c * q.2) q.1) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hF_stat.measurable.comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)))
  rw [← lintegral_prod _ hm_prod.aemeasurable, lintegral_prod_symm _ hm_prod.aemeasurable]
  have hF_int (s : ℝ) : Integrable (fun ω₁ : Ω_F ↦ ε * F s ω₁) P_F :=
    Integrable.of_bound (measurable_const.mul (hF_stat.measurable_eval s)).aestronglyMeasurable
      (ε * M) (Eventually.of_forall fun ω₁ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε (hF_nonneg s ω₁))]
        exact mul_le_mul_of_nonneg_left (hF_le s ω₁) hε)
  have hinner_t (t : ℝ) :
      (∫⁻ ω₁, ENNReal.ofReal (ε * F (c * t) ω₁) ∂P_F) =
        ENNReal.ofReal (ε * ∫ ω₁, F 0 ω₁ ∂P_F) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int (c * t))
      (ae_of_all _ fun ω₁ ↦ mul_nonneg hε (hF_nonneg _ ω₁)),
      integral_const_mul, (hF_stat.identDistrib_apply (c * t) 0).integral_eq]
  simp_rw [hinner_t]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
    ← ENNReal.ofReal_mul hT]

local instance instProbTruncService (r : ℝ) (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B] :
    IsProbabilityMeasure (truncServiceMeasure r ν_B) :=
  isProbabilityMeasure_truncServiceMeasure r ν_B

private abbrev truncRadius (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)

private lemma truncServiceMeasure_moments_tendsto {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1) :
    let ν_n (n : ℕ) : Measure ℝ := truncServiceMeasure (truncRadius n) ν_B
    (∀ n : ℕ, 0 < truncRadius n) ∧
    (∀ n, ∀ᵐ b ∂(ν_n n), b ∈ Set.Icc (0 : ℝ) (truncRadius n)) ∧
    (∀ n, ε * M * (∫ b, b ∂(ν_n n)) < 1) ∧
    Tendsto (fun n : ℕ ↦ ∫ b, b ∂(ν_n n)) atTop (𝓝 (∫ b, b ∂ν_B)) ∧
    Tendsto (fun n : ℕ ↦ ∫ b, b ^ 2 ∂(ν_n n)) atTop (𝓝 (∫ b, b ^ 2 ∂ν_B)) := by
  intro ν_n
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  have hm_min (n : ℕ) : Measurable (fun b : ℝ ↦ min b (truncRadius n)) :=
    measurable_id.min measurable_const
  have hr_pos (n : ℕ) : 0 < truncRadius n := by dsimp [truncRadius]; positivity
  have hsupp_n (n : ℕ) : ∀ᵐ b ∂(ν_n n), b ∈ Set.Icc (0 : ℝ) (truncRadius n) := by
    dsimp [ν_n]; rw [truncServiceMeasure_def]
    refine (ae_map_iff (hm_min n).aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [hB_nn] with b hb
    exact ⟨le_min hb (hr_pos n).le, min_le_right _ _⟩
  have hb₁_n_le (n : ℕ) : (∫ b, b ∂(ν_n n)) ≤ ∫ b, b ∂ν_B := by
    dsimp [ν_n]; rw [truncServiceMeasure_def]
    have h1 := integral_map (μ := ν_B) (hm_min n).aemeasurable measurable_id.aestronglyMeasurable
    dsimp only [id_eq] at h1
    rw [h1]
    exact integral_mono_ae ((hb₁_int.norm.add (integrable_const (truncRadius n))).mono'
      (hm_min n).aestronglyMeasurable
      (hB_nn.mono fun b hb ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hb (hr_pos n).le)]
        exact (min_le_left _ _).trans
          ((le_abs_self b).trans (le_add_of_nonneg_right (hr_pos n).le))))
      hb₁_int (ae_of_all _ fun b ↦ min_le_left _ _)
  have hstab_n (n : ℕ) : ε * M * (∫ b, b ∂(ν_n n)) < 1 :=
    (mul_le_mul_of_nonneg_left (hb₁_n_le n) (mul_nonneg hε hM.le)).trans_lt hstab
  have hb₁_tendsto : Tendsto (fun n : ℕ ↦ ∫ b, b ∂(ν_n n)) atTop (𝓝 (∫ b, b ∂ν_B)) := by
    have heq (n : ℕ) : (∫ b, b ∂(ν_n n)) = ∫ b, min b (truncRadius n) ∂ν_B := by
      dsimp [ν_n]; rw [truncServiceMeasure_def]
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
    exact min_eq_left (hN.trans (by dsimp [truncRadius]; exact_mod_cast Nat.le_add_right_of_le hn))
  have hb₂_tendsto : Tendsto (fun n : ℕ ↦ ∫ b, b ^ 2 ∂(ν_n n)) atTop (𝓝 (∫ b, b ^ 2 ∂ν_B)) := by
    have heq (n : ℕ) : (∫ b, b ^ 2 ∂(ν_n n)) = ∫ b, (min b (truncRadius n)) ^ 2 ∂ν_B := by
      dsimp [ν_n]; rw [truncServiceMeasure_def]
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
    rw [min_eq_left (hN.trans (by dsimp [truncRadius]; exact_mod_cast Nat.le_add_right_of_le hn))]
  exact ⟨hr_pos, hsupp_n, hstab_n, hb₁_tendsto, hb₂_tendsto⟩

private lemma integrable_retainedWorkload_and_mul_of_sq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) :
    let P := coxMeasure P_F ν_B (ε * M)
    (∀ᵐ ω ∂P, reichWorkloadENN (retainedMarkedConfig F M c ω) < ⊤) ∧
    Integrable (retainedWorkload F M c 0) P ∧
    Integrable (fun ω ↦ ε * F 0 ω.1 * retainedWorkload F M c 0 ω) P := by
  intro P
  let b₁ := ∫ b, b ∂ν_B
  let b₂ := ∫ b, b ^ 2 ∂ν_B
  obtain ⟨hr_pos, hsupp_n, hstab_n, hb₁_tendsto, hb₂_tendsto⟩ :=
    truncServiceMeasure_moments_tendsto hB_nn hb₂_int hε hM hstab
  let ν_n (n : ℕ) : Measure ℝ := truncServiceMeasure (truncRadius n) ν_B
  have hae_marks_V := ae_fullMarkedConfig_marks_nonneg P_F ν_B (ε * M) hB_nn
  have hV_hat_lint :
      (∫⁻ ω, reichWorkloadENN (fullMarkedConfig ω) ∂P) =
        ENNReal.ofReal ((ε * M * b₂) / (2 * (1 - ε * M * b₁))) := by
    have hmono : Monotone fun (n : ℕ) (ω : CoxSampleSpace Ω_F) ↦
        reichWorkloadENN (truncMarkConfig (truncRadius n) (fullMarkedConfig ω)) :=
      fun m n hmn ω ↦ reichWorkloadENN_truncMarkConfig_mono
        (by dsimp [truncRadius]; exact_mod_cast Nat.add_le_add_right hmn 1) _
    have hm_n (n : ℕ) : Measurable fun ω : CoxSampleSpace Ω_F ↦
        reichWorkloadENN (truncMarkConfig (truncRadius n) (fullMarkedConfig ω)) :=
      measurable_reichWorkloadENN.comp
        ((measurable_truncMarkConfig (truncRadius n)).comp measurable_fullMarkedConfig)
    have hsup_ae : ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦
            reichWorkloadENN (truncMarkConfig (truncRadius n) (fullMarkedConfig ω)))
          atTop (𝓝 (reichWorkloadENN (fullMarkedConfig ω))) := by
      filter_upwards [hae_marks_V] with ω hmarks
      rw [← iSup_reichWorkloadENN_truncMarkConfig (fullMarkedConfig ω) hmarks]
      exact tendsto_atTop_iSup fun m n hmn ↦ hmono hmn ω
    have hterm_n (n : ℕ) :
        (∫⁻ ω, reichWorkloadENN (truncMarkConfig (truncRadius n) (fullMarkedConfig ω)) ∂P) =
          ENNReal.ofReal ((ε * M * (∫ b, b ^ 2 ∂(ν_n n))) /
            (2 * (1 - ε * M * (∫ b, b ∂(ν_n n))))) := by
      have hid := identDistrib_trunc_fullMarkedConfig P_F ν_B (ε * M) (truncRadius n)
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
  have hV_int : Integrable (retainedWorkload F M c 0) P := by
    refine ⟨((measurable_reichWorkloadAt 0).comp_aemeasurable
      (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M)
        hF_stat.measurable hM hF_le c)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hV_le_hat :
        (∫⁻ ω, reichWorkloadENN (retainedMarkedConfig F M c ω) ∂P) ≤
          ∫⁻ ω, reichWorkloadENN (fullMarkedConfig ω) ∂P :=
      lintegral_mono fun ω ↦
        reichWorkloadENN_mono (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω)
    have heq_n : (∫⁻ ω, ‖retainedWorkload F M c 0 ω‖ₑ ∂P) =
        ∫⁻ ω, reichWorkloadENN (retainedMarkedConfig F M c ω) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_fin_V] with ω hfin
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (retainedWorkload_nonneg F M c 0 ω),
        retainedWorkload_zero, reichWorkload_apply, ENNReal.ofReal_toReal hfin.ne]
    rw [heq_n]
    exact (hV_le_hat.trans_eq hV_hat_lint).trans_lt ENNReal.ofReal_lt_top
  have hFV_int : Integrable (fun ω ↦ ε * F 0 ω.1 * retainedWorkload F M c 0 ω) P := by
    refine (hV_int.const_mul (ε * M)).mono'
      (((measurable_const.mul ((hF_stat.measurable_eval 0).comp measurable_fst)).aemeasurable.mul
        hV_int.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hε,
      abs_of_nonneg (hF_nonneg 0 ω.1), abs_of_nonneg (retainedWorkload_nonneg F M c 0 ω)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF_le _ _) hε)
      (retainedWorkload_nonneg F M c 0 ω)
  exact ⟨hae_fin_V, hV_int, hFV_int⟩

private lemma lintegral_mul_reichWorkloadENN_markedShift_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c t : ℝ) :
    let P := coxMeasure P_F ν_B (ε * M)
    let ν_n (n : ℕ) : Measure ℝ := truncServiceMeasure (((n + 1 : ℕ) : ℝ)) ν_B
    (∫⁻ ω, ENNReal.ofReal (ε * F (c * t) ω.1) *
        reichWorkloadENN ((retainedMarkedConfig F M c ω).markedShift t) ∂P) =
      ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) ∧
    Tendsto (fun n : ℕ ↦
        ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂(coxMeasure P_F (ν_n n) (ε * M)))
      atTop
      (𝓝 (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P)) := by
  intro P ν_n
  obtain ⟨hr_pos, hsupp_n, hstab_n, _, _⟩ :=
    truncServiceMeasure_moments_tendsto hB_nn hb₂_int hε hM hstab
  obtain ⟨hae_fin_V0, _, hFV_int0⟩ := integrable_retainedWorkload_and_mul_of_sq
    P_F ν_B hB_nn hb₂_int hε hM hstab hF_stat hF_nonneg hF_le c
  have hae_marks_V := ae_fullMarkedConfig_marks_nonneg P_F ν_B (ε * M) hB_nn
  have hlim_for (s : ℝ) :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal
          (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂(coxMeasure P_F (ν_n n) (ε * M))))
        atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (ε * F (c * s) ω.1) *
          reichWorkloadENN ((retainedMarkedConfig F M c ω).markedShift s) ∂P)) := by
    have hmono : Monotone fun (n : ℕ) (ω : CoxSampleSpace Ω_F) ↦
        ENNReal.ofReal (ε * F (c * s) ω.1) *
          reichWorkloadENN (truncMarkConfig (truncRadius n)
            ((retainedMarkedConfig F M c ω).markedShift s)) :=
      fun m n hmn ω ↦ mul_le_mul_of_nonneg_left
        (reichWorkloadENN_truncMarkConfig_mono
          (by dsimp [truncRadius]; exact_mod_cast Nat.add_le_add_right hmn 1) _) zero_le
    have hm_n (n : ℕ) : AEMeasurable (fun ω : CoxSampleSpace Ω_F ↦
        ENNReal.ofReal (ε * F (c * s) ω.1) *
          reichWorkloadENN (truncMarkConfig (truncRadius n)
            ((retainedMarkedConfig F M c ω).markedShift s))) P :=
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((hF_stat.measurable_eval (c * s)).comp measurable_fst))).aemeasurable).mul
        (measurable_reichWorkloadENN.comp_aemeasurable
          ((measurable_truncMarkConfig (truncRadius n)).comp_aemeasurable
            ((Measure.measurable_markedShift s).comp_aemeasurable
              (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c))))
    have hsup_ae : ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦
            ENNReal.ofReal (ε * F (c * s) ω.1) *
              reichWorkloadENN (truncMarkConfig (truncRadius n)
                ((retainedMarkedConfig F M c ω).markedShift s)))
          atTop
          (𝓝 (ENNReal.ofReal (ε * F (c * s) ω.1) *
            reichWorkloadENN ((retainedMarkedConfig F M c ω).markedShift s))) := by
      filter_upwards [hae_marks_V] with ω hmarks
      have hmarksA : ∀ᵐ p ∂(retainedMarkedConfig F M c ω), 0 ≤ p.2 :=
        ae_mono (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω) hmarks
      have hmarks_shift : ∀ᵐ p ∂((retainedMarkedConfig F M c ω).markedShift s), 0 ≤ p.2 := by
        rw [Measure.markedShift_def]
        refine (ae_map_iff
          (((measurable_sub_const' s).comp measurable_fst).prodMk measurable_snd).aemeasurable
          (measurableSet_le measurable_const measurable_snd)).mpr ?_
        exact hmarksA
      rw [← iSup_reichWorkloadENN_truncMarkConfig
        ((retainedMarkedConfig F M c ω).markedShift s) hmarks_shift, ENNReal.mul_iSup]
      exact tendsto_atTop_iSup fun m n hmn ↦ hmono hmn ω
    have hterm_n (n : ℕ) :
        (∫⁻ ω, ENNReal.ofReal (ε * F (c * s) ω.1) *
          reichWorkloadENN (truncMarkConfig (truncRadius n)
            ((retainedMarkedConfig F M c ω).markedShift s)) ∂P) =
        ENNReal.ofReal
          (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂(coxMeasure P_F (ν_n n) (ε * M))) := by
      let Pn := coxMeasure P_F (ν_n n) (ε * M)
      have hV_int_n : Integrable (retainedWorkload F M c s) Pn := by
        simpa only [pow_one] using integrable_retainedWorkload_pow
          P_F (ν_n n) (hr_pos n) (hsupp_n n) hε hM (hstab_n n)
          hF_stat.measurable hF_le c s 1
      have hFV_int_n : Integrable (fun ω ↦ ε * F (c * s) ω.1 * retainedWorkload F M c s ω) Pn := by
        refine (hV_int_n.const_mul (ε * M)).mono'
          (((measurable_const.mul ((hF_stat.measurable_eval (c * s)).comp
            measurable_fst)).aemeasurable.mul hV_int_n.aemeasurable).aestronglyMeasurable) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hε,
          abs_of_nonneg (hF_nonneg (c * s) ω.1), abs_of_nonneg (retainedWorkload_nonneg F M c s ω)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF_le _ _) hε)
          (retainedWorkload_nonneg F M c s ω)
      have hae_fin_n : ∀ᵐ ω ∂Pn,
          reichWorkloadENN ((retainedMarkedConfig F M c ω).markedShift s) < ⊤ := by
        filter_upwards [ae_reichWorkloadENN_fullMarkedConfig_shift_lt_top
          P_F (ν_n n) (hr_pos n) (hsupp_n n) (mul_nonneg hε hM.le) (hstab_n n) s] with ω hfin
        have hshift_le : (retainedMarkedConfig F M c ω).markedShift s ≤
            (fullMarkedConfig ω).markedShift s := by
          rw [Measure.markedShift_def, Measure.markedShift_def]
          exact Measure.map_mono (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω)
            (((measurable_sub_const' s).comp measurable_fst).prodMk measurable_snd)
        exact (reichWorkloadENN_mono hshift_le).trans_lt hfin
      have h_pair_id := identDistrib_pair_trunc_retainedMarkedConfig
        P_F ν_B (ε * M) hF_stat.measurable hM hF_le c (truncRadius n)
      have hm_fn : Measurable fun q : Ω_F × Measure (ℝ × ℝ) ↦
          ENNReal.ofReal (ε * F (c * s) q.1) * reichWorkloadENN (q.2.markedShift s) :=
        (ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((hF_stat.measurable_eval (c * s)).comp measurable_fst))).mul
          (measurable_reichWorkloadENN.comp
            ((Measure.measurable_markedShift s).comp measurable_snd))
      have hl := (h_pair_id.comp hm_fn).lintegral_eq
      dsimp [Function.comp_def] at hl
      simp_rw [← truncMarkConfig_markedShift]
      refine hl.trans ?_
      have hstat_n := retainedWorkload_pair_identDistrib P_F (ν_n n) (hr_pos n) (hsupp_n n)
        hε hM (hstab_n n) hF_stat hF_nonneg hF_le c s
      have hm_mul : Measurable fun p : ℝ × ℝ ↦ ε * p.1 * p.2 :=
        (measurable_const.mul measurable_fst).mul measurable_snd
      have hint_eq : (∫ ω, ε * F (c * s) ω.1 * retainedWorkload F M c s ω ∂Pn) =
          ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂Pn :=
        (hstat_n.comp hm_mul).integral_eq
      rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hFV_int_n
        (ae_of_all _ fun ω ↦ mul_nonneg (mul_nonneg hε (hF_nonneg _ _))
          (retainedWorkload_nonneg F M c s ω))]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_fin_n] with ω hfin
      rw [retainedWorkload_def, reichWorkloadAt_apply, reichWorkload_apply,
        ENNReal.ofReal_mul (mul_nonneg hε (hF_nonneg _ _)), ENNReal.ofReal_toReal hfin.ne]
    have ht := lintegral_tendsto_of_tendsto_of_monotone hm_n
      (ae_of_all _ fun ω m n hmn ↦ hmono hmn ω) hsup_ae
    simpa only [hterm_n] using ht
  have hlim0_val :
      (∫⁻ ω, ENNReal.ofReal (ε * F (c * 0) ω.1) *
        reichWorkloadENN ((retainedMarkedConfig F M c ω).markedShift 0) ∂P) =
      ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) := by
    simp only [mul_zero, Measure.markedShift_zero]
    rw [ofReal_integral_eq_lintegral_ofReal hFV_int0
      (ae_of_all _ fun ω ↦ mul_nonneg (mul_nonneg hε (hF_nonneg _ _))
        (retainedWorkload_nonneg F M c 0 ω))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_fin_V0] with ω hfin
    rw [retainedWorkload_zero, reichWorkload_apply,
      ENNReal.ofReal_mul (mul_nonneg hε (hF_nonneg _ _)), ENNReal.ofReal_toReal hfin.ne]
  have hlim_0 := hlim_for 0
  rw [hlim0_val] at hlim_0
  have heq_t : (∫⁻ ω, ENNReal.ofReal (ε * F (c * t) ω.1) *
        reichWorkloadENN ((retainedMarkedConfig F M c ω).markedShift t) ∂P) =
      ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) :=
    tendsto_nhds_unique (hlim_for t) hlim_0
  refine ⟨heq_t, ?_⟩
  have ht2 := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hlim_0
  have hnn_int : 0 ≤ ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (mul_nonneg hε (hF_nonneg _ _))
      (retainedWorkload_nonneg F M c 0 ω)
  simp only [Function.comp_def, ENNReal.toReal_ofReal hnn_int] at ht2
  exact ht2.congr fun n ↦ ENNReal.toReal_ofReal (integral_nonneg fun ω ↦
    mul_nonneg (mul_nonneg hε (hF_nonneg _ _)) (retainedWorkload_nonneg F M c 0 ω))

private lemma mecke_cond_preArrivalWorkload_Ioc {Ω_F : Type*} [MeasurableSpace Ω_F]
    {P_F : Measure Ω_F}
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_le : ∀ t ω, F t ω ≤ M)
    (c T : ℝ) (ω₁ : Ω_F) :
    let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
    let W_T : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) T ×ˢ Set.univ
    (∫⁻ ξ_raw, ∫⁻ p, W_T.indicator (fun p ↦ preArrivalENNTrunc
          (p.1, retainedMarkedConfig F M c (ω₁, ξ_raw))) p
        ∂(retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw) =
      ∫⁻ t in Set.Ioc (0 : ℝ) T,
        ENNReal.ofReal (ε * F (c * t) ω₁) *
          ∫⁻ ξ_raw, preArrivalWorkloadENN (retainedMarkedConfig F M c (ω₁, ξ_raw)) t ∂P_raw := by
  intro P_raw W_T
  let N_cond : Measure ((ℝ × ℝ) × ℝ≥0) → Measure (ℝ × ℝ) :=
    fun ξ_raw ↦ retainedMarkedConfig F M c (ω₁, ξ_raw)
  let Λ_cond : Measure (ℝ × ℝ) :=
    (volume.withDensity fun t ↦ ENNReal.ofReal (ε * F (c * t) ω₁)).prod ν_B
  have hN_pois : TauCeti.Probability.IsPoissonRandomMeasure P_raw N_cond Λ_cond :=
    isPoissonRandomMeasure_retainedMarkedConfig_cond hF_stat.measurable hM hε ν_B ω₁
  have hΛ_sf : SigmaFinite Λ_cond := by
    refine ⟨⟨{
      set := fun n : ℕ ↦ spatialCover n ×ˢ Set.univ
      set_mem := fun _ ↦ Set.mem_univ _
      finite := fun n ↦ by
        dsimp [Λ_cond, spatialCover]
        rw [Measure.prod_prod, measure_univ, mul_one, withDensity_apply _ measurableSet_Ioc]
        refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun t _ ↦
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hF_le _ _) hε)) ?_
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      spanning := by
        ext ⟨t, b⟩
        simpa [Set.mem_prod] using Set.mem_iUnion.mp (iUnion_spatialCover ▸ Set.mem_univ t)
    }⟩⟩
  let g_T : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    ({q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.1 ∈ W_T}).indicator
      (fun q ↦ preArrivalENNTrunc (q.1.1, q.2)) q
  have hg_T : Measurable g_T :=
    (measurable_preArrivalENNTrunc.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
      ((measurableSet_Ioc.prod MeasurableSet.univ).preimage measurable_fst)
  have hlhs :
      (∫⁻ ξ_raw, ∫⁻ p, W_T.indicator
          (fun p ↦ preArrivalENNTrunc (p.1, N_cond ξ_raw)) p ∂(N_cond ξ_raw) ∂P_raw) =
        ∫⁻ ξ_raw, ∫⁻ p, g_T (p, N_cond ξ_raw) ∂(N_cond ξ_raw) ∂P_raw := by
    refine lintegral_congr fun ξ_raw ↦ lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ W_T <;> simp [g_T, hp]
  rw [hlhs, hN_pois.lintegral_mecke hg_T]
  have hae_raw_loc : ∀ᵐ ξ_raw ∂P_raw,
      ∀ n : ℕ, (N_cond ξ_raw) (spatialCover n ×ˢ Set.univ) < ∞ := by
    refine ae_all_iff.mpr fun n : ℕ ↦ ?_
    refine hN_pois.ae_lt_top ((measurableSet_spatialCover n).prod MeasurableSet.univ) ?_
    dsimp [Λ_cond, spatialCover]
    rw [Measure.prod_prod, measure_univ, mul_one, withDensity_apply _ measurableSet_Ioc]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun t _ ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hF_le _ _) hε)) ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let Ψ_t (t : ℝ) : ℝ≥0∞ := ∫⁻ ξ_raw, preArrivalENNTrunc (t, N_cond ξ_raw) ∂P_raw
  have hΨ_t_meas : Measurable Ψ_t :=
    Measurable.lintegral_prod_right'
      (measurable_preArrivalENNTrunc.comp
        (measurable_fst.prodMk
          ((measurable_retainedMarkedConfig_snd hF_stat.measurable M c ω₁).comp measurable_snd)))
  have hΨ_t_eq (t : ℝ) : Ψ_t t = ∫⁻ ξ_raw, preArrivalWorkloadENN (N_cond ξ_raw) t ∂P_raw :=
    lintegral_congr_ae (hae_raw_loc.mono fun _ hloc ↦ preArrivalENNTrunc_eq hloc)
  have hpt (p : ℝ × ℝ) :
      (∫⁻ ξ_raw, g_T (p, N_cond ξ_raw + Measure.dirac p) ∂P_raw) =
        (Set.Ioc (0 : ℝ) T).indicator Ψ_t p.1 := by
    by_cases hp1 : p.1 ∈ Set.Ioc (0 : ℝ) T
    · have hpW : p ∈ W_T := ⟨hp1, Set.mem_univ _⟩
      rw [Set.indicator_of_mem hp1, hΨ_t_eq p.1]
      refine lintegral_congr_ae (hae_raw_loc.mono fun ξ_raw hloc ↦ ?_)
      have hloc' : ∀ n : ℕ,
          (N_cond ξ_raw + Measure.dirac p) (spatialCover n ×ˢ Set.univ) < ∞ := fun n ↦ by
        rw [add_apply]
        have hdir : Measure.dirac p (spatialCover n ×ˢ Set.univ) ≤ 1 := by
          rw [Measure.dirac_apply' _ ((measurableSet_spatialCover n).prod MeasurableSet.univ)]
          exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) p
        exact ENNReal.add_lt_top.mpr ⟨hloc n, lt_of_le_of_lt hdir ENNReal.one_lt_top⟩
      have hpq : (p, N_cond ξ_raw + Measure.dirac p) ∈
          {q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.1 ∈ W_T} := hpW
      dsimp [g_T]
      rw [Set.indicator_of_mem hpq, preArrivalENNTrunc_eq hloc',
        preArrivalWorkloadENN_add_dirac_self']
    · have hpW : p ∉ W_T := fun h ↦ hp1 h.1
      rw [Set.indicator_of_notMem hp1]
      have hg0 : ∀ ξ_raw, g_T (p, N_cond ξ_raw + Measure.dirac p) = 0 := fun ξ_raw ↦ by
        have hpq : (p, N_cond ξ_raw + Measure.dirac p) ∉
            {q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.1 ∈ W_T} := hpW
        dsimp [g_T]; rw [Set.indicator_of_notMem hpq]
      simp_rw [hg0, lintegral_zero]
  simp_rw [hpt]
  dsimp [Λ_cond]
  have hm_ind_p : Measurable fun x : ℝ × ℝ ↦ (Set.Ioc (0 : ℝ) T).indicator Ψ_t x.1 :=
    (hΨ_t_meas.indicator measurableSet_Ioc).comp measurable_fst
  rw [lintegral_prod _ hm_ind_p.aemeasurable]
  simp_rw [lintegral_const, measure_univ, mul_one]
  have hf_den : Measurable fun t : ℝ ↦ ENNReal.ofReal (ε * F (c * t) ω₁) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hF_stat.measurable.comp ((measurable_const.mul measurable_id).prodMk measurable_const)))
  rw [lintegral_indicator measurableSet_Ioc, restrict_withDensity measurableSet_Ioc,
    lintegral_withDensity_eq_lintegral_mul _ hf_den hΨ_t_meas]
  exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by dsimp; rw [hΨ_t_eq t]

private lemma lintegral_preArrivalWorkloadENN_Ioc_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let P := coxMeasure P_F ν_B (ε * M)
    ∃ Φ_T : CoxSampleSpace Ω_F → ℝ≥0∞,
      Measurable Φ_T ∧
      (Φ_T =ᵐ[P] fun ω ↦ ∫⁻ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ,
        preArrivalWorkloadENN (retainedMarkedConfig F M c ω) p.1
          ∂(retainedMarkedConfig F M c ω)) ∧
      (∫⁻ ω, Φ_T ω ∂P) =
        ENNReal.ofReal (T * ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) := by
  intro P
  let P_raw := (coxRawIntensity ν_B (ε * M)).poissonLaw
  let W_T : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) T ×ˢ Set.univ
  have hWT : MeasurableSet W_T := measurableSet_Ioc.prod MeasurableSet.univ
  have hae_A := aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c
  let A_mk := hae_A.mk (retainedMarkedConfig F M c)
  have hA_mk_meas : Measurable A_mk := hae_A.measurable_mk
  let κ_k (k : ℕ) : ProbabilityTheory.Kernel (CoxSampleSpace Ω_F) (ℝ × ℝ) :=
    ⟨fun ω ↦ if A_mk ω W_T ≤ (k : ℝ≥0∞) then (A_mk ω).restrict W_T else 0, by
      have hSk : MeasurableSet {μ : Measure (ℝ × ℝ) | μ W_T ≤ (k : ℝ≥0∞)} :=
        measurableSet_le (Measure.measurable_coe hWT) measurable_const
      refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
      have h1 : (fun ω : CoxSampleSpace Ω_F ↦
            (if A_mk ω W_T ≤ (k : ℝ≥0∞) then (A_mk ω).restrict W_T else 0) E) =
          (A_mk ⁻¹' {μ : Measure (ℝ × ℝ) | μ W_T ≤ (k : ℝ≥0∞)}).indicator
            fun ω ↦ A_mk ω (E ∩ W_T) := by
        ext ω; by_cases hω : A_mk ω W_T ≤ (k : ℝ≥0∞) <;> simp [hω, Measure.restrict_apply hE]
      rw [h1]
      exact ((Measure.measurable_coe (hE.inter hWT)).comp hA_mk_meas).indicator (hA_mk_meas hSk)⟩
  have hfin_κ (k : ℕ) : ProbabilityTheory.IsFiniteKernel (κ_k k) :=
    ⟨⟨k, ENNReal.natCast_lt_top k, fun ω ↦ by
      dsimp [κ_k]; split_ifs with hω
      · rwa [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      · simp⟩⟩
  let Φ_T : CoxSampleSpace Ω_F → ℝ≥0∞ :=
    fun ω ↦ ⨆ k : ℕ, ∫⁻ p, preArrivalENNTrunc (p.1, A_mk ω) ∂(κ_k k ω)
  have hΦ_T_meas : Measurable Φ_T := by
    refine Measurable.iSup fun k ↦ ?_
    have : ProbabilityTheory.IsFiniteKernel (κ_k k) := hfin_κ k
    exact Measurable.lintegral_kernel_prod_right' (κ := κ_k k)
      (measurable_preArrivalENNTrunc.comp
        ((measurable_fst.comp measurable_snd).prodMk (hA_mk_meas.comp measurable_fst)))
  have hae_intVal := ae_fullMarkedConfig_isIntegerValued P_F ν_B (ε * M)
  have hae_Φ_eq : Φ_T =ᵐ[P] fun ω ↦ ∫⁻ p in W_T,
      preArrivalWorkloadENN (retainedMarkedConfig F M c ω) p.1
        ∂(retainedMarkedConfig F M c ω) := by
    filter_upwards [hae_A.ae_eq_mk, hae_intVal] with ω hAmk ⟨_, hlocV⟩
    have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le ω
    have hfin_W : retainedMarkedConfig F M c ω W_T < ∞ := (hle _).trans_lt (hlocV 0 T)
    have hcov_fin : ∀ n, retainedMarkedConfig F M c ω (spatialCover n ×ˢ Set.univ) < ∞ :=
      fun n ↦ (hle _).trans_lt (hlocV _ _)
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (retainedMarkedConfig F M c ω W_T).toReal
    have hW_le_k₀ : retainedMarkedConfig F M c ω W_T ≤ (k₀ : ℝ≥0∞) := by
      calc retainedMarkedConfig F M c ω W_T
          = ENNReal.ofReal (retainedMarkedConfig F M c ω W_T).toReal :=
            (ENNReal.ofReal_toReal hfin_W.ne).symm
        _ ≤ ENNReal.ofReal (k₀ : ℝ) := ENNReal.ofReal_le_ofReal hk₀
        _ = (k₀ : ℝ≥0∞) := ENNReal.ofReal_natCast k₀
    have hsup : Φ_T ω = ∫⁻ p in W_T,
        preArrivalENNTrunc (p.1, retainedMarkedConfig F M c ω)
          ∂(retainedMarkedConfig F M c ω) := by
      dsimp [Φ_T]
      refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le k₀ ?_)
      · dsimp [κ_k, A_mk]; simp only [← hAmk]; split_ifs <;> simp
      · dsimp [κ_k, A_mk]; simp only [← hAmk, hW_le_k₀, ↓reduceIte, le_rfl]
    rw [hsup]
    exact setLIntegral_congr_fun hWT fun p _ ↦ preArrivalENNTrunc_eq hcov_fin
  refine ⟨Φ_T, hΦ_T_meas, hae_Φ_eq, ?_⟩
  have hfub : (∫⁻ ω, Φ_T ω ∂P) =
      ∫⁻ ω₁, ∫⁻ ξ_raw, ∫⁻ p, W_T.indicator
        (fun p ↦ preArrivalENNTrunc (p.1, retainedMarkedConfig F M c (ω₁, ξ_raw))) p
          ∂(retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw ∂P_F := by
    dsimp only [P]
    rw [coxMeasure_def, lintegral_prod _ hΦ_T_meas.aemeasurable]
    refine lintegral_congr_ae ?_
    have hae_pair := Measure.ae_ae_of_ae_prod (hae_Φ_eq.and hae_intVal)
    filter_upwards [hae_pair] with ω₁ hω₁
    refine lintegral_congr_ae ?_
    filter_upwards [hω₁] with ξ_raw ⟨hΦ_eq, _, hlocV⟩
    rw [hΦ_eq, ← lintegral_indicator hWT]
    have hcov_fin : ∀ n, retainedMarkedConfig F M c (ω₁, ξ_raw)
        (spatialCover n ×ˢ Set.univ) < ∞ :=
      fun n ↦ (retainedMarkedConfig_le_fullMarkedConfig hM hF_le (ω₁, ξ_raw) _).trans_lt
        (hlocV _ _)
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ W_T <;> simp [hp, preArrivalENNTrunc_eq hcov_fin]
  rw [hfub]
  have hmecke : (∫⁻ ω₁, ∫⁻ ξ_raw, ∫⁻ p, W_T.indicator
        (fun p ↦ preArrivalENNTrunc (p.1, retainedMarkedConfig F M c (ω₁, ξ_raw))) p
          ∂(retainedMarkedConfig F M c (ω₁, ξ_raw)) ∂P_raw ∂P_F) =
      ∫⁻ ω₁, (∫⁻ t in Set.Ioc (0 : ℝ) T,
        ENNReal.ofReal (ε * F (c * t) ω₁) *
          (∫⁻ ξ_raw, preArrivalWorkloadENN (retainedMarkedConfig F M c (ω₁, ξ_raw)) t ∂P_raw))
        ∂P_F :=
    lintegral_congr fun ω₁ ↦ mecke_cond_preArrivalWorkload_Ioc ν_B hε hM hF_stat hF_le c T ω₁
  rw [hmecke]
  let Ψ_pair : (Ω_F × ℝ) × Measure ((ℝ × ℝ) × ℝ≥0) → ℝ≥0∞ :=
    fun z ↦ preArrivalENNTrunc (z.1.2, A_mk (z.1.1, z.2))
  have hΨ_pair : Measurable Ψ_pair :=
    measurable_preArrivalENNTrunc.comp
      ((measurable_snd.comp measurable_fst).prodMk
        (hA_mk_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  let Φ_pair : Ω_F × ℝ → ℝ≥0∞ := fun q ↦ ∫⁻ ξ_raw, Ψ_pair (q, ξ_raw) ∂P_raw
  have hΦ_pair : Measurable Φ_pair := Measurable.lintegral_prod_right' hΨ_pair
  have hm_prod_F : Measurable fun q : Ω_F × ℝ ↦
      ENNReal.ofReal (ε * F (c * q.2) q.1) * Φ_pair q :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hF_stat.measurable.comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)))).mul
      hΦ_pair
  have hae_raw_cov : ∀ᵐ ξ_raw ∂P_raw, ∀ n : ℕ,
      (Measure.map Prod.fst (ξ_raw.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}))
        (spatialCover n ×ˢ Set.univ) < ∞ := by
    refine ae_all_iff.mpr fun n : ℕ ↦ ?_
    have hraw0 := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
      (coxRawIntensity ν_B (ε * M))
    have hacc := hraw0.acceptance_le (f := fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) measurable_const
    have hden1 : (ENNReal.ofReal (ε * M) • (volume.prod ν_B)).withDensity
        (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) = ENNReal.ofReal (ε * M) • (volume.prod ν_B) := by
      ext E _; simp
    rw [hden1] at hacc
    refine hacc.ae_lt_top ((measurableSet_spatialCover n).prod MeasurableSet.univ) ?_
    dsimp [spatialCover]
    rw [smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hae_mk_swap : (fun ω₁ : Ω_F ↦ ∫⁻ t in Set.Ioc (0 : ℝ) T,
        ENNReal.ofReal (ε * F (c * t) ω₁) *
          ∫⁻ ξ_raw, preArrivalWorkloadENN (retainedMarkedConfig F M c (ω₁, ξ_raw)) t ∂P_raw) =ᵐ[P_F]
      fun ω₁ : Ω_F ↦ ∫⁻ t in Set.Ioc (0 : ℝ) T,
        ENNReal.ofReal (ε * F (c * t) ω₁) * Φ_pair (ω₁, t) := by
    have hae_pair := Measure.ae_ae_of_ae_prod hae_A.ae_eq_mk
    filter_upwards [hae_pair] with ω₁ hω₁
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    congr 1
    dsimp [Φ_pair, Ψ_pair]
    refine lintegral_congr_ae ?_
    filter_upwards [hω₁, hae_raw_cov] with ξ_raw hAmk hcov
    dsimp [A_mk]
    rw [← hAmk]
    have hcov_ret : ∀ n, retainedMarkedConfig F M c (ω₁, ξ_raw)
        (spatialCover n ×ˢ Set.univ) < ∞ := fun n ↦
      (retainedMarkedConfig_le_fullMarkedConfig hM hF_le (ω₁, ξ_raw) _).trans_lt (hcov n)
    exact (preArrivalENNTrunc_eq hcov_ret).symm
  rw [lintegral_congr_ae hae_mk_swap, ← lintegral_prod _ hm_prod_F.aemeasurable,
    lintegral_prod_symm _ hm_prod_F.aemeasurable]
  have hinner_t (t : ℝ) :
      (∫⁻ ω₁, ENNReal.ofReal (ε * F (c * t) ω₁) * Φ_pair (ω₁, t) ∂P_F) =
        ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) := by
    have hm_ω : Measurable fun ω : CoxSampleSpace Ω_F ↦
        ENNReal.ofReal (ε * F (c * t) ω.1) * Ψ_pair ((ω.1, t), ω.2) :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((hF_stat.measurable_eval (c * t)).comp measurable_fst))).mul
        (hΨ_pair.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    have hprod_t : (∫⁻ ω₁, ENNReal.ofReal (ε * F (c * t) ω₁) * Φ_pair (ω₁, t) ∂P_F) =
        ∫⁻ ω, ENNReal.ofReal (ε * F (c * t) ω.1) * Ψ_pair ((ω.1, t), ω.2) ∂P := by
      dsimp only [P, Φ_pair]
      rw [coxMeasure_def, lintegral_prod _ hm_ω.aemeasurable]
      refine lintegral_congr fun ω₁ ↦ ?_
      dsimp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hprod_t]
    have hae_no_atom : ∀ᵐ ω ∂P, fullMarkedConfig ω ({t} ×ˢ Set.univ) = 0 := by
      have hP_full := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B (ε * M)
      have hmeas_c : Measurable fun ω : CoxSampleSpace Ω_F ↦
          fullMarkedConfig ω ({t} ×ˢ Set.univ) :=
        (Measure.measurable_coe ((measurableSet_singleton t).prod MeasurableSet.univ)).comp
          measurable_fullMarkedConfig
      have h0 : ∫⁻ ω, fullMarkedConfig ω ({t} ×ˢ Set.univ) ∂P = 0 := by
        have heq_l : (∫⁻ ω, fullMarkedConfig ω ({t} ×ˢ Set.univ) ∂P) =
            ∫⁻ ω, ∫⁻ p, ({t} ×ˢ (Set.univ : Set ℝ)).indicator 1 p
              ∂(fullMarkedConfig ω) ∂P :=
          lintegral_congr fun ω ↦
            (lintegral_indicator_one ((measurableSet_singleton t).prod MeasurableSet.univ)).symm
        rw [heq_l, hP_full.lintegral_lintegral_eq
          (measurable_one.indicator ((measurableSet_singleton t).prod MeasurableSet.univ)),
          lintegral_smul_measure, smul_eq_mul,
          lintegral_indicator_one ((measurableSet_singleton t).prod MeasurableSet.univ),
          Measure.prod_prod, Real.volume_singleton, zero_mul, mul_zero]
      exact lintegral_eq_zero_iff hmeas_c |>.mp h0
    have hae_shift_eq : (fun ω : CoxSampleSpace Ω_F ↦
          ENNReal.ofReal (ε * F (c * t) ω.1) * Ψ_pair ((ω.1, t), ω.2)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (ε * F (c * t) ω.1) *
          reichWorkloadENN ((retainedMarkedConfig F M c ω).markedShift t) := by
      filter_upwards [hae_A.ae_eq_mk, hae_intVal, hae_no_atom] with ω hAmk ⟨_, hlocV⟩ hno
      have hle := retainedMarkedConfig_le_fullMarkedConfig (c := c) hM hF_le ω
      have hcov_ret : ∀ n, retainedMarkedConfig F M c ω (spatialCover n ×ˢ Set.univ) < ∞ :=
        fun n ↦ (hle _).trans_lt (hlocV _ _)
      dsimp [Ψ_pair, A_mk]
      rw [← hAmk, preArrivalENNTrunc_eq hcov_ret,
        preArrivalWorkloadENN_eq_reichWorkloadENN_of_apply_singleton_eq_zero
          (le_zero_iff.mp ((hle _).trans (le_of_eq hno)))]
    rw [lintegral_congr_ae hae_shift_eq]
    exact (lintegral_mul_reichWorkloadENN_markedShift_eq P_F ν_B hB_nn hb₂_int
      hε hM hstab hF_stat hF_nonneg hF_le c t).1
  simp_rw [hinner_t]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul hT]

/-! ### Arrival-Palm normalization, marked compensation, and balance (`\label{prop:palm}`) -/

private lemma lintegral_preArrivalWorkloadENN_markedPalmMeasure_Ioc
    {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) {T : ℝ} (hT : 0 < T) :
    (∫⁻ q, preArrivalWorkloadENN q.2 0
        ∂(ProbabilityTheory.markedPalmMeasure
          (coxMeasure P_F ν_B (ε * M)) (retainedMarkedConfig F M c) volume
          (Set.Ioc (0 : ℝ) T))) =
      ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω
        ∂(coxMeasure P_F ν_B (ε * M))) := by
  let P := coxMeasure P_F ν_B (ε * M)
  have hae_A := aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c
  let A_mk := hae_A.mk (retainedMarkedConfig F M c)
  have hae_cov : ∀ᵐ ω ∂P, ∀ n, A_mk ω (spatialCover n ×ˢ Set.univ) < ∞ := by
    filter_upwards [hae_A.ae_eq_mk,
      ae_retainedMarkedConfig_cover_lt_top P_F ν_B F ε c hM hF_le] with ω hAmk hcov n
    dsimp only [A_mk]
    rw [← hAmk]
    exact hcov n
  obtain ⟨Φ_T, _, hae_ΦT, hΦT_int⟩ := lintegral_preArrivalWorkloadENN_Ioc_eq P_F ν_B hB_nn hb₂_int
    hε hM hstab hF_stat hF_nonneg hF_le c hT.le
  have hm_enn : Measurable fun q : ℝ × Measure (ℝ × ℝ) ↦ preArrivalWorkloadENN q.2 0 :=
    (measurable_preArrivalWorkloadENN 0).comp measurable_snd
  rw [markedPalmMeasure_congr_ae hae_A.ae_eq_mk,
    ProbabilityTheory.lintegral_markedPalmMeasure (P := P) hae_A.measurable_mk measurableSet_Ioc
      measurableSet_spatialCover iUnion_spatialCover hae_cov hm_enn,
    Real.volume_Ioc, sub_zero]
  have hae_congr : (fun ω ↦ ∫⁻ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ,
        preArrivalWorkloadENN ((A_mk ω).markedShift p.1) 0 ∂(A_mk ω)) =ᵐ[P] Φ_T := by
    filter_upwards [hae_A.ae_eq_mk, hae_ΦT] with ω hAmk hΦ
    rw [hΦ]
    dsimp [A_mk]
    simp_rw [← hAmk, preArrivalWorkloadENN_markedShift_zero]
  rw [lintegral_congr_ae hae_congr, hΦT_int, ENNReal.ofReal_mul hT.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Total arrival-Palm mass of `retainedMarkedConfig F M c` over any positive window `(0, T]`
equals the stationary arrival rate `ENNReal.ofReal (ε * ∫ ω₁, F 0 ω₁ ∂P_F)`. -/
theorem markedPalmMeasure_retainedMarkedConfig_Ioc_univ {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (c : ℝ) {T : ℝ} (hT : 0 < T) :
    ProbabilityTheory.markedPalmMeasure
        (coxMeasure P_F ν_B (ε * M)) (retainedMarkedConfig F M c) volume
        (Set.Ioc (0 : ℝ) T) Set.univ =
      ENNReal.ofReal (ε * ∫ ω₁, F 0 ω₁ ∂P_F) := by
  let P := coxMeasure P_F ν_B (ε * M)
  have hae_A := aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c
  let A_mk := hae_A.mk (retainedMarkedConfig F M c)
  have hae_cov : ∀ᵐ ω ∂P, ∀ n, A_mk ω (spatialCover n ×ˢ Set.univ) < ∞ := by
    filter_upwards [hae_A.ae_eq_mk,
      ae_retainedMarkedConfig_cover_lt_top P_F ν_B F ε c hM hF_le] with ω hAmk hcov n
    dsimp only [A_mk]
    rw [← hAmk]
    exact hcov n
  rw [markedPalmMeasure_congr_ae hae_A.ae_eq_mk,
    ProbabilityTheory.markedPalmMeasure_apply hae_A.measurable_mk measurableSet_Ioc
      measurableSet_spatialCover iUnion_spatialCover hae_cov MeasurableSet.univ]
  have h1 : (∫⁻ ω, ∫⁻ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ,
        (Set.univ : Set (ℝ × Measure (ℝ × ℝ))).indicator 1 (p.2, (A_mk ω).markedShift p.1)
          ∂(A_mk ω) ∂P) =
      ∫⁻ ω, retainedMarkedConfig F M c ω (Set.Ioc (0 : ℝ) T ×ˢ Set.univ) ∂P := by
    refine lintegral_congr_ae (hae_A.ae_eq_mk.mono fun ω hAmk ↦ ?_)
    dsimp [A_mk]
    simp only [← hAmk, Set.indicator_univ, Pi.one_apply, setLIntegral_one]
  rw [h1, lintegral_retainedMarkedConfig_Ioc_eq P_F ν_B hε hM hF_stat hF_nonneg hF_le c hT.le,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hT.le,
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- Total mass of `arrivalMarkedPalmMeasure` equals `ENNReal.ofReal (ε * ∫ ω₁, F 0 ω₁ ∂P_F)`. -/
theorem arrivalMarkedPalmMeasure_univ {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M) (c : ℝ) :
    arrivalMarkedPalmMeasure P_F ν_B F M ε c Set.univ =
      ENNReal.ofReal (ε * ∫ ω₁, F 0 ω₁ ∂P_F) := by
  rw [arrivalMarkedPalmMeasure_def]
  exact markedPalmMeasure_retainedMarkedConfig_Ioc_univ P_F ν_B hε hM
    hF_stat hF_nonneg hF_le c zero_lt_one

/-- Explicit rate-normalized form and probability-measure property of `arrivalPalmLaw` whenever
`0 < ε` and `0 < ∫ ω₁, F 0 ω₁ ∂P_F`. -/
theorem arrivalPalmLaw_eq_smul_and_isProbabilityMeasure {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (ha_pos : 0 < ∫ ω₁, F 0 ω₁ ∂P_F) (c : ℝ) :
    arrivalPalmLaw P_F ν_B F M ε c =
      (ENNReal.ofReal (ε * ∫ ω₁, F 0 ω₁ ∂P_F))⁻¹ • arrivalMarkedPalmMeasure P_F ν_B F M ε c ∧
    IsProbabilityMeasure (arrivalPalmLaw P_F ν_B F M ε c) := by
  have huniv := arrivalMarkedPalmMeasure_univ P_F ν_B hε.le hM hF_stat hF_nonneg hF_le c
  have hpos : 0 < ENNReal.ofReal (ε * ∫ ω₁, F 0 ω₁ ∂P_F) :=
    ENNReal.ofReal_pos.mpr (mul_pos hε ha_pos)
  refine ⟨by rw [arrivalPalmLaw_def, huniv], ⟨?_⟩⟩
  rw [arrivalPalmLaw_def, smul_apply, smul_eq_mul, huniv,
    ENNReal.inv_mul_cancel hpos.ne' ENNReal.ofReal_ne_top]

/-- Marked-compensation / arrival-Palm identity (`\eqref{eq:palm}`): under `b₂ = 𝔼[B²] < ∞`,
`0 < ε`, `0 < a = 𝔼[F(0)]`, and `ε M b₁ < 1`, the pre-arrival workload is integrable under the
arrival-Palm probability law `arrivalPalmLaw` and its expectation `palmWaitingMean` equals
`𝔼[λ_{ε,c}(0) V(0)] / (ε a)`. -/
theorem palmWaitingMean_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (ha_pos : 0 < ∫ ω₁, F 0 ω₁ ∂P_F) (c : ℝ) :
    Integrable (fun q ↦ preArrivalWorkload q.2 0) (arrivalPalmLaw P_F ν_B F M ε c) ∧
    palmWaitingMean P_F ν_B F M ε c =
      (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂(coxMeasure P_F ν_B (ε * M))) /
        (ε * ∫ ω₁, F 0 ω₁ ∂P_F) := by
  let P := coxMeasure P_F ν_B (ε * M)
  let a := ∫ ω₁, F 0 ω₁ ∂P_F
  let μ_palm := arrivalMarkedPalmMeasure P_F ν_B F M ε c
  let P_palm := arrivalPalmLaw P_F ν_B F M ε c
  have hm_enn : Measurable fun q : ℝ × Measure (ℝ × ℝ) ↦ preArrivalWorkloadENN q.2 0 :=
    (measurable_preArrivalWorkloadENN 0).comp measurable_snd
  have hμ_lint : (∫⁻ q, preArrivalWorkloadENN q.2 0 ∂μ_palm) =
      ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) := by
    dsimp [μ_palm]
    rw [arrivalMarkedPalmMeasure_def]
    exact lintegral_preArrivalWorkloadENN_markedPalmMeasure_Ioc P_F ν_B hB_nn hb₂_int
      hε.le hM hstab hF_stat hF_nonneg hF_le c zero_lt_one
  have hpalm_smul := (arrivalPalmLaw_eq_smul_and_isProbabilityMeasure P_F ν_B
    hε hM hF_stat hF_nonneg hF_le ha_pos c).1
  have hεa_pos : 0 < ε * a := mul_pos hε ha_pos
  have hFV_nn : 0 ≤ ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (mul_nonneg hε.le (hF_nonneg 0 ω.1))
      (retainedWorkload_nonneg F M c 0 ω)
  have hPpalm_lint : (∫⁻ q, preArrivalWorkloadENN q.2 0 ∂P_palm) =
      ENNReal.ofReal ((∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) / (ε * a)) := by
    dsimp [P_palm]
    rw [hpalm_smul, lintegral_smul_measure, smul_eq_mul, hμ_lint,
      ENNReal.ofReal_div_of_pos hεa_pos]
    dsimp only [a]
    rw [div_eq_mul_inv, mul_comm]
  have hae_fin : ∀ᵐ q ∂P_palm, preArrivalWorkloadENN q.2 0 < ⊤ := by
    refine ae_lt_top hm_enn ?_
    rw [hPpalm_lint]
    exact ENNReal.ofReal_ne_top
  have hint_palm : Integrable (fun q : ℝ × Measure (ℝ × ℝ) ↦ preArrivalWorkload q.2 0) P_palm := by
    refine ⟨((measurable_preArrivalWorkload 0).comp measurable_snd).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq_n : (∫⁻ q, ‖preArrivalWorkload q.2 0‖ₑ ∂P_palm) =
        ∫⁻ q, preArrivalWorkloadENN q.2 0 ∂P_palm := by
      refine lintegral_congr_ae (hae_fin.mono fun q hfin ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (preArrivalWorkload_nonneg q.2 0),
        preArrivalWorkload_apply, ENNReal.ofReal_toReal hfin.ne]
    rw [heq_n, hPpalm_lint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_palm, ?_⟩
  rw [palmWaitingMean_def]
  have heq_fn : (fun q : ℝ × Measure (ℝ × ℝ) ↦ preArrivalWorkload q.2 0) =
      fun q ↦ (preArrivalWorkloadENN q.2 0).toReal :=
    funext fun q ↦ preArrivalWorkload_apply q.2 0
  change (∫ q, preArrivalWorkload q.2 0 ∂P_palm) = _
  rw [heq_fn, integral_toReal hm_enn.aemeasurable hae_fin, hPpalm_lint,
    ENNReal.toReal_ofReal (div_nonneg hFV_nn hεa_pos.le)]

/-- Window-`(0, T]` expected pre-arrival workload sum identity (`Section 8`): for every `T ≥ 0`,
the sum of pre-arrival workloads over arrivals in `(0, T]` is integrable and its expectation
equals both `T * ε * a * palmWaitingMean P_F ν_B F M ε c` and
`T * 𝔼[λ_{ε,c}(0) V(0)]`. -/
theorem integral_preArrivalWorkload_Ioc_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (ha_pos : 0 < ∫ ω₁, F 0 ω₁ ∂P_F)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let P := coxMeasure P_F ν_B (ε * M)
    let a := ∫ ω₁, F 0 ω₁ ∂P_F
    Integrable (fun ω ↦ ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ,
      preArrivalWorkload (retainedMarkedConfig F M c ω) p.1
        ∂(retainedMarkedConfig F M c ω)) P ∧
    (∫ ω, ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ,
        preArrivalWorkload (retainedMarkedConfig F M c ω) p.1
          ∂(retainedMarkedConfig F M c ω) ∂P) =
      T * ε * a * palmWaitingMean P_F ν_B F M ε c ∧
    (∫ ω, ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ,
        preArrivalWorkload (retainedMarkedConfig F M c ω) p.1
          ∂(retainedMarkedConfig F M c ω) ∂P) =
      T * ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P := by
  intro P a
  let W_T : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) T ×ˢ Set.univ
  obtain ⟨Φ_T, hΦ_T_meas, hae_ΦT, hΦT_lint⟩ := lintegral_preArrivalWorkloadENN_Ioc_eq
    P_F ν_B hB_nn hb₂_int hε.le hM hstab hF_stat hF_nonneg hF_le c hT
  have hae_ΦT_fin : ∀ᵐ ω ∂P, Φ_T ω < ⊤ := by
    refine ae_lt_top hΦ_T_meas ?_
    rw [hΦT_lint]; exact ENNReal.ofReal_ne_top
  have hae_cov := ae_retainedMarkedConfig_cover_lt_top P_F ν_B F ε c hM hF_le
  have hae_toReal : (fun ω ↦ ∫ p in W_T,
        preArrivalWorkload (retainedMarkedConfig F M c ω) p.1
          ∂(retainedMarkedConfig F M c ω)) =ᵐ[P]
      fun ω ↦ (Φ_T ω).toReal := by
    filter_upwards [hae_ΦT, hae_ΦT_fin, hae_cov] with ω hΦ_eq hΦ_fin hcov
    have hlint_fin : (∫⁻ p in W_T,
        preArrivalWorkloadENN (retainedMarkedConfig F M c ω) p.1
          ∂(retainedMarkedConfig F M c ω)) < ⊤ := hΦ_eq ▸ hΦ_fin
    have hm_p : Measurable fun p : ℝ × ℝ ↦
        preArrivalWorkloadENN (retainedMarkedConfig F M c ω) p.1 := by
      have heq_p : (fun p : ℝ × ℝ ↦ preArrivalWorkloadENN (retainedMarkedConfig F M c ω) p.1) =
          fun p ↦ preArrivalENNTrunc (p.1, retainedMarkedConfig F M c ω) :=
        funext fun p ↦ (preArrivalENNTrunc_eq hcov).symm
      rw [heq_p]
      exact measurable_preArrivalENNTrunc.comp (measurable_fst.prodMk measurable_const)
    have hae_p_fin : ∀ᵐ p ∂((retainedMarkedConfig F M c ω).restrict W_T),
        preArrivalWorkloadENN (retainedMarkedConfig F M c ω) p.1 < ⊤ :=
      ae_lt_top hm_p hlint_fin.ne
    have heq_pr : (fun p : ℝ × ℝ ↦ preArrivalWorkload (retainedMarkedConfig F M c ω) p.1) =
        fun p ↦ (preArrivalWorkloadENN (retainedMarkedConfig F M c ω) p.1).toReal :=
      funext fun p ↦ preArrivalWorkload_apply _ p.1
    rw [heq_pr, integral_toReal hm_p.aemeasurable hae_p_fin, ← hΦ_eq]
  have hint_ΦT : Integrable (fun ω ↦ (Φ_T ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hΦ_T_meas.aemeasurable
      (by rw [hΦT_lint]; exact ENNReal.ofReal_ne_top)
  have hint_sum : Integrable (fun ω ↦ ∫ p in W_T,
      preArrivalWorkload (retainedMarkedConfig F M c ω) p.1
        ∂(retainedMarkedConfig F M c ω)) P :=
    hint_ΦT.congr hae_toReal.symm
  have hFV_nn : 0 ≤ ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (mul_nonneg hε.le (hF_nonneg 0 ω.1))
      (retainedWorkload_nonneg F M c 0 ω)
  have hsum_eq : (∫ ω, ∫ p in W_T,
        preArrivalWorkload (retainedMarkedConfig F M c ω) p.1
          ∂(retainedMarkedConfig F M c ω) ∂P) =
      T * ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P := by
    rw [integral_congr_ae hae_toReal, integral_toReal hΦ_T_meas.aemeasurable hae_ΦT_fin,
      hΦT_lint, ENNReal.toReal_ofReal (mul_nonneg hT hFV_nn)]
  have hpalm_eq := (palmWaitingMean_eq P_F ν_B hB_nn hb₂_int hε hM hstab
    hF_stat hF_nonneg hF_le ha_pos c).2
  have hε_ne : ε ≠ 0 := hε.ne'
  have ha_ne : a ≠ 0 := ha_pos.ne'
  refine ⟨hint_sum, ?_, hsum_eq⟩
  rw [hsum_eq, hpalm_eq]
  dsimp [a, P]
  field_simp [hε_ne, ha_ne]

/-- Window invariance of the normalized arrival-Palm mean pre-arrival workload across every
bounded interval `(0, T]` with `0 < T`. -/
theorem integral_preArrivalWorkload_markedPalmMeasure_Ioc_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (ha_pos : 0 < ∫ ω₁, F 0 ω₁ ∂P_F)
    (c : ℝ) {T : ℝ} (hT : 0 < T) :
    let μ_T := ProbabilityTheory.markedPalmMeasure
      (coxMeasure P_F ν_B (ε * M)) (retainedMarkedConfig F M c) volume (Set.Ioc (0 : ℝ) T)
    (∫ q, preArrivalWorkload q.2 0 ∂((μ_T Set.univ)⁻¹ • μ_T)) =
      palmWaitingMean P_F ν_B F M ε c := by
  intro μ_T
  let P := coxMeasure P_F ν_B (ε * M)
  let a := ∫ ω₁, F 0 ω₁ ∂P_F
  have hm_enn : Measurable fun q : ℝ × Measure (ℝ × ℝ) ↦ preArrivalWorkloadENN q.2 0 :=
    (measurable_preArrivalWorkloadENN 0).comp measurable_snd
  have hμT_lint : (∫⁻ q, preArrivalWorkloadENN q.2 0 ∂μ_T) =
      ENNReal.ofReal (∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) :=
    lintegral_preArrivalWorkloadENN_markedPalmMeasure_Ioc P_F ν_B hB_nn hb₂_int
      hε.le hM hstab hF_stat hF_nonneg hF_le c hT
  have huniv_T := markedPalmMeasure_retainedMarkedConfig_Ioc_univ P_F ν_B hε.le hM
    hF_stat hF_nonneg hF_le c hT
  have hεa_pos : 0 < ε * a := mul_pos hε ha_pos
  have hFV_nn : 0 ≤ ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (mul_nonneg hε.le (hF_nonneg 0 ω.1))
      (retainedWorkload_nonneg F M c 0 ω)
  have hnorm_lint : (∫⁻ q, preArrivalWorkloadENN q.2 0 ∂((μ_T Set.univ)⁻¹ • μ_T)) =
      ENNReal.ofReal ((∫ ω, ε * F 0 ω.1 * retainedWorkload F M c 0 ω ∂P) / (ε * a)) := by
    rw [lintegral_smul_measure, smul_eq_mul, hμT_lint]
    dsimp [μ_T]
    rw [huniv_T, ENNReal.ofReal_div_of_pos hεa_pos]
    dsimp only [a]
    rw [div_eq_mul_inv, mul_comm]
  have hae_fin : ∀ᵐ q ∂((μ_T Set.univ)⁻¹ • μ_T), preArrivalWorkloadENN q.2 0 < ⊤ := by
    refine ae_lt_top hm_enn ?_
    rw [hnorm_lint]
    exact ENNReal.ofReal_ne_top
  have heq_fn : (fun q : ℝ × Measure (ℝ × ℝ) ↦ preArrivalWorkload q.2 0) =
      fun q ↦ (preArrivalWorkloadENN q.2 0).toReal :=
    funext fun q ↦ preArrivalWorkload_apply q.2 0
  rw [heq_fn, integral_toReal hm_enn.aemeasurable hae_fin, hnorm_lint,
    ENNReal.toReal_ofReal (div_nonneg hFV_nn hεa_pos.le),
    (palmWaitingMean_eq P_F ν_B hB_nn hb₂_int hε hM hstab hF_stat hF_nonneg hF_le ha_pos c).2]

private lemma tendsto_meanWorkload_trunc {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ meanWorkload P_F (truncServiceMeasure (((n + 1 : ℕ) : ℝ)) ν_B) F M ε c)
      atTop (𝓝 (meanWorkload P_F ν_B F M ε c)) := by
  let P := coxMeasure P_F ν_B (ε * M)
  obtain ⟨hr_pos, hsupp_n, hstab_n, _, _⟩ :=
    truncServiceMeasure_moments_tendsto hB_nn hb₂_int hε hM hstab
  obtain ⟨hae_fin_V, hV_int, _⟩ := integrable_retainedWorkload_and_mul_of_sq
    P_F ν_B hB_nn hb₂_int hε hM hstab hF_stat hF_nonneg hF_le c
  have hae_marks_V := ae_fullMarkedConfig_marks_nonneg P_F ν_B (ε * M) hB_nn
  have hmono : Monotone fun (n : ℕ) (ω : CoxSampleSpace Ω_F) ↦
      reichWorkloadENN (truncMarkConfig (truncRadius n) (retainedMarkedConfig F M c ω)) :=
    fun m n hmn ω ↦ reichWorkloadENN_truncMarkConfig_mono
      (by dsimp [truncRadius]; exact_mod_cast Nat.add_le_add_right hmn 1) _
  have hm_n (n : ℕ) : AEMeasurable (fun ω : CoxSampleSpace Ω_F ↦
      reichWorkloadENN (truncMarkConfig (truncRadius n) (retainedMarkedConfig F M c ω))) P :=
    measurable_reichWorkloadENN.comp_aemeasurable
      ((measurable_truncMarkConfig (truncRadius n)).comp_aemeasurable
        (aemeasurable_retainedMarkedConfig P_F ν_B (ε * M) hF_stat.measurable hM hF_le c))
  have hsup_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
          reichWorkloadENN (truncMarkConfig (truncRadius n) (retainedMarkedConfig F M c ω)))
        atTop (𝓝 (reichWorkloadENN (retainedMarkedConfig F M c ω))) := by
    filter_upwards [hae_marks_V] with ω hmarks
    have hmarksA : ∀ᵐ p ∂(retainedMarkedConfig F M c ω), 0 ≤ p.2 :=
      ae_mono (retainedMarkedConfig_le_fullMarkedConfig hM hF_le ω) hmarks
    rw [← iSup_reichWorkloadENN_truncMarkConfig (retainedMarkedConfig F M c ω) hmarksA]
    exact tendsto_atTop_iSup fun m n hmn ↦ hmono hmn ω
  have hterm_n (n : ℕ) :
      (∫⁻ ω, reichWorkloadENN (truncMarkConfig (truncRadius n)
          (retainedMarkedConfig F M c ω)) ∂P) =
        ENNReal.ofReal (meanWorkload P_F (truncServiceMeasure (truncRadius n) ν_B) F M ε c) := by
    have hid := identDistrib_trunc_retainedMarkedConfig
      P_F ν_B (ε * M) hF_stat.measurable hM hF_le c (truncRadius n)
    have hl := (hid.comp measurable_reichWorkloadENN).lintegral_eq
    dsimp [Function.comp_def] at hl
    refine hl.trans ?_
    let Pn := coxMeasure P_F (truncServiceMeasure (truncRadius n) ν_B) (ε * M)
    have hV_int_n : Integrable (retainedWorkload F M c 0) Pn := by
      simpa only [pow_one] using integrable_retainedWorkload_pow
        P_F (truncServiceMeasure (truncRadius n) ν_B) (hr_pos n) (hsupp_n n) hε hM (hstab_n n)
        hF_stat.measurable hF_le c 0 1
    have hae_fin_n : ∀ᵐ ω ∂Pn, reichWorkloadENN (retainedMarkedConfig F M c ω) < ⊤ := by
      filter_upwards [ae_reichWorkloadENN_fullMarkedConfig_lt_top
        P_F (truncServiceMeasure (truncRadius n) ν_B) (hr_pos n) (hsupp_n n)
        (mul_nonneg hε hM.le) (hstab_n n)] with ω hfin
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

/-- Arrival-Palm waiting-time balance identity (`\label{prop:palm}`, `\eqref{eq:palmbalance}`):
`w_ε(c) = ε a b₂ / 2 + ε a b₁ d_ε(c)` and
`d_ε(c₂) - d_ε(c₁) = (w_ε(c₂) - w_ε(c₁)) / (ε a b₁)`. -/
theorem palm_waiting_balance {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    (hb₁_pos : 0 < ∫ b, b ∂ν_B)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (ha_pos : 0 < ∫ ω₁, F 0 ω₁ ∂P_F)
    (c c₁ c₂ : ℝ) :
    let a := ∫ ω₁, F 0 ω₁ ∂P_F
    let b₁ := ∫ b, b ∂ν_B
    let b₂ := ∫ b, b ^ 2 ∂ν_B
    meanWorkload P_F ν_B F M ε c =
      (ε * a * b₂) / 2 + ε * a * b₁ * palmWaitingMean P_F ν_B F M ε c ∧
    palmWaitingMean P_F ν_B F M ε c₂ - palmWaitingMean P_F ν_B F M ε c₁ =
      (meanWorkload P_F ν_B F M ε c₂ - meanWorkload P_F ν_B F M ε c₁) / (ε * a * b₁) := by
  intro a b₁ b₂
  have hsingle (c₀ : ℝ) :
      meanWorkload P_F ν_B F M ε c₀ =
        (ε * a * b₂) / 2 + ε * a * b₁ * palmWaitingMean P_F ν_B F M ε c₀ := by
    let P := coxMeasure P_F ν_B (ε * M)
    obtain ⟨hr_pos, hsupp_n, hstab_n, hb₁_tendsto, hb₂_tendsto⟩ :=
      truncServiceMeasure_moments_tendsto hB_nn hb₂_int hε.le hM hstab
    let ν_n (n : ℕ) : Measure ℝ := truncServiceMeasure (truncRadius n) ν_B
    have hw_tendsto := tendsto_meanWorkload_trunc P_F ν_B hB_nn hb₂_int hε.le hM hstab
      hF_stat hF_nonneg hF_le c₀
    have hFV_tendsto := (lintegral_mul_reichWorkloadENN_markedShift_eq P_F ν_B hB_nn hb₂_int
      hε.le hM hstab hF_stat hF_nonneg hF_le c₀ 0).2
    have hbal_n (n : ℕ) :
        meanWorkload P_F (ν_n n) F M ε c₀ =
          (ε * a * (∫ b, b ^ 2 ∂(ν_n n))) / 2 +
            (∫ b, b ∂(ν_n n)) *
              ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c₀ 0 ω ∂(coxMeasure P_F (ν_n n) (ε * M)) :=
      stationary_workload_balance P_F (ν_n n) (hr_pos n) (hsupp_n n) hε.le hM (hstab_n n)
        hF_stat hF_nonneg hF_le c₀
    have hlim_rhs :
        Tendsto (fun n : ℕ ↦
            (ε * a * (∫ b, b ^ 2 ∂(ν_n n))) / 2 +
              (∫ b, b ∂(ν_n n)) *
                ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c₀ 0 ω ∂(coxMeasure P_F (ν_n n) (ε * M)))
          atTop
          (𝓝 ((ε * a * b₂) / 2 +
            b₁ * ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c₀ 0 ω ∂P)) :=
      ((tendsto_const_nhds.mul hb₂_tendsto).div_const 2).add (hb₁_tendsto.mul hFV_tendsto)
    have heq_bal :
        meanWorkload P_F ν_B F M ε c₀ =
          (ε * a * b₂) / 2 + b₁ * ∫ ω, ε * F 0 ω.1 * retainedWorkload F M c₀ 0 ω ∂P :=
      tendsto_nhds_unique hw_tendsto (hlim_rhs.congr fun n ↦ (hbal_n n).symm)
    have hpalm_eq := (palmWaitingMean_eq P_F ν_B hB_nn hb₂_int hε hM hstab
      hF_stat hF_nonneg hF_le ha_pos c₀).2
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    rw [heq_bal, hpalm_eq]
    dsimp [P, a, b₁, b₂]
    field_simp [hε_ne, ha_ne]
  refine ⟨hsingle c, ?_⟩
  have h1 := hsingle c₁
  have h2 := hsingle c₂
  have hε_ne : ε ≠ 0 := hε.ne'
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hb₁_ne : b₁ ≠ 0 := hb₁_pos.ne'
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hε_ne ha_ne) hb₁_ne)]
  linarith

/-- Mean sojourn-time speed comparison (`Section 8`, `\label{prop:palm}`): since the mean customer
sojourn time `d_ε(c) + b₁` adds a speed-independent mean service time `b₁`, its difference across
any two modulation speeds `c₁, c₂` equals `(w_ε(c₂) - w_ε(c₁)) / (ε a b₁)`. -/
theorem palm_sojourn_comparison {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    (hb₁_pos : 0 < ∫ b, b ∂ν_B)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hstab : ε * M * (∫ b, b ∂ν_B) < 1)
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M)
    (ha_pos : 0 < ∫ ω₁, F 0 ω₁ ∂P_F)
    (c₁ c₂ : ℝ) :
    let a := ∫ ω₁, F 0 ω₁ ∂P_F
    let b₁ := ∫ b, b ∂ν_B
    (palmWaitingMean P_F ν_B F M ε c₂ + b₁) - (palmWaitingMean P_F ν_B F M ε c₁ + b₁) =
      (meanWorkload P_F ν_B F M ε c₂ - meanWorkload P_F ν_B F M ε c₁) / (ε * a * b₁) := by
  intro a b₁
  have hdiff := (palm_waiting_balance P_F ν_B hB_nn hb₂_int hb₁_pos hε hM hstab
    hF_stat hF_nonneg hF_le ha_pos c₁ c₁ c₂).2
  linarith

end SignTestAndPalm

end Papers.arxiv_2609_25084

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doudou Zhou, Yiran Zhang, Dian Jin, Yingye
   Zheng, Lu Tian, Tianxi Cai, "Cost-optimal Sequential Testing via Doubly Robust Q-learning",
   arXiv:2604.11165 (v1), https://arxiv.org/abs/2604.11165. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11165.BellmanPolicy
public import TauCeti.Probability.Independence.Conditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sequential MAR Identification, Importance Weights, and Double Robustness

Formalizes conditional-mean invariance under Sequential MAR (Proposition 1), stage- and
path-specific inverse probability weights, doubly robust pseudo-outcomes, product bias identities,
and the double robustness property (Proposition 2) from Section 2.3 (`subsec:weights`) and
Section 3 (`prop:dr_property`) of Doudou Zhou, Yiran Zhang, Dian Jin, Yingye Zheng, Lu Tian, and
Tianxi Cai, *Cost-optimal Sequential Testing via Doubly Robust Q-learning*, `arXiv:2604.11165v1`.

## Main declarations

- `Papers.«arxiv-2604.11165».SequentialTestingModel.pos_measure_stage1Event_of_positivity` and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.pos_measure_stage2Event_of_positivity`:
  strictly positive event probabilities and probability-measure structure on conditioned
  subpopulations under `Positivity`.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.ignorable_invariance_all`: conditional-mean
  invariance under Sequential MAR (Proposition 1, `thm:ignorable_invariance_all`).
- `Papers.«arxiv-2604.11165».SequentialTestingModel.weightStage2`,
  `Papers.«arxiv-2604.11165».SequentialTestingModel.weightStage1`,
  `Papers.«arxiv-2604.11165».SequentialTestingModel.pseudoOutcomeStage2`, and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.pseudoOutcomeStage1`: path-specific IPW
  weights (`eq:w12`, `eq:w1`) and doubly robust pseudo-outcomes (`eq:phi_lj_o`, `eq:phi_upq_j0`).
- `Papers.«arxiv-2604.11165».SequentialTestingModel.double_robustness_stage2` and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.double_robustness_stage1`: double robustness
  of stage-wise pseudo-outcomes (Proposition 2, `prop:dr_property`).

## Source correspondence

- Proposition 1 (`thm:ignorable_invariance_all`, lines 356–372): `condExp_Y_stage1_ae_eq`,
  `condExp_Y_path_ae_eq`, `condExp_contrastLabelStage2_stage1_ae_eq`,
  `condExp_contrastLabelStage2_path_ae_eq`, `condExp_contrastLabelStage1_stage1_ae_eq`,
  `condExp_Y_fullPath_ae_eq`, `ignorable_invariance_all`.
- Equations (6)–(7) (`eq:w12`, `eq:w1`): `weightStage2`, `weightStage1`.
- Equations (`eq:phi_lj_o`, `eq:phi_upq_j0`): `pseudoOutcomeStage2`, `pseudoOutcomeStage1`.
- Proposition 2 (`prop:dr_property`, lines 582–597): `condExp_pseudoOutcomeStage2_sub_ae_eq`,
  `double_robustness_stage2`, `condExp_pseudoOutcomeStage1_sub_ae_eq`, `double_robustness_stage1`.
-/

namespace Papers.arxiv_2604_11165

open Filter MeasureTheory ProbabilityTheory

@[expose] public section

namespace SequentialTestingModel

variable {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
  [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂)

/-! ### 1. Positivity Consequences and Event-Conditioned Conditional Expectations -/

/-- Under `Positivity`, every first-stage acquisition event $\{S_1 = a\}$ has strictly positive
finite probability. -/
theorem pos_measure_stage1Event_of_positivity (hPos : Positivity M) (a : Action) :
    0 < M.prob (M.stage1Event a) ∧ M.prob (M.stage1Event a) ≠ ⊤ := by
  refine ⟨?_, measure_ne_top M.prob _⟩
  rcases hPos with ⟨c, hc_pos, _, h0, _⟩
  have hmeas := M.measurableSet_stage1Event a
  have hint_eq : ∫ ω, M.propensityStage0 a ω ∂M.prob = M.prob.real (M.stage1Event a) := by
    rw [propensityStage0_def, integral_condExp M.sigma0_le,
      integral_indicator_const 1 hmeas, smul_eq_mul, mul_one]
  have hle : c ≤ M.prob.real (M.stage1Event a) := by
    rw [← hint_eq]
    have hconst : ∫ _, c ∂M.prob = c := by
      simp [Measure.real, measure_univ]
    rw [← hconst]
    refine integral_mono_ae (integrable_const c) integrable_condExp ?_
    filter_upwards [h0 a] with ω hω
    exact hω.1
  have hreal_pos : 0 < M.prob.real (M.stage1Event a) := hc_pos.trans_le hle
  rw [Measure.real, ENNReal.toReal_pos_iff] at hreal_pos
  exact hreal_pos.1

/-- Under `Positivity`, the conditioned measure $P(\cdot \mid S_1 = j)$ is a probability
measure. -/
theorem isProbabilityMeasure_condMeasureStage1 (hPos : Positivity M) (j : TestId) :
    IsProbabilityMeasure (M.condMeasureStage1 j) := by
  rw [condMeasureStage1_def]
  exact cond_isProbabilityMeasure (M.pos_measure_stage1Event_of_positivity hPos (.acquire j)).1.ne'

/-- Factoring the ordered path conditional measure $P(\cdot \mid S_1 = j, S_2 = a)$ through
$P(\cdot \mid S_1 = j)$. -/
theorem condMeasurePath_eq_cond_condMeasureStage1 (j : TestId) (a : Action) :
    M.condMeasurePath j a =
      ProbabilityTheory.cond (M.condMeasureStage1 j) {ω | M.S₂ ω = a} := by
  have hinter : M.stage1Event (.acquire j) ∩ {ω | M.S₂ ω = a} = M.stage2Event j a := by
    ext ω; simp [stage1Event_def, stage2Event_def]
  rw [condMeasureStage1_def, condMeasurePath_def, ← hinter]
  exact (cond_cond_eq_cond_inter' (M.measurableSet_stage1Event (.acquire j))
    (M.measurable_S₂ (measurableSet_singleton a))
    (measure_ne_top M.prob _)).symm

/-- Under `Positivity`, the second-stage continuation event $\{S_2 = j^c\}$ has strictly positive
probability under $P(\cdot \mid S_1 = j)$. -/
theorem pos_condMeasureStage1_stage2_of_positivity (hPos : Positivity M) (j : TestId) :
    0 < (M.condMeasureStage1 j) {ω | M.S₂ ω = .acquire j.other} ∧
      (M.condMeasureStage1 j) {ω | M.S₂ ω = .acquire j.other} ≠ ⊤ := by
  have : IsProbabilityMeasure (M.condMeasureStage1 j) :=
    M.isProbabilityMeasure_condMeasureStage1 hPos j
  refine ⟨?_, measure_ne_top _ _⟩
  rcases hPos with ⟨c, hc_pos, _, _, h2⟩
  have hmeas : MeasurableSet {ω | M.S₂ ω = .acquire j.other} :=
    M.measurable_S₂ (measurableSet_singleton _)
  have hint_eq : ∫ ω, M.propensityStage2 j ω ∂M.condMeasureStage1 j =
      (M.condMeasureStage1 j).real {ω | M.S₂ ω = .acquire j.other} := by
    rw [propensityStage2_def, integral_condExp (M.sigmaStage_le j),
      integral_indicator_const 1 hmeas, smul_eq_mul, mul_one]
  have hle : c ≤ (M.condMeasureStage1 j).real {ω | M.S₂ ω = .acquire j.other} := by
    rw [← hint_eq]
    have hconst : ∫ _, c ∂M.condMeasureStage1 j = c := by
      simp [Measure.real, measure_univ]
    rw [← hconst]
    refine integral_mono_ae (integrable_const c) integrable_condExp ?_
    filter_upwards [h2 j] with ω hω
    exact hω.1
  have hreal_pos : 0 < (M.condMeasureStage1 j).real {ω | M.S₂ ω = .acquire j.other} :=
    hc_pos.trans_le hle
  rw [Measure.real, ENNReal.toReal_pos_iff] at hreal_pos
  exact hreal_pos.1

/-- Under `Positivity`, every ordered full-acquisition path event $\{S_1 = j, S_2 = j^c\}$ has
strictly positive finite probability. -/
theorem pos_measure_stage2Event_of_positivity (hPos : Positivity M) (j : TestId) :
    0 < M.prob (M.stage2Event j (.acquire j.other)) ∧
      M.prob (M.stage2Event j (.acquire j.other)) ≠ ⊤ := by
  refine ⟨?_, measure_ne_top M.prob _⟩
  have h1 := M.pos_measure_stage1Event_of_positivity hPos (.acquire j)
  have h2 := M.pos_condMeasureStage1_stage2_of_positivity hPos j
  have hcond : (M.condMeasureStage1 j) {ω | M.S₂ ω = .acquire j.other} =
      (M.prob (M.stage1Event (.acquire j)))⁻¹ * M.prob (M.stage2Event j (.acquire j.other)) := by
    rw [condMeasureStage1_def, cond_apply (M.measurableSet_stage1Event (.acquire j))]
    have hinter : M.stage1Event (.acquire j) ∩ {ω | M.S₂ ω = .acquire j.other} =
        M.stage2Event j (.acquire j.other) := by
      ext ω; simp [stage1Event_def, stage2Event_def]
    rw [hinter]
  rw [hcond] at h2
  exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul h2.1.ne')

/-- Under `Positivity`, the ordered path conditional measure $P(\cdot \mid S_1 = j, S_2 = j^c)$
is a probability measure. -/
theorem isProbabilityMeasure_condMeasurePath (hPos : Positivity M) (j : TestId) :
    IsProbabilityMeasure (M.condMeasurePath j (.acquire j.other)) := by
  rw [condMeasurePath_def]
  exact cond_isProbabilityMeasure (M.pos_measure_stage2Event_of_positivity hPos j).1.ne'

private theorem integrable_cond_of_integrable {μ : Measure Ω}
    {E : Set Ω} (hE_pos : μ E ≠ 0) {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable f (ProbabilityTheory.cond μ E) := by
  rw [ProbabilityTheory.cond]
  exact hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hE_pos)

omit [MeasurableSpace Ω] in
/-- **Bayes conditional expectation identity** for conditioning a finite measure $\mu$ on an
event $E$ of positive measure: $\mathbb{E}_\mu[\mathbb{I}_E f \mid \mathcal{G}] =
\mathbb{E}_\mu[\mathbb{I}_E \mid \mathcal{G}] \cdot \mathbb{E}_{\mu(\cdot \mid E)}[f \mid
\mathcal{G}]$ almost surely. -/
theorem condExp_indicator_mul_ae_eq_condExp_mul_cond {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : mG ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet E) (hE_pos : μ E ≠ 0)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[E.indicator (fun _ ↦ (1 : ℝ)) * f | mG] =ᵐ[μ]
      fun ω ↦ μ[E.indicator (fun _ ↦ (1 : ℝ)) | mG] ω *
        (ProbabilityTheory.cond μ E)[f | mG] ω := by
  have hE_top : μ E ≠ ⊤ := measure_ne_top μ E
  have hreal_ne : μ.real E ≠ 0 :=
    (ENNReal.toReal_pos_iff.mpr ⟨pos_iff_ne_zero.mpr hE_pos, lt_top_iff_ne_top.mpr hE_top⟩).ne'
  have hind_bd : ∀ᵐ ω ∂μ, ‖E.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hind_meas : Measurable (E.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator hE
  have hprod_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ)) * f) μ :=
    hf.bdd_mul hind_meas.aestronglyMeasurable hind_bd
  set g : Ω → ℝ := (ProbabilityTheory.cond μ E)[f | mG]
  have hg_sm : StronglyMeasurable[mG] g := stronglyMeasurable_condExp
  have hg_cond_int : Integrable g (ProbabilityTheory.cond μ E) := integrable_condExp
  have hg_restrict_int : Integrable g (μ.restrict E) := by
    have hsmul : (μ E) • ProbabilityTheory.cond μ E = μ.restrict E := by
      rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hE_pos hE_top, one_smul]
    rw [← hsmul]
    exact hg_cond_int.smul_measure hE_top
  have hind_g_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ)) * g) μ := by
    have heq : E.indicator (fun _ ↦ (1 : ℝ)) * g = E.indicator g := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω]
    rw [heq]
    exact (integrable_indicator_iff hE).mpr hg_restrict_int
  have hce_mul : μ[E.indicator (fun _ ↦ (1 : ℝ)) * g | mG] =ᵐ[μ]
      fun ω ↦ μ[E.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * g ω :=
    condExp_mul_of_stronglyMeasurable_right hg_sm hind_g_int
      ((integrable_const 1).indicator hE)
  have hnonneg : 0 ≤ᵐ[μ] μ[E.indicator (fun _ ↦ (1 : ℝ)) | mG] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have habs_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ)) * fun ω ↦ |g ω|) μ := by
    have heq : (E.indicator (fun _ ↦ (1 : ℝ)) * fun ω ↦ |g ω|) = E.indicator (fun ω ↦ |g ω|) := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω]
    rw [heq]
    exact (integrable_indicator_iff hE).mpr hg_restrict_int.norm
  have habs_ce := condExp_mul_of_stronglyMeasurable_right hg_sm.norm habs_int
    ((integrable_const 1).indicator hE)
  have hrhs_hfi : HasFiniteIntegral (fun ω ↦ μ[E.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * g ω) μ := by
    have hnorm_ae : (fun ω ↦ ‖μ[E.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * g ω‖) =ᵐ[μ]
        μ[E.indicator (fun _ ↦ (1 : ℝ)) * fun ω ↦ |g ω| | mG] := by
      filter_upwards [hnonneg, habs_ce] with ω hnn hce
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact hce.symm
    have hce_nn : 0 ≤ᵐ[μ] μ[E.indicator (fun _ ↦ (1 : ℝ)) * fun ω ↦ |g ω| | mG] :=
      condExp_nonneg (Eventually.of_forall fun ω ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (abs_nonneg _))
    have hnorm_eq : ∀ᵐ ω ∂μ, ‖μ[E.indicator (fun _ ↦ (1 : ℝ)) * fun ω ↦ |g ω| | mG] ω‖ =
        ‖μ[E.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * g ω‖ := by
      filter_upwards [hnorm_ae, hce_nn] with ω h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg h2, h1]
    exact integrable_condExp.hasFiniteIntegral.congr' hnorm_eq
  have hrhs_int : Integrable (fun ω ↦ μ[E.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * g ω) μ :=
    ⟨((stronglyMeasurable_condExp.mul hg_sm).mono hm).aestronglyMeasurable, hrhs_hfi⟩
  have hrhs_sm : StronglyMeasurable[mG]
      (fun ω ↦ μ[E.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * g ω) :=
    stronglyMeasurable_condExp.mul hg_sm
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hprod_int
    (fun _ _ _ ↦ hrhs_int.integrableOn) (fun S hS _ ↦ ?_)
    hrhs_sm.aestronglyMeasurable).symm
  have hSΩ : MeasurableSet S := hm S hS
  have h1 : ∫ ω in S, μ[E.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * g ω ∂μ =
      ∫ ω in S, μ[E.indicator (fun _ ↦ (1 : ℝ)) * g | mG] ω ∂μ := by
    refine setIntegral_congr_ae hSΩ ?_
    filter_upwards [hce_mul] with ω hω _
    exact hω.symm
  have h2 : ∫ ω in S, μ[E.indicator (fun _ ↦ (1 : ℝ)) * g | mG] ω ∂μ =
      ∫ ω in S ∩ E, g ω ∂μ := by
    rw [setIntegral_condExp hm hind_g_int hS]
    have heq : E.indicator (fun _ ↦ (1 : ℝ)) * g = E.indicator g := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω]
    rw [heq, setIntegral_indicator hE, Set.inter_comm]
  have h3 : ∫ ω in S ∩ E, g ω ∂μ = ∫ ω in S ∩ E, f ω ∂μ := by
    have hcond_eq : ∫ ω in S, g ω ∂ProbabilityTheory.cond μ E =
        ∫ ω in S, f ω ∂ProbabilityTheory.cond μ E :=
      setIntegral_condExp hm (integrable_cond_of_integrable hE_pos hf) hS
    simp only [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      Measure.restrict_restrict hSΩ, ENNReal.toReal_inv, smul_eq_mul] at hcond_eq
    exact mul_left_cancel₀ (inv_ne_zero hreal_ne) hcond_eq
  rw [h1, h2, h3, ← setIntegral_indicator hE]
  refine setIntegral_congr_fun hSΩ fun ω _ ↦ ?_
  by_cases hω : ω ∈ E <;> simp [hω]

omit [MeasurableSpace Ω] in
/-- Stage-1 Bayes conditional expectation relation between `M.prob` and `M.condMeasureStage1 j`. -/
theorem condExp_stage1_indicator_mul_ae_eq {mG mΩ : MeasurableSpace Ω}
    (M : SequentialTestingModel Ω E₀ E₁ E₂) (hPos : Positivity M)
    (hm : mG ≤ mΩ) (j : TestId) {f : Ω → ℝ} (hf : Integrable f M.prob) :
    M.prob[(M.stage1Event (.acquire j)).indicator (fun _ ↦ (1 : ℝ)) * f | mG] =ᵐ[M.prob]
      fun ω ↦ M.prob[(M.stage1Event (.acquire j)).indicator (fun _ ↦ (1 : ℝ)) | mG] ω *
        (M.condMeasureStage1 j)[f | mG] ω := by
  rw [condMeasureStage1_def]
  exact condExp_indicator_mul_ae_eq_condExp_mul_cond hm
    (M.measurableSet_stage1Event (.acquire j))
    (M.pos_measure_stage1Event_of_positivity hPos (.acquire j)).1.ne' hf

omit [MeasurableSpace Ω] in
/-- Ordered-path Bayes conditional expectation relation between `M.prob` and
`M.condMeasurePath j (.acquire j.other)`. -/
theorem condExp_stage2_indicator_mul_ae_eq {mG mΩ : MeasurableSpace Ω}
    (M : SequentialTestingModel Ω E₀ E₁ E₂) (hPos : Positivity M)
    (hm : mG ≤ mΩ) (j : TestId) {f : Ω → ℝ} (hf : Integrable f M.prob) :
    M.prob[(M.stage2Event j (.acquire j.other)).indicator (fun _ ↦ (1 : ℝ)) * f | mG] =ᵐ[M.prob]
      fun ω ↦ M.prob[(M.stage2Event j (.acquire j.other)).indicator (fun _ ↦ (1 : ℝ)) | mG] ω *
        (M.condMeasurePath j (.acquire j.other))[f | mG] ω := by
  rw [condMeasurePath_def]
  exact condExp_indicator_mul_ae_eq_condExp_mul_cond hm
    (M.measurableSet_stage2Event j (.acquire j.other))
    (M.pos_measure_stage2Event_of_positivity hPos j).1.ne' hf

/-! ### 2. Conditional-Mean Invariance under Sequential MAR (Proposition 1) -/

/-- $\sigma$-algebra generated by future variables $(X_1, X_2, Y)$ after baseline. -/
abbrev futureSigma1 : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (M.X₁ ω, M.X₂ ω, M.Y ω)) inferInstance

/-- $\sigma$-algebra generated by future variables $(X_{j^c}, Y)$ after stage $j$. -/
abbrev futureSigma2 : TestId → MeasurableSpace Ω
  | .test1 => MeasurableSpace.comap (fun ω ↦ (M.X₂ ω, M.Y ω)) inferInstance
  | .test2 => MeasurableSpace.comap (fun ω ↦ (M.X₁ ω, M.Y ω)) inferInstance

private theorem futureSigma1_le : M.futureSigma1 ≤ ‹MeasurableSpace Ω› :=
  (M.measurable_X₁.prodMk (M.measurable_X₂.prodMk M.measurable_Y)).comap_le

private theorem futureSigma2_le (j : TestId) : M.futureSigma2 j ≤ ‹MeasurableSpace Ω› := by
  cases j
  · exact (M.measurable_X₂.prodMk M.measurable_Y).comap_le
  · exact (M.measurable_X₁.prodMk M.measurable_Y).comap_le

private theorem measurable_Y_futureSigma1 : Measurable[M.futureSigma1] M.Y :=
  measurable_snd.comp (measurable_snd.comp
    (comap_measurable (fun ω ↦ (M.X₁ ω, M.X₂ ω, M.Y ω))))

private theorem measurable_Y_futureSigma2 (j : TestId) : Measurable[M.futureSigma2 j] M.Y := by
  cases j
  · exact measurable_snd.comp (comap_measurable (fun ω ↦ (M.X₂ ω, M.Y ω)))
  · exact measurable_snd.comp (comap_measurable (fun ω ↦ (M.X₁ ω, M.Y ω)))

private theorem sigma12_le_sigma0_sup_futureSigma1 :
    M.sigma12 ≤ M.sigma0 ⊔ M.futureSigma1 := by
  have hX₀ : Measurable[M.sigma0 ⊔ M.futureSigma1] M.X₀ :=
    (comap_measurable M.feat0).mono le_sup_left le_rfl
  have hX₁ : Measurable[M.sigma0 ⊔ M.futureSigma1] M.X₁ :=
    (measurable_fst.comp (comap_measurable (fun ω ↦ (M.X₁ ω, M.X₂ ω, M.Y ω)))).mono
      le_sup_right le_rfl
  have hX₂ : Measurable[M.sigma0 ⊔ M.futureSigma1] M.X₂ :=
    (measurable_fst.comp (measurable_snd.comp
      (comap_measurable (fun ω ↦ (M.X₁ ω, M.X₂ ω, M.Y ω))))).mono le_sup_right le_rfl
  exact ((hX₀.prodMk hX₁).prodMk hX₂).comap_le

private theorem sigmaStage_le_sigma0_sup_futureSigma1 (j : TestId) :
    M.sigmaStage j ≤ M.sigma0 ⊔ M.futureSigma1 :=
  (M.sigmaStage_le_sigma12 j).trans M.sigma12_le_sigma0_sup_futureSigma1

private theorem sigma12_le_sigmaStage_sup_futureSigma2 (j : TestId) :
    M.sigma12 ≤ M.sigmaStage j ⊔ M.futureSigma2 j := by
  cases j
  · have hfeat1 : Measurable[M.sigma1 ⊔ M.futureSigma2 .test1] M.feat1 :=
      (comap_measurable M.feat1).mono le_sup_left le_rfl
    have hX₂ : Measurable[M.sigma1 ⊔ M.futureSigma2 .test1] M.X₂ :=
      (measurable_fst.comp (comap_measurable (fun ω ↦ (M.X₂ ω, M.Y ω)))).mono
        le_sup_right le_rfl
    exact (hfeat1.prodMk hX₂).comap_le
  · have hX₀ : Measurable[M.sigma2 ⊔ M.futureSigma2 .test2] M.X₀ :=
      (measurable_fst.comp (comap_measurable M.feat2)).mono le_sup_left le_rfl
    have hX₂ : Measurable[M.sigma2 ⊔ M.futureSigma2 .test2] M.X₂ :=
      (measurable_snd.comp (comap_measurable M.feat2)).mono le_sup_left le_rfl
    have hX₁ : Measurable[M.sigma2 ⊔ M.futureSigma2 .test2] M.X₁ :=
      (measurable_fst.comp (comap_measurable (fun ω ↦ (M.X₁ ω, M.Y ω)))).mono
        le_sup_right le_rfl
    exact ((hX₀.prodMk hX₁).prodMk hX₂).comap_le

private theorem measurable_err0_sigma0_sup_futureSigma1
    (hloss : Measurable (Function.uncurry M.loss)) (hm₀ : Measurable M.m₀) :
    Measurable[M.sigma0 ⊔ M.futureSigma1] M.err0 := by
  have hY : Measurable[M.sigma0 ⊔ M.futureSigma1] M.Y :=
    M.measurable_Y_futureSigma1.mono le_sup_right le_rfl
  have hf0 : Measurable[M.sigma0 ⊔ M.futureSigma1] M.feat0 :=
    (comap_measurable M.feat0).mono le_sup_left le_rfl
  exact (hloss.comp (hY.prodMk (hm₀.comp hf0))).add measurable_const

private theorem measurable_errStage_sigma12_sup_Y
    (hloss : Measurable (Function.uncurry M.loss)) (hm₁ : Measurable M.m₁)
    (hm₂ : Measurable M.m₂) (j : TestId) :
    Measurable[M.sigma12 ⊔ MeasurableSpace.comap M.Y inferInstance] (M.errStage j) := by
  have hY : Measurable[M.sigma12 ⊔ MeasurableSpace.comap M.Y inferInstance] M.Y :=
    (comap_measurable M.Y).mono le_sup_right le_rfl
  cases j
  · have hf1 : Measurable[M.sigma12 ⊔ MeasurableSpace.comap M.Y inferInstance] M.feat1 :=
      (comap_measurable M.feat1).mono (M.sigma1_le_sigma12.trans le_sup_left) le_rfl
    exact (hloss.comp (hY.prodMk (hm₁.comp hf1))).add measurable_const
  · have hf2 : Measurable[M.sigma12 ⊔ MeasurableSpace.comap M.Y inferInstance] M.feat2 :=
      (comap_measurable M.feat2).mono (M.sigma2_le_sigma12.trans le_sup_left) le_rfl
    exact (hloss.comp (hY.prodMk (hm₂.comp hf2))).add measurable_const

private theorem measurable_err12_sigma12_sup_Y
    (hloss : Measurable (Function.uncurry M.loss)) (hm₁₂ : Measurable M.m₁₂) :
    Measurable[M.sigma12 ⊔ MeasurableSpace.comap M.Y inferInstance] M.err12 := by
  have hY : Measurable[M.sigma12 ⊔ MeasurableSpace.comap M.Y inferInstance] M.Y :=
    (comap_measurable M.Y).mono le_sup_right le_rfl
  have hf12 : Measurable[M.sigma12 ⊔ MeasurableSpace.comap M.Y inferInstance] M.feat12 :=
    (comap_measurable M.feat12).mono le_sup_left le_rfl
  exact (hloss.comp (hY.prodMk (hm₁₂.comp hf12))).add measurable_const

private theorem sigma12_sup_Y_le_sigma0_sup_futureSigma1 :
    M.sigma12 ⊔ MeasurableSpace.comap M.Y inferInstance ≤ M.sigma0 ⊔ M.futureSigma1 :=
  sup_le M.sigma12_le_sigma0_sup_futureSigma1
    (M.measurable_Y_futureSigma1.comap_le.trans le_sup_right)

private theorem sigma12_sup_Y_le_sigmaStage_sup_futureSigma2 (j : TestId) :
    M.sigma12 ⊔ MeasurableSpace.comap M.Y inferInstance ≤ M.sigmaStage j ⊔ M.futureSigma2 j :=
  sup_le (M.sigma12_le_sigmaStage_sup_futureSigma2 j)
    ((M.measurable_Y_futureSigma2 j).comap_le.trans le_sup_right)

omit [MeasurableSpace Ω] in
private theorem condExp_stage1_indicator_of_le {mG mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (M : SequentialTestingModel Ω E₀ E₁ E₂) (hMAR : SequentialMAR M)
    (hm0 : M.sigma0 ≤ mG) (hm1 : mG ≤ M.sigma0 ⊔ M.futureSigma1) (a : Action) :
    M.prob[(M.stage1Event a).indicator (fun _ ↦ (1 : ℝ)) | mG] =ᵐ[M.prob]
      M.propensityStage0 a := by
  have hset : MeasurableSet[MeasurableSpace.comap M.S₁ inferInstance] (M.stage1Event a) :=
    ⟨{a}, measurableSet_singleton a, rfl⟩
  have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    M.futureSigma1_le M.sigma0_le M.measurable_S₁.comap_le hMAR.stage1_indep.symm hset
  rw [sup_comm] at hproj
  have hm_le : mG ≤ mΩ :=
    hm1.trans (sup_le M.sigma0_le M.futureSigma1_le)
  have hsup_le : M.sigma0 ⊔ M.futureSigma1 ≤ mΩ :=
    sup_le M.sigma0_le M.futureSigma1_le
  have htower := condExp_condExp_of_le hm1 hsup_le
    (μ := M.prob) (f := (M.stage1Event a).indicator (fun _ ↦ (1 : ℝ)))
  have hsm0 : StronglyMeasurable[mG] (M.propensityStage0 a) :=
    (M.stronglyMeasurable_propensityStage0 a).mono hm0
  have hint0 : Integrable (M.propensityStage0 a) M.prob := integrable_condExp
  exact htower.symm.trans ((condExp_congr_ae hproj).trans
    (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm_le hsm0 hint0)))

omit [MeasurableSpace Ω] in
private theorem condExp_stage2_indicator_of_le {mG mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (M : SequentialTestingModel Ω E₀ E₁ E₂) (hMAR : SequentialMAR M) (hPos : Positivity M)
    (j : TestId) (hm0 : M.sigmaStage j ≤ mG) (hm1 : mG ≤ M.sigmaStage j ⊔ M.futureSigma2 j) :
    (M.condMeasureStage1 j)[{ω | M.S₂ ω = .acquire j.other}.indicator (fun _ ↦ (1 : ℝ)) | mG]
      =ᵐ[M.condMeasureStage1 j] M.propensityStage2 j := by
  have : IsProbabilityMeasure (M.condMeasureStage1 j) :=
    M.isProbabilityMeasure_condMeasureStage1 hPos j
  have hset : MeasurableSet[MeasurableSpace.comap M.S₂ inferInstance]
      {ω | M.S₂ ω = .acquire j.other} :=
    ⟨{.acquire j.other}, measurableSet_singleton _, rfl⟩
  have hCI : CondIndep (M.sigmaStage j) (MeasurableSpace.comap M.S₂ inferInstance)
      (M.futureSigma2 j) (M.sigmaStage_le j) (M.condMeasureStage1 j) := by
    cases j
    · exact hMAR.stage2_indep_test1
    · exact hMAR.stage2_indep_test2
  have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    (M.futureSigma2_le j) (M.sigmaStage_le j) M.measurable_S₂.comap_le hCI.symm hset
  rw [sup_comm] at hproj
  have hm_le : mG ≤ mΩ :=
    hm1.trans (sup_le (M.sigmaStage_le j) (M.futureSigma2_le j))
  have hsup_le : M.sigmaStage j ⊔ M.futureSigma2 j ≤ mΩ :=
    sup_le (M.sigmaStage_le j) (M.futureSigma2_le j)
  have htower := condExp_condExp_of_le hm1 hsup_le
    (μ := M.condMeasureStage1 j)
    (f := {ω | M.S₂ ω = .acquire j.other}.indicator (fun _ ↦ (1 : ℝ)))
  have hsm0 : StronglyMeasurable[mG] (M.propensityStage2 j) :=
    (M.stronglyMeasurable_propensityStage2 j).mono hm0
  have hint0 : Integrable (M.propensityStage2 j) (M.condMeasureStage1 j) := integrable_condExp
  exact htower.symm.trans ((condExp_congr_ae hproj).trans
    (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm_le hsm0 hint0)))

omit [MeasurableSpace Ω] in
/-- Promoting an a.e. equality under $P(\cdot \mid S_1 = j)$ between $\mathcal{G}$-measurable
functions (for $\sigma(\mathbf{X}_0) \subseteq \mathcal{G} \subseteq \sigma(\mathbf{X}_{12}, Y)$)
to a.e. equality under the population measure $P$. -/
theorem ae_eq_of_ae_eq_condMeasureStage1_of_stronglyMeasurable {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω]
    (M : SequentialTestingModel Ω E₀ E₁ E₂) (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hm0 : M.sigma0 ≤ mG) (hm1 : mG ≤ M.sigma0 ⊔ M.futureSigma1) (j : TestId)
    {g₁ g₂ : Ω → ℝ} (hg₁ : StronglyMeasurable[mG] g₁) (hg₂ : StronglyMeasurable[mG] g₂)
    (hae : g₁ =ᵐ[M.condMeasureStage1 j] g₂) :
    g₁ =ᵐ[M.prob] g₂ := by
  let N : Set Ω := {ω | g₁ ω ≠ g₂ ω}
  have hN_m : MeasurableSet[mG] N := (measurableSet_eq_fun hg₁.measurable hg₂.measurable).compl
  have hm_le : mG ≤ mΩ :=
    hm1.trans (sup_le M.sigma0_le M.futureSigma1_le)
  have hN_meas : MeasurableSet N := hm_le N hN_m
  have hN_cond : (M.condMeasureStage1 j) N = 0 := ae_iff.mp hae
  rw [condMeasureStage1_def, cond_apply (M.measurableSet_stage1Event (.acquire j)),
    mul_eq_zero] at hN_cond
  have hinv_ne : (M.prob (M.stage1Event (.acquire j)))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (M.pos_measure_stage1Event_of_positivity hPos (.acquire j)).2
  have hinter_null : M.prob (M.stage1Event (.acquire j) ∩ N) = 0 :=
    hN_cond.resolve_left hinv_ne
  let ind₁ : Ω → ℝ := (M.stage1Event (.acquire j)).indicator (fun _ ↦ (1 : ℝ))
  have hind₁_int : Integrable ind₁ M.prob :=
    (integrable_const 1).indicator (M.measurableSet_stage1Event (.acquire j))
  have hset_zero : ∫ ω in N, M.prob[ind₁ | mG] ω ∂M.prob = 0 := by
    rw [setIntegral_condExp hm_le hind₁_int hN_m]
    dsimp only [ind₁]
    rw [setIntegral_indicator (M.measurableSet_stage1Event (.acquire j)), setIntegral_const,
      Measure.real, Set.inter_comm, hinter_null, ENNReal.toReal_zero, zero_smul]
  rcases hPos with ⟨c, hc_pos, _, h0, _⟩
  have hpos_ae : ∀ᵐ ω ∂M.prob, 0 < M.prob[ind₁ | mG] ω := by
    filter_upwards [M.condExp_stage1_indicator_of_le hMAR hm0 hm1 (.acquire j),
      h0 (.acquire j)] with ω hproj hc
    rw [hproj]
    exact hc_pos.trans_le hc.1
  have hnonneg_ae : 0 ≤ᵐ[M.prob] M.prob[ind₁ | mG] :=
    hpos_ae.mono fun _ h ↦ h.le
  have hzero_on : ∀ᵐ ω ∂M.prob.restrict N, M.prob[ind₁ | mG] ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hnonneg_ae)
      integrable_condExp.integrableOn).mp hset_zero
  rw [ae_restrict_iff' hN_meas] at hzero_on
  change ∀ᵐ ω ∂M.prob, g₁ ω = g₂ ω
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hpos_ae.and hzero_on))
  intro ⟨hpos, hzero⟩
  exact hpos.ne' (hzero hω)

omit [MeasurableSpace Ω] in
private theorem condExp_stage1_ae_eq_of_le {mG mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (M : SequentialTestingModel Ω E₀ E₁ E₂) (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hm0 : M.sigma0 ≤ mG) (hm1 : mG ≤ M.sigma0 ⊔ M.futureSigma1) (j : TestId)
    {f : Ω → ℝ} (hf_sm : StronglyMeasurable[M.sigma0 ⊔ M.futureSigma1] f)
    (hf_int : Integrable f M.prob) :
    (M.condMeasureStage1 j)[f | mG] =ᵐ[M.prob] M.prob[f | mG] := by
  let ind₁ : Ω → ℝ := (M.stage1Event (.acquire j)).indicator (fun _ ↦ (1 : ℝ))
  have hind₁_meas : Measurable ind₁ :=
    measurable_const.indicator (M.measurableSet_stage1Event (.acquire j))
  have hind₁_int : Integrable ind₁ M.prob :=
    (integrable_const 1).indicator (M.measurableSet_stage1Event (.acquire j))
  have hind₁_bd : ∀ᵐ ω ∂M.prob, ‖ind₁ ω‖ ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      simpa only [ind₁, norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hprod_int : Integrable (ind₁ * f) M.prob :=
    hf_int.bdd_mul hind₁_meas.aestronglyMeasurable hind₁_bd
  have hsup_le : M.sigma0 ⊔ M.futureSigma1 ≤ mΩ :=
    sup_le M.sigma0_le M.futureSigma1_le
  have hm_le : mG ≤ mΩ := hm1.trans hsup_le
  have hset : MeasurableSet[MeasurableSpace.comap M.S₁ inferInstance]
      (M.stage1Event (.acquire j)) :=
    ⟨{.acquire j}, measurableSet_singleton _, rfl⟩
  have hproj_sup : M.prob[ind₁ | M.sigma0 ⊔ M.futureSigma1] =ᵐ[M.prob]
      M.propensityStage0 (.acquire j) := by
    have h := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      M.futureSigma1_le M.sigma0_le M.measurable_S₁.comap_le hMAR.stage1_indep.symm hset
    rwa [sup_comm] at h
  have hp_sm_m : StronglyMeasurable[mG] (M.propensityStage0 (.acquire j)) :=
    (M.stronglyMeasurable_propensityStage0 (.acquire j)).mono hm0
  have hpf_int : Integrable (fun ω ↦ M.propensityStage0 (.acquire j) ω * f ω) M.prob :=
    hf_int.bdd_mul (c := 1) ((M.stronglyMeasurable_propensityStage0 (.acquire j)).mono
      M.sigma0_le).aestronglyMeasurable (ae_bdd_norm_condExp_of_ae_bdd_norm hind₁_bd)
  have hnum : M.prob[ind₁ * f | mG] =ᵐ[M.prob]
      fun ω ↦ M.propensityStage0 (.acquire j) ω * M.prob[f | mG] ω := by
    have h1 := condExp_condExp_of_le hm1 hsup_le (μ := M.prob) (f := ind₁ * f)
    have h2 : M.prob[ind₁ * f | M.sigma0 ⊔ M.futureSigma1] =ᵐ[M.prob]
        fun ω ↦ M.propensityStage0 (.acquire j) ω * f ω :=
      (condExp_mul_of_stronglyMeasurable_right hf_sm hprod_int hind₁_int).trans
        (EventuallyEq.mul hproj_sup EventuallyEq.rfl)
    exact h1.symm.trans ((condExp_congr_ae h2).trans
      (condExp_mul_of_stronglyMeasurable_left hp_sm_m hpf_int hf_int))
  have hbayes := condExp_stage1_indicator_mul_ae_eq M hPos hm_le j hf_int
  have hden := M.condExp_stage1_indicator_of_le hMAR hm0 hm1 (.acquire j)
  rcases hPos with ⟨c, hc_pos, _, h0, _⟩
  filter_upwards [hbayes, hden, hnum, h0 (.acquire j)] with ω hbayes_ω hden_ω hnum_ω hc
  have hden_ne : M.propensityStage0 (.acquire j) ω ≠ 0 := (hc_pos.trans_le hc.1).ne'
  rw [hden_ω] at hbayes_ω
  have heq : M.propensityStage0 (.acquire j) ω * (M.condMeasureStage1 j)[f | mG] ω =
      M.propensityStage0 (.acquire j) ω * M.prob[f | mG] ω :=
    hbayes_ω.symm.trans hnum_ω
  exact mul_left_cancel₀ hden_ne heq

omit [MeasurableSpace Ω] in
private theorem condExp_path_ae_eq_condMeasureStage1_of_le {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω]
    (M : SequentialTestingModel Ω E₀ E₁ E₂) (hMAR : SequentialMAR M) (hPos : Positivity M)
    (j : TestId) (hm0 : M.sigmaStage j ≤ mG) (hm1 : mG ≤ M.sigmaStage j ⊔ M.futureSigma2 j)
    {f : Ω → ℝ} (hf_sm : StronglyMeasurable[M.sigmaStage j ⊔ M.futureSigma2 j] f)
    (hf_int : Integrable f M.prob) :
    (M.condMeasurePath j (.acquire j.other))[f | mG] =ᵐ[M.condMeasureStage1 j]
      (M.condMeasureStage1 j)[f | mG] := by
  have : IsProbabilityMeasure (M.condMeasureStage1 j) :=
    M.isProbabilityMeasure_condMeasureStage1 hPos j
  have hf_μ₁ : Integrable f (M.condMeasureStage1 j) := by
    rw [condMeasureStage1_def]
    exact integrable_cond_of_integrable
      (M.pos_measure_stage1Event_of_positivity hPos (.acquire j)).1.ne' hf_int
  let S₂Event : Set Ω := {ω | M.S₂ ω = .acquire j.other}
  have hE₂ : MeasurableSet S₂Event := M.measurable_S₂ (measurableSet_singleton _)
  let ind₂ : Ω → ℝ := S₂Event.indicator (fun _ ↦ (1 : ℝ))
  have hind₂_meas : Measurable ind₂ := measurable_const.indicator hE₂
  have hind₂_int : Integrable ind₂ (M.condMeasureStage1 j) :=
    (integrable_const 1).indicator hE₂
  have hind₂_bd : ∀ᵐ ω ∂M.condMeasureStage1 j, ‖ind₂ ω‖ ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      simpa only [ind₂, norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hprod_int : Integrable (ind₂ * f) (M.condMeasureStage1 j) :=
    hf_μ₁.bdd_mul hind₂_meas.aestronglyMeasurable hind₂_bd
  have hsup_le : M.sigmaStage j ⊔ M.futureSigma2 j ≤ mΩ :=
    sup_le (M.sigmaStage_le j) (M.futureSigma2_le j)
  have hm_le : mG ≤ mΩ := hm1.trans hsup_le
  have hset : MeasurableSet[MeasurableSpace.comap M.S₂ inferInstance] S₂Event :=
    ⟨{.acquire j.other}, measurableSet_singleton _, rfl⟩
  have hCI : CondIndep (M.sigmaStage j) (MeasurableSpace.comap M.S₂ inferInstance)
      (M.futureSigma2 j) (M.sigmaStage_le j) (M.condMeasureStage1 j) := by
    cases j
    · exact hMAR.stage2_indep_test1
    · exact hMAR.stage2_indep_test2
  have hproj_sup : (M.condMeasureStage1 j)[ind₂ | M.sigmaStage j ⊔ M.futureSigma2 j]
      =ᵐ[M.condMeasureStage1 j] M.propensityStage2 j := by
    have h := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      (M.futureSigma2_le j) (M.sigmaStage_le j) M.measurable_S₂.comap_le hCI.symm hset
    rwa [sup_comm] at h
  have hp_sm_m : StronglyMeasurable[mG] (M.propensityStage2 j) :=
    (M.stronglyMeasurable_propensityStage2 j).mono hm0
  have hpf_int : Integrable (fun ω ↦ M.propensityStage2 j ω * f ω) (M.condMeasureStage1 j) :=
    hf_μ₁.bdd_mul (c := 1) ((M.stronglyMeasurable_propensityStage2 j).mono
      (M.sigmaStage_le j)).aestronglyMeasurable (ae_bdd_norm_condExp_of_ae_bdd_norm hind₂_bd)
  have hnum : (M.condMeasureStage1 j)[ind₂ * f | mG] =ᵐ[M.condMeasureStage1 j]
      fun ω ↦ M.propensityStage2 j ω * (M.condMeasureStage1 j)[f | mG] ω := by
    have h1 := condExp_condExp_of_le hm1 hsup_le
      (μ := M.condMeasureStage1 j) (f := ind₂ * f)
    have h2 : (M.condMeasureStage1 j)[ind₂ * f | M.sigmaStage j ⊔ M.futureSigma2 j]
        =ᵐ[M.condMeasureStage1 j] fun ω ↦ M.propensityStage2 j ω * f ω :=
      (condExp_mul_of_stronglyMeasurable_right hf_sm hprod_int hind₂_int).trans
        (EventuallyEq.mul hproj_sup EventuallyEq.rfl)
    exact h1.symm.trans ((condExp_congr_ae h2).trans
      (condExp_mul_of_stronglyMeasurable_left hp_sm_m hpf_int hf_μ₁))
  have hbayes := condExp_indicator_mul_ae_eq_condExp_mul_cond hm_le hE₂
    (M.pos_condMeasureStage1_stage2_of_positivity hPos j).1.ne' hf_μ₁
  rw [← M.condMeasurePath_eq_cond_condMeasureStage1 j (.acquire j.other)] at hbayes
  have hden := M.condExp_stage2_indicator_of_le hMAR hPos j hm0 hm1
  rcases hPos with ⟨c, hc_pos, _, _, h2⟩
  filter_upwards [hbayes, hden, hnum, h2 j] with ω hb hden_ω hnum_ω hc
  have hden_ne : M.propensityStage2 j ω ≠ 0 := (hc_pos.trans_le hc.1).ne'
  rw [hden_ω] at hb
  have heq : M.propensityStage2 j ω * (M.condMeasurePath j (.acquire j.other))[f | mG] ω =
      M.propensityStage2 j ω * (M.condMeasureStage1 j)[f | mG] ω :=
    hb.symm.trans hnum_ω
  exact mul_left_cancel₀ hden_ne heq

/-- **Proposition 1, Part 1a (`thm:ignorable_invariance_all`)**:
$\mathbb{E}[Y \mid \mathbf{X}_j, S_1 = j] = \mathbb{E}[Y \mid \mathbf{X}_j]$ almost surely. -/
theorem condExp_Y_stage1_ae_eq [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M) (j : TestId) :
    (M.condMeasureStage1 j)[M.Y | M.sigmaStage j] =ᵐ[M.prob] M.prob[M.Y | M.sigmaStage j] :=
  M.condExp_stage1_ae_eq_of_le hMAR hPos (M.sigma0_le_sigmaStage j)
    (M.sigmaStage_le_sigma0_sup_futureSigma1 j) j
    (M.measurable_Y_futureSigma1.mono
      (le_sup_right : M.futureSigma1 ≤ M.sigma0 ⊔ M.futureSigma1) le_rfl).stronglyMeasurable
    M.integrable_Y

/-- **Proposition 1, Part 1b (`thm:ignorable_invariance_all`)**:
$\mathbb{E}[Y \mid \mathbf{X}_j, S_1 = j, S_2 = j^c] = \mathbb{E}[Y \mid \mathbf{X}_j]$ almost
surely. -/
theorem condExp_Y_path_ae_eq [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M) (j : TestId) :
    (M.condMeasurePath j (.acquire j.other))[M.Y | M.sigmaStage j] =ᵐ[M.prob]
      M.prob[M.Y | M.sigmaStage j] := by
  have h1 := M.condExp_path_ae_eq_condMeasureStage1_of_le hMAR hPos j le_rfl le_sup_left
    ((M.measurable_Y_futureSigma2 j).mono
      (le_sup_right : M.futureSigma2 j ≤ M.sigmaStage j ⊔ M.futureSigma2 j)
      le_rfl).stronglyMeasurable M.integrable_Y
  have h1_prob := M.ae_eq_of_ae_eq_condMeasureStage1_of_stronglyMeasurable hMAR hPos
    (M.sigma0_le_sigmaStage j) (M.sigmaStage_le_sigma0_sup_futureSigma1 j) j
    stronglyMeasurable_condExp stronglyMeasurable_condExp h1
  exact h1_prob.trans (M.condExp_Y_stage1_ae_eq hMAR hPos j)

/-- **Proposition 1, Part 2a (`thm:ignorable_invariance_all`)**:
$\mathbb{E}[T_{j^c \mid j} \mid \mathbf{X}_j, S_1 = j] = \Delta^*_{j^c \mid j}(\mathbf{X}_j)$
almost surely. -/
theorem condExp_contrastLabelStage2_stage1_ae_eq [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₁ : Measurable M.m₁)
    (hm₂ : Measurable M.m₂) (hm₁₂ : Measurable M.m₁₂) (j : TestId) :
    (M.condMeasureStage1 j)[M.contrastLabelStage2 j | M.sigmaStage j] =ᵐ[M.prob]
      M.contrastStarStage2 j := by
  have hcl_meas : Measurable[M.sigma0 ⊔ M.futureSigma1] (M.contrastLabelStage2 j) :=
    ((M.measurable_err12_sigma12_sup_Y hloss hm₁₂).sub
      (M.measurable_errStage_sigma12_sup_Y hloss hm₁ hm₂ j)).mono
      M.sigma12_sup_Y_le_sigma0_sup_futureSigma1 le_rfl
  exact M.condExp_stage1_ae_eq_of_le hMAR hPos (M.sigma0_le_sigmaStage j)
    (M.sigmaStage_le_sigma0_sup_futureSigma1 j) j hcl_meas.stronglyMeasurable
    (M.integrable_contrastLabelStage2 j)

/-- **Proposition 1, Part 2b (`thm:ignorable_invariance_all`)**:
$\mathbb{E}[T_{j^c \mid j} \mid \mathbf{X}_j, S_1 = j, S_2 = j^c] =
\Delta^*_{j^c \mid j}(\mathbf{X}_j)$ almost surely. -/
theorem condExp_contrastLabelStage2_path_ae_eq [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₁ : Measurable M.m₁)
    (hm₂ : Measurable M.m₂) (hm₁₂ : Measurable M.m₁₂) (j : TestId) :
    (M.condMeasurePath j (.acquire j.other))[M.contrastLabelStage2 j | M.sigmaStage j] =ᵐ[M.prob]
      M.contrastStarStage2 j := by
  have hcl_meas : Measurable[M.sigmaStage j ⊔ M.futureSigma2 j] (M.contrastLabelStage2 j) :=
    ((M.measurable_err12_sigma12_sup_Y hloss hm₁₂).sub
      (M.measurable_errStage_sigma12_sup_Y hloss hm₁ hm₂ j)).mono
      (M.sigma12_sup_Y_le_sigmaStage_sup_futureSigma2 j) le_rfl
  have h1 := M.condExp_path_ae_eq_condMeasureStage1_of_le hMAR hPos j le_rfl le_sup_left
    hcl_meas.stronglyMeasurable (M.integrable_contrastLabelStage2 j)
  have h1_prob := M.ae_eq_of_ae_eq_condMeasureStage1_of_stronglyMeasurable hMAR hPos
    (M.sigma0_le_sigmaStage j) (M.sigmaStage_le_sigma0_sup_futureSigma1 j) j
    stronglyMeasurable_condExp stronglyMeasurable_condExp h1
  exact h1_prob.trans
    (M.condExp_contrastLabelStage2_stage1_ae_eq hMAR hPos hloss hm₁ hm₂ hm₁₂ j)

/-- **Proposition 1, Part 3 (`thm:ignorable_invariance_all`)**:
$\mathbb{E}[T_{j \mid 0} \mid \mathbf{X}_0, S_1 = j] = \Delta^*_{j \mid 0}(\mathbf{X}_0)$
almost surely. -/
theorem condExp_contrastLabelStage1_stage1_ae_eq [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₀ : Measurable M.m₀) (j : TestId) :
    (M.condMeasureStage1 j)[M.contrastLabelStage1 j | M.sigma0] =ᵐ[M.prob]
      M.contrastStarStage1 j := by
  have hq_sm : StronglyMeasurable[M.sigma0 ⊔ M.futureSigma1] (M.optValueStage2 j) :=
    (M.stronglyMeasurable_optValueStage2 j).mono (M.sigmaStage_le_sigma0_sup_futureSigma1 j)
  have herr0_sm : StronglyMeasurable[M.sigma0 ⊔ M.futureSigma1] M.err0 :=
    (M.measurable_err0_sigma0_sup_futureSigma1 hloss hm₀).stronglyMeasurable
  exact M.condExp_stage1_ae_eq_of_le hMAR hPos le_rfl le_sup_left j (hq_sm.sub herr0_sm)
    (M.integrable_contrastLabelStage1 j)

/-- **Proposition 1, Part 4 (`thm:ignorable_invariance_all`)**:
$\mathbb{E}[Y \mid \mathbf{X}_{12}, (S_1, S_2) = (1, 2)] =
\mathbb{E}[Y \mid \mathbf{X}_{12}, (S_1, S_2) = (2, 1)] = \mathbb{E}[Y \mid \mathbf{X}_{12}]$
almost surely. -/
theorem condExp_Y_fullPath_ae_eq [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M) :
    (M.condMeasurePath .test1 (.acquire .test2))[M.Y | M.sigma12] =ᵐ[M.prob]
        M.prob[M.Y | M.sigma12] ∧
      (M.condMeasurePath .test2 (.acquire .test1))[M.Y | M.sigma12] =ᵐ[M.prob]
        M.prob[M.Y | M.sigma12] := by
  have hsingle (j : TestId) :
      (M.condMeasurePath j (.acquire j.other))[M.Y | M.sigma12] =ᵐ[M.prob]
        M.prob[M.Y | M.sigma12] := by
    have hpath := M.condExp_path_ae_eq_condMeasureStage1_of_le hMAR hPos j
      (M.sigmaStage_le_sigma12 j) (M.sigma12_le_sigmaStage_sup_futureSigma2 j)
      ((M.measurable_Y_futureSigma2 j).mono
        (le_sup_right : M.futureSigma2 j ≤ M.sigmaStage j ⊔ M.futureSigma2 j)
        le_rfl).stronglyMeasurable M.integrable_Y
    have hpath_prob := M.ae_eq_of_ae_eq_condMeasureStage1_of_stronglyMeasurable hMAR hPos
      (M.sigma0_le_sigma1.trans M.sigma1_le_sigma12) M.sigma12_le_sigma0_sup_futureSigma1 j
      stronglyMeasurable_condExp stronglyMeasurable_condExp hpath
    have hstage1 := M.condExp_stage1_ae_eq_of_le hMAR hPos
      (M.sigma0_le_sigma1.trans M.sigma1_le_sigma12) M.sigma12_le_sigma0_sup_futureSigma1 j
      (M.measurable_Y_futureSigma1.mono
        (le_sup_right : M.futureSigma1 ≤ M.sigma0 ⊔ M.futureSigma1) le_rfl).stronglyMeasurable
      M.integrable_Y
    exact hpath_prob.trans hstage1
  exact ⟨hsingle .test1, hsingle .test2⟩

/-- **Proposition 1 (Conditional-mean invariance under sequential MAR,
`thm:ignorable_invariance_all`)**: combined invariance of conditional expectations of $Y$,
$T_{j^c \mid j}$, and $T_{j \mid 0}$ across observed acquisition paths. -/
theorem ignorable_invariance_all [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₀ : Measurable M.m₀)
    (hm₁ : Measurable M.m₁) (hm₂ : Measurable M.m₂) (hm₁₂ : Measurable M.m₁₂) :
    (∀ j : TestId,
      (M.condMeasureStage1 j)[M.Y | M.sigmaStage j] =ᵐ[M.prob] M.prob[M.Y | M.sigmaStage j] ∧
      (M.condMeasurePath j (.acquire j.other))[M.Y | M.sigmaStage j] =ᵐ[M.prob]
        M.prob[M.Y | M.sigmaStage j]) ∧
    (∀ j : TestId,
      (M.condMeasureStage1 j)[M.contrastLabelStage2 j | M.sigmaStage j] =ᵐ[M.prob]
        M.contrastStarStage2 j ∧
      (M.condMeasurePath j (.acquire j.other))[M.contrastLabelStage2 j | M.sigmaStage j] =ᵐ[M.prob]
        M.contrastStarStage2 j) ∧
    (∀ j : TestId,
      (M.condMeasureStage1 j)[M.contrastLabelStage1 j | M.sigma0] =ᵐ[M.prob]
        M.contrastStarStage1 j) ∧
    ((M.condMeasurePath .test1 (.acquire .test2))[M.Y | M.sigma12] =ᵐ[M.prob]
        M.prob[M.Y | M.sigma12] ∧
      (M.condMeasurePath .test2 (.acquire .test1))[M.Y | M.sigma12] =ᵐ[M.prob]
        M.prob[M.Y | M.sigma12]) :=
  ⟨fun j ↦ ⟨M.condExp_Y_stage1_ae_eq hMAR hPos j, M.condExp_Y_path_ae_eq hMAR hPos j⟩,
   fun j ↦ ⟨M.condExp_contrastLabelStage2_stage1_ae_eq hMAR hPos hloss hm₁ hm₂ hm₁₂ j,
     M.condExp_contrastLabelStage2_path_ae_eq hMAR hPos hloss hm₁ hm₂ hm₁₂ j⟩,
   fun j ↦ M.condExp_contrastLabelStage1_stage1_ae_eq hMAR hPos hloss hm₀ j,
   M.condExp_Y_fullPath_ae_eq hMAR hPos⟩

/-! ### 3. Path-Specific Importance Weights and Doubly Robust Pseudo-Outcomes -/

/-- Second-stage inverse probability weight
$w_{j^c \mid j}(\mathbf{X}_j; \pi) = \mathbb{I}(S_2 = j^c) / \pi(\mathbf{X}_j)$ (Eq. 6). -/
noncomputable def weightStage2 (j : TestId) (π : Ω → ℝ) (ω : Ω) : ℝ := by
  classical
  exact indReal (M.S₂ ω = .acquire j.other) / π ω

theorem weightStage2_def (j : TestId) (π : Ω → ℝ) :
    M.weightStage2 j π = fun ω ↦ by
      classical
      exact indReal (M.S₂ ω = .acquire j.other) / π ω := rfl

@[simp] theorem weightStage2_apply (j : TestId) (π : Ω → ℝ) (ω : Ω) :
    M.weightStage2 j π ω = by
      classical
      exact indReal (M.S₂ ω = .acquire j.other) / π ω := rfl

/-- First-stage inverse probability weight
$w_{j \mid 0}(\mathbf{X}_0; \pi) = \mathbb{I}(S_1 = j) / \pi(\mathbf{X}_0)$ (Eq. 7). -/
noncomputable def weightStage1 (j : TestId) (π : Ω → ℝ) (ω : Ω) : ℝ := by
  classical
  exact indReal (M.S₁ ω = .acquire j) / π ω

theorem weightStage1_def (j : TestId) (π : Ω → ℝ) :
    M.weightStage1 j π = fun ω ↦ by
      classical
      exact indReal (M.S₁ ω = .acquire j) / π ω := rfl

@[simp] theorem weightStage1_apply (j : TestId) (π : Ω → ℝ) (ω : Ω) :
    M.weightStage1 j π ω = by
      classical
      exact indReal (M.S₁ ω = .acquire j) / π ω := rfl

/-- Second-stage doubly robust pseudo-outcome
$\Phi_{j^c \mid j}(\Delta, \pi) = \Delta(\mathbf{X}_j) +
w_{j^c \mid j}(\mathbf{X}_j; \pi)[(\mathcal{E}_{12} - \mathcal{E}_j) - \Delta(\mathbf{X}_j)]$
(`eq:phi_lj_o`). -/
noncomputable def pseudoOutcomeStage2 (j : TestId) (Δ π : Ω → ℝ) (ω : Ω) : ℝ :=
  Δ ω + M.weightStage2 j π ω * (M.contrastLabelStage2 j ω - Δ ω)

theorem pseudoOutcomeStage2_def (j : TestId) (Δ π : Ω → ℝ) :
    M.pseudoOutcomeStage2 j Δ π =
      fun ω ↦ Δ ω + M.weightStage2 j π ω * (M.contrastLabelStage2 j ω - Δ ω) := rfl

@[simp] theorem pseudoOutcomeStage2_apply (j : TestId) (Δ π : Ω → ℝ) (ω : Ω) :
    M.pseudoOutcomeStage2 j Δ π ω =
      Δ ω + M.weightStage2 j π ω * (M.contrastLabelStage2 j ω - Δ ω) := rfl

/-- First-stage doubly robust pseudo-outcome
$\Phi_{j \mid 0}(\Delta, \pi) = \Delta(\mathbf{X}_0) +
w_{j \mid 0}(\mathbf{X}_0; \pi)[(\widetilde{Q}_j^* - \mathcal{E}_0) - \Delta(\mathbf{X}_0)]$
(`eq:phi_upq_j0`). -/
noncomputable def pseudoOutcomeStage1 (j : TestId) (Δ π : Ω → ℝ) (ω : Ω) : ℝ :=
  Δ ω + M.weightStage1 j π ω * ((M.oracleContinuation j ω - M.err0 ω) - Δ ω)

theorem pseudoOutcomeStage1_def (j : TestId) (Δ π : Ω → ℝ) :
    M.pseudoOutcomeStage1 j Δ π =
      fun ω ↦ Δ ω + M.weightStage1 j π ω * ((M.oracleContinuation j ω - M.err0 ω) - Δ ω) := rfl

@[simp] theorem pseudoOutcomeStage1_apply (j : TestId) (Δ π : Ω → ℝ) (ω : Ω) :
    M.pseudoOutcomeStage1 j Δ π ω =
      Δ ω + M.weightStage1 j π ω * ((M.oracleContinuation j ω - M.err0 ω) - Δ ω) := rfl

/-! ### 4. Product Bias Identities and Double Robustness (Proposition 2) -/

omit [MeasurableSpace Ω] in
private theorem stronglyMeasurable_inv_of_stronglyMeasurable {m : MeasurableSpace Ω}
    {w : Ω → ℝ} (hw : StronglyMeasurable[m] w) : StronglyMeasurable[m] w⁻¹ :=
  (measurable_inv.comp hw.measurable).stronglyMeasurable

omit [MeasurableSpace Ω] in
private theorem integrable_inv_mul_indicator_mul {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : mG ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet E) {w f : Ω → ℝ} {c : ℝ}
    (hw : StronglyMeasurable[mG] w) (hc : 0 < c) (hw_lb : ∀ᵐ ω ∂μ, c ≤ w ω)
    (hf : Integrable f μ) :
    Integrable (fun ω ↦ (w ω)⁻¹ * E.indicator (fun _ ↦ (1 : ℝ)) ω * f ω) μ := by
  have hind_meas : Measurable (E.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator hE
  have hrew : (fun ω ↦ (w ω)⁻¹ * E.indicator (fun _ ↦ (1 : ℝ)) ω * f ω) =
      (w⁻¹ * E.indicator (fun _ ↦ (1 : ℝ))) * f := by
    ext ω; rfl
  rw [hrew]
  refine hf.bdd_mul (c := c⁻¹)
    (((stronglyMeasurable_inv_of_stronglyMeasurable hw).mono hm).aestronglyMeasurable.mul
      hind_meas.aestronglyMeasurable) ?_
  filter_upwards [hw_lb] with ω hω
  have hw_inv : ‖(w ω)⁻¹‖ ≤ c⁻¹ := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (hc.trans_le hω)]
    exact inv_anti₀ hc hω
  have hind_le : ‖E.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 := by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  simpa only [Pi.mul_apply, Pi.inv_apply, norm_mul, mul_one] using
    mul_le_mul hw_inv hind_le (norm_nonneg _) (inv_nonneg.mpr hc.le)

/-- **Second-stage product bias identity**: for any $\sigma(\mathbf{X}_j)$-measurable nuisance
pair $(\Delta, \pi)$ with $\pi \ge c' > 0$,
$\mathbb{E}[\Phi_{j^c \mid j}(\Delta, \pi) \mid \mathbf{X}_j, S_1 = j] -
\Delta^*_{j^c \mid j}(\mathbf{X}_j) =
(\pi^*_{j^c \mid j}(\mathbf{X}_j) / \pi(\mathbf{X}_j) - 1)
(\Delta^*_{j^c \mid j}(\mathbf{X}_j) - \Delta(\mathbf{X}_j))$ almost surely. -/
theorem condExp_pseudoOutcomeStage2_sub_ae_eq [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₁ : Measurable M.m₁)
    (hm₂ : Measurable M.m₂) (hm₁₂ : Measurable M.m₁₂)
    (j : TestId) {Δ π : Ω → ℝ} {c' : ℝ}
    (hΔ : StronglyMeasurable[M.sigmaStage j] Δ) (hΔ_int : Integrable Δ M.prob)
    (hπ : StronglyMeasurable[M.sigmaStage j] π) (hc' : 0 < c')
    (hπ_lb : ∀ᵐ ω ∂M.prob, c' ≤ π ω) :
    (fun ω ↦ (M.condMeasureStage1 j)[M.pseudoOutcomeStage2 j Δ π | M.sigmaStage j] ω -
        M.contrastStarStage2 j ω) =ᵐ[M.prob]
      fun ω ↦ (M.propensityStage2 j ω / π ω - 1) * (M.contrastStarStage2 j ω - Δ ω) := by
  classical
  have : IsProbabilityMeasure (M.condMeasureStage1 j) :=
    M.isProbabilityMeasure_condMeasureStage1 hPos j
  let μ₁ := M.condMeasureStage1 j
  let S₂Event : Set Ω := {ω | M.S₂ ω = .acquire j.other}
  have hE₂ : MeasurableSet S₂Event := M.measurable_S₂ (measurableSet_singleton _)
  let ind₂ : Ω → ℝ := S₂Event.indicator (fun _ ↦ (1 : ℝ))
  have hπ_lb₁ : ∀ᵐ ω ∂μ₁, c' ≤ π ω := cond_absolutelyContinuous hπ_lb
  have h1pos : M.prob (M.stage1Event (.acquire j)) ≠ 0 :=
    (M.pos_measure_stage1Event_of_positivity hPos (.acquire j)).1.ne'
  have hΔ_int₁ : Integrable Δ μ₁ := by
    change Integrable Δ (M.condMeasureStage1 j)
    rw [condMeasureStage1_def]; exact integrable_cond_of_integrable h1pos hΔ_int
  have hT_int₁ : Integrable (M.contrastLabelStage2 j) μ₁ := by
    change Integrable (M.contrastLabelStage2 j) (M.condMeasureStage1 j)
    rw [condMeasureStage1_def]
    exact integrable_cond_of_integrable h1pos (M.integrable_contrastLabelStage2 j)
  have htermT_int : Integrable (fun ω ↦ (π ω)⁻¹ * ind₂ ω * M.contrastLabelStage2 j ω) μ₁ :=
    integrable_inv_mul_indicator_mul (M.sigmaStage_le j) hE₂ hπ hc' hπ_lb₁ hT_int₁
  have htermΔ_int : Integrable (fun ω ↦ (π ω)⁻¹ * ind₂ ω * Δ ω) μ₁ :=
    integrable_inv_mul_indicator_mul (M.sigmaStage_le j) hE₂ hπ hc' hπ_lb₁ hΔ_int₁
  have hpoint : M.pseudoOutcomeStage2 j Δ π =
      Δ + ((fun ω ↦ (π ω)⁻¹ * ind₂ ω * M.contrastLabelStage2 j ω) -
        fun ω ↦ (π ω)⁻¹ * ind₂ ω * Δ ω) := by
    ext ω
    have hind : ind₂ ω = indReal (M.S₂ ω = .acquire j.other) :=
      (indReal_eq_setIndicator S₂Event ω).symm
    simp only [Pi.add_apply, Pi.sub_apply, pseudoOutcomeStage2_apply, weightStage2_apply, hind]
    ring
  have hce_Δ : μ₁[Δ | M.sigmaStage j] = Δ :=
    condExp_of_stronglyMeasurable (M.sigmaStage_le j) hΔ hΔ_int₁
  have hind₂_meas : Measurable ind₂ := measurable_const.indicator hE₂
  have hind₂_int : Integrable ind₂ μ₁ := (integrable_const 1).indicator hE₂
  have hind₂_bd : ∀ᵐ ω ∂μ₁, ‖ind₂ ω‖ ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      simpa only [ind₂, norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hindT_int : Integrable (ind₂ * M.contrastLabelStage2 j) μ₁ :=
    hT_int₁.bdd_mul hind₂_meas.aestronglyMeasurable hind₂_bd
  have hcl_meas : Measurable[M.sigmaStage j ⊔ M.futureSigma2 j] (M.contrastLabelStage2 j) :=
    ((M.measurable_err12_sigma12_sup_Y hloss hm₁₂).sub
      (M.measurable_errStage_sigma12_sup_Y hloss hm₁ hm₂ j)).mono
      (M.sigma12_sup_Y_le_sigmaStage_sup_futureSigma2 j) le_rfl
  have hset : MeasurableSet[MeasurableSpace.comap M.S₂ inferInstance] S₂Event :=
    ⟨{.acquire j.other}, measurableSet_singleton _, rfl⟩
  have hCI : CondIndep (M.sigmaStage j) (MeasurableSpace.comap M.S₂ inferInstance)
      (M.futureSigma2 j) (M.sigmaStage_le j) μ₁ := by
    cases j
    · exact hMAR.stage2_indep_test1
    · exact hMAR.stage2_indep_test2
  have hproj_sup : μ₁[ind₂ | M.sigmaStage j ⊔ M.futureSigma2 j] =ᵐ[μ₁] M.propensityStage2 j := by
    have h := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      (M.futureSigma2_le j) (M.sigmaStage_le j) M.measurable_S₂.comap_le hCI.symm hset
    rwa [sup_comm] at h
  have hsup_le : M.sigmaStage j ⊔ M.futureSigma2 j ≤ ‹MeasurableSpace Ω› :=
    sup_le (M.sigmaStage_le j) (M.futureSigma2_le j)
  have hpf_int : Integrable (fun ω ↦ M.propensityStage2 j ω * M.contrastLabelStage2 j ω) μ₁ :=
    hT_int₁.bdd_mul (c := 1) ((M.stronglyMeasurable_propensityStage2 j).mono
      (M.sigmaStage_le j)).aestronglyMeasurable (ae_bdd_norm_condExp_of_ae_bdd_norm hind₂_bd)
  have hce_indT : μ₁[ind₂ * M.contrastLabelStage2 j | M.sigmaStage j] =ᵐ[μ₁]
      fun ω ↦ M.propensityStage2 j ω * M.contrastStarStage2 j ω := by
    have h1 := condExp_condExp_of_le
      (le_sup_left : M.sigmaStage j ≤ M.sigmaStage j ⊔ M.futureSigma2 j) hsup_le
      (μ := μ₁) (f := ind₂ * M.contrastLabelStage2 j)
    have h2 : μ₁[ind₂ * M.contrastLabelStage2 j | M.sigmaStage j ⊔ M.futureSigma2 j] =ᵐ[μ₁]
        fun ω ↦ M.propensityStage2 j ω * M.contrastLabelStage2 j ω :=
      (condExp_mul_of_stronglyMeasurable_right hcl_meas.stronglyMeasurable
        hindT_int hind₂_int).trans (EventuallyEq.mul hproj_sup EventuallyEq.rfl)
    have h3 : μ₁[M.contrastLabelStage2 j | M.sigmaStage j] =ᵐ[μ₁] M.contrastStarStage2 j :=
      cond_absolutelyContinuous
        (M.condExp_contrastLabelStage2_stage1_ae_eq hMAR hPos hloss hm₁ hm₂ hm₁₂ j)
    exact h1.symm.trans ((condExp_congr_ae h2).trans
      ((condExp_mul_of_stronglyMeasurable_left (M.stronglyMeasurable_propensityStage2 j)
        hpf_int hT_int₁).trans (EventuallyEq.mul EventuallyEq.rfl h3)))
  have hce_termT : μ₁[fun ω ↦ (π ω)⁻¹ * ind₂ ω * M.contrastLabelStage2 j ω | M.sigmaStage j]
      =ᵐ[μ₁] fun ω ↦ (π ω)⁻¹ * (M.propensityStage2 j ω * M.contrastStarStage2 j ω) := by
    have hrew : (fun ω ↦ (π ω)⁻¹ * ind₂ ω * M.contrastLabelStage2 j ω) =
        π⁻¹ * (ind₂ * M.contrastLabelStage2 j) := by
      ext ω; simp [mul_assoc]
    rw [hrew]
    exact (condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_inv_of_stronglyMeasurable hπ) (hrew ▸ htermT_int) hindT_int).trans
      (EventuallyEq.mul EventuallyEq.rfl hce_indT)
  have hce_termΔ : μ₁[fun ω ↦ (π ω)⁻¹ * ind₂ ω * Δ ω | M.sigmaStage j] =ᵐ[μ₁]
      fun ω ↦ ((π ω)⁻¹ * Δ ω) * M.propensityStage2 j ω := by
    have hrew : (fun ω ↦ (π ω)⁻¹ * ind₂ ω * Δ ω) = (π⁻¹ * Δ) * ind₂ := by
      ext ω; simp only [Pi.mul_apply, Pi.inv_apply]; ring
    rw [hrew]
    refine (condExp_mul_of_stronglyMeasurable_left
      ((stronglyMeasurable_inv_of_stronglyMeasurable hπ).mul hΔ)
      (hrew ▸ htermΔ_int) hind₂_int).trans ?_
    refine Filter.EventuallyEq.of_eq ?_
    ext ω
    change ((π ω)⁻¹ * Δ ω) * μ₁[ind₂ | M.sigmaStage j] ω =
      ((π ω)⁻¹ * Δ ω) * M.propensityStage2 j ω
    rw [propensityStage2_def]
  have hadd := condExp_add hΔ_int₁ (htermT_int.sub htermΔ_int) (M.sigmaStage j)
  have hsub := condExp_sub htermT_int htermΔ_int (M.sigmaStage j)
  have hμ₁_eq :
      (fun ω ↦ μ₁[M.pseudoOutcomeStage2 j Δ π | M.sigmaStage j] ω - M.contrastStarStage2 j ω)
      =ᵐ[μ₁] fun ω ↦ (M.propensityStage2 j ω / π ω - 1) * (M.contrastStarStage2 j ω - Δ ω) := by
    rw [hpoint]
    filter_upwards [hadd, hsub, hce_termT, hce_termΔ] with ω ha hs ht hδ
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs ht hδ
    rw [ha, hce_Δ, hs, ht, hδ]
    ring
  have hlhs_sm : StronglyMeasurable[M.sigmaStage j]
      (fun ω ↦ μ₁[M.pseudoOutcomeStage2 j Δ π | M.sigmaStage j] ω - M.contrastStarStage2 j ω) :=
    stronglyMeasurable_condExp.sub (M.stronglyMeasurable_contrastStarStage2 j)
  have hrhs_sm : StronglyMeasurable[M.sigmaStage j]
      (fun ω ↦ (M.propensityStage2 j ω / π ω - 1) * (M.contrastStarStage2 j ω - Δ ω)) :=
    (((M.stronglyMeasurable_propensityStage2 j).div hπ).sub stronglyMeasurable_const).mul
      ((M.stronglyMeasurable_contrastStarStage2 j).sub hΔ)
  exact M.ae_eq_of_ae_eq_condMeasureStage1_of_stronglyMeasurable hMAR hPos
    (M.sigma0_le_sigmaStage j) (M.sigmaStage_le_sigma0_sup_futureSigma1 j) j
    hlhs_sm hrhs_sm hμ₁_eq

/-- **Proposition 2, Part 1 (`prop:dr_property`, lines 584–590)**: double robustness of the
second-stage pseudo-outcome $\Phi_{j^c \mid j}(\Delta, \pi)$ whenever either $\Delta =
\Delta^*_{j^c \mid j}$ or $\pi = \pi^*_{j^c \mid j}$ almost surely. -/
theorem double_robustness_stage2 [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M) (hPos : Positivity M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₁ : Measurable M.m₁)
    (hm₂ : Measurable M.m₂) (hm₁₂ : Measurable M.m₁₂)
    (j : TestId) {Δ π : Ω → ℝ} {c' : ℝ}
    (hΔ : StronglyMeasurable[M.sigmaStage j] Δ) (hΔ_int : Integrable Δ M.prob)
    (hπ : StronglyMeasurable[M.sigmaStage j] π) (hc' : 0 < c')
    (hπ_lb : ∀ᵐ ω ∂M.prob, c' ≤ π ω)
    (hdr : Δ =ᵐ[M.prob] M.contrastStarStage2 j ∨ π =ᵐ[M.prob] M.propensityStage2 j) :
    (M.condMeasureStage1 j)[M.pseudoOutcomeStage2 j Δ π | M.sigmaStage j] =ᵐ[M.prob]
      M.contrastStarStage2 j := by
  have hbias := M.condExp_pseudoOutcomeStage2_sub_ae_eq hMAR hPos hloss hm₁ hm₂ hm₁₂ j
    hΔ hΔ_int hπ hc' hπ_lb
  rcases hdr with hΔ_eq | hπ_eq
  · filter_upwards [hbias, hΔ_eq] with ω hb hω
    rw [hω, sub_self, mul_zero, sub_eq_zero] at hb
    exact hb
  · filter_upwards [hbias, hπ_eq, hπ_lb] with ω hb hω hlb
    have hπ_ne : π ω ≠ 0 := (hc'.trans_le hlb).ne'
    rw [hω] at hb hπ_ne
    rw [div_self hπ_ne, sub_self, zero_mul, sub_eq_zero] at hb
    exact hb

/-- **First-stage product bias identity**: for any $\sigma(\mathbf{X}_0)$-measurable nuisance
pair $(\Delta, \pi)$ with $\pi \ge c' > 0$,
$\mathbb{E}[\Phi_{j \mid 0}(\Delta, \pi) \mid \mathbf{X}_0] - \Delta^*_{j \mid 0}(\mathbf{X}_0) =
(\pi^*_{j \mid 0}(\mathbf{X}_0) / \pi(\mathbf{X}_0) - 1)
(\Delta^*_{j \mid 0}(\mathbf{X}_0) - \Delta(\mathbf{X}_0))$ almost surely. -/
theorem condExp_pseudoOutcomeStage1_sub_ae_eq [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₀ : Measurable M.m₀)
    (hm₁ : Measurable M.m₁) (hm₂ : Measurable M.m₂)
    (j : TestId) {Δ π : Ω → ℝ} {c' : ℝ}
    (hΔ : StronglyMeasurable[M.sigma0] Δ) (hΔ_int : Integrable Δ M.prob)
    (hπ : StronglyMeasurable[M.sigma0] π) (hc' : 0 < c')
    (hπ_lb : ∀ᵐ ω ∂M.prob, c' ≤ π ω) :
    (fun ω ↦ M.prob[M.pseudoOutcomeStage1 j Δ π | M.sigma0] ω - M.contrastStarStage1 j ω)
      =ᵐ[M.prob]
      fun ω ↦ (M.propensityStage0 (.acquire j) ω / π ω - 1) *
        (M.contrastStarStage1 j ω - Δ ω) := by
  classical
  let S₁Event : Set Ω := M.stage1Event (.acquire j)
  have hE₁ : MeasurableSet S₁Event := M.measurableSet_stage1Event (.acquire j)
  let ind₁ : Ω → ℝ := S₁Event.indicator (fun _ ↦ (1 : ℝ))
  let T₁ : Ω → ℝ := fun ω ↦ M.oracleContinuation j ω - M.err0 ω
  have hT₁_int : Integrable T₁ M.prob :=
    (M.integrable_oracleContinuation j).sub M.integrable_err0
  have htermT_int : Integrable (fun ω ↦ (π ω)⁻¹ * ind₁ ω * T₁ ω) M.prob :=
    integrable_inv_mul_indicator_mul M.sigma0_le hE₁ hπ hc' hπ_lb hT₁_int
  have htermΔ_int : Integrable (fun ω ↦ (π ω)⁻¹ * ind₁ ω * Δ ω) M.prob :=
    integrable_inv_mul_indicator_mul M.sigma0_le hE₁ hπ hc' hπ_lb hΔ_int
  have hpoint : M.pseudoOutcomeStage1 j Δ π =
      Δ + ((fun ω ↦ (π ω)⁻¹ * ind₁ ω * T₁ ω) - fun ω ↦ (π ω)⁻¹ * ind₁ ω * Δ ω) := by
    ext ω
    have hind : ind₁ ω = indReal (M.S₁ ω = .acquire j) := by
      change (M.stage1Event (.acquire j)).indicator (fun _ ↦ (1 : ℝ)) ω =
        indReal (M.S₁ ω = .acquire j)
      exact (indReal_eq_setIndicator {ω' | M.S₁ ω' = .acquire j} ω).symm
    simp only [Pi.add_apply, Pi.sub_apply, pseudoOutcomeStage1_apply, weightStage1_apply,
      hind, T₁]
    ring
  have hce_Δ : M.prob[Δ | M.sigma0] = Δ :=
    condExp_of_stronglyMeasurable M.sigma0_le hΔ hΔ_int
  have hind₁_meas : Measurable ind₁ := measurable_const.indicator hE₁
  have hind₁_int : Integrable ind₁ M.prob := (integrable_const 1).indicator hE₁
  have hind₁_bd : ∀ᵐ ω ∂M.prob, ‖ind₁ ω‖ ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      simpa only [ind₁, norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hindT_int : Integrable (ind₁ * T₁) M.prob :=
    hT₁_int.bdd_mul hind₁_meas.aestronglyMeasurable hind₁_bd
  have hT₁_sm : StronglyMeasurable[M.sigma0 ⊔ M.futureSigma1] T₁ := by
    have herrStage_sm : StronglyMeasurable[M.sigma0 ⊔ M.futureSigma1] (M.errStage j) :=
      ((M.measurable_errStage_sigma12_sup_Y hloss hm₁ hm₂ j).mono
        M.sigma12_sup_Y_le_sigma0_sup_futureSigma1 le_rfl).stronglyMeasurable
    have hcs_sm : StronglyMeasurable[M.sigma0 ⊔ M.futureSigma1] (M.contrastStarStage2 j) :=
      (M.stronglyMeasurable_contrastStarStage2 j).mono
        (M.sigmaStage_le_sigma0_sup_futureSigma1 j)
    have herr0_sm : StronglyMeasurable[M.sigma0 ⊔ M.futureSigma1] M.err0 :=
      (M.measurable_err0_sigma0_sup_futureSigma1 hloss hm₀).stronglyMeasurable
    exact (herrStage_sm.add
      (measurable_const.inf hcs_sm.measurable).stronglyMeasurable).sub herr0_sm
  have hset : MeasurableSet[MeasurableSpace.comap M.S₁ inferInstance] S₁Event :=
    ⟨{.acquire j}, measurableSet_singleton _, rfl⟩
  have hproj_sup : M.prob[ind₁ | M.sigma0 ⊔ M.futureSigma1] =ᵐ[M.prob]
      M.propensityStage0 (.acquire j) := by
    have h := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      M.futureSigma1_le M.sigma0_le M.measurable_S₁.comap_le hMAR.stage1_indep.symm hset
    rwa [sup_comm] at h
  have hsup_le : M.sigma0 ⊔ M.futureSigma1 ≤ ‹MeasurableSpace Ω› :=
    sup_le M.sigma0_le M.futureSigma1_le
  have hpf_int : Integrable (fun ω ↦ M.propensityStage0 (.acquire j) ω * T₁ ω) M.prob :=
    hT₁_int.bdd_mul (c := 1) ((M.stronglyMeasurable_propensityStage0 (.acquire j)).mono
      M.sigma0_le).aestronglyMeasurable (ae_bdd_norm_condExp_of_ae_bdd_norm hind₁_bd)
  have hce_indT : M.prob[ind₁ * T₁ | M.sigma0] =ᵐ[M.prob]
      fun ω ↦ M.propensityStage0 (.acquire j) ω * M.contrastStarStage1 j ω := by
    have h1 := condExp_condExp_of_le
      (le_sup_left : M.sigma0 ≤ M.sigma0 ⊔ M.futureSigma1) hsup_le
      (μ := M.prob) (f := ind₁ * T₁)
    have h2 : M.prob[ind₁ * T₁ | M.sigma0 ⊔ M.futureSigma1] =ᵐ[M.prob]
        fun ω ↦ M.propensityStage0 (.acquire j) ω * T₁ ω :=
      (condExp_mul_of_stronglyMeasurable_right hT₁_sm hindT_int hind₁_int).trans
        (EventuallyEq.mul hproj_sup EventuallyEq.rfl)
    exact h1.symm.trans ((condExp_congr_ae h2).trans
      ((condExp_mul_of_stronglyMeasurable_left (M.stronglyMeasurable_propensityStage0 (.acquire j))
        hpf_int hT₁_int).trans (EventuallyEq.mul EventuallyEq.rfl
        (M.contrastStarStage1_ae_eq_oracle j).symm)))
  have hce_termT : M.prob[fun ω ↦ (π ω)⁻¹ * ind₁ ω * T₁ ω | M.sigma0] =ᵐ[M.prob]
      fun ω ↦ (π ω)⁻¹ * (M.propensityStage0 (.acquire j) ω * M.contrastStarStage1 j ω) := by
    have hrew : (fun ω ↦ (π ω)⁻¹ * ind₁ ω * T₁ ω) = π⁻¹ * (ind₁ * T₁) := by
      ext ω; simp [mul_assoc]
    rw [hrew]
    exact (condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_inv_of_stronglyMeasurable hπ) (hrew ▸ htermT_int) hindT_int).trans
      (EventuallyEq.mul EventuallyEq.rfl hce_indT)
  have hce_termΔ : M.prob[fun ω ↦ (π ω)⁻¹ * ind₁ ω * Δ ω | M.sigma0] =ᵐ[M.prob]
      fun ω ↦ ((π ω)⁻¹ * Δ ω) * M.propensityStage0 (.acquire j) ω := by
    have hrew : (fun ω ↦ (π ω)⁻¹ * ind₁ ω * Δ ω) = (π⁻¹ * Δ) * ind₁ := by
      ext ω; simp only [Pi.mul_apply, Pi.inv_apply]; ring
    rw [hrew]
    refine (condExp_mul_of_stronglyMeasurable_left
      ((stronglyMeasurable_inv_of_stronglyMeasurable hπ).mul hΔ)
      (hrew ▸ htermΔ_int) hind₁_int).trans ?_
    refine Filter.EventuallyEq.of_eq ?_
    ext ω
    change ((π ω)⁻¹ * Δ ω) * M.prob[ind₁ | M.sigma0] ω =
      ((π ω)⁻¹ * Δ ω) * M.propensityStage0 (.acquire j) ω
    rw [propensityStage0_def]
  have hadd := condExp_add hΔ_int (htermT_int.sub htermΔ_int) M.sigma0
  have hsub := condExp_sub htermT_int htermΔ_int M.sigma0
  rw [hpoint]
  filter_upwards [hadd, hsub, hce_termT, hce_termΔ] with ω ha hs ht hδ
  dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs ht hδ
  rw [ha, hce_Δ, hs, ht, hδ]
  ring

/-- **Proposition 2, Part 2 (`prop:dr_property`, lines 590–597)**: double robustness of the
first-stage pseudo-outcome $\Phi_{j \mid 0}(\Delta, \pi)$ whenever either $\Delta =
\Delta^*_{j \mid 0}$ or $\pi = \pi^*_{j \mid 0}$ almost surely. -/
theorem double_robustness_stage1 [StandardBorelSpace Ω]
    (hMAR : SequentialMAR M)
    (hloss : Measurable (Function.uncurry M.loss)) (hm₀ : Measurable M.m₀)
    (hm₁ : Measurable M.m₁) (hm₂ : Measurable M.m₂)
    (j : TestId) {Δ π : Ω → ℝ} {c' : ℝ}
    (hΔ : StronglyMeasurable[M.sigma0] Δ) (hΔ_int : Integrable Δ M.prob)
    (hπ : StronglyMeasurable[M.sigma0] π) (hc' : 0 < c')
    (hπ_lb : ∀ᵐ ω ∂M.prob, c' ≤ π ω)
    (hdr : Δ =ᵐ[M.prob] M.contrastStarStage1 j ∨ π =ᵐ[M.prob] M.propensityStage0 (.acquire j)) :
    M.prob[M.pseudoOutcomeStage1 j Δ π | M.sigma0] =ᵐ[M.prob] M.contrastStarStage1 j := by
  have hbias := M.condExp_pseudoOutcomeStage1_sub_ae_eq hMAR hloss hm₀ hm₁ hm₂ j
    hΔ hΔ_int hπ hc' hπ_lb
  rcases hdr with hΔ_eq | hπ_eq
  · filter_upwards [hbias, hΔ_eq] with ω hb hω
    rw [hω, sub_self, mul_zero, sub_eq_zero] at hb
    exact hb
  · filter_upwards [hbias, hπ_eq, hπ_lb] with ω hb hω hlb
    have hπ_ne : π ω ≠ 0 := (hc'.trans_le hlb).ne'
    rw [hω] at hb hπ_ne
    rw [div_self hπ_ne, sub_self, zero_mul, sub_eq_zero] at hb
    exact hb

end SequentialTestingModel

end

end Papers.arxiv_2604_11165

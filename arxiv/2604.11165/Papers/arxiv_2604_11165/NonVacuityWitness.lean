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

public import Papers.arxiv_2604_11165.OracleInequalities
public import Papers.arxiv_2604_11165.PolicyPerformance

/-!
# Concrete Non-Vacuity Instantiation for Sequential MAR, Positivity, and Stable Learners

Constructs a concrete finite-space `SequentialTestingModel` on `WitnessΩ` with positive test
costs, non-constant covariates and outcomes, and history-dependent informative missingness, and
proves that it jointly satisfies `SequentialMAR` (Assumption 1), `Positivity` (Assumption 2), and
`StableStageLearner` (Supplementary S.2).

## Main declarations

- `Papers.«arxiv-2604.11165».WitnessΩ`: concrete finite sample space `(Bool × Bool × Bool) ×
  (Action × Action)`.
- `Papers.«arxiv-2604.11165».witnessModel`: non-degenerate `SequentialTestingModel` on `WitnessΩ`.
- `Papers.«arxiv-2604.11165».witnessModel_positivity`: verification of `Positivity witnessModel`
  with $\underline{c} = 1/4$.
- `Papers.«arxiv-2604.11165».witnessModel_sequentialMAR`: verification of
  `SequentialMAR witnessModel`.
- `Papers.«arxiv-2604.11165».exists_sequentialTestingModel_nonvacuous`: joint non-vacuity theorem.

## Source correspondence

- Assumption 1 (`assump:id`) and Assumption 2 (`assump:positivity`):
  `exists_sequentialTestingModel_nonvacuous`.
-/

namespace Papers.arxiv_2604_11165

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

section NonVacuityWitness

/-- Concrete finite sample space `(X₀, X₁, X₂) × (S₁, S₂)` for non-vacuity verification. -/
abbrev WitnessΩ : Type := (Bool × Bool × Bool) × (Action × Action)

/-- Stage-1 propensity mass function $\pi^*_{a \mid 0}(x_0)$ on `WitnessΩ`. -/
noncomputable def witnessPi1 (x₀ : Bool) : Action → ℝ
  | .stop => if x₀ then 1 / 4 else 1 / 2
  | .acquire .test1 => if x₀ then 1 / 2 else 1 / 4
  | .acquire .test2 => 1 / 4

/-- Stage-2 continuation propensity mass function $\pi^*_{s_2 \mid s_1}(x_1, x_2)$ on `WitnessΩ`. -/
noncomputable def witnessPi2 (x₁ x₂ : Bool) : Action → Action → ℝ
  | .stop, .stop => 1
  | .stop, .acquire _ => 0
  | .acquire .test1, .stop => if x₁ then 1 / 3 else 2 / 3
  | .acquire .test1, .acquire .test2 => if x₁ then 2 / 3 else 1 / 3
  | .acquire .test1, .acquire .test1 => 0
  | .acquire .test2, .stop => if x₂ then 1 / 3 else 2 / 3
  | .acquire .test2, .acquire .test1 => if x₂ then 2 / 3 else 1 / 3
  | .acquire .test2, .acquire .test2 => 0

/-- Pointwise probability mass function on `WitnessΩ`. -/
noncomputable def witnessWeight (ω : WitnessΩ) : ℝ :=
  (1 / 8 : ℝ) * witnessPi1 ω.1.1 ω.2.1 * witnessPi2 ω.1.2.1 ω.1.2.2 ω.2.1 ω.2.2

private theorem sum_action_eq (f : Action → ℝ) :
    ∑ a : Action, f a = f .stop + f (.acquire .test1) + f (.acquire .test2) := by
  change Finset.univ.sum f = _
  have huniv : (Finset.univ : Finset Action) = {.stop, .acquire .test1, .acquire .test2} := rfl
  rw [huniv]; simp [add_assoc]

private theorem witness_sum_expand (g : WitnessΩ → ℝ) :
    ∑ ω : WitnessΩ, g ω =
      ∑ x₀ : Bool, ∑ x₁ : Bool, ∑ x₂ : Bool,
        (g ((x₀, x₁, x₂), (.stop, .stop)) + g ((x₀, x₁, x₂), (.stop, .acquire .test1)) +
         g ((x₀, x₁, x₂), (.stop, .acquire .test2)) + g ((x₀, x₁, x₂), (.acquire .test1, .stop)) +
         g ((x₀, x₁, x₂), (.acquire .test1, .acquire .test1)) +
         g ((x₀, x₁, x₂), (.acquire .test1, .acquire .test2)) +
         g ((x₀, x₁, x₂), (.acquire .test2, .stop)) +
         g ((x₀, x₁, x₂), (.acquire .test2, .acquire .test1)) +
         g ((x₀, x₁, x₂), (.acquire .test2, .acquire .test2))) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sum_action_eq]; ring

private theorem witnessWeight_nonneg (ω : WitnessΩ) : 0 ≤ witnessWeight ω := by
  rcases ω with ⟨⟨x₀, x₁, x₂⟩, ⟨s₁, s₂⟩⟩
  dsimp [witnessWeight, witnessPi1, witnessPi2]
  cases x₀ <;> cases x₁ <;> cases x₂ <;> cases s₁ with
  | stop => cases s₂ with | stop => norm_num | acquire j => cases j <;> norm_num
  | acquire j₁ => cases j₁ <;> cases s₂ with
    | stop => norm_num | acquire j₂ => cases j₂ <;> norm_num

private theorem sum_witnessWeight : ∑ ω : WitnessΩ, witnessWeight ω = 1 := by
  rw [witness_sum_expand]
  simp only [Fintype.sum_bool, witnessWeight, witnessPi1, witnessPi2]
  norm_num

/-- Discrete probability measure on `WitnessΩ` induced by `witnessWeight`. -/
noncomputable def witnessProb : Measure WitnessΩ :=
  Measure.count.withDensity (fun ω ↦ ENNReal.ofReal (witnessWeight ω))

private theorem witnessProb_singleton (ω : WitnessΩ) :
    witnessProb {ω} = ENNReal.ofReal (witnessWeight ω) := by
  rw [witnessProb, withDensity_apply _ (measurableSet_singleton ω), lintegral_singleton,
    Measure.count_singleton, mul_one]

private theorem witnessProb_real_singleton (ω : WitnessΩ) :
    witnessProb.real {ω} = witnessWeight ω := by
  rw [measureReal_def, witnessProb_singleton, ENNReal.toReal_ofReal (witnessWeight_nonneg ω)]

private theorem isFiniteMeasure_witnessProb : IsFiniteMeasure witnessProb :=
  isFiniteMeasure_withDensity_ofReal
    (Integrable.of_finite : Integrable witnessWeight Measure.count).hasFiniteIntegral

private theorem setIntegral_witnessProb (S : Set WitnessΩ) (f : WitnessΩ → ℝ) :
    ∫ ω in S, f ω ∂witnessProb =
      ∑ ω : WitnessΩ, (@ite _ (ω ∈ S) (Classical.propDecidable _) (f ω) 0) * witnessWeight ω := by
  classical
  have : IsFiniteMeasure witnessProb := isFiniteMeasure_witnessProb
  rw [← integral_indicator MeasurableSet.of_discrete,
    integral_fintype (f := _) Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, witnessProb_real_singleton, Set.indicator_apply]
  by_cases hω : ω ∈ S
  · simp [hω, mul_comm]
  · simp [hω]

instance instIsProbabilityMeasureWitnessProb : IsProbabilityMeasure witnessProb := by
  have : IsFiniteMeasure witnessProb := isFiniteMeasure_witnessProb
  constructor
  have hreal : witnessProb.real Set.univ = 1 := by
    have h1 : witnessProb.real Set.univ =
        ∫ _ in (Set.univ : Set WitnessΩ), (1 : ℝ) ∂witnessProb := by
      simp [measureReal_def]
    rw [h1, setIntegral_witnessProb]
    simpa [Set.mem_univ] using sum_witnessWeight
  rw [← ENNReal.ofReal_toReal (measure_ne_top witnessProb Set.univ), ← measureReal_def, hreal,
    ENNReal.ofReal_one]

theorem witnessProb_ae_valid_path :
    ∀ᵐ ω ∂witnessProb, IsValidPath ω.2.1 ω.2.2 := by
  rw [ae_iff]
  have hsub : {ω : WitnessΩ | ¬ IsValidPath ω.2.1 ω.2.2} ⊆
      {ω : WitnessΩ | witnessProb {ω} = 0} := by
    intro ⟨⟨x₀, x₁, x₂⟩, ⟨s₁, s₂⟩⟩ hinv
    rw [Set.mem_ofPred_eq, witnessProb_singleton, ENNReal.ofReal_eq_zero]
    cases s₁ with
    | stop =>
      cases s₂ with
      | stop => exact absurd trivial hinv
      | acquire j => simp [witnessWeight, witnessPi2]
    | acquire j₁ =>
      cases j₁ <;> cases s₂ with
      | stop => exact absurd trivial hinv
      | acquire j₂ =>
        cases j₂ <;> simp at hinv
        simp [witnessWeight, witnessPi2]
  have hnull : witnessProb {ω : WitnessΩ | witnessProb {ω} = 0} = 0 := by
    rw [← Set.biUnion_of_singleton {ω : WitnessΩ | witnessProb {ω} = 0}]
    exact (measure_biUnion_null_iff (Set.to_countable _)).mpr fun _ h ↦ h
  exact measure_mono_null hsub hnull

/-- Outcome function $Y(\omega) = X_0 + 2 X_1 + 4 X_2$ on `WitnessΩ`. -/
def witnessOutcome (ω : WitnessΩ) : ℝ :=
  (if ω.1.1 then 1 else 0) + (if ω.1.2.1 then 2 else 0) + (if ω.1.2.2 then 4 else 0)

/-- Concrete non-vacuous `SequentialTestingModel` on `WitnessΩ` with positive costs,
history-dependent missingness, and heterogeneous outcomes. -/
noncomputable def witnessModel : SequentialTestingModel WitnessΩ Bool Bool Bool where
  prob := witnessProb
  isProb := instIsProbabilityMeasureWitnessProb
  X₀ := fun ω ↦ ω.1.1
  X₁ := fun ω ↦ ω.1.2.1
  X₂ := fun ω ↦ ω.1.2.2
  Y := witnessOutcome
  S₁ := fun ω ↦ ω.2.1
  S₂ := fun ω ↦ ω.2.2
  measurable_X₀ := Measurable.of_discrete
  measurable_X₁ := Measurable.of_discrete
  measurable_X₂ := Measurable.of_discrete
  measurable_Y := Measurable.of_discrete
  measurable_S₁ := Measurable.of_discrete
  measurable_S₂ := Measurable.of_discrete
  valid_path_ae := witnessProb_ae_valid_path
  memLp_Y := MemLp.of_discrete
  loss := fun y yhat ↦ (y - yhat) ^ 2
  m₀ := fun x₀ ↦ if x₀ then 4 else 3
  m₁ := fun x ↦ (if x.1 then 1 else 0) + (if x.2 then 2 else 0) + 2
  m₂ := fun x ↦ (if x.1 then 1 else 0) + (if x.2 then 4 else 0) + 1
  m₁₂ := fun x ↦ (if x.1.1 then 1 else 0) + (if x.1.2 then 2 else 0) + (if x.2 then 4 else 0)
  c₁ := 1 / 10
  c₂ := 1 / 5
  measurable_err0 := Measurable.of_discrete
  measurable_err1 := Measurable.of_discrete
  measurable_err2 := Measurable.of_discrete
  measurable_err12 := Measurable.of_discrete
  memLp_err0 := MemLp.of_discrete
  memLp_err1 := MemLp.of_discrete
  memLp_err2 := MemLp.of_discrete
  memLp_err12 := MemLp.of_discrete

private theorem witnessModel_X₀ (ω : WitnessΩ) : witnessModel.X₀ ω = ω.1.1 := rfl
private theorem witnessModel_X₁ (ω : WitnessΩ) : witnessModel.X₁ ω = ω.1.2.1 := rfl
private theorem witnessModel_X₂ (ω : WitnessΩ) : witnessModel.X₂ ω = ω.1.2.2 := rfl
private theorem witnessModel_Y (ω : WitnessΩ) : witnessModel.Y ω = witnessOutcome ω := rfl
private theorem witnessModel_S₁ (ω : WitnessΩ) : witnessModel.S₁ ω = ω.2.1 := rfl
private theorem witnessModel_S₂ (ω : WitnessΩ) : witnessModel.S₂ ω = ω.2.2 := rfl
private theorem witnessModel_feat0 (ω : WitnessΩ) : witnessModel.feat0 ω = ω.1.1 := rfl
private theorem witnessModel_feat1 (ω : WitnessΩ) : witnessModel.feat1 ω = (ω.1.1, ω.1.2.1) := rfl
private theorem witnessModel_feat2 (ω : WitnessΩ) : witnessModel.feat2 ω = (ω.1.1, ω.1.2.2) := rfl

private theorem witness_integral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → WitnessΩ → ℝ)
    (μ : Measure WitnessΩ) [IsFiniteMeasure μ] :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private theorem witness_condExp_comap_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure WitnessΩ) [IsFiniteMeasure μ]
    (Z : WitnessΩ → α) (h : α → ℝ) (f : WitnessΩ → ℝ)
    (hatom : ∀ z : α, ∫ _ in {ω | Z ω = z}, h z ∂μ = ∫ ω in {ω | Z ω = z}, f ω ∂μ) :
    (fun ω ↦ h (Z ω)) =ᵐ[μ] μ[f | MeasurableSpace.comap Z inferInstance] := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] (fun ω ↦ h (Z ω)) :=
    (Measurable.comp (g := h) (f := Z) (mγ := inferInstance) (mβ := inferInstance)
      (mα := MeasurableSpace.comap Z inferInstance) Measurable.of_discrete
      (comap_measurable Z)).stronglyMeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq (Measurable.of_discrete.comap_le)
    Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
    hsm.aestronglyMeasurable
  rintro S ⟨E, _, rfl⟩ _
  have hsplit (φ : WitnessΩ → ℝ) :
      ∫ ω in Z ⁻¹' E, φ ω ∂μ = ∑ z : α, if z ∈ E then ∫ ω in {ω | Z ω = z}, φ ω ∂μ else 0 := by
    rw [← integral_indicator MeasurableSet.of_discrete]
    have hind : (Z ⁻¹' E).indicator φ =
        fun ω ↦ ∑ z : α, if z ∈ E then ({ω' | Z ω' = z} : Set WitnessΩ).indicator φ ω else 0 := by
      ext ω
      by_cases hE : Z ω ∈ E
      · rw [Finset.sum_eq_single (Z ω)]
        · simp [hE]
        · intro z _ hz; simp [hz.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero]
        · simp [hE]
        · intro z _
          by_cases hzE : z ∈ E
          · have hne : Z ω ≠ z := fun h ↦ hE (h ▸ hzE)
            simp [hzE, hne]
          · simp [hzE]
    rw [hind, witness_integral_finset_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hz
    · exact integral_indicator MeasurableSet.of_discrete
    · simp
  rw [hsplit (fun ω ↦ h (Z ω)), hsplit f]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz
  · have heq_on : Set.EqOn (fun ω ↦ h (Z ω)) (fun _ ↦ h z) {ω | Z ω = z} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω; dsimp only; rw [hω]
    rw [setIntegral_congr_fun MeasurableSet.of_discrete heq_on, hatom z]
  · rfl

private theorem witnessModel_propensityStage0_ae (a : Action) :
    witnessModel.propensityStage0 a =ᵐ[witnessProb]
      fun ω ↦ witnessPi1 (witnessModel.feat0 ω) a := by
  rw [SequentialTestingModel.propensityStage0_def]
  refine (witness_condExp_comap_eq witnessProb witnessModel.feat0 (fun x₀ ↦ witnessPi1 x₀ a)
    ((witnessModel.stage1Event a).indicator (fun _ ↦ (1 : ℝ))) fun x₀ ↦ ?_).symm
  simp only [setIntegral_witnessProb, witness_sum_expand, Fintype.sum_bool, Set.mem_ofPred_eq,
    Set.indicator_apply, SequentialTestingModel.stage1Event_def, witnessModel_feat0,
    witnessModel_S₁, witnessWeight, witnessPi1, witnessPi2]
  cases x₀ <;> cases a with
  | stop => norm_num
  | acquire j => cases j <;> norm_num

private theorem witnessModel_stage1_meas (j : TestId) :
    witnessProb (witnessModel.stage1Event (.acquire j)) =
      ENNReal.ofReal (if j = .test1 then 3 / 8 else 1 / 4) := by
  have hreal : witnessProb.real (witnessModel.stage1Event (.acquire j)) =
      if j = .test1 then 3 / 8 else 1 / 4 := by
    have h1 : witnessProb.real (witnessModel.stage1Event (.acquire j)) =
        ∫ _ in witnessModel.stage1Event (.acquire j), (1 : ℝ) ∂witnessProb := by
      simp [measureReal_def]
    rw [h1, setIntegral_witnessProb, witness_sum_expand]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq,
      SequentialTestingModel.stage1Event_def, witnessModel_S₁, witnessWeight, witnessPi1,
      witnessPi2]
    cases j <;> norm_num
  have hfin : witnessProb (witnessModel.stage1Event (.acquire j)) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hreal]

private theorem setIntegral_condMeasureStage1 (j : TestId) (S : Set WitnessΩ) (f : WitnessΩ → ℝ) :
    ∫ ω in S, f ω ∂(witnessModel.condMeasureStage1 j) =
      (if j = .test1 then (8 / 3 : ℝ) else 4) *
        ∑ ω : WitnessΩ,
          (@ite _ (ω ∈ S ∧ ω.2.1 = .acquire j) (Classical.propDecidable _) (f ω) 0) *
            witnessWeight ω := by
  have hset : ∫ ω in S ∩ witnessModel.stage1Event (.acquire j), f ω ∂witnessProb =
      ∑ ω : WitnessΩ,
        (@ite _ (ω ∈ S ∩ witnessModel.stage1Event (.acquire j))
          (Classical.propDecidable _) (f ω) 0) * witnessWeight ω :=
    setIntegral_witnessProb _ f
  rw [SequentialTestingModel.condMeasureStage1_def, ProbabilityTheory.cond,
    Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict MeasurableSet.of_discrete]
  change (witnessProb (witnessModel.stage1Event (.acquire j)))⁻¹.toReal •
      ∫ ω in S ∩ witnessModel.stage1Event (.acquire j), f ω ∂witnessProb = _
  rw [hset, witnessModel_stage1_meas j]
  have hinv : (ENNReal.ofReal (if j = .test1 then (3 : ℝ) / 8 else 1 / 4))⁻¹.toReal =
      if j = .test1 then 8 / 3 else 4 := by
    cases j <;> norm_num
  rw [smul_eq_mul, hinv]
  congr 1

private noncomputable def witnessFeatStage : TestId → WitnessΩ → Bool × Bool
  | .test1 => witnessModel.feat1
  | .test2 => witnessModel.feat2

private noncomputable def witnessStage2Prob : TestId → Bool × Bool → ℝ
  | .test1, x => if x.2 then 2 / 3 else 1 / 3
  | .test2, x => if x.2 then 2 / 3 else 1 / 3

private theorem witnessModel_propensityStage2_ae (j : TestId) :
    witnessModel.propensityStage2 j =ᵐ[witnessModel.condMeasureStage1 j]
      fun ω ↦ witnessStage2Prob j (witnessFeatStage j ω) := by
  rw [SequentialTestingModel.propensityStage2_def]
  have hfeat : ∀ l : TestId,
      (fun ω ↦ witnessStage2Prob l (witnessFeatStage l ω)) =ᵐ[witnessModel.condMeasureStage1 l]
        (witnessModel.condMeasureStage1 l)[
          {ω | witnessModel.S₂ ω = .acquire l.other}.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (witnessFeatStage l) inferInstance] := by
    intro l
    refine witness_condExp_comap_eq (witnessModel.condMeasureStage1 l) (witnessFeatStage l)
      (witnessStage2Prob l)
      ({ω | witnessModel.S₂ ω = .acquire l.other}.indicator (fun _ ↦ (1 : ℝ))) fun x ↦ ?_
    rcases x with ⟨x₀, x₁⟩
    cases l with
    | test1 =>
      simp only [setIntegral_condMeasureStage1, witness_sum_expand, Fintype.sum_bool,
        Set.mem_ofPred_eq, Set.indicator_apply, witnessFeatStage, witnessStage2Prob,
        witnessModel_feat1, witnessModel_S₂, witnessWeight, witnessPi1, witnessPi2]
      cases x₀ <;> cases x₁ <;> norm_num
    | test2 =>
      simp only [setIntegral_condMeasureStage1, witness_sum_expand, Fintype.sum_bool,
        Set.mem_ofPred_eq, Set.indicator_apply, witnessFeatStage, witnessStage2Prob,
        witnessModel_feat2, witnessModel_S₂, witnessWeight, witnessPi1, witnessPi2]
      cases x₀ <;> cases x₁ <;> norm_num
  cases j with
  | test1 => exact (hfeat .test1).symm
  | test2 => exact (hfeat .test2).symm

/-- **Positivity verification (`assump:positivity`)** for `witnessModel` with
$\underline{c} = 1/4 \in (0, 1/2)$. -/
theorem witnessModel_positivity : Positivity witnessModel := by
  refine ⟨1 / 4, by norm_num, by norm_num, fun a ↦ ?_, fun j ↦ ?_⟩
  · filter_upwards [witnessModel_propensityStage0_ae a] with ω hω
    rcases ω with ⟨⟨x₀, x₁, x₂⟩, ⟨s₁, s₂⟩⟩
    rw [hω]; simp only [witnessPi1, witnessModel_feat0]
    cases a with
    | stop => cases x₀ <;> norm_num
    | acquire j => cases j <;> cases x₀ <;> norm_num
  · filter_upwards [witnessModel_propensityStage2_ae j] with ω hω
    rcases ω with ⟨⟨x₀, x₁, x₂⟩, ⟨s₁, s₂⟩⟩
    rw [hω]; simp only [witnessStage2Prob, witnessFeatStage, witnessModel]
    cases j with
    | test1 => cases x₁ <;> norm_num
    | test2 => cases x₂ <;> norm_num

private def boolInd (b : Bool) : ℝ := if b then 1 else 0

private theorem sum_boolInd_eq {β : Type*} [Fintype β] [DecidableEq β] (b₀ : β) :
    ∑ b : β, boolInd (b₀ == b) = 1 := by
  rw [Finset.sum_eq_single b₀]
  · simp [boolInd]
  · intro b _ hb
    simp [boolInd, beq_eq_false_iff_ne.mpr hb.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem indicator_preimage_eq_sum {β : Type*} [Fintype β] [DecidableEq β]
    (U : WitnessΩ → β) (E : Set β) [DecidablePred (· ∈ E)] (ω : WitnessΩ) :
    (U ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ω =
      ∑ u : β, indReal (u ∈ E) * boolInd (U ω == u) := by
  rw [Finset.sum_eq_single (U ω)]
  · by_cases h : U ω ∈ E <;> simp [boolInd, h]
  · intro u _ hu; simp [boolInd, beq_eq_false_iff_ne.mpr hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem witness_setIntegral_const_stage0 (x₀ : Bool) (c : ℝ) :
    ∫ _ in {ω | witnessModel.feat0 ω = x₀}, c ∂witnessProb = (1 / 2 : ℝ) * c := by
  rw [setIntegral_witnessProb, witness_sum_expand]
  simp only [Fintype.sum_bool, Set.mem_ofPred_eq, witnessModel_feat0, witnessWeight, witnessPi1,
    witnessPi2]
  cases x₀ <;> norm_num <;> ring

private theorem witness_setIntegral_const_stage2_test1 (x : Bool × Bool) (c : ℝ) :
    ∫ _ in {ω | witnessModel.feat1 ω = x}, c ∂(witnessModel.condMeasureStage1 .test1) =
      (if x.1 then (1 / 3 : ℝ) else 1 / 6) * c := by
  rw [setIntegral_condMeasureStage1, witness_sum_expand]
  simp only [Fintype.sum_bool, Set.mem_ofPred_eq, witnessModel_feat1, witnessWeight, witnessPi1,
    witnessPi2]
  rcases x with ⟨x₀, x₁⟩; cases x₀ <;> cases x₁ <;> norm_num <;> ring

private theorem witness_setIntegral_const_stage2_test2 (x : Bool × Bool) (c : ℝ) :
    ∫ _ in {ω | witnessModel.feat2 ω = x}, c ∂(witnessModel.condMeasureStage1 .test2) =
      (1 / 4 : ℝ) * c := by
  rw [setIntegral_condMeasureStage1, witness_sum_expand]
  simp only [Fintype.sum_bool, Set.mem_ofPred_eq, witnessModel_feat2, witnessWeight, witnessPi1,
    witnessPi2]
  rcases x with ⟨x₀, x₂⟩; cases x₀ <;> cases x₂ <;> norm_num <;> ring

private theorem witness_condIndep_of_factor
    {α β γ : Type*} [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype β] [DecidableEq β] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure WitnessΩ) [IsFiniteMeasure μ]
    (Z : WitnessΩ → α) (U : WitnessΩ → β) (V : WitnessΩ → γ) (hV : Measurable V)
    (w : α → ℝ) (p₁ : α → β → ℝ) (hp₁_sum : ∀ z : α, ∑ u : β, p₁ z u = 1)
    (hw : ∀ z : α, ∫ _ in {ω | Z ω = z}, (1 : ℝ) ∂μ = w z)
    (hU : ∀ (z : α) (u : β), ∫ ω in {ω | Z ω = z}, boolInd (U ω == u) ∂μ = w z * p₁ z u)
    (hUV : ∀ (E₂ : Set γ), MeasurableSet E₂ → ∃ p₂ : α → ℝ, ∀ (z : α) (u : β),
      ∫ ω in {ω | Z ω = z}, (E₂.indicator (fun _ ↦ (1 : ℝ)) (V ω)) * boolInd (U ω == u) ∂μ =
        w z * p₁ z u * p₂ z) :
    CondIndepFun (MeasurableSpace.comap Z inferInstance)
      Measurable.of_discrete.comap_le U V μ := by
  rw [condIndepFun_iff _ _ _ _ Measurable.of_discrete hV]
  rintro t₁ t₂ ⟨E₁, _, rfl⟩ ⟨E₂, hE₂, rfl⟩
  let _ : DecidablePred (· ∈ E₁) := Classical.decPred _
  obtain ⟨p₂, hp₂_eq⟩ := hUV E₂ hE₂
  let q₁ : α → ℝ := fun z ↦ ∑ u : β, indReal (u ∈ E₁) * p₁ z u
  have hconst (z : α) (c : ℝ) : ∫ _ in {ω | Z ω = z}, c ∂μ = w z * c := by
    have h1 : ∫ _ in {ω | Z ω = z}, (1 : ℝ) ∂μ = μ.real {ω | Z ω = z} := by simp [integral_const]
    simp [integral_const, ← h1, hw z, smul_eq_mul, mul_comm]
  have hp₁ : (fun ω ↦ q₁ (Z ω)) =ᵐ[μ]
      μ[(U ⁻¹' E₁).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Z inferInstance] := by
    refine witness_condExp_comap_eq μ Z q₁ ((U ⁻¹' E₁).indicator (fun _ ↦ (1 : ℝ))) fun z ↦ ?_
    rw [hconst, funext (indicator_preimage_eq_sum U E₁), witness_integral_finset_sum]
    simp_rw [integral_const_mul, hU]
    dsimp only [q₁]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
  have hp₂ : (fun ω ↦ p₂ (Z ω)) =ᵐ[μ]
      μ[(V ⁻¹' E₂).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Z inferInstance] := by
    refine witness_condExp_comap_eq μ Z p₂ ((V ⁻¹' E₂).indicator (fun _ ↦ (1 : ℝ))) fun z ↦ ?_
    rw [hconst]
    have hind : (V ⁻¹' E₂).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ ∑ u : β, (E₂.indicator (fun _ ↦ (1 : ℝ)) (V ω)) * boolInd (U ω == u) := by
      ext ω; rw [← Finset.mul_sum, sum_boolInd_eq (U ω), mul_one]; rfl
    rw [hind, witness_integral_finset_sum]
    simp_rw [hp₂_eq]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hp₁_sum, mul_one]
  have hp₁₂ : (fun ω ↦ q₁ (Z ω) * p₂ (Z ω)) =ᵐ[μ]
      μ[(U ⁻¹' E₁ ∩ V ⁻¹' E₂).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Z inferInstance] := by
    refine witness_condExp_comap_eq μ Z (fun z ↦ q₁ z * p₂ z)
      ((U ⁻¹' E₁ ∩ V ⁻¹' E₂).indicator (fun _ ↦ (1 : ℝ))) fun z ↦ ?_
    rw [hconst]
    have hind : (U ⁻¹' E₁ ∩ V ⁻¹' E₂).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ ∑ u : β, indReal (u ∈ E₁) *
          ((E₂.indicator (fun _ ↦ (1 : ℝ)) (V ω)) * boolInd (U ω == u)) := by
      ext ω
      have hsum : (∑ u : β, indReal (u ∈ E₁) *
          ((E₂.indicator (fun _ ↦ (1 : ℝ)) (V ω)) * boolInd (U ω == u))) =
          (E₂.indicator (fun _ ↦ (1 : ℝ)) (V ω)) *
            (U ⁻¹' E₁).indicator (fun _ ↦ (1 : ℝ)) ω := by
        rw [indicator_preimage_eq_sum U E₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hsum]; by_cases h1 : U ω ∈ E₁ <;> by_cases h2 : V ω ∈ E₂ <;> simp [h1, h2]
    rw [hind, witness_integral_finset_sum]
    simp_rw [integral_const_mul, hp₂_eq]
    dsimp only [q₁]; simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  filter_upwards [hp₁, hp₂, hp₁₂] with ω h1 h2 h12
  simp only [Pi.mul_apply]
  rw [← h12, ← h1, ← h2]

private theorem witnessModel_stage1_indep :
    CondIndepFun witnessModel.sigma0 witnessModel.sigma0_le witnessModel.S₁
      (fun ω ↦ (witnessModel.X₁ ω, witnessModel.X₂ ω, witnessModel.Y ω)) witnessModel.prob := by
  refine witness_condIndep_of_factor witnessProb witnessModel.feat0 witnessModel.S₁
    (fun ω ↦ (witnessModel.X₁ ω, witnessModel.X₂ ω, witnessModel.Y ω)) Measurable.of_discrete
    (fun _ ↦ (1 / 2 : ℝ)) witnessPi1
    (fun x₀ ↦ by rw [sum_action_eq]; simp [witnessPi1]; cases x₀ <;> norm_num)
    (fun x₀ ↦ by rw [witness_setIntegral_const_stage0 x₀ 1, mul_one])
    (fun x₀ a ↦ ?_) (fun E₂ _ ↦ ?_)
  · rw [setIntegral_witnessProb, witness_sum_expand]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq, witnessModel_feat0, witnessModel_S₁,
      boolInd, witnessWeight, witnessPi1, witnessPi2]
    cases x₀ <;> cases a with
    | stop => norm_num
    | acquire j => cases j <;> norm_num
  · set fE : Bool × Bool × ℝ → ℝ := E₂.indicator (fun _ ↦ (1 : ℝ))
    refine ⟨fun x₀ ↦ ∑ q : Bool × Bool,
      fE (q.1, q.2, witnessOutcome ((x₀, q.1, q.2), (.stop, .stop))) * (1 / 4 : ℝ), fun x₀ a ↦ ?_⟩
    rw [setIntegral_witnessProb, witness_sum_expand]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Set.mem_ofPred_eq, witnessModel_feat0,
      witnessModel_S₁, witnessModel_X₁, witnessModel_X₂, witnessModel_Y, witnessOutcome,
      boolInd, witnessWeight, witnessPi1, witnessPi2]
    cases x₀ <;> cases a with
    | stop => norm_num; ring
    | acquire j => cases j <;> { norm_num; ring }

private theorem witnessModel_stage2_indep_test1 :
    CondIndepFun witnessModel.sigma1 witnessModel.sigma1_le witnessModel.S₂
      (fun ω ↦ (witnessModel.X₂ ω, witnessModel.Y ω)) (witnessModel.condMeasureStage1 .test1) := by
  refine witness_condIndep_of_factor (witnessModel.condMeasureStage1 .test1)
    witnessModel.feat1 witnessModel.S₂
    (fun ω ↦ (witnessModel.X₂ ω, witnessModel.Y ω)) Measurable.of_discrete
    (fun x ↦ if x.1 then (1 / 3 : ℝ) else 1 / 6)
    (fun x a ↦ witnessPi2 x.2 false (.acquire .test1) a)
    (fun x ↦ by rw [sum_action_eq]; simp [witnessPi2]; cases x.2 <;> norm_num)
    (fun x ↦ by rw [witness_setIntegral_const_stage2_test1 x 1, mul_one])
    (fun x a ↦ ?_) (fun E₂ _ ↦ ?_)
  · rw [setIntegral_condMeasureStage1, witness_sum_expand]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq, witnessModel_feat1, witnessModel_S₂,
      boolInd, witnessWeight, witnessPi1, witnessPi2]
    rcases x with ⟨x₀, x₁⟩
    cases x₀ <;> cases x₁ <;> cases a with
    | stop => norm_num
    | acquire j => cases j <;> norm_num
  · set fE : Bool × ℝ → ℝ := E₂.indicator (fun _ ↦ (1 : ℝ))
    refine ⟨fun x ↦ ∑ x₂ : Bool,
      fE (x₂, witnessOutcome ((x.1, x.2, x₂), (.stop, .stop))) * (1 / 2 : ℝ), fun x a ↦ ?_⟩
    rw [setIntegral_condMeasureStage1, witness_sum_expand]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq, witnessModel_feat1, witnessModel_S₂,
      witnessModel_X₂, witnessModel_Y, witnessOutcome, boolInd, witnessWeight, witnessPi1,
      witnessPi2]
    rcases x with ⟨x₀, x₁⟩
    cases x₀ <;> cases x₁ <;> cases a with
    | stop => norm_num; ring
    | acquire j =>
      cases j with
      | test1 => norm_num
      | test2 => norm_num; ring

private theorem witnessModel_stage2_indep_test2 :
    CondIndepFun witnessModel.sigma2 witnessModel.sigma2_le witnessModel.S₂
      (fun ω ↦ (witnessModel.X₁ ω, witnessModel.Y ω)) (witnessModel.condMeasureStage1 .test2) := by
  refine witness_condIndep_of_factor (witnessModel.condMeasureStage1 .test2)
    witnessModel.feat2 witnessModel.S₂
    (fun ω ↦ (witnessModel.X₁ ω, witnessModel.Y ω)) Measurable.of_discrete
    (fun _ ↦ (1 / 4 : ℝ)) (fun x a ↦ witnessPi2 false x.2 (.acquire .test2) a)
    (fun x ↦ by rw [sum_action_eq]; simp [witnessPi2]; cases x.2 <;> norm_num)
    (fun x ↦ by rw [witness_setIntegral_const_stage2_test2 x 1, mul_one])
    (fun x a ↦ ?_) (fun E₂ _ ↦ ?_)
  · rw [setIntegral_condMeasureStage1, witness_sum_expand]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq, witnessModel_feat2, witnessModel_S₂,
      boolInd, witnessWeight, witnessPi1, witnessPi2]
    rcases x with ⟨x₀, x₂⟩
    cases x₀ <;> cases x₂ <;> cases a with
    | stop => norm_num
    | acquire j => cases j <;> norm_num
  · set fE : Bool × ℝ → ℝ := E₂.indicator (fun _ ↦ (1 : ℝ))
    refine ⟨fun x ↦ ∑ x₁ : Bool,
      fE (x₁, witnessOutcome ((x.1, x₁, x.2), (.stop, .stop))) * (1 / 2 : ℝ), fun x a ↦ ?_⟩
    rw [setIntegral_condMeasureStage1, witness_sum_expand]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq, witnessModel_feat2, witnessModel_S₂,
      witnessModel_X₁, witnessModel_Y, witnessOutcome, boolInd, witnessWeight, witnessPi1,
      witnessPi2]
    rcases x with ⟨x₀, x₂⟩
    cases x₀ <;> cases x₂ <;> cases a with
    | stop => norm_num; ring
    | acquire j =>
      cases j with
      | test1 => norm_num; ring
      | test2 => norm_num

/-- **Sequential MAR verification (`assump:id`)** for `witnessModel`. -/
theorem witnessModel_sequentialMAR : SequentialMAR witnessModel where
  stage1_indep := witnessModel_stage1_indep
  stage2_indep_test1 := witnessModel_stage2_indep_test1
  stage2_indep_test2 := witnessModel_stage2_indep_test2

/-- **Concrete non-vacuity witness**: there exists a nontrivial `SequentialTestingModel` with
positive test costs $c_1, c_2 > 0$, non-constant covariates and outcome $(X_0, X_1, X_2, Y)$,
strictly interior propensity scores, and joint satisfaction of `SequentialMAR` and
`Positivity`, together with a concrete `StableStageLearner` instantiation. -/
theorem exists_sequentialTestingModel_nonvacuous :
    ∃ (Ω E₀ E₁ E₂ : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (_ : MeasurableSpace E₀) (_ : MeasurableSpace E₁) (_ : MeasurableSpace E₂)
      (M : SequentialTestingModel Ω E₀ E₁ E₂),
      0 < M.c₁ ∧ 0 < M.c₂ ∧ (∃ ω₁ ω₂, M.X₀ ω₁ ≠ M.X₀ ω₂) ∧
      (∃ ω₁ ω₂, M.X₁ ω₁ ≠ M.X₁ ω₂) ∧ (∃ ω₁ ω₂, M.X₂ ω₁ ≠ M.X₂ ω₂) ∧
      (∃ ω₁ ω₂, M.Y ω₁ ≠ M.Y ω₂) ∧ SequentialMAR M ∧ Positivity M ∧
      Nonempty (StableStageLearner M.prob M.prob (M.sigmaStage .test1)
        (M.contrastStarStage2 .test1)) :=
  ⟨WitnessΩ, Bool, Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, witnessModel,
    by dsimp [witnessModel]; norm_num, by dsimp [witnessModel]; norm_num,
    ⟨((false, false, false), (.stop, .stop)), ((true, false, false), (.stop, .stop)), by decide⟩,
    ⟨((false, false, false), (.stop, .stop)), ((false, true, false), (.stop, .stop)), by decide⟩,
    ⟨((false, false, false), (.stop, .stop)), ((false, false, true), (.stop, .stop)), by decide⟩,
    ⟨((false, false, false), (.stop, .stop)), ((true, true, true), (.stop, .stop)),
      by dsimp [witnessModel, witnessOutcome]; norm_num⟩,
    witnessModel_sequentialMAR, witnessModel_positivity,
    ⟨StableStageLearner.condExpProjection witnessProb witnessProb
      (witnessModel.sigmaStage_le .test1) (witnessModel.contrastStarStage2 .test1)
      (witnessModel.stronglyMeasurable_contrastStarStage2 .test1)
      ((witnessModel.memLp_contrastLabelStage2 .test1).condExp (by norm_num))
      (fun _ _ ↦ witnessModel.contrastStarStage2 .test1)
      (fun _ _ ↦ (witnessModel.memLp_contrastLabelStage2 .test1).condExp (by norm_num))
      (fun n ↦ 1 / ((n : ℝ) + 1)) (fun n ↦ by positivity)⟩⟩

end NonVacuityWitness

end

end Papers.arxiv_2604_11165

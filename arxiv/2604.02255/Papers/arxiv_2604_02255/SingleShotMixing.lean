module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02255.MeasurableTraces
public import Papers.arxiv_2604_02255.BaselineConditioning

/-!
# Single-Shot Command Mixing and Mixed Bandit Equivalence

Formalization of the single-shot un-decoded actuation protocol, the command-conditioned mixed
reward distributions $\tilde{\nu}_i = \sum_y W(y \mid i)\nu_y$ and mixed means $\tilde{\mu} = W\mu$,
typewriter specialization $\tilde{\mu}_i = (1-\varepsilon)\mu_i + \varepsilon\mu_{i+1}$, and exact
finite-horizon trace-law equivalence between single-shot interaction over $(W, B)$ and clean
interaction over `mixedBandit W B` from Merve Karakas, Osama Hanna, Lin F. Yang, and
Christina Fragouli, *"Best-Arm Identification with Noisy Actuation"*, `arXiv:2604.02255v1`
(`isit2026/isit_version.tex`, Section 3.1).

## Main declarations

- **Single-shot protocol and mixed bandit instance**:
  `singleShotProtocol`, `isMeasurableProtocol_singleShotProtocol`, `mixedRewardMeasure`,
  `mixedRewardMeasure_def`, `mixedRewardMeasure_apply`, `mixedBandit`, `mixedBandit_def`,
  `isProbBandit_mixedBandit`, `hasFiniteMeanBandit_mixedBandit`, `armMean_mixedBandit`,
  `armMean_mixedBandit_typewriter`.
- **Trace-law equivalence and $\delta$-correctness reduction**:
  `actuationHistory`, `actuationHistory_def`, `map_actuationHistory_singleShotProtocol`,
  `prob_actuationEstimate_singleShotProtocol_eq`, `isDeltaCorrectActuation_singleShotProtocol_iff`.

## Source correspondence

- `isit2026/isit_version.tex` (`arXiv:2604.02255v1`):
  - Equations `\label{eq:baseline-nu-Wmu}` and `\label{eq:baseline-typewriter-mixing}`:
    `singleShotProtocol`, `mixedRewardMeasure`, `mixedBandit`, `armMean_mixedBandit`,
    `armMean_mixedBandit_typewriter`, `map_actuationHistory_singleShotProtocol`,
    `isDeltaCorrectActuation_singleShotProtocol_iff`.

## Formalization Notes

None in the single-shot mixing equations formalized in this module.
-/

@[expose] public section

open scoped Finset BigOperators ENNReal NNReal Topology Matrix
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2604_02255

section SingleShotMixing

/-- Single-shot actuation protocol wrapping a clean BAI algorithm `alg`: at each round `t`,
the learner transmits the arm requested by `alg`, and the agent immediately pulls the received
channel output `Y_t`. -/
def singleShotProtocol {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) :
    ActuationProtocol K U where
  learner := alg.decide
  agent t y := y (Fin.last t)

/-- `singleShotProtocol alg` is measurable whenever `alg` is measurable. -/
lemma isMeasurableProtocol_singleShotProtocol {K : ℕ} {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg) :
    IsMeasurableProtocol (singleShotProtocol alg) := halg

/-- Command-conditioned reward distribution $\tilde{\nu}_i = \sum_{y=0}^{K-1} W(y \mid i)\nu_y$
induced by single-shot execution over channel `W` on bandit `B`. -/
noncomputable def mixedRewardMeasure {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    (B : BanditInstance K) (i : Fin K) : Measure ℝ :=
  ∑ y : Fin K, W i y • B.rewardMeasure y

/-- Definitional unfolding of `mixedRewardMeasure`. -/
lemma mixedRewardMeasure_def {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    (B : BanditInstance K) (i : Fin K) :
    mixedRewardMeasure W B i = ∑ y : Fin K, W i y • B.rewardMeasure y := rfl

/-- Evaluation of `mixedRewardMeasure W B i` on any set `S`. -/
lemma mixedRewardMeasure_apply {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    (B : BanditInstance K) (i : Fin K) (S : Set ℝ) :
    mixedRewardMeasure W B i S = ∑ y : Fin K, W i y * B.rewardMeasure y S := by
  rw [mixedRewardMeasure_def]
  induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply,
      smul_eq_mul, ih]

/-- Effective mixed $K$-armed bandit instance $\tilde{B}$ faced by a single-shot learner over
channel `W`. -/
noncomputable def mixedBandit {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    (B : BanditInstance K) : BanditInstance K where
  rewardMeasure := mixedRewardMeasure W B

/-- Definitional unfolding of `mixedBandit`. -/
lemma mixedBandit_def {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K)) (B : BanditInstance K) :
    mixedBandit W B = { rewardMeasure := mixedRewardMeasure W B } := rfl

/-- When `IsProbBandit B`, `mixedBandit W B` satisfies `IsProbBandit`. -/
lemma isProbBandit_mixedBandit {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {B : BanditInstance K} (hB : IsProbBandit B) :
    IsProbBandit (mixedBandit W B) := by
  intro i
  constructor
  dsimp only [mixedBandit]
  rw [mixedRewardMeasure_apply W B i Set.univ]
  have h1 : ∀ y : Fin K, B.rewardMeasure y Set.univ = 1 := fun y ↦ (hB y).measure_univ
  simp_rw [h1, mul_one]
  simpa using PMF.tsum_coe (W i)

private lemma integrable_finset_sum_measure {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) (f : ℝ → ℝ) (hf : ∀ y ∈ s, Integrable f (μ y)) :
    Integrable f (∑ y ∈ s, μ y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma integral_finset_sum_measure {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) (f : ℝ → ℝ) (hf : ∀ y ∈ s, Integrable f (μ y)) :
    ∫ x : ℝ, f x ∂(∑ y ∈ s, μ y) = ∑ y ∈ s, ∫ x : ℝ, f x ∂(μ y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure s μ f fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)),
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

/-- When `HasFiniteMeanBandit B`, `mixedBandit W B` satisfies `HasFiniteMeanBandit`. -/
lemma hasFiniteMeanBandit_mixedBandit {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {B : BanditInstance K} (hB : HasFiniteMeanBandit B) :
    HasFiniteMeanBandit (mixedBandit W B) := by
  intro i
  dsimp only [mixedBandit]
  rw [mixedRewardMeasure_def]
  exact integrable_finset_sum_measure Finset.univ (fun y ↦ W i y • B.rewardMeasure y) id
    fun y _ ↦ (hB y).smul_measure ((W i).apply_ne_top y)

/-- Single-shot command-conditioned mean formula:
$\tilde{\mu}_i = \sum_{y=0}^{K-1} W(y \mid i)\,\mu_y$. -/
theorem armMean_mixedBandit {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {B : BanditInstance K} (hB : HasFiniteMeanBandit B) (i : Fin K) :
    armMean (mixedBandit W B) i = ∑ y : Fin K, (W i y).toReal * armMean B y := by
  rw [armMean_def]
  dsimp only [mixedBandit]
  rw [mixedRewardMeasure_def]
  rw [integral_finset_sum_measure Finset.univ (fun y ↦ W i y • B.rewardMeasure y)
    (fun x : ℝ ↦ x) fun y _ ↦ (hB y).smul_measure ((W i).apply_ne_top y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, armMean_def]

/-- Typewriter specialization of single-shot mixing:
$\tilde{\mu}_i = (1 - \varepsilon)\mu_i + \varepsilon\mu_{i+1}$. -/
theorem armMean_mixedBandit_typewriter {K : ℕ} [NeZero K] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {B : BanditInstance K} (hB : HasFiniteMeanBandit B) (i : Fin K) :
    armMean (mixedBandit (typewriterChannel K ε hε₀ hε₁) B) i =
      (1 - ε) * armMean B i + ε * armMean B (i + 1) := by
  rw [armMean_mixedBandit _ hB i]
  have hmv : ∑ y : Fin K, (typewriterChannel K ε hε₀ hε₁ i y).toReal * armMean B y =
      (channelMatrix (typewriterChannel K ε hε₀ hε₁) *ᵥ armMean B) i := rfl
  rw [hmv, channelMatrix_typewriterChannel K hε₀ hε₁, typewriterMatrix_mulVec]

private lemma map_splitPrefix_infinitePi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (t : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun ω : ℕ → α ↦ (prefixProj t ω, ω t)) =
      (Measure.pi (fun _ : Fin t ↦ μ)).prod μ := by
  let I : Finset ℕ := Finset.range (t + 1)
  let eI : I ≃ Fin (t + 1) :=
    { toFun := fun j ↦ ⟨j.val, Finset.mem_range.mp j.2⟩
      invFun := fun i ↦ ⟨i.val, Finset.mem_range.mpr i.isLt⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun i ↦ by ext; rfl }
  have hrestrict_map :
      (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (prefixProj (t + 1)) =
        Measure.pi (fun _ : Fin (t + 1) ↦ μ) := by
    have hcomp : prefixProj (α := α) (t + 1) =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (t + 1) ↦ α) eI) ∘ I.restrict := by
      ext ω i
      simp [prefixProj_def, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eI]
    rw [hcomp, ← Measure.map_map
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (t + 1) ↦ α) eI).measurable
      (Finset.measurable_restrict I), Measure.infinitePi_map_restrict]
    exact Measure.pi_map_piCongrLeft eI (fun _ : Fin (t + 1) ↦ μ)
  let succEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ α) (Fin.last t)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ μ) (Fin.last t)
  let swap : α × (Fin t → α) → (Fin t → α) × α := fun p ↦ (p.2, p.1)
  have hswap_meas : Measurable swap := measurable_snd.prodMk measurable_fst
  have hcomp_split : (fun ω : ℕ → α ↦ (prefixProj t ω, ω t)) =
      swap ∘ succEquiv ∘ prefixProj (t + 1) := by
    funext ω
    refine Prod.ext ?_ rfl
    funext j
    simp [swap, succEquiv, prefixProj_def, Fin.init_def]
  rw [hcomp_split,
    ← Measure.map_map hswap_meas (succEquiv.measurable.comp (measurable_prefixProj (t + 1))),
    ← Measure.map_map succEquiv.measurable (measurable_prefixProj (t + 1)),
    hrestrict_map, hmp.map_eq]
  symm
  refine Measure.prod_eq fun B A hB hA ↦ ?_
  rw [Measure.map_apply hswap_meas (hB.prod hA)]
  have hpre : swap ⁻¹' (B ×ˢ A) = A ×ˢ B := by
    ext ⟨a, b⟩; simp [swap, and_comm]
  rw [hpre, Measure.prod_prod, mul_comm]

private lemma singleShot_step_marginal {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {B : BanditInstance K} (hB : IsProbBandit B) (a : Fin K) :
    (stepMeasure W B).map (fun s : ActuationStep K ↦ s.2 (s.1 a)) =
      mixedRewardMeasure W B a := by
  have : ∀ j : Fin K, IsProbabilityMeasure (B.rewardMeasure j) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  let f : ActuationStep K → ℝ := fun s ↦ s.2 (s.1 a)
  have hf_meas : Measurable f := measurable_eval_fintype.comp
    (((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd)
  ext S hS
  rw [Measure.map_apply hf_meas hS, stepMeasure_def,
    Measure.prod_apply (hS.preimage hf_meas),
    mixedRewardMeasure_apply W B a S]
  have hinner : ∀ g : Fin K → Fin K,
      (Measure.pi B.rewardMeasure) (Prod.mk g ⁻¹' (f ⁻¹' S)) = B.rewardMeasure (g a) S := by
    intro g
    have hpre : Prod.mk g ⁻¹' (f ⁻¹' S) = (fun r : Fin K → ℝ ↦ r (g a)) ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (g a)) hS,
      (measurePreserving_eval B.rewardMeasure (g a)).map_eq]
  simp_rw [hinner]
  change (∫⁻ g : Fin K → Fin K, B.rewardMeasure (g a) S ∂(Measure.pi fun x ↦ (W x).toMeasure)) = _
  rw [← lintegral_map (measurable_of_fintype_domain (fun y : Fin K ↦ B.rewardMeasure y S))
      (measurable_pi_apply a),
    (measurePreserving_eval (fun i : Fin K ↦ (W i).toMeasure) a).map_eq,
    lintegral_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), mul_comm]

/-- Arm-reward history prefix extracted from `actuationTrace`. -/
def actuationHistory {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) (t : ℕ) : Option (Fin t → Fin K × ℝ) :=
  (actuationTrace P u ω t).map Prod.fst

/-- Definitional unfolding of `actuationHistory`. -/
lemma actuationHistory_def {K : ℕ} {U : Type*} (P : ActuationProtocol K U) (u : U)
    (ω : ActuationOmega K) (t : ℕ) :
    actuationHistory P u ω t = (actuationTrace P u ω t).map Prod.fst := rfl

private lemma actuationHistory_singleShot_succ {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U)
    (u : U) (ω : ActuationOmega K) (t : ℕ) :
    actuationHistory (singleShotProtocol alg) u ω (t + 1) =
      match actuationHistory (singleShotProtocol alg) u ω t with
      | none => none
      | some h =>
        match alg.decide t u h with
        | Sum.inr _ => none
        | Sum.inl x => some (Fin.snoc h (x, (ω t).2 ((ω t).1 x))) := by
  unfold actuationHistory
  rw [actuationTrace_succ]
  cases actuationTrace (singleShotProtocol alg) u ω t with
  | none => rfl
  | some hy =>
    rcases hy with ⟨h, y⟩
    dsimp [singleShotProtocol]
    cases alg.decide t u h with
    | inr aHat => rfl
    | inl x => simp

private def cleanTracePrefix {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U) :
    ∀ t : ℕ, (Fin t → Fin K → ℝ) → Option (Fin t → Fin K × ℝ)
  | 0, _ => some Fin.elim0
  | t + 1, pref =>
    match cleanTracePrefix alg u t (fun i ↦ pref i.castSucc) with
    | none => none
    | some h =>
      match alg.decide t u h with
      | Sum.inr _ => none
      | Sum.inl a => some (Fin.snoc h (a, pref (Fin.last t) a))

private def actuationHistoryPrefix {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U) :
    ∀ t : ℕ, (Fin t → ActuationStep K) → Option (Fin t → Fin K × ℝ)
  | 0, _ => some Fin.elim0
  | t + 1, pref =>
    match actuationHistoryPrefix alg u t (fun i ↦ pref i.castSucc) with
    | none => none
    | some h =>
      match alg.decide t u h with
      | Sum.inr _ => none
      | Sum.inl a => some (Fin.snoc h (a, (pref (Fin.last t)).2 ((pref (Fin.last t)).1 a)))

private lemma cleanTrace_eq_prefix {K : ℕ} {U : Type*} (alg : CleanBAIAlgorithm K U) (u : U)
    (ω : CleanOmega K) (t : ℕ) :
    cleanTrace alg u ω t = cleanTracePrefix alg u t (prefixProj t ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [cleanTrace_succ, cleanTracePrefix, ih]
    rfl

private lemma actuationHistory_singleShot_eq_prefix {K : ℕ} {U : Type*}
    (alg : CleanBAIAlgorithm K U) (u : U) (ω : ActuationOmega K) (t : ℕ) :
    actuationHistory (singleShotProtocol alg) u ω t =
      actuationHistoryPrefix alg u t (prefixProj t ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [actuationHistory_singleShot_succ, actuationHistoryPrefix, ih]
    rfl

private lemma measurable_cleanTracePrefix {K : ℕ} {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg) (t : ℕ) :
    Measurable (fun p : U × (Fin t → Fin K → ℝ) ↦ cleanTracePrefix alg p.1 t p.2) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hinit : Measurable (fun pref : Fin (t + 1) → Fin K → ℝ ↦
        (fun i : Fin t ↦ pref i.castSucc)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    have hcomp :
        (fun p : U × (Fin (t + 1) → Fin K → ℝ) ↦ cleanTracePrefix alg p.1 (t + 1) p.2) =
          fun p : U × (Fin (t + 1) → Fin K → ℝ) ↦
            Option.elim (cleanTracePrefix alg p.1 t (fun i ↦ p.2 i.castSucc)) none fun h ↦
              match alg.decide t p.1 h with
              | Sum.inl a => some (Fin.snoc h (a, p.2 (Fin.last t) a))
              | Sum.inr _ => none := by
      refine funext fun ⟨u, pref⟩ ↦ ?_
      dsimp only [cleanTracePrefix]
      cases cleanTracePrefix alg u t (fun i ↦ pref i.castSucc) with
      | none => simp only [Option.elim_none]
      | some h =>
        simp only [Option.elim_some]
        cases alg.decide t u h <;> rfl
    rw [hcomp]
    have heval : Measurable (fun ax : Fin K × ((Fin t → Fin K × ℝ) × (U × (Fin K → ℝ))) ↦
        ax.2.2.2 ax.1) :=
      measurable_eval_fintype.comp
        (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hstep := measurable_option_sum_step
      (ih.comp (measurable_fst.prodMk (hinit.comp measurable_snd)))
      (measurable_fst.prodMk ((measurable_pi_apply (Fin.last t)).comp measurable_snd))
      none
      ((halg t).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
      (Option.measurable_some.comp ((measurable_snoc_history t).comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk heval))))
      (f₂ := fun _ ↦ none) measurable_const
    convert hstep using 1
    ext ⟨u, pref⟩
    simp only [Function.comp_apply]
    cases cleanTracePrefix alg u t (fun i ↦ pref i.castSucc) with
    | none => simp only [Option.elim_none]
    | some h =>
      simp only [Option.elim_some]
      cases alg.decide t u h <;> rfl

private lemma measurable_actuationHistoryPrefix {K : ℕ} {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg) (t : ℕ) :
    Measurable (fun p : U × (Fin t → ActuationStep K) ↦ actuationHistoryPrefix alg p.1 t p.2) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hinit : Measurable (fun pref : Fin (t + 1) → ActuationStep K ↦
        (fun i : Fin t ↦ pref i.castSucc)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    have hcomp :
        (fun p : U × (Fin (t + 1) → ActuationStep K) ↦
          actuationHistoryPrefix alg p.1 (t + 1) p.2) =
          fun p : U × (Fin (t + 1) → ActuationStep K) ↦
            Option.elim (actuationHistoryPrefix alg p.1 t (fun i ↦ p.2 i.castSucc)) none fun h ↦
              match alg.decide t p.1 h with
              | Sum.inr _ => none
              | Sum.inl a =>
                some (Fin.snoc h (a, (p.2 (Fin.last t)).2 ((p.2 (Fin.last t)).1 a))) := by
      refine funext fun ⟨u, pref⟩ ↦ ?_
      dsimp only [actuationHistoryPrefix]
      cases actuationHistoryPrefix alg u t (fun i ↦ pref i.castSucc) with
      | none => simp only [Option.elim_none]
      | some h => simp only [Option.elim_some]
    rw [hcomp]
    have hyNew : Measurable (fun ax : Fin K ×
        ((Fin t → Fin K × ℝ) × (U × ActuationStep K)) ↦ ax.2.2.2.1 ax.1) :=
      measurable_eval_fintype.comp
        (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp measurable_snd))))
    have hrNew : Measurable (fun ax : Fin K ×
        ((Fin t → Fin K × ℝ) × (U × ActuationStep K)) ↦
        ax.2.2.2.2 (ax.2.2.2.1 ax.1)) :=
      measurable_eval_fintype.comp
        (hyNew.prodMk (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp measurable_snd))))
    have hstep := measurable_option_sum_step
      (ih.comp (measurable_fst.prodMk (hinit.comp measurable_snd)))
      (measurable_fst.prodMk ((measurable_pi_apply (Fin.last t)).comp measurable_snd))
      none
      ((halg t).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
      (Option.measurable_some.comp ((measurable_snoc_history t).comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk hrNew))))
      (f₂ := fun _ ↦ none) measurable_const
    convert hstep using 1
    ext ⟨u, pref⟩
    simp only [Function.comp_apply]
    cases actuationHistoryPrefix alg u t (fun i ↦ pref i.castSucc) with
    | none => simp only [Option.elim_none]
    | some h =>
      simp only [Option.elim_some]
      cases alg.decide t u h <;> rfl

private lemma measurable_actuationHistory_singleShot {K : ℕ} {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg) (t : ℕ) :
    Measurable (fun p : U × ActuationOmega K ↦
      actuationHistory (singleShotProtocol alg) p.1 p.2 t) := by
  have heq : (fun p : U × ActuationOmega K ↦
      actuationHistory (singleShotProtocol alg) p.1 p.2 t) =
      (fun q : U × (Fin t → ActuationStep K) ↦ actuationHistoryPrefix alg q.1 t q.2) ∘
        (fun p : U × ActuationOmega K ↦ (p.1, prefixProj t p.2)) := by
    refine funext fun ⟨u, ω⟩ ↦ ?_
    exact actuationHistory_singleShot_eq_prefix alg u ω t
  rw [heq]
  exact (measurable_actuationHistoryPrefix halg t).comp
    (measurable_fst.prodMk ((measurable_prefixProj t).comp measurable_snd))

private lemma map_prod_infinitePi_prefix_eval {U α β : Type*} [MeasurableSpace U]
    [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure U) [SFinite ρ] (μ : Measure α)
    [IsProbabilityMeasure μ] (t : ℕ) {f : U × (Fin t → α) → β} (hf : Measurable f) :
    (ρ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))).map
        (fun p : U × (ℕ → α) ↦ (f (p.1, prefixProj t p.2), p.2 t)) =
      ((ρ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))).map
        (fun p : U × (ℕ → α) ↦ f (p.1, prefixProj t p.2))).prod μ := by
  let f₁ : U × (ℕ → α) → U × ((Fin t → α) × α) :=
    fun p ↦ (p.1, (prefixProj t p.2, p.2 t))
  let f₂ : U × ((Fin t → α) × α) → (U × (Fin t → α)) × α :=
    fun q ↦ ((q.1, q.2.1), q.2.2)
  let f₃ : (U × (Fin t → α)) × α → β × α :=
    fun r ↦ (f r.1, r.2)
  have hf₁ : Measurable f₁ := measurable_fst.prodMk
    (((measurable_prefixProj t).prodMk (measurable_pi_apply t)).comp measurable_snd)
  have hf₂ : Measurable f₂ :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hf₃ : Measurable f₃ := (hf.comp measurable_fst).prodMk measurable_snd
  have hcomp : (fun p : U × (ℕ → α) ↦ (f (p.1, prefixProj t p.2), p.2 t)) = f₃ ∘ f₂ ∘ f₁ := rfl
  have hmap₁ : (ρ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))).map f₁ =
      ρ.prod ((Measure.pi (fun _ : Fin t ↦ μ)).prod μ) := by
    have hf₁_eq : f₁ = Prod.map id (fun ω : ℕ → α ↦ (prefixProj t ω, ω t)) := rfl
    rw [hf₁_eq, ← Measure.map_prod_map _ _ measurable_id
      ((measurable_prefixProj t).prodMk (measurable_pi_apply t)), Measure.map_id,
      map_splitPrefix_infinitePi μ t]
  have hmap₂ : (ρ.prod ((Measure.pi (fun _ : Fin t ↦ μ)).prod μ)).map f₂ =
      (ρ.prod (Measure.pi (fun _ : Fin t ↦ μ))).prod μ := by
    have hf₂_eq : f₂ = (MeasurableEquiv.prodAssoc).symm := rfl
    rw [hf₂_eq, ← Measure.prodAssoc_prod,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
    simp
  have hmap₃ : ((ρ.prod (Measure.pi (fun _ : Fin t ↦ μ))).prod μ).map f₃ =
      ((ρ.prod (Measure.pi (fun _ : Fin t ↦ μ))).map f).prod μ := by
    have hf₃_eq : f₃ = Prod.map f id := rfl
    rw [hf₃_eq, ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  have hmarg : (ρ.prod (Measure.pi (fun _ : Fin t ↦ μ))).map f =
      (ρ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))).map
        (fun p : U × (ℕ → α) ↦ f (p.1, prefixProj t p.2)) := by
    have hpref_map : (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (prefixProj t) =
        Measure.pi (fun _ : Fin t ↦ μ) := by
      have h1 := congrArg (Measure.map Prod.fst) (map_splitPrefix_infinitePi μ t)
      rw [Measure.map_map measurable_fst ((measurable_prefixProj t).prodMk (measurable_pi_apply t)),
        Measure.map_fst_prod, measure_univ, one_smul] at h1
      exact h1
    have hprod_map : (ρ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))).map
        (Prod.map id (prefixProj t)) = ρ.prod (Measure.pi (fun _ : Fin t ↦ μ)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_prefixProj t),
        Measure.map_id, hpref_map]
    rw [← hprod_map, Measure.map_map hf (measurable_id.prodMap (measurable_prefixProj t))]
    rfl
  rw [hcomp, ← Measure.map_map hf₃ (hf₂.comp hf₁), ← Measure.map_map hf₂ hf₁,
    hmap₁, hmap₂, hmap₃, hmarg]

/-- Distributional equivalence of the `(u, history_t)` traces between `singleShotProtocol alg`
over `(W, B)` and `alg` over `mixedBandit W B`. -/
theorem map_actuationHistory_singleShotProtocol {K : ℕ} {U : Type*} [MeasurableSpace U]
    (W : DiscreteChannel (Fin K) (Fin K)) {B : BanditInstance K} (hB : IsProbBandit B)
    (ρ : Measure U) [IsProbabilityMeasure ρ] {alg : CleanBAIAlgorithm K U}
    (halg : IsMeasurableCleanAlg alg) (t : ℕ) :
    (ρ.prod (actuationMeasure W B)).map
        (fun p : U × ActuationOmega K ↦
          (p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 t)) =
      (ρ.prod (cleanMeasure (mixedBandit W B))).map
        (fun p : U × CleanOmega K ↦ (p.1, cleanTrace alg p.1 p.2 t)) := by
  have : ∀ a : Fin K, IsProbabilityMeasure (B.rewardMeasure a) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  have hB_mix : IsProbBandit (mixedBandit W B) := isProbBandit_mixedBandit W hB
  have : ∀ a : Fin K, IsProbabilityMeasure (mixedRewardMeasure W B a) := hB_mix
  have : IsProbabilityMeasure (cleanMeasure (mixedBandit W B)) :=
    isProbabilityMeasure_cleanMeasure hB_mix
  have : IsProbabilityMeasure (actuationMeasure W B) := isProbabilityMeasure_actuationMeasure W hB
  induction t with
  | zero =>
    have hcomp1 : (fun p : U × ActuationOmega K ↦
        (p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 0)) =
        (fun u : U ↦ (u, some Fin.elim0)) ∘ Prod.fst := rfl
    have hcomp2 : (fun p : U × CleanOmega K ↦ (p.1, cleanTrace alg p.1 p.2 0)) =
        (fun u : U ↦ (u, some Fin.elim0)) ∘ Prod.fst := rfl
    have hconst_meas :
        Measurable (fun u : U ↦ (u, (some Fin.elim0 : Option (Fin 0 → Fin K × ℝ)))) :=
      measurable_id.prodMk measurable_const
    rw [hcomp1, hcomp2, ← Measure.map_map hconst_meas measurable_fst,
      ← Measure.map_map hconst_meas measurable_fst,
      Measure.map_fst_prod, Measure.map_fst_prod, measure_univ, measure_univ]
  | succ t ih =>
    let μ_act := (ρ.prod (actuationMeasure W B)).map
      (fun p : U × ActuationOmega K ↦ (p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 t))
    let μ_cln := (ρ.prod (cleanMeasure (mixedBandit W B))).map
      (fun p : U × CleanOmega K ↦ (p.1, cleanTrace alg p.1 p.2 t))
    have hμ_eq : μ_act = μ_cln := ih
    have hjoint_act :
        (ρ.prod (actuationMeasure W B)).map
            (fun p : U × ActuationOmega K ↦
              ((p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 t), p.2 t)) =
          μ_act.prod (stepMeasure W B) := by
      have heq_f :
          (fun p : U × ActuationOmega K ↦
            ((p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 t), p.2 t)) =
            fun p : U × ActuationOmega K ↦
              ((p.1, actuationHistoryPrefix alg p.1 t (prefixProj t p.2)), p.2 t) := by
        refine funext fun ⟨u, ω⟩ ↦ ?_
        exact Prod.ext (Prod.ext rfl (actuationHistory_singleShot_eq_prefix alg u ω t)) rfl
      have heq_m :
          μ_act = (ρ.prod (actuationMeasure W B)).map
            (fun p : U × ActuationOmega K ↦
              (p.1, actuationHistoryPrefix alg p.1 t (prefixProj t p.2))) := by
        dsimp only [μ_act]
        congr 1
        refine funext fun ⟨u, ω⟩ ↦ ?_
        exact Prod.ext rfl (actuationHistory_singleShot_eq_prefix alg u ω t)
      rw [heq_f, heq_m, actuationMeasure_def]
      exact map_prod_infinitePi_prefix_eval ρ (stepMeasure W B) t
        (measurable_fst.prodMk (measurable_actuationHistoryPrefix halg t))
    have hjoint_cln :
        (ρ.prod (cleanMeasure (mixedBandit W B))).map
            (fun p : U × CleanOmega K ↦
              ((p.1, cleanTrace alg p.1 p.2 t), p.2 t)) =
          μ_cln.prod (Measure.pi (mixedRewardMeasure W B)) := by
      have heq_f :
          (fun p : U × CleanOmega K ↦ ((p.1, cleanTrace alg p.1 p.2 t), p.2 t)) =
            fun p : U × CleanOmega K ↦
              ((p.1, cleanTracePrefix alg p.1 t (prefixProj t p.2)), p.2 t) := by
        refine funext fun ⟨u, ω⟩ ↦ ?_
        exact Prod.ext (Prod.ext rfl (cleanTrace_eq_prefix alg u ω t)) rfl
      have heq_m :
          μ_cln = (ρ.prod (cleanMeasure (mixedBandit W B))).map
            (fun p : U × CleanOmega K ↦
              (p.1, cleanTracePrefix alg p.1 t (prefixProj t p.2))) := by
        dsimp only [μ_cln]
        congr 1
        refine funext fun ⟨u, ω⟩ ↦ ?_
        exact Prod.ext rfl (cleanTrace_eq_prefix alg u ω t)
      rw [heq_f, heq_m, cleanMeasure_def]
      exact map_prod_infinitePi_prefix_eval ρ (Measure.pi (mixedRewardMeasure W B)) t
        (measurable_fst.prodMk (measurable_cleanTracePrefix halg t))
    let stepAct : (U × Option (Fin t → Fin K × ℝ)) × ActuationStep K →
        U × Option (Fin (t + 1) → Fin K × ℝ) :=
      fun q ↦ (q.1.1, Option.elim q.1.2 none fun h ↦
        match alg.decide t q.1.1 h with
        | Sum.inl a => some (Fin.snoc h (a, q.2.2 (q.2.1 a)))
        | Sum.inr _ => none)
    let stepCln : (U × Option (Fin t → Fin K × ℝ)) × (Fin K → ℝ) →
        U × Option (Fin (t + 1) → Fin K × ℝ) :=
      fun q ↦ (q.1.1, Option.elim q.1.2 none fun h ↦
        match alg.decide t q.1.1 h with
        | Sum.inl a => some (Fin.snoc h (a, q.2 a))
        | Sum.inr _ => none)
    have hstepAct_meas : Measurable stepAct := by
      refine (measurable_fst.comp measurable_fst).prodMk ?_
      have hyNew : Measurable (fun ax : Fin K ×
          ((Fin t → Fin K × ℝ) × (U × ActuationStep K)) ↦ ax.2.2.2.1 ax.1) :=
        measurable_eval_fintype.comp
          (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp
            (measurable_snd.comp measurable_snd))))
      have hrNew : Measurable (fun ax : Fin K ×
          ((Fin t → Fin K × ℝ) × (U × ActuationStep K)) ↦
          ax.2.2.2.2 (ax.2.2.2.1 ax.1)) :=
        measurable_eval_fintype.comp
          (hyNew.prodMk (measurable_snd.comp (measurable_snd.comp
            (measurable_snd.comp measurable_snd))))
      have hstep := measurable_option_sum_step
        (measurable_snd.comp measurable_fst)
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        none
        ((halg t).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
        (Option.measurable_some.comp ((measurable_snoc_history t).comp
          ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk hrNew))))
        (f₂ := fun _ ↦ none) measurable_const
      convert hstep using 1
      ext ⟨⟨u, o⟩, s⟩
      simp only [Function.comp_apply]
      cases o with
      | none => simp only [Option.elim_none]
      | some h =>
        simp only [Option.elim_some]
        cases alg.decide t u h <;> rfl
    have hstepCln_meas : Measurable stepCln := by
      refine (measurable_fst.comp measurable_fst).prodMk ?_
      have heval : Measurable (fun ax : Fin K × ((Fin t → Fin K × ℝ) × (U × (Fin K → ℝ))) ↦
          ax.2.2.2 ax.1) :=
        measurable_eval_fintype.comp
          (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have hstep := measurable_option_sum_step
        (measurable_snd.comp measurable_fst)
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        none
        ((halg t).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
        (Option.measurable_some.comp ((measurable_snoc_history t).comp
          ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk heval))))
        (f₂ := fun _ ↦ none) measurable_const
      convert hstep using 1
      ext ⟨⟨u, o⟩, r⟩
      simp only [Function.comp_apply]
      cases o with
      | none => simp only [Option.elim_none]
      | some h =>
        simp only [Option.elim_some]
        cases alg.decide t u h <;> rfl
    have hfac_act :
        (fun p : U × ActuationOmega K ↦
          (p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 (t + 1))) =
          stepAct ∘ (fun p : U × ActuationOmega K ↦
            ((p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 t), p.2 t)) := by
      ext ⟨u, ω⟩
      · rfl
      · dsimp only [Function.comp_apply, stepAct]
        rw [actuationHistory_singleShot_succ]
        cases actuationHistory (singleShotProtocol alg) u ω t with
        | none => simp only [Option.elim_none]
        | some h =>
          simp only [Option.elim_some]
          cases alg.decide t u h <;> rfl
    have hfac_cln :
        (fun p : U × CleanOmega K ↦ (p.1, cleanTrace alg p.1 p.2 (t + 1))) =
          stepCln ∘ (fun p : U × CleanOmega K ↦ ((p.1, cleanTrace alg p.1 p.2 t), p.2 t)) := by
      ext ⟨u, ω⟩
      · rfl
      · dsimp only [Function.comp_apply, stepCln]
        rw [cleanTrace_succ]
        cases cleanTrace alg u ω t with
        | none => simp only [Option.elim_none]
        | some h =>
          simp only [Option.elim_some]
          cases alg.decide t u h <;> rfl
    have hmap_act :
        (ρ.prod (actuationMeasure W B)).map
            (stepAct ∘ fun p : U × ActuationOmega K ↦
              ((p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 t), p.2 t)) =
          ((ρ.prod (actuationMeasure W B)).map
            (fun p : U × ActuationOmega K ↦
              ((p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 t), p.2 t))).map stepAct :=
      (Measure.map_map hstepAct_meas
        ((measurable_fst.prodMk (measurable_actuationHistory_singleShot halg t)).prodMk
          ((measurable_pi_apply t).comp measurable_snd))).symm
    have hmap_cln :
        (ρ.prod (cleanMeasure (mixedBandit W B))).map
            (stepCln ∘ fun p : U × CleanOmega K ↦
              ((p.1, cleanTrace alg p.1 p.2 t), p.2 t)) =
          ((ρ.prod (cleanMeasure (mixedBandit W B))).map
            (fun p : U × CleanOmega K ↦
              ((p.1, cleanTrace alg p.1 p.2 t), p.2 t))).map stepCln :=
      (Measure.map_map hstepCln_meas
        ((measurable_fst.prodMk (measurable_cleanTrace halg t)).prodMk
          ((measurable_pi_apply t).comp measurable_snd))).symm
    rw [hfac_act, hfac_cln, hmap_act, hmap_cln, hjoint_act, hjoint_cln, hμ_eq]
    ext S hS
    rw [Measure.map_apply hstepAct_meas hS, Measure.map_apply hstepCln_meas hS,
      Measure.prod_apply (hS.preimage hstepAct_meas),
      Measure.prod_apply (hS.preimage hstepCln_meas)]
    refine lintegral_congr fun ⟨u, o⟩ ↦ ?_
    classical
    have hnone_eq :
        (stepMeasure W B)
            {s : ActuationStep K | (u, (none : Option (Fin (t + 1) → Fin K × ℝ))) ∈ S} =
          (Measure.pi (mixedRewardMeasure W B))
            {r : Fin K → ℝ | (u, (none : Option (Fin (t + 1) → Fin K × ℝ))) ∈ S} := by
      by_cases hs : (u, (none : Option (Fin (t + 1) → Fin K × ℝ))) ∈ S <;>
        simp [hs, measure_univ]
    cases o with
    | none =>
      have h1 : Prod.mk (u, (none : Option (Fin t → Fin K × ℝ))) ⁻¹' (stepAct ⁻¹' S) =
          {s : ActuationStep K | (u, (none : Option (Fin (t + 1) → Fin K × ℝ))) ∈ S} := rfl
      have h2 : Prod.mk (u, (none : Option (Fin t → Fin K × ℝ))) ⁻¹' (stepCln ⁻¹' S) =
          {r : Fin K → ℝ | (u, (none : Option (Fin (t + 1) → Fin K × ℝ))) ∈ S} := rfl
      rw [h1, h2]
      exact hnone_eq
    | some h =>
      cases hdec : alg.decide t u h with
      | inr aHat =>
        have h1 : Prod.mk (u, some h) ⁻¹' (stepAct ⁻¹' S) =
            {s : ActuationStep K | (u, (none : Option (Fin (t + 1) → Fin K × ℝ))) ∈ S} := by
          ext s; simp [stepAct, hdec]
        have h2 : Prod.mk (u, some h) ⁻¹' (stepCln ⁻¹' S) =
            {r : Fin K → ℝ | (u, (none : Option (Fin (t + 1) → Fin K × ℝ))) ∈ S} := by
          ext r; simp [stepCln, hdec]
        rw [h1, h2]
        exact hnone_eq
      | inl a =>
        let g : ℝ → U × Option (Fin (t + 1) → Fin K × ℝ) :=
          fun x ↦ (u, some (Fin.snoc h (a, x)))
        have hg_meas : Measurable g :=
          measurable_const.prodMk (Option.measurable_some.comp
            ((measurable_snoc_history t).comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))))
        have h1 : Prod.mk (u, some h) ⁻¹' (stepAct ⁻¹' S) =
            (fun s : ActuationStep K ↦ s.2 (s.1 a)) ⁻¹' (g ⁻¹' S) := by
          ext s; simp [stepAct, hdec, g]
        have h2 : Prod.mk (u, some h) ⁻¹' (stepCln ⁻¹' S) =
            (fun r : Fin K → ℝ ↦ r a) ⁻¹' (g ⁻¹' S) := by
          ext r; simp [stepCln, hdec, g]
        have hf_act_meas : Measurable (fun s : ActuationStep K ↦ s.2 (s.1 a)) :=
          measurable_eval_fintype.comp
            (Measurable.prodMk ((measurable_pi_apply a).comp measurable_fst) measurable_snd)
        rw [h1, h2, ← Measure.map_apply hf_act_meas (hS.preimage hg_meas),
          singleShot_step_marginal W hB a,
          ← Measure.map_apply (measurable_pi_apply a) (hS.preimage hg_meas),
          (measurePreserving_eval (mixedRewardMeasure W B) a).map_eq]

/-- Exact equality of final-estimate probabilities between `singleShotProtocol alg` over `(W, B)`
and `alg` over `mixedBandit W B`. -/
theorem prob_actuationEstimate_singleShotProtocol_eq {K : ℕ} {U : Type*} [MeasurableSpace U]
    (W : DiscreteChannel (Fin K) (Fin K)) {B : BanditInstance K} (hB : IsProbBandit B)
    (ρ : Measure U) [IsProbabilityMeasure ρ] {alg : CleanBAIAlgorithm K U}
    (halg : IsMeasurableCleanAlg alg) (aStar : Fin K) :
    (ρ.prod (actuationMeasure W B))
        {p : U × ActuationOmega K |
          actuationEstimate (singleShotProtocol alg) p.1 p.2 = some aStar} =
      (ρ.prod (cleanMeasure (mixedBandit W B)))
        {p : U × CleanOmega K | cleanEstimate alg p.1 p.2 = some aStar} := by
  let StopSet : ∀ t : ℕ, Set (U × Option (Fin t → Fin K × ℝ)) := fun t ↦
    {q | ∃ h : Fin t → Fin K × ℝ, q.2 = some h ∧ alg.decide t q.1 h = Sum.inr aStar}
  have hStop_meas : ∀ t : ℕ, MeasurableSet (StopSet t) := by
    intro t
    let ind : U × Option (Fin t → Fin K × ℝ) → Bool := fun q ↦
      Option.elim q.2 false fun h ↦
        match alg.decide t q.1 h with
        | Sum.inl _ => false
        | Sum.inr a => decide (a = aStar)
    have hind_meas : Measurable ind := by
      have hstep :=
        measurable_option_sum_step (X := U × Option (Fin t → Fin K × ℝ))
          (H := Fin t → Fin K × ℝ) (A := Fin K) (B := Fin K) measurable_snd measurable_fst false
          ((halg t).comp (measurable_snd.prodMk measurable_fst))
          (f₁ := fun _ ↦ false) measurable_const
          ((measurable_of_fintype_domain (fun a : Fin K ↦ decide (a = aStar))).comp measurable_fst)
      convert hstep using 1
      ext ⟨u, o⟩
      dsimp only [ind]
      simp only [Function.comp_apply]
      cases o with
      | none => simp only [Option.elim_none]
      | some h =>
        simp only [Option.elim_some]
        cases alg.decide t u h <;> rfl
    have hpre : ind ⁻¹' {true} = StopSet t := by
      ext ⟨u, o⟩
      cases o with
      | none => simp [ind, StopSet]
      | some h =>
        simp only [Set.mem_preimage, Set.mem_singleton_iff, ind, Option.elim_some, StopSet,
          Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
        cases alg.decide t u h <;> simp
    rw [← hpre]
    exact (measurableSet_singleton true).preimage hind_meas
  let E_act : ℕ → Set (U × ActuationOmega K) := fun t ↦
    (fun p : U × ActuationOmega K ↦
      (p.1, actuationHistory (singleShotProtocol alg) p.1 p.2 t)) ⁻¹' StopSet t
  let E_cln : ℕ → Set (U × CleanOmega K) := fun t ↦
    (fun p : U × CleanOmega K ↦ (p.1, cleanTrace alg p.1 p.2 t)) ⁻¹' StopSet t
  have hE_act_meas : ∀ t : ℕ, MeasurableSet (E_act t) := fun t ↦
    (hStop_meas t).preimage (measurable_fst.prodMk (measurable_actuationHistory_singleShot halg t))
  have hE_cln_meas : ∀ t : ℕ, MeasurableSet (E_cln t) := fun t ↦
    (hStop_meas t).preimage (measurable_fst.prodMk (measurable_cleanTrace halg t))
  have hE_act_disj : Pairwise fun t₁ t₂ ↦ Disjoint (E_act t₁) (E_act t₂) := by
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    rintro ⟨u, ω⟩ ⟨h₁, htr₁, hdec₁⟩ ⟨h₂, htr₂, hdec₂⟩
    dsimp only [actuationHistory] at htr₁ htr₂
    cases htr_raw₁ : actuationTrace (singleShotProtocol alg) u ω t₁ with
    | none => rw [htr_raw₁] at htr₁; simp at htr₁
    | some hy₁ =>
      cases htr_raw₂ : actuationTrace (singleShotProtocol alg) u ω t₂ with
      | none => rw [htr_raw₂] at htr₂; simp at htr₂
      | some hy₂ =>
        rw [htr_raw₁] at htr₁; simp only [Option.map_some, Option.some.injEq] at htr₁
        rw [htr_raw₂] at htr₂; simp only [Option.map_some, Option.some.injEq] at htr₂
        subst htr₁ htr₂
        exact hne (actuationStoppedAt_unique (singleShotProtocol alg) u ω
          ⟨hy₁.1, hy₁.2, htr_raw₁, aStar, hdec₁⟩ ⟨hy₂.1, hy₂.2, htr_raw₂, aStar, hdec₂⟩)
  have hE_cln_disj : Pairwise fun t₁ t₂ ↦ Disjoint (E_cln t₁) (E_cln t₂) := by
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    rintro ⟨u, ω⟩ ⟨h₁, htr₁, hdec₁⟩ ⟨h₂, htr₂, hdec₂⟩
    exact hne (cleanStoppedAt_unique alg u ω ⟨h₁, htr₁, aStar, hdec₁⟩ ⟨h₂, htr₂, aStar, hdec₂⟩)
  have hunion_act :
      {p : U × ActuationOmega K |
        actuationEstimate (singleShotProtocol alg) p.1 p.2 = some aStar} =
        ⋃ t : ℕ, E_act t := by
    ext ⟨u, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E_act, Set.mem_preimage, StopSet]
    constructor
    · intro h
      classical
      rw [actuationEstimate_def] at h
      split_ifs at h with hex
      · dsimp only at h
        have hspec := Nat.find_spec hex
        set t := Nat.find hex
        rcases hspec with ⟨h_tr, y_tr, htr, a', hdec⟩
        rw [htr] at h
        dsimp only at h
        rw [hdec] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨t, h_tr, by simp [actuationHistory, htr], hdec⟩
    · rintro ⟨t, h_tr, htr, hdec⟩
      dsimp only [actuationHistory] at htr
      cases htr_raw : actuationTrace (singleShotProtocol alg) u ω t with
      | none => rw [htr_raw] at htr; simp at htr
      | some hy =>
        rw [htr_raw] at htr
        simp only [Option.map_some, Option.some.injEq] at htr
        subst htr
        exact actuationEstimate_eq_of_stoppedAt (singleShotProtocol alg) u ω htr_raw hdec
  have hunion_cln :
      {p : U × CleanOmega K | cleanEstimate alg p.1 p.2 = some aStar} =
        ⋃ t : ℕ, E_cln t := by
    ext ⟨u, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E_cln, Set.mem_preimage, StopSet]
    constructor
    · intro h
      classical
      rw [cleanEstimate_def] at h
      split_ifs at h with hex
      · dsimp only at h
        have hspec := Nat.find_spec hex
        set t := Nat.find hex
        rcases hspec with ⟨h_tr, htr, a', hdec⟩
        rw [htr] at h
        dsimp only at h
        rw [hdec] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨t, h_tr, htr, hdec⟩
    · rintro ⟨t, h_tr, htr, hdec⟩
      exact cleanEstimate_eq_of_stoppedAt alg u ω htr hdec
  rw [hunion_act, hunion_cln, measure_iUnion hE_act_disj hE_act_meas,
    measure_iUnion hE_cln_disj hE_cln_meas]
  refine tsum_congr fun t ↦ ?_
  have hmap := congrArg (fun m ↦ m (StopSet t))
    (map_actuationHistory_singleShotProtocol W hB ρ halg t)
  rw [Measure.map_apply (measurable_fst.prodMk (measurable_actuationHistory_singleShot halg t))
      (hStop_meas t),
    Measure.map_apply (measurable_fst.prodMk (measurable_cleanTrace halg t)) (hStop_meas t)] at hmap
  exact hmap

/-- Single-shot $\delta$-correctness equivalence: `singleShotProtocol alg` is $\delta$-correct over
`(W, B)` iff `alg` is $\delta$-correct on the mixed instance `mixedBandit W B`. -/
theorem isDeltaCorrectActuation_singleShotProtocol_iff {K : ℕ} {U : Type*} [MeasurableSpace U]
    (W : DiscreteChannel (Fin K) (Fin K)) {B : BanditInstance K} (hB : IsProbBandit B)
    (ρ : Measure U) [IsProbabilityMeasure ρ] (δ : ℝ) {alg : CleanBAIAlgorithm K U}
    (halg : IsMeasurableCleanAlg alg) (aStar : Fin K) :
    IsDeltaCorrectActuation W B ρ δ (singleShotProtocol alg) aStar ↔
      IsDeltaCorrectClean (mixedBandit W B) ρ δ alg aStar := by
  rw [isDeltaCorrectActuation_def, isDeltaCorrectClean_def,
    prob_actuationEstimate_singleShotProtocol_eq W hB ρ halg aStar]

end SingleShotMixing

end Papers.arxiv_2604_02255

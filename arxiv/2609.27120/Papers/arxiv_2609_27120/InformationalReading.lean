module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2609_27120.Reducibility

/-!
# Informational and PID Reading of the Two-Boundary Reducibility Criterion

This module formalizes the information-theoretic and partial-information-decomposition (PID)
aspects of Section 8 (`\label{sec:scope}`, Remarks `\label{rem:reducibility-information}`, and
`\label{rem:separating}`) of `arXiv:2609.27120v1`:

1. Quotient and dependent-sigma measurable space structures on `EffectiveBoundary p` and
   `TotalEffectiveBoundary X`, and measurability of `effectiveOfWeight`, `effectiveOfOutput`,
   `dbciOperator`, `dbciOfEffective`, and `totalDBCI`.
2. Fiber-conditional laws `fiberCondMeasure` and discrete-conditioning mutual information
   `condMutualInfoENN` on arbitrary measurable probability spaces `(\Omega, \mathrm{law})`, with
   symmetry `condMutualInfoENN_comm`.
3. Mutual-information identity $I(Y; D \mid P) = I(Y; \bar{B} \mid P)$
   (`condMutualInfoENN_dbci_eq_effective`) and universal vanishing under forward determination or
   injective $P$ (`condMutualInfoENN_eq_zero_of_isForwardDetermined`,
   `condMutualInfoENN_dbci_eq_zero_of_isForwardDetermined`,
   `condMutualInfoENN_eq_zero_of_injective`).
4. Almost-sure and countable full-support converses
   (`ae_determined_of_condMutualInfoENN_self_eq_zero`,
   `isForwardDetermined_of_condMutualInfoENN_self_eq_zero`,
   `isForwardDetermined_of_forall_condMutualInfoENN_eq_zero`,
   `isForwardDetermined_iff_forall_condMutualInfoENN_eq_zero`).
5. Separation and PID witnesses: target-relevance separation
   (`exists_non_forwardDetermined_relevance_separation`), single-target zero-CMI non-reducibility
   (`exists_single_target_zero_cmi_not_forwardDetermined`), null-outlier universal zero-CMI
   (`exists_null_outlier_universal_zero_cmi_not_forwardDetermined`), and an XOR pure-synergy
   witness with $I(Y; P) = I(Y; B) = 0$ and $I(Y; \bar{B} \mid P) > 0$
   (`exists_xor_synergy_marginal_indep_pos_cmi`).
6. Finite-alphabet bridge to `InformationTheory.condMutualInfoRVReal` on arbitrary measurable case
   spaces (`condMutualInfoRVReal_dbci_eq_effective`,
   `condMutualInfoRVReal_eq_zero_of_isForwardDetermined`).

## Main declarations

- `Papers.arxiv_2609_27120.instMeasurableSpaceEffectiveBoundary`,
  `Papers.arxiv_2609_27120.measurable_effectiveOfWeight`,
  `Papers.arxiv_2609_27120.measurable_totalDBCI`: measurable-space API for effective
  backward boundaries.
- `Papers.arxiv_2609_27120.fiberCondMeasure`,
  `Papers.arxiv_2609_27120.condMutualInfoENN`,
  `Papers.arxiv_2609_27120.condMutualInfoENN_dbci_eq_effective`,
  `Papers.arxiv_2609_27120.condMutualInfoENN_eq_zero_of_isForwardDetermined`: fiberwise
  conditional mutual information and DBCI/effective equivalence.
- `Papers.arxiv_2609_27120.ae_determined_of_condMutualInfoENN_self_eq_zero`,
  `Papers.arxiv_2609_27120.isForwardDetermined_iff_forall_condMutualInfoENN_eq_zero`:
  almost-sure and countable full-support converses.
- `Papers.arxiv_2609_27120.exists_non_forwardDetermined_relevance_separation`,
  `Papers.arxiv_2609_27120.exists_single_target_zero_cmi_not_forwardDetermined`,
  `Papers.arxiv_2609_27120.exists_null_outlier_universal_zero_cmi_not_forwardDetermined`,
  `Papers.arxiv_2609_27120.exists_xor_synergy_marginal_indep_pos_cmi`: separation and PID
  pure-synergy witnesses.
- `Papers.arxiv_2609_27120.condMutualInfoRVReal_dbci_eq_effective`,
  `Papers.arxiv_2609_27120.condMutualInfoRVReal_eq_zero_of_isForwardDetermined`:
  finite-alphabet real conditional mutual information bridge.

## Source correspondence

In `main.tex` (`arXiv:2609.27120v1`, Section `\label{sec:scope}`):
- Remarks `\label{rem:reducibility-information}` and `\label{rem:pid}`:
  `fiberCondMeasure`, `condMutualInfoENN`, `condMutualInfoENN_comm`,
  `condMutualInfoENN_dbci_eq_effective`, `condMutualInfoENN_eq_zero_of_isForwardDetermined`,
  `condMutualInfoENN_dbci_eq_zero_of_isForwardDetermined`,
  `ae_determined_of_condMutualInfoENN_self_eq_zero`,
  `isForwardDetermined_of_condMutualInfoENN_self_eq_zero`,
  `isForwardDetermined_of_forall_condMutualInfoENN_eq_zero`,
  `isForwardDetermined_iff_forall_condMutualInfoENN_eq_zero`,
  `exists_non_forwardDetermined_relevance_separation`,
  `exists_single_target_zero_cmi_not_forwardDetermined`,
  `exists_null_outlier_universal_zero_cmi_not_forwardDetermined`,
  `exists_xor_synergy_marginal_indep_pos_cmi`, `condMutualInfoRVReal_dbci_eq_effective`,
  `condMutualInfoRVReal_eq_zero_of_isForwardDetermined`.
- Remark `\label{rem:separating}` (CMI vanishing for injective $P$):
  `condMutualInfoENN_eq_zero_of_injective`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_27120

open scoped BigOperators ENNReal
open MeasureTheory InformationTheory ProbabilityTheory

universe u v

section MeasurableInstances

variable {X : Type*}

/-- Quotient measurable space on `EffectiveBoundary p`. -/
instance instMeasurableSpaceEffectiveBoundary (p : X → ℝ) :
    MeasurableSpace (EffectiveBoundary p) :=
  @Quotient.instMeasurableSpace (X → ℝ) (supportPropSetoid p) inferInstance

/-- `effectiveOfWeight p` is measurable into the quotient σ-algebra. -/
lemma measurable_effectiveOfWeight (p : X → ℝ) :
    Measurable (effectiveOfWeight p) :=
  fun _ hs ↦ hs

/-- `Sigma.mk p` is measurable into `TotalEffectiveBoundary X`. -/
lemma measurable_sigmaMk_effectiveBoundary (p : X → ℝ) :
    Measurable (Sigma.mk p : EffectiveBoundary p → TotalEffectiveBoundary X) := by
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf] at hs
  exact hs p

/-- `effectiveOfOutput p` is measurable `(X → ℝ) → EffectiveBoundary p`. -/
lemma measurable_effectiveOfOutput (p : X → ℝ) :
    Measurable (effectiveOfOutput p) := by
  have heq : effectiveOfOutput p = effectiveOfWeight p ∘ fun d x ↦ d x / p x :=
    funext fun d ↦ effectiveOfOutput_def p d
  have hdiv : Measurable (fun (d : X → ℝ) (x : X) ↦ d x / p x) :=
    Measurable.of_eval fun x ↦ (measurable_pi_apply (X := fun _ ↦ ℝ) x).div_const (p x)
  rw [heq]
  exact (measurable_effectiveOfWeight p).comp hdiv

/-- `dbciOperator p` is measurable `(X → ℝ) → (X → ℝ)` for finite `X`. -/
lemma measurable_dbciOperator_right [Fintype X] (p : X → ℝ) :
    Measurable (dbciOperator p) := by
  refine Measurable.of_eval fun x ↦ ?_
  simp only [dbciOperator_apply]
  have hnum : Measurable fun b : X → ℝ ↦ p x * b x :=
    measurable_const.mul (measurable_pi_apply x)
  have hden : Measurable fun b : X → ℝ ↦ ∑ y : X, p y * b y :=
    Finset.measurable_sum _ fun y _ ↦ measurable_const.mul (measurable_pi_apply y)
  exact hnum.div hden

/-- `dbciOfEffective p` is measurable `EffectiveBoundary p → (X → ℝ)`. -/
lemma measurable_dbciOfEffective [Fintype X] (p : X → ℝ) :
    Measurable (dbciOfEffective p) :=
  fun _ hs ↦ measurable_dbciOperator_right p hs

/-- Evaluation `totalDBCI` is measurable `TotalEffectiveBoundary X → (X → ℝ)`. -/
lemma measurable_totalDBCI [Fintype X] :
    Measurable (totalDBCI (X := X)) := by
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf]
  intro p
  exact measurable_dbciOfEffective p hs

end MeasurableInstances

section FiberConditionalMutualInfo

variable {Ω α β γ : Type*} [MeasurableSpace Ω]

/-- Fiber conditional probability law $\mathrm{law}(\cdot \mid W = w)$ obtained by normalizing the
restriction of `law` to the fiber $W^{-1}(\{w\})$. -/
def fiberCondMeasure (law : Measure Ω) (W : Ω → γ) (w : γ) : Measure Ω :=
  (law (W ⁻¹' {w}))⁻¹ • law.restrict (W ⁻¹' {w})

/-- Definitional unfolding of `fiberCondMeasure`. -/
lemma fiberCondMeasure_def (law : Measure Ω) (W : Ω → γ) (w : γ) :
    fiberCondMeasure law W w = (law (W ⁻¹' {w}))⁻¹ • law.restrict (W ⁻¹' {w}) :=
  rfl

/-- `fiberCondMeasure` is absolutely continuous with respect to `law`. -/
lemma fiberCondMeasure_absolutelyContinuous (law : Measure Ω) (W : Ω → γ) (w : γ) :
    fiberCondMeasure law W w ≪ law :=
  Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous

/-- When `law` is a probability measure and `law (W ⁻¹' {w}) ≠ 0`, `fiberCondMeasure law W w` is a
probability measure. -/
lemma isProbabilityMeasure_fiberCondMeasure (law : Measure Ω) [IsProbabilityMeasure law]
    (W : Ω → γ) {w : γ} (hw : law (W ⁻¹' {w}) ≠ 0) :
    IsProbabilityMeasure (fiberCondMeasure law W w) where
  measure_univ := by
    rw [fiberCondMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hw (measure_ne_top law _)

/-- Under `fiberCondMeasure law W w`, `W ω = w` almost everywhere whenever the fiber $W^{-1}(\{w\})$
is measurable. -/
lemma ae_fiberCondMeasure_eq (law : Measure Ω) {W : Ω → γ} {w : γ}
    (hm : MeasurableSet (W ⁻¹' {w})) :
    (fun ω ↦ W ω) =ᵐ[fiberCondMeasure law W w] fun _ ↦ w := by
  rw [Filter.EventuallyEq, ae_iff, fiberCondMeasure_def, smul_apply, smul_eq_mul]
  have hsub : {a | ¬W a = w} = (W ⁻¹' {w})ᶜ := by ext a; simp
  rw [hsub, Measure.restrict_apply hm.compl, Set.compl_inter_self, measure_empty, mul_zero]

/-- Discrete-conditioning mutual information $I(U; V \mid W)$ on any measurable probability space
`(Ω, law)`: $\sum_w \mathrm{law}(W^{-1}(\{w\})) \cdot I_{\mathrm{law}(\cdot \mid W = w)}(U; V)$. -/
def condMutualInfoENN [MeasurableSpace α] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (law : Measure Ω) : ℝ≥0∞ :=
  ∑' w : γ, law (W ⁻¹' {w}) * InformationTheory.mutualInfoRV U V (fiberCondMeasure law W w)

/-- Definitional unfolding of `condMutualInfoENN`. -/
lemma condMutualInfoENN_def [MeasurableSpace α] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (law : Measure Ω) :
    condMutualInfoENN U V W law =
      ∑' w : γ, law (W ⁻¹' {w}) * InformationTheory.mutualInfoRV U V (fiberCondMeasure law W w) :=
  rfl

/-- Symmetry of `condMutualInfoENN` in its first two arguments on probability spaces. -/
theorem condMutualInfoENN_comm [MeasurableSpace α] [MeasurableSpace β]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hU : AEMeasurable U law) (hV : AEMeasurable V law) :
    condMutualInfoENN U V W law = condMutualInfoENN V U W law := by
  rw [condMutualInfoENN_def, condMutualInfoENN_def]
  refine tsum_congr fun w ↦ ?_
  by_cases hw : law (W ⁻¹' {w}) = 0
  · simp [hw]
  · have : IsProbabilityMeasure (fiberCondMeasure law W w) :=
      isProbabilityMeasure_fiberCondMeasure law W hw
    have hac := fiberCondMeasure_absolutelyContinuous law W w
    rw [InformationTheory.mutualInfoRV_comm (hU.mono_ac hac) (hV.mono_ac hac)]

private lemma mutualInfoRV_congr_right [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {U : Ω → α} {V₁ V₂ : Ω → β} (hV : V₁ =ᵐ[μ] V₂) :
    InformationTheory.mutualInfoRV U V₁ μ = InformationTheory.mutualInfoRV U V₂ μ := by
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
  congr 1
  exact Measure.map_congr (Filter.Eventually.mono hV fun ω h ↦ by simp [h])

/-- **Remark (Informational reading)**: on any measurable probability space `(Ω, law)` with
measurable forward boundary `P`, backward boundary `B`, and strictly positive overlap, the
discrete-conditioning mutual information `condMutualInfoENN` carried by
`D = dbciOperator (P ω) (B ω)` beyond `P` equals that carried by `effectiveBoundary P B` for every
measurable random variable `Y`. -/
theorem condMutualInfoENN_dbci_eq_effective {X δ : Type*} [Fintype X] [MeasurableSpace δ]
    {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hB : Measurable B) (hY : Measurable Y)
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) :
    condMutualInfoENN Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law =
      condMutualInfoENN Y (effectiveBoundary P B) P law := by
  rw [condMutualInfoENN_def, condMutualInfoENN_def]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : law (P ⁻¹' {p}) = 0
  · simp [hp]
  · have hprob : IsProbabilityMeasure (fiberCondMeasure law P p) :=
      isProbabilityMeasure_fiberCondMeasure law P hp
    have hae : P =ᵐ[fiberCondMeasure law P p] fun _ ↦ p :=
      ae_fiberCondMeasure_eq law (hP (measurableSet_singleton p))
    let f_p : (X → ℝ) → TotalEffectiveBoundary X := fun d ↦ ⟨p, effectiveOfOutput p d⟩
    have hf_p : Measurable f_p :=
      (measurable_sigmaMk_effectiveBoundary p).comp (measurable_effectiveOfOutput p)
    have hD_meas : Measurable fun ω ↦ dbciOperator (P ω) (B ω) := by
      refine Measurable.of_eval fun x ↦ ?_
      have hnum : Measurable fun ω ↦ P ω x * B ω x :=
        ((measurable_pi_apply x).comp hP).mul ((measurable_pi_apply x).comp hB)
      have hden : Measurable fun ω ↦ ∑ y : X, P ω y * B ω y :=
        Finset.measurable_sum _ fun y _ ↦
          ((measurable_pi_apply y).comp hP).mul ((measurable_pi_apply y).comp hB)
      simp only [dbciOperator_apply]
      exact hnum.div hden
    have hBbar_aeEq : effectiveBoundary P B =ᵐ[fiberCondMeasure law P p]
        (Sigma.mk p ∘ effectiveOfWeight p ∘ B) :=
      Filter.Eventually.mono hae fun ω hω ↦ by
        rw [effectiveBoundary_def, hω]
        rfl
    have hBbar_meas_fiber : Measurable (Sigma.mk p ∘ effectiveOfWeight p ∘ B) :=
      (measurable_sigmaMk_effectiveBoundary p).comp ((measurable_effectiveOfWeight p).comp hB)
    have hBbar_ae : AEMeasurable (effectiveBoundary P B) (fiberCondMeasure law P p) :=
      hBbar_meas_fiber.aemeasurable.congr hBbar_aeEq.symm
    have hD_eq : (fun ω ↦ dbciOperator (P ω) (B ω)) = totalDBCI ∘ effectiveBoundary P B :=
      funext fun ω ↦ (totalDBCI_effectiveBoundary P B ω).symm
    have hf_p_eq : (f_p ∘ fun ω ↦ dbciOperator (P ω) (B ω)) =ᵐ[fiberCondMeasure law P p]
        effectiveBoundary P B := by
      refine Filter.Eventually.mono hae fun ω hω ↦ ?_
      have hZp : 0 < ∑ y : X, p y * B ω y := by
        simpa only [hω] using hZ ω
      dsimp [f_p]
      rw [effectiveBoundary_def, hω, effectiveOfOutput_dbciOperator hZp]
    have hle1 : InformationTheory.mutualInfoRV Y (fun ω ↦ dbciOperator (P ω) (B ω))
          (fiberCondMeasure law P p) ≤
        InformationTheory.mutualInfoRV Y (effectiveBoundary P B) (fiberCondMeasure law P p) := by
      rw [hD_eq]
      simpa only [Function.id_comp] using
        InformationTheory.mutualInfoRV_comp_le hY.aemeasurable hBbar_ae measurable_id
          measurable_totalDBCI
    have hle2 : InformationTheory.mutualInfoRV Y (effectiveBoundary P B)
          (fiberCondMeasure law P p) ≤
        InformationTheory.mutualInfoRV Y (fun ω ↦ dbciOperator (P ω) (B ω))
          (fiberCondMeasure law P p) := by
      rw [← mutualInfoRV_congr_right hf_p_eq]
      simpa only [Function.id_comp] using
        InformationTheory.mutualInfoRV_comp_le hY.aemeasurable hD_meas.aemeasurable measurable_id
          hf_p
    congr 1
    exact le_antisymm hle1 hle2

private lemma mutualInfoRV_const_right_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → α} {V : Ω → β}
    (hU : AEMeasurable U μ) (c : β) (hV : V =ᵐ[μ] fun _ ↦ c) :
    InformationTheory.mutualInfoRV U V μ = 0 := by
  rw [mutualInfoRV_congr_right hV,
    InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hU aemeasurable_const]
  exact ProbabilityTheory.indepFun_const_right U c

/-- Under `IsForwardDetermined P B`, `condMutualInfoENN Y (effectiveBoundary P B) P law = 0` for
every measurable random variable `Y`. -/
theorem condMutualInfoENN_eq_zero_of_isForwardDetermined {X δ : Type*} [Countable X]
    [MeasurableSpace δ] {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hY : Measurable Y) (hdet : IsForwardDetermined P B) :
    condMutualInfoENN Y (effectiveBoundary P B) P law = 0 := by
  rw [condMutualInfoENN_def]
  refine tsum_eq_zero_iff.mpr fun p ↦ ?_
  by_cases hp : law (P ⁻¹' {p}) = 0
  · simp [hp]
  · have hprob : IsProbabilityMeasure (fiberCondMeasure law P p) :=
      isProbabilityMeasure_fiberCondMeasure law P hp
    have hne : (P ⁻¹' {p}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hp (by simp [hempty])
    obtain ⟨ω₀, hω₀⟩ := hne
    have hP₀ : P ω₀ = p := hω₀
    have hae : P =ᵐ[fiberCondMeasure law P p] fun _ ↦ p :=
      ae_fiberCondMeasure_eq law (hP (measurableSet_singleton p))
    have hBbar_ae : effectiveBoundary P B =ᵐ[fiberCondMeasure law P p]
        fun _ ↦ effectiveBoundary P B ω₀ :=
      Filter.Eventually.mono hae fun ω hω ↦
        ((isForwardDetermined_iff_effectiveBoundary_eq P B).mp hdet) ω ω₀ (hω.trans hP₀.symm)
    have hmi : InformationTheory.mutualInfoRV Y (effectiveBoundary P B)
        (fiberCondMeasure law P p) = 0 :=
      mutualInfoRV_const_right_ae
        (hY.aemeasurable.mono_ac (fiberCondMeasure_absolutelyContinuous law P p))
        (effectiveBoundary P B ω₀) hBbar_ae
    simp [hmi]

/-- Under `IsForwardDetermined P B`, `condMutualInfoENN Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law
= 0` for every measurable random variable `Y`. -/
theorem condMutualInfoENN_dbci_eq_zero_of_isForwardDetermined {X δ : Type*} [Fintype X]
    [MeasurableSpace δ] {P B : Ω → X → ℝ} {Y : Ω → δ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hY : Measurable Y) (hdet : IsForwardDetermined P B) :
    condMutualInfoENN Y (fun ω ↦ dbciOperator (P ω) (B ω)) P law = 0 := by
  rw [condMutualInfoENN_def]
  refine tsum_eq_zero_iff.mpr fun p ↦ ?_
  by_cases hp : law (P ⁻¹' {p}) = 0
  · simp [hp]
  · have hprob : IsProbabilityMeasure (fiberCondMeasure law P p) :=
      isProbabilityMeasure_fiberCondMeasure law P hp
    have hne : (P ⁻¹' {p}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hp (by simp [hempty])
    obtain ⟨ω₀, hω₀⟩ := hne
    have hP₀ : P ω₀ = p := hω₀
    have hae : P =ᵐ[fiberCondMeasure law P p] fun _ ↦ p :=
      ae_fiberCondMeasure_eq law (hP (measurableSet_singleton p))
    have hD_ae : (fun ω ↦ dbciOperator (P ω) (B ω)) =ᵐ[fiberCondMeasure law P p]
        fun _ ↦ dbciOperator (P ω₀) (B ω₀) :=
      Filter.Eventually.mono hae fun ω hω ↦ by
        dsimp only
        have hBbar := ((isForwardDetermined_iff_effectiveBoundary_eq P B).mp hdet)
          ω ω₀ (hω.trans hP₀.symm)
        rw [← totalDBCI_effectiveBoundary, ← totalDBCI_effectiveBoundary, hBbar]
    have hmi : InformationTheory.mutualInfoRV Y (fun ω ↦ dbciOperator (P ω) (B ω))
        (fiberCondMeasure law P p) = 0 :=
      mutualInfoRV_const_right_ae
        (hY.aemeasurable.mono_ac (fiberCondMeasure_absolutelyContinuous law P p))
        (dbciOperator (P ω₀) (B ω₀)) hD_ae
    simp [hmi]

/-- When `P` is injective on a measurable probability space `(Ω, law)`, `condMutualInfoENN Y
(effectiveBoundary P B) P law = 0` for every measurable target `Y`. -/
theorem condMutualInfoENN_eq_zero_of_injective {X δ : Type*} [Countable X]
    [MeasurableSpace δ] {P B : Ω → X → ℝ} {Y : Ω → δ}
    {law : Measure Ω} [IsProbabilityMeasure law]
    (hP : Measurable P) (hY : Measurable Y) (hinj : Function.Injective P) :
    condMutualInfoENN Y (effectiveBoundary P B) P law = 0 :=
  condMutualInfoENN_eq_zero_of_isForwardDetermined hP hY (isForwardDetermined_of_injective B hinj)

private lemma fiber_const_of_self_mutualInfoRV_zero {X : Type*} [Fintype X]
    [Countable Ω] [MeasurableSingletonClass Ω]
    {P B : Ω → X → ℝ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) {p : X → ℝ} (hp : law (P ⁻¹' {p}) ≠ 0)
    (hmi : InformationTheory.mutualInfoRV (effectiveBoundary P B) (effectiveBoundary P B)
      (fiberCondMeasure law P p) = 0) :
    ∃ ω₀ : Ω, P ω₀ = p ∧ ∀ ω : Ω, P ω = p → law {ω} ≠ 0 →
      effectiveBoundary P B ω = effectiveBoundary P B ω₀ := by
  let μ_p := fiberCondMeasure law P p
  have hprob : IsProbabilityMeasure μ_p := isProbabilityMeasure_fiberCondMeasure law P hp
  have hBbar_meas : Measurable (effectiveBoundary P B) := measurable_of_countable _
  let D : Ω → (X → ℝ) := fun ω ↦ dbciOperator (P ω) (B ω)
  have hD_eq : D = totalDBCI ∘ effectiveBoundary P B :=
    funext fun ω ↦ (totalDBCI_effectiveBoundary P B ω).symm
  have hmiD : InformationTheory.mutualInfoRV D D μ_p = 0 := by
    apply le_antisymm _ zero_le
    rw [← hmi, hD_eq]
    exact InformationTheory.mutualInfoRV_comp_le hBbar_meas.aemeasurable
      hBbar_meas.aemeasurable measurable_totalDBCI measurable_totalDBCI
  have hD_meas : Measurable D := measurable_of_countable D
  have hindep : D ⟂ᵢ[μ_p] D :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      hD_meas.aemeasurable hD_meas.aemeasurable).mp hmiD
  have hex_atom : ∃ ω₀ : Ω, μ_p {ω₀} ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have huniv : (⋃ ω : Ω, ({ω} : Set Ω)) = Set.univ := by ext ω; simp
    have h0 : μ_p Set.univ = 0 := by
      rw [← huniv]
      exact measure_iUnion_null hnone
    exact one_ne_zero (measure_univ (μ := μ_p) |>.symm.trans h0)
  obtain ⟨ω₀, hω₀⟩ := hex_atom
  have hP₀ : P ω₀ = p := by
    by_contra hne
    have hdisj : ({ω₀} : Set Ω) ∩ (P ⁻¹' {p}) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hne
    have h0 : μ_p {ω₀} = 0 := by
      simp [μ_p, fiberCondMeasure_def, Measure.restrict_apply (measurableSet_singleton ω₀), hdisj]
    exact hω₀ h0
  let s : Set Ω := D ⁻¹' {D ω₀}
  have hs_meas : MeasurableSet s := hD_meas (measurableSet_singleton (D ω₀))
  have hs_mul : μ_p s * μ_p s = μ_p s := by
    have hind := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
      {D ω₀} {D ω₀} (measurableSet_singleton _) (measurableSet_singleton _)
    simpa only [s, Set.inter_self] using hind.symm
  have hs_ne0 : μ_p s ≠ 0 := fun h0 ↦
    hω₀ (le_antisymm ((measure_mono (fun ω hω ↦ by simp_all [s])).trans h0.le) zero_le)
  have hs_one : μ_p s = 1 :=
    (ENNReal.mul_eq_left hs_ne0 (measure_ne_top μ_p s)).mp hs_mul
  have hsc_zero : μ_p sᶜ = 0 := by
    rw [measure_compl hs_meas (measure_ne_top μ_p s), measure_univ, hs_one, tsub_self]
  refine ⟨ω₀, hP₀, fun ω hPω hlawω ↦ ?_⟩
  have hmem : ω ∈ s := by
    by_contra hnot
    have hμω : μ_p {ω} ≠ 0 := by
      have hsub : ({ω} : Set Ω) ∩ (P ⁻¹' {p}) = {ω} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
          and_iff_left_iff_imp]
        rintro rfl
        exact hPω
      rw [show μ_p {ω} = (law (P ⁻¹' {p}))⁻¹ * law {ω} by
        simp [μ_p, fiberCondMeasure_def, Measure.restrict_apply (measurableSet_singleton ω), hsub]]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top law _)) hlawω
    have hle : μ_p {ω} ≤ μ_p sᶜ := measure_mono (Set.singleton_subset_iff.mpr hnot)
    exact hμω (le_antisymm (hle.trans hsc_zero.le) zero_le)
  exact effectiveBoundary_eq_of_dbciOperator_eq (hPω.trans hP₀.symm) hmem (hZ ω) (hZ ω₀)

/-- **Almost-sure converse on countable spaces**: on a countable measurable case space `Ω` with
measurable singletons, if `condMutualInfoENN (effectiveBoundary P B) (effectiveBoundary P B) P law =
0`, then `effectiveBoundary P B` coincides `law`-almost everywhere with a function of `P`. -/
theorem ae_determined_of_condMutualInfoENN_self_eq_zero {X : Type*} [Fintype X]
    [Countable Ω] [MeasurableSingletonClass Ω]
    {P B : Ω → X → ℝ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y)
    (h0 : condMutualInfoENN (effectiveBoundary P B) (effectiveBoundary P B) P law = 0) :
    ∃ F : (X → ℝ) → TotalEffectiveBoundary X, effectiveBoundary P B =ᵐ[law] F ∘ P := by
  classical
  have hfiber_mi : ∀ p : X → ℝ, law (P ⁻¹' {p}) ≠ 0 →
      InformationTheory.mutualInfoRV (effectiveBoundary P B) (effectiveBoundary P B)
        (fiberCondMeasure law P p) = 0 := fun p hp ↦ by
    rw [condMutualInfoENN_def] at h0
    have hterm := tsum_eq_zero_iff.mp h0 p
    exact (mul_eq_zero.mp hterm).resolve_left hp
  have hwit : ∀ p : X → ℝ, law (P ⁻¹' {p}) ≠ 0 →
      ∃ ω₀ : Ω, P ω₀ = p ∧ ∀ ω : Ω, P ω = p → law {ω} ≠ 0 →
        effectiveBoundary P B ω = effectiveBoundary P B ω₀ :=
    fun p hp ↦ fiber_const_of_self_mutualInfoRV_zero hZ hp (hfiber_mi p hp)
  let F : (X → ℝ) → TotalEffectiveBoundary X := fun p ↦
    if hp : law (P ⁻¹' {p}) ≠ 0 then effectiveBoundary P B (hwit p hp).choose
    else ⟨p, effectiveOfWeight p 0⟩
  refine ⟨F, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {ω : Ω | ¬effectiveBoundary P B ω = (F ∘ P) ω} ⊆ {ω : Ω | law {ω} = 0} := by
    intro ω hne
    by_contra hlaw
    have hp : law (P ⁻¹' {P ω}) ≠ 0 := fun h0' ↦
      hlaw (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr rfl)).trans h0'.le) zero_le)
    have hspec := (hwit (P ω) hp).choose_spec
    have heq : effectiveBoundary P B ω = effectiveBoundary P B (hwit (P ω) hp).choose :=
      hspec.2 ω rfl hlaw
    exact hne (by simpa [F, hp] using heq)
  refine measure_mono_null hsub ?_
  have hunion : {ω : Ω | law {ω} = 0} = ⋃ ω ∈ {ω : Ω | law {ω} = 0}, ({ω} : Set Ω) := by
    ext ω
    simp
  rw [hunion]
  exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun _ hω ↦ hω

/-- **Countable full-support converse**: when `law {ω} > 0` for every case `ω` on a countable case
space, `condMutualInfoENN (effectiveBoundary P B) (effectiveBoundary P B) P law = 0` implies
pointwise `IsForwardDetermined P B`. -/
theorem isForwardDetermined_of_condMutualInfoENN_self_eq_zero {X : Type*} [Fintype X]
    [Countable Ω] [MeasurableSingletonClass Ω]
    {P B : Ω → X → ℝ} {law : Measure Ω} [IsProbabilityMeasure law]
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) (hpos : ∀ ω : Ω, 0 < law {ω})
    (h0 : condMutualInfoENN (effectiveBoundary P B) (effectiveBoundary P B) P law = 0) :
    IsForwardDetermined P B := by
  obtain ⟨F, hae⟩ := ae_determined_of_condMutualInfoENN_self_eq_zero hZ h0
  have hpt : ∀ ω : Ω, effectiveBoundary P B ω = F (P ω) := fun ω ↦ by
    by_contra hne
    have hle : law {ω} ≤ law {ω' : Ω | ¬effectiveBoundary P B ω' = (F ∘ P) ω'} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [ae_iff.mp hae, nonpos_iff_eq_zero] at hle
    exact (hpos ω).ne' hle
  rw [isForwardDetermined_iff_effectiveBoundary_eq]
  intro ω₁ ω₂ hP
  rw [hpt ω₁, hpt ω₂, hP]

/-- **Universal CMI converse on countable full-support spaces**: if `law {ω} > 0` for every case
`ω` and `condMutualInfoENN Y (effectiveBoundary P B) P law = 0` for every measurable target `Y`,
then `IsForwardDetermined P B`. -/
theorem isForwardDetermined_of_forall_condMutualInfoENN_eq_zero {X : Type u} {Ω' : Type v}
    [Fintype X] [MeasurableSpace Ω'] [Countable Ω'] [MeasurableSingletonClass Ω']
    {P B : Ω' → X → ℝ} {law : Measure Ω'} [IsProbabilityMeasure law]
    (hZ : ∀ ω : Ω', 0 < ∑ y : X, P ω y * B ω y) (hpos : ∀ ω : Ω', 0 < law {ω})
    (hall : ∀ (δ : Type u) [MeasurableSpace δ] (Y : Ω' → δ), Measurable Y →
      condMutualInfoENN Y (effectiveBoundary P B) P law = 0) :
    IsForwardDetermined P B :=
  isForwardDetermined_of_condMutualInfoENN_self_eq_zero hZ hpos
    (hall (TotalEffectiveBoundary X) (effectiveBoundary P B) (measurable_of_countable _))

/-- **Equivalence under countable full support**: when every case in a countable space has positive
probability under `law`, `IsForwardDetermined P B` holds if and only if
`condMutualInfoENN Y (effectiveBoundary P B) P law = 0` for every measurable target `Y`. -/
theorem isForwardDetermined_iff_forall_condMutualInfoENN_eq_zero {X : Type u} {Ω' : Type v}
    [Fintype X] [MeasurableSpace Ω'] [Countable Ω'] [MeasurableSingletonClass Ω']
    {P B : Ω' → X → ℝ} {law : Measure Ω'} [IsProbabilityMeasure law]
    (hZ : ∀ ω : Ω', 0 < ∑ y : X, P ω y * B ω y) (hpos : ∀ ω : Ω', 0 < law {ω}) :
    IsForwardDetermined P B ↔
      ∀ (δ : Type u) [MeasurableSpace δ] (Y : Ω' → δ), Measurable Y →
        condMutualInfoENN Y (effectiveBoundary P B) P law = 0 :=
  ⟨fun hdet _ _ _ hY ↦ condMutualInfoENN_eq_zero_of_isForwardDetermined
      (measurable_of_countable P) hY hdet,
    isForwardDetermined_of_forall_condMutualInfoENN_eq_zero hZ hpos⟩

private lemma uniformBoolProd_singleton (p : Bool × Bool) :
    (InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) {p} =
      (4 : ℝ≥0∞)⁻¹ := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    InformationTheory.uniformBoolMeasure_singleton,
    InformationTheory.uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma condMutualInfoENN_constP_eq {α : Type*} [MeasurableSpace α]
    {U : (Bool × Bool) → α} {V : (Bool × Bool) → TotalEffectiveBoundary (Fin 2)}
    (p₀ : Fin 2 → ℝ) :
    condMutualInfoENN U V (fun _ ↦ p₀)
        (InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) =
      InformationTheory.mutualInfoRV U V
        (InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) := by
  let law := InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
  have hP0 : (fun _ : Bool × Bool ↦ p₀) ⁻¹' {p₀} = Set.univ := by ext ω; simp
  have hfiber : fiberCondMeasure law (fun _ : Bool × Bool ↦ p₀) p₀ = law := by
    rw [fiberCondMeasure_def, hP0, measure_univ, inv_one, one_smul, Measure.restrict_univ]
  rw [condMutualInfoENN_def, tsum_eq_single p₀]
  · rw [hP0, measure_univ, one_mul, hfiber]
  · intro p hp
    have hpre : (fun _ : Bool × Bool ↦ p₀) ⁻¹' {p} = ∅ := by
      ext ω
      simp [hp.symm]
    simp [hpre]

private lemma measurable_totalDBCI_threshold :
    Measurable (fun q : TotalEffectiveBoundary (Fin 2) ↦
      if totalDBCI q 0 < 1 / 2 then true else false) :=
  Measurable.ite
    (measurableSet_Iio.preimage ((measurable_pi_apply (0 : Fin 2)).comp measurable_totalDBCI))
    measurable_const measurable_const

/-- **Non-forward-determined relevance separation**: a single non-forward-determined family on
`Bool × Bool` with strictly positive point masses and two non-constant measurable targets `Y₁, Y₂`,
such that `I(Y₁; \bar{B} \mid P) > 0` while `I(Y₂; \bar{B} \mid P) = 0`. -/
theorem exists_non_forwardDetermined_relevance_separation :
    ∃ (P B : (Bool × Bool) → Fin 2 → ℝ) (Y₁ Y₂ : (Bool × Bool) → Bool)
      (law : Measure (Bool × Bool)),
      IsProbabilityMeasure law ∧ (∀ ω, 0 < law {ω}) ∧
        (∀ ω, IsProbDist (P ω)) ∧ (∀ ω x, 0 < B ω x) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        ¬ IsForwardDetermined P B ∧
        Measurable Y₁ ∧ Measurable Y₂ ∧
        (∃ ω₁ ω₂, Y₁ ω₁ ≠ Y₁ ω₂) ∧ (∃ ω₁ ω₂, Y₂ ω₁ ≠ Y₂ ω₂) ∧
        0 < condMutualInfoENN Y₁ (effectiveBoundary P B) P law ∧
        condMutualInfoENN Y₂ (effectiveBoundary P B) P law = 0 := by
  let p₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : (Bool × Bool) → Fin 2 → ℝ := fun _ ↦ p₀
  let B : (Bool × Bool) → Fin 2 → ℝ := fun ω ↦ if ω.1 then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
  let law : Measure (Bool × Bool) :=
    InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
  have hp₀_prob : IsProbDist p₀ := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [p₀], by norm_num [p₀]⟩
  have hB_pos : ∀ ω x, 0 < B ω x := fun ω x ↦ by
    cases h1 : ω.1 <;> fin_cases x <;> norm_num [B, h1]
  have hZ : ∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]
    cases h1 : ω.1 <;> norm_num [P, B, p₀, h1]
  have hnot : ¬ IsForwardDetermined P B := fun hdet ↦ by
    obtain ⟨c, hc, hprop⟩ := hdet (false, false) (true, false) rfl
    have h0 := hprop 0 (by norm_num [P, p₀])
    have h1 := hprop 1 (by norm_num [P, p₀])
    simp only [B, ↓reduceIte, Bool.false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  let ψ : TotalEffectiveBoundary (Fin 2) → Bool := fun q ↦
    if totalDBCI q 0 < 1 / 2 then true else false
  have hψ : Measurable ψ := measurable_totalDBCI_threshold
  have hψ_eq : ψ ∘ effectiveBoundary P B = Prod.fst := by
    funext ω
    simp only [Function.comp_apply, ψ, totalDBCI_effectiveBoundary]
    cases h1 : ω.1 <;>
      norm_num [P, B, p₀, h1, dbciOperator_apply, Fin.sum_univ_two]
  have hpos_cmi : 0 < condMutualInfoENN Prod.fst (effectiveBoundary P B) P law := by
    rw [condMutualInfoENN_constP_eq p₀]
    have hdiag : (law.map fun ω ↦ (ω.1, ω.1)) = InformationTheory.diagonalBoolMeasure := by
      have hmap_fst : law.map Prod.fst = InformationTheory.uniformBoolMeasure := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [show (fun ω : Bool × Bool ↦ (ω.1, ω.1)) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst from rfl,
        ← Measure.map_map (by fun_prop) measurable_fst, hmap_fst,
        InformationTheory.diagonalBoolMeasure_def]
    have hmi_diag : InformationTheory.mutualInfoRV Prod.fst (fun ω ↦ ω.1) law =
        ENNReal.ofReal (Real.log 2) := by
      rw [InformationTheory.mutualInfoRV_def, hdiag,
        InformationTheory.mutualInfo_diagonalBoolMeasure]
    have hlog2 : 0 < ENNReal.ofReal (Real.log 2) :=
      ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
    refine hlog2.trans_le ?_
    rw [← hmi_diag, show (fun ω : Bool × Bool ↦ ω.1) = ψ ∘ effectiveBoundary P B from hψ_eq.symm]
    exact InformationTheory.mutualInfoRV_comp_le measurable_fst.aemeasurable
      (measurable_of_countable _).aemeasurable measurable_id hψ
  have hzero_cmi : condMutualInfoENN Prod.snd (effectiveBoundary P B) P law = 0 := by
    rw [condMutualInfoENN_constP_eq p₀,
      InformationTheory.mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
        (measurable_of_countable _).aemeasurable]
    let k : Bool → TotalEffectiveBoundary (Fin 2) :=
      fun b ↦ ⟨p₀, effectiveOfWeight p₀ (if b then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3])⟩
    have hind : (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[law] (Prod.fst : Bool × Bool → Bool) :=
      (ProbabilityTheory.indepFun_prod (μ := InformationTheory.uniformBoolMeasure)
        (ν := InformationTheory.uniformBoolMeasure) measurable_id measurable_id).symm
    have hBbar_eq : effectiveBoundary P B = k ∘ Prod.fst := rfl
    rw [hBbar_eq]
    simpa only [Function.id_comp] using
      hind.comp measurable_id (measurable_of_countable k)
  refine ⟨P, B, Prod.fst, Prod.snd, law, inferInstance, fun p ↦ ?_, fun _ ↦ hp₀_prob, hB_pos,
    hZ, hnot, measurable_fst, measurable_snd, ⟨(false, false), (true, false), by decide⟩,
    ⟨(false, false), (false, true), by decide⟩, hpos_cmi, hzero_cmi⟩
  rw [uniformBoolProd_singleton]
  norm_num

/-- **Single-target zero CMI separation**: vanishing of `condMutualInfoENN Y (effectiveBoundary P B)
P law` for a fixed target `Y` does not imply `IsForwardDetermined P B`, even when `law` assigns
strictly positive probability to every case and `Y` is non-constant. -/
theorem exists_single_target_zero_cmi_not_forwardDetermined :
    ∃ (P B : (Bool × Bool) → Fin 2 → ℝ) (Y : (Bool × Bool) → Bool)
      (law : Measure (Bool × Bool)),
      IsProbabilityMeasure law ∧ (∀ ω, 0 < law {ω}) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        Measurable Y ∧ (∃ ω₁ ω₂, Y ω₁ ≠ Y ω₂) ∧
        condMutualInfoENN Y (effectiveBoundary P B) P law = 0 ∧
        ¬ IsForwardDetermined P B := by
  obtain ⟨P, B, _, Y₂, law, hprob, hpos, _, _, hZ, hnot, _, hY₂, _, hY₂_nc, _, hzero⟩ :=
    exists_non_forwardDetermined_relevance_separation
  exact ⟨P, B, Y₂, law, hprob, hpos, hZ, hY₂, hY₂_nc, hzero, hnot⟩

/-- **Null-outlier separation**: when `law` assigns probability zero to an outlier case,
`condMutualInfoENN Y (effectiveBoundary P B) P law = 0` can hold for *every* measurable target `Y`
even though `¬ IsForwardDetermined P B`. -/
theorem exists_null_outlier_universal_zero_cmi_not_forwardDetermined :
    ∃ (P B : Bool → Fin 2 → ℝ) (law : Measure Bool),
      IsProbabilityMeasure law ∧ (∀ ω, IsProbDist (P ω)) ∧ (∀ ω x, 0 < B ω x) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        (∀ (δ : Type) [MeasurableSpace δ] (Y : Bool → δ), Measurable Y →
          condMutualInfoENN Y (effectiveBoundary P B) P law = 0) ∧
        ¬ IsForwardDetermined P B := by
  let p₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : Bool → Fin 2 → ℝ := fun _ ↦ p₀
  let B : Bool → Fin 2 → ℝ := fun ω ↦ if ω then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
  let law : Measure Bool := Measure.dirac false
  have hp₀ : IsProbDist p₀ := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [p₀], by norm_num [p₀]⟩
  have hB_pos : ∀ ω x, 0 < B ω x := fun ω x ↦ by
    cases ω <;> fin_cases x <;> norm_num [B]
  have hZ : ∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]
    cases ω <;> norm_num [P, B, p₀]
  have hall : ∀ (δ : Type) [MeasurableSpace δ] (Y : Bool → δ), Measurable Y →
      condMutualInfoENN Y (effectiveBoundary P B) P law = 0 := fun δ _ Y hY ↦ by
    rw [condMutualInfoENN_def]
    refine tsum_eq_zero_iff.mpr fun p ↦ ?_
    by_cases hp : p = p₀
    · subst hp
      have hpre : P ⁻¹' {p₀} = Set.univ := by ext ω; simp [P]
      have hprob : IsProbabilityMeasure (fiberCondMeasure law P p₀) :=
        isProbabilityMeasure_fiberCondMeasure law P (by simp [law, hpre])
      have hae : effectiveBoundary P B =ᵐ[fiberCondMeasure law P p₀]
          fun _ ↦ effectiveBoundary P B false := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {ω : Bool | ¬effectiveBoundary P B ω = effectiveBoundary P B false} ⊆
            {true} := by
          intro ω hne
          cases ω with
          | false => exact absurd rfl hne
          | true => simp
        refine measure_mono_null hsub ?_
        simp [fiberCondMeasure_def, law, hpre]
      have hmi : InformationTheory.mutualInfoRV Y (effectiveBoundary P B)
          (fiberCondMeasure law P p₀) = 0 :=
        mutualInfoRV_const_right_ae
          (hY.aemeasurable.mono_ac (fiberCondMeasure_absolutelyContinuous law P p₀))
          (effectiveBoundary P B false) hae
      simp [hmi]
    · have hpre : P ⁻¹' {p} = ∅ := by ext ω; simp [P, Ne.symm hp]
      simp [hpre]
  have hnot : ¬ IsForwardDetermined P B := fun hdet ↦ by
    obtain ⟨c, hc, hprop⟩ := hdet false true rfl
    have h0 := hprop 0 (by norm_num [P, p₀])
    have h1 := hprop 1 (by norm_num [P, p₀])
    simp only [B, Bool.false_eq_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  exact ⟨P, B, law, inferInstance, fun _ ↦ hp₀, hB_pos, hZ, hall, hnot⟩

/-- **PID pure-synergy witness (Remark `\label{rem:pid}`)**: under a full-support law on
`Bool × Bool`, an XOR target `Y` can be marginally independent of both `P` (`I(Y; P) = 0`) and the
unconditioned backward boundary `B` (`I(Y; B) = 0`) while carrying strictly positive conditional
mutual information `I(Y; \bar{B} \mid P) > 0` (`I(Y; D \mid P) > 0`). -/
theorem exists_xor_synergy_marginal_indep_pos_cmi :
    ∃ (P B : (Bool × Bool) → Fin 2 → ℝ) (Y : (Bool × Bool) → Bool)
      (law : Measure (Bool × Bool)),
      IsProbabilityMeasure law ∧ (∀ ω, 0 < law {ω}) ∧
        (∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y) ∧
        InformationTheory.mutualInfoRV Y P law = 0 ∧
        InformationTheory.mutualInfoRV Y B law = 0 ∧
        0 < condMutualInfoENN Y (effectiveBoundary P B) P law ∧
        ¬ IsForwardDetermined P B := by
  let P : (Bool × Bool) → Fin 2 → ℝ := fun ω ↦ if ω.1 then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
  let B : (Bool × Bool) → Fin 2 → ℝ := fun ω ↦ if ω.2 then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
  let Y : (Bool × Bool) → Bool := fun ω ↦ xor ω.1 ω.2
  let law : Measure (Bool × Bool) :=
    InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
  have hZ : ∀ ω, 0 < ∑ y : Fin 2, P ω y * B ω y := fun ω ↦ by
    rw [Fin.sum_univ_two]
    cases h1 : ω.1 <;> cases h2 : ω.2 <;> norm_num [P, B, h1, h2]
  let xorPerm : (Bool × Bool) ≃ᵐ (Bool × Bool) :=
    { toFun := fun ω ↦ (ω.1, xor ω.1 ω.2)
      invFun := fun ω ↦ (ω.1, xor ω.1 ω.2)
      left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hlaw_xor : law.map xorPerm = law := by
    refine Measure.ext_of_singleton fun p ↦ ?_
    rw [MeasurableEquiv.map_apply, show xorPerm ⁻¹' {p} = {xorPerm.symm p} by
      ext ω; simp [← xorPerm.eq_symm_apply], uniformBoolProd_singleton, uniformBoolProd_singleton]
  have hlaw_swap : law.map Prod.swap = law := by
    refine Measure.ext_of_singleton fun p ↦ ?_
    rw [Measure.map_apply measurable_swap (measurableSet_singleton p),
      show Prod.swap ⁻¹' {p} = {p.swap} by ext ω; simp [Prod.swap_eq_iff_eq_swap],
      uniformBoolProd_singleton, uniformBoolProd_singleton]
  have hmapY : law.map Y = InformationTheory.uniformBoolMeasure := by
    have hcomp : Y = Prod.snd ∘ xorPerm := rfl
    rw [hcomp, ← Measure.map_map measurable_snd xorPerm.measurable, hlaw_xor,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hind_fst : Y ⟂ᵢ[law] (Prod.fst : Bool × Bool → Bool) := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_of_countable _).aemeasurable measurable_fst.aemeasurable]
    have hmapFst : law.map (Prod.fst : Bool × Bool → Bool) =
        InformationTheory.uniformBoolMeasure := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hpair : law.map (fun ω ↦ (Y ω, ω.1)) = law := by
      rw [show (fun ω : Bool × Bool ↦ (Y ω, ω.1)) = Prod.swap ∘ xorPerm from rfl,
        ← Measure.map_map measurable_swap xorPerm.measurable, hlaw_xor, hlaw_swap]
    rw [hpair, hmapY, hmapFst]
  have hind_snd : Y ⟂ᵢ[law] (Prod.snd : Bool × Bool → Bool) := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_of_countable _).aemeasurable measurable_snd.aemeasurable]
    have hmapSnd : law.map (Prod.snd : Bool × Bool → Bool) =
        InformationTheory.uniformBoolMeasure := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hpair : law.map (fun ω ↦ (Y ω, ω.2)) = law := by
      let xorSwap : (Bool × Bool) ≃ᵐ (Bool × Bool) :=
        { toFun := fun ω ↦ (xor ω.1 ω.2, ω.2)
          invFun := fun ω ↦ (xor ω.1 ω.2, ω.2)
          left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
          right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
          measurable_toFun := measurable_of_countable _
          measurable_invFun := measurable_of_countable _ }
      have hpre : (fun ω ↦ (Y ω, ω.2)) = (xorSwap : (Bool × Bool) → (Bool × Bool)) := rfl
      rw [hpre]
      refine Measure.ext_of_singleton fun p ↦ ?_
      rw [MeasurableEquiv.map_apply, show xorSwap ⁻¹' {p} = {xorSwap.symm p} by
        ext ω; simp [← xorSwap.eq_symm_apply], uniformBoolProd_singleton, uniformBoolProd_singleton]
    rw [hpair, hmapY, hmapSnd]
  have hmi_P : InformationTheory.mutualInfoRV Y P law = 0 := by
    rw [InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable]
    let fP : Bool → Fin 2 → ℝ := fun b ↦ if b then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
    change Y ⟂ᵢ[law] (fP ∘ Prod.fst)
    simpa only [Function.id_comp] using hind_fst.comp measurable_id (measurable_of_countable fP)
  have hmi_B : InformationTheory.mutualInfoRV Y B law = 0 := by
    rw [InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable]
    let fB : Bool → Fin 2 → ℝ := fun b ↦ if b then ![1 / 3, 2 / 3] else ![2 / 3, 1 / 3]
    change Y ⟂ᵢ[law] (fB ∘ Prod.snd)
    simpa only [Function.id_comp] using hind_snd.comp measurable_id (measurable_of_countable fB)
  have hpos_cmi : 0 < condMutualInfoENN Y (effectiveBoundary P B) P law := by
    let pT : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    have hpreT : P ⁻¹' {pT} = {ω : Bool × Bool | ω.1 = true} := by
      ext ⟨a, b⟩
      cases a
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, P, pT, Bool.false_eq_true, ↓reduceIte,
          Set.mem_ofPred_eq, iff_false]
        intro h
        have h0 := congr_fun h 0
        norm_num at h0
      · simp [P, pT]
    have hlawT : law (P ⁻¹' {pT}) = (2 : ℝ≥0∞)⁻¹ := by
      rw [hpreT, show {ω : Bool × Bool | ω.1 = true} = ({true} : Set Bool) ×ˢ Set.univ by
        ext ⟨a, b⟩; simp, Measure.prod_prod, InformationTheory.uniformBoolMeasure_singleton,
        measure_univ, mul_one]
    let μT := fiberCondMeasure law P pT
    have hprobT : IsProbabilityMeasure μT :=
      isProbabilityMeasure_fiberCondMeasure law P (by rw [hlawT]; simp)
    have hμT_map : μT.map (fun ω ↦ (Y ω, !ω.2)) = InformationTheory.diagonalBoolMeasure := by
      refine Measure.ext_of_singleton fun q ↦ ?_
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton q)]
      have hsub : (fun ω : Bool × Bool ↦ (Y ω, !ω.2)) ⁻¹' {q} ∩ (P ⁻¹' {pT}) =
          if q.1 = q.2 then {(true, !q.2)} else ∅ := by
        ext ⟨a, b⟩
        rcases q with ⟨q1, q2⟩
        rw [hpreT]
        cases a <;> cases b <;> cases q1 <;> cases q2 <;> simp [Y]
      have hmeas_pre : MeasurableSet ((fun ω : Bool × Bool ↦ (Y ω, !ω.2)) ⁻¹' {q}) :=
        measurable_of_countable _ (measurableSet_singleton q)
      rw [show μT ((fun ω ↦ (Y ω, !ω.2)) ⁻¹' {q}) =
          (law (P ⁻¹' {pT}))⁻¹ * law ((fun ω ↦ (Y ω, !ω.2)) ⁻¹' {q} ∩ (P ⁻¹' {pT})) by
        simp [μT, fiberCondMeasure_def, Measure.restrict_apply hmeas_pre]]
      rw [hlawT, hsub, InformationTheory.diagonalBoolMeasure_singleton]
      have hmul4 : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
          ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      have hlaw_tt : law {(true, true)} = (4 : ℝ≥0∞)⁻¹ := uniformBoolProd_singleton _
      have hlaw_tf : law {(true, false)} = (4 : ℝ≥0∞)⁻¹ := uniformBoolProd_singleton _
      rcases q with ⟨q1, q2⟩
      cases q1 <;> cases q2
      · simp [inv_inv, hlaw_tt, hmul4]
      · simp
      · simp
      · simp [inv_inv, hlaw_tf, hmul4]
    let ψ : TotalEffectiveBoundary (Fin 2) → Bool := fun q ↦
      if totalDBCI q 0 < 1 / 2 then false else true
    have hψ : Measurable ψ :=
      Measurable.ite
        (measurableSet_Iio.preimage ((measurable_pi_apply (0 : Fin 2)).comp measurable_totalDBCI))
        measurable_const measurable_const
    have hψ_ae : (ψ ∘ effectiveBoundary P B) =ᵐ[μT] fun ω ↦ !ω.2 := by
      have hae : P =ᵐ[μT] fun _ ↦ pT :=
        ae_fiberCondMeasure_eq law (measurable_of_countable _ (measurableSet_singleton pT))
      refine Filter.Eventually.mono hae fun ⟨a, b⟩ ha ↦ ?_
      have ha_true : a = true := by
        cases a
        · simp only [P, pT, Bool.false_eq_true, ↓reduceIte] at ha
          have h0 := congr_fun ha 0
          norm_num at h0
        · rfl
      subst ha_true
      simp only [Function.comp_apply, ψ, totalDBCI_effectiveBoundary]
      cases b <;>
        norm_num [P, B, dbciOperator_apply, Fin.sum_univ_two]
    have hmi_diag : InformationTheory.mutualInfoRV Y (fun ω ↦ !ω.2) μT =
        ENNReal.ofReal (Real.log 2) := by
      rw [InformationTheory.mutualInfoRV_def, hμT_map,
        InformationTheory.mutualInfo_diagonalBoolMeasure]
    have hmiT_pos : 0 < law (P ⁻¹' {pT}) *
        InformationTheory.mutualInfoRV Y (effectiveBoundary P B) μT := by
      have hterm_pos : 0 < InformationTheory.mutualInfoRV Y (effectiveBoundary P B) μT := by
        have hlog2 : 0 < ENNReal.ofReal (Real.log 2) :=
          ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
        refine hlog2.trans_le ?_
        rw [← hmi_diag, ← mutualInfoRV_congr_right hψ_ae]
        simpa only [Function.id_comp] using
          InformationTheory.mutualInfoRV_comp_le (measurable_of_countable _).aemeasurable
            (measurable_of_countable _).aemeasurable measurable_id hψ
      rw [hlawT]
      exact ENNReal.mul_pos (by simp) hterm_pos.ne'
    rw [condMutualInfoENN_def]
    exact lt_of_lt_of_le hmiT_pos (le_tsum
      (fun w ↦ law (P ⁻¹' {w}) * InformationTheory.mutualInfoRV Y (effectiveBoundary P B)
        (fiberCondMeasure law P w)) pT)
  have hnot : ¬ IsForwardDetermined P B := fun hdet ↦ by
    obtain ⟨c, hc, hprop⟩ := hdet (true, false) (true, true) rfl
    have h0 := hprop 0 (by norm_num [P])
    have h1 := hprop 1 (by norm_num [P])
    simp only [B, ↓reduceIte, Bool.false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  refine ⟨P, B, Y, law, inferInstance, fun p ↦ ?_, hZ, hmi_P, hmi_B, hpos_cmi, hnot⟩
  rw [uniformBoolProd_singleton]
  norm_num

/-- **Finite-alphabet bridge to `InformationTheory.condMutualInfoRVReal`**: on an arbitrary
measurable probability space `(Ω, law)` where `P`, `D = dbciOperator (P ω) (B ω)`, and
`effectiveBoundary P B` factor through finite measurable indexings `idxP`, `idxD`, `idxB` (with
injective decoding on `idxD` and `idxB`), `I_ℝ(Y; idxD | idxP) = I_ℝ(Y; idxB | idxP)`. -/
theorem condMutualInfoRVReal_dbci_eq_effective {X ιP ιD ιB ιY : Type*} [Fintype X]
    [Fintype ιP] [MeasurableSpace ιP] [MeasurableSingletonClass ιP]
    [Fintype ιD] [MeasurableSpace ιD] [MeasurableSingletonClass ιD]
    [Fintype ιB] [MeasurableSpace ιB] [MeasurableSingletonClass ιB]
    [Fintype ιY] [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {P B : Ω → X → ℝ} {Y : Ω → ιY} {law : Measure Ω} [IsProbabilityMeasure law]
    {idxP : Ω → ιP} {idxD : Ω → ιD} {idxB : Ω → ιB}
    {φP : ιP → (X → ℝ)} {φD : ιD → (X → ℝ)} {φB : ιB → TotalEffectiveBoundary X}
    (hidxP : Measurable idxP) (hidxD : Measurable idxD) (hidxB : Measurable idxB)
    (hY : Measurable Y)
    (hφD : Function.Injective φD) (hφB : Function.Injective φB)
    (hP_eq : ∀ ω : Ω, P ω = φP (idxP ω))
    (hD_eq : ∀ ω : Ω, dbciOperator (P ω) (B ω) = φD (idxD ω))
    (hB_eq : ∀ ω : Ω, effectiveBoundary P B ω = φB (idxB ω))
    (hZ : ∀ ω : Ω, 0 < ∑ y : X, P ω y * B ω y) :
    InformationTheory.condMutualInfoRVReal Y idxD idxP law =
      InformationTheory.condMutualInfoRVReal Y idxB idxP law := by
  classical
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : law Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  let toB : ιD × ιP → ιB := fun dp ↦
    if h : ∃ ω : Ω, (idxD ω, idxP ω) = dp then idxB h.choose else idxB ω₀
  let toD : ιB × ιP → ιD := fun bp ↦
    if h : ∃ ω : Ω, (idxB ω, idxP ω) = bp then idxD h.choose else idxD ω₀
  have htoB : ∀ ω : Ω, (toB (idxD ω, idxP ω), idxP ω) = (idxB ω, idxP ω) := fun ω ↦ by
    have hex : ∃ ω' : Ω, (idxD ω', idxP ω') = (idxD ω, idxP ω) := ⟨ω, rfl⟩
    dsimp only [toB]
    rw [dite_eq_left hex]
    congr 1
    have hspec := hex.choose_spec
    have hd : idxD hex.choose = idxD ω := congrArg Prod.fst hspec
    have hp : idxP hex.choose = idxP ω := congrArg Prod.snd hspec
    have hP_c : P hex.choose = P ω := by rw [hP_eq, hp, ← hP_eq]
    have hD_c : dbciOperator (P hex.choose) (B hex.choose) = dbciOperator (P ω) (B ω) := by
      rw [hD_eq, hd, ← hD_eq]
    have hBbar_c := effectiveBoundary_eq_of_dbciOperator_eq hP_c hD_c (hZ hex.choose) (hZ ω)
    exact hφB (by rw [← hB_eq, hBbar_c, hB_eq])
  have htoD : ∀ ω : Ω, (toD (idxB ω, idxP ω), idxP ω) = (idxD ω, idxP ω) := fun ω ↦ by
    have hex : ∃ ω' : Ω, (idxB ω', idxP ω') = (idxB ω, idxP ω) := ⟨ω, rfl⟩
    dsimp only [toD]
    rw [dite_eq_left hex]
    congr 1
    have hb : idxB hex.choose = idxB ω := congrArg Prod.fst hex.choose_spec
    have hBbar_c : effectiveBoundary P B hex.choose = effectiveBoundary P B ω := by
      rw [hB_eq, hb, ← hB_eq]
    have hD_c : dbciOperator (P hex.choose) (B hex.choose) = dbciOperator (P ω) (B ω) := by
      rw [← totalDBCI_effectiveBoundary, ← totalDBCI_effectiveBoundary, hBbar_c]
    exact hφD (by rw [← hD_eq, hD_c, hD_eq])
  have hle1 : InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxD ω, idxP ω)) law ≤
      InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxB ω, idxP ω)) law := by
    rw [show (fun ω ↦ (idxB ω, idxP ω)) = (fun dp : ιD × ιP ↦ (toB dp, dp.2)) ∘
        fun ω ↦ (idxD ω, idxP ω) from (funext htoB).symm]
    exact InformationTheory.condEntropyRVReal_le_comp_right hY.aemeasurable
      (hidxD.aemeasurable.prodMk hidxP.aemeasurable) .of_discrete
  have hle2 : InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxB ω, idxP ω)) law ≤
      InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxD ω, idxP ω)) law := by
    rw [show (fun ω ↦ (idxD ω, idxP ω)) = (fun bp : ιB × ιP ↦ (toD bp, bp.2)) ∘
        fun ω ↦ (idxB ω, idxP ω) from (funext htoD).symm]
    exact InformationTheory.condEntropyRVReal_le_comp_right hY.aemeasurable
      (hidxB.aemeasurable.prodMk hidxP.aemeasurable) .of_discrete
  rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub
      hY.aemeasurable hidxD.aemeasurable hidxP.aemeasurable,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub
      hY.aemeasurable hidxB.aemeasurable hidxP.aemeasurable,
    le_antisymm hle1 hle2]

/-- Under `IsForwardDetermined P B`, finite-alphabet conditional mutual information
`InformationTheory.condMutualInfoRVReal Y idxB idxP law` vanishes. -/
theorem condMutualInfoRVReal_eq_zero_of_isForwardDetermined {X ιP ιB ιY : Type*}
    [Fintype ιP] [MeasurableSpace ιP] [MeasurableSingletonClass ιP]
    [Fintype ιB] [MeasurableSpace ιB] [MeasurableSingletonClass ιB]
    [Fintype ιY] [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {P B : Ω → X → ℝ} {Y : Ω → ιY} {law : Measure Ω} [IsProbabilityMeasure law]
    {idxP : Ω → ιP} {idxB : Ω → ιB}
    {φP : ιP → (X → ℝ)} {φB : ιB → TotalEffectiveBoundary X}
    (hidxP : Measurable idxP) (hidxB : Measurable idxB) (hY : Measurable Y)
    (hφB : Function.Injective φB)
    (hP_eq : ∀ ω : Ω, P ω = φP (idxP ω))
    (hB_eq : ∀ ω : Ω, effectiveBoundary P B ω = φB (idxB ω))
    (hdet : IsForwardDetermined P B) :
    InformationTheory.condMutualInfoRVReal Y idxB idxP law = 0 := by
  classical
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : law Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  let toB : ιP → ιB := fun p ↦ if h : ∃ ω : Ω, idxP ω = p then idxB h.choose else idxB ω₀
  have htoB : ∀ ω : Ω, (idxB ω, idxP ω) = (toB (idxP ω), idxP ω) := fun ω ↦ by
    have hex : ∃ ω' : Ω, idxP ω' = idxP ω := ⟨ω, rfl⟩
    dsimp only [toB]
    rw [dite_eq_left hex]
    congr 1
    have hP_c : P ω = P hex.choose := by rw [hP_eq ω, hP_eq hex.choose, hex.choose_spec]
    have hBbar_c : effectiveBoundary P B ω = effectiveBoundary P B hex.choose :=
      (isForwardDetermined_iff_effectiveBoundary_eq P B).mp hdet ω hex.choose hP_c
    exact hφB (by rw [← hB_eq, hBbar_c, hB_eq])
  have hle1 : InformationTheory.condEntropyRVReal Y idxP law ≤
      InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxB ω, idxP ω)) law := by
    rw [show (fun ω ↦ (idxB ω, idxP ω)) = (fun p : ιP ↦ (toB p, p)) ∘ idxP from funext htoB]
    exact InformationTheory.condEntropyRVReal_le_comp_right hY.aemeasurable hidxP.aemeasurable
      .of_discrete
  have hle2 : InformationTheory.condEntropyRVReal Y (fun ω ↦ (idxB ω, idxP ω)) law ≤
      InformationTheory.condEntropyRVReal Y idxP law :=
    InformationTheory.condEntropyRVReal_prod_right_le hY.aemeasurable hidxB.aemeasurable
      hidxP.aemeasurable
  rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub
      hY.aemeasurable hidxB.aemeasurable hidxP.aemeasurable,
    le_antisymm hle1 hle2, sub_self]

end FiberConditionalMutualInfo

end Papers.arxiv_2609_27120

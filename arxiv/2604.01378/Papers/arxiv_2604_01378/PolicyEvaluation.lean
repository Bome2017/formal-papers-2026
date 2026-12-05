module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu and Xian Yu, "Residuals-based Offline Reinforcement Learning", arXiv:2604.01378 (v1),
https://arxiv.org/abs/2604.01378. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2604.01378/README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Papers.arxiv_2604_01378.BellmanOperators

import Mathlib.Probability.Kernel.Basic

/-!
# Policy Evaluation and Greedy Policy Suboptimality

This module formalizes stationary deterministic Markov policy evaluation and the greedy-policy
suboptimality bound from Section 2.1 (`sec:pre`) of Qing Zhu and Xian Yu, "Residuals-based Offline
Reinforcement Learning" (`arXiv:2604.01378v1`):

1. **Bounded measurable state-value space**: `Papers.«arxiv-2604.01378».BoundedMeasurableState`,
   proved complete under the supremum norm via `Papers.«arxiv-2604.01378».isClosed_measurable_lp`.
2. **Policy Bellman evaluation operator and fixed point**:
   `Papers.«arxiv-2604.01378».policyValueOp`,
   `Papers.«arxiv-2604.01378».contractingWith_policyValueOp`,
   `Papers.«arxiv-2604.01378».policyValue`, `Papers.«arxiv-2604.01378».policyValue_eq`, and
   `Papers.«arxiv-2604.01378».policyQ`.
3. **Greedy policy suboptimality**: `Papers.«arxiv-2604.01378».trueV_le_policyValue`,
   `Papers.«arxiv-2604.01378».abs_policyValue_sub_trueV_le`, and
   `Papers.«arxiv-2604.01378».integral_policyValue_sub_integral_trueV_le`, bounding
   `∫ s, V^{π_Q}(s) ∂ρ - ∫ s, V^\star(s) ∂ρ ≤ (2 / (1 - γ)) * ‖Q - Q^\star‖` for any
   measurable `Q`-greedy policy `π_Q` and test state distribution `ρ`.

## Main declarations

* `Papers.«arxiv-2604.01378».BoundedMeasurableState`,
  `Papers.«arxiv-2604.01378».isClosed_measurable_lp`.
* `Papers.«arxiv-2604.01378».policyValueOp`,
  `Papers.«arxiv-2604.01378».contractingWith_policyValueOp`,
  `Papers.«arxiv-2604.01378».policyValue`, `Papers.«arxiv-2604.01378».policyValue_eq`,
  `Papers.«arxiv-2604.01378».policyQ`,
  `Papers.«arxiv-2604.01378».policyValue_eq_policyQ_apply_self`.
* `Papers.«arxiv-2604.01378».trueV_le_policyValue`,
  `Papers.«arxiv-2604.01378».abs_policyValue_sub_trueV_le`,
  `Papers.«arxiv-2604.01378».integral_policyValue_sub_integral_trueV_le`.

## Source correspondence

* `main.tex` (`arXiv:2604.01378v1`):
  * `\label{sec:pre}`: `Papers.«arxiv-2604.01378».policyValue`, `Papers.«arxiv-2604.01378».policyQ`,
    `Papers.«arxiv-2604.01378».trueV_le_policyValue`,
    `Papers.«arxiv-2604.01378».abs_policyValue_sub_trueV_le`,
    `Papers.«arxiv-2604.01378».integral_policyValue_sub_integral_trueV_le`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2604_01378

section PolicyEvaluation

/-- Bounded measurable real-valued state functions on `S`, modeled as the closed subspace of
measurable elements in `lp (fun _ : S ↦ ℝ) ∞`. -/
abbrev BoundedMeasurableState (S : Type*) [MeasurableSpace S] : Type _ :=
  {V : lp (fun _ : S ↦ ℝ) ∞ // Measurable (V : S → ℝ)}

scoped instance instNonemptyBoundedMeasurableState (S : Type*) [MeasurableSpace S] :
    Nonempty (BoundedMeasurableState S) :=
  ⟨⟨0, measurable_const⟩⟩

/-- The subspace of measurable functions in `lp (fun _ : S ↦ ℝ) ∞` is closed under the supremum
norm. -/
theorem isClosed_measurable_lp (S : Type*) [MeasurableSpace S] :
    IsClosed {V : lp (fun _ : S ↦ ℝ) ∞ | Measurable (V : S → ℝ)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u V hu hlim
  refine measurable_of_tendsto_metrizable hu (tendsto_pi_nhds.mpr fun s ↦ ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero (u n - V) s) ?_
  simpa only [← dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hlim

scoped instance instCompleteSpaceBoundedMeasurableState (S : Type*) [MeasurableSpace S] :
    CompleteSpace (BoundedMeasurableState S) :=
  (isClosed_measurable_lp S).isComplete.completeSpace_coe

section PolicyFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
  {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Policy Bellman evaluation operator `T^π` on `BoundedMeasurableState S`:
`(T^π V)(s) = c(s, π s) + γ * ∫ z, V(Π_S z) P(dz | s, π s)`. -/
noncomputable def policyValueOp (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) (V : BoundedMeasurableState S) :
    BoundedMeasurableState S := by
  refine ⟨⟨(fun s : S ↦
      c (s, π s) + γ * ∫ z, (V.1 : S → ℝ) (stateProj S hSne hScomp hSconv z) ∂(P (s, π s)) :
      PreLp (fun _ : S ↦ ℝ)),
    memℓp_infty ⟨‖c‖ + |γ| * ‖V.1‖, Set.forall_mem_range.mpr fun s ↦ ?_⟩⟩, ?_⟩
  · let Vext : E → ℝ := fun z ↦ (V.1 : S → ℝ) (stateProj S hSne hScomp hSconv z)
    have hVext_meas : Measurable Vext :=
      V.2.comp (continuous_stateProj S hSne hScomp hSconv).measurable
    have hVext_bdd : ∀ z : E, ‖Vext z‖ ≤ ‖V.1‖ := fun z ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero V.1 _
    have hint : Integrable Vext (P (s, π s)) :=
      Integrable.of_bound hVext_meas.aestronglyMeasurable ‖V.1‖ (ae_of_all _ hVext_bdd)
    have hbd : |∫ z, Vext z ∂(P (s, π s))| ≤ ‖V.1‖ := by
      refine abs_integral_le_integral_abs.trans ?_
      calc
        ∫ z, |Vext z| ∂(P (s, π s)) ≤ ∫ _, ‖V.1‖ ∂(P (s, π s)) :=
          integral_mono_ae hint.abs (integrable_const _) (ae_of_all _ fun z ↦ hVext_bdd z)
        _ = ‖V.1‖ := by simp
    calc
      ‖c (s, π s) + γ * ∫ z, Vext z ∂(P (s, π s))‖
          ≤ ‖c (s, π s)‖ + ‖γ * ∫ z, Vext z ∂(P (s, π s))‖ := norm_add_le _ _
      _ ≤ ‖c‖ + |γ| * ‖V.1‖ := by
          rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (c.norm_coe_le_norm (s, π s))
            (mul_le_mul_of_nonneg_left hbd (abs_nonneg γ))
  · let κ : ProbabilityTheory.Kernel (S × A) E :=
      ⟨P, Measure.measurable_of_measurable_coe P fun s hs ↦ hPmeas hs⟩
    let Vext : E → ℝ := fun z ↦ (V.1 : S → ℝ) (stateProj S hSne hScomp hSconv z)
    have hVext_smeas : StronglyMeasurable Vext :=
      (V.2.comp (continuous_stateProj S hSne hScomp hSconv).measurable).stronglyMeasurable
    have hint_meas : Measurable (fun s : S ↦ ∫ z, Vext z ∂(P (s, π s))) :=
      (StronglyMeasurable.integral_kernel (κ := κ) hVext_smeas).measurable.comp
        (measurable_id.prodMk hπ)
    have hc_meas : Measurable (fun s : S ↦ c (s, π s)) :=
      c.continuous.measurable.comp (measurable_id.prodMk hπ)
    exact hc_meas.add (measurable_const.mul hint_meas)

/-- Pointwise evaluation of `Papers.«arxiv-2604.01378».policyValueOp`. -/
@[simp, grind =]
theorem policyValueOp_apply (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) (V : BoundedMeasurableState S) (s : S) :
    (policyValueOp S hSne hScomp hSconv c γ P hPmeas π hπ V).1 s =
      c (s, π s) + γ * ∫ z, (V.1 : S → ℝ) (stateProj S hSne hScomp hSconv z) ∂(P (s, π s)) :=
  rfl

/-- For `0 ≤ γ < 1`, `Papers.«arxiv-2604.01378».policyValueOp` is a `γ`-contraction on
`BoundedMeasurableState S`. -/
theorem contractingWith_policyValueOp (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) :
    ContractingWith γ.toNNReal
      (policyValueOp S hSne hScomp hSconv c γ P hPmeas π hπ) := by
  refine ⟨Real.toNNReal_lt_one.mpr hγ1, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ0]
  refine lp.norm_le_of_forall_le (mul_nonneg hγ0 (norm_nonneg (V₁.1 - V₂.1))) fun s ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, policyValueOp_apply, policyValueOp_apply]
  have hint₁ : Integrable
      (fun z ↦ (V₁.1 : S → ℝ) (stateProj S hSne hScomp hSconv z)) (P (s, π s)) :=
    Integrable.of_bound
      (V₁.2.comp (continuous_stateProj S hSne hScomp hSconv).measurable).aestronglyMeasurable
      ‖V₁.1‖ (ae_of_all _ fun z ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero V₁.1 _)
  have hint₂ : Integrable
      (fun z ↦ (V₂.1 : S → ℝ) (stateProj S hSne hScomp hSconv z)) (P (s, π s)) :=
    Integrable.of_bound
      (V₂.2.comp (continuous_stateProj S hSne hScomp hSconv).measurable).aestronglyMeasurable
      ‖V₂.1‖ (ae_of_all _ fun z ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero V₂.1 _)
  have hint_eq := (integral_sub hint₁ hint₂).symm
  have hsub :
      (c (s, π s) +
        γ * ∫ z, (V₁.1 : S → ℝ) (stateProj S hSne hScomp hSconv z) ∂(P (s, π s))) -
      (c (s, π s) +
        γ * ∫ z, (V₂.1 : S → ℝ) (stateProj S hSne hScomp hSconv z) ∂(P (s, π s))) =
      γ * ∫ z, ((V₁.1 : S → ℝ) (stateProj S hSne hScomp hSconv z) -
        (V₂.1 : S → ℝ) (stateProj S hSne hScomp hSconv z)) ∂(P (s, π s)) := by
    rw [← hint_eq]
    ring
  rw [Real.norm_eq_abs, hsub, abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  refine abs_integral_le_integral_abs.trans ?_
  calc
    ∫ z, |(V₁.1 : S → ℝ) (stateProj S hSne hScomp hSconv z) -
        (V₂.1 : S → ℝ) (stateProj S hSne hScomp hSconv z)| ∂(P (s, π s))
        ≤ ∫ _, ‖V₁.1 - V₂.1‖ ∂(P (s, π s)) :=
          integral_mono_ae (hint₁.sub hint₂).abs (integrable_const _) (ae_of_all _ fun z ↦ by
            have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero (V₁.1 - V₂.1)
              (stateProj S hSne hScomp hSconv z)
            rwa [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hpt)
    _ = ‖V₁.1 - V₂.1‖ := by simp

/-- State value function `V^π : S → ℝ` of a stationary deterministic Markov policy `π : S → A`. -/
noncomputable def policyValue (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) : S → ℝ :=
  ((contractingWith_policyValueOp S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ).fixedPoint
    (policyValueOp S hSne hScomp hSconv c γ P hPmeas π hπ)).1

/-- Measurability of `Papers.«arxiv-2604.01378».policyValue`. -/
theorem measurable_policyValue (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) :
    Measurable (policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ) :=
  ((contractingWith_policyValueOp S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ).fixedPoint
    (policyValueOp S hSne hScomp hSconv c γ P hPmeas π hπ)).2

/-- Uniform boundedness of `Papers.«arxiv-2604.01378».policyValue`. -/
theorem bddAbove_abs_policyValue (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) :
    BddAbove (Set.range fun s : S ↦
      |policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ s|) :=
  memℓp_infty_iff.mp (lp.memℓp
    ((contractingWith_policyValueOp S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ).fixedPoint
      (policyValueOp S hSne hScomp hSconv c γ P hPmeas π hπ)).1)

/-- Bellman evaluation fixed-point equation for `Papers.«arxiv-2604.01378».policyValue`:
`V^π(s) = c(s, π s) + γ * ∫ z, V^π(Π_S z) P(dz | s, π s)`. -/
theorem policyValue_eq (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) (s : S) :
    policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ s =
      c (s, π s) + γ * ∫ z,
        policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ
          (stateProj S hSne hScomp hSconv z) ∂(P (s, π s)) := by
  have hfp := (contractingWith_policyValueOp
    S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ).fixedPoint_isFixedPt
  have hs := congrArg (fun V : BoundedMeasurableState S ↦ V.1 s) hfp
  exact hs.symm.trans (policyValueOp_apply S hSne hScomp hSconv c γ P hPmeas π hπ _ s)

/-- State-action value function `Q^π(s, a) = c(s, a) + γ * ∫ z, V^π(Π_S z) P(dz | s, a)` of a
stationary deterministic Markov policy `π : S → A` (`\label{sec:pre}`). -/
noncomputable def policyQ (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) (p : S × A) : ℝ :=
  c p + γ * ∫ z,
    policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ
      (stateProj S hSne hScomp hSconv z) ∂(P p)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».policyQ`. -/
theorem policyQ_def (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) (p : S × A) :
    policyQ S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ p =
      c p + γ * ∫ z,
        policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ
          (stateProj S hSne hScomp hSconv z) ∂(P p) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2604.01378».policyQ`. -/
@[simp, grind =]
theorem policyQ_apply (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) (s : S) (a : A) :
    policyQ S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ (s, a) =
      c (s, a) + γ * ∫ z,
        policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ
          (stateProj S hSne hScomp hSconv z) ∂(P (s, a)) := rfl

/-- Relation `V^π(s) = Q^π(s, π s)` between the state value function and state-action value
function of a stationary deterministic Markov policy `π`. -/
theorem policyValue_eq_policyQ_apply_self (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) (s : S) :
    policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ s =
      policyQ S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ (s, π s) :=
  policyValue_eq S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ s

end PolicyFixedPoint

section GreedySuboptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
  [MeasurableSpace A] [BorelSpace A]

/-- Embedding of `Papers.«arxiv-2604.01378».trueV` into `BoundedMeasurableState S`. -/
noncomputable def trueVBoundedMeasurable (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p))) :
    BoundedMeasurableState S :=
  ⟨⟨(fun s : S ↦ trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont s : PreLp (fun _ : S ↦ ℝ)),
    memℓp_infty ⟨‖trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖,
      Set.forall_mem_range.mpr fun s ↦
        (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont).norm_coe_le_norm s⟩⟩,
    (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont).continuous.measurable⟩

/-- Bellman optimality of `V^\star`: for any measurable stationary deterministic policy `π : S → A`,
`V^\star(s) ≤ V^π(s)` at every state `s ∈ S` (`\label{sec:pre}`). -/
theorem trueV_le_policyValue (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (π : S → A) (hπ : Measurable π) (s : S) :
    trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont s ≤
      policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ s := by
  let hT := contractingWith_policyValueOp S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ
  let T := policyValueOp S hSne hScomp hSconv c γ P hPmeas π hπ
  let V0 := trueVBoundedMeasurable S hSne hScomp hSconv c hγ0 hγ1 P hPcont
  have hmono : ∀ V₁ V₂ : BoundedMeasurableState S, (∀ x, V₁.1 x ≤ V₂.1 x) →
      ∀ x, (T V₁).1 x ≤ (T V₂).1 x := by
    intro V₁ V₂ hle x
    rw [policyValueOp_apply, policyValueOp_apply]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hγ0) _
    have hint₁ : Integrable
        (fun z ↦ (V₁.1 : S → ℝ) (stateProj S hSne hScomp hSconv z)) (P (x, π x)) :=
      Integrable.of_bound
        (V₁.2.comp (continuous_stateProj S hSne hScomp hSconv).measurable).aestronglyMeasurable
        ‖V₁.1‖ (ae_of_all _ fun z ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero V₁.1 _)
    have hint₂ : Integrable
        (fun z ↦ (V₂.1 : S → ℝ) (stateProj S hSne hScomp hSconv z)) (P (x, π x)) :=
      Integrable.of_bound
        (V₂.2.comp (continuous_stateProj S hSne hScomp hSconv).measurable).aestronglyMeasurable
        ‖V₂.1‖ (ae_of_all _ fun z ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero V₂.1 _)
    exact integral_mono_ae hint₁ hint₂ (ae_of_all _ fun z ↦ hle _)
  have hsub_fp : ∀ x, V0.1 x ≤ (T V0).1 x := fun x ↦ by
    rw [policyValueOp_apply]
    have hfp := congrArg (fun f : (S × A) →ᵇ ℝ ↦ f (x, π x))
      (trueBellmanOp_trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont)
    have hle := actionInfValue_le (trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont) x (π x)
    rw [← hfp, trueBellmanOp_apply] at hle
    exact hle
  have hiter_le : ∀ k : ℕ, ∀ x : S, V0.1 x ≤ (T^[k] V0).1 x := fun k ↦ by
    induction k with
    | zero => intro x; exact le_rfl
    | succ k ih =>
      intro x
      exact (hsub_fp x).trans (Function.iterate_succ_apply' T k V0 ▸ hmono V0 (T^[k] V0) ih x)
  have htend : Tendsto (fun k ↦ (T^[k] V0).1 s) atTop
      (𝓝 (policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero ((T^[k] V0).1 - (hT.fixedPoint T).1) s)
      ?_
    simpa only [← dist_eq_norm, ← Subtype.dist_eq] using
      tendsto_iff_dist_tendsto_zero.mp (hT.tendsto_iterate_fixedPoint V0)
  exact ge_of_tendsto' htend fun k ↦ hiter_le k s

/-- Pointwise greedy policy suboptimality bound (`\label{sec:pre}`): for any bounded continuous
`Q : (S × A) →ᵇ ℝ` and measurable `Q`-greedy policy `π : S → A`,
`|V^π(s) - V^\star(s)| ≤ (2 / (1 - γ)) * ‖Q - Q^\star‖`. -/
theorem abs_policyValue_sub_trueV_le (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (Q : (S × A) →ᵇ ℝ) (π : S → A) (hπ : Measurable π)
    (hgreedy : ∀ s : S, Q (s, π s) = actionInfValue Q s) (s : S) :
    |policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ s -
      trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont s| ≤
      (2 / (1 - γ)) * ‖Q - trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖ := by
  let QStar := trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont
  let VStar := trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont
  let VPi :=
    (contractingWith_policyValueOp S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ).fixedPoint
      (policyValueOp S hSne hScomp hSconv c γ P hPmeas π hπ)
  let VStarBM := trueVBoundedMeasurable S hSne hScomp hSconv c hγ0 hγ1 P hPcont
  have hpoint : ∀ x : S, |VPi.1 x - VStar x| ≤ γ * ‖VPi.1 - VStarBM.1‖ + 2 * ‖Q - QStar‖ := by
    intro x
    have hge : VStar x ≤ VPi.1 x :=
      trueV_le_policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPcont hPmeas π hπ x
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    obtain ⟨aStar, haStar⟩ := exists_action_eq_actionInfValue QStar x
    have hQ_greedy_le : Q (x, π x) ≤ Q (x, aStar) := by
      rw [hgreedy x]
      exact actionInfValue_le Q x aStar
    have hQStar_diff : QStar (x, π x) - QStar (x, aStar) ≤ 2 * ‖Q - QStar‖ := by
      have h1 : QStar (x, π x) - Q (x, π x) ≤ ‖Q - QStar‖ := by
        have hb := (Q - QStar).norm_coe_le_norm (x, π x)
        rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hb
        exact (le_abs_self _).trans hb
      have h2 : Q (x, aStar) - QStar (x, aStar) ≤ ‖Q - QStar‖ := by
        have hb := (Q - QStar).norm_coe_le_norm (x, aStar)
        rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at hb
        exact (le_abs_self _).trans hb
      linarith
    have hQStar_pi : QStar (x, π x) =
        c (x, π x) + γ * ∫ z, extendValue S hSne hScomp hSconv VStar z ∂(P (x, π x)) := by
      have hfp := congrArg (fun f : (S × A) →ᵇ ℝ ↦ f (x, π x))
        (trueBellmanOp_trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont)
      exact hfp.symm.trans (trueBellmanOp_apply S hSne hScomp hSconv c γ P hPcont QStar x (π x))
    have hVPi_eq := policyValue_eq S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ x
    have hint₁ : Integrable
        (fun z ↦ (VPi.1 : S → ℝ) (stateProj S hSne hScomp hSconv z)) (P (x, π x)) :=
      Integrable.of_bound
        (VPi.2.comp (continuous_stateProj S hSne hScomp hSconv).measurable).aestronglyMeasurable
        ‖VPi.1‖ (ae_of_all _ fun z ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero VPi.1 _)
    have hint₂ : Integrable (extendValue S hSne hScomp hSconv VStar) (P (x, π x)) :=
      (extendValue S hSne hScomp hSconv VStar).integrable (P (x, π x))
    have hint_eq := (integral_sub hint₁ hint₂).symm
    have hint_diff :
        ∫ z, (VPi.1 : S → ℝ) (stateProj S hSne hScomp hSconv z) ∂(P (x, π x)) -
        ∫ z, extendValue S hSne hScomp hSconv VStar z ∂(P (x, π x)) ≤ ‖VPi.1 - VStarBM.1‖ := by
      rw [hint_eq]
      refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
      calc
        ∫ z, |(VPi.1 : S → ℝ) (stateProj S hSne hScomp hSconv z) -
            extendValue S hSne hScomp hSconv VStar z| ∂(P (x, π x))
            ≤ ∫ _, ‖VPi.1 - VStarBM.1‖ ∂(P (x, π x)) :=
              integral_mono_ae (hint₁.sub hint₂).abs (integrable_const _) (ae_of_all _ fun z ↦ by
                have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero (VPi.1 - VStarBM.1)
                  (stateProj S hSne hScomp hSconv z)
                rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hpt
                exact hpt)
        _ = ‖VPi.1 - VStarBM.1‖ := by simp
    have hsplit : VPi.1 x - VStar x =
        γ * (∫ z, (VPi.1 : S → ℝ) (stateProj S hSne hScomp hSconv z) ∂(P (x, π x)) -
          ∫ z, extendValue S hSne hScomp hSconv VStar z ∂(P (x, π x))) +
        (QStar (x, π x) - QStar (x, aStar)) := by
      have hVPi_fn : (VPi.1 : S → ℝ) =
          policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ := rfl
      have hVStar_def : VStar x = actionInfValue QStar x := rfl
      rw [hVPi_fn, hVPi_eq, hQStar_pi, hVStar_def, ← haStar]
      ring
    linarith [mul_le_mul_of_nonneg_left hint_diff hγ0]
  have hnorm_le : ‖VPi.1 - VStarBM.1‖ ≤
      (2 / (1 - γ)) * ‖Q - QStar‖ := by
    have hbdd : ‖VPi.1 - VStarBM.1‖ ≤ γ * ‖VPi.1 - VStarBM.1‖ + 2 * ‖Q - QStar‖ :=
      lp.norm_le_of_forall_le
        (add_nonneg (mul_nonneg hγ0 (norm_nonneg _)) (mul_nonneg zero_le_two (norm_nonneg _)))
        fun x ↦ by
          have hx := hpoint x
          rwa [← Real.norm_eq_abs] at hx
    have hden_pos : 0 < 1 - γ := sub_pos.mpr hγ1
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  have hpt_s := lp.norm_apply_le_norm ENNReal.top_ne_zero (VPi.1 - VStarBM.1) s
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hpt_s
  exact hpt_s.trans hnorm_le

/-- Offline RL test-distribution suboptimality bound (`\label{sec:pre}`): for any probability
distribution `ρ : Measure S`, bounded continuous `Q : (S × A) →ᵇ ℝ`, and measurable `Q`-greedy
policy `π : S → A`, `∫ s, V^π(s) ∂ρ - ∫ s, V^\star(s) ∂ρ ≤ (2 / (1 - γ)) * ‖Q - Q^\star‖`. -/
theorem integral_policyValue_sub_integral_trueV_le (c : (S × A) →ᵇ ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hPmeas : ∀ {B : Set E}, MeasurableSet B → Measurable (fun p : S × A ↦ P p B))
    (Q : (S × A) →ᵇ ℝ) (π : S → A) (hπ : Measurable π)
    (hgreedy : ∀ s : S, Q (s, π s) = actionInfValue Q s)
    (ρ : Measure S) [IsProbabilityMeasure ρ] :
    ∫ s, policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ s ∂ρ -
      ∫ s, trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont s ∂ρ ≤
      (2 / (1 - γ)) * ‖Q - trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖ := by
  obtain ⟨M, hM⟩ := bddAbove_abs_policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ
  have hint_pi : Integrable (policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ) ρ :=
    Integrable.of_bound
      (measurable_policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ).aestronglyMeasurable
      M (ae_of_all _ fun s ↦ hM ⟨s, rfl⟩)
  have hint_star : Integrable (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont) ρ :=
    (trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont).integrable ρ
  rw [← integral_sub hint_pi hint_star]
  calc
    ∫ s, (policyValue S hSne hScomp hSconv c hγ0 hγ1 P hPmeas π hπ s -
        trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont s) ∂ρ
        ≤ ∫ _, (2 / (1 - γ)) * ‖Q - trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖ ∂ρ :=
          integral_mono_ae (hint_pi.sub hint_star) (integrable_const _) (ae_of_all _ fun s ↦
            (le_abs_self _).trans
              (abs_policyValue_sub_trueV_le S hSne hScomp hSconv c hγ0 hγ1 P hPcont hPmeas
                Q π hπ hgreedy s))
    _ = (2 / (1 - γ)) * ‖Q - trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont‖ := by simp

end GreedySuboptimality

end PolicyEvaluation

end Papers.arxiv_2604_01378

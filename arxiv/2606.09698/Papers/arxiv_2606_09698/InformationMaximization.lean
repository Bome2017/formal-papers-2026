module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Optimal Feedback Communication
   with Information Maximization and Distortion Minimization", arXiv:2606.09698 (v1),
   https://arxiv.org/abs/2606.09698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09698.ChannelMarkovNonDegradation

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Optimal Feedback Communication for Information Maximization

This module formalizes the causal feedback communication architecture (Figure 1,
`\label{fig:feedback}`), the information maximization problem (`\eqref{eq:opt_I}`), the feedback
capacity upper bound $I(W; Y^n) \le n C$, and the sufficiency and necessity theorems
(Theorem 1, `\label{th:suff_info_max}`, and Theorem 2, `\label{th:nece_info_max}`, for both
unconstrained and input-constrained channel capacity `\eqref{eq:info_C_def}`) from Sections 2 and 3
of Aolin Xu, *Optimal Feedback Communication with Information Maximization and Distortion
Minimization*, `arXiv:2606.09698v1`.

## Main declarations

* `Papers.«arxiv-2606.09698».outputPrefix`, `Papers.«arxiv-2606.09698».outputTuple`,
  `Papers.«arxiv-2606.09698».prefixTake`, `Papers.«arxiv-2606.09698».prefixSnocEquiv`:
  causal prefix projections $Y^{t-1} = (Y_1, \ldots, Y_{t-1})$ and measurable tuple splitting.
* `Papers.«arxiv-2606.09698».EncoderSeq`, `Papers.«arxiv-2606.09698».IsMeasurableEncoderSeq`,
  `Papers.«arxiv-2606.09698».IsFeedbackProcess`,
  `Papers.«arxiv-2606.09698».IsDeterministicFeedbackProcess`,
  `Papers.«arxiv-2606.09698».feedbackMeasure`, `Papers.«arxiv-2606.09698».infoMaxEncoders`:
  causal feedback Bayesian network (Figure 1), recursive joint-law construction from
  $(P_W, P_{Y \mid X}, (\varphi_t)_{t=1}^n)$, and capacity-achieving encoder set $\mathsf{\Phi}$.
* `Papers.«arxiv-2606.09698».mutualInfoRV_add_mutualInfoRV_prod_eq`,
  `Papers.«arxiv-2606.09698».IsFeedbackProcess.mutualInfoRV_prefix_le_mul_channelCapacity`,
  `Papers.«arxiv-2606.09698».IsFeedbackProcess.mutualInfoRV_le_mul_channelCapacity`,
  `Papers.«arxiv-2606.09698».IsFeedbackProcess.mutualInfoRV_le_mul_constrainedChannelCapacity`:
  chain-rule decomposition and unconstrained / input-constrained feedback capacity bounds.
* `Papers.«arxiv-2606.09698».IsFeedbackProcess.mutualInfoRV_eq_mul_channelCapacity_of_sufficient`,
  `IsFeedbackProcess.mutualInfoRV_eq_mul_constrainedChannelCapacity_of_sufficient`:
  Theorem 1 (`\label{th:suff_info_max}`), sufficiency of deterministic encoding,
  capacity-achieving input marginal, and independence $X_t \perp Y^{t-1}$.
* `Papers.«arxiv-2606.09698».IsFeedbackProcess.necessary_of_mutualInfoRV_eq_mul_channelCapacity`,
  `IsFeedbackProcess.necessary_of_mutualInfoRV_eq_mul_constrainedChannelCapacity`,
  `IsFeedbackProcess.necessary_of_mutualInfoRV_eq_mul_channelCapacity_fintype`,
  `IsFeedbackProcess.iff_mutualInfoRV_eq_mul_channelCapacity_of_isLawIdentifiableChannel`, and
  `IsFeedbackProcess.iff_mutualInfoRV_eq_mul_channelCapacity_of_isInputIdentifiableChannel`:
  Theorem 2 (`\label{th:nece_info_max}`), necessity and full characterization under channel
  identifiability.

## Source correspondence

* Figure 1 (`\label{fig:feedback}`) and `\eqref{eq:opt_I}` (`arXiv:2606.09698v1`, lines 151–172):
  `outputPrefix`, `outputTuple`, `EncoderSeq`, `IsMeasurableEncoderSeq`, `IsFeedbackProcess`,
  `IsDeterministicFeedbackProcess`, `feedbackMeasure`, `infoMaxEncoders`.
* Theorem 1 (`\label{th:suff_info_max}`, `arXiv:2606.09698v1`, lines 204–215):
  `IsFeedbackProcess.mutualInfoRV_eq_mul_channelCapacity_of_sufficient`,
  `IsFeedbackProcess.mutualInfoRV_eq_mul_constrainedChannelCapacity_of_sufficient`.
* Theorem 2 (`\label{th:nece_info_max}`, `arXiv:2606.09698v1`, lines 238–240):
  `IsFeedbackProcess.necessary_of_mutualInfoRV_eq_mul_channelCapacity`,
  `IsFeedbackProcess.necessary_of_mutualInfoRV_eq_mul_constrainedChannelCapacity`,
  `IsFeedbackProcess.necessary_of_mutualInfoRV_eq_mul_channelCapacity_fintype`,
  `IsFeedbackProcess.iff_mutualInfoRV_eq_mul_channelCapacity_of_isLawIdentifiableChannel`,
  `IsFeedbackProcess.iff_mutualInfoRV_eq_mul_channelCapacity_of_isInputIdentifiableChannel`.

## Formalization notes

* Consistent with Lemma 1 and Lemma 2, Theorem 2 requires finite channel capacity
  $C(\kappa) < \infty$ and law identifiability (which coincides with input identifiability on
  finite input alphabets).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_09698

section FeedbackPrefixes

variable {Ω W' X' Y' : Type*}

/-- The causal prefix $Y^{t-1} = (Y_0, \ldots, Y_{t-1})$ of channel outputs strictly preceding
step $t : \mathrm{Fin}\,n$ (corresponding to step $t + 1 \in \{1, \ldots, n\}$ in the paper). -/
@[expose] def outputPrefix {n : ℕ} (Y : Fin n → Ω → Y') (t : Fin n) (ω : Ω) : Fin t.1 → Y' :=
  fun s ↦ Y ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω

/-- The full $n$-step channel output tuple $Y^n = (Y_0, \ldots, Y_{n-1})$. -/
@[expose] def outputTuple {n : ℕ} (Y : Fin n → Ω → Y') (ω : Ω) : Fin n → Y' :=
  fun i ↦ Y i ω

/-- Projection of an $n$-tuple onto its first $k \le n$ coordinates. -/
@[expose] def prefixTake {n : ℕ} (k : ℕ) (hk : k ≤ n) (y : Fin n → Y') : Fin k → Y' :=
  fun s ↦ y ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩

@[simp]
theorem prefixTake_comp_outputTuple {n : ℕ} (Y : Fin n → Ω → Y') (t : Fin n) :
    prefixTake t.1 (Nat.le_of_lt t.2) ∘ outputTuple Y = outputPrefix Y t :=
  rfl

@[simp]
theorem prefixTake_self {n : ℕ} (y : Fin n → Y') : prefixTake n le_rfl y = y := by
  ext i; rfl

theorem measurable_outputPrefix [MeasurableSpace Ω] [MeasurableSpace Y'] {n : ℕ}
    {Y : Fin n → Ω → Y'} (hY : ∀ t : Fin n, Measurable (Y t)) (t : Fin n) :
    Measurable (outputPrefix Y t) :=
  measurable_pi_iff.2 fun s ↦ hY ⟨s.1, Nat.lt_trans s.2 t.2⟩

theorem measurable_outputTuple [MeasurableSpace Ω] [MeasurableSpace Y'] {n : ℕ}
    {Y : Fin n → Ω → Y'} (hY : ∀ t : Fin n, Measurable (Y t)) :
    Measurable (outputTuple Y) :=
  measurable_pi_iff.2 hY

theorem measurable_prefixTake [MeasurableSpace Y'] {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Measurable (prefixTake (Y' := Y') k hk) :=
  measurable_pi_iff.2 fun s ↦ measurable_pi_apply (⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩ : Fin n)

/-- Measurable equivalence splitting a $(k + 1)$-tuple $(y_0, \ldots, y_k)$ into its $k$-prefix
$(y_0, \ldots, y_{k-1})$ and last coordinate $y_k$. -/
def prefixSnocEquiv (Y' : Type*) [MeasurableSpace Y'] (k : ℕ) :
    (Fin (k + 1) → Y') ≃ᵐ (Fin k → Y') × Y' where
  toFun v := (fun s : Fin k ↦ v s.castSucc, v (Fin.last k))
  invFun p := @Fin.snoc k (fun _ ↦ Y') p.1 p.2
  left_inv v := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · exact @Fin.snoc_last k (fun _ ↦ Y') _ _
    · intro s; exact @Fin.snoc_castSucc k (fun _ ↦ Y') _ _ s
  right_inv p := by
    ext
    · exact @Fin.snoc_castSucc k (fun _ ↦ Y') p.2 p.1 _
    · exact @Fin.snoc_last k (fun _ ↦ Y') p.2 p.1
  measurable_toFun :=
    (measurable_pi_iff.2 fun s : Fin k ↦ measurable_pi_apply s.castSucc).prodMk
      (measurable_pi_apply (Fin.last k))
  measurable_invFun := by
    refine measurable_pi_iff.2 fun i : Fin (k + 1) ↦ ?_
    refine Fin.lastCases ?_ (fun s ↦ ?_) i
    · change Measurable fun p : (Fin k → Y') × Y' ↦
          @Fin.snoc k (fun _ ↦ Y') p.1 p.2 (Fin.last k)
      have h_last : (fun p : (Fin k → Y') × Y' ↦
          @Fin.snoc k (fun _ ↦ Y') p.1 p.2 (Fin.last k)) = Prod.snd := by
        ext p; exact @Fin.snoc_last k (fun _ ↦ Y') p.2 p.1
      rw [h_last]; exact measurable_snd
    · change Measurable fun p : (Fin k → Y') × Y' ↦
          @Fin.snoc k (fun _ ↦ Y') p.1 p.2 s.castSucc
      have h_cast : (fun p : (Fin k → Y') × Y' ↦
          @Fin.snoc k (fun _ ↦ Y') p.1 p.2 s.castSucc) = (fun v : Fin k → Y' ↦ v s) ∘ Prod.fst := by
        ext p; exact @Fin.snoc_castSucc k (fun _ ↦ Y') p.2 p.1 s
      rw [h_cast]; exact (measurable_pi_apply s).comp measurable_fst

theorem prefixSnocEquiv_prefixTake {n : ℕ} [MeasurableSpace Y'] (Y : Fin n → Ω → Y')
    (k : ℕ) (hk : k + 1 ≤ n) (ω : Ω) :
    prefixSnocEquiv Y' k (prefixTake (k + 1) hk (outputTuple Y ω)) =
      (outputPrefix Y ⟨k, hk⟩ ω, Y ⟨k, hk⟩ ω) := by
  ext <;> rfl

/-- A sequence of causal feedback encoding functions $(\varphi_t)_{t=1}^n$ with
$\varphi_t : \mathcal{W} \times \mathcal{Y}^{t-1} \to \mathcal{X}$. -/
@[expose] def EncoderSeq (W' X' Y' : Type*) (n : ℕ) : Type _ :=
  (t : Fin n) → W' × (Fin t.1 → Y') → X'

/-- Measurability of every encoding map $\varphi_t$ in an encoder sequence. -/
def IsMeasurableEncoderSeq [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    {n : ℕ} (φ : EncoderSeq W' X' Y' n) : Prop :=
  ∀ t : Fin n, Measurable (φ t)

theorem isMeasurableEncoderSeq_iff [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    {n : ℕ} {φ : EncoderSeq W' X' Y' n} :
    IsMeasurableEncoderSeq φ ↔ ∀ t : Fin n, Measurable (φ t) :=
  Iff.rfl

/-- **Causal feedback communication process (Figure 1, `\label{fig:feedback}`)**:
$(W, X^n, Y^n)$ evolves across a memoryless channel $\kappa : \mathrm{Kernel}\,X'\,Y'$ so that at
each step $t$, $(W, Y^{t-1}) - X_t - Y_t$ is a channel Markov chain governed by $\kappa$. -/
def IsFeedbackProcess [MeasurableSpace Ω] [MeasurableSpace W'] [MeasurableSpace X']
    [MeasurableSpace Y'] (P : Measure Ω) (κ : Kernel X' Y') {n : ℕ}
    (W : Ω → W') (X : Fin n → Ω → X') (Y : Fin n → Ω → Y') : Prop :=
  AEMeasurable W P ∧ (∀ t : Fin n, AEMeasurable (X t) P) ∧ (∀ t : Fin n, AEMeasurable (Y t) P) ∧
    ∀ t : Fin n, IsChannelMarkovChain P κ (fun ω ↦ (W ω, outputPrefix Y t ω)) (X t) (Y t)

theorem isFeedbackProcess_iff [MeasurableSpace Ω] [MeasurableSpace W'] [MeasurableSpace X']
    [MeasurableSpace Y'] {P : Measure Ω} {κ : Kernel X' Y'} {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'} :
    IsFeedbackProcess P κ W X Y ↔
      AEMeasurable W P ∧ (∀ t : Fin n, AEMeasurable (X t) P) ∧ (∀ t : Fin n, AEMeasurable (Y t) P) ∧
        ∀ t : Fin n, IsChannelMarkovChain P κ (fun ω ↦ (W ω, outputPrefix Y t ω)) (X t) (Y t) :=
  Iff.rfl

/-- **Deterministic feedback communication process**: a causal feedback process driven by a
measurable encoder sequence $(\varphi_t)_{t=1}^n$ via $X_t = \varphi_t(W, Y^{t-1})$ a.s. -/
def IsDeterministicFeedbackProcess [MeasurableSpace Ω] [MeasurableSpace W']
    [MeasurableSpace X'] [MeasurableSpace Y'] (P : Measure Ω) (κ : Kernel X' Y') {n : ℕ}
    (W : Ω → W') (X : Fin n → Ω → X') (Y : Fin n → Ω → Y')
    (φ : EncoderSeq W' X' Y' n) : Prop :=
  IsFeedbackProcess P κ W X Y ∧ IsMeasurableEncoderSeq φ ∧
    ∀ t : Fin n, ∀ᵐ ω ∂P, X t ω = φ t (W ω, outputPrefix Y t ω)

theorem isDeterministicFeedbackProcess_iff [MeasurableSpace Ω] [MeasurableSpace W']
    [MeasurableSpace X'] [MeasurableSpace Y'] {P : Measure Ω} {κ : Kernel X' Y'} {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    {φ : EncoderSeq W' X' Y' n} :
    IsDeterministicFeedbackProcess P κ W X Y φ ↔
      IsFeedbackProcess P κ W X Y ∧ IsMeasurableEncoderSeq φ ∧
        ∀ t : Fin n, ∀ᵐ ω ∂P, X t ω = φ t (W ω, outputPrefix Y t ω) :=
  Iff.rfl

end FeedbackPrefixes

section RecursiveFeedbackLaw

variable {W' X' Y' : Type*} [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']

private noncomputable def feedbackStepMap (W' X' Y' : Type*) (k : ℕ) :
    (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') →
      W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') :=
  fun p ↦ (p.1.1, @Fin.snoc k (fun _ ↦ X') p.1.2.1 p.2.1, @Fin.snoc k (fun _ ↦ Y') p.1.2.2 p.2.2)

private lemma measurable_feedbackStepMap (k : ℕ) :
    Measurable (feedbackStepMap W' X' Y' k) := by
  have h1 : Measurable fun p : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') ↦ p.1.1 :=
    measurable_fst.comp measurable_fst
  have h2 : Measurable fun p : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') ↦
      @Fin.snoc k (fun _ ↦ X') p.1.2.1 p.2.1 := by
    refine measurable_pi_iff.2 fun i : Fin (k + 1) ↦ ?_
    refine Fin.lastCases ?_ (fun s ↦ ?_) i
    · have hl : (fun p : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') ↦
          @Fin.snoc k (fun _ ↦ X') p.1.2.1 p.2.1 (Fin.last k)) = Prod.fst ∘ Prod.snd := by
        ext p; exact @Fin.snoc_last k (fun _ ↦ X') p.2.1 p.1.2.1
      rw [hl]; exact measurable_fst.comp measurable_snd
    · have hc : (fun p : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') ↦
          @Fin.snoc k (fun _ ↦ X') p.1.2.1 p.2.1 s.castSucc) =
          (fun v : Fin k → X' ↦ v s) ∘ Prod.fst ∘ Prod.snd ∘ Prod.fst := by
        ext p; exact @Fin.snoc_castSucc k (fun _ ↦ X') p.2.1 p.1.2.1 s
      rw [hc]; exact (measurable_pi_apply s).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have h3 : Measurable fun p : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') ↦
      @Fin.snoc k (fun _ ↦ Y') p.1.2.2 p.2.2 := by
    refine measurable_pi_iff.2 fun i : Fin (k + 1) ↦ ?_
    refine Fin.lastCases ?_ (fun s ↦ ?_) i
    · have hl : (fun p : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') ↦
          @Fin.snoc k (fun _ ↦ Y') p.1.2.2 p.2.2 (Fin.last k)) = Prod.snd ∘ Prod.snd := by
        ext p; exact @Fin.snoc_last k (fun _ ↦ Y') p.2.2 p.1.2.2
      rw [hl]; exact measurable_snd.comp measurable_snd
    · have hc : (fun p : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') ↦
          @Fin.snoc k (fun _ ↦ Y') p.1.2.2 p.2.2 s.castSucc) =
          (fun v : Fin k → Y' ↦ v s) ∘ Prod.snd ∘ Prod.snd ∘ Prod.fst := by
        ext p; exact @Fin.snoc_castSucc k (fun _ ↦ Y') p.2.2 p.1.2.2 s
      rw [hc]; exact (measurable_pi_apply s).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact h1.prodMk (h2.prodMk h3)

private noncomputable def feedbackMeasureRec (μW : Measure W') (κ : Kernel X' Y') :
    (n : ℕ) → (φ : EncoderSeq W' X' Y' n) → IsMeasurableEncoderSeq φ →
      Measure (W' × (Fin n → X') × (Fin n → Y'))
  | 0, _, _ => μW.map (fun w ↦ (w, Fin.elim0, Fin.elim0))
  | k + 1, φ, hφ =>
    let P_k := feedbackMeasureRec μW κ k (fun t ↦ φ t.castSucc) (fun t ↦ hφ t.castSucc)
    let ψ : W' × (Fin k → X') × (Fin k → Y') → X' := fun q ↦ φ (Fin.last k) (q.1, q.2.2)
    have hψ : Measurable ψ :=
      (hφ (Fin.last k)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    let K_step : Kernel (W' × (Fin k → X') × (Fin k → Y')) (X' × Y') :=
      Kernel.deterministic ψ hψ ⊗ₖ κ.comap Prod.snd measurable_snd
    (P_k ⊗ₘ K_step).map (feedbackStepMap W' X' Y' k)

/-- The canonical joint probability law of $(W, X^n, Y^n)$ on
$\mathcal{W} \times \mathcal{X}^n \times \mathcal{Y}^n$ induced by source law $\mu_W$, memoryless
channel $\kappa$, and measurable causal encoder sequence $(\varphi_t)_{t=1}^n$ (`\eqref{eq:opt_I}`,
Figure 1 `\label{fig:feedback}`). -/
noncomputable def feedbackMeasure (μW : Measure W') (κ : Kernel X' Y') {n : ℕ}
    (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ) :
    Measure (W' × (Fin n → X') × (Fin n → Y')) :=
  feedbackMeasureRec μW κ n φ hφ

instance isProbabilityMeasure_feedbackMeasure (μW : Measure W') [IsProbabilityMeasure μW]
    (κ : Kernel X' Y') [IsMarkovKernel κ] {n : ℕ}
    (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ) :
    IsProbabilityMeasure (feedbackMeasure μW κ φ hφ) := by
  induction n with
  | zero =>
    have hm : Measurable fun w : W' ↦ (w, (Fin.elim0 : Fin 0 → X'), (Fin.elim0 : Fin 0 → Y')) :=
      measurable_id.prodMk (measurable_const.prodMk measurable_const)
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  | succ k ih =>
    have : IsProbabilityMeasure
        (feedbackMeasureRec μW κ k (fun t ↦ φ t.castSucc) (fun t ↦ hφ t.castSucc)) :=
      ih (fun t ↦ φ t.castSucc) (fun t ↦ hφ t.castSucc)
    change IsProbabilityMeasure
      ((feedbackMeasureRec μW κ k _ _ ⊗ₘ _).map (feedbackStepMap W' X' Y' k))
    exact (Measure.isProbabilityMeasure_map_iff (measurable_feedbackStepMap k).aemeasurable).2
      inferInstance

omit [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y'] in
theorem IsMeasurableEncoderSeq.castSucc [MeasurableSpace W'] [MeasurableSpace X']
    [MeasurableSpace Y'] {k : ℕ} {φ : EncoderSeq W' X' Y' (k + 1)}
    (hφ : IsMeasurableEncoderSeq φ) :
    IsMeasurableEncoderSeq (fun t : Fin k ↦ φ t.castSucc) :=
  fun t ↦ hφ t.castSucc

theorem feedbackMeasure_map_castSucc (μW : Measure W') [IsProbabilityMeasure μW]
    (κ : Kernel X' Y') [IsMarkovKernel κ] (k : ℕ)
    (φ : EncoderSeq W' X' Y' (k + 1)) (hφ : IsMeasurableEncoderSeq φ) :
    (feedbackMeasure μW κ φ hφ).map
        (fun ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') ↦
          (ω.1, Fin.init ω.2.1, Fin.init ω.2.2)) =
      feedbackMeasure μW κ (fun t ↦ φ t.castSucc) hφ.castSucc := by
  let proj : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') →
      W' × (Fin k → X') × (Fin k → Y') := fun ω ↦ (ω.1, Fin.init ω.2.1, Fin.init ω.2.2)
  have hproj : Measurable proj :=
    measurable_fst.prodMk
      ((measurable_pi_iff.2 fun s : Fin k ↦ (measurable_pi_apply s.castSucc).comp
        (measurable_fst.comp measurable_snd)).prodMk
       (measurable_pi_iff.2 fun s : Fin k ↦ (measurable_pi_apply s.castSucc).comp
        (measurable_snd.comp measurable_snd)))
  have hcomp : proj ∘ feedbackStepMap W' X' Y' k = Prod.fst := by
    ext ⟨⟨w, xs, ys⟩, ⟨x, y⟩⟩ s
    · rfl
    · exact @Fin.snoc_castSucc k (fun _ ↦ X') x xs s
    · exact @Fin.snoc_castSucc k (fun _ ↦ Y') y ys s
  have : IsProbabilityMeasure (feedbackMeasureRec μW κ k (fun t ↦ φ t.castSucc) hφ.castSucc) :=
    isProbabilityMeasure_feedbackMeasure μW κ (fun t ↦ φ t.castSucc) hφ.castSucc
  change ((feedbackMeasureRec μW κ k (fun t ↦ φ t.castSucc) hφ.castSucc ⊗ₘ _).map
    (feedbackStepMap W' X' Y' k)).map proj = _
  rw [Measure.map_map hproj (measurable_feedbackStepMap k), hcomp,
    ← Measure.fst, Measure.fst_compProd]
  rfl

theorem feedbackMeasure_last_apply_prod (μW : Measure W') [IsProbabilityMeasure μW]
    (κ : Kernel X' Y') [IsMarkovKernel κ] (k : ℕ)
    (φ : EncoderSeq W' X' Y' (k + 1)) (hφ : IsMeasurableEncoderSeq φ)
    {A : Set W'} (hA : MeasurableSet A) {B : Set (Fin k → Y')} (hB : MeasurableSet B)
    {C : Set Y'} (hC : MeasurableSet C) :
    feedbackMeasure μW κ φ hφ
        {ω | ω.1 ∈ A ∧ Fin.init ω.2.2 ∈ B ∧ ω.2.2 (Fin.last k) ∈ C} =
      ∫⁻ q in {q : W' × (Fin k → X') × (Fin k → Y') | q.1 ∈ A ∧ q.2.2 ∈ B},
        κ (φ (Fin.last k) (q.1, q.2.2)) C
          ∂feedbackMeasure μW κ (fun t ↦ φ t.castSucc) hφ.castSucc := by
  let P_k := feedbackMeasure μW κ (fun t ↦ φ t.castSucc) hφ.castSucc
  let ψ : W' × (Fin k → X') × (Fin k → Y') → X' := fun q ↦ φ (Fin.last k) (q.1, q.2.2)
  have hψ : Measurable ψ :=
    (hφ (Fin.last k)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let K_step : Kernel (W' × (Fin k → X') × (Fin k → Y')) (X' × Y') :=
    Kernel.deterministic ψ hψ ⊗ₖ κ.comap Prod.snd measurable_snd
  have : IsProbabilityMeasure P_k :=
    isProbabilityMeasure_feedbackMeasure μW κ (fun t ↦ φ t.castSucc) hφ.castSucc
  let S_target : Set (W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y')) :=
    {ω | ω.1 ∈ A ∧ Fin.init ω.2.2 ∈ B ∧ ω.2.2 (Fin.last k) ∈ C}
  have hS_meas : MeasurableSet S_target := by
    have hinit : Measurable fun ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') ↦
        Fin.init ω.2.2 :=
      measurable_pi_iff.2 fun s : Fin k ↦
        (measurable_pi_apply s.castSucc).comp (measurable_snd.comp measurable_snd)
    exact (hA.preimage measurable_fst).inter
      ((hB.preimage hinit).inter
        (hC.preimage ((measurable_pi_apply (Fin.last k)).comp
          (measurable_snd.comp measurable_snd))))
  let S_base : Set (W' × (Fin k → X') × (Fin k → Y')) := {q | q.1 ∈ A ∧ q.2.2 ∈ B}
  have hS_base : MeasurableSet S_base :=
    (hA.preimage measurable_fst).inter (hB.preimage (measurable_snd.comp measurable_snd))
  have hpre : feedbackStepMap W' X' Y' k ⁻¹' S_target = S_base ×ˢ (Set.univ ×ˢ C) := by
    ext ⟨⟨w, xs, ys⟩, ⟨x, y⟩⟩
    have hinit : Fin.init (@Fin.snoc k (fun _ ↦ Y') ys y) = ys := by
      ext s; exact @Fin.snoc_castSucc k (fun _ ↦ Y') y ys s
    have hlast : (@Fin.snoc k (fun _ ↦ Y') ys y) (Fin.last k) = y :=
      @Fin.snoc_last k (fun _ ↦ Y') y ys
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
      S_target, S_base, feedbackStepMap]
    rw [hinit, hlast, and_assoc]
  change ((P_k ⊗ₘ K_step).map (feedbackStepMap W' X' Y' k)) S_target = _
  rw [Measure.map_apply (measurable_feedbackStepMap k) hS_meas, hpre,
    Measure.compProd_apply_prod hS_base (MeasurableSet.univ.prod hC)]
  refine setLIntegral_congr_fun hS_base fun q _ ↦ ?_
  dsimp only [K_step]
  rw [Kernel.compProd_apply_prod MeasurableSet.univ hC, Kernel.deterministic_apply,
    setLIntegral_univ]
  refine (lintegral_congr fun x ↦ ?_).trans
    (lintegral_dirac' (ψ q) (Kernel.measurable_coe κ hC))
  rw [Kernel.comap_apply]

theorem feedbackMeasure_map_source (μW : Measure W') [IsProbabilityMeasure μW]
    (κ : Kernel X' Y') [IsMarkovKernel κ] {n : ℕ}
    (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ) :
    (feedbackMeasure μW κ φ hφ).map Prod.fst = μW := by
  induction n with
  | zero =>
    have hm : Measurable fun w : W' ↦ (w, (Fin.elim0 : Fin 0 → X'), (Fin.elim0 : Fin 0 → Y')) :=
      measurable_id.prodMk (measurable_const.prodMk measurable_const)
    change (μW.map _).map Prod.fst = μW
    rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
  | succ k ih =>
    have hinit := feedbackMeasure_map_castSucc μW κ k φ hφ
    have hproj : Measurable
        (fun ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') ↦
          (ω.1, Fin.init ω.2.1, Fin.init ω.2.2)) :=
      measurable_fst.prodMk ((measurable_pi_iff.2 fun s : Fin k ↦
        (measurable_pi_apply s.castSucc).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_pi_iff.2 fun s : Fin k ↦
        (measurable_pi_apply s.castSucc).comp (measurable_snd.comp measurable_snd)))
    conv_rhs => rw [← ih (fun t ↦ φ t.castSucc) (fun t ↦ hφ t.castSucc), ← hinit]
    rw [Measure.map_map measurable_fst hproj]
    rfl

theorem isDeterministicFeedbackProcess_feedbackMeasure (μW : Measure W') [IsProbabilityMeasure μW]
    (κ : Kernel X' Y') [IsMarkovKernel κ] [MeasurableEq X'] {n : ℕ}
    (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ) :
    IsDeterministicFeedbackProcess (feedbackMeasure μW κ φ hφ) κ
      (fun ω ↦ ω.1) (fun t ω ↦ ω.2.1 t) (fun t ω ↦ ω.2.2 t) φ := by
  induction n with
  | zero =>
    refine ⟨⟨measurable_fst.aemeasurable, (fun (t : Fin 0) ↦ Fin.elim0 t),
      (fun (t : Fin 0) ↦ Fin.elim0 t), (fun (t : Fin 0) ↦ Fin.elim0 t)⟩,
      hφ, (fun (t : Fin 0) ↦ Fin.elim0 t)⟩
  | succ k ih =>
    let P := feedbackMeasure μW κ φ hφ
    let φ_init : EncoderSeq W' X' Y' k := fun t ↦ φ t.castSucc
    have hφ_init : IsMeasurableEncoderSeq φ_init := fun t ↦ hφ t.castSucc
    let P_k := feedbackMeasure μW κ φ_init hφ_init
    have ih_k := ih φ_init hφ_init
    let proj : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') →
        W' × (Fin k → X') × (Fin k → Y') := fun ω ↦ (ω.1, Fin.init ω.2.1, Fin.init ω.2.2)
    have hproj : Measurable proj :=
      measurable_fst.prodMk
        ((measurable_pi_iff.2 fun s : Fin k ↦ (measurable_pi_apply s.castSucc).comp
          (measurable_fst.comp measurable_snd)).prodMk
         (measurable_pi_iff.2 fun s : Fin k ↦ (measurable_pi_apply s.castSucc).comp
          (measurable_snd.comp measurable_snd)))
    have hmap_proj : P.map proj = P_k := feedbackMeasure_map_castSucc μW κ k φ hφ
    have hW_meas : Measurable (fun ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') ↦ ω.1) :=
      measurable_fst
    have hX_meas : ∀ t : Fin (k + 1),
        Measurable (fun ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') ↦ ω.2.1 t) :=
      fun t ↦ (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
    have hY_meas : ∀ t : Fin (k + 1),
        Measurable (fun ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') ↦ ω.2.2 t) :=
      fun t ↦ (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
    refine ⟨⟨hW_meas.aemeasurable, fun t ↦ (hX_meas t).aemeasurable,
      fun t ↦ (hY_meas t).aemeasurable, fun t ↦ ?_⟩, hφ, fun t ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun s ↦ ?_) t
      · rw [isChannelMarkovChain_iff]
        refine ⟨(hW_meas.prodMk (measurable_outputPrefix hY_meas (Fin.last k))).aemeasurable,
          (hX_meas (Fin.last k)).aemeasurable, (hY_meas (Fin.last k)).aemeasurable, ?_⟩
        let ψ : W' × (Fin k → X') × (Fin k → Y') → X' := fun q ↦ φ (Fin.last k) (q.1, q.2.2)
        have hψ : Measurable ψ :=
          (hφ (Fin.last k)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
        let K_step : Kernel (W' × (Fin k → X') × (Fin k → Y')) (X' × Y') :=
          Kernel.deterministic ψ hψ ⊗ₖ κ.comap Prod.snd measurable_snd
        let g_pair : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') →
            (W' × (Fin k → Y')) × X' := fun p ↦ ((p.1.1, p.1.2.2), p.2.1)
        have hg_pair : Measurable g_pair :=
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
            (measurable_fst.comp measurable_snd)
        let g_triple : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') →
            ((W' × (Fin k → Y')) × X') × Y' := fun p ↦ (g_pair p, p.2.2)
        have hg_triple : Measurable g_triple := hg_pair.prodMk (measurable_snd.comp measurable_snd)
        have hP_def : P = (P_k ⊗ₘ K_step).map (feedbackStepMap W' X' Y' k) := rfl
        have h1 : P.map (fun ω ↦ (((ω.1, outputPrefix (fun i ω' ↦ ω'.2.2 i) (Fin.last k) ω),
            ω.2.1 (Fin.last k)), ω.2.2 (Fin.last k))) = (P_k ⊗ₘ K_step).map g_triple := by
          rw [hP_def, Measure.map_map
            (((hW_meas.prodMk (measurable_outputPrefix hY_meas (Fin.last k))).prodMk
              (hX_meas (Fin.last k))).prodMk (hY_meas (Fin.last k)))
            (measurable_feedbackStepMap k)]
          congr 1; ext ⟨⟨w, xs, ys⟩, ⟨x, y⟩⟩ i
          · rfl
          · exact @Fin.snoc_castSucc k (fun _ ↦ Y') y ys i
          · exact @Fin.snoc_last k (fun _ ↦ X') x xs
          · exact @Fin.snoc_last k (fun _ ↦ Y') y ys
        have h2 : P.map (fun ω ↦ ((ω.1, outputPrefix (fun i ω' ↦ ω'.2.2 i) (Fin.last k) ω),
            ω.2.1 (Fin.last k))) = (P_k ⊗ₘ K_step).map g_pair := by
          rw [hP_def, Measure.map_map
            ((hW_meas.prodMk (measurable_outputPrefix hY_meas (Fin.last k))).prodMk
              (hX_meas (Fin.last k)))
            (measurable_feedbackStepMap k)]
          congr 1; ext ⟨⟨w, xs, ys⟩, ⟨x, y⟩⟩ i
          · rfl
          · exact @Fin.snoc_castSucc k (fun _ ↦ Y') y ys i
          · exact @Fin.snoc_last k (fun _ ↦ X') x xs
        rw [h1, h2]
        refine Measure.ext_prod fun {A B} hA hB ↦ ?_
        let κ₂ : Kernel ((W' × (Fin k → Y')) × X') Y' := κ.comap Prod.snd measurable_snd
        change ((P_k ⊗ₘ K_step).map g_triple) (A ×ˢ B) =
          ((P_k ⊗ₘ K_step).map g_pair ⊗ₘ κ₂) (A ×ˢ B)
        rw [Measure.map_apply hg_triple (hA.prod hB),
          Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA,
          Measure.compProd_apply (hg_triple (hA.prod hB)),
          lintegral_map ((Kernel.measurable_coe κ₂ hB).indicator hA) hg_pair]
        change (∫⁻ q, K_step q (Prod.mk q ⁻¹' (g_triple ⁻¹' (A ×ˢ B))) ∂P_k) =
          ∫⁻ p, ((A.indicator fun r ↦ κ₂ r B) ∘ g_pair) p ∂P_k ⊗ₘ K_step
        rw [Measure.lintegral_compProd (((Kernel.measurable_coe κ₂ hB).indicator hA).comp hg_pair)]
        refine lintegral_congr fun q ↦ ?_
        rw [Kernel.compProd_apply (measurable_prodMk_left (hg_triple (hA.prod hB))),
          Kernel.deterministic_apply, lintegral_dirac, Kernel.comap_apply]
        dsimp only [K_step]
        change _ = ∫⁻ b : X' × Y',
          (((A.indicator fun a ↦ κ₂ a B) ∘ g_pair ∘ Prod.mk q) b)
            ∂(Kernel.deterministic ψ hψ ⊗ₖ κ.comap Prod.snd measurable_snd) q
        rw [Kernel.lintegral_compProd _ _ _ (((Kernel.measurable_coe κ₂ hB).indicator hA).comp
          (hg_pair.comp measurable_prodMk_left)), Kernel.deterministic_apply, lintegral_dirac]
        by_cases hqA : ((q.1, q.2.2), ψ q) ∈ A
        · have hset : Prod.mk (ψ q) ⁻¹' (Prod.mk q ⁻¹' (g_triple ⁻¹' (A ×ˢ B))) = B := by
            ext y; simp [g_triple, g_pair, hqA]
          rw [hset]
          dsimp only [Function.comp_apply]
          have hind_val : ∀ y : Y', A.indicator (fun a ↦ κ₂ a B) (g_pair (q, (ψ q, y))) =
              κ (ψ q) B := fun y ↦ by simp [g_pair, hqA, κ₂, Kernel.comap_apply]
          simp_rw [hind_val]
          rw [lintegral_const, measure_univ, mul_one]
        · have hset : Prod.mk (ψ q) ⁻¹' (Prod.mk q ⁻¹' (g_triple ⁻¹' (A ×ˢ B))) = ∅ := by
            ext y; simp [g_triple, g_pair, hqA]
          rw [hset]
          dsimp only [Function.comp_apply]
          have hind_val : ∀ y : Y', A.indicator (fun a ↦ κ₂ a B) (g_pair (q, (ψ q, y))) = 0 :=
            fun y ↦ by simp [g_pair, hqA]
          simp_rw [hind_val]
          simp
      · obtain ⟨_, _, _, hM_s⟩ := ih_k.1
        obtain ⟨hfZ_s, hfX_s, hfY_s, htriple_s⟩ := isChannelMarkovChain_iff.1 (hM_s s)
        rw [isChannelMarkovChain_iff]
        refine ⟨(hW_meas.prodMk (measurable_outputPrefix hY_meas s.castSucc)).aemeasurable,
          (hX_meas s.castSucc).aemeasurable, (hY_meas s.castSucc).aemeasurable, ?_⟩
        have h1 : P.map (fun ω ↦ (((ω.1, outputPrefix (fun i ω' ↦ ω'.2.2 i) s.castSucc ω),
            ω.2.1 s.castSucc), ω.2.2 s.castSucc)) =
            P_k.map (fun q ↦ (((q.1, outputPrefix (fun i q' ↦ q'.2.2 i) s q),
              q.2.1 s), q.2.2 s)) := by
          have hae1 : AEMeasurable
              (fun q : W' × (Fin k → X') × (Fin k → Y') ↦
                (((q.1, outputPrefix (fun i q' ↦ q'.2.2 i) s q), q.2.1 s), q.2.2 s))
              (P.map proj) := hmap_proj.symm ▸ ((hfZ_s.prodMk hfX_s).prodMk hfY_s)
          rw [← hmap_proj, AEMeasurable.map_map_of_aemeasurable hae1 hproj.aemeasurable]
          rfl
        have h2 : P.map (fun ω ↦ ((ω.1, outputPrefix (fun i ω' ↦ ω'.2.2 i) s.castSucc ω),
            ω.2.1 s.castSucc)) =
            P_k.map (fun q ↦ ((q.1, outputPrefix (fun i q' ↦ q'.2.2 i) s q), q.2.1 s)) := by
          have hae2 : AEMeasurable
              (fun q : W' × (Fin k → X') × (Fin k → Y') ↦
                ((q.1, outputPrefix (fun i q' ↦ q'.2.2 i) s q), q.2.1 s))
              (P.map proj) := hmap_proj.symm ▸ (hfZ_s.prodMk hfX_s)
          rw [← hmap_proj, AEMeasurable.map_map_of_aemeasurable hae2 hproj.aemeasurable]
          rfl
        rw [h1, h2]; exact htriple_s
    · refine Fin.lastCases ?_ (fun s ↦ ?_) t
      · rw [ae_iff]
        have hm_eq : MeasurableSet
            {ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') |
              ¬ (fun t ω ↦ ω.2.1 t) (Fin.last k) ω =
                φ (Fin.last k) ((fun ω ↦ ω.1) ω,
                  outputPrefix (fun i ω' ↦ ω'.2.2 i) (Fin.last k) ω)} :=
          (measurableSet_eq_fun (hX_meas (Fin.last k))
            ((hφ (Fin.last k)).comp
              (hW_meas.prodMk (measurable_outputPrefix hY_meas (Fin.last k))))).compl
        have hm_p : MeasurableSet
            {p : (W' × (Fin k → X') × (Fin k → Y')) × (X' × Y') |
              ¬ p.2.1 = φ (Fin.last k) (p.1.1, p.1.2.2)} :=
          (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
            ((hφ (Fin.last k)).comp ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_fst))))).compl
        change ((P_k ⊗ₘ _).map (feedbackStepMap W' X' Y' k)) _ = 0
        rw [Measure.map_apply (measurable_feedbackStepMap k) hm_eq]
        have hempty : feedbackStepMap W' X' Y' k ⁻¹'
            {ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') |
              ¬ (fun t ω ↦ ω.2.1 t) (Fin.last k) ω =
                φ (Fin.last k) ((fun ω ↦ ω.1) ω,
                  outputPrefix (fun i ω' ↦ ω'.2.2 i) (Fin.last k) ω)} =
            {p | ¬ p.2.1 = φ (Fin.last k) (p.1.1, p.1.2.2)} := by
          ext ⟨⟨w, xs, ys⟩, ⟨x, y⟩⟩
          have hpre : outputPrefix (fun i ω' ↦ ω'.2.2 i) (Fin.last k)
              (w, @Fin.snoc k (fun _ ↦ X') xs x, @Fin.snoc k (fun _ ↦ Y') ys y) = ys := by
            ext i; exact @Fin.snoc_castSucc k (fun _ ↦ Y') y ys i
          simp [feedbackStepMap, hpre]
        rw [hempty, Measure.compProd_apply hm_p]
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun q ↦ ?_)
        dsimp only
        rw [Kernel.compProd_apply (measurable_prodMk_left hm_p),
          Kernel.deterministic_apply, lintegral_dirac, Kernel.comap_apply]
        simp
      · have hs := ih_k.2.2 s
        rw [ae_iff] at hs ⊢
        have hm_s : MeasurableSet
            {q : W' × (Fin k → X') × (Fin k → Y') |
              ¬ (fun t ω ↦ ω.2.1 t) s q =
                φ_init s ((fun ω ↦ ω.1) q, outputPrefix (fun i q' ↦ q'.2.2 i) s q)} :=
          (measurableSet_eq_fun ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))
            ((hφ_init s).comp (measurable_fst.prodMk
              (measurable_outputPrefix (fun i ↦ (measurable_pi_apply i).comp
                (measurable_snd.comp measurable_snd)) s)))).compl
        change P_k _ = 0 at hs
        rw [← hmap_proj, Measure.map_apply hproj hm_s] at hs
        exact hs

end RecursiveFeedbackLaw

section ChainRuleAndCapacityBound

variable {Ω α β γ W' X' Y' : Type*}

/-- **Mutual information chain-rule identity** in `ℝ≥0∞`:
$I(U; V) + I((U, V); Z) = I(U; (V, Z)) + I(V; Z)$. -/
theorem mutualInfoRV_add_mutualInfoRV_prod_eq [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {Z : Ω → γ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hZ : AEMeasurable Z P) :
    mutualInfoRV U V P + mutualInfoRV (fun ω ↦ (U ω, V ω)) Z P =
      mutualInfoRV U (fun ω ↦ (V ω, Z ω)) P + mutualInfoRV V Z P := by
  by_cases hΩ : IsEmpty Ω
  · exfalso; exact IsProbabilityMeasure.ne_zero P (Subsingleton.elim P 0)
  rw [not_isEmpty_iff] at hΩ; obtain ⟨ω₀⟩ := hΩ
  have : Nonempty γ := ⟨Z ω₀⟩
  let ρ : Measure ((α × β) × γ) := P.map (fun ω ↦ ((U ω, V ω), Z ω))
  let σ : Measure ((α × β) × γ) := ((P.map U).prod (P.map V)).prod (P.map Z)
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU).2 inferInstance
  have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV).2 inferInstance
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff ((hU.prodMk hV).prodMk hZ)).2 inferInstance
  have : IsProbabilityMeasure σ := inferInstance
  have hρ_fst : ρ.fst = P.map (fun ω ↦ (U ω, V ω)) :=
    Measure.fst_map_prodMk₀ (hU.prodMk hV) hZ
  have hρ_snd : ρ.snd = P.map Z := Measure.snd_map_prodMk₀ (hU.prodMk hV) hZ
  have hσ_fst : σ.fst = (P.map U).prod (P.map V) := Measure.fst_prod
  have hfst_kl : klDiv ρ.fst σ.fst = mutualInfoRV U V P := by
    rw [hρ_fst, hσ_fst, mutualInfoRV_def,
      InformationTheory.klDiv_prod_eq_mutualInfo_add,
      Measure.fst_map_prodMk₀ hU hV, Measure.snd_map_prodMk₀ hU hV,
      klDiv_self, klDiv_self, add_zero, add_zero]
  have hdis_kl : ∫⁻ p, klDiv (ρ.condKernel p) (P.map Z) ∂ρ.fst =
      mutualInfoRV (fun ω ↦ (U ω, V ω)) Z P := by
    have hcomp : ρ.fst ⊗ₘ Kernel.const (α × β) (P.map Z) = ρ.fst.prod ρ.snd := by
      rw [Measure.compProd_const, hρ_snd]
    have h1 : (∫⁻ p, klDiv (ρ.condKernel p) (P.map Z) ∂ρ.fst) =
        ∫⁻ p, klDiv (ρ.condKernel p) (Kernel.const (α × β) (P.map Z) p) ∂ρ.fst := rfl
    rw [h1, ← TauCeti.klDiv_compProd_right, ρ.disintegrate ρ.condKernel, hcomp,
      InformationTheory.klDiv_prod_eq_mutualInfo_add, klDiv_self, klDiv_self,
      add_zero, add_zero, mutualInfoRV_def]
  have hkl_lhs : klDiv ρ σ = mutualInfoRV U V P + mutualInfoRV (fun ω ↦ (U ω, V ω)) Z P := by
    have hσ_eq : σ = σ.fst ⊗ₘ Kernel.const (α × β) (P.map Z) := by
      rw [hσ_fst, Measure.compProd_const]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel, hσ_eq]
    rw [TauCeti.klDiv_compProd_eq_add_lintegral]
    simp only [Kernel.const_apply]
    rw [hfst_kl, hdis_kl]
  let e : (α × β) × γ ≃ᵐ α × (β × γ) := MeasurableEquiv.prodAssoc
  have he_val : ∀ (x : α) (y : β) (z : γ), e ((x, y), z) = (x, (y, z)) := fun _ _ _ ↦ rfl
  have hρ_e : ρ.map e = P.map (fun ω ↦ (U ω, (V ω, Z ω))) :=
    AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable ((hU.prodMk hV).prodMk hZ)
  have hσ_e : σ.map e = (P.map U).prod ((P.map V).prod (P.map Z)) := by
    refine Measure.ext_prod fun {A S} hA hS ↦ ?_
    have hind_AS : Measurable (fun q : (α × β) × γ ↦
        (e ⁻¹' (A ×ˢ S)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator (e.measurable (hA.prod hS))
    have hind_S : Measurable (fun p : β × γ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator hS
    rw [Measure.map_apply e.measurable (hA.prod hS), Measure.prod_prod,
      ← setLIntegral_one (μ := σ), ← MeasureTheory.lintegral_indicator (e.measurable (hA.prod hS)),
      ← setLIntegral_one (μ := (P.map V).prod (P.map Z)),
      ← MeasureTheory.lintegral_indicator hS]
    change (∫⁻ q : (α × β) × γ, (e ⁻¹' (A ×ˢ S)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q ∂σ) =
      (P.map U) A * ∫⁻ p : β × γ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(P.map V).prod (P.map Z)
    rw [MeasureTheory.lintegral_prod _ hind_AS.aemeasurable,
      MeasureTheory.lintegral_prod _ (Measurable.lintegral_prod_right' hind_AS).aemeasurable,
      MeasureTheory.lintegral_prod _ hind_S.aemeasurable]
    have hinner : ∀ x : α,
        ∫⁻ y : β, ∫⁻ z : γ, (e ⁻¹' (A ×ˢ S)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x, y), z)
            ∂P.map Z ∂P.map V =
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
            ∫⁻ y : β, ∫⁻ z : γ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, z) ∂P.map Z ∂P.map V := by
      intro x; by_cases hx : x ∈ A
      · have heq : (fun y : β ↦
            ∫⁻ z : γ, (e ⁻¹' (A ×ˢ S)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x, y), z) ∂P.map Z) =
            fun y : β ↦ ∫⁻ z : γ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, z) ∂P.map Z := by
          ext y; refine lintegral_congr fun z ↦ ?_
          by_cases hyz : (y, z) ∈ S <;> simp [he_val, hx, hyz]
        simp [hx, heq]
      · have heq : (fun y : β ↦
            ∫⁻ z : γ, (e ⁻¹' (A ×ˢ S)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x, y), z) ∂P.map Z) =
            0 := by
          ext y; refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z ↦ ?_)
          simp [he_val, hx]
        simp only [hx, Set.indicator_of_notMem, not_false_eq_true, heq, zero_mul]
        exact lintegral_zero
    simp_rw [hinner]
    rw [lintegral_mul_const _ ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA),
      lintegral_indicator hA]
    simp
  have hρ_e_fst : (ρ.map e).fst = P.map U := by
    rw [hρ_e]; exact Measure.fst_map_prodMk₀ hU (hV.prodMk hZ)
  have hρ_e_snd : (ρ.map e).snd = P.map (fun ω ↦ (V ω, Z ω)) := by
    rw [hρ_e]; exact Measure.snd_map_prodMk₀ hU (hV.prodMk hZ)
  have : IsProbabilityMeasure (ρ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have hkl_map_e : klDiv (ρ.map e) (σ.map e) = klDiv ρ σ :=
    le_antisymm (klDiv_map_le ρ σ e.measurable)
      (by simpa [e.map_symm_map] using klDiv_map_le (ρ.map e) (σ.map e) e.symm.measurable)
  have hkl_rhs : klDiv ρ σ =
      mutualInfoRV U (fun ω ↦ (V ω, Z ω)) P + mutualInfoRV V Z P := by
    rw [← hkl_map_e, hσ_e,
      InformationTheory.klDiv_prod_eq_mutualInfo_add (ρ := ρ.map e)
        (ν₁ := P.map U) (ν₂ := (P.map V).prod (P.map Z)),
      hρ_e_fst, hρ_e_snd, klDiv_self, add_zero, hρ_e]
    congr 1
    · exact (mutualInfoRV_def U (fun ω ↦ (V ω, Z ω)) P).symm
    · rw [mutualInfoRV_def, InformationTheory.klDiv_prod_eq_mutualInfo_add,
        Measure.fst_map_prodMk₀ hV hZ, Measure.snd_map_prodMk₀ hV hZ,
        klDiv_self, klDiv_self, add_zero, add_zero]
  exact hkl_lhs.symm.trans hkl_rhs

/-- **Stepwise feedback mutual information decomposition**: in any feedback process across $\kappa$,
$I(W; Y^k) + I((W, Y^k); Y_{k+1}) = I(W; Y^{k+1}) + I(Y^k; Y_{k+1})$ for all $k < n$. -/
theorem IsFeedbackProcess.mutualInfoRV_prefix_step_eq [MeasurableSpace Ω] [MeasurableSpace W']
    [MeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X' Y'} {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) (k : ℕ) (hk : k + 1 ≤ n) :
    mutualInfoRV W (prefixTake k (Nat.le_of_succ_le hk) ∘ outputTuple Y) P +
        mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨k, hk⟩ ω)) (Y ⟨k, hk⟩) P =
      mutualInfoRV W (prefixTake (k + 1) hk ∘ outputTuple Y) P +
        mutualInfoRV (outputPrefix Y ⟨k, hk⟩) (Y ⟨k, hk⟩) P := by
  obtain ⟨hW, _, hY, _⟩ := hFB
  have hY_tup : AEMeasurable (outputTuple Y) P := aemeasurable_pi_iff.2 hY
  have hY_pre : AEMeasurable (outputPrefix Y ⟨k, hk⟩) P :=
    (measurable_prefixTake k (Nat.le_of_succ_le hk)).comp_aemeasurable hY_tup
  have hsnoc : mutualInfoRV W (fun ω ↦ (outputPrefix Y ⟨k, hk⟩ ω, Y ⟨k, hk⟩ ω)) P =
      mutualInfoRV W (prefixTake (k + 1) hk ∘ outputTuple Y) P := by
    let e := prefixSnocEquiv Y' k
    let μ₀ : Measure (W' × (Fin (k + 1) → Y')) :=
      P.map fun ω ↦ (W ω, (prefixTake (k + 1) hk ∘ outputTuple Y) ω)
    have : IsProbabilityMeasure μ₀ :=
      (Measure.isProbabilityMeasure_map_iff
        (hW.prodMk ((measurable_prefixTake (k + 1) hk).comp_aemeasurable hY_tup))).2 inferInstance
    have : IsProbabilityMeasure (μ₀.map (Prod.map id e)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_id.prodMap e.measurable).aemeasurable).2 inferInstance
    rw [mutualInfoRV_def, mutualInfoRV_def]
    change mutualInfo (P.map (Prod.map id e ∘
        fun ω ↦ (W ω, (prefixTake (k + 1) hk ∘ outputTuple Y) ω))) = mutualInfo μ₀
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap e.measurable).aemeasurable
      (hW.prodMk ((measurable_prefixTake (k + 1) hk).comp_aemeasurable hY_tup))]
    refine le_antisymm
      (InformationTheory.mutualInfo_map_prodMap_le μ₀ measurable_id e.measurable) ?_
    have hback : (μ₀.map (Prod.map id e)).map (Prod.map id e.symm) = μ₀ := by
      rw [Measure.map_map (measurable_id.prodMap e.symm.measurable)
        (measurable_id.prodMap e.measurable)]
      have hid : Prod.map (id : W' → W') e.symm ∘ Prod.map id e = id := by
        ext ⟨w, ys⟩ <;> simp
      rw [hid, Measure.map_id]
    calc mutualInfo μ₀
        = mutualInfo ((μ₀.map (Prod.map id e)).map (Prod.map id e.symm)) := by rw [hback]
      _ ≤ mutualInfo (μ₀.map (Prod.map id e)) :=
          InformationTheory.mutualInfo_map_prodMap_le _ measurable_id e.symm.measurable
  rw [← hsnoc]
  exact mutualInfoRV_add_mutualInfoRV_prod_eq hW hY_pre (hY ⟨k, hk⟩)

/-- **Prefix feedback capacity bound**: $I(W; Y^k) \le k \cdot C(\kappa)$ for every $k \le n$. -/
theorem IsFeedbackProcess.mutualInfoRV_prefix_le_mul_channelCapacity [MeasurableSpace Ω]
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) :
    ∀ k (hk : k ≤ n), mutualInfoRV W (prefixTake k hk ∘ outputTuple Y) P ≤
      (k : ℝ≥0∞) * channelCapacity κ := by
  have hY_tup : AEMeasurable (outputTuple Y) P := aemeasurable_pi_iff.2 hFB.2.2.1
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : (prefixTake 0 hk ∘ outputTuple Y) = fun _ ↦ (Fin.elim0 : Fin 0 → Y') := by
      ext ω i; exact Fin.elim0 i
    have hind : W ⟂ᵢ[P] (prefixTake 0 hk ∘ outputTuple Y) := by
      rw [h0]; exact indepFun_const_right W (Fin.elim0 : Fin 0 → Y')
    rw [(mutualInfoRV_eq_zero_iff_indepFun hFB.1
      ((measurable_prefixTake 0 hk).comp_aemeasurable hY_tup)).2 hind]
    simp
  | succ k ih =>
    intro hk
    have hstep := hFB.mutualInfoRV_prefix_step_eq k hk
    have hX_prob : IsProbabilityMeasure (P.map (X ⟨k, hk⟩)) :=
      (Measure.isProbabilityMeasure_map_iff (hFB.2.1 ⟨k, hk⟩)).2 inferInstance
    have hcap_k : mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨k, hk⟩ ω)) (Y ⟨k, hk⟩) P ≤
        channelCapacity κ := by
      refine (hFB.2.2.2 ⟨k, hk⟩).mutualInfoRV_le.trans ?_
      rw [(hFB.2.2.2 ⟨k, hk⟩).mutualInfoRV_right_eq]
      exact channelMutualInfo_le_channelCapacity κ (P.map (X ⟨k, hk⟩))
    have hle1 : mutualInfoRV W (prefixTake (k + 1) hk ∘ outputTuple Y) P ≤
        mutualInfoRV W (prefixTake k (Nat.le_of_succ_le hk) ∘ outputTuple Y) P +
          mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨k, hk⟩ ω)) (Y ⟨k, hk⟩) P :=
      le_self_add.trans_eq hstep.symm
    calc mutualInfoRV W (prefixTake (k + 1) hk ∘ outputTuple Y) P
        ≤ mutualInfoRV W (prefixTake k (Nat.le_of_succ_le hk) ∘ outputTuple Y) P +
            mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨k, hk⟩ ω)) (Y ⟨k, hk⟩) P := hle1
      _ ≤ (k : ℝ≥0∞) * channelCapacity κ + channelCapacity κ :=
          add_le_add (ih (Nat.le_of_succ_le hk)) hcap_k
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * channelCapacity κ := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- **Feedback capacity bound**: for every causal feedback communication process over $n$ channel
uses of $\kappa$, $I(W; Y^n) \le n \cdot C(\kappa)$. -/
theorem IsFeedbackProcess.mutualInfoRV_le_mul_channelCapacity [MeasurableSpace Ω]
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) :
    mutualInfoRV W (outputTuple Y) P ≤ (n : ℝ≥0∞) * channelCapacity κ := by
  have hself : prefixTake n le_rfl ∘ outputTuple Y = outputTuple Y := by ext ω i; rfl
  rw [← hself]
  exact hFB.mutualInfoRV_prefix_le_mul_channelCapacity n le_rfl

/-- **Input-constrained prefix feedback capacity bound**: if $P_{X_t} \in S$ at every step $t$,
then $I(W; Y^k) \le k \cdot C_S(\kappa)$ for every $k \le n$. -/
theorem IsFeedbackProcess.mutualInfoRV_prefix_le_mul_constrainedChannelCapacity [MeasurableSpace Ω]
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    {S : Set (Measure X')} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) (hS : ∀ t : Fin n, P.map (X t) ∈ S) :
    ∀ k (hk : k ≤ n), mutualInfoRV W (prefixTake k hk ∘ outputTuple Y) P ≤
      (k : ℝ≥0∞) * constrainedChannelCapacity S κ := by
  have hY_tup : AEMeasurable (outputTuple Y) P := aemeasurable_pi_iff.2 hFB.2.2.1
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : (prefixTake 0 hk ∘ outputTuple Y) = fun _ ↦ (Fin.elim0 : Fin 0 → Y') := by
      ext ω i; exact Fin.elim0 i
    have hind : W ⟂ᵢ[P] (prefixTake 0 hk ∘ outputTuple Y) := by
      rw [h0]; exact indepFun_const_right W (Fin.elim0 : Fin 0 → Y')
    rw [(mutualInfoRV_eq_zero_iff_indepFun hFB.1
      ((measurable_prefixTake 0 hk).comp_aemeasurable hY_tup)).2 hind]
    simp
  | succ k ih =>
    intro hk
    have hstep := hFB.mutualInfoRV_prefix_step_eq k hk
    have hX_prob : IsProbabilityMeasure (P.map (X ⟨k, hk⟩)) :=
      (Measure.isProbabilityMeasure_map_iff (hFB.2.1 ⟨k, hk⟩)).2 inferInstance
    have hcap_k : mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨k, hk⟩ ω)) (Y ⟨k, hk⟩) P ≤
        constrainedChannelCapacity S κ := by
      refine (hFB.2.2.2 ⟨k, hk⟩).mutualInfoRV_le.trans ?_
      rw [(hFB.2.2.2 ⟨k, hk⟩).mutualInfoRV_right_eq]
      exact channelMutualInfo_le_constrainedChannelCapacity κ (hS ⟨k, hk⟩)
    calc mutualInfoRV W (prefixTake (k + 1) hk ∘ outputTuple Y) P
        ≤ mutualInfoRV W (prefixTake k (Nat.le_of_succ_le hk) ∘ outputTuple Y) P +
            mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨k, hk⟩ ω)) (Y ⟨k, hk⟩) P :=
          le_self_add.trans_eq hstep.symm
      _ ≤ (k : ℝ≥0∞) * constrainedChannelCapacity S κ + constrainedChannelCapacity S κ :=
          add_le_add (ih (Nat.le_of_succ_le hk)) hcap_k
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * constrainedChannelCapacity S κ := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Input-constrained variant of `IsFeedbackProcess.mutualInfoRV_le_mul_channelCapacity`
(`\eqref{eq:info_C_def}`, line 201): if $P_{X_t} \in S$ at every step $t$, then
$I(W; Y^n) \le n \cdot C_S(\kappa)$. -/
theorem IsFeedbackProcess.mutualInfoRV_le_mul_constrainedChannelCapacity [MeasurableSpace Ω]
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    {S : Set (Measure X')} {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) (hS : ∀ t : Fin n, P.map (X t) ∈ S) :
    mutualInfoRV W (outputTuple Y) P ≤ (n : ℝ≥0∞) * constrainedChannelCapacity S κ := by
  have hself : prefixTake n le_rfl ∘ outputTuple Y = outputTuple Y := by ext ω i; rfl
  rw [← hself]
  exact hFB.mutualInfoRV_prefix_le_mul_constrainedChannelCapacity hS n le_rfl

/-- The set $\mathsf{\Phi}$ of causal measurable encoder sequences $(\varphi_t)_{t=1}^n$ maximizing
$I(W; Y^n)$ for a given source distribution $\mu_W$ and channel $\kappa$ (`\eqref{eq:opt_I}`). -/
@[expose] def infoMaxEncoders [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    (μW : Measure W') (κ : Kernel X' Y') (n : ℕ) : Set (EncoderSeq W' X' Y' n) :=
  {φ | ∃ hφ : IsMeasurableEncoderSeq φ,
    ∀ (φ' : EncoderSeq W' X' Y' n) (hφ' : IsMeasurableEncoderSeq φ'),
      mutualInfoRV (fun ω ↦ ω.1) (outputTuple fun t ω ↦ ω.2.2 t) (feedbackMeasure μW κ φ' hφ') ≤
        mutualInfoRV (fun ω ↦ ω.1) (outputTuple fun t ω ↦ ω.2.2 t) (feedbackMeasure μW κ φ hφ)}

theorem mem_infoMaxEncoders_iff [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    {μW : Measure W'} {κ : Kernel X' Y'} {n : ℕ} {φ : EncoderSeq W' X' Y' n} :
    φ ∈ infoMaxEncoders μW κ n ↔
      ∃ hφ : IsMeasurableEncoderSeq φ,
        ∀ (φ' : EncoderSeq W' X' Y' n) (hφ' : IsMeasurableEncoderSeq φ'),
          mutualInfoRV (fun ω ↦ ω.1) (outputTuple fun t ω ↦ ω.2.2 t)
            (feedbackMeasure μW κ φ' hφ') ≤
          mutualInfoRV (fun ω ↦ ω.1) (outputTuple fun t ω ↦ ω.2.2 t)
            (feedbackMeasure μW κ φ hφ) :=
  Iff.rfl

end ChainRuleAndCapacityBound

section TheoremsOneAndTwo

variable {Ω Z W' X' Y' : Type*}

private lemma indepFun_right_of_indepFun_left_channel [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace X'] [MeasurableSpace Y'] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X' Y'} [IsMarkovKernel κ] {fZ : Ω → Z} {fX : Ω → X'} {fY : Ω → Y'}
    (hM : IsChannelMarkovChain P κ fZ fX fY) (hind : fX ⟂ᵢ[P] fZ) :
    fY ⟂ᵢ[P] fZ := by
  obtain ⟨hfZ, hfX, hfY, htriple⟩ := isChannelMarkovChain_iff.1 hM
  have hZX : P.map (fun ω ↦ (fZ ω, fX ω)) = (P.map fZ).prod (P.map fX) :=
    (indepFun_iff_map_prod_eq_prod_map_map hfZ hfX).1 hind.symm
  let proj : (Z × X') × Y' → Z × Y' := fun q ↦ (q.1.1, q.2)
  have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hZY : P.map (fun ω ↦ (fZ ω, fY ω)) = (P.map fZ).prod (P.map fY) := by
    have hmap_triple : P.map (fun ω ↦ (fZ ω, fY ω)) =
        (P.map (fun ω ↦ ((fZ ω, fX ω), fY ω))).map proj :=
      (AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable ((hfZ.prodMk hfX).prodMk hfY)).symm
    rw [hmap_triple, htriple, hZX, hM.map_right]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    have : IsProbabilityMeasure (P.map fZ) :=
      (Measure.isProbabilityMeasure_map_iff hfZ).2 inferInstance
    have : IsProbabilityMeasure (P.map fX) :=
      (Measure.isProbabilityMeasure_map_iff hfX).2 inferInstance
    rw [Measure.map_apply hproj (hA.prod hB),
      show proj ⁻¹' (A ×ˢ B) = (A ×ˢ Set.univ) ×ˢ B by ext ⟨⟨_, _⟩, _⟩; simp [proj],
      Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hB,
      Measure.prod_prod, Measure.bind_apply hB κ.aemeasurable,
      ← lintegral_indicator (hA.prod MeasurableSet.univ)]
    change ∫⁻ p : Z × X', (A ×ˢ Set.univ).indicator (fun q : Z × X' ↦ κ q.2 B) p
        ∂(P.map fZ).prod (P.map fX) = _
    rw [MeasureTheory.lintegral_prod
      (fun p : Z × X' ↦ (A ×ˢ Set.univ).indicator (fun q : Z × X' ↦ κ q.2 B) p)
      (((Kernel.measurable_coe κ hB).comp measurable_snd).indicator
        (hA.prod MeasurableSet.univ)).aemeasurable]
    have hinner : ∀ z : Z,
        ∫⁻ x : X', (A ×ˢ Set.univ).indicator (fun q : Z × X' ↦ κ q.2 B) (z, x) ∂P.map fX =
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z * ∫⁻ x : X', κ x B ∂P.map fX := fun z ↦ by
      by_cases hz : z ∈ A
      · simp [hz]
      · simp [hz]
    simp_rw [hinner]
    rw [lintegral_mul_const _ ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA),
      lintegral_indicator hA]
    simp
  exact ((indepFun_iff_map_prod_eq_prod_map_map hfZ hfY).2 hZY).symm

private lemma IsFeedbackProcess.mutualInfoRV_eq_mul_of_sufficient [MeasurableSpace Ω]
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y)
    (hdet : ∃ φ : EncoderSeq W' X' Y' n, IsMeasurableEncoderSeq φ ∧
      ∀ t : Fin n, ∀ᵐ ω ∂P, X t ω = φ t (W ω, outputPrefix Y t ω))
    {c : ℝ≥0∞} (hc : ∀ t : Fin n, channelMutualInfo (P.map (X t)) κ = c)
    (hind : ∀ t : Fin n, X t ⟂ᵢ[P] outputPrefix Y t) :
    mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * c := by
  obtain ⟨φ, hφ_meas, hφ_ae⟩ := hdet
  have hY_tup : AEMeasurable (outputTuple Y) P := aemeasurable_pi_iff.2 hFB.2.2.1
  have hprefix : ∀ k (hk : k ≤ n), mutualInfoRV W (prefixTake k hk ∘ outputTuple Y) P =
      (k : ℝ≥0∞) * c := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (prefixTake 0 hk ∘ outputTuple Y) = fun _ ↦ (Fin.elim0 : Fin 0 → Y') := by
        ext ω i; exact Fin.elim0 i
      have hind0 : W ⟂ᵢ[P] (prefixTake 0 hk ∘ outputTuple Y) := by
        rw [h0]; exact indepFun_const_right W (Fin.elim0 : Fin 0 → Y')
      rw [(mutualInfoRV_eq_zero_iff_indepFun hFB.1
        ((measurable_prefixTake 0 hk).comp_aemeasurable hY_tup)).2 hind0]
      simp
    | succ k ih =>
      intro hk
      have hstep := hFB.mutualInfoRV_prefix_step_eq k hk
      have hM_pre : IsChannelMarkovChain P κ (outputPrefix Y ⟨k, hk⟩) (X ⟨k, hk⟩) (Y ⟨k, hk⟩) :=
        (hFB.2.2.2 ⟨k, hk⟩).comp_left measurable_snd
      have hind_Y : Y ⟨k, hk⟩ ⟂ᵢ[P] outputPrefix Y ⟨k, hk⟩ :=
        indepFun_right_of_indepFun_left_channel hM_pre (hind ⟨k, hk⟩)
      have hI_YY : mutualInfoRV (outputPrefix Y ⟨k, hk⟩) (Y ⟨k, hk⟩) P = 0 :=
        (mutualInfoRV_eq_zero_iff_indepFun
          ((measurable_prefixTake k (Nat.le_of_succ_le hk)).comp_aemeasurable hY_tup)
          (hFB.2.2.1 ⟨k, hk⟩)).2 hind_Y.symm
      have hI_XY : mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨k, hk⟩ ω)) (Y ⟨k, hk⟩) P = c := by
        rw [(hFB.2.2.2 ⟨k, hk⟩).mutualInfoRV_eq_of_ae_eq_comp (hφ_meas ⟨k, hk⟩) (hφ_ae ⟨k, hk⟩),
          (hFB.2.2.2 ⟨k, hk⟩).mutualInfoRV_right_eq]
        exact hc ⟨k, hk⟩
      rw [ih (Nat.le_of_succ_le hk), hI_XY, hI_YY, add_zero] at hstep
      rw [← hstep, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hself : prefixTake n le_rfl ∘ outputTuple Y = outputTuple Y := by ext ω i; rfl
  rw [← hself]
  exact hprefix n le_rfl

/-- **Theorem 1 (`\label{th:suff_info_max}`, Sufficiency for Information Maximization)**:
If a causal feedback process $(W, X^n, Y^n)$ across $\kappa$ satisfies for every step $t$:
1. $X_t = \varphi_t(W, Y^{t-1})$ a.s. for a measurable deterministic encoding map $\varphi_t$;
2. the marginal distribution of $X_t$ is capacity-achieving (`IsCapacityAchieving κ (P.map (X t))`);
3. $X_t$ is statistically independent of $Y^{t-1}$ (`X t ⟂ᵢ[P] outputPrefix Y t`);
then $I(W; Y^n)$ achieves the feedback capacity upper bound $n \cdot C(\kappa)$. -/
theorem IsFeedbackProcess.mutualInfoRV_eq_mul_channelCapacity_of_sufficient
    [MeasurableSpace Ω] [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y)
    (hdet : ∃ φ : EncoderSeq W' X' Y' n, IsMeasurableEncoderSeq φ ∧
      ∀ t : Fin n, ∀ᵐ ω ∂P, X t ω = φ t (W ω, outputPrefix Y t ω))
    (hcap : ∀ t : Fin n, IsCapacityAchieving κ (P.map (X t)))
    (hind : ∀ t : Fin n, X t ⟂ᵢ[P] outputPrefix Y t) :
    mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * channelCapacity κ :=
  hFB.mutualInfoRV_eq_mul_of_sufficient hdet
    (fun t ↦ (isCapacityAchieving_iff.1 (hcap t)).2) hind

/-- Input-constrained variant of Theorem 1 (`\label{th:suff_info_max}`, `\eqref{eq:info_C_def}`,
line 201): deterministic encoding, constrained capacity-achieving marginals
`IsConstrainedCapacityAchieving S κ (P.map (X t))`, and $X_t \perp Y^{t-1}$ imply
$I(W; Y^n) = n \cdot C_S(\kappa)$. -/
theorem IsFeedbackProcess.mutualInfoRV_eq_mul_constrainedChannelCapacity_of_sufficient
    [MeasurableSpace Ω] [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    [StandardBorelSpace Y'] {S : Set (Measure X')}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y)
    (hdet : ∃ φ : EncoderSeq W' X' Y' n, IsMeasurableEncoderSeq φ ∧
      ∀ t : Fin n, ∀ᵐ ω ∂P, X t ω = φ t (W ω, outputPrefix Y t ω))
    (hcap : ∀ t : Fin n, IsConstrainedCapacityAchieving S κ (P.map (X t)))
    (hind : ∀ t : Fin n, X t ⟂ᵢ[P] outputPrefix Y t) :
    mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * constrainedChannelCapacity S κ :=
  hFB.mutualInfoRV_eq_mul_of_sufficient hdet
    (fun t ↦ (isConstrainedCapacityAchieving_iff.1 (hcap t)).2.2) hind

/-- Any causal measurable encoder sequence satisfying the three conditions of Theorem 1 belongs to
the information-maximizing encoder set $\mathsf{\Phi}$ (`\eqref{eq:opt_I}`). -/
theorem mem_infoMaxEncoders_of_sufficient [MeasurableSpace W'] [MeasurableSpace X']
    [MeasurableEq X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    (μW : Measure W') [IsProbabilityMeasure μW] (κ : Kernel X' Y') [IsMarkovKernel κ] {n : ℕ}
    (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ)
    (hcap : ∀ t : Fin n, IsCapacityAchieving κ
      ((feedbackMeasure μW κ φ hφ).map fun ω ↦ ω.2.1 t))
    (hind : ∀ t : Fin n, (fun ω ↦ ω.2.1 t) ⟂ᵢ[feedbackMeasure μW κ φ hφ]
      outputPrefix (fun i ω ↦ ω.2.2 i) t) :
    φ ∈ infoMaxEncoders μW κ n := by
  refine ⟨hφ, fun φ' hφ' ↦ ?_⟩
  have hFB := (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ hφ).1
  have hFB' := (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ' hφ').1
  have hopt := hFB.mutualInfoRV_eq_mul_channelCapacity_of_sufficient
    ⟨φ, hφ, (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ hφ).2.2⟩ hcap hind
  exact hFB'.mutualInfoRV_le_mul_channelCapacity.trans_eq hopt.symm

private lemma IsFeedbackProcess.prefix_step_eq_of_eq_mul [MeasurableSpace Ω] [MeasurableSpace W']
    [MeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X' Y'} {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) {c : ℝ≥0∞} (hc_fin : c ≠ ∞)
    (hcap_step : ∀ t : Fin n,
      mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y t ω)) (Y t) P ≤ c)
    (hprefix_le : ∀ k (hk : k ≤ n),
      mutualInfoRV W (prefixTake k hk ∘ outputTuple Y) P ≤ (k : ℝ≥0∞) * c)
    (hmax : mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * c) :
    ∀ t : Fin n,
      mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y t ω)) (Y t) P = c ∧
        mutualInfoRV (outputPrefix Y t) (Y t) P = 0 := by
  have htake_congr : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n), k₁ = k₂ →
      mutualInfoRV W (prefixTake k₁ hk₁ ∘ outputTuple Y) P =
        mutualInfoRV W (prefixTake k₂ hk₂ ∘ outputTuple Y) P := by
    rintro k₁ _ hk₁ hk₂ rfl; rfl
  have hprefix_eq : ∀ k (hk : k ≤ n),
      mutualInfoRV W (prefixTake k hk ∘ outputTuple Y) P = (k : ℝ≥0∞) * c := by
    have hdown : ∀ d (hd : d ≤ n),
        mutualInfoRV W (prefixTake (n - d) (Nat.sub_le n d) ∘ outputTuple Y) P =
          ((n - d : ℕ) : ℝ≥0∞) * c := by
      intro d
      induction d with
      | zero =>
        intro _
        have hself : prefixTake (n - 0) (Nat.sub_le n 0) ∘ outputTuple Y = outputTuple Y := by
          ext ω i; rfl
        rw [hself]; exact hmax
      | succ d ih =>
        intro hd
        have hlt : n - (d + 1) < n := by omega
        have hsucc_eq : n - (d + 1) + 1 = n - d := by omega
        have hstep := hFB.mutualInfoRV_prefix_step_eq (n - (d + 1)) (by omega)
        have hcap_k := hcap_step ⟨n - (d + 1), hlt⟩
        have h_prev_le := hprefix_le (n - (d + 1)) (by omega)
        have h_rhs_eq : mutualInfoRV W (prefixTake (n - (d + 1) + 1) (by omega) ∘ outputTuple Y) P =
            ((n - d : ℕ) : ℝ≥0∞) * c :=
          (htake_congr _ _ hsucc_eq).trans (ih (Nat.le_of_succ_le hd))
        have h_sum_eq : mutualInfoRV W (prefixTake (n - (d + 1)) (by omega) ∘ outputTuple Y) P +
            mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨n - (d + 1), hlt⟩ ω))
              (Y ⟨n - (d + 1), hlt⟩) P =
            ((n - d : ℕ) : ℝ≥0∞) * c +
              mutualInfoRV (outputPrefix Y ⟨n - (d + 1), hlt⟩) (Y ⟨n - (d + 1), hlt⟩) P := by
          rw [hstep, h_rhs_eq]
        have h_ge : ((n - d : ℕ) : ℝ≥0∞) * c ≤
            mutualInfoRV W (prefixTake (n - (d + 1)) (by omega) ∘ outputTuple Y) P +
              mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨n - (d + 1), hlt⟩ ω))
                (Y ⟨n - (d + 1), hlt⟩) P :=
          le_self_add.trans_eq h_sum_eq.symm
        have h_le : mutualInfoRV W (prefixTake (n - (d + 1)) (by omega) ∘ outputTuple Y) P +
            mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨n - (d + 1), hlt⟩ ω))
              (Y ⟨n - (d + 1), hlt⟩) P ≤
            ((n - d : ℕ) : ℝ≥0∞) * c := by
          calc mutualInfoRV W (prefixTake (n - (d + 1)) (by omega) ∘ outputTuple Y) P +
                mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y ⟨n - (d + 1), hlt⟩ ω))
                  (Y ⟨n - (d + 1), hlt⟩) P
              ≤ ((n - (d + 1) : ℕ) : ℝ≥0∞) * c + c := add_le_add h_prev_le hcap_k
            _ = ((n - d : ℕ) : ℝ≥0∞) * c := by
                  rw [← hsucc_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have h_both := le_antisymm h_le h_ge
        by_contra hne
        have hlt1 : mutualInfoRV W (prefixTake (n - (d + 1)) (by omega) ∘ outputTuple Y) P <
            ((n - (d + 1) : ℕ) : ℝ≥0∞) * c := lt_of_le_of_ne h_prev_le hne
        have hstrict := ENNReal.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top hc_fin hcap_k) hlt1 hcap_k
        rw [← hsucc_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h_both
        exact hstrict.ne h_both
    intro k hk
    have hnk : n - (n - k) = k := Nat.sub_sub_self hk
    exact (htake_congr hk (Nat.sub_le n (n - k)) hnk.symm).trans
      ((hdown (n - k) (Nat.sub_le n k)).trans (by rw [hnk]))
  intro t
  have hstep := hFB.mutualInfoRV_prefix_step_eq t.1 t.2
  rw [hprefix_eq t.1 (Nat.le_of_succ_le t.2), hprefix_eq (t.1 + 1) t.2] at hstep
  have ht_fin : (t.1 : ℝ≥0∞) * c ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top t.1) hc_fin
  have h_mid : mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y t ω)) (Y t) P =
      c + mutualInfoRV (outputPrefix Y t) (Y t) P := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hstep
    conv_rhs at hstep => rw [add_assoc]
    simpa using (ENNReal.add_right_inj ht_fin).1 hstep
  have hI_YY : mutualInfoRV (outputPrefix Y t) (Y t) P = 0 := by
    have hle_c : c + mutualInfoRV (outputPrefix Y t) (Y t) P ≤ c + 0 := by
      rw [add_zero, ← h_mid]; exact hcap_step t
    exact le_antisymm ((ENNReal.add_le_add_iff_left hc_fin).1 hle_c) zero_le
  exact ⟨by rw [h_mid, hI_YY, add_zero], hI_YY⟩

/-- **Theorem 2 (`\label{th:nece_info_max}`, Necessity for Information Maximization, general
law-identifiable channel)**:
Suppose $\kappa$ has finite capacity $C(\kappa) < \infty$ and is law-identifiable
(`IsLawIdentifiableChannel κ`, hence injective). If a causal feedback process $(W, X^n, Y^n)$
satisfies $I(W; Y^n) = n \cdot C(\kappa)$, then for every step $t : \mathrm{Fin}\,n$:
1. $X_t$ is almost surely a deterministic measurable function $\varphi_t(W, Y^{t-1})$;
2. the marginal law $P_{X_t}$ achieves channel capacity (and equals any prescribed
   capacity-achieving input law $P_X^*$);
3. $X_t$ is statistically independent of $Y^{t-1}$. -/
theorem IsFeedbackProcess.necessary_of_mutualInfoRV_eq_mul_channelCapacity
    [MeasurableSpace Ω] [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    [StandardBorelSpace X'] [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) (hcap_fin : channelCapacity κ ≠ ∞)
    (hId : IsLawIdentifiableChannel κ)
    (hmax : mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * channelCapacity κ) :
    ∀ t : Fin n,
      (∃ φ_t : W' × (Fin t.1 → Y') → X', Measurable φ_t ∧
        ∀ᵐ ω ∂P, X t ω = φ_t (W ω, outputPrefix Y t ω)) ∧
      IsCapacityAchieving κ (P.map (X t)) ∧
      (∀ μ_star : Measure X', IsCapacityAchieving κ μ_star → P.map (X t) = μ_star) ∧
      (X t ⟂ᵢ[P] outputPrefix Y t) := by
  have hY_tup : AEMeasurable (outputTuple Y) P := aemeasurable_pi_iff.2 hFB.2.2.1
  have hInj : IsInjectiveChannel κ := hId.isInjectiveChannel
  have hcap_step : ∀ t : Fin n,
      mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y t ω)) (Y t) P ≤ channelCapacity κ := fun t ↦ by
    have : IsProbabilityMeasure (P.map (X t)) :=
      (Measure.isProbabilityMeasure_map_iff (hFB.2.1 t)).2 inferInstance
    refine (hFB.2.2.2 t).mutualInfoRV_le.trans ?_
    rw [(hFB.2.2.2 t).mutualInfoRV_right_eq]
    exact channelMutualInfo_le_channelCapacity κ (P.map (X t))
  have hstep_eq := hFB.prefix_step_eq_of_eq_mul hcap_fin hcap_step
    hFB.mutualInfoRV_prefix_le_mul_channelCapacity hmax
  intro t
  have hX_prob : IsProbabilityMeasure (P.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hFB.2.1 t)).2 inferInstance
  have hZY_le_XY : mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y t ω)) (Y t) P ≤
      mutualInfoRV (X t) (Y t) P :=
    (hFB.2.2.2 t).mutualInfoRV_le
  have hcap_t : mutualInfoRV (X t) (Y t) P ≤ channelCapacity κ := by
    rw [(hFB.2.2.2 t).mutualInfoRV_right_eq]
    exact channelMutualInfo_le_channelCapacity κ (P.map (X t))
  obtain ⟨hI_ZY, hI_YY⟩ := hstep_eq t
  have hI_XY : mutualInfoRV (X t) (Y t) P = channelCapacity κ :=
    le_antisymm hcap_t (hI_ZY ▸ hZY_le_XY)
  have hcap_ach : IsCapacityAchieving κ (P.map (X t)) :=
    isCapacityAchieving_iff.2 ⟨hX_prob, (hFB.2.2.2 t).mutualInfoRV_right_eq.symm.trans hI_XY⟩
  have hind_Y : Y t ⟂ᵢ[P] outputPrefix Y t :=
    ((mutualInfoRV_eq_zero_iff_indepFun
      ((measurable_prefixTake t.1 (Nat.le_of_succ_le t.2)).comp_aemeasurable hY_tup)
      (hFB.2.2.1 t)).1 hI_YY).symm
  have hind_X : X t ⟂ᵢ[P] outputPrefix Y t :=
    indepFun_left_of_indepFun_right_of_isLawIdentifiableChannel
      ((hFB.2.2.2 t).comp_left measurable_snd) hId hind_Y
  have hdet : ∃ φ_t : W' × (Fin t.1 → Y') → X', Measurable φ_t ∧
      ∀ᵐ ω ∂P, X t ω = φ_t (W ω, outputPrefix Y t ω) :=
    exists_eq_comp_ae_of_mutualInfoRV_eq (hFB.2.2.2 t) hInj (hI_XY.symm ▸ hcap_fin)
      (hI_ZY.trans hI_XY.symm)
  exact ⟨hdet, hcap_ach, fun μ_star hμ_star ↦
    eq_of_isCapacityAchieving_of_isLawIdentifiableChannel hId hcap_fin hcap_ach hμ_star, hind_X⟩

/-- **Input-constrained Theorem 2 (`\label{th:nece_info_max}`, `\eqref{eq:info_C_def}`)**:
if every step marginal lies in `S`, `constrainedChannelCapacity S κ < ∞`, $\kappa$ is
law-identifiable, and $I(W; Y^n) = n \cdot C_S(\kappa)$, then every step is almost surely
deterministic, constrained-capacity-achieving (and unique when `S` is convex), and independent of
past outputs $Y^{t-1}$. -/
theorem IsFeedbackProcess.necessary_of_mutualInfoRV_eq_mul_constrainedChannelCapacity
    [MeasurableSpace Ω] [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    [StandardBorelSpace X'] [StandardBorelSpace Y'] {S : Set (Measure X')}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) (hS : ∀ t : Fin n, P.map (X t) ∈ S)
    (hcap_fin : constrainedChannelCapacity S κ ≠ ∞) (hId : IsLawIdentifiableChannel κ)
    (hmax : mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * constrainedChannelCapacity S κ) :
    ∀ t : Fin n,
      (∃ φ_t : W' × (Fin t.1 → Y') → X', Measurable φ_t ∧
        ∀ᵐ ω ∂P, X t ω = φ_t (W ω, outputPrefix Y t ω)) ∧
      IsConstrainedCapacityAchieving S κ (P.map (X t)) ∧
      ((∀ ⦃μ₀ μ₁ : Measure X'⦄, μ₀ ∈ S → μ₁ ∈ S →
        IsProbabilityMeasure μ₀ → IsProbabilityMeasure μ₁ →
        ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → (a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁ ∈ S) →
        ∀ μ_star : Measure X',
          IsConstrainedCapacityAchieving S κ μ_star → P.map (X t) = μ_star) ∧
      (X t ⟂ᵢ[P] outputPrefix Y t) := by
  have hY_tup : AEMeasurable (outputTuple Y) P := aemeasurable_pi_iff.2 hFB.2.2.1
  have hInj : IsInjectiveChannel κ := hId.isInjectiveChannel
  have hcap_step : ∀ t : Fin n,
      mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y t ω)) (Y t) P ≤
        constrainedChannelCapacity S κ := fun t ↦ by
    have : IsProbabilityMeasure (P.map (X t)) :=
      (Measure.isProbabilityMeasure_map_iff (hFB.2.1 t)).2 inferInstance
    refine (hFB.2.2.2 t).mutualInfoRV_le.trans ?_
    rw [(hFB.2.2.2 t).mutualInfoRV_right_eq]
    exact channelMutualInfo_le_constrainedChannelCapacity κ (hS t)
  have hstep_eq := hFB.prefix_step_eq_of_eq_mul hcap_fin hcap_step
    (hFB.mutualInfoRV_prefix_le_mul_constrainedChannelCapacity hS) hmax
  intro t
  have hX_prob : IsProbabilityMeasure (P.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hFB.2.1 t)).2 inferInstance
  have hZY_le_XY : mutualInfoRV (fun ω ↦ (W ω, outputPrefix Y t ω)) (Y t) P ≤
      mutualInfoRV (X t) (Y t) P :=
    (hFB.2.2.2 t).mutualInfoRV_le
  have hcap_t : mutualInfoRV (X t) (Y t) P ≤ constrainedChannelCapacity S κ := by
    rw [(hFB.2.2.2 t).mutualInfoRV_right_eq]
    exact channelMutualInfo_le_constrainedChannelCapacity κ (hS t)
  obtain ⟨hI_ZY, hI_YY⟩ := hstep_eq t
  have hI_XY : mutualInfoRV (X t) (Y t) P = constrainedChannelCapacity S κ :=
    le_antisymm hcap_t (hI_ZY ▸ hZY_le_XY)
  have hcap_ach : IsConstrainedCapacityAchieving S κ (P.map (X t)) :=
    isConstrainedCapacityAchieving_iff.2
      ⟨hS t, hX_prob, (hFB.2.2.2 t).mutualInfoRV_right_eq.symm.trans hI_XY⟩
  have hind_Y : Y t ⟂ᵢ[P] outputPrefix Y t :=
    ((mutualInfoRV_eq_zero_iff_indepFun
      ((measurable_prefixTake t.1 (Nat.le_of_succ_le t.2)).comp_aemeasurable hY_tup)
      (hFB.2.2.1 t)).1 hI_YY).symm
  have hind_X : X t ⟂ᵢ[P] outputPrefix Y t :=
    indepFun_left_of_indepFun_right_of_isLawIdentifiableChannel
      ((hFB.2.2.2 t).comp_left measurable_snd) hId hind_Y
  have hdet : ∃ φ_t : W' × (Fin t.1 → Y') → X', Measurable φ_t ∧
      ∀ᵐ ω ∂P, X t ω = φ_t (W ω, outputPrefix Y t ω) :=
    exists_eq_comp_ae_of_mutualInfoRV_eq (hFB.2.2.2 t) hInj (hI_XY.symm ▸ hcap_fin)
      (hI_ZY.trans hI_XY.symm)
  exact ⟨hdet, hcap_ach, fun hS_conv μ_star hμ_star ↦
    eq_of_isConstrainedCapacityAchieving_of_isLawIdentifiableChannel
      hS_conv hId hcap_fin hcap_ach hμ_star, hind_X⟩

/-- Finite-input specialization of Theorem 2 (`\label{th:nece_info_max}`): on any finite
discrete input alphabet $X'$, `IsInputIdentifiableChannel κ` gives `IsLawIdentifiableChannel κ`
and `channelCapacity κ ≠ ∞` holds automatically, so $I(W; Y^n) = n \cdot C(\kappa)$ implies all
three optimality conditions. -/
theorem IsFeedbackProcess.necessary_of_mutualInfoRV_eq_mul_channelCapacity_fintype
    [MeasurableSpace Ω] [MeasurableSpace W'] [Finite X'] [MeasurableSpace X']
    [DiscreteMeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) (hId : IsInputIdentifiableChannel κ)
    (hmax : mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * channelCapacity κ) :
    ∀ t : Fin n,
      (∃ φ_t : W' × (Fin t.1 → Y') → X', Measurable φ_t ∧
        ∀ᵐ ω ∂P, X t ω = φ_t (W ω, outputPrefix Y t ω)) ∧
      IsCapacityAchieving κ (P.map (X t)) ∧
      (∀ μ_star : Measure X', IsCapacityAchieving κ μ_star → P.map (X t) = μ_star) ∧
      (X t ⟂ᵢ[P] outputPrefix Y t) :=
  hFB.necessary_of_mutualInfoRV_eq_mul_channelCapacity (channelCapacity_ne_top κ)
    (isLawIdentifiableChannel_iff_isInputIdentifiableChannel.2 hId) hmax

/-- Full characterization (Theorems 1 and 2 combined) on general law-identifiable channels of finite
capacity: $I(W; Y^n) = n \cdot C(\kappa)$ holds if and only if at every step $t$, $X_t$ is almost
surely a deterministic measurable function of $(W, Y^{t-1})$ with capacity-achieving input
distribution independent of $Y^{t-1}$. -/
theorem IsFeedbackProcess.iff_mutualInfoRV_eq_mul_channelCapacity_of_isLawIdentifiableChannel
    [MeasurableSpace Ω] [MeasurableSpace W'] [MeasurableSpace X'] [StandardBorelSpace X']
    [MeasurableSpace Y'] [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) (hcap_fin : channelCapacity κ ≠ ∞)
    (hId : IsLawIdentifiableChannel κ) :
    mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * channelCapacity κ ↔
      (∀ t : Fin n,
        (∃ φ_t : W' × (Fin t.1 → Y') → X', Measurable φ_t ∧
          ∀ᵐ ω ∂P, X t ω = φ_t (W ω, outputPrefix Y t ω)) ∧
        IsCapacityAchieving κ (P.map (X t)) ∧
        (X t ⟂ᵢ[P] outputPrefix Y t)) := by
  refine ⟨fun hmax t ↦ ?_, fun hcond ↦ ?_⟩
  · obtain ⟨h1, h2, _, h3⟩ :=
      hFB.necessary_of_mutualInfoRV_eq_mul_channelCapacity hcap_fin hId hmax t
    exact ⟨h1, h2, h3⟩
  · choose φ hφ_meas hφ_ae using fun t ↦ (hcond t).1
    exact hFB.mutualInfoRV_eq_mul_channelCapacity_of_sufficient
      ⟨φ, hφ_meas, hφ_ae⟩ (fun t ↦ (hcond t).2.1) (fun t ↦ (hcond t).2.2)

/-- Full characterization (Theorems 1 and 2 combined) on finite-input input-identifiable channels:
$I(W; Y^n) = n \cdot C(\kappa)$ holds if and only if at every step $t$, $X_t$ is almost surely a
deterministic measurable function of $(W, Y^{t-1})$ with capacity-achieving input distribution
independent of $Y^{t-1}$. -/
theorem IsFeedbackProcess.iff_mutualInfoRV_eq_mul_channelCapacity_of_isInputIdentifiableChannel
    [MeasurableSpace Ω] [MeasurableSpace W'] [Finite X'] [MeasurableSpace X']
    [DiscreteMeasurableSpace X'] [MeasurableSpace Y'] [StandardBorelSpace Y']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X' Y'} [IsMarkovKernel κ] {n : ℕ}
    {W : Ω → W'} {X : Fin n → Ω → X'} {Y : Fin n → Ω → Y'}
    (hFB : IsFeedbackProcess P κ W X Y) (hId : IsInputIdentifiableChannel κ) :
    mutualInfoRV W (outputTuple Y) P = (n : ℝ≥0∞) * channelCapacity κ ↔
      (∀ t : Fin n,
        (∃ φ_t : W' × (Fin t.1 → Y') → X', Measurable φ_t ∧
          ∀ᵐ ω ∂P, X t ω = φ_t (W ω, outputPrefix Y t ω)) ∧
        IsCapacityAchieving κ (P.map (X t)) ∧
        (X t ⟂ᵢ[P] outputPrefix Y t)) :=
  hFB.iff_mutualInfoRV_eq_mul_channelCapacity_of_isLawIdentifiableChannel
    (channelCapacity_ne_top κ) (isLawIdentifiableChannel_iff_isInputIdentifiableChannel.2 hId)

end TheoremsOneAndTwo

end Papers.arxiv_2606_09698

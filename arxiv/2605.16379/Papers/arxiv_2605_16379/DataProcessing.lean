module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Li, Zhengqi Sun, Xiaotie Deng, "An
   Information-Theoretic Criterion for Efficient Data Synthesis", arXiv:2605.16379 (v1),
   https://arxiv.org/abs/2605.16379v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16379.Defs

/-!
# Closed-Loop and Open-Loop Data Processing Inequalities for Synthetic Data

Formalization of Section 3 (`sections/theory.tex`) of Hanyu Li, Zhengqi Sun, and Xiaotie Deng,
*An Information-Theoretic Criterion for Efficient Data Synthesis* (`arXiv:2605.16379v1`), proving
every result using standard Lean axioms.

## Main declarations

- Section 3.1 (Closed-loop DPI & internal randomness): `mutualInfoRV_prod_chainRule_left`,
  `mutualInfoRV_prod_chainRule_right`, `mutualInfoRV_add_condMutualInfoRV_eq`,
  `IsInformationClosed.mutualInfoRV_le`, `IsInformationClosed.toReal_mutualInfoRV_eq_sub`,
  `IsInformationClosed.mutualInfoRV_lt_of_pos`,
  `mutualInfoRV_prod_noise_eq_of_condMutualInfoRV_eq_zero`,
  `mutualInfoRV_prod_noise_eq_of_indepFun`, `isInformationClosed_of_comp_indepFun`.
- Section 3.2 (Self-training loops): `IsClosedSelfTrainingChain.mutualInfoRV_succ_le`,
  `IsClosedSelfTrainingChain.mutualInfoRV_antitone`,
  `IsClosedSelfTrainingChain.mutualInfoRV_lt_succ_of_pos`,
  `isClosedSelfTrainingChain_of_indepFun_recursion`.
- Sections 3.3–3.4 (Open-loop DPI): `isOpenPipelineMarkov_of_comp_noise_of_indepFun`,
  `IsOpenPipelineMarkov.mutualInfoRV_le_prod`, `IsOpenPipelineMarkov.mutualInfoRV_le_add`,
  `IsOpenPipelineMarkov.isInformationOpen_of_mutualInfoRV_lt`,
  `iterativeOpenPipeline_mutualInfoRV_succ_le`.
- Section 3.5 (RFT, RLVR, witnesses): `rftAcceptedPMF_mem_support_iff`,
  `rftAcceptedPMF_accept_pos_norm`, `sum_mul_rlvrAdvantage_eq_sum_mul_reward`,
  `sum_mul_rlvrAdvantage_mean_baseline_eq_zero`, `exists_closedLoop_strict_loss_witness`,
  `exists_closedSelfTrainingChain_witness`, `exists_openLoop_information_gain_witness`.

## Source correspondence

`sections/theory.tex` (lines 14–33, 38–52, 59–88, 106–116).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_16379

section ClosedLoopDPI

private lemma mutualInfoRV_prod_swap_right
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {X : Ω → α} {D : Ω → γ} {Z : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hD : AEMeasurable D P)
    (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ (D ω, Z ω)) P = mutualInfoRV X (fun ω ↦ (Z ω, D ω)) P :=
  le_antisymm
    (by simpa [Function.comp_def] using
      mutualInfoRV_comp_le hX (hZ.prodMk hD) measurable_id measurable_swap)
    (by simpa [Function.comp_def] using
      mutualInfoRV_comp_le hX (hD.prodMk hZ) measurable_id measurable_swap)

section GeneralCodomain

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] {X : Ω → α} {Z : Ω → β} {D : Ω → γ}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Chain rule $I_P(X; (D, Z)) = I_P(X; D) + I_P(X; Z \mid D)$ with `[MeasurableSpace γ]`. -/
theorem mutualInfoRV_prod_chainRule_left
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P) :
    mutualInfoRV X (fun ω ↦ (D ω, Z ω)) P = mutualInfoRV X D P + condMutualInfoRV X Z D P :=
  mutualInfoRV_prod_right_eq_add_condMutualInfoRV hX hZ hD

/-- **Closed-loop DPI**: `IsInformationClosed X Z D P` implies $I_P(X; Z) \le I_P(X; D)$ with
only `[MeasurableSpace γ]` on `D`'s codomain. -/
theorem IsInformationClosed.mutualInfoRV_le (h : IsInformationClosed X Z D P)
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P) :
    mutualInfoRV X Z P ≤ mutualInfoRV X D P := by
  have hdpi : mutualInfoRV X Z P ≤ mutualInfoRV X (fun ω ↦ (D ω, Z ω)) P := by
    simpa [Function.comp_def] using
      mutualInfoRV_comp_le hX (hD.prodMk hZ) measurable_id measurable_snd
  exact hdpi.trans_eq <| by
    rw [mutualInfoRV_prod_chainRule_left hX hZ hD, (isInformationClosed_iff ..).mp h, add_zero]

/-- Under `IsInformationClosed X Z D P`, $I_P(X; D) < \infty$ implies $I_P(X; Z) < \infty$. -/
theorem IsInformationClosed.mutualInfoRV_ne_top (h : IsInformationClosed X Z D P)
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P)
    (hfin : mutualInfoRV X D P ≠ ∞) : mutualInfoRV X Z P ≠ ∞ :=
  ne_top_of_le_ne_top hfin (h.mutualInfoRV_le hX hZ hD)

end GeneralCodomain

/-- Symmetric chain rule expanding $I_P(X; (D, Z)) = I_P(X; Z) + I_P(X; D \mid Z)$. -/
theorem mutualInfoRV_prod_chainRule_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Z : Ω → β} {D : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P) :
    mutualInfoRV X (fun ω ↦ (D ω, Z ω)) P = mutualInfoRV X Z P + condMutualInfoRV X D Z P := by
  rw [mutualInfoRV_prod_swap_right hX hD hZ]
  exact mutualInfoRV_prod_right_eq_add_condMutualInfoRV hX hD hZ

section StandardBorelCodomain

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
  {X : Ω → α} {Z : Ω → β} {D : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Equality $I_P(X; D) + I_P(X; Z \mid D) = I_P(X; Z) + I_P(X; D \mid Z)$. -/
theorem mutualInfoRV_add_condMutualInfoRV_eq
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P) :
    mutualInfoRV X D P + condMutualInfoRV X Z D P =
      mutualInfoRV X Z P + condMutualInfoRV X D Z P :=
  (mutualInfoRV_prod_chainRule_left hX hZ hD).symm.trans
    (mutualInfoRV_prod_chainRule_right hX hZ hD)

/-- Under `IsInformationClosed X Z D P`, $I_P(X; Z) + I_P(X; D \mid Z) = I_P(X; D)$. -/
theorem IsInformationClosed.mutualInfoRV_add_eq (h : IsInformationClosed X Z D P)
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P) :
    mutualInfoRV X Z P + condMutualInfoRV X D Z P = mutualInfoRV X D P := by
  rw [← mutualInfoRV_add_condMutualInfoRV_eq hX hZ hD, (isInformationClosed_iff ..).mp h,
    add_zero]

/-- Under `IsInformationClosed X Z D P`, $I_P(X; D) < \infty$ gives
$I_P(X; D \mid Z) < \infty$. -/
theorem IsInformationClosed.condMutualInfoRV_ne_top (h : IsInformationClosed X Z D P)
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P)
    (hfin : mutualInfoRV X D P ≠ ∞) : condMutualInfoRV X D Z P ≠ ∞ :=
  ne_top_of_le_ne_top hfin (le_add_self.trans_eq (h.mutualInfoRV_add_eq hX hZ hD))

/-- Real-valued exact loss identity $I_P(X; Z) = I_P(X; D) - I_P(X; D \mid Z)$. -/
theorem IsInformationClosed.toReal_mutualInfoRV_eq_sub (h : IsInformationClosed X Z D P)
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P)
    (hfin : mutualInfoRV X D P ≠ ∞) :
    (mutualInfoRV X Z P).toReal =
      (mutualInfoRV X D P).toReal - (condMutualInfoRV X D Z P).toReal := by
  have hadd := congrArg ENNReal.toReal (h.mutualInfoRV_add_eq hX hZ hD)
  rw [ENNReal.toReal_add (h.mutualInfoRV_ne_top hX hZ hD hfin)
    (h.condMutualInfoRV_ne_top hX hZ hD hfin)] at hadd
  exact eq_sub_of_add_eq hadd

/-- Strict information loss: $I_P(X; D \mid Z) > 0$ and $I_P(X; D) < \infty$ imply
$I_P(X; Z) < I_P(X; D)$. -/
theorem IsInformationClosed.mutualInfoRV_lt_of_pos (h : IsInformationClosed X Z D P)
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P)
    (hpos : 0 < condMutualInfoRV X D Z P) (hfin : mutualInfoRV X D P ≠ ∞) :
    mutualInfoRV X Z P < mutualInfoRV X D P := by
  rw [← h.mutualInfoRV_add_eq hX hZ hD]
  exact ENNReal.lt_add_right (h.mutualInfoRV_ne_top hX hZ hD hfin) hpos.ne'

end StandardBorelCodomain

end ClosedLoopDPI

section InternalRandomness

variable {Ω α γ η : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace γ]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- If $I_P(X; R \mid D) = 0$, then $I_P(X; (D, R)) = I_P(X; D)$. -/
theorem mutualInfoRV_prod_noise_eq_of_condMutualInfoRV_eq_zero
    [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    {X : Ω → α} {D : Ω → γ} {R : Ω → η} (hX : AEMeasurable X P) (hD : AEMeasurable D P)
    (hR : AEMeasurable R P) (hzero : condMutualInfoRV X R D P = 0) :
    mutualInfoRV X (fun ω ↦ (D ω, R ω)) P = mutualInfoRV X D P := by
  rw [mutualInfoRV_prod_right_eq_add_condMutualInfoRV hX hR hD, hzero, add_zero]

/-- If $R \perp_P (X, D)$, then $I_P(X; R \mid D) = 0$ and $I_P(X; (D, R)) = I_P(X; D)$. -/
theorem mutualInfoRV_prod_noise_eq_of_indepFun
    [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    {X : Ω → α} {D : Ω → γ} {R : Ω → η} (hX : AEMeasurable X P) (hD : AEMeasurable D P)
    (hR : AEMeasurable R P) (hind : R ⟂ᵢ[P] fun ω ↦ (X ω, D ω)) :
    condMutualInfoRV X R D P = 0 ∧
      mutualInfoRV X (fun ω ↦ (D ω, R ω)) P = mutualInfoRV X D P :=
  have hzero := condMutualInfoRV_eq_zero_of_indepFun_of_comp hX hD hR measurable_snd hind
  ⟨hzero, mutualInfoRV_prod_noise_eq_of_condMutualInfoRV_eq_zero hX hD hR hzero⟩

/-- If $Z = f_{\mathrm{train}}(D, R)$ and $I_P(X; R \mid D) = 0$, then
`IsInformationClosed X Z D P` and $I_P(X; Z) \le I_P(X; D)$. -/
theorem isInformationClosed_of_comp_noise_of_condMutualInfoRV_eq_zero
    {β : Type*} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    {X : Ω → α} {Z : Ω → β} {D : Ω → γ} {R : Ω → η} {f_train : γ × η → β}
    (hX : AEMeasurable X P) (hD : AEMeasurable D P) (hR : AEMeasurable R P)
    (hf : Measurable f_train) (hZ : ∀ ω, Z ω = f_train (D ω, R ω))
    (hzero : condMutualInfoRV X R D P = 0) :
    IsInformationClosed X Z D P ∧ mutualInfoRV X Z P ≤ mutualInfoRV X D P := by
  have hZ_eq : Z = fun ω ↦ (f_train ∘ Prod.swap) (R ω, D ω) := funext hZ
  have hclosed : IsInformationClosed X Z D P :=
    (isInformationClosed_iff ..).mpr (le_antisymm
      ((hZ_eq ▸ condMutualInfoRV_comp_right_le hX hR hD (hf.comp measurable_swap)).trans_eq hzero)
      zero_le)
  exact ⟨hclosed, hclosed.mutualInfoRV_le hX
    (hZ_eq ▸ (hf.comp measurable_swap).comp_aemeasurable (hR.prodMk hD)) hD⟩

/-- If $Z = f_{\mathrm{train}}(D, R)$ with $R \perp_P (X, D)$, then `IsInformationClosed X Z D P`
and $I_P(X; Z) \le I_P(X; D)$, requiring only `[MeasurableSpace η]` on `R`. -/
theorem isInformationClosed_of_comp_indepFun
    {β : Type*} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace η]
    {X : Ω → α} {Z : Ω → β} {D : Ω → γ} {R : Ω → η} {f_train : γ × η → β}
    (hX : AEMeasurable X P) (hD : AEMeasurable D P) (hR : AEMeasurable R P)
    (hf : Measurable f_train) (hZ : ∀ ω, Z ω = f_train (D ω, R ω))
    (hind : R ⟂ᵢ[P] fun ω ↦ (X ω, D ω)) :
    IsInformationClosed X Z D P ∧ mutualInfoRV X Z P ≤ mutualInfoRV X D P := by
  have hZ_eq : Z = fun ω ↦ f_train (D ω, R ω) := funext hZ
  have hclosed : IsInformationClosed X Z D P :=
    (isInformationClosed_iff ..).mpr
      (hZ_eq ▸ condMutualInfoRV_eq_zero_of_indepFun_of_comp hX hD hR hf hind)
  exact ⟨hclosed, hclosed.mutualInfoRV_le hX (hZ_eq ▸ hf.comp_aemeasurable (hD.prodMk hR)) hD⟩

/-- If `X → (D, R) → Z` is information-closed and $I_P(X; R \mid D) = 0$, then
$I_P(X; Z) \le I_P(X; D)$. -/
theorem mutualInfoRV_le_of_isInformationClosed_prod_noise
    {β : Type*} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    {X : Ω → α} {Z : Ω → β} {D : Ω → γ} {R : Ω → η}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hD : AEMeasurable D P)
    (hR : AEMeasurable R P) (hclosed : IsInformationClosed X Z (fun ω ↦ (D ω, R ω)) P)
    (hzero : condMutualInfoRV X R D P = 0) : mutualInfoRV X Z P ≤ mutualInfoRV X D P :=
  (hclosed.mutualInfoRV_le hX hZ (hD.prodMk hR)).trans_eq
    (mutualInfoRV_prod_noise_eq_of_condMutualInfoRV_eq_zero hX hD hR hzero)

end InternalRandomness

section SelfTrainingLoops

variable {Ω α β δ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
  {X : Ω → α} {Z : ℕ → Ω → β} {D_syn : ℕ → Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- In a closed self-training chain, $I_P(X; D^{\mathrm{syn}}_t) \le I_P(X; Z_t)$. -/
theorem IsClosedSelfTrainingChain.mutualInfoRV_syn_le
    (h : IsClosedSelfTrainingChain X Z D_syn P) (hX : AEMeasurable X P) {t : ℕ}
    (hZt : AEMeasurable (Z t) P) (hDt : AEMeasurable (D_syn t) P) :
    mutualInfoRV X (D_syn t) P ≤ mutualInfoRV X (Z t) P :=
  IsInformationClosed.mutualInfoRV_le
    ((isInformationClosed_iff ..).mpr ((isClosedSelfTrainingChain_iff ..).mp h t).1) hX hDt hZt

/-- In a closed self-training chain, $I_P(X; Z_{t+1}) \le I_P(X; D^{\mathrm{syn}}_t)$. -/
theorem IsClosedSelfTrainingChain.mutualInfoRV_succ_le_syn
    (h : IsClosedSelfTrainingChain X Z D_syn P) (hX : AEMeasurable X P) {t : ℕ}
    (hDt : AEMeasurable (D_syn t) P) (hZt1 : AEMeasurable (Z (t + 1)) P) :
    mutualInfoRV X (Z (t + 1)) P ≤ mutualInfoRV X (D_syn t) P :=
  IsInformationClosed.mutualInfoRV_le
    ((isInformationClosed_iff ..).mpr ((isClosedSelfTrainingChain_iff ..).mp h t).2) hX hZt1 hDt

/-- **Single-step closed-loop monotonicity**: $I_P(X; Z_{t+1}) \le I_P(X; Z_t)$. -/
theorem IsClosedSelfTrainingChain.mutualInfoRV_succ_le
    (h : IsClosedSelfTrainingChain X Z D_syn P) (hX : AEMeasurable X P) {t : ℕ}
    (hZt : AEMeasurable (Z t) P) (hDt : AEMeasurable (D_syn t) P)
    (hZt1 : AEMeasurable (Z (t + 1)) P) : mutualInfoRV X (Z (t + 1)) P ≤ mutualInfoRV X (Z t) P :=
  (h.mutualInfoRV_succ_le_syn hX hDt hZt1).trans (h.mutualInfoRV_syn_le hX hZt hDt)

/-- **Closed-loop self-training monotonicity**: $t \mapsto I_P(X; Z_t)$ is antitone. -/
theorem IsClosedSelfTrainingChain.mutualInfoRV_antitone
    (h : IsClosedSelfTrainingChain X Z D_syn P) (hX : AEMeasurable X P)
    (hZ : ∀ t : ℕ, AEMeasurable (Z t) P) (hD : ∀ t : ℕ, AEMeasurable (D_syn t) P) :
    Antitone (fun t : ℕ ↦ mutualInfoRV X (Z t) P) :=
  antitone_nat_of_succ_le fun t ↦ h.mutualInfoRV_succ_le hX (hZ t) (hD t) (hZ (t + 1))

/-- Strict per-step loss when generation discards $I_P(X; Z_t \mid D^{\mathrm{syn}}_t) > 0$. -/
theorem IsClosedSelfTrainingChain.mutualInfoRV_lt_succ_of_pos
    (h : IsClosedSelfTrainingChain X Z D_syn P) (hX : AEMeasurable X P) {t : ℕ}
    (hZt : AEMeasurable (Z t) P) (hDt : AEMeasurable (D_syn t) P)
    (hZt1 : AEMeasurable (Z (t + 1)) P) (hpos : 0 < condMutualInfoRV X (Z t) (D_syn t) P)
    (hfin : mutualInfoRV X (Z t) P ≠ ∞) :
    mutualInfoRV X (Z (t + 1)) P < mutualInfoRV X (Z t) P :=
  lt_of_le_of_lt (h.mutualInfoRV_succ_le_syn hX hDt hZt1)
    (IsInformationClosed.mutualInfoRV_lt_of_pos
      ((isInformationClosed_iff ..).mpr ((isClosedSelfTrainingChain_iff ..).mp h t).1)
      hX hDt hZt hpos hfin)

/-- Strict per-step loss when training discards $I_P(X; D^{\mathrm{syn}}_t \mid Z_{t+1}) > 0$. -/
theorem IsClosedSelfTrainingChain.mutualInfoRV_lt_succ_of_pos_step
    (h : IsClosedSelfTrainingChain X Z D_syn P) (hX : AEMeasurable X P) {t : ℕ}
    (hZt : AEMeasurable (Z t) P) (hDt : AEMeasurable (D_syn t) P)
    (hZt1 : AEMeasurable (Z (t + 1)) P) (hpos : 0 < condMutualInfoRV X (D_syn t) (Z (t + 1)) P)
    (hfin : mutualInfoRV X (Z t) P ≠ ∞) :
    mutualInfoRV X (Z (t + 1)) P < mutualInfoRV X (Z t) P :=
  have hsyn := h.mutualInfoRV_syn_le hX hZt hDt
  have hfinD : mutualInfoRV X (D_syn t) P ≠ ∞ := ne_top_of_le_ne_top hfin hsyn
  lt_of_lt_of_le (IsInformationClosed.mutualInfoRV_lt_of_pos
    ((isInformationClosed_iff ..).mpr ((isClosedSelfTrainingChain_iff ..).mp h t).2)
    hX hZt1 hDt hpos hfinD) hsyn

/-- Stochastic self-training with step-exogenous noises `U t` and `R t` forms a closed
self-training chain whose mutual information $t \mapsto I_P(X; Z_t)$ is antitone. -/
theorem isClosedSelfTrainingChain_of_indepFun_recursion
    {η₁ η₂ : Type*} [MeasurableSpace η₁] [MeasurableSpace η₂]
    {U : ℕ → Ω → η₁} {R : ℕ → Ω → η₂} {f_gen : ℕ → β × η₁ → δ} {f_train : ℕ → δ × η₂ → β}
    (hX : AEMeasurable X P) (hZ0 : AEMeasurable (Z 0) P)
    (hU : ∀ t : ℕ, AEMeasurable (U t) P) (hR : ∀ t : ℕ, AEMeasurable (R t) P)
    (hf_gen : ∀ t : ℕ, Measurable (f_gen t)) (hf_train : ∀ t : ℕ, Measurable (f_train t))
    (hgen : ∀ t ω, D_syn t ω = f_gen t (Z t ω, U t ω))
    (htrain : ∀ t ω, Z (t + 1) ω = f_train t (D_syn t ω, R t ω))
    (hU_ind : ∀ t : ℕ, U t ⟂ᵢ[P] fun ω ↦ (X ω, Z t ω))
    (hR_ind : ∀ t : ℕ, R t ⟂ᵢ[P] fun ω ↦ (X ω, D_syn t ω)) :
    IsClosedSelfTrainingChain X Z D_syn P ∧ Antitone (fun t : ℕ ↦ mutualInfoRV X (Z t) P) := by
  have hmeas : ∀ t : ℕ, AEMeasurable (Z t) P ∧ AEMeasurable (D_syn t) P := fun t ↦ by
    induction t with
    | zero => exact ⟨hZ0, by
        rw [funext (hgen 0)]; exact (hf_gen 0).comp_aemeasurable (hZ0.prodMk (hU 0))⟩
    | succ t ih =>
      have hZt1 : AEMeasurable (Z (t + 1)) P := by
        rw [funext (htrain t)]; exact (hf_train t).comp_aemeasurable (ih.2.prodMk (hR t))
      exact ⟨hZt1, by
        rw [funext (hgen (t + 1))]
        exact (hf_gen (t + 1)).comp_aemeasurable (hZt1.prodMk (hU (t + 1)))⟩
  have hchain : IsClosedSelfTrainingChain X Z D_syn P :=
    (isClosedSelfTrainingChain_iff ..).mpr fun t ↦
      ⟨(isInformationClosed_iff ..).mp (isInformationClosed_of_comp_indepFun hX
          (hmeas t).1 (hU t) (hf_gen t) (hgen t) (hU_ind t)).1,
        (isInformationClosed_iff ..).mp (isInformationClosed_of_comp_indepFun hX
          (hmeas t).2 (hR t) (hf_train t) (htrain t) (hR_ind t)).1⟩
  exact ⟨hchain, hchain.mutualInfoRV_antitone hX (fun t ↦ (hmeas t).1) (fun t ↦ (hmeas t).2)⟩

end SelfTrainingLoops

section OpenLoopDPI

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]

/-- Randomized training $Z = f_{\mathrm{train}}(D, S, R)$ with exogenous randomness
$R \perp_P (X, (D, S))$ satisfies `IsOpenPipelineMarkov X D S Z P`. -/
theorem isOpenPipelineMarkov_of_comp_noise_of_indepFun
    [MeasurableSpace δ] {η : Type*} [MeasurableSpace η]
    {X : Ω → α} {D : Ω → γ} {S : Ω → δ} {R : Ω → η} {Z : Ω → β}
    {f_train : γ × δ × η → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hD : AEMeasurable D P) (hS : AEMeasurable S P)
    (hR : AEMeasurable R P) (hf : Measurable f_train)
    (hZ : ∀ ω, Z ω = f_train (D ω, S ω, R ω))
    (hind : R ⟂ᵢ[P] fun ω ↦ (X ω, (D ω, S ω))) : IsOpenPipelineMarkov X D S Z P := by
  let g : (γ × δ) × η → β := fun q ↦ f_train (q.1.1, q.1.2, q.2)
  have hg : Measurable g :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact (isOpenPipelineMarkov_iff ..).mpr ((isInformationClosed_iff ..).mp
    (isInformationClosed_of_comp_indepFun hX (hD.prodMk hS) hR hg hZ hind).1)

/-- Randomized training $Z = f_{\mathrm{train}}(D, S, R)$ with $I_P(X; R \mid (D, S)) = 0$
satisfies `IsOpenPipelineMarkov X D S Z P`. -/
theorem isOpenPipelineMarkov_of_comp_noise_of_condMutualInfoRV_eq_zero
    [MeasurableSpace δ] {η : Type*} [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    {X : Ω → α} {D : Ω → γ} {S : Ω → δ} {R : Ω → η} {Z : Ω → β}
    {f_train : γ × δ × η → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hD : AEMeasurable D P) (hS : AEMeasurable S P)
    (hR : AEMeasurable R P) (hf : Measurable f_train)
    (hZ : ∀ ω, Z ω = f_train (D ω, S ω, R ω))
    (hzero : condMutualInfoRV X R (fun ω ↦ (D ω, S ω)) P = 0) :
    IsOpenPipelineMarkov X D S Z P := by
  let g : η × (γ × δ) → β := fun q ↦ f_train (q.2.1, q.2.2, q.1)
  have hg : Measurable g :=
    hf.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
  have hZ_eq : Z = fun ω ↦ g (R ω, (D ω, S ω)) := funext hZ
  have hle := hZ_eq ▸ condMutualInfoRV_comp_right_le hX hR (hD.prodMk hS) hg
  exact (isOpenPipelineMarkov_iff ..).mpr (le_antisymm (hle.trans_eq hzero) zero_le)

/-- **Open-loop DPI (joint observation bound)**: $I_P(X; Z) \le I_P(X; (D, S))$. -/
theorem IsOpenPipelineMarkov.mutualInfoRV_le_prod [MeasurableSpace δ]
    {X : Ω → α} {D : Ω → γ} {S : Ω → δ} {Z : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsOpenPipelineMarkov X D S Z P) (hX : AEMeasurable X P) (hD : AEMeasurable D P)
    (hS : AEMeasurable S P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X Z P ≤ mutualInfoRV X (fun ω ↦ (D ω, S ω)) P :=
  IsInformationClosed.mutualInfoRV_le
    ((isInformationClosed_iff ..).mpr ((isOpenPipelineMarkov_iff ..).mp h))
    hX hZ (hD.prodMk hS)

section OpenCriteria

variable [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Open-loop refined DPI**: $I_P(X; Z) \le I_P(X; D) + I_P(X; S \mid D)$. -/
theorem IsOpenPipelineMarkov.mutualInfoRV_le_add {X : Ω → α} {D : Ω → γ} {S : Ω → δ}
    {Z : Ω → β} (h : IsOpenPipelineMarkov X D S Z P) (hX : AEMeasurable X P)
    (hD : AEMeasurable D P) (hS : AEMeasurable S P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X Z P ≤ mutualInfoRV X D P + condMutualInfoRV X S D P :=
  (h.mutualInfoRV_le_prod hX hD hS hZ).trans_eq (mutualInfoRV_prod_chainRule_left hX hS hD)

/-- Contrapositive: `¬ IsInformationOpen X S D P` gives $I_P(X; Z) \le I_P(X; D)$. -/
theorem IsOpenPipelineMarkov.mutualInfoRV_le_of_not_isInformationOpen {X : Ω → α} {D : Ω → γ}
    {S : Ω → δ} {Z : Ω → β} (h : IsOpenPipelineMarkov X D S Z P) (hX : AEMeasurable X P)
    (hD : AEMeasurable D P) (hS : AEMeasurable S P) (hZ : AEMeasurable Z P)
    (hnot : ¬ IsInformationOpen X S D P) : mutualInfoRV X Z P ≤ mutualInfoRV X D P := by
  simpa [le_zero_iff.mp (not_lt.mp ((isInformationOpen_iff ..).not.mp hnot))] using
    h.mutualInfoRV_le_add hX hD hS hZ

/-- **Information-openness criterion**: $I_P(X; D) < I_P(X; Z)$ implies
`IsInformationOpen X S D P`. -/
theorem IsOpenPipelineMarkov.isInformationOpen_of_mutualInfoRV_lt {X : Ω → α} {D : Ω → γ}
    {S : Ω → δ} {Z : Ω → β} (h : IsOpenPipelineMarkov X D S Z P) (hX : AEMeasurable X P)
    (hD : AEMeasurable D P) (hS : AEMeasurable S P) (hZ : AEMeasurable Z P)
    (hlt : mutualInfoRV X D P < mutualInfoRV X Z P) : IsInformationOpen X S D P :=
  by_contra fun hnot ↦
    not_le_of_gt hlt (h.mutualInfoRV_le_of_not_isInformationOpen hX hD hS hZ hnot)

/-- **Per-iteration open-loop bound** for $X \to (Z_t, S_t) \to Z_{t+1}$. -/
theorem iterativeOpenPipeline_mutualInfoRV_succ_le {X : Ω → α} {Z : ℕ → Ω → β}
    {S : ℕ → Ω → δ} {t : ℕ} (h : IsOpenPipelineMarkov X (Z t) (S t) (Z (t + 1)) P)
    (hX : AEMeasurable X P) (hZt : AEMeasurable (Z t) P) (hSt : AEMeasurable (S t) P)
    (hZt1 : AEMeasurable (Z (t + 1)) P) :
    mutualInfoRV X (Z (t + 1)) P ≤ mutualInfoRV X (fun ω ↦ (Z t ω, S t ω)) P ∧
      mutualInfoRV X (Z (t + 1)) P ≤
        mutualInfoRV X (Z t) P + condMutualInfoRV X (S t) (Z t) P :=
  ⟨h.mutualInfoRV_le_prod hX hZt hSt hZt1, h.mutualInfoRV_le_add hX hZt hSt hZt1⟩

/-- Reduction of the per-iteration bound to $I_P(X; Z_{t+1}) \le I_P(X; Z_t)$ when
`¬ IsInformationOpen X (S t) (Z t) P`. -/
theorem iterativeOpenPipeline_mutualInfoRV_succ_le_of_not_open {X : Ω → α} {Z : ℕ → Ω → β}
    {S : ℕ → Ω → δ} {t : ℕ} (h : IsOpenPipelineMarkov X (Z t) (S t) (Z (t + 1)) P)
    (hX : AEMeasurable X P) (hZt : AEMeasurable (Z t) P) (hSt : AEMeasurable (S t) P)
    (hZt1 : AEMeasurable (Z (t + 1)) P) (hnot : ¬ IsInformationOpen X (S t) (Z t) P) :
    mutualInfoRV X (Z (t + 1)) P ≤ mutualInfoRV X (Z t) P :=
  h.mutualInfoRV_le_of_not_isInformationOpen hX hZt hSt hZt1 hnot

end OpenCriteria

end OpenLoopDPI

section SignalsAndWitnesses

/-- Rejected outputs (`accept y = false`) receive zero mass under `rftAcceptedPMF`. -/
theorem rftAcceptedPMF_apply_eq_zero_of_not_accept {𝒴 : Type*} (π : PMF 𝒴) (accept : 𝒴 → Bool)
    (hne : ∃ y ∈ π.support, accept y = true) {y : 𝒴} (hrej : accept y = false) :
    rftAcceptedPMF π accept hne y = 0 := by rw [rftAcceptedPMF_apply, hrej]; simp

/-- The acceptance mass $\sum_{y'} \pi(y') \mathbf{1}\{a(y') = \mathrm{true}\}$ is positive
and finite. -/
theorem rftAcceptedPMF_accept_pos_norm {𝒴 : Type*} (π : PMF 𝒴) (accept : 𝒴 → Bool)
    (hne : ∃ y ∈ π.support, accept y = true) :
    0 < (∑' y', if accept y' = true then π y' else 0) ∧
      (∑' y', if accept y' = true then π y' else 0) ≠ ∞ := by
  obtain ⟨y₀, hy₀, ha₀⟩ := hne
  exact ⟨lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff π y₀).mp hy₀))
      (by simpa [ha₀] using le_tsum (fun y' ↦ if accept y' = true then π y' else 0) y₀),
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((tsum_le_tsum fun y' ↦ by split_ifs <;> simp).trans_eq π.tsum_coe)⟩

/-- Support membership characterization for `rftAcceptedPMF`. -/
theorem rftAcceptedPMF_mem_support_iff {𝒴 : Type*} (π : PMF 𝒴) (accept : 𝒴 → Bool)
    (hne : ∃ y ∈ π.support, accept y = true) (y : 𝒴) :
    y ∈ (rftAcceptedPMF π accept hne).support ↔ y ∈ π.support ∧ accept y = true := by
  rw [rftAcceptedPMF_def, PMF.mem_support_filter_iff, Set.mem_ofPred_eq, and_comm]

/-- RLVR advantage is positive iff reward exceeds baseline `b x`. -/
theorem rlvrAdvantage_pos_iff {𝓧 𝒴 𝒮 : Type*} (r : 𝓧 → 𝒴 → 𝒮 → ℝ) (b : 𝓧 → ℝ)
    (x : 𝓧) (y : 𝒴) (s : 𝒮) : 0 < rlvrAdvantage r b x y s ↔ b x < r x y s := by
  rw [rlvrAdvantage_apply, sub_pos]

/-- RLVR advantage is negative iff reward falls below baseline `b x`. -/
theorem rlvrAdvantage_neg_iff {𝓧 𝒴 𝒮 : Type*} (r : 𝓧 → 𝒴 → 𝒮 → ℝ) (b : 𝓧 → ℝ)
    (x : 𝓧) (y : 𝒴) (s : 𝒮) : rlvrAdvantage r b x y s < 0 ↔ r x y s < b x := by
  rw [rlvrAdvantage_apply, sub_neg]

/-- **Baseline invariance of the RLVR policy gradient** for a zero-mean score function on `𝒴`. -/
theorem sum_mul_rlvrAdvantage_eq_sum_mul_reward {𝓧 𝒴 𝒮 : Type*} [Fintype 𝒴]
    (π : 𝒴 → ℝ) (r : 𝓧 → 𝒴 → 𝒮 → ℝ) (b : 𝓧 → ℝ) (score : 𝒴 → ℝ)
    (x : 𝓧) (s : 𝒮) (hzero : ∑ y : 𝒴, π y * score y = 0) :
    ∑ y : 𝒴, π y * rlvrAdvantage r b x y s * score y = ∑ y : 𝒴, π y * r x y s * score y := by
  have hterm : ∀ y : 𝒴, π y * rlvrAdvantage r b x y s * score y =
      π y * r x y s * score y - b x * (π y * score y) := fun y ↦ by rw [rlvrAdvantage_apply]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]

/-- **Mean-baseline centering**: when `b x = ∑ y, π y * r x y s` and `∑ y, π y = 1`, expected
advantage vanishes. -/
theorem sum_mul_rlvrAdvantage_mean_baseline_eq_zero {𝓧 𝒴 𝒮 : Type*} [Fintype 𝒴]
    (π : 𝒴 → ℝ) (r : 𝓧 → 𝒴 → 𝒮 → ℝ) (b : 𝓧 → ℝ) (x : 𝓧) (s : 𝒮)
    (hsum : ∑ y : 𝒴, π y = 1) (hbase : b x = ∑ y : 𝒴, π y * r x y s) :
    ∑ y : 𝒴, π y * rlvrAdvantage r b x y s = 0 := by
  simp_rw [rlvrAdvantage_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    one_mul, ← hbase, sub_self]

/-- **Non-vacuity witness for closed-loop strict information loss** on `Bool × Bool` with
`diagonalBoolMeasure`, `X = Prod.fst`, `D = Prod.snd`, and `Z = fun _ ↦ false`. -/
theorem exists_closedLoop_strict_loss_witness :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P) (X D Z : Bool × Bool → Bool),
      Measurable X ∧ Measurable D ∧ Measurable Z ∧ IsInformationClosed X Z D P ∧
        0 < condMutualInfoRV X D Z P ∧ mutualInfoRV X Z P < mutualInfoRV X D P := by
  let P : Measure (Bool × Bool) := diagonalBoolMeasure
  have hclosed : IsInformationClosed Prod.fst (fun _ ↦ false) Prod.snd P :=
    (isInformationClosed_iff ..).mpr (condMutualInfoRV_const_right false
      measurable_fst.aemeasurable measurable_snd.aemeasurable)
  have hMI : mutualInfoRV Prod.fst Prod.snd P = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def]; simp [P, mutualInfo_diagonalBoolMeasure]
  have hpos : 0 < condMutualInfoRV Prod.fst Prod.snd (fun _ : Bool × Bool ↦ false) P := by
    rw [condMutualInfoRV_const_cond false measurable_fst.aemeasurable measurable_snd.aemeasurable,
      hMI, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  exact ⟨P, inferInstance, Prod.fst, Prod.snd, fun _ ↦ false, measurable_fst, measurable_snd,
    measurable_const, hclosed, hpos, hclosed.mutualInfoRV_lt_of_pos measurable_fst.aemeasurable
      measurable_const.aemeasurable measurable_snd.aemeasurable hpos
      (by rw [hMI]; exact ENNReal.ofReal_ne_top)⟩

/-- **Non-vacuity witness for closed self-training chains**: on `Bool × Bool` with
`diagonalBoolMeasure`, `X = Prod.fst`, `Z 0 = Prod.snd`, and collapsed iterates
`D_syn t = Z (t + 1) = fun _ ↦ false`, `IsClosedSelfTrainingChain X Z D_syn P` holds
unconditionally with antitone mutual information and strict step-0 loss
$I_P(X; Z_1) < I_P(X; Z_0)$. -/
theorem exists_closedSelfTrainingChain_witness :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (X : Bool × Bool → Bool) (Z D_syn : ℕ → Bool × Bool → Bool),
      Measurable X ∧ (∀ t : ℕ, Measurable (Z t)) ∧ (∀ t : ℕ, Measurable (D_syn t)) ∧
        IsClosedSelfTrainingChain X Z D_syn P ∧
        Antitone (fun t : ℕ ↦ mutualInfoRV X (Z t) P) ∧
        mutualInfoRV X (Z 1) P < mutualInfoRV X (Z 0) P := by
  let P : Measure (Bool × Bool) := diagonalBoolMeasure
  let Z : ℕ → Bool × Bool → Bool := fun t ↦ if t = 0 then Prod.snd else fun _ ↦ false
  let D_syn : ℕ → Bool × Bool → Bool := fun _ _ ↦ false
  have hZmeas : ∀ t : ℕ, Measurable (Z t) := fun t ↦ by
    cases t <;> simp [Z, measurable_snd, measurable_const]
  have hchain : IsClosedSelfTrainingChain Prod.fst Z D_syn P :=
    (isClosedSelfTrainingChain_iff ..).mpr fun t ↦
      ⟨condMutualInfoRV_const_right false measurable_fst.aemeasurable
          (hZmeas t).aemeasurable,
        condMutualInfoRV_const_right false measurable_fst.aemeasurable
          measurable_const.aemeasurable⟩
  have hant : Antitone (fun t : ℕ ↦ mutualInfoRV Prod.fst (Z t) P) :=
    hchain.mutualInfoRV_antitone measurable_fst.aemeasurable
      (fun t ↦ (hZmeas t).aemeasurable) fun _ ↦ measurable_const.aemeasurable
  have h0 : mutualInfoRV Prod.fst (Z 0) P = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def]; simp [P, Z, mutualInfo_diagonalBoolMeasure]
  have h1 : mutualInfoRV Prod.fst (Z 1) P = 0 := by
    rw [← condMutualInfoRV_const_cond (false : Bool) measurable_fst.aemeasurable
      (hZmeas 1).aemeasurable]
    exact condMutualInfoRV_const_right false measurable_fst.aemeasurable
      measurable_const.aemeasurable
  have hlt : mutualInfoRV Prod.fst (Z 1) P < mutualInfoRV Prod.fst (Z 0) P := by
    rw [h0, h1, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  exact ⟨P, inferInstance, Prod.fst, Z, D_syn, measurable_fst, hZmeas, fun _ ↦ measurable_const,
    hchain, hant, hlt⟩

/-- **Non-vacuity witness for open-loop information gain** on `Bool × Bool` with
`P = uniformBoolMeasure.prod uniformBoolMeasure`, `S = xor`, and `Z = xor D S = X`. -/
theorem exists_openLoop_information_gain_witness :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P) (X D S Z : Bool × Bool → Bool),
      Measurable X ∧ Measurable D ∧ Measurable S ∧ Measurable Z ∧
        (∀ p : Bool × Bool, S p = xor p.1 p.2) ∧ (∀ p : Bool × Bool, Z p = xor (D p) (S p)) ∧
        IsOpenPipelineMarkov X D S Z P ∧ mutualInfoRV X D P = 0 ∧
        IsInformationOpen X S D P ∧ mutualInfoRV X D P < mutualInfoRV X Z P := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let S : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  let Z : Bool × Bool → Bool := fun p ↦ xor p.2 (S p)
  have hZX : Z = Prod.fst := by ext ⟨a, b⟩; cases a <;> cases b <;> simp [Z, S]
  have hmarkov : IsOpenPipelineMarkov Prod.fst Prod.snd S Z P :=
    isOpenPipelineMarkov_of_comp_noise_of_condMutualInfoRV_eq_zero measurable_fst.aemeasurable
      measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
      measurable_const.aemeasurable
      (Measurable.of_discrete : Measurable fun q : Bool × Bool × Bool ↦ xor q.1 q.2.1)
      (fun _ ↦ rfl) (condMutualInfoRV_const_right false measurable_fst.aemeasurable
        (measurable_snd.prodMk Measurable.of_discrete).aemeasurable)
  have hXD : mutualInfoRV Prod.fst Prod.snd P = 0 := by
    rw [mutualInfoRV_def]; simp [P]
  have hdiag : P.map (fun p : Bool × Bool ↦ (p.1, p.1)) = diagonalBoolMeasure := by
    rw [diagonalBoolMeasure_def,
      show (fun p : Bool × Bool ↦ (p.1, p.1)) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hlt : mutualInfoRV Prod.fst Prod.snd P < mutualInfoRV Prod.fst Z P := by
    rw [hXD, hZX, mutualInfoRV_def, hdiag, mutualInfo_diagonalBoolMeasure, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  exact ⟨P, inferInstance, Prod.fst, Prod.snd, S, Z, measurable_fst, measurable_snd,
    Measurable.of_discrete, Measurable.of_discrete, fun _ ↦ rfl, fun _ ↦ rfl, hmarkov, hXD,
    hmarkov.isInformationOpen_of_mutualInfoRV_lt measurable_fst.aemeasurable
      measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable hlt, hlt⟩

end SignalsAndWitnesses

end Papers.arxiv_2605_16379

end

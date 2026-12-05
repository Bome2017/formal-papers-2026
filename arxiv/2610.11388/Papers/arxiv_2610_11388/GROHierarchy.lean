module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Papers.arxiv_2610_11388.ApproxEProcess
public import Papers.arxiv_2610_11388.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Growth-Rate Optimality Across the Distillation Hierarchy and Algorithm 2

This module formalizes the general likelihood-ratio growth-rate optimality (GRO) sufficiency
criterion, the antisymmetric dominance theorem, the closed-form 2-exchangeability GRO e-variable,
the sequential 2-exchangeability GRO e-process (Algorithm 2), and the validity and GRO theorems for
all six null hypotheses in Table 1 and Proposition B.2 from Reyero-Lobo, Meziu, Arias, and
Grünwald, *Sequential Conditional Independence Testing with Machine Learning Models*
(`arXiv:2610.11388v1`), using standard Lean axioms.

## Main declarations

- `isGROFor_of_withDensity_null`: general likelihood-ratio GRO sufficiency lemma.
- `exists_antisymEVal_ge_of_isEVariableFor_exchNull`, `exchGROEVal`, `exchGROEVal_eq_one_add`,
  `isEVariableFor_exchGROEVal`, `isGROFor_exchGROEVal`: antisymmetric dominance and the closed-form
  2-exchangeability GRO e-variable.
- `seqExchGROStep`, `seqExchGROProcess`, `isTestSupermartingale_seqExchGROProcess`,
  `isEProcess_seqExchGROProcess`: sequential 2-exchangeability GRO e-process (Algorithm 2).
- `modelXGROEVal`, `pfxCIGROEVal`, `condExchGROEVal`, `bExchGROEVal`, `symGROEVal` and their
  validity and GRO theorems across all six nulls in Table 1.

## Source correspondence

- Section 3.2: `exchGROEVal`, `exchGROEVal_eq_one_add`,
  `exists_antisymEVal_ge_of_isEVariableFor_exchNull`, `isEVariableFor_exchGROEVal`,
  `isGROFor_exchGROEVal`.
- Appendix A.3: `seqExchGROStep`, `seqExchGROProcess`,
  `isTestSupermartingale_seqExchGROProcess`, `isEProcess_seqExchGROProcess`.
- Appendix B: `isGROFor_of_withDensity_null` and all Table 1 GRO
  e-variables.

## Formalization Notes

None.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### 1. General likelihood-ratio GRO sufficiency and symmetry helpers -/

section GROSufficiency

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Likelihood-Ratio GRO Sufficiency Lemma**: if `P_null ∈ P0`, `Q` is a probability measure
obtained from `P_null` with density `Estar`, `Estar` is a valid e-variable for `P0`, and
`Real.log ∘ Estar` is `Q`-integrable, then `Estar` is growth-rate optimal (`IsGROFor Q P0 Estar`).
-/
theorem isGROFor_of_withDensity_null {Q P_null : Measure Ω} [IsProbabilityMeasure Q]
    {P0 : Set (Measure Ω)} {Estar : Ω → ℝ}
    (hP_null : P_null ∈ P0) (hQ : Q = P_null.withDensity (fun ω ↦ ENNReal.ofReal (Estar ω)))
    (hEstar : IsEVariableFor Estar P0) (hint_log : Integrable (fun ω ↦ Real.log (Estar ω)) Q) :
    IsGROFor Q P0 Estar := by
  have hS_ev : IsEVariable Estar P_null := hEstar P_null hP_null
  have hS_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (Estar ω)) P_null :=
    hS_ev.integrable.aemeasurable.ennreal_ofReal
  have hS_lt_top : ∀ᵐ ω ∂P_null, ENNReal.ofReal (Estar ω) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hpos_star : ∀ᵐ ω ∂Q, 0 < Estar ω := by
    rw [hQ, ae_withDensity_iff' hS_aem]
    exact Eventually.of_forall fun ω hne ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
  refine isGROFor_of_numeraire hEstar hpos_star hint_log fun E hE ↦ ?_
  have hE_ev : IsEVariable E P_null := hE P_null hP_null
  have hQ_ac : Q ≪ P_null := hQ ▸ withDensity_absolutelyContinuous _ _
  have hnn_Q : 0 ≤ᵐ[Q] E := hQ_ac hE_ev.ae_nonneg
  let g : Ω → ℝ := fun ω ↦ (ENNReal.ofReal (Estar ω)).toReal * (E ω / Estar ω)
  have hg_asm : AEStronglyMeasurable g P_null :=
    (hS_aem.ennreal_toReal.aestronglyMeasurable).mul
      (hE_ev.integrable.aemeasurable.div hS_ev.integrable.aemeasurable).aestronglyMeasurable
  have hg_le : ∀ᵐ ω ∂P_null, 0 ≤ g ω ∧ g ω ≤ E ω := by
    filter_upwards [hE_ev.ae_nonneg] with ω hEω
    dsimp only [g]
    by_cases hpos : 0 < Estar ω
    · rw [ENNReal.toReal_ofReal hpos.le, mul_div_cancel₀ _ hpos.ne']
      exact ⟨hEω, le_rfl⟩
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hpos), ENNReal.toReal_zero, zero_mul]
      exact ⟨le_rfl, hEω⟩
  have hg_int : Integrable g P_null :=
    hE_ev.integrable.mono' hg_asm <| by
      filter_upwards [hg_le] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
      exact hω.2
  have hint_ratio : Integrable (fun ω ↦ E ω / Estar ω) Q := by
    rw [hQ, integrable_withDensity_iff_integrable_smul₀' hS_aem hS_lt_top]
    simpa [g, smul_eq_mul] using hg_int
  have hint_le : ∫ ω, E ω / Estar ω ∂Q ≤ 1 := by
    rw [hQ, integral_withDensity_eq_integral_toReal_smul₀ hS_aem hS_lt_top]
    exact (integral_mono_ae hg_int hE_ev.integrable (hg_le.mono fun _ h ↦ h.2)).trans
      hE_ev.integral_le_one
  exact ⟨hnn_Q, hint_ratio, hint_le⟩

private lemma integrable_log_withDensity_of_le_const {P_null : Measure Ω}
    [IsProbabilityMeasure P_null] {Estar : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hE_meas : Measurable Estar) (hE_nn : ∀ ω, 0 ≤ Estar ω) (hE_le : ∀ ω, Estar ω ≤ C) :
    Integrable (fun ω ↦ Real.log (Estar ω))
      (P_null.withDensity (fun ω ↦ ENNReal.ofReal (Estar ω))) := by
  have hS_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (Estar ω)) P_null :=
    hE_meas.ennreal_ofReal.aemeasurable
  have hS_lt_top : ∀ᵐ ω ∂P_null, ENNReal.ofReal (Estar ω) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hS_aem hS_lt_top]
  have hmeas : Measurable (fun ω ↦ (ENNReal.ofReal (Estar ω)).toReal • Real.log (Estar ω)) :=
    (hE_meas.ennreal_ofReal.ennreal_toReal).mul (Real.measurable_log.comp hE_meas)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max 1 (C * |Real.log C|))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hE_nn ω), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hE_nn ω)]
  rcases eq_or_lt_of_le (hE_nn ω) with h0 | hpos
  · rw [← h0, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
  · rcases le_total (Estar ω) 1 with h1 | h1
    · rw [abs_of_nonpos (Real.log_nonpos hpos.le h1), ← Real.log_inv]
      have hinv_pos : 0 < (Estar ω)⁻¹ := inv_pos.mpr hpos
      have hlog : Real.log (Estar ω)⁻¹ ≤ (Estar ω)⁻¹ :=
        (Real.log_le_sub_one_of_pos hinv_pos).trans (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at hmul
      exact hmul.trans (le_max_left _ _)
    · have hlog_le : Real.log (Estar ω) ≤ Real.log C :=
        Real.log_le_log hpos (hE_le ω)
      have hlog_nn : 0 ≤ Real.log (Estar ω) := Real.log_nonneg h1
      rw [abs_of_nonneg hlog_nn]
      exact (mul_le_mul (hE_le ω) (hlog_le.trans (le_abs_self _)) hlog_nn hC).trans
        (le_max_right _ _)

private lemma measurePreserving_withDensity_of_inv {μ : Measure Ω} {g : Ω → ℝ≥0∞}
    {φ : Ω → Ω} (hφ : Measurable φ) (hinv : ∀ ω, φ (φ ω) = ω)
    (hμ : μ.map φ = μ) (hg_inv : ∀ ω, g (φ ω) = g ω) :
    (μ.withDensity g).map φ = μ.withDensity g := by
  let e : Ω ≃ᵐ Ω :=
    { toFun := φ, invFun := φ, left_inv := hinv, right_inv := hinv,
      measurable_toFun := hφ, measurable_invFun := hφ }
  have hmp : MeasurePreserving e μ μ := ⟨hφ, hμ⟩
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hs.preimage hφ), withDensity_apply _ hs]
  have h1 := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding g s
  have hpre : ∫⁻ a in φ ⁻¹' s, g a ∂μ = ∫⁻ a in φ ⁻¹' s, g (φ a) ∂μ :=
    setLIntegral_congr_fun (hs.preimage hφ) fun a _ ↦ (hg_inv a).symm
  rw [hpre]
  exact h1

private lemma isEVariableFor_involutionGRO {φ : Ω → Ω} (hφ : Measurable φ)
    (hinv : ∀ ω, φ (φ ω) = ω) {f : Ω → ℝ} (hf : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) :
    IsEVariableFor (fun ω ↦ f ω / ((1 / 2 : ℝ) * (f ω + f (φ ω))))
      {P | IsProbabilityMeasure P ∧ P.map φ = P} := by
  intro P ⟨hprob, hPφ⟩
  let E : Ω → ℝ := fun ω ↦ f ω / ((1 / 2 : ℝ) * (f ω + f (φ ω)))
  have hE_meas : Measurable E := hf.div (measurable_const.mul (hf.add (hf.comp hφ)))
  have hE_nn : ∀ ω, 0 ≤ E ω := fun ω ↦
    div_nonneg (hf_nn ω) (mul_nonneg (by positivity) (add_nonneg (hf_nn ω) (hf_nn (φ ω))))
  have hE_le : ∀ ω, E ω ≤ 2 := fun ω ↦ by
    dsimp only [E]
    by_cases hsum : f ω + f (φ ω) = 0
    · rw [hsum, mul_zero, div_zero]; norm_num
    · have hpos : 0 < f ω + f (φ ω) :=
        lt_of_le_of_ne (add_nonneg (hf_nn ω) (hf_nn (φ ω))) (Ne.symm hsum)
      rw [div_le_iff₀ (by positivity)]
      linarith [hf_nn (φ ω)]
  have hint : Integrable E P :=
    Integrable.of_bound hE_meas.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hE_nn ω)]; exact hE_le ω)
  have hint_φ : Integrable (fun ω ↦ E (φ ω)) P :=
    Integrable.of_bound (hE_meas.comp hφ).aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hE_nn (φ ω))]; exact hE_le (φ ω))
  have hswap_int : ∫ ω, E ω ∂P = ∫ ω, E (φ ω) ∂P := by
    conv_lhs => rw [← hPφ]
    exact integral_map hφ.aemeasurable hE_meas.aestronglyMeasurable
  have hsum_le : ∀ ω, E ω + E (φ ω) ≤ 2 := fun ω ↦ by
    dsimp only [E]
    rw [hinv ω, add_comm (f (φ ω)) (f ω), ← add_div]
    by_cases hsum : f ω + f (φ ω) = 0
    · rw [hsum, mul_zero, div_zero]; norm_num
    · have hpos : 0 < f ω + f (φ ω) :=
        lt_of_le_of_ne (add_nonneg (hf_nn ω) (hf_nn (φ ω))) (Ne.symm hsum)
      rw [div_le_iff₀ (by positivity)]; linarith
  have h2int : ∫ ω, E ω ∂P + ∫ ω, E (φ ω) ∂P ≤ 2 := by
    rw [← integral_add hint hint_φ]
    exact (integral_mono (hint.add hint_φ) (integrable_const 2) hsum_le).trans_eq (by simp)
  exact ⟨hint, Eventually.of_forall hE_nn, by linarith⟩

private lemma isGROFor_involutionGRO {φ : Ω → Ω} (hφ : Measurable φ)
    (hinv : ∀ ω, φ (φ ω) = ω) {μ : Measure Ω} (hμ : μ.map φ = μ)
    {f : Ω → ℝ} (hf : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = 1) :
    IsGROFor (μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω)))
      {P | IsProbabilityMeasure P ∧ P.map φ = P}
      (fun ω ↦ f ω / ((1 / 2 : ℝ) * (f ω + f (φ ω)))) := by
  let Q := μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))
  let p : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * (f ω + f (φ ω))
  let P_null := μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))
  let Estar : Ω → ℝ := fun ω ↦ f ω / p ω
  have hp_meas : Measurable p := measurable_const.mul (hf.add (hf.comp hφ))
  have hp_nn : ∀ ω, 0 ≤ p ω := fun ω ↦
    mul_nonneg (by positivity) (add_nonneg (hf_nn ω) (hf_nn (φ ω)))
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    dsimp only [Q]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hf_int⟩
  have hlint_φ : ∫⁻ ω, ENNReal.ofReal (f (φ ω)) ∂μ = 1 := by
    have h1 := lintegral_map (μ := μ) hf.ennreal_ofReal hφ
    rw [hμ] at h1; rw [← h1, hf_int]
  have hP_prob : IsProbabilityMeasure P_null := ⟨by
    dsimp only [P_null, p]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hcongr : (fun ω ↦ ENNReal.ofReal ((1 / 2 : ℝ) * (f ω + f (φ ω)))) =
        fun ω ↦ ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (f ω) + ENNReal.ofReal (f (φ ω))) := by
      ext ω
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (hf_nn ω) (hf_nn (φ ω))]
    rw [hcongr,
      lintegral_const_mul (ENNReal.ofReal (1 / 2 : ℝ)) (f := fun ω ↦
        ENNReal.ofReal (f ω) + ENNReal.ofReal (f (φ ω)))
        (hf.ennreal_ofReal.add (hf.comp hφ).ennreal_ofReal),
      lintegral_add_left hf.ennreal_ofReal, hf_int, hlint_φ]
    rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    norm_num⟩
  have hP_inv : P_null.map φ = P_null :=
    measurePreserving_withDensity_of_inv hφ hinv hμ fun ω ↦ by
      dsimp only [p]; rw [hinv ω, add_comm]
  have hQ_eq : Q = P_null.withDensity (fun ω ↦ ENNReal.ofReal (Estar ω)) := by
    dsimp only [Q, P_null]
    rw [← withDensity_mul μ (f := fun ω ↦ ENNReal.ofReal (p ω))
      (g := fun ω ↦ ENNReal.ofReal (Estar ω))
      hp_meas.ennreal_ofReal (hf.div hp_meas).ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp_nn ω)]
    dsimp only [Estar]
    by_cases h0 : p ω = 0
    · have hf0 : f ω = 0 := by
        dsimp only [p] at h0; linarith [hf_nn ω, hf_nn (φ ω)]
      rw [h0, zero_mul, hf0]
    · rw [mul_div_cancel₀ _ h0]
  have hE_ev := isEVariableFor_involutionGRO hφ hinv hf hf_nn
  have hE_meas : Measurable Estar := hf.div hp_meas
  have hE_nn : ∀ ω, 0 ≤ Estar ω := fun ω ↦ div_nonneg (hf_nn ω) (hp_nn ω)
  have hE_le : ∀ ω, Estar ω ≤ 2 := fun ω ↦ by
    dsimp only [Estar, p]
    by_cases hsum : f ω + f (φ ω) = 0
    · rw [hsum, mul_zero, div_zero]; norm_num
    · have hpos : 0 < f ω + f (φ ω) :=
        lt_of_le_of_ne (add_nonneg (hf_nn ω) (hf_nn (φ ω))) (Ne.symm hsum)
      rw [div_le_iff₀ (by positivity)]; linarith [hf_nn (φ ω)]
  have hint_log : Integrable (fun ω ↦ Real.log (Estar ω)) Q := by
    rw [hQ_eq]
    exact integrable_log_withDensity_of_le_const (C := 2) (by norm_num) hE_meas hE_nn hE_le
  exact isGROFor_of_withDensity_null ⟨hP_prob, hP_inv⟩ hQ_eq hE_ev hint_log

private lemma isEVariableFor_permGRO {B : ℕ} {act : Equiv.Perm (Fin (B + 1)) → Ω → Ω}
    (hact_m : ∀ σ, Measurable (act σ)) (hact_one : ∀ ω, act 1 ω = ω)
    (hact_mul : ∀ σ τ ω, act (σ * τ) ω = act τ (act σ ω))
    {f : Ω → ℝ} (hf : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) :
    IsEVariableFor (fun ω ↦ f ω / ((1 / (Nat.factorial (B + 1) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (B + 1)), f (act σ ω)))
      {P | IsProbabilityMeasure P ∧ ∀ σ : Equiv.Perm (Fin (B + 1)), P.map (act σ) = P} := by
  intro P ⟨hprob, hPact⟩
  let N : ℝ := (Nat.factorial (B + 1) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcard : (Fintype.card (Equiv.Perm (Fin (B + 1))) : ℝ) = N := by
    simp [N, Fintype.card_perm, Fintype.card_fin]
  let S : Ω → ℝ := fun ω ↦ ∑ σ : Equiv.Perm (Fin (B + 1)), f (act σ ω)
  let E : Ω → ℝ := fun ω ↦ f ω / ((1 / N) * S ω)
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun σ _ ↦ hf.comp (hact_m σ)
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun σ _ ↦ hf_nn (act σ ω)
  have hS_inv : ∀ σ ω, S (act σ ω) = S ω := fun σ ω ↦ by
    dsimp only [S]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
    simp [hact_mul]
  have hf_le_S : ∀ ω, f ω ≤ S ω := fun ω ↦ by
    have h1 := Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin (B + 1)) ↦ f (act σ ω))
      (fun σ _ ↦ hf_nn (act σ ω)) (Finset.mem_univ (1 : Equiv.Perm (Fin (B + 1))))
    simpa [hact_one] using h1
  have hE_meas : Measurable E := hf.div (measurable_const.mul hS_meas)
  have hE_nn : ∀ ω, 0 ≤ E ω := fun ω ↦ div_nonneg (hf_nn ω) (mul_nonneg (by positivity) (hS_nn ω))
  have hE_le : ∀ ω, E ω ≤ N := fun ω ↦ by
    dsimp only [E]
    by_cases h0 : S ω = 0
    · rw [h0, mul_zero, div_zero]; exact hN_pos.le
    · have hSpos : 0 < S ω := lt_of_le_of_ne (hS_nn ω) (Ne.symm h0)
      rw [div_le_iff₀ (by positivity)]
      have hcancel : N * (1 / N * S ω) = S ω := by field_simp [hN_pos.ne']
      linarith [hf_le_S ω]
  have hint : Integrable E P :=
    Integrable.of_bound hE_meas.aestronglyMeasurable N (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hE_nn ω)]; exact hE_le ω)
  have hint_σ : ∀ σ, Integrable (fun ω ↦ E (act σ ω)) P := fun σ ↦
    Integrable.of_bound (hE_meas.comp (hact_m σ)).aestronglyMeasurable N (Eventually.of_forall
      fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hE_nn (act σ ω))]; exact hE_le (act σ ω))
  have heq_σ : ∀ σ, ∫ ω, E ω ∂P = ∫ ω, E (act σ ω) ∂P := fun σ ↦ by
    conv_lhs => rw [← hPact σ]
    exact integral_map (hact_m σ).aemeasurable hE_meas.aestronglyMeasurable
  have hsum_le : ∀ ω, ∑ σ : Equiv.Perm (Fin (B + 1)), E (act σ ω) ≤ N := fun ω ↦ by
    have hrewrite : ∑ σ : Equiv.Perm (Fin (B + 1)), E (act σ ω) = S ω / ((1 / N) * S ω) := by
      simp_rw [E, hS_inv, ← Finset.sum_div]; rfl
    rw [hrewrite]
    by_cases h0 : S ω = 0
    · rw [h0, mul_zero, div_zero]; exact hN_pos.le
    · have hSpos : 0 < S ω := lt_of_le_of_ne (hS_nn ω) (Ne.symm h0)
      rw [div_le_iff₀ (by positivity)]
      have : N * (1 / N * S ω) = S ω := by field_simp [hN_pos.ne']
      linarith
  have hNint : N * ∫ ω, E ω ∂P ≤ N := by
    calc N * ∫ ω, E ω ∂P
        = ∑ _σ : Equiv.Perm (Fin (B + 1)), ∫ ω, E ω ∂P := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = ∑ σ : Equiv.Perm (Fin (B + 1)), ∫ ω, E (act σ ω) ∂P :=
            Finset.sum_congr rfl fun σ _ ↦ heq_σ σ
      _ = ∫ ω, ∑ σ : Equiv.Perm (Fin (B + 1)), E (act σ ω) ∂P :=
            (integral_finsetSum _ fun σ _ ↦ hint_σ σ).symm
      _ ≤ ∫ _ω, N ∂P :=
            integral_mono (integrable_finsetSum _ fun σ _ ↦ hint_σ σ) (integrable_const N) hsum_le
      _ = N := by simp
  exact ⟨hint, Eventually.of_forall hE_nn, (mul_le_iff_le_one_right hN_pos).mp hNint⟩

private lemma isGROFor_permGRO {B : ℕ} {act : Equiv.Perm (Fin (B + 1)) → Ω → Ω}
    (hact_m : ∀ σ, Measurable (act σ)) (hact_one : ∀ ω, act 1 ω = ω)
    (hact_mul : ∀ σ τ ω, act (σ * τ) ω = act τ (act σ ω))
    {μ : Measure Ω} (hμ : ∀ σ, μ.map (act σ) = μ)
    {f : Ω → ℝ} (hf : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = 1) :
    IsGROFor (μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω)))
      {P | IsProbabilityMeasure P ∧ ∀ σ : Equiv.Perm (Fin (B + 1)), P.map (act σ) = P}
      (fun ω ↦ f ω / ((1 / (Nat.factorial (B + 1) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (B + 1)), f (act σ ω))) := by
  let N : ℝ := (Nat.factorial (B + 1) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcard : (Fintype.card (Equiv.Perm (Fin (B + 1))) : ℝ) = N := by
    simp [N, Fintype.card_perm, Fintype.card_fin]
  let Q := μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))
  let S : Ω → ℝ := fun ω ↦ ∑ σ : Equiv.Perm (Fin (B + 1)), f (act σ ω)
  let p : Ω → ℝ := fun ω ↦ (1 / N) * S ω
  let P_null := μ.withDensity (fun ω ↦ ENNReal.ofReal (p ω))
  let Estar : Ω → ℝ := fun ω ↦ f ω / p ω
  have hS_meas : Measurable S := Finset.measurable_sum _ fun σ _ ↦ hf.comp (hact_m σ)
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun σ _ ↦ hf_nn (act σ ω)
  have hS_inv : ∀ σ ω, S (act σ ω) = S ω := fun σ ω ↦ by
    dsimp only [S]; refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_; simp [hact_mul]
  have hp_meas : Measurable p := measurable_const.mul hS_meas
  have hp_nn : ∀ ω, 0 ≤ p ω := fun ω ↦ mul_nonneg (by positivity) (hS_nn ω)
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    dsimp only [Q]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hf_int⟩
  have hlint_σ : ∀ σ, ∫⁻ ω, ENNReal.ofReal (f (act σ ω)) ∂μ = 1 := fun σ ↦ by
    have h1 := lintegral_map (μ := μ) hf.ennreal_ofReal (hact_m σ)
    rw [hμ σ] at h1; rw [← h1, hf_int]
  have hP_prob : IsProbabilityMeasure P_null := ⟨by
    dsimp only [P_null, p, S]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hcongr : (fun ω ↦ ENNReal.ofReal ((1 / N) * ∑ σ : Equiv.Perm (Fin (B + 1)), f (act σ ω))) =
        fun ω ↦ ENNReal.ofReal (1 / N) *
          ∑ σ : Equiv.Perm (Fin (B + 1)), ENNReal.ofReal (f (act σ ω)) := by
      ext ω
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hf_nn (act σ ω))]
    rw [hcongr,
      lintegral_const_mul (ENNReal.ofReal (1 / N))
        (f := fun ω ↦ ∑ σ : Equiv.Perm (Fin (B + 1)), ENNReal.ofReal (f (act σ ω)))
        (Finset.measurable_sum _ fun σ _ ↦ (hf.comp (hact_m σ)).ennreal_ofReal),
      lintegral_finsetSum Finset.univ (f := fun σ ω ↦ ENNReal.ofReal (f (act σ ω)))
        fun σ _ ↦ (hf.comp (hact_m σ)).ennreal_ofReal]
    simp_rw [hlint_σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast, hcard, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel hN_pos.ne', ENNReal.ofReal_one]⟩
  have hP_inv : ∀ σ, P_null.map (act σ) = P_null := fun σ ↦ by
    let e : Ω ≃ᵐ Ω :=
      { toFun := act σ, invFun := act σ⁻¹,
        left_inv := fun ω ↦ by rw [← hact_mul, mul_inv_cancel, hact_one],
        right_inv := fun ω ↦ by rw [← hact_mul, inv_mul_cancel, hact_one],
        measurable_toFun := hact_m σ, measurable_invFun := hact_m σ⁻¹ }
    have hmp : MeasurePreserving e μ μ := ⟨hact_m σ, hμ σ⟩
    ext s hs
    rw [Measure.map_apply (hact_m σ) hs, withDensity_apply _ (hs.preimage (hact_m σ)),
      withDensity_apply _ hs]
    have hpre : ∫⁻ a in act σ ⁻¹' s, ENNReal.ofReal (p a) ∂μ =
        ∫⁻ a in act σ ⁻¹' s, ENNReal.ofReal (p (act σ a)) ∂μ :=
      setLIntegral_congr_fun (hs.preimage (hact_m σ)) fun a _ ↦ by
        dsimp only [p]; rw [hS_inv]
    rw [hpre]
    exact hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun ω ↦ ENNReal.ofReal (p ω)) s
  have hQ_eq : Q = P_null.withDensity (fun ω ↦ ENNReal.ofReal (Estar ω)) := by
    dsimp only [Q, P_null]
    rw [← withDensity_mul μ (f := fun ω ↦ ENNReal.ofReal (p ω))
      (g := fun ω ↦ ENNReal.ofReal (Estar ω)) hp_meas.ennreal_ofReal
      (hf.div hp_meas).ennreal_ofReal]
    refine withDensity_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp_nn ω)]
    dsimp only [Estar]
    by_cases h0 : p ω = 0
    · have hS0 : S ω = 0 := by
        dsimp only [p] at h0; exact (mul_eq_zero.mp h0).resolve_left (by positivity)
      have hf0 : f ω = 0 := le_antisymm (by
        have h1 := Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin (B + 1)) ↦ f (act σ ω))
          (fun σ _ ↦ hf_nn (act σ ω)) (Finset.mem_univ (1 : Equiv.Perm (Fin (B + 1))))
        simpa [hact_one, S, hS0] using h1) (hf_nn ω)
      rw [h0, zero_mul, hf0]
    · rw [mul_div_cancel₀ _ h0]
  have hE_ev := isEVariableFor_permGRO hact_m hact_one hact_mul hf hf_nn
  have hE_meas : Measurable Estar := hf.div hp_meas
  have hE_nn : ∀ ω, 0 ≤ Estar ω := fun ω ↦ div_nonneg (hf_nn ω) (hp_nn ω)
  have hE_le : ∀ ω, Estar ω ≤ N := fun ω ↦ by
    dsimp only [Estar, p]
    by_cases h0 : S ω = 0
    · rw [h0, mul_zero, div_zero]; exact hN_pos.le
    · have hSpos : 0 < S ω := lt_of_le_of_ne (hS_nn ω) (Ne.symm h0)
      rw [div_le_iff₀ (by positivity)]
      have h1 := Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin (B + 1)) ↦ f (act σ ω))
        (fun σ _ ↦ hf_nn (act σ ω)) (Finset.mem_univ (1 : Equiv.Perm (Fin (B + 1))))
      have hcancel : N * (1 / N * S ω) = S ω := by field_simp [hN_pos.ne']
      rw [hact_one] at h1; linarith
  have hint_log : Integrable (fun ω ↦ Real.log (Estar ω)) Q := by
    rw [hQ_eq]
    exact integrable_log_withDensity_of_le_const hN_pos.le hE_meas hE_nn hE_le
  exact isGROFor_of_withDensity_null ⟨hP_prob, hP_inv⟩ hQ_eq hE_ev hint_log

end GROSufficiency

/-! ### 2. Optimal antisymmetric and 2-exchangeability GRO e-variables -/

section ExchGRO

variable {𝓣 : Type*} [MeasurableSpace 𝓣]

/-- **Antisymmetric Dominance Theorem (Theorem 3.4)**: every measurable e-variable `E` for
`exchNull` is dominated pointwise by an antisymmetric e-variable `antisymEVal 1 g` with
`g t ttilde = (1 / 2) * (E (t, ttilde) - E (ttilde, t))`. -/
theorem exists_antisymEVal_ge_of_isEVariableFor_exchNull [MeasurableSingletonClass 𝓣]
    {E : 𝓣 × 𝓣 → ℝ} (hE_meas : Measurable E) (hE : IsEVariableFor E exchNull) :
    ∃ g : 𝓣 → 𝓣 → ℝ, Measurable (Function.uncurry g) ∧ (∀ a b, g b a = -g a b) ∧
      IsEVariableFor (antisymEVal 1 g) exchNull ∧ ∀ p : 𝓣 × 𝓣, E p ≤ antisymEVal 1 g p := by
  have hpair : ∀ a b : 𝓣, 0 ≤ E (a, b) ∧ (1 / 2 : ℝ) * (E (a, b) + E (b, a)) ≤ 1 := fun a b ↦ by
    let P : Measure (𝓣 × 𝓣) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (a, b) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (b, a)
    have hprob : IsProbabilityMeasure P := ⟨by
      change ((2⁻¹ : ℝ≥0∞) • Measure.dirac (a, b) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (b, a)) univ = 1
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one, ← two_mul]
      exact ENNReal.mul_inv_cancel two_ne_zero (ENNReal.natCast_ne_top 2)⟩
    have hswap : P.map Prod.swap = P := by
      ext s hs
      by_cases hab : (a, b) ∈ s <;> by_cases hba : (b, a) ∈ s <;>
        simp [P, Measure.map_apply measurable_swap hs, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.preimage measurable_swap), hab, hba]
    have hEP : IsEVariable E P := hE P ⟨hprob, hswap⟩
    have hnn : 0 ≤ E (a, b) := by
      have hae : ∀ᵐ p ∂P, 0 ≤ E p := hEP.ae_nonneg
      rw [ae_iff] at hae
      by_contra hlt
      have hpos : 0 < P {(a, b)} := by
        dsimp only [P]
        rw [add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_mem rfl, Pi.one_apply,
          mul_one]
        exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top 2)) le_self_add
      have hsub : ({(a, b)} : Set (𝓣 × 𝓣)) ⊆ {p | ¬ 0 ≤ E p} := by
        intro p hp; rw [mem_singleton_iff] at hp; subst hp; exact hlt
      exact hpos.ne' (le_antisymm ((measure_mono hsub).trans (le_of_eq hae)) zero_le)
    have hint1 : Integrable E ((2⁻¹ : ℝ≥0∞) • Measure.dirac (a, b)) :=
      (integrable_dirac (f := E) (a := (a, b)) (by simp)).smul_measure
        (ENNReal.inv_ne_top.mpr two_ne_zero)
    have hint2 : Integrable E ((2⁻¹ : ℝ≥0∞) • Measure.dirac (b, a)) :=
      (integrable_dirac (f := E) (a := (b, a)) (by simp)).smul_measure
        (ENNReal.inv_ne_top.mpr two_ne_zero)
    have hle : ∫ p, E p ∂P ≤ 1 := hEP.integral_le_one
    dsimp only [P] at hle
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hE_meas.stronglyMeasurable,
      integral_dirac' _ _ hE_meas.stronglyMeasurable, smul_eq_mul, smul_eq_mul] at hle
    have h2inv : (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    rw [h2inv] at hle
    exact ⟨hnn, by linarith⟩
  let g : 𝓣 → 𝓣 → ℝ := fun a b ↦ (1 / 2 : ℝ) * (E (a, b) - E (b, a))
  have hg_meas : Measurable (Function.uncurry g) :=
    measurable_const.mul (hE_meas.sub (hE_meas.comp measurable_swap))
  have hg_anti : ∀ a b, g b a = -g a b := fun a b ↦ by dsimp only [g]; ring
  have hg_low : ∀ a b, -1 ≤ 1 * g a b := fun a b ↦ by
    dsimp only [g]; linarith [(hpair a b).1, (hpair a b).2]
  refine ⟨g, hg_meas, hg_anti, isEVariableFor_antisymEVal hg_meas hg_anti hg_low, fun p ↦ ?_⟩
  rw [antisymEVal_def]; dsimp only [g]; linarith [(hpair p.1 p.2).2]

/-- **2-Exchangeability GRO E-Variable** (`E^{\mathrm{exch}}`, Theorem 3.5):
`f p / ((1 / 2) * (f p + f p.swap))`. -/
@[expose] noncomputable def exchGROEVal {𝓣 : Type*} (f : 𝓣 × 𝓣 → ℝ) (p : 𝓣 × 𝓣) : ℝ :=
  f p / ((1 / 2 : ℝ) * (f p + f p.swap))

/-- Definitional expansion of `exchGROEVal`. -/
lemma exchGROEVal_def {𝓣 : Type*} (f : 𝓣 × 𝓣 → ℝ) (p : 𝓣 × 𝓣) :
    exchGROEVal f p = f p / ((1 / 2 : ℝ) * (f p + f p.swap)) := rfl

/-- Pointwise evaluation of `exchGROEVal` on `(a, b)`. -/
@[simp, grind =]
lemma exchGROEVal_apply {𝓣 : Type*} (f : 𝓣 × 𝓣 → ℝ) (a b : 𝓣) :
    exchGROEVal f (a, b) = f (a, b) / ((1 / 2 : ℝ) * (f (a, b) + f (b, a))) := rfl

/-- `1 + antisymmetric` representation of `exchGROEVal` when `0 < f p + f p.swap`. -/
theorem exchGROEVal_eq_one_add {𝓣 : Type*} {f : 𝓣 × 𝓣 → ℝ} {p : 𝓣 × 𝓣}
    (hpos : 0 < f p + f p.swap) :
    exchGROEVal f p = 1 + (f p - f p.swap) / (f p + f p.swap) := by
  rw [exchGROEVal_def]; field_simp [hpos.ne']; ring

/-- Nonnegativity of `exchGROEVal f` for nonnegative `f`. -/
theorem exchGROEVal_nonneg {𝓣 : Type*} {f : 𝓣 × 𝓣 → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (p : 𝓣 × 𝓣) :
    0 ≤ exchGROEVal f p :=
  div_nonneg (hf_nn p) (mul_nonneg (by positivity) (add_nonneg (hf_nn p) (hf_nn p.swap)))

/-- Upper bound `exchGROEVal f p ≤ 2` for nonnegative `f`. -/
theorem exchGROEVal_le_two {𝓣 : Type*} {f : 𝓣 × 𝓣 → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (p : 𝓣 × 𝓣) :
    exchGROEVal f p ≤ 2 := by
  rw [exchGROEVal_def]
  by_cases hsum : f p + f p.swap = 0
  · rw [hsum, mul_zero, div_zero]; norm_num
  · have hpos : 0 < f p + f p.swap :=
      lt_of_le_of_ne (add_nonneg (hf_nn p) (hf_nn p.swap)) (Ne.symm hsum)
    rw [div_le_iff₀ (by positivity)]; linarith [hf_nn p.swap]

/-- **Validity of `exchGROEVal`** under `exchNull` for any nonnegative measurable `f`. -/
theorem isEVariableFor_exchGROEVal {f : 𝓣 × 𝓣 → ℝ} (hf : Measurable f) (hf_nn : ∀ p, 0 ≤ f p) :
    IsEVariableFor (exchGROEVal f) exchNull :=
  isEVariableFor_involutionGRO measurable_swap Prod.swap_swap hf hf_nn

/-- **Theorem 3.5**: against `Q = μ.withDensity (ofReal ∘ f)` for a
swap-invariant measure `μ`, `exchGROEVal f` is growth-rate optimal for `exchNull`. -/
theorem isGROFor_exchGROEVal {μ : Measure (𝓣 × 𝓣)} (hμ_swap : μ.map Prod.swap = μ)
    {f : 𝓣 × 𝓣 → ℝ} (hf : Measurable f) (hf_nn : ∀ p, 0 ≤ f p)
    (hf_int : ∫⁻ p, ENNReal.ofReal (f p) ∂μ = 1) :
    IsGROFor (μ.withDensity (fun p ↦ ENNReal.ofReal (f p))) exchNull (exchGROEVal f) :=
  isGROFor_involutionGRO measurable_swap Prod.swap_swap hμ_swap hf hf_nn hf_int

end ExchGRO

/-! ### 3. Algorithm 2: Sequential 2-exchangeability GRO procedure -/

section Algorithm2

/-- **Single step of Algorithm 2**: Rao–Blackwellized 2-exchangeability
GRO e-variable averaged over `x' ~ K (Z i ω)`. -/
@[expose] noncomputable def seqExchGROStep {Ω 𝓧 𝓨 𝓨' 𝓩 𝓣 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (K : Kernel 𝓩 𝓧) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (l : 𝓨' × 𝓨 → 𝓣) (mhat : ℕ → Ω × 𝓧 × 𝓩 → 𝓨') (fhat : ℕ → Ω × 𝓣 × 𝓣 → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  ∫ x', exchGROEVal (fun p ↦ fhat i (ω, p))
    (l (mhat i (ω, X i ω, Z i ω), Y i ω), l (mhat i (ω, x', Z i ω), Y i ω)) ∂K (Z i ω)

/-- Definitional expansion of `seqExchGROStep`. -/
lemma seqExchGROStep_def {Ω 𝓧 𝓨 𝓨' 𝓩 𝓣 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (K : Kernel 𝓩 𝓧) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (l : 𝓨' × 𝓨 → 𝓣) (mhat : ℕ → Ω × 𝓧 × 𝓩 → 𝓨') (fhat : ℕ → Ω × 𝓣 × 𝓣 → ℝ)
    (i : ℕ) (ω : Ω) :
    seqExchGROStep K X Y Z l mhat fhat i ω =
      ∫ x', exchGROEVal (fun p ↦ fhat i (ω, p))
        (l (mhat i (ω, X i ω, Z i ω), Y i ω), l (mhat i (ω, x', Z i ω), Y i ω)) ∂K (Z i ω) :=
  rfl

/-- Pointwise evaluation of `seqExchGROStep`. -/
@[simp, grind =]
lemma seqExchGROStep_apply {Ω 𝓧 𝓨 𝓨' 𝓩 𝓣 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (K : Kernel 𝓩 𝓧) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (l : 𝓨' × 𝓨 → 𝓣) (mhat : ℕ → Ω × 𝓧 × 𝓩 → 𝓨') (fhat : ℕ → Ω × 𝓣 × 𝓣 → ℝ)
    (i : ℕ) (ω : Ω) :
    seqExchGROStep K X Y Z l mhat fhat i ω =
      ∫ x', exchGROEVal (fun p ↦ fhat i (ω, p))
        (l (mhat i (ω, X i ω, Z i ω), Y i ω), l (mhat i (ω, x', Z i ω), Y i ω)) ∂K (Z i ω) :=
  rfl

/-- **Cumulative wealth process of Algorithm 2**: cumulative product of
`seqExchGROStep` starting at `1`. -/
@[expose] noncomputable def seqExchGROProcess {Ω 𝓧 𝓨 𝓨' 𝓩 𝓣 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (K : Kernel 𝓩 𝓧) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (l : 𝓨' × 𝓨 → 𝓣) (mhat : ℕ → Ω × 𝓧 × 𝓩 → 𝓨') (fhat : ℕ → Ω × 𝓣 × 𝓣 → ℝ) :
    ℕ → Ω → ℝ :=
  cumProdProcess (seqExchGROStep K X Y Z l mhat fhat)

/-- Definitional expansion of `seqExchGROProcess`. -/
lemma seqExchGROProcess_def {Ω 𝓧 𝓨 𝓨' 𝓩 𝓣 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (K : Kernel 𝓩 𝓧) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (l : 𝓨' × 𝓨 → 𝓣) (mhat : ℕ → Ω × 𝓧 × 𝓩 → 𝓨') (fhat : ℕ → Ω × 𝓣 × 𝓣 → ℝ) :
    seqExchGROProcess K X Y Z l mhat fhat =
      cumProdProcess (seqExchGROStep K X Y Z l mhat fhat) :=
  rfl

/-- Initial value `seqExchGROProcess ... 0 ω = 1`. -/
@[simp, grind =]
lemma seqExchGROProcess_zero {Ω 𝓧 𝓨 𝓨' 𝓩 𝓣 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (K : Kernel 𝓩 𝓧) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (l : 𝓨' × 𝓨 → 𝓣) (mhat : ℕ → Ω × 𝓧 × 𝓩 → 𝓨') (fhat : ℕ → Ω × 𝓣 × 𝓣 → ℝ) (ω : Ω) :
    seqExchGROProcess K X Y Z l mhat fhat 0 ω = 1 :=
  rfl

/-- One-step update of `seqExchGROProcess`. -/
@[simp, grind =]
lemma seqExchGROProcess_succ {Ω 𝓧 𝓨 𝓨' 𝓩 𝓣 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (K : Kernel 𝓩 𝓧) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (l : 𝓨' × 𝓨 → 𝓣) (mhat : ℕ → Ω × 𝓧 × 𝓩 → 𝓨') (fhat : ℕ → Ω × 𝓣 × 𝓣 → ℝ)
    (n : ℕ) (ω : Ω) :
    seqExchGROProcess K X Y Z l mhat fhat (n + 1) ω =
      seqExchGROProcess K X Y Z l mhat fhat n ω *
        seqExchGROStep K X Y Z l mhat fhat (n + 1) ω :=
  rfl

variable {Ω 𝓧 𝓨 𝓨' 𝓩 𝓣 : Type*} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
  [MeasurableSpace 𝓩] [MeasurableSpace 𝓣]

private lemma measurable_prod_mono_left {α β γ : Type*} {m₁ m₂ : MeasurableSpace α}
    [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ] (hm : m₁ ≤ m₂) {f : α × β → γ}
    (hf : @Measurable (α × β) γ (@Prod.instMeasurableSpace α β m₁ mβ) mγ f) :
    @Measurable (α × β) γ (@Prod.instMeasurableSpace α β m₂ mβ) mγ f :=
  @Measurable.comp (α × β) (α × β) γ (@Prod.instMeasurableSpace α β m₂ mβ)
    (@Prod.instMeasurableSpace α β m₁ mβ) mγ f id hf
    (@Measurable.prodMap α α β β m₂ m₁ mβ mβ id id (measurable_id'' hm) (@measurable_id β mβ))


/-- **Algorithm 2 test-supermartingale validity**: under the sequential model-X null (where `X i`
given `(ℱ (i - 1), Y i, Z i)` has law `K (Z i)`), if `mhat i` and nonnegative `fhat i` are
`ℱ (i - 1)`-predictable, then `seqExchGROProcess` is a test supermartingale. -/
theorem isTestSupermartingale_seqExchGROProcess {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {l : 𝓨' × 𝓨 → 𝓣} {mhat : ℕ → Ω × 𝓧 × 𝓩 → 𝓨'} {fhat : ℕ → Ω × 𝓣 × 𝓣 → ℝ}
    (hX : ∀ n, Measurable[ℱ n] (X n)) (hY : ∀ n, Measurable[ℱ n] (Y n))
    (hZ : ∀ n, Measurable[ℱ n] (Z n)) (hl : Measurable l)
    (hmhat : ∀ n, @Measurable (Ω × 𝓧 × 𝓩) 𝓨'
      (@Prod.instMeasurableSpace Ω (𝓧 × 𝓩) (ℱ (n - 1)) inferInstance) _ (mhat n))
    (hfhat : ∀ n, @Measurable (Ω × 𝓣 × 𝓣) ℝ
      (@Prod.instMeasurableSpace Ω (𝓣 × 𝓣) (ℱ (n - 1)) inferInstance) _ (fhat n))
    (hfhat_nn : ∀ n p, 0 ≤ fhat n p)
    (hseq : ∀ n ≥ 1, ∀ (φ : Ω × 𝓧 → ℝ),
      @Measurable (Ω × 𝓧) ℝ
        (@Prod.instMeasurableSpace Ω 𝓧
          (ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance)
          inferInstance) _ φ →
      (∃ C : ℝ, ∀ p, ‖φ p‖ ≤ C) →
      P[fun ω ↦ φ (ω, X n ω) |
          ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance] =ᵐ[P]
        fun ω ↦ ∫ x', φ (ω, x') ∂K (Z n ω)) :
    IsTestSupermartingale (seqExchGROProcess K X Y Z l mhat fhat) ℱ P := by
  let step := seqExchGROStep K X Y Z l mhat fhat
  have hphi_meas : ∀ n : ℕ,
      let G : MeasurableSpace Ω :=
        ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance
      let φ : Ω × 𝓧 → ℝ := fun q ↦
        ∫ x', exchGROEVal (fun p ↦ fhat n (q.1, p))
          (l (mhat n (q.1, q.2, Z n q.1), Y n q.1),
            l (mhat n (q.1, x', Z n q.1), Y n q.1)) ∂K (Z n q.1)
      @Measurable (Ω × 𝓧) ℝ (@Prod.instMeasurableSpace Ω 𝓧 G inferInstance) _ φ := by
    intro n G φ
    let _ : MeasurableSpace Ω := G
    have hF_le_G : ℱ (n - 1) ≤ G := le_sup_left
    have hYZ_G : Measurable (fun ω : Ω ↦ (Y n ω, Z n ω)) :=
      (comap_measurable (fun ω ↦ (Y n ω, Z n ω))).mono le_sup_right le_rfl
    have hY_G : Measurable (Y n) := measurable_fst.comp hYZ_G
    have hZ_G : Measurable (Z n) := measurable_snd.comp hYZ_G
    have hm_G : Measurable (mhat n) := measurable_prod_mono_left hF_le_G (hmhat n)
    have hf_G : Measurable (fhat n) := measurable_prod_mono_left hF_le_G (hfhat n)
    have hT1 : Measurable (fun r : (Ω × 𝓧) × 𝓧 ↦
        l (mhat n (r.1.1, r.1.2, Z n r.1.1), Y n r.1.1)) :=
      hl.comp ((hm_G.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk (hZ_G.comp measurable_fst.fst)))).prodMk
        (hY_G.comp measurable_fst.fst))
    have hT2 : Measurable (fun r : (Ω × 𝓧) × 𝓧 ↦
        l (mhat n (r.1.1, r.2, Z n r.1.1), Y n r.1.1)) :=
      hl.comp ((hm_G.comp (measurable_fst.fst.prodMk
        (measurable_snd.prodMk (hZ_G.comp measurable_fst.fst)))).prodMk
        (hY_G.comp measurable_fst.fst))
    have hintegrand : StronglyMeasurable (fun r : (Ω × 𝓧) × 𝓧 ↦
        exchGROEVal (fun p ↦ fhat n (r.1.1, p))
          (l (mhat n (r.1.1, r.1.2, Z n r.1.1), Y n r.1.1),
            l (mhat n (r.1.1, r.2, Z n r.1.1), Y n r.1.1))) := by
      have hf1 : Measurable (fun r : (Ω × 𝓧) × 𝓧 ↦ fhat n (r.1.1,
          l (mhat n (r.1.1, r.1.2, Z n r.1.1), Y n r.1.1),
          l (mhat n (r.1.1, r.2, Z n r.1.1), Y n r.1.1))) :=
        hf_G.comp (measurable_fst.fst.prodMk (hT1.prodMk hT2))
      have hf2 : Measurable (fun r : (Ω × 𝓧) × 𝓧 ↦ fhat n (r.1.1,
          l (mhat n (r.1.1, r.2, Z n r.1.1), Y n r.1.1),
          l (mhat n (r.1.1, r.1.2, Z n r.1.1), Y n r.1.1))) :=
        hf_G.comp (measurable_fst.fst.prodMk (hT2.prodMk hT1))
      exact (hf1.div (measurable_const.mul (hf1.add hf2))).stronglyMeasurable
    let κ : Kernel (Ω × 𝓧) 𝓧 := K.comap (fun q : Ω × 𝓧 ↦ Z n q.1) (hZ_G.comp measurable_fst)
    exact (hintegrand.integral_kernel_prod_right' (κ := κ)).measurable
  have hstep_adp : StronglyAdapted ℱ step := fun n ↦ by
    have hG_le : ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance ≤ ℱ n :=
      sup_le (ℱ.mono (Nat.sub_le n 1)) ((hY n).prodMk (hZ n)).comap_le
    have hpm := hphi_meas n
    have hpair : @Measurable Ω (Ω × 𝓧) (ℱ n)
        (@Prod.instMeasurableSpace Ω 𝓧
          (ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance)
          inferInstance)
        (fun ω ↦ (ω, X n ω)) :=
      (measurable_id.mono hG_le le_rfl).prodMk (hX n)
    change StronglyMeasurable[ℱ n] (fun ω ↦ seqExchGROStep K X Y Z l mhat fhat n ω)
    exact (hpm.comp hpair).stronglyMeasurable
  have hstep_nn : ∀ n, ∀ ω, 0 ≤ step n ω := fun n ω ↦
    integral_nonneg (μ := K (Z n ω)) fun x' ↦ exchGROEVal_nonneg (fun p ↦ hfhat_nn n (ω, p)) _
  have hstep_le : ∀ n, ∀ ω, step n ω ≤ 2 := fun n ω ↦ by
    dsimp only [step, seqExchGROStep]
    have hm : Measurable (fun x' : 𝓧 ↦ exchGROEVal (fun p ↦ fhat n (ω, p))
        (l (mhat n (ω, X n ω, Z n ω), Y n ω), l (mhat n (ω, x', Z n ω), Y n ω))) := by
      have hm1 : Measurable (fun x' : 𝓧 ↦ l (mhat n (ω, x', Z n ω), Y n ω)) :=
        hl.comp (((hmhat n).comp (measurable_const.prodMk
          (measurable_id.prodMk measurable_const))).prodMk measurable_const)
      have hf1 : Measurable (fun x' : 𝓧 ↦
          fhat n (ω, l (mhat n (ω, X n ω, Z n ω), Y n ω), l (mhat n (ω, x', Z n ω), Y n ω))) :=
        (hfhat n).comp (measurable_const.prodMk (measurable_const.prodMk hm1))
      have hf2 : Measurable (fun x' : 𝓧 ↦
          fhat n (ω, l (mhat n (ω, x', Z n ω), Y n ω), l (mhat n (ω, X n ω, Z n ω), Y n ω))) :=
        (hfhat n).comp (measurable_const.prodMk (hm1.prodMk measurable_const))
      exact hf1.div (measurable_const.mul (hf1.add hf2))
    have hint : Integrable (fun x' : 𝓧 ↦ exchGROEVal (fun p ↦ fhat n (ω, p))
        (l (mhat n (ω, X n ω, Z n ω), Y n ω), l (mhat n (ω, x', Z n ω), Y n ω))) (K (Z n ω)) :=
      Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun x' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (exchGROEVal_nonneg (fun p ↦ hfhat_nn n (ω, p)) _)]
        exact exchGROEVal_le_two (fun p ↦ hfhat_nn n (ω, p)) _)
    exact (integral_mono hint (integrable_const 2) fun x' ↦
      exchGROEVal_le_two (fun p ↦ hfhat_nn n (ω, p)) _).trans_eq (by simp)
  have happrox : IsApproxEProcess (cumProdProcess step) ℱ {P} 0 0 := by
    refine isApproxEProcess_cumProdProcess (by rintro Q rfl; infer_instance) hstep_adp
      (by rintro Q rfl n _; exact Eventually.of_forall (hstep_nn n))
      (by rintro Q rfl n _; exact ⟨2, Eventually.of_forall (hstep_le n)⟩)
      (by
        rintro Q rfl n hn
        refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_⟩
        · simp only [Set.indicator_univ, Pi.zero_apply, add_zero]
          let G : MeasurableSpace Ω :=
            ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance
          let φ : Ω × 𝓧 → ℝ := fun q ↦
            ∫ x', exchGROEVal (fun p ↦ fhat n (q.1, p))
              (l (mhat n (q.1, q.2, Z n q.1), Y n q.1),
                l (mhat n (q.1, x', Z n q.1), Y n q.1)) ∂K (Z n q.1)
          have hφ_bdd : ∀ q, ‖φ q‖ ≤ 2 := fun q ↦ by
            dsimp only [φ]
            have hnn : 0 ≤ ∫ x', exchGROEVal (fun p ↦ fhat n (q.1, p))
                (l (mhat n (q.1, q.2, Z n q.1), Y n q.1),
                  l (mhat n (q.1, x', Z n q.1), Y n q.1)) ∂K (Z n q.1) :=
              integral_nonneg fun x' ↦ exchGROEVal_nonneg (fun p ↦ hfhat_nn n (q.1, p)) _
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]
            have hm1 : Measurable (fun x' : 𝓧 ↦ l (mhat n (q.1, x', Z n q.1), Y n q.1)) :=
              hl.comp (((hmhat n).comp (measurable_const.prodMk
                (measurable_id.prodMk measurable_const))).prodMk measurable_const)
            have hf1 : Measurable (fun x' : 𝓧 ↦
                fhat n (q.1, l (mhat n (q.1, q.2, Z n q.1), Y n q.1),
                  l (mhat n (q.1, x', Z n q.1), Y n q.1))) :=
              (hfhat n).comp (measurable_const.prodMk (measurable_const.prodMk hm1))
            have hf2 : Measurable (fun x' : 𝓧 ↦
                fhat n (q.1, l (mhat n (q.1, x', Z n q.1), Y n q.1),
                  l (mhat n (q.1, q.2, Z n q.1), Y n q.1))) :=
              (hfhat n).comp (measurable_const.prodMk (hm1.prodMk measurable_const))
            have hint := Integrable.of_bound (μ := K (Z n q.1))
              (Measurable.div hf1 (measurable_const.mul (hf1.add hf2))).aestronglyMeasurable 2
              (Eventually.of_forall fun x' ↦ by
                change |exchGROEVal (fun p ↦ fhat n (q.1, p))
                  (l (mhat n (q.1, q.2, Z n q.1), Y n q.1),
                    l (mhat n (q.1, x', Z n q.1), Y n q.1))| ≤ 2
                rw [abs_of_nonneg (exchGROEVal_nonneg (fun p ↦ hfhat_nn n (q.1, p)) _)]
                exact exchGROEVal_le_two (fun p ↦ hfhat_nn n (q.1, p)) _)
            exact (integral_mono hint (integrable_const 2) fun x' ↦
              exchGROEVal_le_two (fun p ↦ hfhat_nn n (q.1, p)) _).trans_eq (by simp)
          have hceG : Q[step n | G] =ᵐ[Q] fun ω ↦ ∫ x, φ (ω, x) ∂K (Z n ω) :=
            hseq n hn φ (hphi_meas n) ⟨2, hφ_bdd⟩
          have hle_one : ∀ ω, ∫ x, φ (ω, x) ∂K (Z n ω) ≤ 1 := fun ω ↦ by
            let T : 𝓧 → 𝓣 := fun x ↦ l (mhat n (ω, x, Z n ω), Y n ω)
            have hT : Measurable T :=
              hl.comp (((hmhat n).comp (measurable_const.prodMk
                (measurable_id.prodMk measurable_const))).prodMk measurable_const)
            let fω : 𝓣 × 𝓣 → ℝ := fun p ↦ fhat n (ω, p)
            have hfω : Measurable fω := (hfhat n).comp (measurable_const.prodMk measurable_id)
            have hE_meas : Measurable (exchGROEVal fω) :=
              hfω.div (measurable_const.mul (hfω.add (hfω.comp measurable_swap)))
            let μT : Measure 𝓣 := (K (Z n ω)).map T
            have hprod_exch : μT.prod μT ∈ exchNull := ⟨inferInstance, Measure.prod_swap⟩
            have hprod_ev :=
              isEVariableFor_exchGROEVal hfω (fun p ↦ hfhat_nn n (ω, p)) _ hprod_exch
            have hmap_prod : ((K (Z n ω)).prod (K (Z n ω))).map (Prod.map T T) = μT.prod μT :=
              (Measure.map_prod_map (K (Z n ω)) (K (Z n ω)) hT hT).symm
            have hint_prod : Integrable (fun q : 𝓧 × 𝓧 ↦ exchGROEVal fω (T q.1, T q.2))
                ((K (Z n ω)).prod (K (Z n ω))) :=
              Integrable.of_bound (hE_meas.comp (hT.prodMap hT)).aestronglyMeasurable 2
                (Eventually.of_forall fun q ↦ by
                  rw [Real.norm_eq_abs,
                    abs_of_nonneg (exchGROEVal_nonneg (fun p ↦ hfhat_nn n (ω, p)) _)]
                  exact exchGROEVal_le_two (fun p ↦ hfhat_nn n (ω, p)) _)
            have hdbl : ∫ x, φ (ω, x) ∂K (Z n ω) = ∫ p, exchGROEVal fω p ∂(μT.prod μT) := by
              rw [← hmap_prod,
                integral_map (hT.prodMap hT).aemeasurable hE_meas.aestronglyMeasurable]
              change ∫ x, φ (ω, x) ∂K (Z n ω) =
                ∫ q : 𝓧 × 𝓧, exchGROEVal fω (T q.1, T q.2) ∂((K (Z n ω)).prod (K (Z n ω)))
              rw [integral_prod _ hint_prod]
            rw [hdbl]; exact hprod_ev.integral_le_one
          have hG_le_mΩ : G ≤ mΩ :=
            sup_le (ℱ.le (n - 1)) (((hY n).prodMk (hZ n)).mono (ℱ.le n) le_rfl).comap_le
          have htower := (condExp_condExp_of_le (le_sup_left : ℱ (n - 1) ≤ G) hG_le_mΩ
            (μ := Q) (f := step n)).symm
          have hint_rhs : Integrable (fun ω ↦ ∫ x, φ (ω, x) ∂K (Z n ω)) Q :=
            integrable_condExp.congr hceG
          have hce_mono :
              Q[Q[step n | G] | ℱ (n - 1)] ≤ᵐ[Q] Q[fun _ : Ω ↦ (1 : ℝ) | ℱ (n - 1)] := by
            calc Q[Q[step n | G] | ℱ (n - 1)]
                =ᵐ[Q] Q[fun ω ↦ ∫ x, φ (ω, x) ∂K (Z n ω) | ℱ (n - 1)] := condExp_congr_ae hceG
              _ ≤ᵐ[Q] Q[fun _ : Ω ↦ (1 : ℝ) | ℱ (n - 1)] :=
                  condExp_mono hint_rhs (integrable_const 1) (Eventually.of_forall hle_one)
          exact htower.trans_le
            (hce_mono.trans_eq (EventuallyEq.of_eq (condExp_const (ℱ.le (n - 1)) (1 : ℝ))))
        · simp only [Set.indicator_univ, Pi.zero_apply, sub_zero]
          exact (EventuallyEq.of_eq (condExp_const (μ := Q) (ℱ.le (n - 1)) (1 : ℝ)).symm).le)
  exact ((isApproxEProcess_zero_zero_iff (by rintro Q rfl; infer_instance)).mp happrox).2 P rfl |>.2

/-- **Algorithm 2 e-process validity**: under the hypotheses of
`isTestSupermartingale_seqExchGROProcess`, `seqExchGROProcess` is an e-process (`IsEProcess`),
guaranteeing anytime-valid type-I error control at arbitrary stopping times. -/
theorem isEProcess_seqExchGROProcess {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {l : 𝓨' × 𝓨 → 𝓣} {mhat : ℕ → Ω × 𝓧 × 𝓩 → 𝓨'} {fhat : ℕ → Ω × 𝓣 × 𝓣 → ℝ}
    (hX : ∀ n, Measurable[ℱ n] (X n)) (hY : ∀ n, Measurable[ℱ n] (Y n))
    (hZ : ∀ n, Measurable[ℱ n] (Z n)) (hl : Measurable l)
    (hmhat : ∀ n, @Measurable (Ω × 𝓧 × 𝓩) 𝓨'
      (@Prod.instMeasurableSpace Ω (𝓧 × 𝓩) (ℱ (n - 1)) inferInstance) _ (mhat n))
    (hfhat : ∀ n, @Measurable (Ω × 𝓣 × 𝓣) ℝ
      (@Prod.instMeasurableSpace Ω (𝓣 × 𝓣) (ℱ (n - 1)) inferInstance) _ (fhat n))
    (hfhat_nn : ∀ n p, 0 ≤ fhat n p)
    (hseq : ∀ n ≥ 1, ∀ (φ : Ω × 𝓧 → ℝ),
      @Measurable (Ω × 𝓧) ℝ
        (@Prod.instMeasurableSpace Ω 𝓧
          (ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance)
          inferInstance) _ φ →
      (∃ C : ℝ, ∀ p, ‖φ p‖ ≤ C) →
      P[fun ω ↦ φ (ω, X n ω) |
          ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance] =ᵐ[P]
        fun ω ↦ ∫ x', φ (ω, x') ∂K (Z n ω)) :
    IsEProcess (seqExchGROProcess K X Y Z l mhat fhat) ℱ P :=
  (isTestSupermartingale_seqExchGROProcess hX hY hZ hl hmhat hfhat hfhat_nn hseq).isEProcess

end Algorithm2

/-! ### 4. Table 1 & Proposition B.2: GRO e-variables across the six-level null hierarchy -/

section Table1GRO

section ModelXTable

variable {𝓧 𝓨 𝓩 : Type*}

/-- **Model-X CI GRO E-Variable** (`E^{\textnormal{X-CI}}`, Table 1):
`f_YXZ (x, y, z) / f_YZ (y, z)`. -/
@[expose] noncomputable def modelXGROEVal (f_YXZ : 𝓧 × 𝓨 × 𝓩 → ℝ) (f_YZ : 𝓨 × 𝓩 → ℝ)
    (p : 𝓧 × 𝓨 × 𝓩) : ℝ :=
  f_YXZ p / f_YZ (p.2.1, p.2.2)

/-- Definitional expansion of `modelXGROEVal`. -/
lemma modelXGROEVal_def (f_YXZ : 𝓧 × 𝓨 × 𝓩 → ℝ) (f_YZ : 𝓨 × 𝓩 → ℝ) (p : 𝓧 × 𝓨 × 𝓩) :
    modelXGROEVal f_YXZ f_YZ p = f_YXZ p / f_YZ (p.2.1, p.2.2) := rfl

/-- Pointwise evaluation of `modelXGROEVal`. -/
@[simp, grind =]
lemma modelXGROEVal_apply (f_YXZ : 𝓧 × 𝓨 × 𝓩 → ℝ) (f_YZ : 𝓨 × 𝓩 → ℝ)
    (x : 𝓧) (y : 𝓨) (z : 𝓩) :
    modelXGROEVal f_YXZ f_YZ (x, y, z) = f_YXZ (x, y, z) / f_YZ (y, z) := rfl

/-- **Three-way Bayes equivalence of `modelXGROEVal`** (Appendix B): when conditional densities
satisfy `f_YXZ (x, y, z) * f_XZ (x, z) = f_XYZ (x, y, z) * f_YZ (y, z)` with `f_YZ (y, z) ≠ 0`,
`f_XZ (x, z) ≠ 0`, and `f_XtildeYZ (x, y, z) = f_XZ (x, z)`, all three representations coincide. -/
theorem modelXGROEVal_eq_condX_div_condXZ {f_YXZ f_XYZ f_XtildeYZ : 𝓧 × 𝓨 × 𝓩 → ℝ}
    {f_YZ : 𝓨 × 𝓩 → ℝ} {f_XZ : 𝓧 × 𝓩 → ℝ} {x : 𝓧} {y : 𝓨} {z : 𝓩}
    (hbayes : f_YXZ (x, y, z) * f_XZ (x, z) = f_XYZ (x, y, z) * f_YZ (y, z))
    (hYZ : f_YZ (y, z) ≠ 0) (hXZ : f_XZ (x, z) ≠ 0)
    (hmx : f_XtildeYZ (x, y, z) = f_XZ (x, z)) :
    modelXGROEVal f_YXZ f_YZ (x, y, z) = f_XYZ (x, y, z) / f_XZ (x, z) ∧
      f_XYZ (x, y, z) / f_XZ (x, z) = f_XYZ (x, y, z) / f_XtildeYZ (x, y, z) := by
  refine ⟨?_, by rw [hmx]⟩
  rw [modelXGROEVal_apply, div_eq_div_iff hYZ hXZ]; exact hbayes

variable [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]

/-- **Validity of `modelXGROEVal`** under `modelXNull K` when
`f_YZ (y, z) = ∫ x, f_YXZ (x, y, z) ∂K z`. -/
theorem isEVariableFor_modelXGROEVal [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {f_YXZ : 𝓧 × 𝓨 × 𝓩 → ℝ} {f_YZ : 𝓨 × 𝓩 → ℝ}
    (hf_YXZ : Measurable f_YXZ) (hf_YZ : Measurable f_YZ)
    (hf_nn : ∀ p, 0 ≤ f_YXZ p)
    (hf_int : ∀ y z, Integrable (fun x ↦ f_YXZ (x, y, z)) (K z))
    (hf_marg : ∀ y z, f_YZ (y, z) = ∫ x, f_YXZ (x, y, z) ∂K z) :
    IsEVariableFor (modelXGROEVal f_YXZ f_YZ) (modelXNull K) := by
  intro P hP
  have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_modelXNull hP
  have hP_eq := eq_map_compProd_of_mem_modelXNull hP
  have hYZ_nn : ∀ yz, 0 ≤ f_YZ yz := fun yz ↦ by
    rw [hf_marg yz.1 yz.2]; exact integral_nonneg fun x ↦ hf_nn (x, yz.1, yz.2)
  have hE_meas : Measurable (modelXGROEVal f_YXZ f_YZ) :=
    hf_YXZ.div (hf_YZ.comp (measurable_fst.comp measurable_snd |>.prodMk
      (measurable_snd.comp measurable_snd)))
  have hE_nn : ∀ p, 0 ≤ modelXGROEVal f_YXZ f_YZ p := fun p ↦
    div_nonneg (hf_nn p) (hYZ_nn (p.2.1, p.2.2))
  have hlint_le : ∫⁻ p, ENNReal.ofReal (modelXGROEVal f_YXZ f_YZ p) ∂P ≤ 1 := by
    let α : (𝓨 × 𝓩) × 𝓧 → 𝓧 × 𝓨 × 𝓩 := fun q ↦ (q.2, q.1.1, q.1.2)
    have hα : Measurable α := by fun_prop
    conv_lhs => rw [hP_eq]
    rw [lintegral_map (f := fun p ↦ ENNReal.ofReal (modelXGROEVal f_YXZ f_YZ p))
      hE_meas.ennreal_ofReal hα,
      Measure.lintegral_compProd (f := fun q ↦ ENNReal.ofReal (modelXGROEVal f_YXZ f_YZ (α q)))
        (hE_meas.ennreal_ofReal.comp hα)]
    have hinner : ∀ yz : 𝓨 × 𝓩,
        ∫⁻ x, ENNReal.ofReal (modelXGROEVal f_YXZ f_YZ (x, yz.1, yz.2)) ∂K yz.2 ≤ 1 := fun yz ↦ by
      by_cases h0 : f_YZ yz = 0
      · simp only [modelXGROEVal_def, h0, div_zero, ENNReal.ofReal_zero, lintegral_zero, zero_le]
      · have hpos : 0 < f_YZ yz := lt_of_le_of_ne (hYZ_nn yz) (Ne.symm h0)
        have hrew : (fun x ↦ ENNReal.ofReal (modelXGROEVal f_YXZ f_YZ (x, yz.1, yz.2))) =
            fun x ↦ ENNReal.ofReal (f_YZ yz)⁻¹ * ENNReal.ofReal (f_YXZ (x, yz.1, yz.2)) := by
          ext x
          rw [modelXGROEVal_apply, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
        have hm_x : Measurable (fun x ↦ f_YXZ (x, yz.1, yz.2)) := by fun_prop
        rw [hrew, lintegral_const_mul _ hm_x.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal (hf_int yz.1 yz.2)
            (Eventually.of_forall fun x ↦ hf_nn (x, yz.1, yz.2)),
          ← hf_marg yz.1 yz.2, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
    calc ∫⁻ yz, ∫⁻ x, ENNReal.ofReal (modelXGROEVal f_YXZ f_YZ (x, yz.1, yz.2))
            ∂(Kernel.prodMkLeft 𝓨 K) yz ∂P.map (fun p ↦ (p.2.1, p.2.2))
        ≤ ∫⁻ _yz, (1 : ℝ≥0∞) ∂P.map (fun p ↦ (p.2.1, p.2.2)) :=
          lintegral_mono fun yz ↦ by simpa only [Kernel.prodMkLeft_apply] using hinner yz
      _ = 1 := by simp
  have hint : Integrable (modelXGROEVal f_YXZ f_YZ) P := by
    refine ⟨hE_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hE_nn)]
    exact hlint_le.trans_lt ENNReal.one_lt_top
  refine ⟨hint, Eventually.of_forall hE_nn, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hE_nn)]
  exact hlint_le

/-- **Proposition B.2 (`modelXNull K`)**: `modelXGROEVal f_YXZ f_YZ` is GRO for `modelXNull K`
against any probability measure `Q` whose Radon–Nikodym density with respect to its null projection
`((Q.map (Y, Z)) ⊗ₘ K.prodMkLeft 𝓨).map ...` is `modelXGROEVal f_YXZ f_YZ`. -/
theorem isGROFor_modelXGROEVal [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {Q : Measure (𝓧 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {f_YXZ : 𝓧 × 𝓨 × 𝓩 → ℝ} {f_YZ : 𝓨 × 𝓩 → ℝ}
    (hf_YXZ : Measurable f_YXZ) (hf_YZ : Measurable f_YZ)
    (hf_nn : ∀ p, 0 ≤ f_YXZ p)
    (hf_int : ∀ y z, Integrable (fun x ↦ f_YXZ (x, y, z)) (K z))
    (hf_marg : ∀ y z, f_YZ (y, z) = ∫ x, f_YXZ (x, y, z) ∂K z)
    (hQ : Q = (((Q.map (fun p ↦ (p.2.1, p.2.2))) ⊗ₘ Kernel.prodMkLeft 𝓨 K).map
        (fun q ↦ (q.2, q.1.1, q.1.2))).withDensity
        (fun p ↦ ENNReal.ofReal (modelXGROEVal f_YXZ f_YZ p)))
    (hint_log : Integrable (fun p ↦ Real.log (modelXGROEVal f_YXZ f_YZ p)) Q) :
    IsGROFor Q (modelXNull K) (modelXGROEVal f_YXZ f_YZ) := by
  let P_null : Measure (𝓧 × 𝓨 × 𝓩) :=
    ((Q.map (fun p ↦ (p.2.1, p.2.2))) ⊗ₘ Kernel.prodMkLeft 𝓨 K).map
      (fun q ↦ (q.2, q.1.1, q.1.2))
  have hP_null : P_null ∈ modelXNull K := by
    refine mem_modelXNull_iff_compProd.mpr ⟨inferInstance, ?_⟩
    dsimp only [P_null]
    have h1 : (((Q.map (fun p ↦ (p.2.1, p.2.2))) ⊗ₘ Kernel.prodMkLeft 𝓨 K).map
        (fun q : (𝓨 × 𝓩) × 𝓧 ↦ (q.2, q.1.1, q.1.2))).map (fun p ↦ ((p.2.1, p.2.2), p.1)) =
        (Q.map (fun p ↦ (p.2.1, p.2.2))) ⊗ₘ Kernel.prodMkLeft 𝓨 K := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id
    have h2 : (((Q.map (fun p ↦ (p.2.1, p.2.2))) ⊗ₘ Kernel.prodMkLeft 𝓨 K).map
        (fun q : (𝓨 × 𝓩) × 𝓧 ↦ (q.2, q.1.1, q.1.2))).map (fun p ↦ (p.2.1, p.2.2)) =
        Q.map (fun p ↦ (p.2.1, p.2.2)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.fst_compProd _ _
    rw [h1, h2]
  exact isGROFor_of_withDensity_null hP_null hQ
    (isEVariableFor_modelXGROEVal hf_YXZ hf_YZ hf_nn hf_int hf_marg) hint_log

end ModelXTable

section PfxCITable

variable {𝓨 𝓩 𝓣 : Type*}

/-- **Push-Forward Model-X CI GRO E-Variable** (`E^{\textnormal{PFX-CI}}`, Table 1):
`f_TYZ (t, y, z) / f_TtildeYZ (t, y, z)` evaluated on `q = (t̃, t, y, z)`. -/
@[expose] noncomputable def pfxCIGROEVal (f_TYZ f_TtildeYZ : 𝓣 × 𝓨 × 𝓩 → ℝ)
    (q : 𝓣 × 𝓣 × 𝓨 × 𝓩) : ℝ :=
  f_TYZ (q.2.1, q.2.2.1, q.2.2.2) / f_TtildeYZ (q.2.1, q.2.2.1, q.2.2.2)

/-- Definitional expansion of `pfxCIGROEVal`. -/
lemma pfxCIGROEVal_def (f_TYZ f_TtildeYZ : 𝓣 × 𝓨 × 𝓩 → ℝ) (q : 𝓣 × 𝓣 × 𝓨 × 𝓩) :
    pfxCIGROEVal f_TYZ f_TtildeYZ q =
      f_TYZ (q.2.1, q.2.2.1, q.2.2.2) / f_TtildeYZ (q.2.1, q.2.2.1, q.2.2.2) := rfl

/-- Pointwise evaluation of `pfxCIGROEVal`. -/
@[simp, grind =]
lemma pfxCIGROEVal_apply (f_TYZ f_TtildeYZ : 𝓣 × 𝓨 × 𝓩 → ℝ)
    (ttilde t : 𝓣) (y : 𝓨) (z : 𝓩) :
    pfxCIGROEVal f_TYZ f_TtildeYZ (ttilde, t, y, z) =
      f_TYZ (t, y, z) / f_TtildeYZ (t, y, z) := rfl

variable [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [MeasurableSpace 𝓣]

private lemma pfxCINull_disintegration [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    {Ksharp : Kernel (𝓨 × 𝓩) 𝓣} [IsMarkovKernel Ksharp]
    {P : Measure (𝓣 × 𝓣 × 𝓨 × 𝓩)} (hP : P ∈ pfxCINull Ksharp) :
    P.map Prod.snd = ((P.map (fun q ↦ q.2.2)) ⊗ₘ Ksharp).map
      (fun u : (𝓨 × 𝓩) × 𝓣 ↦ (u.2, u.1)) := by
  obtain ⟨hprobP, hswapP, hcdP⟩ := hP
  have hcomp_full : P.map Prod.swap = (P.map Prod.snd) ⊗ₘ Kernel.prodMkLeft 𝓣 Ksharp :=
    (condDistrib_ae_eq_iff_measure_eq_compProd measurable_snd.aemeasurable
      measurable_fst.aemeasurable (Kernel.prodMkLeft 𝓣 Ksharp)).mp hcdP
  have hPsnd_swap : P.map Prod.snd = P.map (fun q ↦ (q.1, q.2.2)) := by
    conv_lhs => rw [← hswapP]
    rw [Measure.map_map measurable_snd (by fun_prop)]; congr 1
  have hdis : (P.map Prod.snd).map (fun r : 𝓣 × 𝓨 × 𝓩 ↦ (r.2, r.1)) =
      (P.map (fun q ↦ q.2.2)) ⊗ₘ Ksharp := by
    have hlhs : (P.map Prod.snd).map (fun r : 𝓣 × 𝓨 × 𝓩 ↦ (r.2, r.1)) =
        (P.map Prod.swap).map (fun r : (𝓣 × 𝓨 × 𝓩) × 𝓣 ↦ (r.1.2, r.2)) := by
      conv_lhs => rw [hPsnd_swap]
      rw [Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) measurable_swap]; rfl
    have hyz : P.map (fun q ↦ q.2.2) = (P.map Prod.snd).map Prod.snd := by
      rw [Measure.map_map measurable_snd measurable_snd]; rfl
    rw [hlhs, hcomp_full, hyz]; ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop)),
      Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]; rfl
  rw [← hdis, Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id.symm

/-- **Validity of `pfxCIGROEVal`** under `pfxCINull Ksharp` when `f_TYZ / f_TtildeYZ` integrates to
at most `1` under `Ksharp (y, z)` for every `(y, z)`. -/
theorem isEVariableFor_pfxCIGROEVal [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    {Ksharp : Kernel (𝓨 × 𝓩) 𝓣} [IsMarkovKernel Ksharp]
    {f_TYZ f_TtildeYZ : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1 : Measurable f_TYZ) (hf2 : Measurable f_TtildeYZ)
    (hf1_nn : ∀ r, 0 ≤ f_TYZ r) (hf2_nn : ∀ r, 0 ≤ f_TtildeYZ r)
    (hK_int : ∀ yz : 𝓨 × 𝓩,
      ∫⁻ t, ENNReal.ofReal (f_TYZ (t, yz.1, yz.2) / f_TtildeYZ (t, yz.1, yz.2)) ∂Ksharp yz ≤ 1) :
    IsEVariableFor (pfxCIGROEVal f_TYZ f_TtildeYZ) (pfxCINull Ksharp) := by
  intro P hP
  have hdis := pfxCINull_disintegration hP
  obtain ⟨hprobP, _, _⟩ := hP
  have hE_meas : Measurable (pfxCIGROEVal f_TYZ f_TtildeYZ) :=
    (hf1.div hf2).comp measurable_snd
  have hE_nn : ∀ q, 0 ≤ pfxCIGROEVal f_TYZ f_TtildeYZ q := fun q ↦
    div_nonneg (hf1_nn _) (hf2_nn _)
  have hlint_le : ∫⁻ q, ENNReal.ofReal (pfxCIGROEVal f_TYZ f_TtildeYZ q) ∂P ≤ 1 := by
    have h1 : ∫⁻ q, ENNReal.ofReal (pfxCIGROEVal f_TYZ f_TtildeYZ q) ∂P =
        ∫⁻ r, ENNReal.ofReal (f_TYZ r / f_TtildeYZ r) ∂P.map Prod.snd :=
      (lintegral_map (hf1.div hf2).ennreal_ofReal measurable_snd).symm
    rw [h1, hdis,
      lintegral_map (f := fun r ↦ ENNReal.ofReal (f_TYZ r / f_TtildeYZ r))
        (hf1.div hf2).ennreal_ofReal (by fun_prop),
      Measure.lintegral_compProd
        (f := fun u : (𝓨 × 𝓩) × 𝓣 ↦ ENNReal.ofReal (f_TYZ (u.2, u.1) / f_TtildeYZ (u.2, u.1)))
        ((hf1.div hf2).ennreal_ofReal.comp (measurable_snd.prodMk measurable_fst))]
    calc ∫⁻ yz, ∫⁻ t, ENNReal.ofReal (f_TYZ (t, yz.1, yz.2) / f_TtildeYZ (t, yz.1, yz.2))
            ∂Ksharp yz ∂P.map (fun q ↦ q.2.2)
        ≤ ∫⁻ _yz, (1 : ℝ≥0∞) ∂P.map (fun q ↦ q.2.2) := lintegral_mono hK_int
      _ = 1 := by simp
  have hint : Integrable (pfxCIGROEVal f_TYZ f_TtildeYZ) P := by
    refine ⟨hE_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hE_nn)]
    exact hlint_le.trans_lt ENNReal.one_lt_top
  refine ⟨hint, Eventually.of_forall hE_nn, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hE_nn)]
  exact hlint_le

/-- **Proposition B.2 (`pfxCINull Ksharp`)**: `pfxCIGROEVal f_TYZ f_TtildeYZ` is GRO for
`pfxCINull Ksharp` against any probability measure `Q` whose Radon–Nikodym density with respect to
its null projection `((Q.map (Y, Z)) ⊗ₘ (Ksharp ×ₖ Ksharp)).map ...` is
`pfxCIGROEVal f_TYZ f_TtildeYZ`. -/
theorem isGROFor_pfxCIGROEVal [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    {Ksharp : Kernel (𝓨 × 𝓩) 𝓣} [IsMarkovKernel Ksharp]
    {Q : Measure (𝓣 × 𝓣 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {f_TYZ f_TtildeYZ : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1 : Measurable f_TYZ) (hf2 : Measurable f_TtildeYZ)
    (hf1_nn : ∀ r, 0 ≤ f_TYZ r) (hf2_nn : ∀ r, 0 ≤ f_TtildeYZ r)
    (hK_int : ∀ yz : 𝓨 × 𝓩,
      ∫⁻ t, ENNReal.ofReal (f_TYZ (t, yz.1, yz.2) / f_TtildeYZ (t, yz.1, yz.2)) ∂Ksharp yz ≤ 1)
    (hQ : Q = (((Q.map (fun q ↦ q.2.2)) ⊗ₘ (Ksharp ×ₖ Ksharp)).map
        (fun u : (𝓨 × 𝓩) × (𝓣 × 𝓣) ↦ (u.2.1, u.2.2, u.1.1, u.1.2))).withDensity
        (fun q ↦ ENNReal.ofReal (pfxCIGROEVal f_TYZ f_TtildeYZ q)))
    (hint_log : Integrable (fun q ↦ Real.log (pfxCIGROEVal f_TYZ f_TtildeYZ q)) Q) :
    IsGROFor Q (pfxCINull Ksharp) (pfxCIGROEVal f_TYZ f_TtildeYZ) := by
  let μYZ := Q.map (fun q ↦ q.2.2)
  let α : (𝓨 × 𝓩) × (𝓣 × 𝓣) → 𝓣 × 𝓣 × 𝓨 × 𝓩 := fun u ↦ (u.2.1, u.2.2, u.1.1, u.1.2)
  have hα : Measurable α := by fun_prop
  let P_null : Measure (𝓣 × 𝓣 × 𝓨 × 𝓩) := (μYZ ⊗ₘ (Ksharp ×ₖ Ksharp)).map α
  have hP_swap : P_null.map (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) = P_null := by
    dsimp only [P_null]
    rw [Measure.map_map (by fun_prop) hα]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply hα hs,
      Measure.compProd_apply (hs.preimage (by fun_prop)),
      Measure.compProd_apply (hs.preimage hα)]
    refine lintegral_congr fun yz ↦ ?_
    rw [Kernel.prod_apply]
    have hsw : MeasurePreserving Prod.swap ((Ksharp yz).prod (Ksharp yz))
        ((Ksharp yz).prod (Ksharp yz)) := ⟨measurable_swap, Measure.prod_swap⟩
    exact hsw.measure_preimage (measurable_prodMk_left (hs.preimage hα)).nullMeasurableSet
  have hP_cd : condDistrib (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ q.1) (fun q ↦ q.2) P_null
      =ᵐ[P_null.map (fun q ↦ q.2)] Kernel.prodMkLeft 𝓣 Ksharp := by
    refine (condDistrib_ae_eq_iff_measure_eq_compProd measurable_snd.aemeasurable
      measurable_fst.aemeasurable (Kernel.prodMkLeft 𝓣 Ksharp)).mpr ?_
    have hPsnd : P_null.map Prod.snd = (μYZ ⊗ₘ Ksharp).map (fun u : (𝓨 × 𝓩) × 𝓣 ↦ (u.2, u.1)) := by
      dsimp only [P_null]
      rw [Measure.map_map measurable_snd hα]; ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs,
        Measure.compProd_apply (hs.preimage (by fun_prop)),
        Measure.compProd_apply (hs.preimage (by fun_prop))]
      refine lintegral_congr fun yz ↦ ?_
      rw [Kernel.prod_apply,
        Measure.prod_apply (measurable_prodMk_left (hs.preimage (measurable_snd.comp hα)))]
      have hpre : ∀ t₁ : 𝓣, (Ksharp yz) (Prod.mk t₁ ⁻¹'
          (Prod.mk yz ⁻¹' ((Prod.snd ∘ α) ⁻¹' s))) =
          (Ksharp yz) (Prod.mk yz ⁻¹'
            ((fun u : (𝓨 × 𝓩) × 𝓣 ↦ (u.2, u.1)) ⁻¹' s)) := fun _ ↦ rfl
      rw [lintegral_congr hpre, lintegral_const, measure_univ, mul_one]
    ext s hs
    have hmap_sw : P_null.map Prod.swap = (μYZ ⊗ₘ (Ksharp ×ₖ Ksharp)).map (Prod.swap ∘ α) := by
      dsimp only [P_null]; rw [Measure.map_map measurable_swap hα]
    change (P_null.map Prod.swap) s = (P_null.map Prod.snd ⊗ₘ Kernel.prodMkLeft 𝓣 Ksharp) s
    rw [hmap_sw, Measure.map_apply (measurable_swap.comp hα) hs,
      Measure.compProd_apply (hs.preimage (measurable_swap.comp hα)), Measure.compProd_apply hs,
      hPsnd,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (by fun_prop),
      Measure.lintegral_compProd
        (f := fun a : (𝓨 × 𝓩) × 𝓣 ↦
          (Kernel.prodMkLeft 𝓣 Ksharp (a.2, a.1)) (Prod.mk (a.2, a.1) ⁻¹' s))
        ((Kernel.measurable_kernel_prodMk_left hs).comp (measurable_snd.prodMk measurable_fst))]
    refine lintegral_congr fun yz ↦ ?_
    rw [Kernel.prod_apply,
      Measure.prod_apply_symm (measurable_prodMk_left (hs.preimage (measurable_swap.comp hα)))]
    have hsec : ∀ t₂ : 𝓣, (Ksharp yz) ((fun t₁ : 𝓣 ↦ (t₁, t₂)) ⁻¹'
        (Prod.mk yz ⁻¹' ((Prod.swap ∘ α) ⁻¹' s))) =
        (Kernel.prodMkLeft 𝓣 Ksharp ((yz, t₂).2, (yz, t₂).1))
          (Prod.mk ((yz, t₂).2, (yz, t₂).1) ⁻¹' s) := fun t₂ ↦ by
      rw [Kernel.prodMkLeft_apply]; rfl
    exact lintegral_congr hsec
  exact isGROFor_of_withDensity_null ⟨inferInstance, hP_swap, hP_cd⟩ hQ
    (isEVariableFor_pfxCIGROEVal hf1 hf2 hf1_nn hf2_nn hK_int) hint_log

end PfxCITable

section ExchTables

variable {𝓨 𝓩 𝓣 : Type*}

/-- **`B`-Conditional Exchangeability GRO E-Variable** (`E^{\textnormal{cond exch}}_B`, Table 1). -/
@[expose] noncomputable def condExchGROEVal (B : ℕ) (f : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ)
    (p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩) : ℝ :=
  f p / ((1 / (Nat.factorial (B + 1) : ℝ)) *
    ∑ σ : Equiv.Perm (Fin (B + 1)), f (p.1 ∘ σ, p.2))

/-- Definitional expansion of `condExchGROEVal`. -/
lemma condExchGROEVal_def (B : ℕ) (f : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ)
    (p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩) :
    condExchGROEVal B f p =
      f p / ((1 / (Nat.factorial (B + 1) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (B + 1)), f (p.1 ∘ σ, p.2)) := rfl

/-- Pointwise evaluation of `condExchGROEVal`. -/
@[simp, grind =]
lemma condExchGROEVal_apply (B : ℕ) (f : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ)
    (v : Fin (B + 1) → 𝓣) (yz : 𝓨 × 𝓩) :
    condExchGROEVal B f (v, yz) =
      f (v, yz) / ((1 / (Nat.factorial (B + 1) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (B + 1)), f (v ∘ σ, yz)) := rfl

/-- **`B`-Exchangeability GRO E-Variable** (`E^{\textnormal{exch}}_B`, Table 1). -/
@[expose] noncomputable def bExchGROEVal (B : ℕ) (f : (Fin (B + 1) → 𝓣) → ℝ)
    (v : Fin (B + 1) → 𝓣) : ℝ :=
  f v / ((1 / (Nat.factorial (B + 1) : ℝ)) *
    ∑ σ : Equiv.Perm (Fin (B + 1)), f (v ∘ σ))

/-- Definitional expansion of `bExchGROEVal`. -/
lemma bExchGROEVal_def (B : ℕ) (f : (Fin (B + 1) → 𝓣) → ℝ) (v : Fin (B + 1) → 𝓣) :
    bExchGROEVal B f v =
      f v / ((1 / (Nat.factorial (B + 1) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (B + 1)), f (v ∘ σ)) := rfl

/-- Pointwise evaluation of `bExchGROEVal`. -/
@[simp, grind =]
lemma bExchGROEVal_apply (B : ℕ) (f : (Fin (B + 1) → 𝓣) → ℝ) (v : Fin (B + 1) → 𝓣) :
    bExchGROEVal B f v =
      f v / ((1 / (Nat.factorial (B + 1) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (B + 1)), f (v ∘ σ)) := rfl

variable [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [MeasurableSpace 𝓣]

/-- **Validity of `condExchGROEVal B f`** under `condExchNull B`. -/
theorem isEVariableFor_condExchGROEVal (B : ℕ) {f : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ}
    (hf : Measurable f) (hf_nn : ∀ p, 0 ≤ f p) :
    IsEVariableFor (condExchGROEVal B f) (condExchNull B) :=
  isEVariableFor_permGRO (act := fun σ p ↦ (p.1 ∘ σ, p.2))
    (fun σ ↦ ((Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp measurable_fst).prodMk
      measurable_snd))
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hf hf_nn

/-- **Proposition B.2 (`condExchNull B`)**: `condExchGROEVal B f` is GRO for `condExchNull B`. -/
theorem isGROFor_condExchGROEVal (B : ℕ) {μ : Measure ((Fin (B + 1) → 𝓣) × 𝓨 × 𝓩)}
    (hμ : ∀ σ : Equiv.Perm (Fin (B + 1)), μ.map (fun p ↦ (p.1 ∘ σ, p.2)) = μ)
    {f : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ} (hf : Measurable f) (hf_nn : ∀ p, 0 ≤ f p)
    (hf_int : ∫⁻ p, ENNReal.ofReal (f p) ∂μ = 1) :
    IsGROFor (μ.withDensity (fun p ↦ ENNReal.ofReal (f p))) (condExchNull B)
      (condExchGROEVal B f) :=
  isGROFor_permGRO (act := fun σ p ↦ (p.1 ∘ σ, p.2))
    (fun σ ↦ ((Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp measurable_fst).prodMk
      measurable_snd))
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hμ hf hf_nn hf_int

/-- **Validity of `bExchGROEVal B f`** under `bExchNull B`. -/
theorem isEVariableFor_bExchGROEVal (B : ℕ) {f : (Fin (B + 1) → 𝓣) → ℝ}
    (hf : Measurable f) (hf_nn : ∀ v, 0 ≤ f v) :
    IsEVariableFor (bExchGROEVal B f) (bExchNull B) :=
  isEVariableFor_permGRO (act := fun σ v ↦ v ∘ σ)
    (fun σ ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hf hf_nn

/-- **Proposition B.2 (`bExchNull B`)**: `bExchGROEVal B f` is GRO for `bExchNull B`. -/
theorem isGROFor_bExchGROEVal (B : ℕ) {μ : Measure (Fin (B + 1) → 𝓣)}
    (hμ : ∀ σ : Equiv.Perm (Fin (B + 1)), μ.map (· ∘ σ) = μ)
    {f : (Fin (B + 1) → 𝓣) → ℝ} (hf : Measurable f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_int : ∫⁻ v, ENNReal.ofReal (f v) ∂μ = 1) :
    IsGROFor (μ.withDensity (fun v ↦ ENNReal.ofReal (f v))) (bExchNull B)
      (bExchGROEVal B f) :=
  isGROFor_permGRO (act := fun σ v ↦ v ∘ σ)
    (fun σ ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hμ hf hf_nn hf_int

end ExchTables

/-- **Symmetry GRO E-Variable** (`E^{\mathrm{sym}}`, Table 1):
`f d / ((1 / 2) * (f d + f (-d)))`. -/
@[expose] noncomputable def symGROEVal (f : ℝ → ℝ) (d : ℝ) : ℝ :=
  f d / ((1 / 2 : ℝ) * (f d + f (-d)))

/-- Definitional expansion of `symGROEVal`. -/
lemma symGROEVal_def (f : ℝ → ℝ) (d : ℝ) :
    symGROEVal f d = f d / ((1 / 2 : ℝ) * (f d + f (-d))) := rfl

/-- Pointwise evaluation of `symGROEVal`. -/
@[simp, grind =]
lemma symGROEVal_apply (f : ℝ → ℝ) (d : ℝ) :
    symGROEVal f d = f d / ((1 / 2 : ℝ) * (f d + f (-d))) := rfl

/-- **Validity of `symGROEVal f`** under `symNull`. -/
theorem isEVariableFor_symGROEVal {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ d, 0 ≤ f d) :
    IsEVariableFor (symGROEVal f) symNull :=
  isEVariableFor_involutionGRO measurable_neg neg_neg hf hf_nn

/-- **Validity of the difference pullback `(t, ttilde) ↦ symGROEVal f (ttilde - t)`** under
`exchNull` on `ℝ × ℝ`. -/
theorem isEVariableFor_symGROEVal_sub {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ d, 0 ≤ f d) :
    IsEVariableFor (fun p : ℝ × ℝ ↦ symGROEVal f (p.2 - p.1)) exchNull := by
  intro P hP
  have hsym := isEVariableFor_symGROEVal hf hf_nn _ (map_sub_mem_symNull hP)
  have hsub_m : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) := measurable_snd.sub measurable_fst
  have hf_m : Measurable (symGROEVal f) :=
    hf.div (measurable_const.mul (hf.add (hf.comp measurable_neg)))
  refine ⟨(integrable_map_measure hf_m.aestronglyMeasurable hsub_m.aemeasurable).mp hsym.integrable,
    Eventually.of_forall fun p ↦ div_nonneg (hf_nn _) (mul_nonneg (by positivity)
      (add_nonneg (hf_nn _) (hf_nn _))), ?_⟩
  rw [← integral_map hsub_m.aemeasurable hf_m.aestronglyMeasurable]
  exact hsym.integral_le_one

/-- **Proposition B.2 (`symNull`)**: against `Q = μ.withDensity (ofReal ∘ f)` for a
negation-invariant measure `μ` on `ℝ`, `symGROEVal f` is GRO for `symNull`. -/
theorem isGROFor_symGROEVal {μ : Measure ℝ} (hμ_neg : μ.map Neg.neg = μ)
    {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ d, 0 ≤ f d)
    (hf_int : ∫⁻ d, ENNReal.ofReal (f d) ∂μ = 1) :
    IsGROFor (μ.withDensity (fun d ↦ ENNReal.ofReal (f d))) symNull (symGROEVal f) :=
  isGROFor_involutionGRO measurable_neg neg_neg hμ_neg hf hf_nn hf_int

end Table1GRO

end Papers.arxiv_2610_11388

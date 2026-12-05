module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Diadie Ba, "Bias-Corrected
   Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete
   Bivariate Case: Theory and an Application to Motor Insurance", arXiv:2610.02558,
   https://arxiv.org/abs/2610.02558. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02558.Defs
public import PaperLib.InformationTheory.Entropy.EmpiricalBias
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bias-Corrected Estimators and Finite-Sample Bias Expansions

This module formalizes Section 3 of Amadou Diadié Bâ (*Bias-Corrected
Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete Bivariate
Case: Theory and an Application to Motor Insurance*, `arXiv:2610.02558`):

1. **Bias-corrected estimators**: `corrJointEntropy`, `corrCondEntropy`, and `corrMutualInfo`
   (`\eqref{eq:corrjoint}`, `\eqref{eq:corrcond}`, `\eqref{eq:corrmi}`), together with their
   decompositions into `InformationTheory.millerMadowEntropy`.
2. **Integrability and univariate-reduction transport**: integrability of all six plug-in and
   bias-corrected estimators, positivity of marginals under full joint support, and transport of
   `iIndepFun` and `HasLaw` across univariate reductions `e : α × β ≃ γ` and marginals.
3. **Finite-sample and asymptotic bias theorems**: general support-cardinality bounds as well as
   full-support `O(n⁻²)` and `o(1/n)` bias formulas for joint entropy,
   conditional entropy, and mutual information, plus
   the bundled summary table.
-/

public section

open scoped BigOperators ENNReal NNReal
open Asymptotics Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_02558

noncomputable section CorrectedEstimators

/-- Bias-corrected joint entropy estimator
`H^{(corr)}(\hat p_{(X,Y)}) = H(\hat p_{(X,Y)}) + (|α||β| - 1) / (2n)` (`\eqref{eq:corrjoint}`). -/
@[expose] def corrJointEntropy {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) : ℝ :=
  plugInJointEntropy xy + ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ))

/-- Definitional unfolding of `corrJointEntropy`. -/
lemma corrJointEntropy_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    corrJointEntropy xy =
      plugInJointEntropy xy +
        ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ)) := rfl

/-- Identification of `corrJointEntropy` with the bivariate `InformationTheory.millerMadowEntropy`.
-/
lemma corrJointEntropy_eq_millerMadowEntropy {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    corrJointEntropy xy = millerMadowEntropy xy := by
  rw [corrJointEntropy_def, plugInJointEntropy_def, jointEntropy_def, millerMadowEntropy_def,
    Fintype.card_prod, Nat.cast_mul]

/-- Univariate reduction of `corrJointEntropy` to `InformationTheory.millerMadowEntropy` along
`e : α × β ≃ γ`. -/
lemma corrJointEntropy_comp_symm {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (e : α × β ≃ γ) {n : ℕ} [NeZero n]
    (z : Fin n → γ) :
    corrJointEntropy (fun ℓ ↦ e.symm (z ℓ)) = millerMadowEntropy z := by
  rw [corrJointEntropy_def, plugInJointEntropy_comp_symm e z, millerMadowEntropy_def,
    ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]

/-- Bias-corrected conditional entropy estimator
`H^{(corr)}(\hat p_{Y|X}) = H(\hat p_{Y|X}) + |α|(|β| - 1) / (2n)` (`\eqref{eq:corrcond}`). -/
@[expose] def corrCondEntropy {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) : ℝ :=
  plugInCondEntropy xy + ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))

/-- Definitional unfolding of `corrCondEntropy`. -/
lemma corrCondEntropy_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    corrCondEntropy xy =
      plugInCondEntropy xy +
        ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)) := rfl

/-- Decomposition of `corrCondEntropy` as a difference of Miller–Madow entropy estimators. -/
lemma corrCondEntropy_eq_sub_millerMadow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    corrCondEntropy xy = millerMadowEntropy xy - millerMadowEntropy (fun ℓ ↦ (xy ℓ).1) := by
  rw [corrCondEntropy_def, plugInCondEntropy_eq_sub, millerMadowEntropy_def,
    millerMadowEntropy_def, Fintype.card_prod, Nat.cast_mul]
  ring

/-- Bias-corrected mutual information estimator
`I^{(corr)}(\hat p_{X:Y}) = I(\hat p_{X:Y}) - (|α| - 1)(|β| - 1) / (2n)` (`\eqref{eq:corrmi}`). -/
@[expose] def corrMutualInfo {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) : ℝ :=
  plugInMutualInfo xy -
    (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))

/-- Definitional unfolding of `corrMutualInfo`. -/
lemma corrMutualInfo_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    corrMutualInfo xy =
      plugInMutualInfo xy -
        (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)) := rfl

/-- Decomposition of `corrMutualInfo` in terms of marginal and joint Miller–Madow entropy
estimators. -/
lemma corrMutualInfo_eq_add_sub_millerMadow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    corrMutualInfo xy =
      millerMadowEntropy (fun ℓ ↦ (xy ℓ).1) + millerMadowEntropy (fun ℓ ↦ (xy ℓ).2) -
        millerMadowEntropy xy := by
  rw [corrMutualInfo_def, plugInMutualInfo_eq_add_sub, millerMadowEntropy_def,
    millerMadowEntropy_def, millerMadowEntropy_def, Fintype.card_prod, Nat.cast_mul]
  ring

end CorrectedEstimators

section IntegrabilityAndTransport

/-- Full joint positivity implies strict positivity of the first marginal `PMF`. -/
lemma marginalFst_pos_of_pos {α β : Type*} (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) (i : α) : 0 < marginalFst p i := by
  obtain ⟨z₀, _⟩ := p.support_nonempty
  rw [marginalFst_def, PMF.map_fst_apply]
  exact lt_of_lt_of_le (hp (i, z₀.2)) (le_tsum (fun j ↦ p (i, j)) z₀.2)

/-- Full joint positivity implies strict positivity of the second marginal `PMF`. -/
lemma marginalSnd_pos_of_pos {α β : Type*} (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) (j : β) : 0 < marginalSnd p j := by
  obtain ⟨z₀, _⟩ := p.support_nonempty
  rw [marginalSnd_def, PMF.map_snd_apply]
  exact lt_of_lt_of_le (hp (z₀.1, j)) (le_tsum (fun i ↦ p (i, j)) z₀.1)

/-- Pulling back an independent family along the inverse reduction `e.symm : γ → α × β`
preserves mutual independence. -/
lemma iIndepFun_comp_symm {Ω ι α β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [Finite γ] (e : α × β ≃ γ) {Z : ι → Ω → γ} (hZ : iIndepFun Z P) :
    iIndepFun (fun k ω ↦ e.symm (Z k ω)) P :=
  hZ.comp (fun _ ↦ e.symm) (fun _ ↦ measurable_of_countable e.symm)

/-- Pulling back a random variable with law `jointToUnivPMF e p` along `e.symm` yields law `p`. -/
lemma hasLaw_comp_symm {Ω α β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [Finite γ] (e : α × β ≃ γ) (p : PMF (α × β)) {Z : Ω → γ}
    (hZ : HasLaw Z (jointToUnivPMF e p).toMeasure P) :
    HasLaw (fun ω ↦ e.symm (Z ω)) p.toMeasure P := by
  have he : Measurable e.symm := measurable_of_countable e.symm
  have hlaw : HasLaw e.symm p.toMeasure (jointToUnivPMF e p).toMeasure :=
    { aemeasurable := he.aemeasurable
      map_eq := by
        rw [PMF.toMeasure_map e.symm (jointToUnivPMF e p) he, ← univToJointPMF_def,
          univToJointPMF_jointToUnivPMF] }
  exact hlaw.comp hZ

/-- First-coordinate projection preserves mutual independence of a family of pairs. -/
lemma iIndepFun_fst {Ω ι α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSpace β] {XY : ι → Ω → α × β} (hXY : iIndepFun XY P) :
    iIndepFun (fun k ω ↦ (XY k ω).1) P :=
  hXY.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

/-- Second-coordinate projection preserves mutual independence of a family of pairs. -/
lemma iIndepFun_snd {Ω ι α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSpace β] {XY : ι → Ω → α × β} (hXY : iIndepFun XY P) :
    iIndepFun (fun k ω ↦ (XY k ω).2) P :=
  hXY.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)

/-- First-coordinate projection maps a bivariate law `p` to `marginalFst p`. -/
lemma hasLaw_fst {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSpace β] (p : PMF (α × β)) {XY : Ω → α × β}
    (hXY : HasLaw XY p.toMeasure P) :
    HasLaw (fun ω ↦ (XY ω).1) (marginalFst p).toMeasure P :=
  HasLaw.comp (ν := (marginalFst p).toMeasure)
    ⟨measurable_fst.aemeasurable,
      by rw [PMF.toMeasure_map Prod.fst p measurable_fst, marginalFst_def]⟩
    hXY

/-- Second-coordinate projection maps a bivariate law `p` to `marginalSnd p`. -/
lemma hasLaw_snd {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSpace β] (p : PMF (α × β)) {XY : Ω → α × β}
    (hXY : HasLaw XY p.toMeasure P) :
    HasLaw (fun ω ↦ (XY ω).2) (marginalSnd p).toMeasure P :=
  HasLaw.comp (ν := (marginalSnd p).toMeasure)
    ⟨measurable_snd.aemeasurable,
      by rw [PMF.toMeasure_map Prod.snd p measurable_snd, marginalSnd_def]⟩
    hXY

section Integrability

variable {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Integrability of the plug-in joint entropy estimator. -/
theorem integrable_plugInJointEntropy {n : ℕ} [NeZero n] {XY : Fin n → Ω → α × β}
    (hXY : ∀ k, AEMeasurable (XY k) P) :
    Integrable (fun ω ↦ plugInJointEntropy (fun k ↦ XY k ω)) P := by
  simpa only [plugInJointEntropy_def, jointEntropy_def] using
    integrable_pmfShannonEntropyReal_empiricalPMF hXY

/-- Integrability of the plug-in conditional entropy estimator. -/
theorem integrable_plugInCondEntropy {n : ℕ} [NeZero n] {XY : Fin n → Ω → α × β}
    (hXY : ∀ k, AEMeasurable (XY k) P) :
    Integrable (fun ω ↦ plugInCondEntropy (fun k ↦ XY k ω)) P := by
  simp_rw [plugInCondEntropy_eq_sub]
  exact (integrable_pmfShannonEntropyReal_empiricalPMF hXY).sub
    (integrable_pmfShannonEntropyReal_empiricalPMF fun k ↦ (hXY k).fst)

/-- Integrability of the plug-in mutual information estimator. -/
theorem integrable_plugInMutualInfo {n : ℕ} [NeZero n] {XY : Fin n → Ω → α × β}
    (hXY : ∀ k, AEMeasurable (XY k) P) :
    Integrable (fun ω ↦ plugInMutualInfo (fun k ↦ XY k ω)) P := by
  simp_rw [plugInMutualInfo_eq_add_sub]
  exact ((integrable_pmfShannonEntropyReal_empiricalPMF fun k ↦ (hXY k).fst).add
      (integrable_pmfShannonEntropyReal_empiricalPMF fun k ↦ (hXY k).snd)).sub
    (integrable_pmfShannonEntropyReal_empiricalPMF hXY)

/-- Integrability of the bias-corrected joint entropy estimator. -/
theorem integrable_corrJointEntropy {n : ℕ} [NeZero n] {XY : Fin n → Ω → α × β}
    (hXY : ∀ k, AEMeasurable (XY k) P) :
    Integrable (fun ω ↦ corrJointEntropy (fun k ↦ XY k ω)) P := by
  simp_rw [corrJointEntropy_def]
  exact (integrable_plugInJointEntropy hXY).add (integrable_const _)

/-- Integrability of the bias-corrected conditional entropy estimator. -/
theorem integrable_corrCondEntropy {n : ℕ} [NeZero n] {XY : Fin n → Ω → α × β}
    (hXY : ∀ k, AEMeasurable (XY k) P) :
    Integrable (fun ω ↦ corrCondEntropy (fun k ↦ XY k ω)) P := by
  simp_rw [corrCondEntropy_def]
  exact (integrable_plugInCondEntropy hXY).add (integrable_const _)

/-- Integrability of the bias-corrected mutual information estimator. -/
theorem integrable_corrMutualInfo {n : ℕ} [NeZero n] {XY : Fin n → Ω → α × β}
    (hXY : ∀ k, AEMeasurable (XY k) P) :
    Integrable (fun ω ↦ corrMutualInfo (fun k ↦ XY k ω)) P := by
  simp_rw [corrMutualInfo_def]
  exact (integrable_plugInMutualInfo hXY).sub (integrable_const _)

end Integrability

end IntegrabilityAndTransport

noncomputable section PrivateHelpers

private lemma support_ncard_eq_card_of_pos {δ : Type*} [Fintype δ] (q : PMF δ)
    (hq : ∀ a : δ, 0 < q a) : q.support.ncard = Fintype.card δ := by
  have hsupp : q.support = Set.univ := by ext a; simp [PMF.mem_support_iff, (hq a).ne']
  rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]

private lemma integral_add_const_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (c : ℝ) :
    ∫ ω, (f ω + c) ∂P = (∫ ω, f ω ∂P) + c := by
  rw [integral_add hf (integrable_const c), integral_const, probReal_univ, one_smul]

private lemma exists_bound_corr_of_plugIn {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace α] [MeasurableSpace β] (p : PMF (α × β))
    {E_plug E_corr : ∀ (n : ℕ), [NeZero n] → (Fin n → α × β) → ℝ} {c : ℕ → ℝ} {θ : ℝ}
    (hcorr : ∀ (n : ℕ) [NeZero n] (xy : Fin n → α × β), E_corr n xy = E_plug n xy + c n)
    (hint : ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      (∀ k, AEMeasurable (XY k) P) → Integrable (fun ω ↦ E_plug n (fun k ↦ XY k ω)) P)
    (hbound : ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, E_plug n (fun k ↦ XY k ω) ∂P - (θ - c n)| ≤ C / (n : ℝ) ^ 2) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, E_corr n (fun k ↦ XY k ω) ∂P - θ| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC_nn, hC⟩ := hbound
  refine ⟨C, hC_nn, fun n _ XY hindep hXY ↦ ?_⟩
  have heq : ∫ ω, E_corr n (fun k ↦ XY k ω) ∂P - θ =
      ∫ ω, E_plug n (fun k ↦ XY k ω) ∂P - (θ - c n) := by
    simp_rw [hcorr]
    rw [integral_add_const_prob (hint n XY fun k ↦ (hXY k).aemeasurable)]
    ring
  rw [heq]
  exact hC n XY hindep hXY

private lemma isBigO_sq_inv_of_nat_bound (g : ∀ n : ℕ, [NeZero n] → ℝ)
    (h : ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n], |g n| ≤ C / (n : ℝ) ^ 2) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; g n) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C, _, hC⟩ := h
  refine Asymptotics.isBigO_of_le' atTop (c := C) fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · let _ : NeZero n := ⟨hn⟩
    simp only [hn, ↓reduceDIte, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹), ← div_eq_mul_inv]
    exact hC n

private lemma isLittleO_inv_of_isBigO_sq_inv {f : ℕ → ℝ}
    (hf : f =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :
    f =o[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  have ho : (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) =o[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
    have h_inv_o : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
      (Asymptotics.isLittleO_iff_tendsto (fun _ h ↦ absurd h one_ne_zero)).mpr
        (by simpa [Function.comp_def] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact (h_inv_o.mul_isBigO (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop)).congr'
      (Eventually.of_forall fun n ↦ by ring) (Eventually.of_forall fun n ↦ by ring)
  exact hf.trans_isLittleO ho

private lemma isBigO_of_fin_bound {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSpace β] (p : PMF (α × β))
    {E : ∀ (n : ℕ), [NeZero n] → (Fin n → α × β) → ℝ} {bias : ℕ → ℝ}
    (hbound : ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, E n (fun k ↦ XY k ω) ∂P - bias n| ≤ C / (n : ℝ) ^ 2)
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P) (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, E n (fun k : Fin n ↦ XY k.val ω) ∂P - bias n) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C, hC_nn, hC⟩ := hbound
  exact isBigO_sq_inv_of_nat_bound _ ⟨C, hC_nn, fun n _ ↦
    hC n (fun k : Fin n ↦ XY k.val) (hindep.precomp Fin.val_injective) (fun k ↦ hXY k.val)⟩

private lemma exists_bound_comp_symm_of_fin_bound {Ω α β γ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Finite α] [Finite β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : α × β ≃ γ) (p : PMF (α × β))
    {E : ∀ (n : ℕ), [NeZero n] → (Fin n → α × β) → ℝ} {bias : ℕ → ℝ}
    (hbound : ∀ [MeasurableSpace α] [MeasurableSingletonClass α]
      [MeasurableSpace β] [MeasurableSingletonClass β],
      ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
        iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
        |∫ ω, E n (fun k ↦ XY k ω) ∂P - bias n| ≤ C / (n : ℝ) ^ 2) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (Z : Fin n → Ω → γ),
      iIndepFun Z P → (∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) →
      |∫ ω, E n (fun k ↦ e.symm (Z k ω)) ∂P - bias n| ≤ C / (n : ℝ) ^ 2 := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have _ : Finite γ := Finite.of_equiv (α × β) e
  obtain ⟨C, hC_nn, hC⟩ := hbound
  exact ⟨C, hC_nn, fun n _ Z hindep hZ ↦
    hC n (fun k ω ↦ e.symm (Z k ω)) (iIndepFun_comp_symm e hindep)
      (fun k ↦ hasLaw_comp_symm e p (hZ k))⟩

private lemma isBigO_comp_symm_of_fin_bound {Ω α β γ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Finite α] [Finite β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : α × β ≃ γ) (p : PMF (α × β))
    {E : ∀ (n : ℕ), [NeZero n] → (Fin n → α × β) → ℝ} {bias : ℕ → ℝ}
    (hbound : ∀ [MeasurableSpace α] [MeasurableSingletonClass α]
      [MeasurableSpace β] [MeasurableSingletonClass β],
      ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
        iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
        |∫ ω, E n (fun k ↦ XY k ω) ∂P - bias n| ≤ C / (n : ℝ) ^ 2)
    {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, E n (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - bias n) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_comp_symm_of_fin_bound e p hbound
  exact isBigO_sq_inv_of_nat_bound _ ⟨C, hC_nn, fun n _ ↦
    hC n (fun k : Fin n ↦ Z k.val) (hindep.precomp Fin.val_injective) (fun k ↦ hZ k.val)⟩

end PrivateHelpers

noncomputable section JointEntropyBias

section Direct

variable {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- General finite-sample bias bound for `plugInJointEntropy` in terms of `p.support.ncard`. -/
theorem exists_bound_integral_plugInJointEntropy_sub (p : PMF (α × β)) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, plugInJointEntropy (fun k ↦ XY k ω) ∂P -
          (jointEntropy p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 := by
  simpa only [plugInJointEntropy_def, jointEntropy_def] using
    exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (P := P) p

/-- Full-support finite-sample bias bound for `plugInJointEntropy` (`\label{thm:joint}`,
`\eqref{eq:biasjoint}`). -/
theorem exists_bound_integral_plugInJointEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, plugInJointEntropy (fun k ↦ XY k ω) ∂P -
          (jointEntropy p -
            ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 := by
  simpa only [support_ncard_eq_card_of_pos p hp, Fintype.card_prod, Nat.cast_mul] using
    exists_bound_integral_plugInJointEntropy_sub (P := P) p

/-- Full-support finite-sample `O(n⁻²)` bias bound for `corrJointEntropy` (`\label{thm:joint}`,
`\eqref{eq:corrjoint}`). -/
theorem exists_bound_integral_corrJointEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, corrJointEntropy (fun k ↦ XY k ω) ∂P - jointEntropy p| ≤ C / (n : ℝ) ^ 2 :=
  exists_bound_corr_of_plugIn p (fun _ _ ↦ corrJointEntropy_def)
    (fun _ _ _ h ↦ integrable_plugInJointEntropy h)
    (exists_bound_integral_plugInJointEntropy_sub_of_pos (P := P) p hp)

/-- Full-support asymptotic `O(n⁻²)` bias expansion for `plugInJointEntropy`. -/
theorem isBigO_integral_plugInJointEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInJointEntropy (fun k : Fin n ↦ XY k.val ω) ∂P -
        (jointEntropy p -
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ)))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_of_fin_bound p (exists_bound_integral_plugInJointEntropy_sub_of_pos p hp) hindep hXY

/-- Full-support asymptotic `o(1/n)` bias expansion for `plugInJointEntropy` (`\label{thm:joint}`,
`\eqref{eq:biasjoint}`). -/
theorem isLittleO_integral_plugInJointEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInJointEntropy (fun k : Fin n ↦ XY k.val ω) ∂P -
        (jointEntropy p -
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv (isBigO_integral_plugInJointEntropy_sub_of_pos p hp hindep hXY)

/-- Full-support asymptotic `O(n⁻²)` bias convergence for `corrJointEntropy`. -/
theorem isBigO_integral_corrJointEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrJointEntropy (fun k : Fin n ↦ XY k.val ω) ∂P - jointEntropy p) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_of_fin_bound p (exists_bound_integral_corrJointEntropy_sub_of_pos p hp) hindep hXY

/-- Full-support asymptotic `o(1/n)` bias convergence for `corrJointEntropy`. -/
theorem isLittleO_integral_corrJointEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrJointEntropy (fun k : Fin n ↦ XY k.val ω) ∂P - jointEntropy p) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv (isBigO_integral_corrJointEntropy_sub_of_pos p hp hindep hXY)

end Direct

section UnivariateReduction

variable {Ω α β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- Univariate-reduction finite-sample bias bound for `plugInJointEntropy` (`\label{thm:joint}`,
`\eqref{eq:biasjoint}`). -/
theorem exists_bound_integral_plugInJointEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (Z : Fin n → Ω → γ),
      iIndepFun Z P → (∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) →
      |∫ ω, plugInJointEntropy (fun k ↦ e.symm (Z k ω)) ∂P -
          (jointEntropy p -
            ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 :=
  exists_bound_comp_symm_of_fin_bound e p fun [MeasurableSpace α] [MeasurableSingletonClass α]
      [MeasurableSpace β] [MeasurableSingletonClass β] ↦
    exists_bound_integral_plugInJointEntropy_sub_of_pos (P := P) p hp

/-- Univariate-reduction asymptotic `O(n⁻²)` bias expansion for `plugInJointEntropy`. -/
theorem isBigO_integral_plugInJointEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInJointEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P -
        (jointEntropy p -
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ)))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_comp_symm_of_fin_bound e p
    (fun [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
      [MeasurableSingletonClass β] ↦
      exists_bound_integral_plugInJointEntropy_sub_of_pos (P := P) p hp)
    hindep hZ

/-- Univariate-reduction asymptotic `o(1/n)` bias expansion for `plugInJointEntropy`
(`\label{thm:joint}`, `\eqref{eq:biasjoint}`). -/
theorem isLittleO_integral_plugInJointEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInJointEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P -
        (jointEntropy p -
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv
    (isBigO_integral_plugInJointEntropy_comp_symm_sub_of_pos e p hp hindep hZ)

/-- Univariate-reduction asymptotic `O(n⁻²)` bias convergence for `corrJointEntropy`. -/
theorem isBigO_integral_corrJointEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrJointEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - jointEntropy p) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_comp_symm_of_fin_bound e p
    (fun [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
      [MeasurableSingletonClass β] ↦
      exists_bound_integral_corrJointEntropy_sub_of_pos (P := P) p hp)
    hindep hZ

/-- Univariate-reduction asymptotic `o(1/n)` bias convergence for `corrJointEntropy`. -/
theorem isLittleO_integral_corrJointEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrJointEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - jointEntropy p) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv
    (isBigO_integral_corrJointEntropy_comp_symm_sub_of_pos e p hp hindep hZ)

end UnivariateReduction

end JointEntropyBias

noncomputable section CondEntropyBias

section Direct

variable {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- General finite-sample bias bound for `plugInCondEntropy` in terms of support cardinalities. -/
theorem exists_bound_integral_plugInCondEntropy_sub (p : PMF (α × β)) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, plugInCondEntropy (fun k ↦ XY k ω) ∂P -
          (condEntropy p -
            ((p.support.ncard : ℝ) - ((marginalFst p).support.ncard : ℝ)) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (P := P) p
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (P := P) (marginalFst p)
  refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun n _ XY hindep hXY ↦ ?_⟩
  have hint₁ : Integrable (fun ω ↦ pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω)) P :=
    integrable_pmfShannonEntropyReal_empiricalPMF fun k ↦ (hXY k).aemeasurable
  have hint₂ : Integrable (fun ω ↦ pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1)) P :=
    integrable_pmfShannonEntropyReal_empiricalPMF fun k ↦ (hXY k).aemeasurable.fst
  have hint_eq : ∫ ω, plugInCondEntropy (fun k ↦ XY k ω) ∂P =
      (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω) ∂P) -
        (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P) := by
    simp_rw [plugInCondEntropy_eq_sub]
    exact integral_sub hint₁ hint₂
  have hsplit :
      ∫ ω, plugInCondEntropy (fun k ↦ XY k ω) ∂P -
          (condEntropy p -
            ((p.support.ncard : ℝ) - ((marginalFst p).support.ncard : ℝ)) / (2 * (n : ℝ))) =
        (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω) ∂P -
            (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))) -
          (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P -
            (pmfShannonEntropyReal (marginalFst p) -
              (((marginalFst p).support.ncard : ℝ) - 1) / (2 * (n : ℝ)))) := by
    rw [hint_eq, condEntropy_eq_jointEntropy_sub_marginalFst, jointEntropy_def]
    ring
  rw [hsplit]
  calc
    |(∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω) ∂P -
          (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))) -
        (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P -
          (pmfShannonEntropyReal (marginalFst p) -
            (((marginalFst p).support.ncard : ℝ) - 1) / (2 * (n : ℝ))))|
        ≤ |∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω) ∂P -
              (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))| +
            |∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P -
              (pmfShannonEntropyReal (marginalFst p) -
                (((marginalFst p).support.ncard : ℝ) - 1) / (2 * (n : ℝ)))| := abs_sub _ _
    _ ≤ C₁ / (n : ℝ) ^ 2 + C₂ / (n : ℝ) ^ 2 :=
        add_le_add (hC₁ n XY hindep hXY)
          (hC₂ n (fun k ω ↦ (XY k ω).1) (iIndepFun_fst hindep) fun k ↦ hasLaw_fst p (hXY k))
    _ = (C₁ + C₂) / (n : ℝ) ^ 2 := (add_div _ _ _).symm

/-- Full-support finite-sample bias bound for `plugInCondEntropy` (`\label{thm:cond}`,
`\eqref{eq:biascond}`). -/
theorem exists_bound_integral_plugInCondEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, plugInCondEntropy (fun k ↦ XY k ω) ∂P -
          (condEntropy p -
            ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_integral_plugInCondEntropy_sub (P := P) p
  have h1 : p.support.ncard = Fintype.card α * Fintype.card β := by
    rw [support_ncard_eq_card_of_pos p hp, Fintype.card_prod]
  have h2 : (marginalFst p).support.ncard = Fintype.card α :=
    support_ncard_eq_card_of_pos (marginalFst p) (marginalFst_pos_of_pos p hp)
  refine ⟨C, hC_nn, fun n _ XY hindep hXY ↦ ?_⟩
  have hb := hC n XY hindep hXY
  rw [h1, h2, Nat.cast_mul] at hb
  have halg :
      ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - (Fintype.card α : ℝ)) / (2 * (n : ℝ)) =
        ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)) := by ring
  simpa only [halg] using hb

/-- Full-support finite-sample `O(n⁻²)` bias bound for `corrCondEntropy` (`\label{thm:cond}`,
`\eqref{eq:corrcond}`). -/
theorem exists_bound_integral_corrCondEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, corrCondEntropy (fun k ↦ XY k ω) ∂P - condEntropy p| ≤ C / (n : ℝ) ^ 2 :=
  exists_bound_corr_of_plugIn p (fun _ _ ↦ corrCondEntropy_def)
    (fun _ _ _ h ↦ integrable_plugInCondEntropy h)
    (exists_bound_integral_plugInCondEntropy_sub_of_pos (P := P) p hp)

/-- Full-support asymptotic `O(n⁻²)` bias expansion for `plugInCondEntropy`. -/
theorem isBigO_integral_plugInCondEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInCondEntropy (fun k : Fin n ↦ XY k.val ω) ∂P -
        (condEntropy p -
          ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_of_fin_bound p (exists_bound_integral_plugInCondEntropy_sub_of_pos p hp) hindep hXY

/-- Full-support asymptotic `o(1/n)` bias expansion for `plugInCondEntropy` (`\label{thm:cond}`,
`\eqref{eq:biascond}`). -/
theorem isLittleO_integral_plugInCondEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInCondEntropy (fun k : Fin n ↦ XY k.val ω) ∂P -
        (condEntropy p -
          ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv (isBigO_integral_plugInCondEntropy_sub_of_pos p hp hindep hXY)

/-- Full-support asymptotic `O(n⁻²)` bias convergence for `corrCondEntropy`. -/
theorem isBigO_integral_corrCondEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrCondEntropy (fun k : Fin n ↦ XY k.val ω) ∂P - condEntropy p) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_of_fin_bound p (exists_bound_integral_corrCondEntropy_sub_of_pos p hp) hindep hXY

/-- Full-support asymptotic `o(1/n)` bias convergence for `corrCondEntropy`. -/
theorem isLittleO_integral_corrCondEntropy_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrCondEntropy (fun k : Fin n ↦ XY k.val ω) ∂P - condEntropy p) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv (isBigO_integral_corrCondEntropy_sub_of_pos p hp hindep hXY)

end Direct

section UnivariateReduction

variable {Ω α β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- Univariate-reduction finite-sample bias bound for `plugInCondEntropy` (`\label{thm:cond}`,
`\eqref{eq:biascond}`). -/
theorem exists_bound_integral_plugInCondEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (Z : Fin n → Ω → γ),
      iIndepFun Z P → (∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) →
      |∫ ω, plugInCondEntropy (fun k ↦ e.symm (Z k ω)) ∂P -
          (condEntropy p -
            ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 :=
  exists_bound_comp_symm_of_fin_bound e p fun [MeasurableSpace α] [MeasurableSingletonClass α]
      [MeasurableSpace β] [MeasurableSingletonClass β] ↦
    exists_bound_integral_plugInCondEntropy_sub_of_pos (P := P) p hp

/-- Univariate-reduction asymptotic `O(n⁻²)` bias expansion for `plugInCondEntropy`. -/
theorem isBigO_integral_plugInCondEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInCondEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P -
        (condEntropy p -
          ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_comp_symm_of_fin_bound e p
    (fun [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
      [MeasurableSingletonClass β] ↦
      exists_bound_integral_plugInCondEntropy_sub_of_pos (P := P) p hp)
    hindep hZ

/-- Univariate-reduction asymptotic `o(1/n)` bias expansion for `plugInCondEntropy`
(`\label{thm:cond}`, `\eqref{eq:biascond}`). -/
theorem isLittleO_integral_plugInCondEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInCondEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P -
        (condEntropy p -
          ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv
    (isBigO_integral_plugInCondEntropy_comp_symm_sub_of_pos e p hp hindep hZ)

/-- Univariate-reduction asymptotic `O(n⁻²)` bias convergence for `corrCondEntropy`. -/
theorem isBigO_integral_corrCondEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrCondEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - condEntropy p) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_comp_symm_of_fin_bound e p
    (fun [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
      [MeasurableSingletonClass β] ↦
      exists_bound_integral_corrCondEntropy_sub_of_pos (P := P) p hp)
    hindep hZ

/-- Univariate-reduction asymptotic `o(1/n)` bias convergence for `corrCondEntropy`. -/
theorem isLittleO_integral_corrCondEntropy_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrCondEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - condEntropy p) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv
    (isBigO_integral_corrCondEntropy_comp_symm_sub_of_pos e p hp hindep hZ)

end UnivariateReduction

end CondEntropyBias

noncomputable section MutualInfoBias

section Direct

variable {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- General finite-sample bias bound for `plugInMutualInfo` in terms of support cardinalities. -/
theorem exists_bound_integral_plugInMutualInfo_sub (p : PMF (α × β)) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, plugInMutualInfo (fun k ↦ XY k ω) ∂P -
          (bivarMutualInfo p +
            ((p.support.ncard : ℝ) - ((marginalFst p).support.ncard : ℝ) -
              ((marginalSnd p).support.ncard : ℝ) + 1) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (P := P) (marginalFst p)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (P := P) (marginalSnd p)
  obtain ⟨C₃, hC₃_nn, hC₃⟩ :=
    exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (P := P) p
  refine ⟨C₁ + C₂ + C₃, add_nonneg (add_nonneg hC₁_nn hC₂_nn) hC₃_nn, fun n _ XY hindep hXY ↦ ?_⟩
  have hint₁ : Integrable (fun ω ↦ pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1)) P :=
    integrable_pmfShannonEntropyReal_empiricalPMF fun k ↦ (hXY k).aemeasurable.fst
  have hint₂ : Integrable (fun ω ↦ pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).2)) P :=
    integrable_pmfShannonEntropyReal_empiricalPMF fun k ↦ (hXY k).aemeasurable.snd
  have hint₃ : Integrable (fun ω ↦ pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω)) P :=
    integrable_pmfShannonEntropyReal_empiricalPMF fun k ↦ (hXY k).aemeasurable
  have hint_eq : ∫ ω, plugInMutualInfo (fun k ↦ XY k ω) ∂P =
      (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P) +
        (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).2) ∂P) -
        (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω) ∂P) := by
    simp_rw [plugInMutualInfo_eq_add_sub]
    have hint_add : ∫ ω, (pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) +
        pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).2)) ∂P =
        (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P) +
          (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).2) ∂P) :=
      integral_add hint₁ hint₂
    rw [← hint_add]
    exact integral_sub (hint₁.add hint₂) hint₃
  have hsplit :
      ∫ ω, plugInMutualInfo (fun k ↦ XY k ω) ∂P -
          (bivarMutualInfo p +
            ((p.support.ncard : ℝ) - ((marginalFst p).support.ncard : ℝ) -
              ((marginalSnd p).support.ncard : ℝ) + 1) / (2 * (n : ℝ))) =
        ((∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P -
            (pmfShannonEntropyReal (marginalFst p) -
              (((marginalFst p).support.ncard : ℝ) - 1) / (2 * (n : ℝ)))) +
          (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).2) ∂P -
            (pmfShannonEntropyReal (marginalSnd p) -
              (((marginalSnd p).support.ncard : ℝ) - 1) / (2 * (n : ℝ))))) -
          (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω) ∂P -
            (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))) := by
    rw [hint_eq, bivarMutualInfo_eq_add_sub_jointEntropy, jointEntropy_def]
    ring
  rw [hsplit]
  have h1 := hC₁ n (fun k ω ↦ (XY k ω).1) (iIndepFun_fst hindep) fun k ↦ hasLaw_fst p (hXY k)
  have h2 := hC₂ n (fun k ω ↦ (XY k ω).2) (iIndepFun_snd hindep) fun k ↦ hasLaw_snd p (hXY k)
  have h3 := hC₃ n XY hindep hXY
  calc
    |((∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P -
            (pmfShannonEntropyReal (marginalFst p) -
              (((marginalFst p).support.ncard : ℝ) - 1) / (2 * (n : ℝ)))) +
          (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).2) ∂P -
            (pmfShannonEntropyReal (marginalSnd p) -
              (((marginalSnd p).support.ncard : ℝ) - 1) / (2 * (n : ℝ))))) -
        (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω) ∂P -
          (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ))))|
        ≤ |(∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P -
              (pmfShannonEntropyReal (marginalFst p) -
                (((marginalFst p).support.ncard : ℝ) - 1) / (2 * (n : ℝ)))) +
            (∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).2) ∂P -
              (pmfShannonEntropyReal (marginalSnd p) -
                (((marginalSnd p).support.ncard : ℝ) - 1) / (2 * (n : ℝ))))| +
          |∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω) ∂P -
            (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))| :=
        abs_sub _ _
    _ ≤ (|∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).1) ∂P -
            (pmfShannonEntropyReal (marginalFst p) -
              (((marginalFst p).support.ncard : ℝ) - 1) / (2 * (n : ℝ)))| +
          |∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ (XY k ω).2) ∂P -
            (pmfShannonEntropyReal (marginalSnd p) -
              (((marginalSnd p).support.ncard : ℝ) - 1) / (2 * (n : ℝ)))|) +
          |∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ XY k ω) ∂P -
            (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (C₁ / (n : ℝ) ^ 2 + C₂ / (n : ℝ) ^ 2) + C₃ / (n : ℝ) ^ 2 :=
        add_le_add (add_le_add h1 h2) h3
    _ = (C₁ + C₂ + C₃) / (n : ℝ) ^ 2 := by ring

/-- Full-support finite-sample bias bound for `plugInMutualInfo` (`\label{thm:mi}`,
`\eqref{eq:biasmi}`). -/
theorem exists_bound_integral_plugInMutualInfo_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, plugInMutualInfo (fun k ↦ XY k ω) ∂P -
          (bivarMutualInfo p +
            (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_integral_plugInMutualInfo_sub (P := P) p
  have h1 : p.support.ncard = Fintype.card α * Fintype.card β := by
    rw [support_ncard_eq_card_of_pos p hp, Fintype.card_prod]
  have h2 : (marginalFst p).support.ncard = Fintype.card α :=
    support_ncard_eq_card_of_pos (marginalFst p) (marginalFst_pos_of_pos p hp)
  have h3 : (marginalSnd p).support.ncard = Fintype.card β :=
    support_ncard_eq_card_of_pos (marginalSnd p) (marginalSnd_pos_of_pos p hp)
  refine ⟨C, hC_nn, fun n _ XY hindep hXY ↦ ?_⟩
  have hb := hC n XY hindep hXY
  rw [h1, h2, h3, Nat.cast_mul] at hb
  have halg :
      ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - (Fintype.card α : ℝ) -
          (Fintype.card β : ℝ) + 1) / (2 * (n : ℝ)) =
        (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)) := by ring
  simpa only [halg] using hb

/-- Full-support finite-sample `O(n⁻²)` bias bound for `corrMutualInfo` (`\label{thm:mi}`,
`\eqref{eq:corrmi}`). -/
theorem exists_bound_integral_corrMutualInfo_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, corrMutualInfo (fun k ↦ XY k ω) ∂P - bivarMutualInfo p| ≤ C / (n : ℝ) ^ 2 :=
  exists_bound_corr_of_plugIn p
    (c := fun n ↦ -((((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))))
    (fun _ _ xy ↦ by rw [corrMutualInfo_def]; ring)
    (fun _ _ _ h ↦ integrable_plugInMutualInfo h)
    (by
      simpa only [sub_neg_eq_add] using
        exists_bound_integral_plugInMutualInfo_sub_of_pos (P := P) p hp)

/-- Full-support asymptotic `O(n⁻²)` bias expansion for `plugInMutualInfo`. -/
theorem isBigO_integral_plugInMutualInfo_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P -
        (bivarMutualInfo p +
          (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_of_fin_bound p (exists_bound_integral_plugInMutualInfo_sub_of_pos p hp) hindep hXY

/-- Full-support asymptotic `o(1/n)` bias expansion for `plugInMutualInfo` (`\label{thm:mi}`,
`\eqref{eq:biasmi}`). -/
theorem isLittleO_integral_plugInMutualInfo_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P -
        (bivarMutualInfo p +
          (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv (isBigO_integral_plugInMutualInfo_sub_of_pos p hp hindep hXY)

/-- Full-support asymptotic `O(n⁻²)` bias convergence for `corrMutualInfo`. -/
theorem isBigO_integral_corrMutualInfo_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P - bivarMutualInfo p) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_of_fin_bound p (exists_bound_integral_corrMutualInfo_sub_of_pos p hp) hindep hXY

/-- Full-support asymptotic `o(1/n)` bias convergence for `corrMutualInfo`. -/
theorem isLittleO_integral_corrMutualInfo_sub_of_pos (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P - bivarMutualInfo p) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv (isBigO_integral_corrMutualInfo_sub_of_pos p hp hindep hXY)

end Direct

section UnivariateReduction

variable {Ω α β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- Univariate-reduction finite-sample bias bound for `plugInMutualInfo` (`\label{thm:mi}`,
`\eqref{eq:biasmi}`). -/
theorem exists_bound_integral_plugInMutualInfo_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (Z : Fin n → Ω → γ),
      iIndepFun Z P → (∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) →
      |∫ ω, plugInMutualInfo (fun k ↦ e.symm (Z k ω)) ∂P -
          (bivarMutualInfo p +
            (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 :=
  exists_bound_comp_symm_of_fin_bound e p fun [MeasurableSpace α] [MeasurableSingletonClass α]
      [MeasurableSpace β] [MeasurableSingletonClass β] ↦
    exists_bound_integral_plugInMutualInfo_sub_of_pos (P := P) p hp

/-- Univariate-reduction asymptotic `O(n⁻²)` bias expansion for `plugInMutualInfo`. -/
theorem isBigO_integral_plugInMutualInfo_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInMutualInfo (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P -
        (bivarMutualInfo p +
          (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_comp_symm_of_fin_bound e p
    (fun [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
      [MeasurableSingletonClass β] ↦
      exists_bound_integral_plugInMutualInfo_sub_of_pos (P := P) p hp)
    hindep hZ

/-- Univariate-reduction asymptotic `o(1/n)` bias expansion for `plugInMutualInfo`
(`\label{thm:mi}`, `\eqref{eq:biasmi}`). -/
theorem isLittleO_integral_plugInMutualInfo_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInMutualInfo (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P -
        (bivarMutualInfo p +
          (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv
    (isBigO_integral_plugInMutualInfo_comp_symm_sub_of_pos e p hp hindep hZ)

/-- Univariate-reduction asymptotic `O(n⁻²)` bias convergence for `corrMutualInfo`. -/
theorem isBigO_integral_corrMutualInfo_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrMutualInfo (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - bivarMutualInfo p) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  isBigO_comp_symm_of_fin_bound e p
    (fun [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
      [MeasurableSingletonClass β] ↦
      exists_bound_integral_corrMutualInfo_sub_of_pos (P := P) p hp)
    hindep hZ

/-- Univariate-reduction asymptotic `o(1/n)` bias convergence for `corrMutualInfo`. -/
theorem isLittleO_integral_corrMutualInfo_comp_symm_sub_of_pos (e : α × β ≃ γ)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrMutualInfo (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - bivarMutualInfo p) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  isLittleO_inv_of_isBigO_sq_inv
    (isBigO_integral_corrMutualInfo_comp_symm_sub_of_pos e p hp hindep hZ)

end UnivariateReduction

end MutualInfoBias

noncomputable section SummaryTable

/-- Summary table of first-order plug-in biases and bias-corrected estimators: simultaneous
algebraic formulas, `o(1/n)` plug-in biases, and
`O(n⁻²)` / `o(1/n)` zero-leading-bias convergence for joint entropy, conditional entropy, and
mutual information under univariate reduction `e : α × β ≃ γ` and full support `∀ z, 0 < p z`. -/
theorem bias_summary_table {Ω α β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : α × β ≃ γ) (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) {Z : ℕ → Ω → γ}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P) :
    (∀ (n : ℕ) [NeZero n] (z : Fin n → γ),
      corrJointEntropy (fun k ↦ e.symm (z k)) =
        plugInJointEntropy (fun k ↦ e.symm (z k)) +
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ))) ∧
    (∀ (n : ℕ) [NeZero n] (z : Fin n → γ),
      corrCondEntropy (fun k ↦ e.symm (z k)) =
        plugInCondEntropy (fun k ↦ e.symm (z k)) +
          ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))) ∧
    (∀ (n : ℕ) [NeZero n] (z : Fin n → γ),
      corrMutualInfo (fun k ↦ e.symm (z k)) =
        plugInMutualInfo (fun k ↦ e.symm (z k)) -
          (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))) ∧
    ((fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInJointEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P -
        (jointEntropy p -
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * (n : ℝ)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
    ((fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInCondEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P -
        (condEntropy p -
          ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
    ((fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInMutualInfo (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P -
        (bivarMutualInfo p +
          (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
    ((fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrJointEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - jointEntropy p) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
    ((fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrJointEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - jointEntropy p) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
    ((fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrCondEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - condEntropy p) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
    ((fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrCondEntropy (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - condEntropy p) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
    ((fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrMutualInfo (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - bivarMutualInfo p) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
    ((fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrMutualInfo (fun k : Fin n ↦ e.symm (Z k.val ω)) ∂P - bivarMutualInfo p) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹) :=
  ⟨fun _ _ _ ↦ corrJointEntropy_def _,
   fun _ _ _ ↦ corrCondEntropy_def _,
   fun _ _ _ ↦ corrMutualInfo_def _,
   isLittleO_integral_plugInJointEntropy_comp_symm_sub_of_pos e p hp hindep hZ,
   isLittleO_integral_plugInCondEntropy_comp_symm_sub_of_pos e p hp hindep hZ,
   isLittleO_integral_plugInMutualInfo_comp_symm_sub_of_pos e p hp hindep hZ,
   isBigO_integral_corrJointEntropy_comp_symm_sub_of_pos e p hp hindep hZ,
   isLittleO_integral_corrJointEntropy_comp_symm_sub_of_pos e p hp hindep hZ,
   isBigO_integral_corrCondEntropy_comp_symm_sub_of_pos e p hp hindep hZ,
   isLittleO_integral_corrCondEntropy_comp_symm_sub_of_pos e p hp hindep hZ,
   isBigO_integral_corrMutualInfo_comp_symm_sub_of_pos e p hp hindep hZ,
   isLittleO_integral_corrMutualInfo_comp_symm_sub_of_pos e p hp hindep hZ⟩

end SummaryTable

end Papers.arxiv_2610_02558

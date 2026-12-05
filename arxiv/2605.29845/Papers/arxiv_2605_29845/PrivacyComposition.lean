module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import Papers.arxiv_2605_29845.QuantizerMoments
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Dynamic Quantizer Privacy Composition and Local Sensitivity Bounds

Formalizes the privacy composition and finite-horizon deterministic sensitivity machinery for
`arXiv:2605.29845` (Section 3.2):

1. **Lemma 6 (`lemma6_quantizer_tv_bound`, `isApproxIndistinguishable_quantizerMeasure`)**:
   eventwise total variation bound $|\mathbb{P}[Q(y) \in S] - \mathbb{P}[Q(y') \in S]| \le
   |y - y'| / d_t$ and $(0, |y - y'| / d_t)$-indistinguishability of the scalar dynamic
   stochastic quantizer.
2. **Product-measure $(0, \sum \delta)$-indistinguishability composition**: binary products,
   finite products (`Measure.pi`), infinite products (`Measure.infinitePi`), and coordinatewise
   vector/pair quantizer laws.
3. **Local-agent dynamics, release laws, and Definition 4 sensitivity bounds**:
   `localAgentState`, `localAgentTheta`, `localAgentPsi`, `localReleaseLawStep`,
   `localReleaseLawFinite`, `localReleaseLawInfinite`, `varrhoPsi`, `varrhoTheta`,
   `localAgent_sensitivity_bounds`, `localAgentThetaSensitivity`,
   `localAgentThetaSensitivity_le`, `localAgentPsiSensitivity`, `localAgentPsiSensitivity_le`,
   `localAgentTrackerSensitivity`, `localAgentTrackerSensitivity_eq_zero`,
   `localAgentSensitivity`, `localAgentSensitivity_le`, and `localAgentSensitivity_le_sum`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `...tex`: Section 3.2 Lemma 6 (`lemma 6`), Definition 4
  (`definition 4`, `definition_sensitivity`), and Theorem 2(1) sensitivity bounds
  (`varrho_{t,\psi}^i`, `varrho_{t,\theta}^i`).
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology symmDiff

noncomputable section

section Lemma6

/-- Explicit evaluation of `(quantizerMeasure d_t y).real S` on any measurable set `S`. -/
lemma quantizerMeasure_real_apply {d_t : ℝ} (hd : 0 < d_t) (y : ℝ)
    {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    (quantizerMeasure d_t y).real S =
      (if (quantizerFloorIdx d_t y : ℝ) * d_t ∈ S then quantizerLowerProb d_t y else 0) +
        (if ((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t ∈ S then
          quantizerUpperProb d_t y else 0) := by
  have h1 : Integrable (S.indicator (1 : ℝ → ℝ))
      (ENNReal.ofReal (quantizerLowerProb d_t y) •
        Measure.dirac ((quantizerFloorIdx d_t y : ℝ) * d_t)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (S.indicator (1 : ℝ → ℝ))
      (ENNReal.ofReal (quantizerUpperProb d_t y) •
        Measure.dirac (((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [← integral_indicator_one hS, quantizerMeasure_def, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (quantizerLowerProb_nonneg hd y),
    ENNReal.toReal_ofReal (quantizerUpperProb_pos hd y).le]; simp [Set.indicator_apply]

/-- Strict-lower and upper grid bounds `n * d_t < y ≤ (n + 1) * d_t` for `quantizerFloorIdx`. -/
lemma quantizer_grid_bounds {d_t : ℝ} (hd : 0 < d_t) (y : ℝ) :
    (quantizerFloorIdx d_t y : ℝ) * d_t < y ∧
      y ≤ ((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t := by
  have hpos := quantizerResidual_pos hd y; have hle := quantizerResidual_le hd y
  rw [quantizerResidual_apply] at hpos hle; push_cast at hle ⊢; exact ⟨by linarith, by linarith⟩

private lemma lemma6_case_eq {d_t : ℝ} (hd : 0 < d_t) {y y' : ℝ}
    (hn : quantizerFloorIdx d_t y' = quantizerFloorIdx d_t y)
    {S : Set ℝ} (hS : MeasurableSet S) :
    |(quantizerMeasure d_t y).real S - (quantizerMeasure d_t y').real S| ≤ |y - y'| / d_t := by
  classical
  rw [quantizerMeasure_real_apply hd y hS, quantizerMeasure_real_apply hd y' hS, hn]
  have hp1_sub : quantizerUpperProb d_t y - quantizerUpperProb d_t y' = (y - y') / d_t := by
    simp only [quantizerUpperProb_apply, quantizerResidual_apply, hn]; ring
  have hp0_sub : quantizerLowerProb d_t y - quantizerLowerProb d_t y' = -((y - y') / d_t) := by
    simp only [quantizerLowerProb_apply]; linarith
  by_cases h0 : (quantizerFloorIdx d_t y : ℝ) * d_t ∈ S <;>
    by_cases h1 : ((quantizerFloorIdx d_t y + 1 : ℤ) : ℝ) * d_t ∈ S <;>
    simp only [h0, h1, ↓reduceIte]
  · rw [show quantizerLowerProb d_t y + quantizerUpperProb d_t y -
      (quantizerLowerProb d_t y' + quantizerUpperProb d_t y') = 0 by
      simp only [quantizerLowerProb_apply]; ring, abs_zero]; positivity
  · rw [add_zero, add_zero, hp0_sub, abs_neg, abs_div, abs_of_pos hd]
  · rw [zero_add, zero_add, hp1_sub, abs_div, abs_of_pos hd]
  · norm_num; positivity

private lemma lemma6_case_succ {d_t : ℝ} (hd : 0 < d_t) {y y' : ℝ}
    (hn : quantizerFloorIdx d_t y' = quantizerFloorIdx d_t y + 1)
    {S : Set ℝ} (hS : MeasurableSet S) :
    |(quantizerMeasure d_t y).real S - (quantizerMeasure d_t y').real S| ≤ |y - y'| / d_t := by
  classical
  have hy := quantizer_grid_bounds hd y; have hy' := quantizer_grid_bounds hd y'; rw [hn] at hy'
  set n : ℤ := quantizerFloorIdx d_t y
  have hy_diff : 0 < y' - y := sub_pos.mpr (hy.2.trans_lt hy'.1)
  rw [abs_sub_comm y y', abs_of_pos hy_diff]
  have hp0 := quantizerLowerProb_nonneg hd y; have hp1' := (quantizerUpperProb_pos hd y').le
  have hp0_le : quantizerLowerProb d_t y ≤ (y' - y) / d_t := by
    rw [quantizerLowerProb_apply, quantizerUpperProb_apply, quantizerResidual_apply,
      show 1 - (y - (n : ℝ) * d_t) / d_t = (((n + 1 : ℤ) : ℝ) * d_t - y) / d_t by
        push_cast; field_simp [hd.ne']; ring]
    push_cast at hy' ⊢; exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hp1'_le : quantizerUpperProb d_t y' ≤ (y' - y) / d_t := by
    rw [quantizerUpperProb_apply, quantizerResidual_apply, hn]
    push_cast at hy ⊢; exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hmid_le : |quantizerUpperProb d_t y - quantizerLowerProb d_t y'| ≤ (y' - y) / d_t := by
    rw [quantizerLowerProb_apply, quantizerUpperProb_apply, quantizerUpperProb_apply,
      quantizerResidual_apply, quantizerResidual_apply, hn,
      show (y - (n : ℝ) * d_t) / d_t - (1 - (y' - ((n + 1 : ℤ) : ℝ) * d_t) / d_t) =
        (y + y' - 2 * (((n + 1 : ℤ) : ℝ) * d_t)) / d_t by
        push_cast; field_simp [hd.ne']; ring,
      abs_div, abs_of_pos hd]
    push_cast at hy hy' ⊢
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hd.le
  rw [quantizerMeasure_real_apply hd y hS, quantizerMeasure_real_apply hd y' hS, hn]
  change abs ((if (n : ℝ) * d_t ∈ S then quantizerLowerProb d_t y else 0) +
      (if ((n + 1 : ℤ) : ℝ) * d_t ∈ S then quantizerUpperProb d_t y else 0) -
    ((if ((n + 1 : ℤ) : ℝ) * d_t ∈ S then quantizerLowerProb d_t y' else 0) +
      (if ((n + 1 + 1 : ℤ) : ℝ) * d_t ∈ S then quantizerUpperProb d_t y' else 0))) ≤ _
  have hsum1 : quantizerLowerProb d_t y + quantizerUpperProb d_t y = 1 := by
    simp [quantizerLowerProb_apply]
  have hsum2 : quantizerLowerProb d_t y' + quantizerUpperProb d_t y' = 1 := by
    simp [quantizerLowerProb_apply]
  by_cases h0 : (n : ℝ) * d_t ∈ S <;> by_cases h1 : ((n + 1 : ℤ) : ℝ) * d_t ∈ S <;>
    by_cases h2 : ((n + 1 + 1 : ℤ) : ℝ) * d_t ∈ S <;> simp only [h0, h1, h2, ↓reduceIte]
  · rw [show quantizerLowerProb d_t y + quantizerUpperProb d_t y -
      (quantizerLowerProb d_t y' + quantizerUpperProb d_t y') = 0 by linarith, abs_zero]; positivity
  · rw [show quantizerLowerProb d_t y + quantizerUpperProb d_t y -
      (quantizerLowerProb d_t y' + 0) = quantizerUpperProb d_t y' by linarith, abs_of_nonneg hp1']
    exact hp1'_le
  · rw [show quantizerLowerProb d_t y + 0 - (0 + quantizerUpperProb d_t y') =
      -(quantizerUpperProb d_t y - quantizerLowerProb d_t y') by linarith, abs_neg]; exact hmid_le
  · rw [add_zero, zero_add, sub_zero, abs_of_nonneg hp0]; exact hp0_le
  · rw [show 0 + quantizerUpperProb d_t y -
      (quantizerLowerProb d_t y' + quantizerUpperProb d_t y') =
      -quantizerLowerProb d_t y by linarith, abs_neg, abs_of_nonneg hp0]; exact hp0_le
  · rw [zero_add, add_zero]; exact hmid_le
  · rw [zero_add, zero_add, zero_sub, abs_neg, abs_of_nonneg hp1']; exact hp1'_le
  · norm_num; positivity

/-- **Lemma 6**: For any quantization stepsize $d_t > 0$, inputs $y, y' \in \mathbb{R}$, and
measurable event $S \subseteq \mathbb{R}$, the dynamic stochastic quantizer satisfies
$|\mathbb{P}[Q(y) \in S] - \mathbb{P}[Q(y') \in S]| \le |y - y'| / d_t$. -/
theorem lemma6_quantizer_tv_bound {d_t : ℝ} (hd : 0 < d_t) (y y' : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    |(quantizerMeasure d_t y).real S - (quantizerMeasure d_t y').real S| ≤ |y - y'| / d_t := by
  set n : ℤ := quantizerFloorIdx d_t y; set n' : ℤ := quantizerFloorIdx d_t y'
  by_cases h0 : n' = n
  · exact lemma6_case_eq hd h0 hS
  by_cases h1 : n' = n + 1
  · exact lemma6_case_succ hd h1 hS
  by_cases h2 : n = n' + 1
  · rw [abs_sub_comm _ _, abs_sub_comm y y']; exact lemma6_case_succ hd h2 hS
  have hy := quantizer_grid_bounds hd y; have hy' := quantizer_grid_bounds hd y'
  have hd_le_abs : d_t ≤ |y - y'| := by
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hcast : ((n' + 1 : ℤ) : ℝ) * d_t ≤ ((n - 1 : ℤ) : ℝ) * d_t :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega)) hd.le
      push_cast at hy hy' hcast; rw [abs_of_pos (by linarith)]; linarith
    · have hcast : ((n + 1 : ℤ) : ℝ) * d_t ≤ ((n' - 1 : ℤ) : ℝ) * d_t :=
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega)) hd.le
      push_cast at hy hy' hcast; rw [abs_sub_comm y y', abs_of_pos (by linarith)]; linarith
  let _ := isProbabilityMeasure_quantizerMeasure hd y
  let _ := isProbabilityMeasure_quantizerMeasure hd y'
  have hP1 : (quantizerMeasure d_t y).real S ≤ 1 :=
    (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
  have hQ1 : (quantizerMeasure d_t y').real S ≤ 1 :=
    (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
  have hdiff_le : |(quantizerMeasure d_t y).real S - (quantizerMeasure d_t y').real S| ≤ 1 :=
    abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := quantizerMeasure d_t y) (s := S)],
      by linarith [measureReal_nonneg (μ := quantizerMeasure d_t y') (s := S)]⟩
  exact hdiff_le.trans ((one_le_div hd).mpr hd_le_abs)

/-- Scalar dynamic stochastic quantizer $(0, |y - y'| / d_t)$-indistinguishability. -/
theorem isApproxIndistinguishable_quantizerMeasure {d_t : ℝ} (hd : 0 < d_t) (y y' : ℝ) :
    InformationTheory.IsApproxIndistinguishable 0 (|y - y'| / d_t)
      (quantizerMeasure d_t y) (quantizerMeasure d_t y') := by
  let _ := isProbabilityMeasure_quantizerMeasure hd y
  let _ := isProbabilityMeasure_quantizerMeasure hd y'
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro S hS
  rw [InformationTheory.approxIndistinguishableReal_iff, Real.exp_zero, one_mul]
  have htv := abs_le.mp (lemma6_quantizer_tv_bound hd y y' hS)
  exact ⟨by linarith, by linarith⟩

end Lemma6

section ProductComposition

private lemma integral_le_integral_add_of_isApproxIndistinguishable_zero
    {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {δ : ℝ} (hPQ : InformationTheory.IsApproxIndistinguishable 0 δ P Q)
    {g : α → ℝ} (hg_meas : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ∫ x, g x ∂P ≤ (∫ x, g x ∂Q) + δ := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let _ : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let E : Set (α × ℝ) := {p : α × ℝ | p.2 ≤ g p.1}
  have hE : MeasurableSet E := measurableSet_le measurable_snd (hg_meas.comp measurable_fst)
  let φ : α × ℝ → ℝ := E.indicator 1
  have hφ_meas : Measurable φ := measurable_const.indicator hE
  have hφ_int (μ : Measure α) [IsProbabilityMeasure μ] : Integrable φ (μ.prod ν) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by dsimp [φ]; by_cases hp : p ∈ E <;> simp [hp])
  have hinner_x (x : α) : ∫ t, φ (x, t) ∂ν = g x := by
    have heq : (fun t ↦ φ (x, t)) = (Set.Iic (g x)).indicator 1 := by
      ext t; by_cases h : t ≤ g x <;> simp [φ, E, h]
    have hinter : Set.Iic (g x) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (g x) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (hg1 x)⟩⟩
    rw [heq, integral_indicator_one measurableSet_Iic, measureReal_def]
    dsimp [ν]
    rw [Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (hg0 x)]
  have hinner_t (μ : Measure α) [IsProbabilityMeasure μ] (t : ℝ) :
      ∫ x, φ (x, t) ∂μ = μ.real {x : α | t ≤ g x} := by
    have heq : (fun x ↦ φ (x, t)) = ({x : α | t ≤ g x}).indicator 1 := by
      ext x; by_cases h : t ≤ g x <;> simp [φ, E, h]
    rw [heq]; exact integral_indicator_one (hg_meas measurableSet_Ici)
  have hFubini (μ : Measure α) [IsProbabilityMeasure μ] :
      ∫ x, g x ∂μ = ∫ t, μ.real {x : α | t ≤ g x} ∂ν := by
    calc ∫ x, g x ∂μ = ∫ x, (∫ t, φ (x, t) ∂ν) ∂μ := by simp_rw [hinner_x]
      _ = ∫ p, φ p ∂(μ.prod ν) := (integral_prod φ (hφ_int μ)).symm
      _ = ∫ t, (∫ x, φ (x, t) ∂μ) ∂ν := integral_prod_symm φ (hφ_int μ)
      _ = ∫ t, μ.real {x : α | t ≤ g x} ∂ν := by simp_rw [hinner_t μ]
  have hInt (μ : Measure α) [IsProbabilityMeasure μ] :
      Integrable (fun t ↦ μ.real {x : α | t ≤ g x}) ν := by
    rw [show (fun t ↦ μ.real {x : α | t ≤ g x}) = fun t ↦ ∫ x, φ (x, t) ∂μ from
      funext fun t ↦ (hinner_t μ t).symm]
    exact (hφ_int μ).integral_prod_right
  rw [hFubini P, hFubini Q]
  calc ∫ t, P.real {x : α | t ≤ g x} ∂ν
      ≤ ∫ t, (Q.real {x : α | t ≤ g x} + δ) ∂ν :=
        integral_mono (hInt P) ((hInt Q).add (integrable_const δ)) fun t ↦ by
          have h1 := (hPQ.approxIndistinguishableReal (hg_meas (measurableSet_Ici (a := t)))).1
          rw [Real.exp_zero, one_mul] at h1; exact h1
    _ = (∫ t, Q.real {x : α | t ≤ g x} ∂ν) + δ := by
        rw [integral_add (hInt Q) (integrable_const δ), integral_const, probReal_univ, one_smul]

/-- Binary product composition for $(0, \delta)$-indistinguishability of probability measures. -/
theorem isApproxIndistinguishable_prod_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P₁ Q₁ : Measure α} {P₂ Q₂ : Measure β}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    {δ₁ δ₂ : ℝ} (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂)
    (h₁ : InformationTheory.IsApproxIndistinguishable 0 δ₁ P₁ Q₁)
    (h₂ : InformationTheory.IsApproxIndistinguishable 0 δ₂ P₂ Q₂) :
    InformationTheory.IsApproxIndistinguishable 0 (δ₁ + δ₂) (P₁.prod P₂) (Q₁.prod Q₂) := by
  have hone : ∀ (M₁ : Measure α) (M₂ : Measure β) [IsProbabilityMeasure M₁]
      [IsProbabilityMeasure M₂] (N₁ : Measure α) (N₂ : Measure β) [IsProbabilityMeasure N₁]
      [IsProbabilityMeasure N₂] (c₁ c₂ : ℝ),
      InformationTheory.IsApproxIndistinguishable 0 c₁ M₁ N₁ →
      InformationTheory.IsApproxIndistinguishable 0 c₂ M₂ N₂ →
      ∀ {S : Set (α × β)}, MeasurableSet S →
        (M₁.prod M₂).real S ≤ (N₁.prod N₂).real S + (c₁ + c₂) := by
    intro M₁ M₂ _ _ N₁ N₂ _ _ c₁ c₂ hM₁ hM₂ S hS
    let ψ : α × β → ℝ := S.indicator 1
    have hψ_meas : Measurable ψ := measurable_const.indicator hS
    have hψ_int (A : Measure α) (B : Measure β) [IsProbabilityMeasure A]
        [IsProbabilityMeasure B] : Integrable ψ (A.prod B) :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by dsimp [ψ]; by_cases hp : p ∈ S <;> simp [hp])
    have hslice (B : Measure β) [IsProbabilityMeasure B] (x : α) :
        ∫ y, ψ (x, y) ∂B = B.real (Prod.mk x ⁻¹' S) := by
      have heq : (fun y ↦ ψ (x, y)) = (Prod.mk x ⁻¹' S).indicator 1 := by
        ext y; by_cases h : (x, y) ∈ S <;> simp [ψ, h]
      rw [heq, integral_indicator_one (measurable_prodMk_left hS)]
    have hprod_eq (A : Measure α) (B : Measure β) [IsProbabilityMeasure A]
        [IsProbabilityMeasure B] :
        (A.prod B).real S = ∫ x, B.real (Prod.mk x ⁻¹' S) ∂A := by
      calc (A.prod B).real S = ∫ p, ψ p ∂(A.prod B) := (integral_indicator_one hS).symm
        _ = ∫ x, (∫ y, ψ (x, y) ∂B) ∂A := integral_prod ψ (hψ_int A B)
        _ = ∫ x, B.real (Prod.mk x ⁻¹' S) ∂A := by simp_rw [hslice]
    have hInt_slice (A : Measure α) (B : Measure β) [IsProbabilityMeasure A]
        [IsProbabilityMeasure B] : Integrable (fun x ↦ B.real (Prod.mk x ⁻¹' S)) A := by
      rw [show (fun x ↦ B.real (Prod.mk x ⁻¹' S)) = fun x ↦ ∫ y, ψ (x, y) ∂B from
        funext fun x ↦ (hslice B x).symm]
      exact (hψ_int A B).integral_prod_left
    have hMeasN2 : Measurable (fun x ↦ N₂.real (Prod.mk x ⁻¹' S)) := by
      rw [show (fun x ↦ N₂.real (Prod.mk x ⁻¹' S)) = fun x ↦ ∫ y, ψ (x, y) ∂N₂ from
        funext fun x ↦ (hslice N₂ x).symm]
      have hsm : StronglyMeasurable (Function.uncurry fun x y ↦ ψ (x, y)) :=
        hψ_meas.stronglyMeasurable
      exact StronglyMeasurable.measurable hsm.integral_prod_right
    rw [hprod_eq M₁ M₂, hprod_eq N₁ N₂]
    have hstep1 : ∫ x, M₂.real (Prod.mk x ⁻¹' S) ∂M₁ ≤
        (∫ x, N₂.real (Prod.mk x ⁻¹' S) ∂M₁) + c₂ := by
      calc ∫ x, M₂.real (Prod.mk x ⁻¹' S) ∂M₁
          ≤ ∫ x, (N₂.real (Prod.mk x ⁻¹' S) + c₂) ∂M₁ :=
            integral_mono (hInt_slice M₁ M₂) ((hInt_slice M₁ N₂).add (integrable_const c₂))
              fun x ↦ by
                simpa [Real.exp_zero] using
                  (hM₂.approxIndistinguishableReal (measurable_prodMk_left hS)).1
        _ = (∫ x, N₂.real (Prod.mk x ⁻¹' S) ∂M₁) + c₂ := by
            rw [integral_add (hInt_slice M₁ N₂) (integrable_const c₂),
              integral_const, probReal_univ, one_smul]
    have hstep2 : ∫ x, N₂.real (Prod.mk x ⁻¹' S) ∂M₁ ≤
        (∫ x, N₂.real (Prod.mk x ⁻¹' S) ∂N₁) + c₁ :=
      integral_le_integral_add_of_isApproxIndistinguishable_zero hM₁ hMeasN2
        (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    linarith
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro S hS
  simp only [InformationTheory.approxIndistinguishableReal_iff, Real.exp_zero, one_mul]
  exact ⟨hone P₁ P₂ Q₁ Q₂ δ₁ δ₂ h₁ h₂ hS, hone Q₁ Q₂ P₁ P₂ δ₁ δ₂ h₁.symm h₂.symm hS⟩

/-- Finite product composition on `Fin n` for $(0, \delta)$-indistinguishability. -/
theorem isApproxIndistinguishable_pi_fin_zero {Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {P Q : Fin n → Measure Y} [hP : ∀ k, IsProbabilityMeasure (P k)]
    [hQ : ∀ k, IsProbabilityMeasure (Q k)]
    {δ : Fin n → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hPQ : ∀ k, InformationTheory.IsApproxIndistinguishable 0 (δ k) (P k) (Q k)) :
    InformationTheory.IsApproxIndistinguishable 0 (∑ k : Fin n, δ k)
      (Measure.pi P) (Measure.pi Q) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      InformationTheory.isApproxIndistinguishable_iff_forall]
    intro S _
    rw [InformationTheory.approxIndistinguishableReal_iff, Real.exp_zero, one_mul, add_zero]
    by_cases hS : S.Nonempty
    · have hSu : S = Set.univ := Set.eq_univ_of_forall fun x ↦ by convert hS.some_mem
      subst hSu; simp
    · rw [Set.not_nonempty_iff_eq_empty.mp hS]; simp
  | succ n ih =>
    let consMeas : Y × (Fin n → Y) → (Fin (n + 1) → Y) := fun p ↦ Fin.cons p.1 p.2
    have hcons_meas : Measurable consMeas := measurable_pi_iff.mpr fun j ↦
      Fin.cases measurable_fst (fun i ↦ (measurable_pi_apply i).comp measurable_snd) j
    have hpi_eq (M : Fin (n + 1) → Measure Y) [hM : ∀ k, IsProbabilityMeasure (M k)] :
        Measure.pi M = ((M 0).prod (Measure.pi (Fin.tail M))).map consMeas := by
      let _ : ∀ i, IsProbabilityMeasure (Fin.tail M i) := fun i ↦ hM i.succ
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hcons_meas (MeasurableSet.univ_pi hs)]
      have hpre : consMeas ⁻¹' (Set.univ.pi s) = s 0 ×ˢ Set.univ.pi (Fin.tail s) := by
        ext ⟨y, f⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_prod, consMeas, Fin.tail]
        exact ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun ⟨h0, ht⟩ j ↦ Fin.cases h0 ht j⟩
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]; rfl
    let _ : ∀ i, IsProbabilityMeasure (Fin.tail P i) := fun i ↦ hP i.succ
    let _ : ∀ i, IsProbabilityMeasure (Fin.tail Q i) := fun i ↦ hQ i.succ
    rw [hpi_eq P, hpi_eq Q, Fin.sum_univ_succ]
    exact (isApproxIndistinguishable_prod_zero (hδ 0)
      (Finset.sum_nonneg fun i _ ↦ hδ i.succ) (hPQ 0)
      (ih (fun i ↦ hδ i.succ) (fun i ↦ hPQ i.succ))).map hcons_meas

/-- Finite product composition on any `Fintype` index set for $(0, \delta)$-indistinguishability. -/
theorem isApproxIndistinguishable_pi_zero {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    {P Q : ι → Measure Y} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]
    {δ : ι → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hPQ : ∀ i, InformationTheory.IsApproxIndistinguishable 0 (δ i) (P i) (Q i)) :
    InformationTheory.IsApproxIndistinguishable 0 (∑ i : ι, δ i)
      (Measure.pi P) (Measure.pi Q) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eqv : (Fin (Fintype.card ι) → Y) ≃ᵐ (ι → Y) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Y) e
  have hmap (M : ι → Measure Y) [∀ i, IsProbabilityMeasure (M i)] :
      (Measure.pi fun k : Fin (Fintype.card ι) ↦ M (e k)).map eqv = Measure.pi M :=
    Measure.pi_map_piCongrLeft e M
  rw [← hmap P, ← hmap Q, ← Equiv.sum_comp e]
  exact (isApproxIndistinguishable_pi_fin_zero (fun k ↦ hδ (e k))
    (fun k ↦ hPQ (e k))).map eqv.measurable

private lemma abs_measureReal_sub_le_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A E : Set α) :
    |μ.real E - μ.real A| ≤ μ.real (A ∆ E) := by
  have h1 : μ.real E ≤ μ.real A + μ.real (A ∆ E) :=
    (measureReal_mono fun x hx ↦ by
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr (Or.inr ⟨hx, hxA⟩)).trans (measureReal_union_le A (A ∆ E))
  have h2 : μ.real A ≤ μ.real E + μ.real (A ∆ E) :=
    (measureReal_mono fun x hx ↦ by
      by_cases hxE : x ∈ E
      · exact Or.inl hxE
      · exact Or.inr (Or.inl ⟨hx, hxE⟩)).trans (measureReal_union_le E (A ∆ E))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Infinite product composition on `ℕ` for summable $(0, \delta_t)$-indistinguishability. -/
theorem isApproxIndistinguishable_infinitePi_zero {Y : Type*} [MeasurableSpace Y]
    {P Q : ℕ → Measure Y} [∀ t, IsProbabilityMeasure (P t)]
    [∀ t, IsProbabilityMeasure (Q t)]
    {δ : ℕ → ℝ} (hδ_nn : ∀ t, 0 ≤ δ t) (hδ_sum : Summable δ)
    (hPQ : ∀ t, InformationTheory.IsApproxIndistinguishable 0 (δ t) (P t) (Q t)) :
    InformationTheory.IsApproxIndistinguishable 0 (∑' t : ℕ, δ t)
      (Measure.infinitePi P) (Measure.infinitePi Q) := by
  let μ := Measure.infinitePi P
  let ν := Measure.infinitePi Q
  let Δ := ∑' t : ℕ, δ t
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E hE
  rw [InformationTheory.approxIndistinguishableReal_iff, Real.exp_zero, one_mul]
  have habs : |μ.real E - ν.real E| ≤ Δ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let lam : Measure (ℕ → Y) := μ + ν
    have hcov : ∃ D : Set (Set (ℕ → Y)), D.Countable ∧
        D ⊆ measurableCylinders (fun _ : ℕ ↦ Y) ∧ lam (⋃₀ D)ᶜ = 0 := by
      refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
      rw [Set.singleton_subset_iff, ← cylinder_univ (∅ : Finset ℕ)]
      exact cylinder_mem_measurableCylinders _ _ MeasurableSet.univ
    obtain ⟨A, hA_cyl, hA_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := lam) isSetRing_measurableCylinders hcov generateFrom_measurableCylinders.symm hE
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders A).1 hA_cyl
    have hcyl (M : ℕ → Measure Y) [∀ t, IsProbabilityMeasure (M t)] :
        (Measure.infinitePi M).real (cylinder s S) = (Measure.pi fun i : s ↦ M i).real S := by
      rw [cylinder, ← map_measureReal_apply (measurable_restrict s) hS,
        Measure.infinitePi_map_restrict]
    have hcyl_diff : |μ.real (cylinder s S) - ν.real (cylinder s S)| ≤ Δ := by
      rw [hcyl P, hcyl Q]
      have hfin := isApproxIndistinguishable_pi_zero (fun i : s ↦ hδ_nn i.1) (fun i : s ↦ hPQ i.1)
      have hle1 := (hfin.approxIndistinguishableReal hS).1
      have hle2 := (hfin.approxIndistinguishableReal hS).2
      simp only [Real.exp_zero, one_mul] at hle1 hle2
      have hsum_le : (∑ i : s, δ i.1) ≤ Δ := by
        rw [Finset.sum_coe_sort s δ]; exact hδ_sum.sum_le_tsum s fun t _ ↦ hδ_nn t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hμ_symm : |μ.real E - μ.real (cylinder s S)| ≤ ε / 2 :=
      (abs_measureReal_sub_le_symmDiff μ (cylinder s S) E).trans
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ((le_add_right le_rfl).trans hA_lt.le)).trans_eq
          (ENNReal.toReal_ofReal (half_pos hε).le))
    have hν_symm : |ν.real E - ν.real (cylinder s S)| ≤ ε / 2 :=
      (abs_measureReal_sub_le_symmDiff ν (cylinder s S) E).trans
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ((le_add_left le_rfl).trans hA_lt.le)).trans_eq
          (ENNReal.toReal_ofReal (half_pos hε).le))
    linarith [abs_sub_le (μ.real E) (μ.real (cylinder s S)) (ν.real E),
      abs_sub_le (μ.real (cylinder s S)) (ν.real (cylinder s S)) (ν.real E),
      abs_sub_comm (ν.real E) (ν.real (cylinder s S))]
  dsimp only [μ, ν, Δ] at habs; obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨sub_le_iff_le_add'.mp hhi,
    by rw [one_mul]; exact sub_le_iff_le_add'.mp (by simpa [neg_sub] using neg_le_neg hlo)⟩

/-- Vector dynamic stochastic quantizer $(0, \|y - y'\|_1 / d_t)$-indistinguishability. -/
theorem isApproxIndistinguishable_quantizerVecMeasure {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (y y' : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.IsApproxIndistinguishable 0 (vecL1Norm (y - y') / d_t)
      (quantizerVecMeasure d_t y) (quantizerVecMeasure d_t y') := by
  let _ : ∀ ℓ : Fin d, IsProbabilityMeasure (quantizerMeasure d_t (y.ofLp ℓ)) :=
    fun ℓ ↦ isProbabilityMeasure_quantizerMeasure hd (y.ofLp ℓ)
  let _ : ∀ ℓ : Fin d, IsProbabilityMeasure (quantizerMeasure d_t (y'.ofLp ℓ)) :=
    fun ℓ ↦ isProbabilityMeasure_quantizerMeasure hd (y'.ofLp ℓ)
  have hpi := isApproxIndistinguishable_pi_zero
    (fun ℓ : Fin d ↦ div_nonneg (abs_nonneg _) hd.le)
    (fun ℓ : Fin d ↦ isApproxIndistinguishable_quantizerMeasure hd (y.ofLp ℓ) (y'.ofLp ℓ))
  have hsum : (∑ ℓ : Fin d, |y.ofLp ℓ - y'.ofLp ℓ| / d_t) = vecL1Norm (y - y') / d_t := by
    rw [← Finset.sum_div, vecL1Norm_apply]; rfl
  rw [quantizerVecMeasure_def, quantizerVecMeasure_def, ← hsum]
  exact hpi.map (WithLp.measurable_toLp 2 (Fin d → ℝ))

/-- Joint single-step $(θ, ψ)$ dynamic stochastic quantizer indistinguishability. -/
theorem isApproxIndistinguishable_quantizerPair {d : ℕ} {d_t : ℝ} (hd : 0 < d_t)
    (θ θ' ψ ψ' : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.IsApproxIndistinguishable 0
      ((vecL1Norm (θ - θ') + vecL1Norm (ψ - ψ')) / d_t)
      ((quantizerVecMeasure d_t θ).prod (quantizerVecMeasure d_t ψ))
      ((quantizerVecMeasure d_t θ').prod (quantizerVecMeasure d_t ψ')) := by
  let _ := isProbabilityMeasure_quantizerVecMeasure hd θ
  let _ := isProbabilityMeasure_quantizerVecMeasure hd θ'
  let _ := isProbabilityMeasure_quantizerVecMeasure hd ψ
  let _ := isProbabilityMeasure_quantizerVecMeasure hd ψ'
  rw [add_div]
  exact isApproxIndistinguishable_prod_zero
    (div_nonneg (vecL1Norm_nonneg _) hd.le) (div_nonneg (vecL1Norm_nonneg _) hd.le)
    (isApproxIndistinguishable_quantizerVecMeasure hd θ θ')
    (isApproxIndistinguishable_quantizerVecMeasure hd ψ ψ')

end ProductComposition

section SensitivityAndFiniteLDP

/-- Triangle inequality for the coordinatewise $\ell_1$ norm `vecL1Norm` under addition. -/
lemma vecL1Norm_add_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm (x + y) ≤ vecL1Norm x + vecL1Norm y := by
  simp only [vecL1Norm_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ℓ _ ↦ abs_add_le _ _

/-- Triangle inequality for the coordinatewise $\ell_1$ norm `vecL1Norm` under subtraction. -/
lemma vecL1Norm_sub_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm (x - y) ≤ vecL1Norm x + vecL1Norm y := by
  rw [sub_eq_add_neg]
  exact (vecL1Norm_add_le x (-y)).trans_eq (by simp [vecL1Norm_apply])

/-- Homogeneity of `vecL1Norm` under scalar multiplication. -/
lemma vecL1Norm_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm (c • x) = |c| * vecL1Norm x := by
  simp only [vecL1Norm_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `vecL1Norm` over finite sums. -/
lemma vecL1Norm_sum_le {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    vecL1Norm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, vecL1Norm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecL1Norm_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecL1Norm_add_le _ _).trans (add_le_add_right ih (vecL1Norm (f a)))

section LocalDynamicsAndRelease

variable {m d : ℕ} {Data : Type*}
  (R C : Matrix (Fin m) (Fin m) ℝ)
  (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
  (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
  (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))

/-- Coupled local-agent state sequence `(θ_t^i, ψ_t^i)` in Algorithm 1 with fixed initial states
`(θ₀, ψ₀)`, fixed incoming neighbor quantized messages `(qθ_in, qψ_in)`, and local sample stream
`D : ℕ → Data`. -/
def localAgentState (D : ℕ → Data) : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (θ₀, ψ₀)
  | t + 1 =>
      let prev := localAgentState D t
      let ψ_next := (1 + C i i) • prev.2 + ∑ j ∈ Finset.univ.erase i, C i j • qψ_in t j +
        algoStepSize lam0 nu t • onlineLocalGrad gradL (fun _ ↦ D) i t prev.1
      let θ_next := (1 + R i i) • prev.1 + ∑ j ∈ Finset.univ.erase i, R i j • qθ_in t j -
        ((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ_next - prev.2)
      (θ_next, ψ_next)

/-- Defining equation for `localAgentState`. -/
lemma localAgentState_def (D : ℕ → Data) (t : ℕ) :
    localAgentState R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t =
      match t with
      | 0 => (θ₀, ψ₀)
      | s + 1 =>
          let prev := localAgentState R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D s
          let ψ_next := (1 + C i i) • prev.2 +
            ∑ j ∈ Finset.univ.erase i, C i j • qψ_in s j +
            algoStepSize lam0 nu s • onlineLocalGrad gradL (fun _ ↦ D) i s prev.1
          let θ_next := (1 + R i i) • prev.1 +
            ∑ j ∈ Finset.univ.erase i, R i j • qθ_in s j -
            ((1 / ((m : ℝ) * eigenvectorTracker R s i i)) : ℝ) • (ψ_next - prev.2)
          (θ_next, ψ_next) := by
  cases t <;> rfl

/-- Local primal iterate $\theta_t^i$ induced by dataset stream `D`. -/
def localAgentTheta (D : ℕ → Data) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (localAgentState R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t).1

/-- Defining equation for `localAgentTheta`. -/
lemma localAgentTheta_def (D : ℕ → Data) (t : ℕ) :
    localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t =
      (localAgentState R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t).1 := by
  rfl

/-- Local gradient-tracking iterate $\psi_t^i$ induced by dataset stream `D`. -/
def localAgentPsi (D : ℕ → Data) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (localAgentState R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t).2

/-- Defining equation for `localAgentPsi`. -/
lemma localAgentPsi_def (D : ℕ → Data) (t : ℕ) :
    localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t =
      (localAgentState R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t).2 := by
  rfl

/-- Initial value of `localAgentTheta` at `t = 0`. -/
@[simp] lemma localAgentTheta_zero (D : ℕ → Data) :
    localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D 0 = θ₀ := by
  rw [localAgentTheta, localAgentState]

/-- Initial value of `localAgentPsi` at `t = 0`. -/
@[simp] lemma localAgentPsi_zero (D : ℕ → Data) :
    localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D 0 = ψ₀ := by
  rw [localAgentPsi, localAgentState]

/-- One-step update equation for `localAgentPsi`. -/
@[simp] lemma localAgentPsi_succ (D : ℕ → Data) (t : ℕ) :
    localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) =
      (1 + C i i) • localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t +
        ∑ j ∈ Finset.univ.erase i, C i j • qψ_in t j +
        algoStepSize lam0 nu t • onlineLocalGrad gradL (fun _ ↦ D) i t
          (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t) := by
  rw [localAgentPsi, localAgentState]; dsimp only; rw [localAgentTheta, localAgentPsi]

/-- One-step update equation for `localAgentTheta`. -/
@[simp] lemma localAgentTheta_succ (D : ℕ → Data) (t : ℕ) :
    localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) =
      (1 + R i i) • localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t +
        ∑ j ∈ Finset.univ.erase i, R i j • qθ_in t j -
        ((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) •
          (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) -
            localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t) := by
  rw [localAgentTheta, localAgentState, localAgentPsi_succ]; dsimp only
  rw [localAgentTheta, localAgentPsi]

/-- Embed a finite `T`-step dataset `D : Fin T → Data` into an infinite stream `ℕ → Data` using
a default element `dflt : Data` beyond `T`. -/
def extendDataset {Data : Type*} {T : ℕ} (dflt : Data) (D : Fin T → Data) (t : ℕ) : Data :=
  if ht : t < T then D ⟨t, ht⟩ else dflt

/-- Defining equation for `extendDataset`. -/
lemma extendDataset_def {Data : Type*} {T : ℕ} (dflt : Data) (D : Fin T → Data) (t : ℕ) :
    extendDataset dflt D t = if ht : t < T then D ⟨t, ht⟩ else dflt := by
  rfl

end LocalDynamicsAndRelease

section ReleaseLaws

variable {m d : ℕ} {Data : Type*}
  (R C : Matrix (Fin m) (Fin m) ℝ)
  (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
  (lam0 nu : ℝ) (d0 sigma : Fin m → ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
  (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))

/-- Single-step quantized release distribution of agent `i` at iteration `t`. -/
def localReleaseLawStep (D : ℕ → Data) (t : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (quantizerVecMeasure (quantStepsize (d0 i) (sigma i) t)
    (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t)).prod
    (quantizerVecMeasure (quantStepsize (d0 i) (sigma i) t)
      (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t))

/-- Defining equation for `localReleaseLawStep`. -/
lemma localReleaseLawStep_def (D : ℕ → Data) (t : ℕ) :
    localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D t =
      (quantizerVecMeasure (quantStepsize (d0 i) (sigma i) t)
        (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t)).prod
        (quantizerVecMeasure (quantStepsize (d0 i) (sigma i) t)
          (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t)) := by
  rfl

/-- The single-step quantized release law `localReleaseLawStep` is a probability measure whenever
every agent has positive initial quantization stepsize. -/
lemma isProbabilityMeasure_localReleaseLawStep {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    (hd0 : ∀ j, 0 < d0 j) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (D : ℕ → Data) (t : ℕ) :
    IsProbabilityMeasure
      (localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D t) := by
  have hd : 0 < quantStepsize (d0 i) (sigma i) t := by
    rw [quantStepsize_apply]; exact div_pos (hd0 i) (by positivity)
  let _ := isProbabilityMeasure_quantizerVecMeasure hd
    (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t)
  let _ := isProbabilityMeasure_quantizerVecMeasure hd
    (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t)
  rw [localReleaseLawStep_def]; infer_instance

/-- Finite-horizon `T`-step quantized release law of agent `i` on `(Fin T → ℝ^d × ℝ^d)`. -/
def localReleaseLawFinite (dflt : Data) (T : ℕ) (D : Fin T → Data) :
    Measure (Fin T → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun t : Fin T ↦
    localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in
      (extendDataset dflt D) t.1

/-- Defining equation for `localReleaseLawFinite`. -/
lemma localReleaseLawFinite_def (dflt : Data) (T : ℕ) (D : Fin T → Data) :
    localReleaseLawFinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in dflt T D =
      Measure.pi fun t : Fin T ↦
        localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in
          (extendDataset dflt D) t.1 := by
  rfl

/-- The finite-horizon quantized release law `localReleaseLawFinite` is a probability measure
whenever every agent has positive initial quantization stepsize. -/
lemma isProbabilityMeasure_localReleaseLawFinite {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    (hd0 : ∀ j, 0 < d0 j) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T : ℕ) (D : Fin T → Data) :
    IsProbabilityMeasure
      (localReleaseLawFinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in dflt T D) := by
  let _ : ∀ t : Fin T, IsProbabilityMeasure
      (localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt D) t.1) := fun t ↦
    isProbabilityMeasure_localReleaseLawStep R C gradL hd0 i θ₀ ψ₀ qθ_in qψ_in
      (extendDataset dflt D) t.1
  rw [localReleaseLawFinite_def]; infer_instance

/-- Infinite-horizon quantized release law of agent `i` on `(ℕ → ℝ^d × ℝ^d)`. -/
def localReleaseLawInfinite (D : ℕ → Data) :
    Measure (ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Measure.infinitePi fun t : ℕ ↦
    localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D t

/-- Defining equation for `localReleaseLawInfinite`. -/
lemma localReleaseLawInfinite_def (D : ℕ → Data) :
    localReleaseLawInfinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D =
      Measure.infinitePi fun t : ℕ ↦
        localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D t := by
  rfl

/-- The infinite-horizon quantized release law `localReleaseLawInfinite` is a probability measure
whenever every agent has positive initial quantization stepsize. -/
lemma isProbabilityMeasure_localReleaseLawInfinite {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    (hd0 : ∀ j, 0 < d0 j) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d)) (D : ℕ → Data) :
    IsProbabilityMeasure
      (localReleaseLawInfinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D) := by
  let _ : ∀ t : ℕ, IsProbabilityMeasure
      (localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D t) :=
    isProbabilityMeasure_localReleaseLawStep R C gradL hd0 i θ₀ ψ₀ qθ_in qψ_in D
  rw [localReleaseLawInfinite_def]; infer_instance

end ReleaseLaws

/-- Finite-horizon gradient-tracker sensitivity bound $\varrho_{t,\psi}^i$ in `(26)`. -/
def varrhoPsi {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (d_l lam0 nu : ℝ) (i : Fin m) (t : ℕ) : ℝ :=
  2 * d_l * ∑ p ∈ Finset.range t, (1 - |C i i|) ^ p * algoStepSize lam0 nu (t - 1 - p)

/-- Defining equation for `varrhoPsi`. -/
lemma varrhoPsi_def {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (d_l lam0 nu : ℝ) (i : Fin m) (t : ℕ) :
    varrhoPsi C d_l lam0 nu i t =
      2 * d_l * ∑ p ∈ Finset.range t, (1 - |C i i|) ^ p * algoStepSize lam0 nu (t - 1 - p) := by
  rw [varrhoPsi]

/-- Value of `varrhoPsi` at `t = 0`. -/
@[simp] lemma varrhoPsi_zero {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (d_l lam0 nu : ℝ) (i : Fin m) :
    varrhoPsi C d_l lam0 nu i 0 = 0 := by simp [varrhoPsi_def]

/-- One-step recurrence relation for `varrhoPsi`. -/
lemma varrhoPsi_succ {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (d_l lam0 nu : ℝ) (i : Fin m) (t : ℕ) :
    varrhoPsi C d_l lam0 nu i (t + 1) =
      (1 - |C i i|) * varrhoPsi C d_l lam0 nu i t + 2 * d_l * algoStepSize lam0 nu t := by
  rw [varrhoPsi_def, varrhoPsi_def, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, one_mul]
  have hsum :
      ∑ k ∈ Finset.range t, (1 - |C i i|) ^ (k + 1) * algoStepSize lam0 nu (t + 1 - 1 - (k + 1)) =
      (1 - |C i i|) * ∑ k ∈ Finset.range t, (1 - |C i i|) ^ k *
        algoStepSize lam0 nu (t - 1 - k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show t + 1 - 1 - (k + 1) = t - 1 - k by omega, pow_succ']; ring
  rw [hsum, Nat.add_sub_cancel]; ring

/-- Nonnegativity of `varrhoPsi` under Assumption 4 and nonnegative parameters. -/
lemma varrhoPsi_nonneg {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) {d_l lam0 nu : ℝ} (hdl : 0 ≤ d_l) (hlam0 : 0 ≤ lam0)
    (i : Fin m) (t : ℕ) : 0 ≤ varrhoPsi C d_l lam0 nu i t := by
  have hC := (hasSpanningTreeWeights_iff.mp hRC).2.2.2.1 i
  have h1C : 0 ≤ 1 - |C i i| := by rw [abs_of_neg hC.1]; linarith
  rw [varrhoPsi_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ mul_nonneg (pow_nonneg h1C p) ?_)
  rw [algoStepSize_apply]; positivity

/-- Finite-horizon primal-iterate sensitivity bound $\varrho_{t,\theta}^i$ in `(27)`. -/
def varrhoTheta {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (d_l lam0 nu C_z P_z u_i : ℝ) (i : Fin m) (t : ℕ) : ℝ :=
  ∑ p ∈ Finset.range t, (1 - |R i i|) ^ (t - p - 1) * (C_z * P_z ^ p + 1 / |u_i|) *
    (varrhoPsi C d_l lam0 nu i (p + 1) + varrhoPsi C d_l lam0 nu i p)

/-- Defining equation for `varrhoTheta`. -/
lemma varrhoTheta_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (d_l lam0 nu C_z P_z u_i : ℝ) (i : Fin m) (t : ℕ) :
    varrhoTheta R C d_l lam0 nu C_z P_z u_i i t =
      ∑ p ∈ Finset.range t, (1 - |R i i|) ^ (t - p - 1) * (C_z * P_z ^ p + 1 / |u_i|) *
        (varrhoPsi C d_l lam0 nu i (p + 1) + varrhoPsi C d_l lam0 nu i p) := by
  rw [varrhoTheta]

/-- Value of `varrhoTheta` at `t = 0`. -/
@[simp] lemma varrhoTheta_zero {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (d_l lam0 nu C_z P_z u_i : ℝ) (i : Fin m) :
    varrhoTheta R C d_l lam0 nu C_z P_z u_i i 0 = 0 := by simp [varrhoTheta_def]

/-- One-step recurrence relation for `varrhoTheta`. -/
lemma varrhoTheta_succ {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (d_l lam0 nu C_z P_z u_i : ℝ) (i : Fin m) (t : ℕ) :
    varrhoTheta R C d_l lam0 nu C_z P_z u_i i (t + 1) =
      (1 - |R i i|) * varrhoTheta R C d_l lam0 nu C_z P_z u_i i t +
        (C_z * P_z ^ t + 1 / |u_i|) *
          (varrhoPsi C d_l lam0 nu i (t + 1) + varrhoPsi C d_l lam0 nu i t) := by
  simp only [varrhoTheta_def, Finset.sum_range_succ, Nat.add_sub_cancel_left, Nat.sub_self,
    pow_zero, one_mul]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpt : p < t := Finset.mem_range.mp hp
  rw [show t + 1 - p - 1 = (t - p - 1) + 1 by omega, pow_succ']; ring

/-- Nonnegativity of `varrhoTheta` under Assumption 4 and nonnegative parameters. -/
lemma varrhoTheta_nonneg {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) {d_l lam0 nu C_z P_z u_i : ℝ}
    (hdl : 0 ≤ d_l) (hlam0 : 0 ≤ lam0) (hCz : 0 ≤ C_z) (hPz : 0 ≤ P_z)
    (i : Fin m) (t : ℕ) : 0 ≤ varrhoTheta R C d_l lam0 nu C_z P_z u_i i t := by
  have hR := (hasSpanningTreeWeights_iff.mp hRC).2.2.1 i
  have h1R : 0 ≤ 1 - |R i i| := by rw [abs_of_neg hR.1]; linarith
  rw [varrhoTheta_def]
  refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (pow_nonneg h1R _) (by positivity)) ?_
  exact add_nonneg (varrhoPsi_nonneg hRC hdl hlam0 i (p + 1)) (varrhoPsi_nonneg hRC hdl hlam0 i p)

/-- Prefix agreement on `D, D'` up to `t` implies equality of `localAgentTheta` and
`localAgentPsi` at step `t`. -/
lemma localAgent_eq_of_prefix_eq {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    {D D' : ℕ → Data} {t : ℕ} (hpref : ∀ p < t, D p = D' p) :
    localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t =
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t ∧
    localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t =
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨ihθ, ihψ⟩ := ih fun p hp ↦ hpref p (Nat.lt_succ_of_lt hp)
    have hgrad : onlineLocalGrad gradL (fun _ ↦ D) i t
        (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t) =
        onlineLocalGrad gradL (fun _ ↦ D') i t
          (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t) := by
      simp only [onlineLocalGrad_apply, ihθ]; congr 1
      exact Finset.sum_congr rfl fun p hp ↦ by rw [hpref p (Finset.mem_range.mp hp)]
    have hpsi : localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) =
        localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' (t + 1) := by
      simp only [localAgentPsi_succ, ihψ, hgrad]
    exact ⟨by simp only [localAgentTheta_succ, ihθ, ihψ, hpsi], hpsi⟩

/-- One-step sensitivity recursion for the local gradient-tracking iterate `localAgentPsi`. -/
lemma localAgent_psi_step_bound {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l : ℝ} (hGrad : HasBoundedGradL1 gradL d_l)
    {lam0 nu : ℝ} (hlam0 : 0 < lam0) (i : Fin m)
    (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (D D' : ℕ → Data) (t : ℕ) :
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' (t + 1)) ≤
      (1 - |C i i|) * vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
        localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t) +
        2 * d_l * algoStepSize lam0 nu t := by
  have hC := (hasSpanningTreeWeights_iff.mp hRC).2.2.2.1 i
  have h1C_eq : |1 + C i i| = 1 - |C i i| := by rw [abs_of_pos hC.2, abs_of_neg hC.1]; ring
  have hlam_pos : 0 < algoStepSize lam0 nu t := by rw [algoStepSize_apply]; positivity
  set ψt := localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t
  set ψt' := localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t
  set θt := localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t
  set θt' := localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t
  let gdiff := onlineLocalGrad gradL (fun _ ↦ D) i t θt - onlineLocalGrad gradL (fun _ ↦ D') i t θt'
  have hdiff : localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' (t + 1) =
      (1 + C i i) • (ψt - ψt') + algoStepSize lam0 nu t • gdiff := by
    simp only [localAgentPsi_succ, ψt, ψt', θt, θt', gdiff, smul_sub]; abel
  have hgrad_le : vecL1Norm gdiff ≤ 2 * d_l := by
    obtain ⟨_, hbd⟩ := hasBoundedGradL1_iff.mp hGrad
    simp only [gdiff, onlineLocalGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [vecL1Norm_smul, abs_of_pos (by positivity)]
    calc (1 / ((t : ℝ) + 1)) * vecL1Norm (∑ k ∈ Finset.range (t + 1),
          (gradL i θt (D k) - gradL i θt' (D' k)))
        ≤ (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1),
            vecL1Norm (gradL i θt (D k) - gradL i θt' (D' k)) :=
          mul_le_mul_of_nonneg_left (vecL1Norm_sum_le _ _) (by positivity)
      _ ≤ (1 / ((t : ℝ) + 1)) * ∑ _k ∈ Finset.range (t + 1), (2 * d_l) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
            linarith [vecL1Norm_sub_le (gradL i θt (D k)) (gradL i θt' (D' k)),
              hbd i (D k) θt, hbd i (D' k) θt']) (by positivity)
      _ = 2 * d_l := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          field_simp [(show (t : ℝ) + 1 ≠ 0 by positivity)]
  rw [hdiff]
  calc vecL1Norm ((1 + C i i) • (ψt - ψt') + algoStepSize lam0 nu t • gdiff)
      ≤ vecL1Norm ((1 + C i i) • (ψt - ψt')) + vecL1Norm (algoStepSize lam0 nu t • gdiff) :=
        vecL1Norm_add_le _ _
    _ = (1 - |C i i|) * vecL1Norm (ψt - ψt') + algoStepSize lam0 nu t * vecL1Norm gdiff := by
        rw [vecL1Norm_smul, vecL1Norm_smul, h1C_eq, abs_of_pos hlam_pos]
    _ ≤ (1 - |C i i|) * vecL1Norm (ψt - ψt') + algoStepSize lam0 nu t * (2 * d_l) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hgrad_le hlam_pos.le) _
    _ = (1 - |C i i|) * vecL1Norm (ψt - ψt') + 2 * d_l * algoStepSize lam0 nu t := by ring

/-- One-step sensitivity recursion for the local primal iterate `localAgentTheta`. -/
lemma localAgent_theta_step_bound {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) {C_z P_z u_i : ℝ} (hCz : 0 ≤ C_z) (hPz : 0 ≤ P_z) (hu_ne : u_i ≠ 0)
    (i : Fin m)
    (hz : ∀ t : ℕ, |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - u_i⁻¹| ≤ C_z * P_z ^ t)
    (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (D D' : ℕ → Data) (t : ℕ) :
    vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' (t + 1)) ≤
      (1 - |R i i|) * vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
        localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t) +
        (C_z * P_z ^ t + 1 / |u_i|) *
          (vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) -
            localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' (t + 1)) +
           vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
            localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t)) := by
  have hR := (hasSpanningTreeWeights_iff.mp hRC).2.2.1 i
  have h1R_eq : |1 + R i i| = 1 - |R i i| := by rw [abs_of_pos hR.2, abs_of_neg hR.1]; ring
  set α : ℝ := 1 / ((m : ℝ) * eigenvectorTracker R t i i)
  have hinv_le : |α| ≤ C_z * P_z ^ t + 1 / |u_i| := by
    have h1 : |α| - |u_i⁻¹| ≤ |α - u_i⁻¹| := abs_sub_abs_le_abs_sub α u_i⁻¹
    have h2 : |α - u_i⁻¹| ≤ C_z * P_z ^ t := by simpa [α, one_div] using hz t
    rw [abs_inv, ← one_div] at h1; linarith
  set θt := localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t
  set θt' := localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t
  set ψt := localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t
  set ψt' := localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t
  set ψs := localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1)
  set ψs' := localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' (t + 1)
  have hdiff : localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' (t + 1) =
      (1 + R i i) • (θt - θt') - α • ((ψs - ψs') - (ψt - ψt')) := by
    simp only [localAgentTheta_succ, θt, θt', ψt, ψt', ψs, ψs', α, smul_sub]; abel
  rw [hdiff]
  calc vecL1Norm ((1 + R i i) • (θt - θt') - α • ((ψs - ψs') - (ψt - ψt')))
      ≤ vecL1Norm ((1 + R i i) • (θt - θt')) + vecL1Norm (α • ((ψs - ψs') - (ψt - ψt'))) :=
        vecL1Norm_sub_le _ _
    _ = (1 - |R i i|) * vecL1Norm (θt - θt') + |α| * vecL1Norm ((ψs - ψs') - (ψt - ψt')) := by
        rw [vecL1Norm_smul, vecL1Norm_smul, h1R_eq]
    _ ≤ (1 - |R i i|) * vecL1Norm (θt - θt') +
          (C_z * P_z ^ t + 1 / |u_i|) * (vecL1Norm (ψs - ψs') + vecL1Norm (ψt - ψt')) :=
        add_le_add_right
          (mul_le_mul hinv_le (vecL1Norm_sub_le _ _) (vecL1Norm_nonneg _) (by positivity)) _

/-- Deterministic sensitivity bounds `‖ψ_t^i(D) - ψ_t^i(D')‖_1 ≤ ϱ_{t,ψ}^i` and
`‖θ_t^i(D) - θ_t^i(D')‖_1 ≤ ϱ_{t,θ}^i` for all `t : ℕ` (Eqs. (26)–(28)). -/
theorem localAgent_sensitivity_bounds {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) {lam0 nu : ℝ} (hlam0 : 0 < lam0)
    {C_z P_z u_i : ℝ} (hCz : 0 ≤ C_z) (hPz : 0 ≤ P_z) (hu_ne : u_i ≠ 0) (i : Fin m)
    (hz : ∀ t : ℕ, |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - u_i⁻¹| ≤ C_z * P_z ^ t)
    (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d)) (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (D D' : ℕ → Data) (t : ℕ) :
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t) ≤
      varrhoPsi C d_l lam0 nu i t ∧
    vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t) ≤
      varrhoTheta R C d_l lam0 nu C_z P_z u_i i t := by
  have hR := (hasSpanningTreeWeights_iff.mp hRC).2.2.1 i
  have hC := (hasSpanningTreeWeights_iff.mp hRC).2.2.2.1 i
  have h1R : 0 ≤ 1 - |R i i| := by rw [abs_of_neg hR.1]; linarith
  have h1C : 0 ≤ 1 - |C i i| := by rw [abs_of_neg hC.1]; linarith
  have hpsi : ∀ s : ℕ, vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D s -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' s) ≤
      varrhoPsi C d_l lam0 nu i s := by
    intro s; induction s with
    | zero => simp [vecL1Norm_apply]
    | succ s ih =>
      rw [varrhoPsi_succ]
      exact (localAgent_psi_step_bound hRC hGrad hlam0 i θ₀ ψ₀ qθ_in qψ_in D D' s).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left ih h1C) (2 * d_l * algoStepSize lam0 nu s))
  refine ⟨hpsi t, ?_⟩
  induction t with
  | zero => simp [vecL1Norm_apply]
  | succ t ih =>
    rw [varrhoTheta_succ]
    exact (localAgent_theta_step_bound hRC gradL lam0 nu hCz hPz hu_ne i hz θ₀ ψ₀ qθ_in qψ_in D D'
      t).trans (add_le_add (mul_le_mul_of_nonneg_left ih h1R)
        (mul_le_mul_of_nonneg_left (add_le_add (hpsi (t + 1)) (hpsi t)) (by positivity)))

/-- **Definition 4 ($\theta$-component sensitivity)**: Finite-horizon primal-iterate sensitivity
$\Delta_{t,\theta}^i = \sup_{\mathrm{Adj}(\mathcal{D}^i, \mathcal{D}'^i)}
\|\theta_t^i(\mathcal{D}^i) - \theta_t^i(\mathcal{D}'^i)\|_1$ at iteration $t$ over datasets of
length $T$. -/
def localAgentThetaSensitivity {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) : ℝ :=
  sSup ((fun p : (Fin T → Data) × (Fin T → Data) ↦
    vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t)) ''
    {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2})

/-- Defining equation for `localAgentThetaSensitivity`. -/
lemma localAgentThetaSensitivity_def {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) :
    localAgentThetaSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in dflt T t =
      sSup ((fun p : (Fin T → Data) × (Fin T → Data) ↦
        vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
            (extendDataset dflt p.1) t -
          localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
            (extendDataset dflt p.2) t)) ''
        {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2}) := by
  rfl

/-- Uniform upper bound `localAgentThetaSensitivity ... ≤ varrhoTheta ...`. -/
theorem localAgentThetaSensitivity_le {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) {lam0 nu : ℝ} (hlam0 : 0 < lam0)
    {C_z P_z u_i : ℝ} (hCz : 0 ≤ C_z) (hPz : 0 ≤ P_z) (hu_ne : u_i ≠ 0) (i : Fin m)
    (hz : ∀ s : ℕ, |((m : ℝ) * eigenvectorTracker R s i i)⁻¹ - u_i⁻¹| ≤ C_z * P_z ^ s)
    (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) :
    localAgentThetaSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in dflt T t ≤
      varrhoTheta R C d_l lam0 nu C_z P_z u_i i t := by
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hGrad
  rw [localAgentThetaSensitivity_def]
  set S : Set ℝ := (fun p : (Fin T → Data) × (Fin T → Data) ↦
    vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t)) ''
    {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2}
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨p, _, rfl⟩
    exact (localAgent_sensitivity_bounds hRC hGrad hlam0 (nu := nu) hCz hPz hu_ne i hz θ₀ ψ₀
      qθ_in qψ_in (extendDataset dflt p.1) (extendDataset dflt p.2) t).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact varrhoTheta_nonneg hRC hdl.le hlam0.le hCz hPz i t

/-- **Definition 4 ($\psi$-component sensitivity)**: Finite-horizon gradient-tracker sensitivity
$\Delta_{t,\psi}^i = \sup_{\mathrm{Adj}(\mathcal{D}^i, \mathcal{D}'^i)}
\|\psi_t^i(\mathcal{D}^i) - \psi_t^i(\mathcal{D}'^i)\|_1$ at iteration $t$ over datasets of
length $T$. -/
def localAgentPsiSensitivity {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) : ℝ :=
  sSup ((fun p : (Fin T → Data) × (Fin T → Data) ↦
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t)) ''
    {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2})

/-- Defining equation for `localAgentPsiSensitivity`. -/
lemma localAgentPsiSensitivity_def {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) :
    localAgentPsiSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in dflt T t =
      sSup ((fun p : (Fin T → Data) × (Fin T → Data) ↦
        vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
            (extendDataset dflt p.1) t -
          localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
            (extendDataset dflt p.2) t)) ''
        {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2}) := by
  rfl

/-- Uniform upper bound `localAgentPsiSensitivity ... ≤ varrhoPsi ...`. -/
theorem localAgentPsiSensitivity_le {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) {lam0 nu : ℝ} (hlam0 : 0 < lam0)
    (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) :
    localAgentPsiSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in dflt T t ≤
      varrhoPsi C d_l lam0 nu i t := by
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hGrad
  have hC := (hasSpanningTreeWeights_iff.mp hRC).2.2.2.1 i
  have h1C : 0 ≤ 1 - |C i i| := by rw [abs_of_neg hC.1]; linarith
  have hpsi : ∀ (D D' : ℕ → Data) (s : ℕ),
      vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D s -
        localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' s) ≤
        varrhoPsi C d_l lam0 nu i s := by
    intro D D' s
    induction s with
    | zero => simp [vecL1Norm_apply]
    | succ s ih =>
      rw [varrhoPsi_succ]
      exact (localAgent_psi_step_bound hRC hGrad hlam0 i θ₀ ψ₀ qθ_in qψ_in D D' s).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left ih h1C)
          (2 * d_l * algoStepSize lam0 nu s))
  rw [localAgentPsiSensitivity_def]
  set S : Set ℝ := (fun p : (Fin T → Data) × (Fin T → Data) ↦
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t)) ''
    {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2}
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨p, _, rfl⟩
    exact hpsi (extendDataset dflt p.1) (extendDataset dflt p.2) t
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact varrhoPsi_nonneg hRC hdl.le hlam0.le i t

/-- **Definition 4 ($z$-component sensitivity)**: Finite-horizon eigenvector-tracker
sensitivity $\Delta_{t,z}^i = 0$, as $z_t^i$ depends only on the fixed mixing matrix `R` and
not on the local dataset. -/
def localAgentTrackerSensitivity {m : ℕ} (Data : Type*)
    (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (T t : ℕ) : ℝ :=
  sSup ((fun _ : (Fin T → Data) × (Fin T → Data) ↦
    ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|) ''
    {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2})

/-- Defining equation for `localAgentTrackerSensitivity`. -/
lemma localAgentTrackerSensitivity_def {m : ℕ} (Data : Type*)
    (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (T t : ℕ) :
    localAgentTrackerSensitivity Data R i T t =
      sSup ((fun _ : (Fin T → Data) × (Fin T → Data) ↦
        ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|) ''
        {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2}) := by
  rfl

/-- Zero sensitivity `localAgentTrackerSensitivity ... = 0` of the eigenvector tracker. -/
theorem localAgentTrackerSensitivity_eq_zero {m : ℕ} (Data : Type*)
    (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (T t : ℕ) :
    localAgentTrackerSensitivity Data R i T t = 0 := by
  rw [localAgentTrackerSensitivity_def]
  set S : Set ℝ := (fun _ : (Fin T → Data) × (Fin T → Data) ↦
    ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|) ''
    {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2}
  have hmem : ∀ y ∈ S, y = 0 := by
    rintro y ⟨_, _, rfl⟩; simp
  by_cases hne : S.Nonempty
  · refine le_antisymm (csSup_le hne fun y hy ↦ (hmem y hy).le) ?_
    obtain ⟨y, hy⟩ := hne
    rw [← hmem y hy]
    exact le_csSup ⟨0, fun z hz ↦ (hmem z hz).le⟩ hy
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- **Definition 4 (Total finite-horizon algorithm sensitivity)**: Total $\ell_1$-sensitivity
$\Delta_t^i = \sup_{\mathrm{Adj}(\mathcal{D}^i, \mathcal{D}'^i)}
(\|\theta_t^i(\mathcal{D}^i) - \theta_t^i(\mathcal{D}'^i)\|_1 +
\|\psi_t^i(\mathcal{D}^i) - \psi_t^i(\mathcal{D}'^i)\|_1 + \|z_t^i - z_t^i\|_1)$
of agent `i`'s state at iteration `t` over finite-horizon datasets of length `T`. -/
def localAgentSensitivity {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) : ℝ :=
  sSup ((fun p : (Fin T → Data) × (Fin T → Data) ↦
    vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t) +
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t) +
    ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|) ''
    {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2})

/-- Defining equation for `localAgentSensitivity`. -/
lemma localAgentSensitivity_def {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) :
    localAgentSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in dflt T t =
      sSup ((fun p : (Fin T → Data) × (Fin T → Data) ↦
        vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
            (extendDataset dflt p.1) t -
          localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
            (extendDataset dflt p.2) t) +
        vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
            (extendDataset dflt p.1) t -
          localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
            (extendDataset dflt p.2) t) +
        ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|) ''
        {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2}) := by
  rfl

/-- Uniform upper bound on `localAgentSensitivity` in terms of `varrhoPsi` and `varrhoTheta`. -/
theorem localAgentSensitivity_le {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) {lam0 nu : ℝ} (hlam0 : 0 < lam0)
    {C_z P_z u_i : ℝ} (hCz : 0 ≤ C_z) (hPz : 0 ≤ P_z) (hu_ne : u_i ≠ 0) (i : Fin m)
    (hz : ∀ s : ℕ, |((m : ℝ) * eigenvectorTracker R s i i)⁻¹ - u_i⁻¹| ≤ C_z * P_z ^ s)
    (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) :
    localAgentSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in dflt T t ≤
      varrhoPsi C d_l lam0 nu i t + varrhoTheta R C d_l lam0 nu C_z P_z u_i i t := by
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hGrad
  rw [localAgentSensitivity_def]
  set S : Set ℝ := (fun p : (Fin T → Data) × (Fin T → Data) ↦
    vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t) +
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t) +
    ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|) ''
    {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2}
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨p, _, rfl⟩
    have hsens := localAgent_sensitivity_bounds hRC hGrad hlam0 (nu := nu) hCz hPz hu_ne i hz
      θ₀ ψ₀ qθ_in qψ_in (extendDataset dflt p.1) (extendDataset dflt p.2) t
    simp only [sub_self, abs_zero, Finset.sum_const_zero, add_zero]
    linarith [hsens.1, hsens.2]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact add_nonneg (varrhoPsi_nonneg hRC hdl.le hlam0.le i t)
      (varrhoTheta_nonneg hRC hdl.le hlam0.le hCz hPz i t)

/-- Subadditivity of `localAgentSensitivity` into its $\theta$, $\psi$, and tracker components. -/
theorem localAgentSensitivity_le_sum {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T t : ℕ) :
    localAgentSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in dflt T t ≤
      localAgentThetaSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in dflt T t +
        localAgentPsiSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in dflt T t +
        localAgentTrackerSensitivity Data R i T t := by
  rw [localAgentSensitivity_def, localAgentThetaSensitivity_def, localAgentPsiSensitivity_def,
    localAgentTrackerSensitivity_def]
  let A : Set ((Fin T → Data) × (Fin T → Data)) :=
    {p : (Fin T → Data) × (Fin T → Data) | IsAdjacentDataset p.1 p.2}
  let fθ : (Fin T → Data) × (Fin T → Data) → ℝ := fun p ↦
    vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t)
  let fψ : (Fin T → Data) × (Fin T → Data) → ℝ := fun p ↦
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.1) t -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt p.2) t)
  let fz : (Fin T → Data) × (Fin T → Data) → ℝ := fun _ ↦
    ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|
  change sSup ((fun p ↦ fθ p + fψ p + fz p) '' A) ≤
    sSup (fθ '' A) + sSup (fψ '' A) + sSup (fz '' A)
  have hfθ_nn : ∀ y ∈ fθ '' A, 0 ≤ y := by rintro _ ⟨p, _, rfl⟩; exact vecL1Norm_nonneg _
  have hfψ_nn : ∀ y ∈ fψ '' A, 0 ≤ y := by rintro _ ⟨p, _, rfl⟩; exact vecL1Norm_nonneg _
  have hfz_nn : ∀ y ∈ fz '' A, 0 ≤ y := by rintro _ ⟨p, _, rfl⟩; simp [fz]
  have hrhs_nn : 0 ≤ sSup (fθ '' A) + sSup (fψ '' A) + sSup (fz '' A) :=
    add_nonneg (add_nonneg (Real.sSup_nonneg hfθ_nn) (Real.sSup_nonneg hfψ_nn))
      (Real.sSup_nonneg hfz_nn)
  by_cases hne : ((fun p ↦ fθ p + fψ p + fz p) '' A).Nonempty
  · by_cases hbdd : BddAbove ((fun p ↦ fθ p + fψ p + fz p) '' A)
    · obtain ⟨M, hM⟩ := hbdd
      have hbddθ : BddAbove (fθ '' A) := ⟨M, by
        rintro _ ⟨p, hp, rfl⟩
        have hle := hM (Set.mem_image_of_mem (fun q ↦ fθ q + fψ q + fz q) hp)
        have hψ : 0 ≤ fψ p := vecL1Norm_nonneg _
        have hz : 0 ≤ fz p := by simp [fz]
        linarith⟩
      have hbddψ : BddAbove (fψ '' A) := ⟨M, by
        rintro _ ⟨p, hp, rfl⟩
        have hle := hM (Set.mem_image_of_mem (fun q ↦ fθ q + fψ q + fz q) hp)
        have hθ : 0 ≤ fθ p := vecL1Norm_nonneg _
        have hz : 0 ≤ fz p := by simp [fz]
        linarith⟩
      have hbddz : BddAbove (fz '' A) := ⟨0, by rintro _ ⟨p, _, rfl⟩; simp [fz]⟩
      refine csSup_le hne ?_
      rintro _ ⟨p, hp, rfl⟩
      have h1 : fθ p ≤ sSup (fθ '' A) := le_csSup hbddθ (Set.mem_image_of_mem fθ hp)
      have h2 : fψ p ≤ sSup (fψ '' A) := le_csSup hbddψ (Set.mem_image_of_mem fψ hp)
      have h3 : fz p ≤ sSup (fz '' A) := le_csSup hbddz (Set.mem_image_of_mem fz hp)
      linarith
    · rw [Real.sSup_of_not_bddAbove hbdd]; exact hrhs_nn
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hrhs_nn

end SensitivityAndFiniteLDP

end

end Papers.arxiv_2605_29845

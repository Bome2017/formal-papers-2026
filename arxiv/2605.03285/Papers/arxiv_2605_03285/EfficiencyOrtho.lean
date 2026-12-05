module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.EfficiencyScores

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Weight Moments and Pairwise Orthogonality of Efficiency Scores

Establishes the first moments of `drWeight₁` and `drWeight₂` ($\mathbb{E}[w_{ij2}] = 0$ and
$\mu_{wj1} = \mathbb{E}[w_{ij1}] = 1$) and the zero-mean and pairwise $L^2(P)$-orthogonality
identities for the Appendix S3 score components `varphiY`, `varphiT`, and `varphiA` in *Causal
Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.integral_drWeight₂_eq_zero`,
  `Papers.arxiv_2605_03285.integral_drWeight₁_add_drWeight₂_eq_one`,
  `Papers.arxiv_2605_03285.integral_drWeight₁_eq_one`: first-moment weight identities.
- `Papers.arxiv_2605_03285.integral_varphiY_mul_boolInd_eq_zero`,
  `Papers.arxiv_2605_03285.integral_varphiY_eq_zero`,
  `Papers.arxiv_2605_03285.integral_varphiA_eq_zero`,
  `Papers.arxiv_2605_03285.integral_varphiT_eq_zero`,
  `Papers.arxiv_2605_03285.integral_eifScoreS3_eq_zero`: zero-mean properties of the efficient
  influence function components.
- `Papers.arxiv_2605_03285.integral_varphiY_mul_varphiT_eq_zero`,
  `Papers.arxiv_2605_03285.integral_varphiY_mul_varphiA_eq_zero`,
  `Papers.arxiv_2605_03285.integral_varphiT_mul_varphiA_eq_zero`: pairwise $L^2(P)$-orthogonality
  of `varphiY`, `varphiT`, and `varphiA`.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 2.4 (`thm:seb`) & Appendix S3 (`main.tex:513-529, 1444-1685`): zero-mean and pairwise
  orthogonality of $\varphi_Y$, $\varphi_T$, and $\varphi_A$.
- Section 3.4 (`main.tex:725`): `integral_drWeight₁_eq_one` ($\mu_{wj1} = 1$).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

/-! ### Weight first moments and pairwise orthogonality of Appendix S3 scores -/

section WeightMomentsAndOrthogonality

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Expectation of the second weight is zero: $\mathbb{E}[w_{ij2}(\eta_0)] = 0$. -/
theorem integral_drWeight₂_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    ∫ ω, drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω) ∂P = 0 := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_meas : Measurable[sigmaXZ X Z] wS :=
    (measurable_sigmaXZ_comp_X X Z
      (((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)).mul
        measurable_const)).inv
  have hwS_sup : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] wS :=
    hwS_meas.mono le_sup_right le_rfl
  have hwS_int : Integrable wS Q :=
    Integrable.of_bound (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
      ((ε * areaProb P A j)⁻¹) (Eventually.of_forall fun ω ↦
        norm_inv_piS_mul_areaProb_le hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω)
  have hπA_meas : Measurable[sigmaXZ X Z] (fun ω ↦ πA₀ j (X ω) (Z ω)) :=
    measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j)
  have hwπ_int : Integrable (fun ω ↦ πA₀ j (X ω) (Z ω) * wS ω) Q :=
    hwS_int.bdd_mul (c := 1) (hπA_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).1],
          by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).2]⟩)
  have hwA_int : Integrable (fun ω ↦ areaInd j (A ω) * wS ω) Q :=
    hwS_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hrew : (fun ω ↦ drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω)) =
      fun ω ↦ boolInd (S ω) * (areaInd j (A ω) * wS ω - πA₀ j (X ω) (Z ω) * wS ω) := by
    ext ω; rw [drWeight₂_def]; dsimp [wS]; ring
  rw [hrew, integral_boolInd_mul_eq hS hS0, integral_sub hwA_int hwπ_int,
    integral_sampled_areaInd_mul_eq hX hZ hA hT hY₀ hY₁ hπA₀ hA4 j hwS_sup hwS_int,
    sub_self, mul_zero]

/-- Expectation of the combined weights is one: $\mathbb{E}[w_{ij1}(\eta_0) + w_{ij2}(\eta_0)] = 1$.
-/
theorem integral_drWeight₁_add_drWeight₂_eq_one
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) :
    ∫ ω, drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) +
        drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω) ∂P = 1 := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  have hrew : (fun ω ↦ drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) +
      drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω)) =
      fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) * (1 : ℝ) := by
    ext ω; rw [drWeight₁_add_drWeight₂]; ring
  rw [hrew, integral_boolInd_areaInd_div_piS_eq hX hZ hA hT hS hY₀ hY₁ hπS hε
    (fun j' x ↦ (hε_πS j' x).1.le) hA1 j (areaProb P A j) measurable_const (integrable_const 1)]
  have hmA : MeasurableSet {ω | A ω = j} := hA (measurableSet_singleton j)
  have hrew2 : (fun ω ↦ areaInd j (A ω) / areaProb P A j * (1 : ℝ)) =
      fun ω ↦ (areaProb P A j)⁻¹ * {ω' | A ω' = j}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [← areaInd_eq_indicator j A ω]; ring
  rw [hrew2, integral_const_mul, integral_indicator hmA, setIntegral_const, smul_eq_mul, mul_one,
    ← areaProb_def, inv_mul_cancel₀ hp_pos.ne']

/-- First moment of the first weight (`main.tex:725`):
$\mu_{wj1} = \mathbb{E}[w_{ij1}(\eta_0)] = 1$. -/
theorem integral_drWeight₁_eq_one
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    ∫ ω, drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) ∂P = 1 := by
  have hw1_int : Integrable (fun ω ↦ drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω)) P :=
    (memLp_two_drWeight₁ hX hZ hA hS hπS hπA₀ hov j).integrable one_le_two
  have hw2_int : Integrable (fun ω ↦ drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω))
      P := (memLp_two_drWeight₂ hX hZ hA hS hπS hπA₀ hov j).integrable one_le_two
  have hsum := integral_drWeight₁_add_drWeight₂_eq_one hX hZ hA hT hS hY₀ hY₁ hπS hπA₀ hA1 hov j
  have hw2 := integral_drWeight₂_eq_zero hX hZ hA hT hS hY₀ hY₁ hπS hπA₀ hov hA4 j
  rw [integral_add hw1_int hw2_int, hw2, add_zero] at hsum
  exact hsum

private lemma integral_sigmaXZ_mul_treated_resid_eq_zero
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    {u : Ω → ℝ} (hu_meas : Measurable[sigmaXZ X Z] u) (hu_2Q : MemLp u 2 (sampledMeasure P S)) :
    ∫ ω, u ω * (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)))
        ∂(sampledMeasure P S) = 0 := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hY₁_2Q : MemLp (Y true) 2 Q := memLp_two_sampledMeasure_of_memLp hS0 hY₁_2
  have hm₀_ce := integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    (hY₀_2.integrable one_le_two) (hY₁_2.integrable one_le_two) hπS he₀ hm₀ hA2 hov true
  have hm₀_2Q : MemLp (fun ω ↦ m₀ true (X ω) (Z ω)) 2 Q :=
    memLp_two_outcomeReg_of_memLp hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov true
  have huY_int : Integrable (fun ω ↦ u ω * Y true ω) Q := integrable_mul_of_memLp_two hu_2Q hY₁_2Q
  have hum_int : Integrable (fun ω ↦ u ω * m₀ true (X ω) (Z ω)) Q :=
    integrable_mul_of_memLp_two hu_2Q hm₀_2Q
  have hT_bd : ∀ ω, ‖boolInd (T ω)‖ ≤ 1 := fun ω ↦ norm_boolInd_le_one (T ω)
  have ha_int : Integrable (fun ω ↦ u ω * (boolInd (T ω) * realizedOutcome T Y ω)) Q := by
    have heq : (fun ω ↦ u ω * (boolInd (T ω) * realizedOutcome T Y ω)) =
        fun ω ↦ boolInd (T ω) * (u ω * Y true ω) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact huY_int.bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall hT_bd)
  have hb_int : Integrable (fun ω ↦ boolInd (T ω) * (u ω * m₀ true (X ω) (Z ω))) Q :=
    hum_int.bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable (Eventually.of_forall hT_bd)
  have hTY_int : Integrable (fun ω ↦ boolInd (T ω) * realizedOutcome T Y ω) Q := by
    have heq : (fun ω ↦ boolInd (T ω) * realizedOutcome T Y ω) =
        fun ω ↦ boolInd (T ω) * Y true ω := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact (hY₁_2Q.integrable one_le_two).bdd_mul
      (measurable_boolInd_comp hT).aestronglyMeasurable (Eventually.of_forall hT_bd)
  have hTY_ce : Q[fun ω ↦ boolInd (T ω) * realizedOutcome T Y ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω) := by
    have h1 := condExp_indicator_true_mul_realizedOutcome_ae_eq (sigmaXZ_le hX hZ) hT
      hY₀_meas hY₁_meas (hY₁_2Q.integrable one_le_two) (isSampleUnconfounded_iff.mp hA2)
    have hrew : {ω' : Ω | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (T ω) := by
      ext ω; exact (boolInd_eq_indicator T ω).symm
    rw [hrew] at h1
    filter_upwards [h1, propensityScore_ae_eq_samplePropensity he₀, hm₀_ce.2] with ω hω heω hmω
    have hω' : Q[fun ω' ↦ boolInd (T ω') * realizedOutcome T Y ω' | sigmaXZ X Z] ω =
        propensityScore T (sigmaXZ X Z) Q ω * Q[Y true | sigmaXZ X Z] ω := hω
    rw [hω', heω, hmω]
  have hpull_a := condExp_mul_of_stronglyMeasurable_left hu_meas.stronglyMeasurable ha_int hTY_int
  have hpull_b := condExp_mul_of_stronglyMeasurable_right
    (hu_meas.stronglyMeasurable.mul
      (stronglyMeasurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 true)))
    hb_int (integrable_boolInd_comp hT)
  have hsplit : (fun ω ↦ u ω * (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)))) =
      fun ω ↦ u ω * (boolInd (T ω) * realizedOutcome T Y ω) -
        boolInd (T ω) * (u ω * m₀ true (X ω) (Z ω)) := by ext ω; ring
  have ha_eq : ∫ ω, u ω * (boolInd (T ω) * realizedOutcome T Y ω) ∂Q =
      ∫ ω, u ω * (e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_a, hTY_ce] with ω hp hce
    change Q[fun ω' ↦ u ω' * (boolInd (T ω') * realizedOutcome T Y ω') | sigmaXZ X Z] ω =
      u ω * Q[fun ω' ↦ boolInd (T ω') * realizedOutcome T Y ω' | sigmaXZ X Z] ω at hp
    rw [hp, hce]
  have hb_eq : ∫ ω, boolInd (T ω) * (u ω * m₀ true (X ω) (Z ω)) ∂Q =
      ∫ ω, e₀ (X ω) (Z ω) * (u ω * m₀ true (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_b, (isSamplePropensity_iff.mp he₀).2] with ω hp hce
    change Q[fun ω' ↦ boolInd (T ω') * (u ω' * m₀ true (X ω') (Z ω')) | sigmaXZ X Z] ω =
      Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω * (u ω * m₀ true (X ω) (Z ω)) at hp
    rw [hp, hce]
  have hcomm : (fun ω ↦ e₀ (X ω) (Z ω) * (u ω * m₀ true (X ω) (Z ω))) =
      fun ω ↦ u ω * (e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω)) := by ext ω; ring
  rw [hsplit, integral_sub ha_int hb_int, ha_eq, hb_eq, hcomm, sub_self]

private lemma integral_sigmaXZ_mul_control_resid_eq_zero
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    {u : Ω → ℝ} (hu_meas : Measurable[sigmaXZ X Z] u) (hu_2Q : MemLp u 2 (sampledMeasure P S)) :
    ∫ ω, u ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)))
        ∂(sampledMeasure P S) = 0 := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hY₀_2Q : MemLp (Y false) 2 Q := memLp_two_sampledMeasure_of_memLp hS0 hY₀_2
  have hm₀_ce := integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    (hY₀_2.integrable one_le_two) (hY₁_2.integrable one_le_two) hπS he₀ hm₀ hA2 hov false
  have hm₀_2Q : MemLp (fun ω ↦ m₀ false (X ω) (Z ω)) 2 Q :=
    memLp_two_outcomeReg_of_memLp hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov false
  have huY_int : Integrable (fun ω ↦ u ω * Y false ω) Q := integrable_mul_of_memLp_two hu_2Q hY₀_2Q
  have hum_int : Integrable (fun ω ↦ u ω * m₀ false (X ω) (Z ω)) Q :=
    integrable_mul_of_memLp_two hu_2Q hm₀_2Q
  have h1T_bd : ∀ ω, ‖1 - boolInd (T ω)‖ ≤ 1 := fun ω ↦
    abs_le.mpr ⟨by linarith [boolInd_le_one (T ω)], by linarith [boolInd_nonneg (T ω)]⟩
  have ha_int : Integrable (fun ω ↦ u ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω)) Q := by
    have heq : (fun ω ↦ u ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω)) =
        fun ω ↦ (1 - boolInd (T ω)) * (u ω * Y false ω) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact huY_int.bdd_mul
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hb_int : Integrable (fun ω ↦ (1 - boolInd (T ω)) * (u ω * m₀ false (X ω) (Z ω))) Q :=
    hum_int.bdd_mul (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hTY_int : Integrable (fun ω ↦ (1 - boolInd (T ω)) * realizedOutcome T Y ω) Q := by
    have heq : (fun ω ↦ (1 - boolInd (T ω)) * realizedOutcome T Y ω) =
        fun ω ↦ (1 - boolInd (T ω)) * Y false ω := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact (hY₀_2Q.integrable one_le_two).bdd_mul
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hTY_ce : Q[fun ω ↦ (1 - boolInd (T ω)) * realizedOutcome T Y ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ (1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω) := by
    have h1 := condExp_indicator_false_mul_realizedOutcome_ae_eq (sigmaXZ_le hX hZ) hT
      hY₀_meas hY₁_meas (hY₀_2Q.integrable one_le_two) (isSampleUnconfounded_iff.mp hA2)
    have hrew : {ω' : Ω | T ω' = false}.indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ 1 - boolInd (T ω) := by
      ext ω; exact (one_sub_boolInd_eq_indicator T ω).symm
    rw [hrew] at h1
    filter_upwards [h1, propensityScore_ae_eq_samplePropensity he₀, hm₀_ce.2] with ω hω heω hmω
    have hω' : Q[fun ω' ↦ (1 - boolInd (T ω')) * realizedOutcome T Y ω' | sigmaXZ X Z] ω =
        (1 - propensityScore T (sigmaXZ X Z) Q ω) * Q[Y false | sigmaXZ X Z] ω := hω
    rw [hω', heω, hmω]
  have h1T_ce : Q[fun ω ↦ 1 - boolInd (T ω) | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ 1 - e₀ (X ω) (Z ω) := by
    filter_upwards [condExp_boolInd_eq_one_sub hT (sigmaXZ_le hX hZ),
      (isSamplePropensity_iff.mp he₀).2] with ω hsub heω
    have hsub' : Q[fun ω' ↦ 1 - boolInd (T ω') | sigmaXZ X Z] ω =
        1 - Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω := hsub
    have heω' : Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω = e₀ (X ω) (Z ω) := heω
    rw [hsub', heω']
  have hpull_a := condExp_mul_of_stronglyMeasurable_left hu_meas.stronglyMeasurable ha_int hTY_int
  have hpull_b := condExp_mul_of_stronglyMeasurable_right
    (hu_meas.stronglyMeasurable.mul
      (stronglyMeasurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 false)))
    hb_int ((integrable_const 1).sub (integrable_boolInd_comp hT))
  have hsplit : (fun ω ↦ u ω *
      ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)))) =
      fun ω ↦ u ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω) -
        (1 - boolInd (T ω)) * (u ω * m₀ false (X ω) (Z ω)) := by ext ω; ring
  have ha_eq : ∫ ω, u ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω) ∂Q =
      ∫ ω, u ω * ((1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_a, hTY_ce] with ω hp hce
    change Q[fun ω' ↦ u ω' * ((1 - boolInd (T ω')) * realizedOutcome T Y ω') | sigmaXZ X Z] ω =
      u ω * Q[fun ω' ↦ (1 - boolInd (T ω')) * realizedOutcome T Y ω' | sigmaXZ X Z] ω at hp
    rw [hp, hce]
  have hb_eq : ∫ ω, (1 - boolInd (T ω)) * (u ω * m₀ false (X ω) (Z ω)) ∂Q =
      ∫ ω, (1 - e₀ (X ω) (Z ω)) * (u ω * m₀ false (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_b, h1T_ce] with ω hp hce
    change Q[fun ω' ↦ (1 - boolInd (T ω')) * (u ω' * m₀ false (X ω') (Z ω')) | sigmaXZ X Z] ω =
      Q[fun ω' ↦ 1 - boolInd (T ω') | sigmaXZ X Z] ω * (u ω * m₀ false (X ω) (Z ω)) at hp
    rw [hp, hce]
  have hcomm : (fun ω ↦ (1 - e₀ (X ω) (Z ω)) * (u ω * m₀ false (X ω) (Z ω))) =
      fun ω ↦ u ω * ((1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω)) := by ext ω; ring
  rw [hsplit, integral_sub ha_int hb_int, ha_eq, hb_eq, hcomm, sub_self]

private lemma integral_sigmaXZ_mul_aipwResid_eq_zero
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    {g : Ω → ℝ} (hg_meas : Measurable[sigmaXZ X Z] g) (hg_2Q : MemLp g 2 (sampledMeasure P S)) :
    ∫ ω, g ω *
        (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)) / e₀ (X ω) (Z ω) -
          (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)) /
            (1 - e₀ (X ω) (Z ω))) ∂(sampledMeasure P S) = 0 := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  obtain ⟨ε, hε, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  have he₀_meas : Measurable[sigmaXZ X Z] (fun ω ↦ e₀ (X ω) (Z ω)) :=
    measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he₀).1
  let u₁ : Ω → ℝ := fun ω ↦ g ω / e₀ (X ω) (Z ω)
  let u₀ : Ω → ℝ := fun ω ↦ g ω / (1 - e₀ (X ω) (Z ω))
  have hu₁_meas : Measurable[sigmaXZ X Z] u₁ := hg_meas.div he₀_meas
  have hu₀_meas : Measurable[sigmaXZ X Z] u₀ := hg_meas.div (measurable_const.sub he₀_meas)
  have hu₁_2Q : MemLp u₁ 2 Q := by
    have heq : u₁ = fun ω ↦ (e₀ (X ω) (Z ω))⁻¹ * g ω := by
      ext ω; simp [u₁, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact memLp_bdd_mul ε⁻¹ hg_2Q (he₀_meas.mono (sigmaXZ_le hX hZ) le_rfl).inv.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hpos : 0 < e₀ (X ω) (Z ω) := hε.trans_le (hε_e₀ (X ω) (Z ω)).1.le
        rw [norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
        exact inv_anti₀ hε (hε_e₀ (X ω) (Z ω)).1.le)
  have hu₀_2Q : MemLp u₀ 2 Q := by
    have heq : u₀ = fun ω ↦ (1 - e₀ (X ω) (Z ω))⁻¹ * g ω := by
      ext ω; simp [u₀, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact memLp_bdd_mul ε⁻¹ hg_2Q
      ((measurable_const.sub he₀_meas).mono (sigmaXZ_le hX hZ) le_rfl).inv.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hpos : 0 < 1 - e₀ (X ω) (Z ω) := by linarith [(hε_e₀ (X ω) (Z ω)).2]
        rw [norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
        exact inv_anti₀ hε (by linarith [(hε_e₀ (X ω) (Z ω)).2]))
  have hY₁_2Q : MemLp (Y true) 2 Q := memLp_two_sampledMeasure_of_memLp hS0 hY₁_2
  have hY₀_2Q : MemLp (Y false) 2 Q := memLp_two_sampledMeasure_of_memLp hS0 hY₀_2
  have hm₁_2Q : MemLp (fun ω ↦ m₀ true (X ω) (Z ω)) 2 Q :=
    memLp_two_outcomeReg_of_memLp hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov true
  have hm₀_2Q : MemLp (fun ω ↦ m₀ false (X ω) (Z ω)) 2 Q :=
    memLp_two_outcomeReg_of_memLp hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov false
  have hT_bd : ∀ ω, ‖boolInd (T ω)‖ ≤ 1 := fun ω ↦ norm_boolInd_le_one (T ω)
  have h1T_bd : ∀ ω, ‖1 - boolInd (T ω)‖ ≤ 1 := fun ω ↦
    abs_le.mpr ⟨by linarith [boolInd_le_one (T ω)], by linarith [boolInd_nonneg (T ω)]⟩
  have ht1_int : Integrable (fun ω ↦ u₁ ω *
      (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)))) Q := by
    have heq : (fun ω ↦ u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)))) =
        fun ω ↦ boolInd (T ω) * (u₁ ω * (Y true ω - m₀ true (X ω) (Z ω))) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]
    exact (integrable_mul_of_memLp_two hu₁_2Q (hY₁_2Q.sub hm₁_2Q)).bdd_mul
      (measurable_boolInd_comp hT).aestronglyMeasurable (Eventually.of_forall hT_bd)
  have ht0_int : Integrable (fun ω ↦ u₀ ω *
      ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)))) Q := by
    have heq : (fun ω ↦ u₀ ω *
        ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)))) =
        fun ω ↦ (1 - boolInd (T ω)) * (u₀ ω * (Y false ω - m₀ false (X ω) (Z ω))) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]
    exact (integrable_mul_of_memLp_two hu₀_2Q (hY₀_2Q.sub hm₀_2Q)).bdd_mul
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hrew : (fun ω ↦ g ω *
      (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)) / e₀ (X ω) (Z ω) -
        (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)) /
          (1 - e₀ (X ω) (Z ω)))) =
      fun ω ↦ u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω))) -
        u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω))) := by
    ext ω; dsimp [u₁, u₀]; ring
  rw [hrew, integral_sub ht1_int ht0_int,
    integral_sigmaXZ_mul_treated_resid_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov hu₁_meas hu₁_2Q,
    integral_sigmaXZ_mul_control_resid_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov hu₀_meas hu₀_2Q, sub_zero]

/-- General orthogonality of `varphiY` against any `boolInd S * (areaInd j A * u + v)` where
`u, v` are `sigmaXZ X Z`-measurable and in $L^2(P[\cdot \mid S = 1])$. -/
theorem integral_varphiY_mul_boolInd_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    {u v : Ω → ℝ} (hu_meas : Measurable[sigmaXZ X Z] u) (hv_meas : Measurable[sigmaXZ X Z] v)
    (hu_2Q : MemLp u 2 (sampledMeasure P S)) (hv_2Q : MemLp v 2 (sampledMeasure P S)) :
    ∫ ω, varphiY πS (areaProb P A) m₀ e₀ πA₀ j (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) *
        (boolInd (S ω) * (areaInd j (A ω) * u ω + v ω)) ∂P = 0 := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  let w : Ω → ℝ := fun ω ↦ πA₀ j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j)
  have hw_meas : Measurable[sigmaXZ X Z] w :=
    (measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j)).div
      ((measurable_sigmaXZ_comp_X X Z
        ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const))).mul
        measurable_const)
  have hw_bd : ∀ ω, ‖w ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦ by
    have hpos : 0 < πS (X ω) j * areaProb P A j :=
      mul_pos (hε.trans_le (hε_πS j (X ω)).1.le) hp_pos
    have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
      mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    have hπA_bd : |πA₀ j (X ω) (Z ω)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).1],
        by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).2]⟩
    calc |πA₀ j (X ω) (Z ω)| / (πS (X ω) j * areaProb P A j)
        ≤ 1 / (πS (X ω) j * areaProb P A j) := div_le_div_of_nonneg_right hπA_bd hpos.le
      _ = (πS (X ω) j * areaProb P A j)⁻¹ := one_div _
      _ ≤ (ε * areaProb P A j)⁻¹ := inv_anti₀ (mul_pos hε hp_pos) hden_ge
  let R : Ω → ℝ := fun ω ↦
    boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)) / e₀ (X ω) (Z ω) -
      (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)) / (1 - e₀ (X ω) (Z ω))
  have hR_2Q : MemLp R 2 Q := memLp_two_aipwResid_sampled hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS he₀ hm₀ hA2 hov
  have hw_u_2Q : MemLp (fun ω ↦ w ω * u ω) 2 Q :=
    memLp_bdd_mul ((ε * areaProb P A j)⁻¹) hu_2Q
      (hw_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (Eventually.of_forall hw_bd)
  have hw_v_2Q : MemLp (fun ω ↦ w ω * v ω) 2 Q :=
    memLp_bdd_mul ((ε * areaProb P A j)⁻¹) hv_2Q
      (hw_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (Eventually.of_forall hw_bd)
  have hwuR_int : Integrable (fun ω ↦ (w ω * u ω) * R ω) Q :=
    integrable_mul_of_memLp_two hw_u_2Q hR_2Q
  have hwvR_int : Integrable (fun ω ↦ (w ω * v ω) * R ω) Q :=
    integrable_mul_of_memLp_two hw_v_2Q hR_2Q
  have hAwuR_int : Integrable (fun ω ↦ areaInd j (A ω) * ((w ω * u ω) * R ω)) Q :=
    hwuR_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hrew : (fun ω ↦ varphiY πS (areaProb P A) m₀ e₀ πA₀ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) *
        (boolInd (S ω) * (areaInd j (A ω) * u ω + v ω))) =
      fun ω ↦ boolInd (S ω) *
        (areaInd j (A ω) * ((w ω * u ω) * R ω) + (w ω * v ω) * R ω) := by
    ext ω; rw [varphiY_def]
    have hSsq : boolInd (S ω) * boolInd (S ω) = boolInd (S ω) := boolInd_mul_self (S ω)
    dsimp [w, R]
    calc boolInd (S ω) / πS (X ω) j * (πA₀ j (X ω) (Z ω) / areaProb P A j) * R ω *
          (boolInd (S ω) * (areaInd j (A ω) * u ω + v ω))
        = (boolInd (S ω) * boolInd (S ω)) * (w ω * R ω * (areaInd j (A ω) * u ω + v ω)) := by
          dsimp [w]; ring
      _ = boolInd (S ω) * (areaInd j (A ω) * ((w ω * u ω) * R ω) + (w ω * v ω) * R ω) := by
          rw [hSsq]; ring
  rw [hrew, integral_boolInd_mul_eq hS hS0, integral_add hAwuR_int hwvR_int]
  have hR_sup : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] R := by
    let hm := comap_measurable (m := (inferInstance : MeasurableSpace (ℝ × ℝ × Bool)))
      (fun ω ↦ (Y false ω, Y true ω, T ω))
    have hY₀_sup : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] (Y false) :=
      (measurable_fst.comp hm).mono le_sup_left le_rfl
    have hY₁_sup : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] (Y true) :=
      ((measurable_fst.comp measurable_snd).comp hm).mono le_sup_left le_rfl
    have hT_sup : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] T :=
      ((measurable_snd.comp measurable_snd).comp hm).mono le_sup_left le_rfl
    have hrew_YT : realizedOutcome T Y =
        fun ω ↦ if T ω ∈ ({true} : Set Bool) then Y true ω else Y false ω := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    have hYT_sup : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z]
        (realizedOutcome T Y) := by
      rw [hrew_YT]
      exact Measurable.ite (hT_sup (measurableSet_singleton true)) hY₁_sup hY₀_sup
    have hm_indT : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z]
        (fun ω ↦ boolInd (T ω)) := (Measurable.of_discrete (f := boolInd)).comp hT_sup
    have hm1_sup : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z]
        (fun ω ↦ m₀ true (X ω) (Z ω)) :=
      (measurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 true)).mono le_sup_right le_rfl
    have hm0_sup : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z]
        (fun ω ↦ m₀ false (X ω) (Z ω)) :=
      (measurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 false)).mono le_sup_right le_rfl
    have he₀_sup : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z]
        (fun ω ↦ e₀ (X ω) (Z ω)) :=
      (measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he₀).1).mono le_sup_right le_rfl
    exact ((hm_indT.mul (hYT_sup.sub hm1_sup)).div he₀_sup).sub
      (((measurable_const.sub hm_indT).mul (hYT_sup.sub hm0_sup)).div
        (measurable_const.sub he₀_sup))
  have hwuR_sup : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z]
      (fun ω ↦ (w ω * u ω) * R ω) :=
    ((hw_meas.mul hu_meas).mono le_sup_right le_rfl).mul hR_sup
  rw [integral_sampled_areaInd_mul_eq hX hZ hA hT hY₀_meas hY₁_meas hπA₀ hA4 j hwuR_sup hwuR_int]
  have hrew1 : (fun ω ↦ πA₀ j (X ω) (Z ω) * ((w ω * u ω) * R ω)) =
      fun ω ↦ (πA₀ j (X ω) (Z ω) * (w ω * u ω)) * R ω := by ext ω; ring
  have hπwu_meas : Measurable[sigmaXZ X Z] (fun ω ↦ πA₀ j (X ω) (Z ω) * (w ω * u ω)) :=
    (measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j)).mul (hw_meas.mul hu_meas)
  have hπwu_2Q : MemLp (fun ω ↦ πA₀ j (X ω) (Z ω) * (w ω * u ω)) 2 Q :=
    memLp_bdd_mul 1 hw_u_2Q
      (((isSampleAreaProb_iff.mp hπA₀).1 j).comp (hX.prodMk hZ)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).1],
          by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).2]⟩)
  rw [hrew1]
  dsimp only [R]
  have hwv_eq : (fun ω ↦ w ω * v ω *
      (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)) / e₀ (X ω) (Z ω) -
        (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)) /
          (1 - e₀ (X ω) (Z ω)))) =
      fun ω ↦ (w * v) ω *
        (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)) / e₀ (X ω) (Z ω) -
          (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)) /
            (1 - e₀ (X ω) (Z ω))) := rfl
  rw [hwv_eq,
    integral_sigmaXZ_mul_aipwResid_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov hπwu_meas hπwu_2Q,
    integral_sigmaXZ_mul_aipwResid_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov (hw_meas.mul hv_meas) hw_v_2Q, add_zero, mul_zero]

/-- Zero mean of $\varphi_Y$. -/
theorem integral_varphiY_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    ∫ ω, varphiY πS (areaProb P A) m₀ e₀ πA₀ j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) ∂P = 0 := by
  have h := integral_varphiY_mul_boolInd_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov hA4 j (u := 0) (v := fun _ ↦ (1 : ℝ))
    measurable_const measurable_const (memLp_const 0) (memLp_const 1)
  refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)) |>.symm
  have hSsq : boolInd (S ω) * boolInd (S ω) = boolInd (S ω) := boolInd_mul_self (S ω)
  calc varphiY πS (areaProb P A) m₀ e₀ πA₀ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) *
        (boolInd (S ω) * (areaInd j (A ω) * (0 : Ω → ℝ) ω + 1))
      = (boolInd (S ω) * boolInd (S ω)) / πS (X ω) j *
          (πA₀ j (X ω) (Z ω) / areaProb P A j) *
          (boolInd (T ω) * (realizedOutcome T Y ω - m₀ true (X ω) (Z ω)) /
            e₀ (X ω) (Z ω) -
           (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m₀ false (X ω) (Z ω)) /
            (1 - e₀ (X ω) (Z ω))) := by
        rw [varphiY_def]; simp only [Pi.zero_apply]; ring
    _ = varphiY πS (areaProb P A) m₀ e₀ πA₀ j
          (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) := by
        rw [varphiY_def, hSsq]

private lemma measurable_and_memLp_two_scaledDiff_sampled
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) (j : 𝒜) :
    Measurable[sigmaXZ X Z]
        (fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹ *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ)) ∧
      MemLp (fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹ *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ)) 2 (sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_2Q : ∀ t, MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 Q := fun t ↦
    memLp_two_outcomeReg_of_memLp hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov t
  have hwS_meas : Measurable[sigmaXZ X Z] (fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹) :=
    (measurable_sigmaXZ_comp_X X Z
      (((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)).mul
        measurable_const)).inv
  have hdiff_meas : Measurable[sigmaXZ X Z]
      (fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) :=
    ((measurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 true)).sub
      (measurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 false))).sub measurable_const
  refine ⟨hwS_meas.mul hdiff_meas, ?_⟩
  exact memLp_bdd_mul ((ε * areaProb P A j)⁻¹)
    (((hm₀_2Q true).sub (hm₀_2Q false)).sub (memLp_const τ))
    (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_inv_piS_mul_areaProb_le hε j (fun x ↦ (hε_πS j x).1.le)
      hp_pos ω)

omit [MeasurableSpace 𝒜] in
private lemma memLp_two_piA_mul_sampled
    {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z)
    (hπA₀ : IsSampleAreaProb P X Z A S πA₀) (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    {g : Ω → ℝ} (hg_2Q : MemLp g 2 (sampledMeasure P S)) :
    MemLp (fun ω ↦ πA₀ j (X ω) (Z ω) * g ω) 2 (sampledMeasure P S) := by
  obtain ⟨ε, hε, _, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  refine memLp_bdd_mul 1 hg_2Q
    ((measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j)).mono
      (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).1],
    by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).2]⟩

/-- Zero mean of $\varphi_A$. -/
theorem integral_varphiA_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ)
    (τ : ℝ) (j : 𝒜) :
    ∫ ω, varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω) ∂P = 0 := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  let g : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹ *
    (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ)
  obtain ⟨hg_meas, hg_2Q⟩ := measurable_and_memLp_two_scaledDiff_sampled hX hZ hA hT hS
    hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA2 hov τ j
  have hg_int : Integrable g Q := hg_2Q.integrable one_le_two
  have hg_sup : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] g :=
    hg_meas.mono le_sup_right le_rfl
  have hgA_int : Integrable (fun ω ↦ g ω * areaInd j (A ω)) Q := by
    have heq : (fun ω ↦ g ω * areaInd j (A ω)) = fun ω ↦ areaInd j (A ω) * g ω := by ext ω; ring
    rw [heq]; exact hg_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hgπ_int : Integrable (fun ω ↦ g ω * πA₀ j (X ω) (Z ω)) Q := by
    have heq : (fun ω ↦ g ω * πA₀ j (X ω) (Z ω)) = fun ω ↦ πA₀ j (X ω) (Z ω) * g ω := by
      ext ω; ring
    rw [heq]; exact (memLp_two_piA_mul_sampled hX hZ hπA₀ hov j hg_2Q).integrable one_le_two
  have hrew : (fun ω ↦ varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω)) =
      fun ω ↦ boolInd (S ω) * (g ω * areaInd j (A ω) - g ω * πA₀ j (X ω) (Z ω)) := by
    ext ω; rw [varphiA_def, drWeight₂_def]; dsimp [g]; ring
  rw [hrew, integral_boolInd_mul_eq hS hS0, integral_sub hgA_int hgπ_int]
  have hcomm1 : ∫ ω, g ω * areaInd j (A ω) ∂Q = ∫ ω, areaInd j (A ω) * g ω ∂Q :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hcomm2 : ∫ ω, πA₀ j (X ω) (Z ω) * g ω ∂Q = ∫ ω, g ω * πA₀ j (X ω) (Z ω) ∂Q :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [hcomm1, integral_sampled_areaInd_mul_eq hX hZ hA hT hY₀_meas hY₁_meas hπA₀ hA4 j
    hg_sup hg_int, hcomm2, sub_self, mul_zero]

/-- Zero mean of $\varphi_T$ when $\tau = \tau_j = \text{areaATE } P\, A\, Y\, j$. -/
theorem integral_varphiT_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    ∫ ω, varphiT πS (areaProb P A) m₀ πA₀ (areaATE P A Y j) j (X ω) (Z ω) (S ω) ∂P = 0 := by
  have hT_int := (memLp_two_varphiT hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov (areaATE P A Y j) j).integrable one_le_two
  have hA_int := (memLp_two_varphiA hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov (areaATE P A Y j) j).integrable one_le_two
  have hTA_int : Integrable (fun ω ↦
      varphiT πS (areaProb P A) m₀ πA₀ (areaATE P A Y j) j (X ω) (Z ω) (S ω) +
        varphiA πS (areaProb P A) m₀ πA₀ (areaATE P A Y j) j (X ω) (Z ω) (A ω) (S ω)) P :=
    hT_int.add hA_int
  have hw1_int := (memLp_two_drWeight₁ hX hZ hA hS hπS hπA₀ hov j).integrable one_le_two
  have hw2_int := (memLp_two_drWeight₂ hX hZ hA hS hπS hπA₀ hov j).integrable one_le_two
  have hw_sum_int : Integrable (fun ω ↦ areaATE P A Y j *
      (drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) +
        drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω))) P :=
    (hw1_int.add hw2_int).const_mul (areaATE P A Y j)
  have hred := drScore_outcome_reduction_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    (hY₀_2.integrable one_le_two) (hY₁_2.integrable one_le_two)
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j
  have hrew : (fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) =
      fun ω ↦ (varphiT πS (areaProb P A) m₀ πA₀ (areaATE P A Y j) j (X ω) (Z ω) (S ω) +
          varphiA πS (areaProb P A) m₀ πA₀ (areaATE P A Y j) j (X ω) (Z ω) (A ω) (S ω)) +
        areaATE P A Y j *
          (drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) +
            drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω)) := by
    ext ω; rw [varphiT_add_varphiA_eq, drWeight₁_add_drWeight₂]; ring
  rw [hrew, integral_add hTA_int hw_sum_int, integral_add hT_int hA_int,
    integral_const_mul,
    integral_drWeight₁_add_drWeight₂_eq_one hX hZ hA hT hS hY₀_meas hY₁_meas hπS hπA₀ hA1 hov j,
    integral_varphiA_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀
      hA2 hov hA4 (areaATE P A Y j) j,
    add_zero, mul_one] at hred
  linarith

/-- Zero mean of the efficient influence score $\varphi_{\mathrm{S3}}$. -/
theorem integral_eifScoreS3_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    ∫ ω, eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P = 0 := by
  have hY_int := (memLp_two_varphiY hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov j).integrable one_le_two
  have hT_int := (memLp_two_varphiT hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov (areaATE P A Y j) j).integrable one_le_two
  have hA_int := (memLp_two_varphiA hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov (areaATE P A Y j) j).integrable one_le_two
  have hYT_int : Integrable (fun ω ↦
      varphiY πS (areaProb P A) m₀ e₀ πA₀ j (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) +
        varphiT πS (areaProb P A) m₀ πA₀ (areaATE P A Y j) j (X ω) (Z ω) (S ω)) P :=
    hY_int.add hT_int
  simp only [eifScoreS3_def]
  rw [integral_add hYT_int hA_int, integral_add hY_int hT_int,
    integral_varphiY_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀
      hA2 hov hA4 j,
    integral_varphiT_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀
      hA1 hA2 hov hA4 j,
    integral_varphiA_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀
      hA2 hov hA4 (areaATE P A Y j) j]
  norm_num

/-- Pairwise $L^2(P)$-orthogonality $\mathbb{E}[\varphi_Y \varphi_T] = 0$. -/
theorem integral_varphiY_mul_varphiT_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ)
    (τ : ℝ) (j : 𝒜) :
    ∫ ω, varphiY πS (areaProb P A) m₀ e₀ πA₀ j (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) *
        varphiT πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (S ω) ∂P = 0 := by
  let g : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹ *
    (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ)
  obtain ⟨hg_meas, hg_2Q⟩ := measurable_and_memLp_two_scaledDiff_sampled hX hZ hA hT hS
    hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA2 hov τ j
  let v : Ω → ℝ := fun ω ↦ πA₀ j (X ω) (Z ω) * g ω
  have hv_meas : Measurable[sigmaXZ X Z] v :=
    (measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j)).mul hg_meas
  have hv_2Q : MemLp v 2 (sampledMeasure P S) :=
    memLp_two_piA_mul_sampled hX hZ hπA₀ hov j hg_2Q
  have h := integral_varphiY_mul_boolInd_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov hA4 j (u := 0) (v := v) measurable_const hv_meas (memLp_const 0) hv_2Q
  refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)) |>.symm
  rw [varphiT_def, drWeight₁_def]; dsimp [v, g]; ring

/-- Pairwise $L^2(P)$-orthogonality $\mathbb{E}[\varphi_Y \varphi_A] = 0$. -/
theorem integral_varphiY_mul_varphiA_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ)
    (τ : ℝ) (j : 𝒜) :
    ∫ ω, varphiY πS (areaProb P A) m₀ e₀ πA₀ j (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω) *
        varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω) ∂P = 0 := by
  let u : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹ *
    (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ)
  let v : Ω → ℝ := fun ω ↦ -(πA₀ j (X ω) (Z ω) * u ω)
  obtain ⟨hu_meas, hu_2Q⟩ := measurable_and_memLp_two_scaledDiff_sampled hX hZ hA hT hS
    hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA2 hov τ j
  have hv_meas : Measurable[sigmaXZ X Z] v :=
    ((measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j)).mul hu_meas).neg
  have hv_2Q : MemLp v 2 (sampledMeasure P S) :=
    (memLp_two_piA_mul_sampled hX hZ hπA₀ hov j hu_2Q).neg
  have h := integral_varphiY_mul_boolInd_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov hA4 j hu_meas hv_meas hu_2Q hv_2Q
  refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)) |>.symm
  rw [varphiA_def, drWeight₂_def]; dsimp [v, u]; ring

/-- Pairwise $L^2(P)$-orthogonality $\mathbb{E}[\varphi_T \varphi_A] = 0$. -/
theorem integral_varphiT_mul_varphiA_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ)
    (τ : ℝ) (j : 𝒜) :
    ∫ ω, varphiT πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (S ω) *
        varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω) ∂P = 0 := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_2Q : ∀ t, MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 Q := fun t ↦
    memLp_two_outcomeReg_of_memLp hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov t
  have hdiff_sq_int : Integrable
      (fun ω ↦ (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2) Q :=
    (((hm₀_2Q true).sub (hm₀_2Q false)).sub (memLp_const τ)).integrable_sq
  let w : Ω → ℝ := fun ω ↦ πA₀ j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j) ^ 2
  have hw_meas : Measurable[sigmaXZ X Z] w :=
    (measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j)).div
      (((measurable_sigmaXZ_comp_X X Z
        ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const))).mul
        measurable_const).pow_const 2)
  have hw_bd : ∀ ω, ‖w ω‖ ≤ (ε * areaProb P A j)⁻¹ ^ 2 := fun ω ↦ by
    have hpos : 0 < πS (X ω) j * areaProb P A j :=
      mul_pos (hε.trans_le (hε_πS j (X ω)).1.le) hp_pos
    have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
      mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hpos)]
    have hπA_bd : |πA₀ j (X ω) (Z ω)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).1],
        by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).2]⟩
    calc |πA₀ j (X ω) (Z ω)| / (πS (X ω) j * areaProb P A j) ^ 2
        ≤ 1 / (πS (X ω) j * areaProb P A j) ^ 2 :=
          div_le_div_of_nonneg_right hπA_bd (sq_nonneg _)
      _ = ((πS (X ω) j * areaProb P A j)⁻¹) ^ 2 := by rw [one_div, inv_pow]
      _ ≤ ((ε * areaProb P A j)⁻¹) ^ 2 := by gcongr
  let g : Ω → ℝ := fun ω ↦ w ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2
  have hg_meas : Measurable[sigmaXZ X Z] g :=
    hw_meas.mul
      ((((measurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 true)).sub
        (measurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 false))).sub
        measurable_const).pow_const 2)
  have hg_int : Integrable g Q :=
    hdiff_sq_int.bdd_mul (hw_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
      (Eventually.of_forall hw_bd)
  have hg_sup : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω)) inferInstance ⊔ sigmaXZ X Z] g :=
    hg_meas.mono le_sup_right le_rfl
  have hgA_int : Integrable (fun ω ↦ areaInd j (A ω) * g ω) Q :=
    hg_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hgπ_int : Integrable (fun ω ↦ πA₀ j (X ω) (Z ω) * g ω) Q := by
    refine hg_int.bdd_mul (c := 1)
      ((measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j)).mono
        (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).1],
      by linarith [hε, (hε_πA₀ j (X ω) (Z ω)).2]⟩
  have hrew : (fun ω ↦ varphiT πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (S ω) *
        varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω)) =
      fun ω ↦ boolInd (S ω) * (areaInd j (A ω) * g ω - πA₀ j (X ω) (Z ω) * g ω) := by
    ext ω; rw [varphiT_def, varphiA_def, drWeight₁_def, drWeight₂_def]
    have hSsq : boolInd (S ω) * boolInd (S ω) = boolInd (S ω) := boolInd_mul_self (S ω)
    dsimp [g, w]
    calc boolInd (S ω) / areaProb P A j * (πA₀ j (X ω) (Z ω) / πS (X ω) j) *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) *
          (boolInd (S ω) / areaProb P A j *
            ((areaInd j (A ω) - πA₀ j (X ω) (Z ω)) / πS (X ω) j) *
            (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ))
        = (boolInd (S ω) * boolInd (S ω)) *
            ((areaInd j (A ω) - πA₀ j (X ω) (Z ω)) *
              (πA₀ j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j) ^ 2 *
                (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2)) := by ring
      _ = boolInd (S ω) * (areaInd j (A ω) *
            (πA₀ j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j) ^ 2 *
              (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2) -
            πA₀ j (X ω) (Z ω) *
            (πA₀ j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j) ^ 2 *
              (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2)) := by
          rw [hSsq]; ring
  rw [hrew, integral_boolInd_mul_eq hS hS0, integral_sub hgA_int hgπ_int,
    integral_sampled_areaInd_mul_eq hX hZ hA hT hY₀_meas hY₁_meas hπA₀ hA4 j hg_sup hg_int,
    sub_self, mul_zero]

end WeightMomentsAndOrthogonality

end

end Papers.arxiv_2605_03285

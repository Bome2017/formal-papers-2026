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

public import Papers.arxiv_2605_03285.Identification
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Doubly Robust Identification and Bilinear Bias Expansion

Formalizes Section 2.4 (`thm:dr`, `eqn:if`) and Appendix S2 of *Causal Small Area Estimation
with Survey-only Covariates* (`arXiv:2605.03285`):

- $L^2$ regularity helpers for `sampledMeasure P S` and outcome regressions
  (`memLp_two_sampledMeasure_of_memLp`, `memLp_two_outcomeReg_of_memLp`).
- Integrability of the doubly robust score `drScore` under overlap and bounded area weights
  (`integrable_drScore`) or $L^2$ regularity (`integrable_drScore_of_memLp`).
- Exact bilinear nuisance-bias representation of $\mathbb{E}[\phi_{ij}(W, \widetilde{\eta})] -
  \tau_j$ (`drScore_expectation_sub_areaATE_eq`) and its $L^2$ Cauchy–Schwarz product-rate bound
  (`abs_drScore_expectation_sub_areaATE_le`).
- Doubly robust identification (Theorem 1, `thm:dr`): `drScore_expectation_eq_of_outcome`,
  `drScore_outcome_reduction_eq`, `drScore_expectation_eq_of_propensity_area`, and
  `dr_identification`.

## Main declarations

- `Papers.arxiv_2605_03285.memLp_two_sampledMeasure_of_memLp`,
  `Papers.arxiv_2605_03285.memLp_two_outcomeReg_of_memLp`: $L^2$ survey-conditioning lemmas.
- `Papers.arxiv_2605_03285.integrable_drScore`,
  `Papers.arxiv_2605_03285.integrable_drScore_of_memLp`: integrability of `drScore`.
- `Papers.arxiv_2605_03285.drScore_expectation_sub_areaATE_eq`,
  `Papers.arxiv_2605_03285.abs_drScore_expectation_sub_areaATE_le`: exact bilinear bias identity
  and $L^2$ product bound.
- `Papers.arxiv_2605_03285.drScore_expectation_eq_of_outcome`,
  `Papers.arxiv_2605_03285.drScore_outcome_reduction_eq`,
  `Papers.arxiv_2605_03285.drScore_expectation_eq_of_propensity_area`,
  `Papers.arxiv_2605_03285.dr_identification`: Theorem 1 (`thm:dr`) and outcome-only reduction.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 2.4, Theorem 1 & Appendix S2: `drScore_expectation_sub_areaATE_eq`,
  `drScore_expectation_eq_of_outcome`, `drScore_outcome_reduction_eq`,
  `drScore_expectation_eq_of_propensity_area`, `dr_identification`.

## Formalization Notes

None in this module.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

/-! ### $L^2$ helpers, integrability, and exact bilinear remainder of `drScore` -/

section DoublyRobustCore

variable {Ω 𝒳 𝒵 𝒜 : Type*}

private lemma norm_inv_piS_mul_areaProb_le [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜} {πS : 𝒳 → 𝒜 → ℝ}
    {ε : ℝ} (hε : 0 < ε) (j : 𝒜) (hε_πS : ∀ x, ε ≤ πS x j) (hp_pos : 0 < areaProb P A j)
    (ω : Ω) :
    ‖(πS (X ω) j * areaProb P A j)⁻¹‖ ≤ (ε * areaProb P A j)⁻¹ := by
  have hpos : 0 < πS (X ω) j * areaProb P A j := mul_pos (hε.trans_le (hε_πS (X ω))) hp_pos
  have hden_ge : ε * areaProb P A j ≤ |πS (X ω) j * areaProb P A j| := by
    rw [abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hε_πS (X ω)) hp_pos.le
  rw [norm_inv, Real.norm_eq_abs]
  exact inv_anti₀ (mul_pos hε hp_pos) hden_ge

private lemma norm_one_sub_boolInd_le_one (b : Bool) : ‖1 - boolInd b‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [boolInd_nonneg b, boolInd_le_one b]

private lemma norm_e₀_le_one {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (x : 𝒳) (z : 𝒵) : ‖e₀ x z‖ ≤ 1 := by
  obtain ⟨_, _, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hε_e₀ x z).1], by linarith [(hε_e₀ x z).2]⟩

private lemma norm_one_sub_e₀_le_one {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (x : 𝒳) (z : 𝒵) : ‖1 - e₀ x z‖ ≤ 1 := by
  obtain ⟨_, _, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hε_e₀ x z).2], by linarith [(hε_e₀ x z).1]⟩

private lemma norm_piA₀_le_one {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) (x : 𝒳) (z : 𝒵) :
    ‖πA₀ j x z‖ ≤ 1 := by
  obtain ⟨_, _, _, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hε_πA₀ j x z).1], by linarith [(hε_πA₀ j x z).2]⟩

section CoreWithMeas

variable [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

private lemma integrable_mul_of_memLp_two {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun ω ↦ f ω * g ω) μ := by
  have hint := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine hint.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω
  simp [hfω, hgω, mul_comm]

/-- If `f` is in $L^2(P)$ and $P(S = 1) \neq 0$, then `f` is in $L^2(P[\cdot \mid S = 1])$. -/
theorem memLp_two_sampledMeasure_of_memLp {P : Measure Ω}
    {S : Ω → Bool} (hS0 : P {ω | S ω = true} ≠ 0) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    MemLp f 2 (sampledMeasure P S) := by
  rw [sampledMeasure_def, ProbabilityTheory.cond]
  exact (hf.restrict _).smul_measure (ENNReal.inv_ne_top.mpr hS0)

/-- Under overlap `(A3)` and $L^2(P)$ potential outcomes, the true outcome regressions
$m_t(X, Z)$ belong to $L^2(P[\cdot \mid S = 1])$. -/
theorem memLp_two_outcomeReg_of_memLp
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (t : Bool) : MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 (sampledMeasure P S) := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hY₀_int : Integrable (Y false) P := hY₀_2.integrable one_le_two
  have hY₁_int : Integrable (Y true) P := hY₁_2.integrable one_le_two
  have hce := (integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS he₀ hm₀ hA2 hov t).2
  have hYt_2Q : MemLp (Y t) 2 (sampledMeasure P S) := by
    cases t
    · exact memLp_two_sampledMeasure_of_memLp hS0 hY₀_2
    · exact memLp_two_sampledMeasure_of_memLp hS0 hY₁_2
  exact (hYt_2Q.condExp (m := sigmaXZ X Z) one_le_two).ae_eq hce

private theorem integrable_drScore_of_prod
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (he_meas : Measurable (Function.uncurry e))
    {δ : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S))
    (hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω))
      (sampledMeasure P S))
    (hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) (sampledMeasure P S)) :
    Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_meas : Measurable wS := by
    have hπ_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    exact ((hπ_j.comp hX).mul measurable_const).inv
  have hwS_bd : ∀ ω, ‖wS ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦
    norm_inv_piS_mul_areaProb_le hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω
  have hm_sub_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) *
      (Y t ω - m t (X ω) (Z ω))) Q := fun t ↦ by
    have heq : (fun ω ↦ πA j (X ω) (Z ω) * (Y t ω - m t (X ω) (Z ω))) =
        fun ω ↦ πA j (X ω) (Z ω) * Y t ω - πA j (X ω) (Z ω) * m t (X ω) (Z ω) := by
      ext ω; ring
    rw [heq]; exact (hπAY_int t).sub (hπAm_int t)
  have he_m : Measurable (fun ω ↦ e (X ω) (Z ω)) := he_meas.comp (hX.prodMk hZ)
  have ht1_int : Integrable (fun ω ↦ πA j (X ω) (Z ω) *
      (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)) / e (X ω) (Z ω))) Q := by
    have hrew : (fun ω ↦ πA j (X ω) (Z ω) *
        (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)) / e (X ω) (Z ω))) =
        fun ω ↦ (boolInd (T ω) * (e (X ω) (Z ω))⁻¹) *
          (πA j (X ω) (Z ω) * (Y true ω - m true (X ω) (Z ω))) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω, div_eq_mul_inv]; ring
    rw [hrew]
    refine (hm_sub_int true).bdd_mul (c := δ⁻¹)
      ((measurable_boolInd_comp hT).mul he_m.inv).aestronglyMeasurable ?_
    filter_upwards [he_ov] with ω hω
    have hpos : 0 < e (X ω) (Z ω) := hδ.trans_le hω.1
    rw [norm_mul, Real.norm_eq_abs (e (X ω) (Z ω))⁻¹, abs_inv, abs_of_pos hpos]
    calc ‖boolInd (T ω)‖ * (e (X ω) (Z ω))⁻¹
        ≤ 1 * (e (X ω) (Z ω))⁻¹ :=
          mul_le_mul_of_nonneg_right (norm_boolInd_le_one (T ω)) (inv_nonneg.mpr hpos.le)
      _ = (e (X ω) (Z ω))⁻¹ := one_mul _
      _ ≤ δ⁻¹ := inv_anti₀ hδ hω.1
  have ht0_int : Integrable (fun ω ↦ πA j (X ω) (Z ω) *
      ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)) /
        (1 - e (X ω) (Z ω)))) Q := by
    have hrew : (fun ω ↦ πA j (X ω) (Z ω) *
        ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)) /
          (1 - e (X ω) (Z ω)))) =
        fun ω ↦ ((1 - boolInd (T ω)) * (1 - e (X ω) (Z ω))⁻¹) *
          (πA j (X ω) (Z ω) * (Y false ω - m false (X ω) (Z ω))) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω, div_eq_mul_inv]; ring
    rw [hrew]
    refine (hm_sub_int false).bdd_mul (c := δ⁻¹)
      ((measurable_const.sub (measurable_boolInd_comp hT)).mul
        (measurable_const.sub he_m).inv).aestronglyMeasurable ?_
    filter_upwards [he_ov] with ω hω
    have hpos : 0 < 1 - e (X ω) (Z ω) := by linarith [hω.2]
    have hge : δ ≤ 1 - e (X ω) (Z ω) := by linarith [hω.2]
    rw [norm_mul, Real.norm_eq_abs (1 - e (X ω) (Z ω))⁻¹, abs_inv, abs_of_pos hpos]
    calc ‖1 - boolInd (T ω)‖ * (1 - e (X ω) (Z ω))⁻¹
        ≤ 1 * (1 - e (X ω) (Z ω))⁻¹ :=
          mul_le_mul_of_nonneg_right (norm_one_sub_boolInd_le_one (T ω)) (inv_nonneg.mpr hpos.le)
      _ = (1 - e (X ω) (Z ω))⁻¹ := one_mul _
      _ ≤ δ⁻¹ := inv_anti₀ hδ hge
  have htermA_int : Integrable (fun ω ↦ areaInd j (A ω) *
      (m true (X ω) (Z ω) - m false (X ω) (Z ω))) Q :=
    ((hm_int true).sub (hm_int false)).bdd_mul
      (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hinner_int : Integrable (fun ω ↦ wS ω *
      (πA j (X ω) (Z ω) * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)) /
        e (X ω) (Z ω) - (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)) /
        (1 - e (X ω) (Z ω))) +
        areaInd j (A ω) * (m true (X ω) (Z ω) - m false (X ω) (Z ω)))) Q := by
    have hpart1 : (fun ω ↦ πA j (X ω) (Z ω) *
        (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)) / e (X ω) (Z ω) -
          (1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)) /
          (1 - e (X ω) (Z ω)))) =
        fun ω ↦ πA j (X ω) (Z ω) * (boolInd (T ω) *
          (realizedOutcome T Y ω - m true (X ω) (Z ω)) / e (X ω) (Z ω)) -
          πA j (X ω) (Z ω) * ((1 - boolInd (T ω)) *
          (realizedOutcome T Y ω - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))) := by
      ext ω; ring
    have hsum := ((ht1_int.sub ht0_int).congr
      (Eventually.of_forall fun ω ↦ congrFun hpart1.symm ω)).add htermA_int
    exact hsum.bdd_mul hwS_meas.aestronglyMeasurable (Eventually.of_forall hwS_bd)
  have hind_P := integrable_indicator_of_integrable_cond (hS (measurableSet_singleton true)) hS0
    (by dsimp only [Q] at hinner_int; rwa [sampledMeasure_def] at hinner_int)
  refine hind_P.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [drScore_eq_simplified]
  by_cases hSω : S ω = true
  · rw [Set.indicator_of_mem (show ω ∈ S ⁻¹' {true} from hSω), hSω, boolInd_true]
    dsimp [wS]; ring
  · simp [hSω]

/-- Integrability of `drScore` under `(A3)` overlap, working propensity overlap
`e ∈ [δ, 1 - δ]` a.e. under `sampledMeasure P S`, a.e. bounded `πA`, and `sampledMeasure P S`-
integrable outcome regressions `m`. -/
theorem integrable_drScore
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {δ C : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C)
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S)) :
    Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P := by
  let Q := sampledMeasure P S
  have hπA_aesm : AEStronglyMeasurable (fun ω ↦ πA j (X ω) (Z ω)) Q :=
    (hπA_meas.comp (hX.prodMk hZ)).aestronglyMeasurable
  have hπA_bd' : ∀ᵐ ω ∂Q, ‖πA j (X ω) (Z ω)‖ ≤ C := by
    filter_upwards [hπA_bd] with ω hω; simpa [Real.norm_eq_abs] using hω
  have hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω)) Q := fun t ↦
    (hm_int t).bdd_mul (c := C) hπA_aesm hπA_bd'
  have hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) Q := fun t ↦ by
    have hYt_Q : Integrable (Y t) Q := by
      dsimp only [Q]; rw [sampledMeasure_def]
      cases t
      · exact integrable_cond_of_integrable hY₀_int
      · exact integrable_cond_of_integrable hY₁_int
    exact hYt_Q.bdd_mul (c := C) hπA_aesm hπA_bd'
  exact integrable_drScore_of_prod hX hZ hA hT hS hπS hπA₀ hov j
    he_meas hδ he_ov hm_int hπAm_int hπAY_int

/-- Integrability of `drScore` under $L^2$ working nuisance functions `m`, `πA` and $L^2$
outcomes `Y(0), Y(1)`. -/
theorem integrable_drScore_of_memLp
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (he_meas : Measurable (Function.uncurry e))
    {δ : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hm_2 : ∀ t, MemLp (fun ω ↦ m t (X ω) (Z ω)) 2 (sampledMeasure P S))
    (hπA_2 : MemLp (fun ω ↦ πA j (X ω) (Z ω)) 2 (sampledMeasure P S)) :
    Integrable (fun ω ↦ drScore πS (areaProb P A) m e πA j
      (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) P := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω))
      (sampledMeasure P S) := fun t ↦ integrable_mul_of_memLp_two hπA_2 (hm_2 t)
  have hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) (sampledMeasure P S) :=
    fun t ↦ by
      cases t
      · exact integrable_mul_of_memLp_two hπA_2 (memLp_two_sampledMeasure_of_memLp hS0 hY₀_2)
      · exact integrable_mul_of_memLp_two hπA_2 (memLp_two_sampledMeasure_of_memLp hS0 hY₁_2)
  exact integrable_drScore_of_prod hX hZ hA hT hS hπS hπA₀ hov j he_meas hδ he_ov
    (fun t ↦ (hm_2 t).integrable one_le_two) hπAm_int hπAY_int

omit [MeasurableSpace 𝒜] in
private lemma dr_condExp_treated_eq
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {u₁ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hT : Measurable T)
    (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₁_Q : Integrable (Y true) (sampledMeasure P S))
    (hS0 : P {ω | S ω = true} ≠ 0) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀_ce : (sampledMeasure P S)[Y true | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
      fun ω ↦ m₀ true (X ω) (Z ω))
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hm_meas : Measurable (Function.uncurry (m true)))
    (hu₁_sm : StronglyMeasurable[sigmaXZ X Z] u₁)
    (hu₁Y_int : Integrable (fun ω ↦ u₁ ω * Y true ω) (sampledMeasure P S))
    (hu₁m_int : Integrable (fun ω ↦ u₁ ω * m true (X ω) (Z ω)) (sampledMeasure P S))
    (hu₁m₀_int : Integrable (fun ω ↦ u₁ ω * m₀ true (X ω) (Z ω)) (sampledMeasure P S)) :
    ∫ ω, u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)))
        ∂(sampledMeasure P S) =
      ∫ ω, u₁ ω * e₀ (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω))
        ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hT_bd : ∀ ω, ‖boolInd (T ω)‖ ≤ 1 := fun ω ↦ norm_boolInd_le_one (T ω)
  have hsplit : (fun ω ↦ u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)))) =
      fun ω ↦ u₁ ω * (boolInd (T ω) * realizedOutcome T Y ω) -
        boolInd (T ω) * (u₁ ω * m true (X ω) (Z ω)) := by
    ext ω; ring
  have ha_int : Integrable (fun ω ↦ u₁ ω * (boolInd (T ω) * realizedOutcome T Y ω)) Q := by
    have heq : (fun ω ↦ u₁ ω * (boolInd (T ω) * realizedOutcome T Y ω)) =
        fun ω ↦ boolInd (T ω) * (u₁ ω * Y true ω) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact hu₁Y_int.bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall hT_bd)
  have hb_int : Integrable (fun ω ↦ boolInd (T ω) * (u₁ ω * m true (X ω) (Z ω))) Q :=
    hu₁m_int.bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall hT_bd)
  have hTY_int : Integrable (fun ω ↦ boolInd (T ω) * realizedOutcome T Y ω) Q := by
    have heq : (fun ω ↦ boolInd (T ω) * realizedOutcome T Y ω) =
        fun ω ↦ boolInd (T ω) * Y true ω := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact hY₁_Q.bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall hT_bd)
  have hT_int : Integrable (fun ω ↦ boolInd (T ω)) Q := integrable_boolInd_comp (mΩ := mΩ) hT
  have hTY_ce : Q[fun ω ↦ boolInd (T ω) * realizedOutcome T Y ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω) := by
    have h1 := condExp_indicator_true_mul_realizedOutcome_ae_eq (sigmaXZ_le hX hZ) hT
      hY₀_meas hY₁_meas hY₁_Q (isSampleUnconfounded_iff.mp hA2)
    have hrew : {ω' : Ω | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (T ω) := by
      ext ω; exact (boolInd_eq_indicator T ω).symm
    rw [hrew] at h1
    filter_upwards [h1, propensityScore_ae_eq_samplePropensity he₀, hm₀_ce] with ω hω heω hmω
    have hω' : Q[fun ω' ↦ boolInd (T ω') * realizedOutcome T Y ω' | sigmaXZ X Z] ω =
        propensityScore T (sigmaXZ X Z) Q ω * Q[Y true | sigmaXZ X Z] ω := hω
    rw [hω', heω, hmω]
  have hpull_a := condExp_mul_of_stronglyMeasurable_left hu₁_sm ha_int hTY_int
  have hpull_b := condExp_mul_of_stronglyMeasurable_right
    (hu₁_sm.mul (stronglyMeasurable_sigmaXZ_comp hm_meas)) hb_int hT_int
  have ha_eq : ∫ ω, u₁ ω * (boolInd (T ω) * realizedOutcome T Y ω) ∂Q =
      ∫ ω, u₁ ω * (e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_a, hTY_ce] with ω hp hce
    change Q[fun ω' ↦ u₁ ω' * (boolInd (T ω') * realizedOutcome T Y ω') | sigmaXZ X Z] ω =
      u₁ ω * Q[fun ω' ↦ boolInd (T ω') * realizedOutcome T Y ω' | sigmaXZ X Z] ω at hp
    rw [hp, hce]
  have hb_eq : ∫ ω, boolInd (T ω) * (u₁ ω * m true (X ω) (Z ω)) ∂Q =
      ∫ ω, e₀ (X ω) (Z ω) * (u₁ ω * m true (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_b, (isSamplePropensity_iff.mp he₀).2] with ω hp hce
    change Q[fun ω' ↦ boolInd (T ω') * (u₁ ω' * m true (X ω') (Z ω')) | sigmaXZ X Z] ω =
      Q[fun ω' ↦ boolInd (T ω') | sigmaXZ X Z] ω * (u₁ ω * m true (X ω) (Z ω)) at hp
    rw [hp, hce]
  have he0_m : Measurable (fun ω ↦ e₀ (X ω) (Z ω)) :=
    (isSamplePropensity_iff.mp he₀).1.comp (hX.prodMk hZ)
  have hta_int : Integrable (fun ω ↦ u₁ ω * (e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω))) Q := by
    have heq : (fun ω ↦ u₁ ω * (e₀ (X ω) (Z ω) * m₀ true (X ω) (Z ω))) =
        fun ω ↦ e₀ (X ω) (Z ω) * (u₁ ω * m₀ true (X ω) (Z ω)) := by ext ω; ring
    rw [heq]; exact hu₁m₀_int.bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_e₀_le_one hov (X ω) (Z ω))
  have htb_int : Integrable (fun ω ↦ e₀ (X ω) (Z ω) * (u₁ ω * m true (X ω) (Z ω))) Q :=
    hu₁m_int.bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_e₀_le_one hov (X ω) (Z ω))
  rw [hsplit, integral_sub ha_int hb_int, ha_eq, hb_eq, ← integral_sub hta_int htb_int]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

omit [MeasurableSpace 𝒜] in
private lemma dr_condExp_control_eq
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {u₀ : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hT : Measurable T)
    (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_Q : Integrable (Y false) (sampledMeasure P S))
    (hS0 : P {ω | S ω = true} ≠ 0) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀_ce : (sampledMeasure P S)[Y false | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
      fun ω ↦ m₀ false (X ω) (Z ω))
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hm_meas : Measurable (Function.uncurry (m false)))
    (hu₀_sm : StronglyMeasurable[sigmaXZ X Z] u₀)
    (hu₀Y_int : Integrable (fun ω ↦ u₀ ω * Y false ω) (sampledMeasure P S))
    (hu₀m_int : Integrable (fun ω ↦ u₀ ω * m false (X ω) (Z ω)) (sampledMeasure P S))
    (hu₀m₀_int : Integrable (fun ω ↦ u₀ ω * m₀ false (X ω) (Z ω)) (sampledMeasure P S)) :
    ∫ ω, u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)))
        ∂(sampledMeasure P S) =
      ∫ ω, u₀ ω * (1 - e₀ (X ω) (Z ω)) * (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))
        ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have h1T_bd : ∀ ω, ‖1 - boolInd (T ω)‖ ≤ 1 := fun ω ↦ norm_one_sub_boolInd_le_one (T ω)
  have hsplit : (fun ω ↦ u₀ ω *
      ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)))) =
      fun ω ↦ u₀ ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω) -
        (1 - boolInd (T ω)) * (u₀ ω * m false (X ω) (Z ω)) := by
    ext ω; ring
  have ha_int : Integrable (fun ω ↦ u₀ ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω)) Q := by
    have heq : (fun ω ↦ u₀ ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω)) =
        fun ω ↦ (1 - boolInd (T ω)) * (u₀ ω * Y false ω) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact hu₀Y_int.bdd_mul
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hb_int : Integrable (fun ω ↦ (1 - boolInd (T ω)) * (u₀ ω * m false (X ω) (Z ω))) Q :=
    hu₀m_int.bdd_mul (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hTY_int : Integrable (fun ω ↦ (1 - boolInd (T ω)) * realizedOutcome T Y ω) Q := by
    have heq : (fun ω ↦ (1 - boolInd (T ω)) * realizedOutcome T Y ω) =
        fun ω ↦ (1 - boolInd (T ω)) * Y false ω := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω]
    rw [heq]; exact hY₀_Q.bdd_mul
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall h1T_bd)
  have hT_int : Integrable (fun ω ↦ 1 - boolInd (T ω)) Q :=
    (integrable_const 1).sub (integrable_boolInd_comp (mΩ := mΩ) hT)
  have hTY_ce : Q[fun ω ↦ (1 - boolInd (T ω)) * realizedOutcome T Y ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ (1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω) := by
    have h1 := condExp_indicator_false_mul_realizedOutcome_ae_eq (sigmaXZ_le hX hZ) hT
      hY₀_meas hY₁_meas hY₀_Q (isSampleUnconfounded_iff.mp hA2)
    have hrew : {ω' : Ω | T ω' = false}.indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ 1 - boolInd (T ω) := by
      ext ω; exact (one_sub_boolInd_eq_indicator T ω).symm
    rw [hrew] at h1
    filter_upwards [h1, propensityScore_ae_eq_samplePropensity he₀, hm₀_ce] with ω hω heω hmω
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
  have hpull_a := condExp_mul_of_stronglyMeasurable_left hu₀_sm ha_int hTY_int
  have hpull_b := condExp_mul_of_stronglyMeasurable_right
    (hu₀_sm.mul (stronglyMeasurable_sigmaXZ_comp hm_meas)) hb_int hT_int
  have ha_eq : ∫ ω, u₀ ω * ((1 - boolInd (T ω)) * realizedOutcome T Y ω) ∂Q =
      ∫ ω, u₀ ω * ((1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_a, hTY_ce] with ω hp hce
    change Q[fun ω' ↦ u₀ ω' * ((1 - boolInd (T ω')) * realizedOutcome T Y ω') | sigmaXZ X Z] ω =
      u₀ ω * Q[fun ω' ↦ (1 - boolInd (T ω')) * realizedOutcome T Y ω' | sigmaXZ X Z] ω at hp
    rw [hp, hce]
  have hb_eq : ∫ ω, (1 - boolInd (T ω)) * (u₀ ω * m false (X ω) (Z ω)) ∂Q =
      ∫ ω, (1 - e₀ (X ω) (Z ω)) * (u₀ ω * m false (X ω) (Z ω)) ∂Q := by
    rw [← integral_condExp (sigmaXZ_le hX hZ)]
    refine integral_congr_ae ?_
    filter_upwards [hpull_b, h1T_ce] with ω hp hce
    change Q[fun ω' ↦ (1 - boolInd (T ω')) * (u₀ ω' * m false (X ω') (Z ω')) | sigmaXZ X Z] ω =
      Q[fun ω' ↦ 1 - boolInd (T ω') | sigmaXZ X Z] ω * (u₀ ω * m false (X ω) (Z ω)) at hp
    rw [hp, hce]
  have he0_m : Measurable (fun ω ↦ 1 - e₀ (X ω) (Z ω)) :=
    measurable_const.sub ((isSamplePropensity_iff.mp he₀).1.comp (hX.prodMk hZ))
  have hta_int : Integrable (fun ω ↦ u₀ ω * ((1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω))) Q := by
    have heq : (fun ω ↦ u₀ ω * ((1 - e₀ (X ω) (Z ω)) * m₀ false (X ω) (Z ω))) =
        fun ω ↦ (1 - e₀ (X ω) (Z ω)) * (u₀ ω * m₀ false (X ω) (Z ω)) := by ext ω; ring
    rw [heq]; exact hu₀m₀_int.bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_one_sub_e₀_le_one hov (X ω) (Z ω))
  have htb_int : Integrable (fun ω ↦ (1 - e₀ (X ω) (Z ω)) * (u₀ ω * m false (X ω) (Z ω))) Q :=
    hu₀m_int.bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_one_sub_e₀_le_one hov (X ω) (Z ω))
  rw [hsplit, integral_sub ha_int hb_int, ha_eq, hb_eq, ← integral_sub hta_int htb_int]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

private lemma dr_condExp_area_diff_eq
    [MeasurableSingletonClass 𝒜] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A)
    (hS0 : P {ω | S ω = true} ≠ 0) (hπA₀ : IsSampleAreaProb P X Z A S πA₀) (j : 𝒜)
    {g : Ω → ℝ} (hg_sm : StronglyMeasurable[sigmaXZ X Z] g)
    (hgA_int : Integrable (fun ω ↦ g ω * areaInd j (A ω)) (sampledMeasure P S)) :
    ∫ ω, g ω * areaInd j (A ω) ∂(sampledMeasure P S) =
      ∫ ω, g ω * πA₀ j (X ω) (Z ω) ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hA_int : Integrable (fun ω ↦ areaInd j (A ω)) Q :=
    integrable_areaInd_comp (mΩ := mΩ) (P := Q) hA j
  have hpull := condExp_mul_of_stronglyMeasurable_left hg_sm hgA_int hA_int
  rw [← integral_condExp (sigmaXZ_le hX hZ)]
  refine integral_congr_ae ?_
  filter_upwards [hpull, (isSampleAreaProb_iff.mp hπA₀).2 j] with ω hp hce
  have hce' : Q[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω = πA₀ j (X ω) (Z ω) := hce
  change Q[fun ω' ↦ g ω' * areaInd j (A ω') | sigmaXZ X Z] ω =
    g ω * Q[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω at hp
  rw [hp, hce']

omit [MeasurableSpace 𝒜] in
private lemma dr_condExp_outcome_diff_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hS0 : P {ω | S ω = true} ≠ 0)
    (hY₀_Q : Integrable (Y false) (sampledMeasure P S))
    (hY₁_Q : Integrable (Y true) (sampledMeasure P S))
    (hπA₀ : IsSampleAreaProb P X Z A S πA₀) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hm₀_ce : ∀ t, (sampledMeasure P S)[Y t | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
      fun ω ↦ m₀ t (X ω) (Z ω))
    (j : 𝒜) {C_w : ℝ} {wS : Ω → ℝ} (hwS_sm : StronglyMeasurable[sigmaXZ X Z] wS)
    (hwS_bd : ∀ ω, ‖wS ω‖ ≤ C_w) :
    ∫ ω, (wS ω * πA₀ j (X ω) (Z ω)) * (Y true ω - Y false ω) ∂(sampledMeasure P S) =
      ∫ ω, (wS ω * πA₀ j (X ω) (Z ω)) * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))
        ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  let gY : Ω → ℝ := fun ω ↦ wS ω * πA₀ j (X ω) (Z ω)
  have hgY_sm : StronglyMeasurable[sigmaXZ X Z] gY :=
    hwS_sm.mul (stronglyMeasurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j))
  have hgY_int : Integrable (fun ω ↦ gY ω * (Y true ω - Y false ω)) Q := by
    refine (hY₁_Q.sub hY₀_Q).bdd_mul (c := C_w * 1)
      (hgY_sm.mono (sigmaXZ_le hX hZ)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp [gY]
    rw [abs_mul]
    have h1 : |wS ω| ≤ C_w := by simpa only [Real.norm_eq_abs] using hwS_bd ω
    have h2 : |πA₀ j (X ω) (Z ω)| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using norm_piA₀_le_one hov j (X ω) (Z ω)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith [abs_nonneg (wS ω), h1])
  have hdiff_ce : Q[fun ω ↦ Y true ω - Y false ω | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) := by
    filter_upwards [condExp_sub hY₁_Q hY₀_Q (sigmaXZ X Z), hm₀_ce true, hm₀_ce false]
      with ω hsub h1 h0
    dsimp only [Pi.sub_apply] at hsub
    change Q[fun ω' ↦ Y true ω' - Y false ω' | sigmaXZ X Z] ω =
      Q[Y true | sigmaXZ X Z] ω - Q[Y false | sigmaXZ X Z] ω at hsub
    rw [hsub, h1, h0]
  have hpull := condExp_mul_of_stronglyMeasurable_left hgY_sm hgY_int (hY₁_Q.sub hY₀_Q)
  rw [← integral_condExp (sigmaXZ_le hX hZ)]
  refine integral_congr_ae ?_
  filter_upwards [hpull, hdiff_ce] with ω hp hce
  change Q[fun ω' ↦ gY ω' * (Y true ω' - Y false ω') | sigmaXZ X Z] ω =
    gY ω * Q[fun ω' ↦ Y true ω' - Y false ω' | sigmaXZ X Z] ω at hp
  rw [hp, hce]

private theorem drScore_expectation_sub_areaATE_eq_of_prod
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {δ : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S))
    (hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω))
      (sampledMeasure P S))
    (hπAm₀_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m₀ t (X ω) (Z ω))
      (sampledMeasure P S))
    (hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) (sampledMeasure P S)) :
    (∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P) - areaATE P A Y j =
      P.real {ω | S ω = true} *
        ∫ ω, (πS (X ω) j * areaProb P A j)⁻¹ *
          ((πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) *
              ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
                (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) +
            πA j (X ω) (Z ω) * (e₀ (X ω) (Z ω) - e (X ω) (Z ω)) *
              ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) / e (X ω) (Z ω) +
                (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))))
          ∂(sampledMeasure P S) := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure (sampledMeasure P S) := isProbabilityMeasure_sampledMeasure hS0
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_ce : ∀ t, Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) (sampledMeasure P S) ∧
      (sampledMeasure P S)[Y t | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
        fun ω ↦ m₀ t (X ω) (Z ω) := fun t ↦
    integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS he₀ hm₀ hA2 hov t
  have hm₀_int : ∀ t, Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) (sampledMeasure P S) :=
    fun t ↦ (hm₀_ce t).1
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_meas : Measurable[sigmaXZ X Z] wS := by
    have hπ_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    exact (measurable_sigmaXZ_comp_X X Z (hπ_j.mul measurable_const)).inv
  have hwS_sm : StronglyMeasurable[sigmaXZ X Z] wS := hwS_meas.stronglyMeasurable
  have hwS_bd : ∀ ω, ‖wS ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦
    norm_inv_piS_mul_areaProb_le hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω
  have hY₀_Q : Integrable (Y false) (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₀_int
  have hY₁_Q : Integrable (Y true) (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₁_int
  let u₁ : Ω → ℝ := fun ω ↦ wS ω * πA j (X ω) (Z ω) / e (X ω) (Z ω)
  let u₀ : Ω → ℝ := fun ω ↦ wS ω * πA j (X ω) (Z ω) / (1 - e (X ω) (Z ω))
  have hu₁_sm : StronglyMeasurable[sigmaXZ X Z] u₁ :=
    ((hwS_meas.mul (measurable_sigmaXZ_comp hπA_meas)).div
      (measurable_sigmaXZ_comp he_meas)).stronglyMeasurable
  have hu₀_sm : StronglyMeasurable[sigmaXZ X Z] u₀ :=
    ((hwS_meas.mul (measurable_sigmaXZ_comp hπA_meas)).div
      (measurable_const.sub (measurable_sigmaXZ_comp he_meas))).stronglyMeasurable
  have hrew_score :
      (fun ω ↦ drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) =
      fun ω ↦ boolInd (S ω) *
        (u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω))) -
          u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω))) +
          (wS ω * (m true (X ω) (Z ω) - m false (X ω) (Z ω))) * areaInd j (A ω)) := by
    ext ω; rw [drScore_eq_simplified]; dsimp [u₁, u₀, wS]; ring
  rw [hrew_score, integral_boolInd_mul_eq hS hS0]
  have hATE_rew : areaATE P A Y j =
      P.real {ω | S ω = true} *
        ∫ ω, (wS ω * πA₀ j (X ω) (Z ω)) * (Y true ω - Y false ω) ∂(sampledMeasure P S) := by
    rw [areaATE_eq_sampled_piA_mul_diff hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS hπA₀ hA1 hov hA4 j]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp [wS]; ring
  rw [hATE_rew, ← mul_sub]
  congr 1
  have hwe_mul : ∀ f : Ω → ℝ, Integrable (fun ω ↦ πA j (X ω) (Z ω) * f ω) (sampledMeasure P S) →
      Integrable (fun ω ↦ u₁ ω * f ω) (sampledMeasure P S) ∧
        Integrable (fun ω ↦ u₀ ω * f ω) (sampledMeasure P S) := by
    intro f hf
    have he_m : Measurable (fun ω ↦ e (X ω) (Z ω)) := he_meas.comp (hX.prodMk hZ)
    constructor
    · have hrew : (fun ω ↦ u₁ ω * f ω) =
          fun ω ↦ (wS ω * (e (X ω) (Z ω))⁻¹) * (πA j (X ω) (Z ω) * f ω) := by
        ext ω; dsimp [u₁]; ring
      rw [hrew]
      refine hf.bdd_mul (c := (ε * areaProb P A j)⁻¹ * δ⁻¹)
        ((hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).mul he_m.inv).aestronglyMeasurable ?_
      filter_upwards [he_ov] with ω hω
      have hpos : 0 < e (X ω) (Z ω) := hδ.trans_le hω.1
      rw [norm_mul, Real.norm_eq_abs (e (X ω) (Z ω))⁻¹, abs_inv, abs_of_pos hpos]
      exact mul_le_mul (hwS_bd ω) (inv_anti₀ hδ hω.1) (inv_nonneg.mpr hpos.le) (by positivity)
    · have hrew : (fun ω ↦ u₀ ω * f ω) =
          fun ω ↦ (wS ω * (1 - e (X ω) (Z ω))⁻¹) * (πA j (X ω) (Z ω) * f ω) := by
        ext ω; dsimp [u₀]; ring
      rw [hrew]
      refine hf.bdd_mul (c := (ε * areaProb P A j)⁻¹ * δ⁻¹)
        ((hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).mul
          (measurable_const.sub he_m).inv).aestronglyMeasurable ?_
      filter_upwards [he_ov] with ω hω
      have hpos : 0 < 1 - e (X ω) (Z ω) := by linarith [hω.2]
      have hge : δ ≤ 1 - e (X ω) (Z ω) := by linarith [hω.2]
      rw [norm_mul, Real.norm_eq_abs (1 - e (X ω) (Z ω))⁻¹, abs_inv, abs_of_pos hpos]
      exact mul_le_mul (hwS_bd ω) (inv_anti₀ hδ hge) (inv_nonneg.mpr hpos.le) (by positivity)
  have hu₁Y_int := (hwe_mul (Y true) (hπAY_int true)).1
  have hu₀Y_int := (hwe_mul (Y false) (hπAY_int false)).2
  have hu₁m_int := (hwe_mul _ (hπAm_int true)).1
  have hu₀m_int := (hwe_mul _ (hπAm_int false)).2
  have hu₁m₀_int := (hwe_mul _ (hπAm₀_int true)).1
  have hu₀m₀_int := (hwe_mul _ (hπAm₀_int false)).2
  have hterm1_int : Integrable (fun ω ↦ u₁ ω *
      (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)))) (sampledMeasure P S) := by
    have hrew : (fun ω ↦ u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω)))) =
        fun ω ↦ boolInd (T ω) * (u₁ ω * Y true ω - u₁ ω * m true (X ω) (Z ω)) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω, mul_sub]
    rw [hrew]
    exact (hu₁Y_int.sub hu₁m_int).bdd_mul (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (T ω))
  have hterm0_int : Integrable (fun ω ↦ u₀ ω *
      ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω))))
      (sampledMeasure P S) := by
    have hrew : (fun ω ↦ u₀ ω *
        ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω)))) =
        fun ω ↦ (1 - boolInd (T ω)) * (u₀ ω * Y false ω - u₀ ω * m false (X ω) (Z ω)) := by
      ext ω; cases hTω : T ω <;> simp [realizedOutcome_apply, hTω, mul_sub]
    rw [hrew]
    exact (hu₀Y_int.sub hu₀m_int).bdd_mul
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_one_sub_boolInd_le_one (T ω))
  let gA : Ω → ℝ := fun ω ↦ wS ω * (m true (X ω) (Z ω) - m false (X ω) (Z ω))
  have hgA_sm : StronglyMeasurable[sigmaXZ X Z] gA :=
    hwS_sm.mul ((stronglyMeasurable_sigmaXZ_comp (hm_meas true)).sub
      (stronglyMeasurable_sigmaXZ_comp (hm_meas false)))
  have htermA_int : Integrable (fun ω ↦ gA ω * areaInd j (A ω)) (sampledMeasure P S) := by
    have hgA_int : Integrable gA (sampledMeasure P S) :=
      ((hm_int true).sub (hm_int false)).bdd_mul
        (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
        (Eventually.of_forall hwS_bd)
    have heq : (fun ω ↦ gA ω * areaInd j (A ω)) = fun ω ↦ areaInd j (A ω) * gA ω := by
      ext ω; ring
    rw [heq]; exact hgA_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have h1_ce := dr_condExp_treated_eq hX hZ hT hY₀_meas hY₁_meas hY₁_Q hS0 he₀
    (hm₀_ce true).2 hA2 hov (hm_meas true) hu₁_sm hu₁Y_int hu₁m_int hu₁m₀_int
  have h0_ce := dr_condExp_control_eq hX hZ hT hY₀_meas hY₁_meas hY₀_Q hS0 he₀
    (hm₀_ce false).2 hA2 hov (hm_meas false) hu₀_sm hu₀Y_int hu₀m_int hu₀m₀_int
  have hA_ce := dr_condExp_area_diff_eq hX hZ hA hS0 hπA₀ j hgA_sm htermA_int
  have hATE_ce := dr_condExp_outcome_diff_eq hX hZ hS0 hY₀_Q hY₁_Q hπA₀ hov
    (fun t ↦ (hm₀_ce t).2) j hwS_sm hwS_bd
  have he0_m : Measurable (fun ω ↦ e₀ (X ω) (Z ω)) :=
    (isSamplePropensity_iff.mp he₀).1.comp (hX.prodMk hZ)
  have hr1_int : Integrable (fun ω ↦ u₁ ω * e₀ (X ω) (Z ω) *
      (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω))) (sampledMeasure P S) := by
    have heq : (fun ω ↦ u₁ ω * e₀ (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω))) =
        fun ω ↦ e₀ (X ω) (Z ω) * (u₁ ω * m₀ true (X ω) (Z ω) - u₁ ω * m true (X ω) (Z ω)) := by
      ext ω; ring
    rw [heq]; exact (hu₁m₀_int.sub hu₁m_int).bdd_mul he0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_e₀_le_one hov (X ω) (Z ω))
  have hr0_int : Integrable (fun ω ↦ u₀ ω * (1 - e₀ (X ω) (Z ω)) *
      (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) (sampledMeasure P S) := by
    have heq : (fun ω ↦ u₀ ω * (1 - e₀ (X ω) (Z ω)) *
          (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) =
        fun ω ↦ (1 - e₀ (X ω) (Z ω)) *
          (u₀ ω * m₀ false (X ω) (Z ω) - u₀ ω * m false (X ω) (Z ω)) := by
      ext ω; ring
    rw [heq]; exact (hu₀m₀_int.sub hu₀m_int).bdd_mul
      (measurable_const.sub he0_m).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_one_sub_e₀_le_one hov (X ω) (Z ω))
  have hrA_int : Integrable (fun ω ↦ gA ω * πA₀ j (X ω) (Z ω)) (sampledMeasure P S) := by
    have hgA_int : Integrable gA (sampledMeasure P S) :=
      ((hm_int true).sub (hm_int false)).bdd_mul
        (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
        (Eventually.of_forall hwS_bd)
    have hπ_m := (isSampleAreaProb_iff.mp hπA₀).1 j |>.comp (hX.prodMk hZ)
    have heq : (fun ω ↦ gA ω * πA₀ j (X ω) (Z ω)) =
        fun ω ↦ πA₀ j (X ω) (Z ω) * gA ω := by ext ω; ring
    rw [heq]; exact hgA_int.bdd_mul hπ_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_piA₀_le_one hov j (X ω) (Z ω))
  have hrATE_int : Integrable (fun ω ↦ (wS ω * πA₀ j (X ω) (Z ω)) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) (sampledMeasure P S) := by
    have hg_int : Integrable (fun ω ↦ wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω)))
        (sampledMeasure P S) :=
      ((hm₀_int true).sub (hm₀_int false)).bdd_mul
        (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
        (Eventually.of_forall hwS_bd)
    have hπ_m := (isSampleAreaProb_iff.mp hπA₀).1 j |>.comp (hX.prodMk hZ)
    have heq : (fun ω ↦ (wS ω * πA₀ j (X ω) (Z ω)) *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) =
        fun ω ↦ πA₀ j (X ω) (Z ω) * (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) := by
      ext ω; ring
    rw [heq]; exact hg_int.bdd_mul hπ_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_piA₀_le_one hov j (X ω) (Z ω))
  rw [integral_add (f := fun ω ↦
        u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω))) -
          u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω))))
      (g := fun ω ↦ gA ω * areaInd j (A ω)) (hterm1_int.sub hterm0_int) htermA_int,
    integral_sub (f := fun ω ↦
        u₁ ω * (boolInd (T ω) * (realizedOutcome T Y ω - m true (X ω) (Z ω))))
      (g := fun ω ↦
        u₀ ω * ((1 - boolInd (T ω)) * (realizedOutcome T Y ω - m false (X ω) (Z ω))))
      hterm1_int hterm0_int,
    h1_ce, h0_ce, hA_ce, hATE_ce, ← integral_sub hr1_int hr0_int,
    ← integral_add (f := fun ω ↦
        u₁ ω * e₀ (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
          u₀ ω * (1 - e₀ (X ω) (Z ω)) * (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)))
      (g := fun ω ↦ gA ω * πA₀ j (X ω) (Z ω)) (hr1_int.sub hr0_int) hrA_int,
    ← integral_sub (f := fun ω ↦
        u₁ ω * e₀ (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
          u₀ ω * (1 - e₀ (X ω) (Z ω)) * (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) +
        gA ω * πA₀ j (X ω) (Z ω))
      (g := fun ω ↦ wS ω * πA₀ j (X ω) (Z ω) * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω)))
      ((hr1_int.sub hr0_int).add hrA_int) hrATE_int]
  refine integral_congr_ae ?_
  filter_upwards [he_ov] with ω hω
  have he_ne : e (X ω) (Z ω) ≠ 0 := (hδ.trans_le hω.1).ne'
  have h1e_ne : 1 - e (X ω) (Z ω) ≠ 0 := by linarith [hω.2]
  dsimp [u₁, u₀, wS, gA]
  field_simp [he_ne, h1e_ne]
  ring

/-- Exact bilinear nuisance-bias representation of `E[drScore] - areaATE`:
$$\mathbb{E}[\phi_{ij}(W, \widetilde{\eta})] - \tau_j = \mathbb{P}(S = 1) \mathbb{E}\bigg[
\frac{(\widetilde{\pi}_A - \pi_A)\{(m_1 - \widetilde{m}_1) - (m_0 - \widetilde{m}_0)\}
+ \widetilde{\pi}_A (e - \widetilde{e}) \big\{\frac{m_1 - \widetilde{m}_1}{\widetilde{e}}
+ \frac{m_0 - \widetilde{m}_0}{1 - \widetilde{e}}\big\}}{\pi_S(X, j) p(j)} \,\bigg|\, S = 1\bigg].$$
-/
theorem drScore_expectation_sub_areaATE_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {δ C : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C)
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S)) :
    (∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P) - areaATE P A Y j =
      P.real {ω | S ω = true} *
        ∫ ω, (πS (X ω) j * areaProb P A j)⁻¹ *
          ((πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) *
              ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
                (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) +
            πA j (X ω) (Z ω) * (e₀ (X ω) (Z ω) - e (X ω) (Z ω)) *
              ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) / e (X ω) (Z ω) +
                (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))))
          ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have hπA_aesm : AEStronglyMeasurable (fun ω ↦ πA j (X ω) (Z ω)) Q :=
    (hπA_meas.comp (hX.prodMk hZ)).aestronglyMeasurable
  have hπA_bd' : ∀ᵐ ω ∂Q, ‖πA j (X ω) (Z ω)‖ ≤ C := by
    filter_upwards [hπA_bd] with ω hω; simpa [Real.norm_eq_abs] using hω
  have hm₀_int : ∀ t, Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) Q := fun t ↦
    (integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS he₀ hm₀ hA2 hov t).1
  have hπAm_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m t (X ω) (Z ω)) Q := fun t ↦
    (hm_int t).bdd_mul (c := C) hπA_aesm hπA_bd'
  have hπAm₀_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * m₀ t (X ω) (Z ω)) Q := fun t ↦
    (hm₀_int t).bdd_mul (c := C) hπA_aesm hπA_bd'
  have hπAY_int : ∀ t, Integrable (fun ω ↦ πA j (X ω) (Z ω) * Y t ω) Q := fun t ↦ by
    have hYt_Q : Integrable (Y t) Q := by
      dsimp only [Q]; rw [sampledMeasure_def]
      cases t
      · exact integrable_cond_of_integrable hY₀_int
      · exact integrable_cond_of_integrable hY₁_int
    exact hYt_Q.bdd_mul (c := C) hπA_aesm hπA_bd'
  exact drScore_expectation_sub_areaATE_eq_of_prod hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_int hY₁_int hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas hδ he_ov
    hm_int hπAm_int hπAm₀_int hπAY_int

/-- Cauchy–Schwarz $L^2(P_{S=1})$ product-rate bound for the doubly robust bias remainder, for
any lower bound `ε > 0` on `πS · j` (as afforded by overlap `(A3)`). -/
theorem abs_drScore_expectation_sub_areaATE_le
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {ε δ C_π : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hC_π : 0 ≤ C_π)
    (hπS_lb : ∀ x, ε ≤ πS x j)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C_π)
    (hm_2 : ∀ t, MemLp (fun ω ↦ m t (X ω) (Z ω)) 2 (sampledMeasure P S))
    (hπA_diff : MemLp (fun ω ↦ πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) 2 (sampledMeasure P S))
    (he_diff : MemLp (fun ω ↦ e₀ (X ω) (Z ω) - e (X ω) (Z ω)) 2 (sampledMeasure P S))
    (hm₀_diff : MemLp (fun ω ↦ m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) 2
      (sampledMeasure P S))
    (hm₁_diff : MemLp (fun ω ↦ m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) 2
      (sampledMeasure P S)) :
    |(∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P) - areaATE P A Y j| ≤
      P.real {ω | S ω = true} *
        (ε * areaProb P A j)⁻¹ *
        ((‖hπA_diff.toLp (fun ω ↦ πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω))‖ +
            C_π * δ⁻¹ * ‖he_diff.toLp (fun ω ↦ e₀ (X ω) (Z ω) - e (X ω) (Z ω))‖) *
          (‖hm₁_diff.toLp (fun ω ↦ m₀ true (X ω) (Z ω) - m true (X ω) (Z ω))‖ +
            ‖hm₀_diff.toLp (fun ω ↦ m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))‖)) := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  have heq := drScore_expectation_sub_areaATE_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    (hY₀_2.integrable one_le_two) (hY₁_2.integrable one_le_two) hπS hπA₀ he₀ hm₀ hA1 hA2 hov
    hA4 j hm_meas he_meas hπA_meas hδ he_ov hπA_bd (fun t ↦ (hm_2 t).integrable one_le_two)
  rw [heq, abs_mul, abs_of_nonneg measureReal_nonneg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have h_cs (f g : Ω → ℝ) (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
      ∫ ω, |f ω * g ω| ∂Q ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
    let u : Lp ℝ 2 Q := hf.toLp f
    let v : Lp ℝ 2 Q := hg.toLp g
    have hint_eq : ∫ ω, |f ω * g ω| ∂Q = ⟪|u|, |v|⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_abs u, Lp.coeFn_abs v] with
        ω hfu hgv hau hav
      simp [u, v, hau, hav, hfu, hgv, abs_mul, mul_comm]
    have hnorm_abs (w : Lp ℝ 2 Q) : ‖|w|‖ = ‖w‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      exact eLpNorm_congr_norm_ae (f := ⇑|w|) (g := ⇑w)
        (Lp.aestronglyMeasurable |w|) (Lp.aestronglyMeasurable w) (by
          filter_upwards [Lp.coeFn_abs w] with ω hω
          simp [hω])
    calc ∫ ω, |f ω * g ω| ∂Q
        = ⟪|u|, |v|⟫_ℝ := hint_eq
      _ ≤ |⟪|u|, |v|⟫_ℝ| := le_abs_self _
      _ ≤ ‖|u|‖ * ‖|v|‖ := abs_real_inner_le_norm |u| |v|
      _ = ‖u‖ * ‖v‖ := by rw [hnorm_abs u, hnorm_abs v]
  let dπA : Ω → ℝ := fun ω ↦ πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)
  let de : Ω → ℝ := fun ω ↦ e₀ (X ω) (Z ω) - e (X ω) (Z ω)
  let dm₁ : Ω → ℝ := fun ω ↦ m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)
  let dm₀ : Ω → ℝ := fun ω ↦ m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_le : ∀ ω, |wS ω| ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦ by
    simpa only [Real.norm_eq_abs] using norm_inv_piS_mul_areaProb_le hε j hπS_lb hp_pos ω
  let rhs_integrand : Ω → ℝ := fun ω ↦
    wS ω * (dπA ω * (dm₁ ω - dm₀ ω) +
      πA j (X ω) (Z ω) * de ω * (dm₁ ω / e (X ω) (Z ω) + dm₀ ω / (1 - e (X ω) (Z ω))))
  have hint_ae : ∀ᵐ ω ∂Q, |rhs_integrand ω| ≤ (ε * areaProb P A j)⁻¹ *
      (|dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| +
        (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω|) := by
    filter_upwards [he_ov, hπA_bd] with ω hωe hωπ
    have he1_pos : 0 < e (X ω) (Z ω) := hδ.trans_le hωe.1
    have he0_pos : 0 < 1 - e (X ω) (Z ω) := by linarith [hωe.2]
    have hinv1 : |dm₁ ω / e (X ω) (Z ω)| ≤ δ⁻¹ * |dm₁ ω| := by
      rw [div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos he1_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hωe.1) (abs_nonneg _)
    have hinv0 : |dm₀ ω / (1 - e (X ω) (Z ω))| ≤ δ⁻¹ * |dm₀ ω| := by
      rw [div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos he0_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (by linarith [hωe.2])) (abs_nonneg _)
    have h1 : |dπA ω * (dm₁ ω - dm₀ ω)| ≤ |dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| := by
      rw [mul_sub]; exact abs_sub _ _
    have h2 : |πA j (X ω) (Z ω) * de ω * (dm₁ ω / e (X ω) (Z ω) +
        dm₀ ω / (1 - e (X ω) (Z ω)))| ≤
        (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω| := by
      calc |πA j (X ω) (Z ω) * de ω * (dm₁ ω / e (X ω) (Z ω) + dm₀ ω / (1 - e (X ω) (Z ω)))|
          = |πA j (X ω) (Z ω)| * |de ω| *
              |dm₁ ω / e (X ω) (Z ω) + dm₀ ω / (1 - e (X ω) (Z ω))| := by
              rw [abs_mul, abs_mul]
        _ ≤ C_π * |de ω| * (δ⁻¹ * |dm₁ ω| + δ⁻¹ * |dm₀ ω|) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hωπ (abs_nonneg _))
                ((abs_add_le _ _).trans (add_le_add hinv1 hinv0))
                (abs_nonneg _) (mul_nonneg hC_π (abs_nonneg _))
        _ = (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω| := by
              rw [abs_mul, abs_mul]; ring
    calc |rhs_integrand ω|
        = |wS ω| * |dπA ω * (dm₁ ω - dm₀ ω) +
            πA j (X ω) (Z ω) * de ω *
              (dm₁ ω / e (X ω) (Z ω) + dm₀ ω / (1 - e (X ω) (Z ω)))| := by
            dsimp [rhs_integrand]; exact abs_mul _ _
      _ ≤ (ε * areaProb P A j)⁻¹ * (|dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| +
            (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω|) := by
            refine mul_le_mul (hwS_le ω) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
            linarith [h1, h2]
  have hp1_int : Integrable (fun ω ↦ |dπA ω * dm₁ ω|) Q :=
    (integrable_mul_of_memLp_two hπA_diff hm₁_diff).abs
  have hp2_int : Integrable (fun ω ↦ |dπA ω * dm₀ ω|) Q :=
    (integrable_mul_of_memLp_two hπA_diff hm₀_diff).abs
  have hp3_int : Integrable (fun ω ↦ |de ω * dm₁ ω|) Q :=
    (integrable_mul_of_memLp_two he_diff hm₁_diff).abs
  have hp4_int : Integrable (fun ω ↦ |de ω * dm₀ ω|) Q :=
    (integrable_mul_of_memLp_two he_diff hm₀_diff).abs
  have hRHS_int : Integrable (fun ω ↦ (ε * areaProb P A j)⁻¹ *
      (|dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| +
        (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω|)) Q :=
    (((hp1_int.add hp2_int).add (hp3_int.const_mul _)).add (hp4_int.const_mul _)).const_mul _
  have hrhs_int : Integrable rhs_integrand Q := by
    have hπS_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    have hwS_m : AEStronglyMeasurable wS Q :=
      ((hπS_j.comp hX).mul measurable_const).inv.aestronglyMeasurable
    have hm_πA : AEStronglyMeasurable (fun ω ↦ πA j (X ω) (Z ω)) Q :=
      (hπA_meas.comp (hX.prodMk hZ)).aestronglyMeasurable
    have hm_e : Measurable (fun ω ↦ e (X ω) (Z ω)) := he_meas.comp (hX.prodMk hZ)
    have hsm : AEStronglyMeasurable rhs_integrand Q := by
      have hrew : rhs_integrand = fun ω ↦ wS ω * (dπA ω * (dm₁ ω - dm₀ ω) +
          (πA j (X ω) (Z ω) * de ω) *
            (dm₁ ω * (e (X ω) (Z ω))⁻¹ + dm₀ ω * (1 - e (X ω) (Z ω))⁻¹)) := by
        ext ω; dsimp [rhs_integrand]; simp only [div_eq_mul_inv]
      rw [hrew]
      exact hwS_m.mul ((hπA_diff.aestronglyMeasurable.mul
          (hm₁_diff.aestronglyMeasurable.sub hm₀_diff.aestronglyMeasurable)).add
        ((hm_πA.mul he_diff.aestronglyMeasurable).mul
          ((hm₁_diff.aestronglyMeasurable.mul hm_e.inv.aestronglyMeasurable).add
            (hm₀_diff.aestronglyMeasurable.mul
              (measurable_const.sub hm_e).inv.aestronglyMeasurable))))
    exact hRHS_int.mono' hsm
      (by filter_upwards [hint_ae] with ω hω; simpa [Real.norm_eq_abs] using hω)
  calc |∫ ω, rhs_integrand ω ∂Q|
      ≤ ∫ ω, |rhs_integrand ω| ∂Q := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm rhs_integrand
    _ ≤ ∫ ω, (ε * areaProb P A j)⁻¹ *
          (|dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| +
            (C_π * δ⁻¹) * |de ω * dm₁ ω| + (C_π * δ⁻¹) * |de ω * dm₀ ω|) ∂Q :=
          integral_mono_ae hrhs_int.norm hRHS_int hint_ae
    _ = (ε * areaProb P A j)⁻¹ *
          ((∫ ω, |dπA ω * dm₁ ω| ∂Q + ∫ ω, |dπA ω * dm₀ ω| ∂Q) +
            (C_π * δ⁻¹) * (∫ ω, |de ω * dm₁ ω| ∂Q + ∫ ω, |de ω * dm₀ ω| ∂Q)) := by
          rw [integral_const_mul]
          congr 1
          have hadd1 := integral_add
            (f := fun ω ↦ |dπA ω * dm₁ ω| + |dπA ω * dm₀ ω| + C_π * δ⁻¹ * |de ω * dm₁ ω|)
            (g := fun ω ↦ C_π * δ⁻¹ * |de ω * dm₀ ω|)
            ((hp1_int.add hp2_int).add (hp3_int.const_mul (C_π * δ⁻¹)))
            (hp4_int.const_mul (C_π * δ⁻¹))
          have hadd2 := integral_add
            (f := fun ω ↦ |dπA ω * dm₁ ω| + |dπA ω * dm₀ ω|)
            (g := fun ω ↦ C_π * δ⁻¹ * |de ω * dm₁ ω|)
            (hp1_int.add hp2_int) (hp3_int.const_mul (C_π * δ⁻¹))
          have hadd3 := integral_add
            (f := fun ω ↦ |dπA ω * dm₁ ω|) (g := fun ω ↦ |dπA ω * dm₀ ω|)
            hp1_int hp2_int
          rw [hadd1, hadd2, hadd3, integral_const_mul, integral_const_mul]
          ring
    _ ≤ (ε * areaProb P A j)⁻¹ *
          ((‖hπA_diff.toLp dπA‖ * ‖hm₁_diff.toLp dm₁‖ + ‖hπA_diff.toLp dπA‖ * ‖hm₀_diff.toLp dm₀‖) +
            (C_π * δ⁻¹) * (‖he_diff.toLp de‖ * ‖hm₁_diff.toLp dm₁‖ +
              ‖he_diff.toLp de‖ * ‖hm₀_diff.toLp dm₀‖)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h_cs dπA dm₁ hπA_diff hm₁_diff)
            (h_cs dπA dm₀ hπA_diff hm₀_diff)) (mul_le_mul_of_nonneg_left
            (add_le_add (h_cs de dm₁ he_diff hm₁_diff) (h_cs de dm₀ he_diff hm₀_diff))
            (by positivity))) (by positivity)
    _ = (ε * areaProb P A j)⁻¹ *
          ((‖hπA_diff.toLp dπA‖ + C_π * δ⁻¹ * ‖he_diff.toLp de‖) *
            (‖hm₁_diff.toLp dm₁‖ + ‖hm₀_diff.toLp dm₀‖)) := by ring

end CoreWithMeas

end DoublyRobustCore

/-! ### Theorem 1 (doubly robust identification) and outcome-only reduction -/

section DoublyRobustTheorem

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Doubly robust identification (outcome branch): under `(A1)`–`(A4)` and working overlap
`e ∈ [δ, 1 - δ]` with bounded `πA`, if `m t (X, Z) = m₀ t (X, Z)` a.e. under `sampledMeasure P S`
for `t ∈ {false, true}`, then `areaATE P A Y j = ∫ drScore ∂P`. -/
theorem drScore_expectation_eq_of_outcome
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {δ C : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C)
    (hm_eq : ∀ t, (fun ω ↦ m t (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ m₀ t (X ω) (Z ω)) :
    areaATE P A Y j =
      ∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P := by
  have hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S) := fun t ↦
    (integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS he₀ hm₀ hA2 hov t).1.congr (hm_eq t).symm
  have hsub := drScore_expectation_sub_areaATE_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas hδ he_ov hπA_bd hm_int
  have hzero_int : ∫ ω, (πS (X ω) j * areaProb P A j)⁻¹ *
      ((πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) *
          ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
            (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) +
        πA j (X ω) (Z ω) * (e₀ (X ω) (Z ω) - e (X ω) (Z ω)) *
          ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) / e (X ω) (Z ω) +
            (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))))
      ∂(sampledMeasure P S) = 0 := by
    rw [← (by simp : ∫ _ : Ω, (0 : ℝ) ∂(sampledMeasure P S) = 0)]
    refine integral_congr_ae ?_
    filter_upwards [hm_eq true, hm_eq false] with ω h1 h0
    simp [h1, h0]
  rw [hzero_int, mul_zero] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- Outcome-regression reduction identity (`main.tex`, Section 2.4): under `(A1)`–`(A4)` and
correct outcome regressions `(m₀ true, m₀ false)`, `areaATE P A Y j` equals
`∫ (boolInd S * areaInd j A) / (πS(X, j) * p(j)) * (m₀ true (X, Z) - m₀ false (X, Z)) ∂P`. -/
theorem drScore_outcome_reduction_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    areaATE P A Y j =
      ∫ ω, (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω)) ∂P := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure (sampledMeasure P S) := isProbabilityMeasure_sampledMeasure hS0
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_ce : ∀ t, Integrable (fun ω ↦ m₀ t (X ω) (Z ω)) (sampledMeasure P S) ∧
      (sampledMeasure P S)[Y t | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
        fun ω ↦ m₀ t (X ω) (Z ω) := fun t ↦
    integrable_and_condExp_outcome_reg_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS he₀ hm₀ hA2 hov t
  have hY₀_Q : Integrable (Y false) (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₀_int
  have hY₁_Q : Integrable (Y true) (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact integrable_cond_of_integrable hY₁_int
  let wS : Ω → ℝ := fun ω ↦ (πS (X ω) j * areaProb P A j)⁻¹
  have hwS_meas : Measurable[sigmaXZ X Z] wS := by
    have hπ_j : Measurable (fun x : 𝒳 ↦ πS x j) :=
      (isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)
    exact (measurable_sigmaXZ_comp_X X Z (hπ_j.mul measurable_const)).inv
  have hwS_sm : StronglyMeasurable[sigmaXZ X Z] wS := hwS_meas.stronglyMeasurable
  have hwS_bd : ∀ ω, ‖wS ω‖ ≤ (ε * areaProb P A j)⁻¹ := fun ω ↦
    norm_inv_piS_mul_areaProb_le hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω
  have hL_rew : areaATE P A Y j = P.real {ω | S ω = true} *
      ∫ ω, (wS ω * πA₀ j (X ω) (Z ω)) * (Y true ω - Y false ω) ∂(sampledMeasure P S) := by
    rw [areaATE_eq_sampled_piA_mul_diff hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS hπA₀ hA1 hov hA4 j]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp [wS]; ring
  have hR_rew : ∫ ω, (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω)) ∂P =
      P.real {ω | S ω = true} *
        ∫ ω, (wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω)
          ∂(sampledMeasure P S) := by
    have hrew : (fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) =
        fun ω ↦ boolInd (S ω) *
          ((wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))) * areaInd j (A ω)) := by
      ext ω; dsimp [wS]; ring
    rw [hrew, integral_boolInd_mul_eq hS hS0]
  rw [hL_rew, hR_rew]
  congr 1
  have hL_ce := dr_condExp_outcome_diff_eq hX hZ hS0 hY₀_Q hY₁_Q hπA₀ hov
    (fun t ↦ (hm₀_ce t).2) j hwS_sm hwS_bd
  let gA : Ω → ℝ := fun ω ↦ wS ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω))
  have hgA_sm : StronglyMeasurable[sigmaXZ X Z] gA :=
    hwS_sm.mul ((stronglyMeasurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 true)).sub
      (stronglyMeasurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 false)))
  have hprod_int : Integrable (fun ω ↦ gA ω * areaInd j (A ω)) (sampledMeasure P S) := by
    have hgA_int : Integrable gA (sampledMeasure P S) :=
      ((hm₀_ce true).1.sub (hm₀_ce false).1).bdd_mul
        (hwS_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (Eventually.of_forall hwS_bd)
    have heq : (fun ω ↦ gA ω * areaInd j (A ω)) = fun ω ↦ areaInd j (A ω) * gA ω := by
      ext ω; ring
    rw [heq]; exact hgA_int.bdd_mul (measurable_areaInd_comp hA j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hR_ce := dr_condExp_area_diff_eq hX hZ hA hS0 hπA₀ j hgA_sm hprod_int
  rw [hL_ce, hR_ce]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp [gA]; ring

/-- Doubly robust identification (propensity + area branch): under `(A1)`–`(A4)` and
`sampledMeasure P S`-integrable `m`, if `e (X, Z) = e₀ (X, Z)` and `πA j (X, Z) = πA₀ j (X, Z)`
a.e. under `sampledMeasure P S`, then `areaATE P A Y j = ∫ drScore ∂P`. -/
theorem drScore_expectation_eq_of_propensity_area
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S))
    (he_eq : (fun ω ↦ e (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ e₀ (X ω) (Z ω))
    (hπA_eq : (fun ω ↦ πA j (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ πA₀ j (X ω) (Z ω)) :
    areaATE P A Y j =
      ∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P := by
  obtain ⟨ε, hε, _, hε_πA₀, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  have he_ov : ∀ᵐ ω ∂(sampledMeasure P S), ε ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - ε := by
    filter_upwards [he_eq] with ω hω
    rw [hω]; exact ⟨(hε_e₀ (X ω) (Z ω)).1.le, (hε_e₀ (X ω) (Z ω)).2.le⟩
  have hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ 1 := by
    filter_upwards [hπA_eq] with ω hω
    rw [hω, abs_le]
    exact ⟨by linarith [(hε_πA₀ j (X ω) (Z ω)).1], by linarith [(hε_πA₀ j (X ω) (Z ω)).2]⟩
  have hsub := drScore_expectation_sub_areaATE_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas hε he_ov hπA_bd hm_int
  have hzero_int : ∫ ω, (πS (X ω) j * areaProb P A j)⁻¹ *
      ((πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) *
          ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) -
            (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω))) +
        πA j (X ω) (Z ω) * (e₀ (X ω) (Z ω) - e (X ω) (Z ω)) *
          ((m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) / e (X ω) (Z ω) +
            (m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) / (1 - e (X ω) (Z ω))))
      ∂(sampledMeasure P S) = 0 := by
    rw [← (by simp : ∫ _ : Ω, (0 : ℝ) ∂(sampledMeasure P S) = 0)]
    refine integral_congr_ae ?_
    filter_upwards [he_eq, hπA_eq] with ω h1 h2
    simp [h1, h2]
  rw [hzero_int, mul_zero] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- **Theorem 1 (`thm:dr`, Doubly Robust Identification)**: Under Assumptions `(A1)`–`(A4)` and
working-model regularity (`e` bounded in `(δ, 1 - δ)`, `πA` bounded, `m` integrable under
`sampledMeasure P S`), $\tau_j = \mathbb{E}[\phi_{ij}(W_i, \widetilde{\eta})]$ holds if either
$\widetilde{m}_t = m_t$ for $t \in \{0, 1\}$ or $(\widetilde{e}, \widetilde{\pi}_A) = (e, \pi_A)$
a.e. under `sampledMeasure P S`. -/
theorem dr_identification
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {δ C : ℝ} (hδ : 0 < δ)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C)
    (hm_int : ∀ t, Integrable (fun ω ↦ m t (X ω) (Z ω)) (sampledMeasure P S))
    (hdr : (∀ t, (fun ω ↦ m t (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ m₀ t (X ω) (Z ω)) ∨
      (((fun ω ↦ e (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ e₀ (X ω) (Z ω)) ∧
        ((fun ω ↦ πA j (X ω) (Z ω)) =ᵐ[sampledMeasure P S] fun ω ↦ πA₀ j (X ω) (Z ω)))) :
    areaATE P A Y j =
      ∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P := by
  rcases hdr with hm_eq | ⟨he_eq, hπA_eq⟩
  · exact drScore_expectation_eq_of_outcome hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int hY₁_int
      hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas hδ he_ov hπA_bd hm_eq
  · exact drScore_expectation_eq_of_propensity_area hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_int
      hY₁_int hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas hm_int he_eq hπA_eq

end DoublyRobustTheorem

end

end Papers.arxiv_2605_03285

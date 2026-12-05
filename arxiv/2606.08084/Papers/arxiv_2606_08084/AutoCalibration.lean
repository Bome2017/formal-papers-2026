module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selim Gatti, "Assessing model calibration
   with boosting trees", arXiv:2606.08084v2, https://arxiv.org/abs/2606.08084. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08084.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Auto-Calibration Characterizations and Orthogonality

Formalization of the auto-calibration theory from Section 2.3 and Section 3.4 of Selim Gatti,
*Assessing model calibration with boosting trees* (`arXiv:2606.08084v2`, 2026), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08084.comap_comp_le`: `σ(μhat ∘ X) ≤ σ(X)` for measurable `μhat`.
* `Papers.arxiv_2606_08084.IsCalibrated.isAutoCalibrated`: strong calibration implies
  auto-calibration via the tower property of conditional expectation.
* `Papers.arxiv_2606_08084.IsAutoCalibrated.integrable_comp`,
  `Papers.arxiv_2606_08084.IsAutoCalibrated.memLp_comp`: integrability and `L^p` / `L^2`
  inheritance of `μhat ∘ X`.
* `Papers.arxiv_2606_08084.isAutoCalibrated_iff_setIntegral`,
  `Papers.arxiv_2606_08084.isAutoCalibrated_iff_setIntegral_preimage`: set-integral
  characterizations over `σ(μhat ∘ X)` and Borel preimages.
* `Papers.arxiv_2606_08084.IsAutoCalibrated.setIntegral_Icc`,
  `Papers.arxiv_2606_08084.IsAutoCalibrated.setIntegral_ereal_Icc`,
  `Papers.arxiv_2606_08084.IsAutoCalibrated.integral_eq`,
  `Papers.arxiv_2606_08084.IsAutoCalibrated.setIntegral_eq_singleton`: interval
  unbiasedness, global unbiasedness, and cohort self-financing identities.
* `Papers.arxiv_2606_08084.isAutoCalibrated_iff_setIntegral_Iic`,
  `Papers.arxiv_2606_08084.isAutoCalibrated_iff_setIntegral_Ici`: lower- and upper-tail
  interval characterizations via the `π`-`λ` theorem and dominated convergence.
* `Papers.arxiv_2606_08084.integral_sub_mul_eq_zero_of_isAutoCalibrated`,
  `Papers.arxiv_2606_08084.isAutoCalibrated_iff_integral_mul_of_integrable`,
  `Papers.arxiv_2606_08084.isAutoCalibrated_iff_integral_mul_integrable`: `L^1`
  test-function characterizations of auto-calibration.
* `Papers.arxiv_2606_08084.isAutoCalibrated_iff_integral_mul`,
  `Papers.arxiv_2606_08084.isAutoCalibrated_iff_integral_mul_unguarded`: `L^2`
  orthogonality characterizations of auto-calibration.
* `Papers.arxiv_2606_08084.isAutoCalibrated_iff_of_map_eq`: law-invariance of
  auto-calibration under equal joint distributions of `(Y, X)`.

## Source correspondence

* Section 2.3 (`Manuscript.tex:247-296`):
  * Definition 2.3 and strong calibration implies
    auto-calibration (`Manuscript.tex:247-263`): `comap_comp_le`,
    `IsCalibrated.isAutoCalibrated`.
  * Equation `cond exp auto calibration` (`Manuscript.tex:265-268`):
    `isAutoCalibrated_iff_setIntegral`, `isAutoCalibrated_iff_setIntegral_preimage`.
  * Interval unbiasedness & global/cohort identities (`Manuscript.tex:270-282`):
    `IsAutoCalibrated.setIntegral_Icc`, `IsAutoCalibrated.setIntegral_ereal_Icc`,
    `IsAutoCalibrated.integral_eq`, `IsAutoCalibrated.setIntegral_eq_singleton`.
  * Proposition 2.4 (`\label{prop equiv auto-cal}`, `Manuscript.tex:288-296`):
    `integral_sub_mul_eq_zero_of_isAutoCalibrated`,
    `isAutoCalibrated_iff_integral_mul_of_integrable`,
    `isAutoCalibrated_iff_integral_mul_integrable`, `isAutoCalibrated_iff_integral_mul`,
    `isAutoCalibrated_iff_integral_mul_unguarded`.
* Section 3.4 (`Manuscript.tex:754-775`): `isAutoCalibrated_iff_setIntegral_Iic`,
  `isAutoCalibrated_iff_setIntegral_Ici`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_08084

section AutoCalibrationTheory

variable {Ω 𝓧 : Type*} [mΩ : MeasurableSpace Ω] [m𝓧 : MeasurableSpace 𝓧]
variable {P : Measure Ω} {X : Ω → 𝓧} {Y : Ω → ℝ} {μhat : 𝓧 → ℝ}

omit mΩ in
/-- If `μhat` is measurable, then `σ(μhat ∘ X)` is a sub-`σ`-algebra of `σ(X)`. -/
theorem comap_comp_le (hμ : Measurable μhat) :
    MeasurableSpace.comap (μhat ∘ X) inferInstance ≤ m𝓧.comap X := by
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hμ.comap_le

omit mΩ m𝓧 in
private theorem stronglyMeasurable_comap_comp (μhat : 𝓧 → ℝ) (X : Ω → 𝓧) :
    StronglyMeasurable[MeasurableSpace.comap (μhat ∘ X) inferInstance] (fun ω ↦ μhat (X ω)) :=
  (Measurable.of_comap_le le_rfl).stronglyMeasurable

/-- Calibration implies auto-calibration via the tower property of conditional expectation. -/
theorem IsCalibrated.isAutoCalibrated [IsFiniteMeasure P] (hX : Measurable X)
    (hcal : IsCalibrated P X Y μhat) :
    IsAutoCalibrated P X Y μhat := by
  have hμ : Measurable μhat := hcal.measurable
  have hm₁₂ : MeasurableSpace.comap (μhat ∘ X) inferInstance ≤ m𝓧.comap X := comap_comp_le hμ
  have hm₂ : m𝓧.comap X ≤ mΩ := hX.comap_le
  have hm₁ : MeasurableSpace.comap (μhat ∘ X) inferInstance ≤ mΩ := hm₁₂.trans hm₂
  have hint : Integrable (fun ω ↦ μhat (X ω)) P :=
    integrable_condExp.congr hcal.ae_eq_condExp.symm
  have hce :
      P[fun ω ↦ μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] =
        fun ω ↦ μhat (X ω) :=
    condExp_of_stronglyMeasurable hm₁ (stronglyMeasurable_comap_comp μhat X) hint
  have hae₁ :
      P[fun ω ↦ μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] =ᵐ[P]
        P[P[Y | m𝓧.comap X] | MeasurableSpace.comap (μhat ∘ X) inferInstance] :=
    condExp_congr_ae hcal.ae_eq_condExp
  have hae₂ :
      P[P[Y | m𝓧.comap X] | MeasurableSpace.comap (μhat ∘ X) inferInstance] =ᵐ[P]
        P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance] :=
    condExp_condExp_of_le hm₁₂ hm₂
  refine isAutoCalibrated_iff.mpr ⟨inferInstance, hX, hcal.integrable_Y, hμ, ?_⟩
  have h1 := hae₁.trans hae₂
  rw [hce] at h1
  exact h1

/-- If `μhat` is auto-calibrated, then `μhat ∘ X` is `P`-integrable. -/
theorem IsAutoCalibrated.integrable_comp (h : IsAutoCalibrated P X Y μhat) :
    Integrable (μhat ∘ X) P :=
  integrable_condExp.congr h.ae_eq_condExp.symm

/-- If `μhat` is auto-calibrated and `Y ∈ L^p(P)` for `1 ≤ p`, then `μhat ∘ X ∈ L^p(P)`. -/
theorem IsAutoCalibrated.memLp_comp_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsAutoCalibrated P X Y μhat) (hY : MemLp Y p P) :
    MemLp (μhat ∘ X) p P :=
  (hY.condExp hp).ae_eq h.ae_eq_condExp.symm

/-- If `μhat` is auto-calibrated and `Y ∈ L^2(P)`, then `μhat ∘ X ∈ L^2(P)`. -/
theorem IsAutoCalibrated.memLp_comp (h : IsAutoCalibrated P X Y μhat) (hY : MemLp Y 2 P) :
    MemLp (μhat ∘ X) 2 P :=
  h.memLp_comp_of_one_le (by norm_num) hY

/-- Set-integral identity on every `σ(μhat ∘ X)`-measurable set for an auto-calibrated
regression function. -/
theorem IsAutoCalibrated.setIntegral_eq [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) (h : IsAutoCalibrated P X Y μhat) {S : Set Ω}
    (hS : MeasurableSet[MeasurableSpace.comap (μhat ∘ X) inferInstance] S) :
    ∫ ω in S, Y ω ∂P = ∫ ω in S, μhat (X ω) ∂P := by
  have hm₁ : MeasurableSpace.comap (μhat ∘ X) inferInstance ≤ mΩ :=
    (h.measurable.comp hX).comap_le
  have h1 := setIntegral_condExp hm₁ hY hS
  have h2 :
      ∫ ω in S, P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance] ω ∂P =
        ∫ ω in S, μhat (X ω) ∂P :=
    setIntegral_congr_ae (hm₁ S hS) (h.ae_eq_condExp.symm.mono fun _ hω _ ↦ hω)
  exact h1.symm.trans h2

/-- Set-integral identity on every Borel preimage `(μhat ∘ X) ⁻¹' B` for an auto-calibrated
regression function. -/
theorem IsAutoCalibrated.setIntegral_preimage_eq [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) (h : IsAutoCalibrated P X Y μhat) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ ω in (μhat ∘ X) ⁻¹' B, Y ω ∂P = ∫ ω in (μhat ∘ X) ⁻¹' B, μhat (X ω) ∂P :=
  h.setIntegral_eq hX hY ⟨B, hB, rfl⟩

/-- Measure-theoretic characterization of auto-calibration via set integrals over
`σ(μhat ∘ X)`. -/
theorem isAutoCalibrated_iff_setIntegral [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsAutoCalibrated P X Y μhat ↔
      Measurable μhat ∧ Integrable (μhat ∘ X) P ∧
        ∀ S : Set Ω, MeasurableSet[MeasurableSpace.comap (μhat ∘ X) inferInstance] S →
          ∫ ω in S, Y ω ∂P = ∫ ω in S, μhat (X ω) ∂P := by
  refine ⟨fun h ↦ ⟨h.measurable, h.integrable_comp, fun S hS ↦ h.setIntegral_eq hX hY hS⟩, ?_⟩
  rintro ⟨hμ, hint, heq⟩
  have hm₁ : MeasurableSpace.comap (μhat ∘ X) inferInstance ≤ mΩ := (hμ.comp hX).comap_le
  refine isAutoCalibrated_iff.mpr ⟨inferInstance, hX, hY, hμ, ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₁ hY
    (fun s _ _ ↦ hint.integrableOn)
    (fun s hs _ ↦ (heq s hs).symm)
    (stronglyMeasurable_comap_comp μhat X).aestronglyMeasurable

/-- Characterization of auto-calibration via set integrals over Borel preimages of `μhat ∘ X`. -/
theorem isAutoCalibrated_iff_setIntegral_preimage [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsAutoCalibrated P X Y μhat ↔
      Measurable μhat ∧ Integrable (μhat ∘ X) P ∧
        ∀ B : Set ℝ, MeasurableSet B →
          ∫ ω in (μhat ∘ X) ⁻¹' B, Y ω ∂P = ∫ ω in (μhat ∘ X) ⁻¹' B, μhat (X ω) ∂P := by
  rw [isAutoCalibrated_iff_setIntegral hX hY]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hS B hB
    exact hS ((μhat ∘ X) ⁻¹' B) ⟨B, hB, rfl⟩
  · rintro hB S ⟨B, hB', rfl⟩
    exact hB B hB'

/-- Interval unbiasedness of an auto-calibrated regression function for finite endpoints. -/
theorem IsAutoCalibrated.setIntegral_Icc [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) (h : IsAutoCalibrated P X Y μhat) (a b : ℝ) :
    ∫ ω in {ω | a ≤ μhat (X ω) ∧ μhat (X ω) ≤ b}, Y ω ∂P =
      ∫ ω in {ω | a ≤ μhat (X ω) ∧ μhat (X ω) ≤ b}, μhat (X ω) ∂P := by
  simpa [Set.preimage, Set.Icc] using h.setIntegral_preimage_eq hX hY measurableSet_Icc

/-- Interval unbiasedness of an auto-calibrated regression function for extended real endpoints
`a, b ∈ [-∞, +∞]`. -/
theorem IsAutoCalibrated.setIntegral_ereal_Icc [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) (h : IsAutoCalibrated P X Y μhat) (a b : EReal) :
    ∫ ω in {ω | a ≤ (μhat (X ω) : EReal) ∧ (μhat (X ω) : EReal) ≤ b}, Y ω ∂P =
      ∫ ω in {ω | a ≤ (μhat (X ω) : EReal) ∧ (μhat (X ω) : EReal) ≤ b}, μhat (X ω) ∂P := by
  have hB : MeasurableSet ((fun y : ℝ ↦ (y : EReal)) ⁻¹' Icc a b) :=
    measurable_coe_real_ereal measurableSet_Icc
  simpa [Set.preimage, Set.Icc] using h.setIntegral_preimage_eq hX hY hB

/-- Global unbiasedness `𝔼[Y] = 𝔼[μhat(X)]` of an auto-calibrated regression function. -/
theorem IsAutoCalibrated.integral_eq [IsFiniteMeasure P] (hX : Measurable X)
    (h : IsAutoCalibrated P X Y μhat) :
    ∫ ω, Y ω ∂P = ∫ ω, μhat (X ω) ∂P := by
  have hm₁ : MeasurableSpace.comap (μhat ∘ X) inferInstance ≤ mΩ :=
    (h.measurable.comp hX).comap_le
  calc
    ∫ ω, Y ω ∂P = ∫ ω, P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance] ω ∂P :=
      (integral_condExp hm₁).symm
    _ = ∫ ω, μhat (X ω) ∂P := integral_congr_ae h.ae_eq_condExp.symm

/-- Cohort self-financing identity: on `{ω | μhat(X ω) = m}`, the response integral equals
`m * P {ω | μhat(X ω) = m}`. -/
theorem IsAutoCalibrated.setIntegral_eq_singleton [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) (h : IsAutoCalibrated P X Y μhat) (m : ℝ) :
    ∫ ω in {ω | μhat (X ω) = m}, Y ω ∂P = m * P.real {ω | μhat (X ω) = m} := by
  have hS : MeasurableSet {ω | μhat (X ω) = m} :=
    (h.measurable.comp hX) (measurableSet_singleton m)
  have h1 :
      ∫ ω in {ω | μhat (X ω) = m}, Y ω ∂P = ∫ ω in {ω | μhat (X ω) = m}, μhat (X ω) ∂P := by
    simpa [Set.preimage, Set.mem_singleton_iff] using
      h.setIntegral_preimage_eq hX hY (measurableSet_singleton m)
  have h2 : ∫ ω in {ω | μhat (X ω) = m}, μhat (X ω) ∂P = ∫ _ in {ω | μhat (X ω) = m}, m ∂P :=
    setIntegral_congr_fun hS fun _ hω ↦ hω
  rw [h1, h2, setIntegral_const, smul_eq_mul, mul_comm]

omit m𝓧 in
private theorem integral_eq_of_tendsto_setIntegral
    (hμX_meas : Measurable (μhat ∘ X)) (hY : Integrable Y P) (hint : Integrable (μhat ∘ X) P)
    {s : ℕ → Set ℝ} (hs_meas : ∀ n, MeasurableSet (s n))
    (hs_cov : ∀ ω, ∀ᶠ n in atTop, μhat (X ω) ∈ s n)
    (heq : ∀ n, ∫ ω in (μhat ∘ X) ⁻¹' s n, Y ω ∂P =
      ∫ ω in (μhat ∘ X) ⁻¹' s n, μhat (X ω) ∂P) :
    ∫ ω, Y ω ∂P = ∫ ω, μhat (X ω) ∂P := by
  have hlim (f : Ω → ℝ) (hf : Integrable f P) :
      Tendsto (fun n ↦ ∫ ω in (μhat ∘ X) ⁻¹' s n, f ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) := by
    let F : ℕ → Ω → ℝ := fun n ↦ ((μhat ∘ X) ⁻¹' s n).indicator f
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) P := fun n ↦
      hf.aestronglyMeasurable.indicator (hμX_meas (hs_meas n))
    have h_bound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ ‖f ω‖ := fun n ↦
      Filter.Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self f ω
    have h_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (f ω)) := by
      filter_upwards with ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs_cov ω] with n hn
      have hmem : ω ∈ (μhat ∘ X) ⁻¹' s n := hn
      exact (Set.indicator_of_mem hmem f).symm
    have ht := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖) hF_meas hf.norm
      h_bound h_lim
    refine ht.congr fun n ↦ ?_
    exact integral_indicator (hμX_meas (hs_meas n))
  exact tendsto_nhds_unique (hlim Y hY) ((hlim (μhat ∘ X) hint).congr fun n ↦ (heq n).symm)

omit m𝓧 in
private theorem setIntegral_preimage_eq_of_generateFrom
    (hμX_meas : Measurable (μhat ∘ X)) (hY : Integrable Y P) (hint : Integrable (μhat ∘ X) P)
    {S : Set (Set ℝ)} (h_eq : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom S)
    (h_inter : IsPiSystem S)
    (h_univ : ∫ ω, Y ω ∂P = ∫ ω, μhat (X ω) ∂P)
    (h_basic : ∀ B ∈ S,
      ∫ ω in (μhat ∘ X) ⁻¹' B, Y ω ∂P = ∫ ω in (μhat ∘ X) ⁻¹' B, μhat (X ω) ∂P) :
    ∀ B : Set ℝ, MeasurableSet B →
      ∫ ω in (μhat ∘ X) ⁻¹' B, Y ω ∂P = ∫ ω in (μhat ∘ X) ⁻¹' B, μhat (X ω) ∂P := by
  intro B hB
  refine MeasurableSpace.induction_on_inter h_eq h_inter ?_ ?_ ?_ ?_ B hB
  · simp
  · intro t ht
    exact h_basic t ht
  · intro t ht ht_eq
    have hmt : MeasurableSet ((μhat ∘ X) ⁻¹' t) := hμX_meas ht
    have hint' : Integrable (fun ω ↦ μhat (X ω)) P := hint
    rw [Set.preimage_compl, setIntegral_compl hmt hY, setIntegral_compl hmt hint',
      h_univ, ht_eq]
  · intro f hdisj hf_meas ih
    have hA_meas : ∀ i, MeasurableSet ((μhat ∘ X) ⁻¹' f i) := fun i ↦ hμX_meas (hf_meas i)
    have hA_disj : Pairwise (Function.onFun Disjoint fun i ↦ (μhat ∘ X) ⁻¹' f i) :=
      fun _ _ hij ↦ (hdisj hij).preimage (μhat ∘ X)
    have hint' : Integrable (fun ω ↦ μhat (X ω)) P := hint
    rw [Set.preimage_iUnion,
      integral_iUnion hA_meas hA_disj hY.integrableOn,
      integral_iUnion hA_meas hA_disj hint'.integrableOn]
    exact tsum_congr ih

/-- Equivalence of auto-calibration with lower-tail set-integral equality on
`{ω | μhat(X ω) ≤ t}` for all `t : ℝ`. -/
theorem isAutoCalibrated_iff_setIntegral_Iic [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsAutoCalibrated P X Y μhat ↔
      Measurable μhat ∧ Integrable (μhat ∘ X) P ∧
        ∀ t : ℝ,
          ∫ ω in {ω | μhat (X ω) ≤ t}, Y ω ∂P =
            ∫ ω in {ω | μhat (X ω) ≤ t}, μhat (X ω) ∂P := by
  rw [isAutoCalibrated_iff_setIntegral_preimage hX hY]
  refine and_congr_right fun hμ ↦ and_congr_right fun hint ↦ ⟨?_, ?_⟩
  · intro hB t
    simpa [Set.preimage, Set.Iic] using hB (Iic t) measurableSet_Iic
  · intro hIic
    have hμX : Measurable (μhat ∘ X) := hμ.comp hX
    have hcov : ∀ ω, ∀ᶠ n : ℕ in atTop, μhat (X ω) ∈ Iic (n : ℝ) := by
      intro ω
      obtain ⟨N, hN⟩ := exists_nat_ge (μhat (X ω))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      exact hN.trans (Nat.cast_le.mpr hn)
    have h_univ : ∫ ω, Y ω ∂P = ∫ ω, μhat (X ω) ∂P :=
      integral_eq_of_tendsto_setIntegral hμX hY hint (fun _ ↦ measurableSet_Iic) hcov
        (fun n ↦ hIic (n : ℝ))
    refine setIntegral_preimage_eq_of_generateFrom hμX hY hint
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic h_univ ?_
    rintro _ ⟨t, rfl⟩
    exact hIic t

/-- Equivalence of auto-calibration with upper-tail set-integral equality on
`{ω | t ≤ μhat(X ω)}` for all `t : ℝ`. -/
theorem isAutoCalibrated_iff_setIntegral_Ici [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsAutoCalibrated P X Y μhat ↔
      Measurable μhat ∧ Integrable (μhat ∘ X) P ∧
        ∀ t : ℝ,
          ∫ ω in {ω | t ≤ μhat (X ω)}, Y ω ∂P =
            ∫ ω in {ω | t ≤ μhat (X ω)}, μhat (X ω) ∂P := by
  rw [isAutoCalibrated_iff_setIntegral_preimage hX hY]
  refine and_congr_right fun hμ ↦ and_congr_right fun hint ↦ ⟨?_, ?_⟩
  · intro hB t
    simpa [Set.preimage, Set.Ici] using hB (Ici t) measurableSet_Ici
  · intro hIci
    have hμX : Measurable (μhat ∘ X) := hμ.comp hX
    have hcov : ∀ ω, ∀ᶠ n : ℕ in atTop, μhat (X ω) ∈ Ici (-(n : ℝ)) := by
      intro ω
      obtain ⟨N, hN⟩ := exists_nat_ge (-μhat (X ω))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hle : (-μhat (X ω)) ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      exact neg_le.mp hle
    have h_univ : ∫ ω, Y ω ∂P = ∫ ω, μhat (X ω) ∂P :=
      integral_eq_of_tendsto_setIntegral hμX hY hint (fun _ ↦ measurableSet_Ici) hcov
        (fun n ↦ hIci (-(n : ℝ)))
    refine setIntegral_preimage_eq_of_generateFrom hμX hY hint
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)) isPiSystem_Ici h_univ ?_
    rintro _ ⟨t, rfl⟩
    exact hIci t

/-- Orthogonality of auto-calibrated residuals `(Y - μhat(X))` to any measurable function
`h(μhat(X))` whose product `(Y - μhat(X)) * h(μhat(X))` is integrable (proved via bounded
truncation and dominated convergence without requiring `h(μhat(X)) ∈ L^2`). -/
theorem integral_sub_mul_eq_zero_of_isAutoCalibrated [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) (hcal : IsAutoCalibrated P X Y μhat) {h : ℝ → ℝ} (hh : Measurable h)
    (hint : Integrable (fun ω ↦ (Y ω - μhat (X ω)) * h (μhat (X ω))) P) :
    ∫ ω, (Y ω - μhat (X ω)) * h (μhat (X ω)) ∂P = 0 := by
  have hm₁ : MeasurableSpace.comap (μhat ∘ X) inferInstance ≤ mΩ :=
    (hcal.measurable.comp hX).comap_le
  have hμX_int : Integrable (fun ω ↦ μhat (X ω)) P := hcal.integrable_comp
  have hres_int : Integrable (fun ω ↦ Y ω - μhat (X ω)) P := hY.sub hμX_int
  have hres_ce :
      P[fun ω ↦ Y ω - μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] =ᵐ[P] 0 := by
    have hsub := condExp_sub hY hμX_int (MeasurableSpace.comap (μhat ∘ X) inferInstance)
    have hμce :
        P[fun ω ↦ μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] =
          fun ω ↦ μhat (X ω) :=
      condExp_of_stronglyMeasurable hm₁ (stronglyMeasurable_comap_comp μhat X) hμX_int
    filter_upwards [hsub, hcal.ae_eq_condExp] with ω hω₁ hω₂
    have hω₁' :
        P[fun ω ↦ Y ω - μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] ω =
          P[Y | MeasurableSpace.comap (μhat ∘ X) inferInstance] ω -
            P[fun ω ↦ μhat (X ω) | MeasurableSpace.comap (μhat ∘ X) inferInstance] ω := hω₁
    rw [Pi.zero_apply, hω₁', hμce]
    dsimp only
    rw [hω₂, sub_self]
  let htrunc : ℕ → ℝ → ℝ := fun n y ↦ if |h y| ≤ (n : ℝ) then h y else 0
  let F : ℕ → Ω → ℝ := fun n ω ↦ (Y ω - μhat (X ω)) * htrunc n (μhat (X ω))
  have htn_meas : ∀ n, Measurable (htrunc n) := fun n ↦
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hh) measurable_const)
      hh measurable_const
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) P := fun n ↦
    hres_int.aestronglyMeasurable.mul
      ((htn_meas n).comp (hcal.measurable.comp hX)).aestronglyMeasurable
  have hF_zero : ∀ n, ∫ ω, F n ω ∂P = 0 := by
    intro n
    have hsm :
        StronglyMeasurable[MeasurableSpace.comap (μhat ∘ X) inferInstance]
          (fun ω ↦ htrunc n (μhat (X ω))) :=
      ((htn_meas n).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hbound : ∀ᵐ ω ∂P, ‖htrunc n (μhat (X ω))‖ ≤ (n : ℝ) := by
      filter_upwards with ω
      dsimp only [htrunc]
      split_ifs with hle
      · simpa [Real.norm_eq_abs] using hle
      · simp
    have hpull := condExp_stronglyMeasurable_mul_of_bound hm₁ hsm hres_int (n : ℝ) hbound
    have hce_zero :
        P[fun ω ↦ htrunc n (μhat (X ω)) * (Y ω - μhat (X ω)) |
          MeasurableSpace.comap (μhat ∘ X) inferInstance] =ᵐ[P] 0 := by
      filter_upwards [hpull, hres_ce] with ω hω₁ hω₂
      have hω₁' :
          P[fun ω ↦ htrunc n (μhat (X ω)) * (Y ω - μhat (X ω)) |
              MeasurableSpace.comap (μhat ∘ X) inferInstance] ω =
            htrunc n (μhat (X ω)) *
              P[fun ω ↦ Y ω - μhat (X ω) |
                MeasurableSpace.comap (μhat ∘ X) inferInstance] ω := hω₁
      rw [hω₁', hω₂, Pi.zero_apply, mul_zero]
    calc
      ∫ ω, F n ω ∂P
          = ∫ ω, htrunc n (μhat (X ω)) * (Y ω - μhat (X ω)) ∂P := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            exact mul_comm _ _
      _ = ∫ ω, P[fun ω ↦ htrunc n (μhat (X ω)) * (Y ω - μhat (X ω)) |
            MeasurableSpace.comap (μhat ∘ X) inferInstance] ω ∂P :=
            (integral_condExp hm₁).symm
      _ = 0 := by
            rw [integral_congr_ae hce_zero]
            simp
  have hF_bound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ ‖(Y ω - μhat (X ω)) * h (μhat (X ω))‖ := by
    intro n
    filter_upwards with ω
    simp only [F, htrunc, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    split_ifs
    · exact le_rfl
    · simp
  have hF_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ F n ω) atTop (𝓝 ((Y ω - μhat (X ω)) * h (μhat (X ω)))) := by
    filter_upwards with ω
    obtain ⟨N, hN⟩ := exists_nat_ge |h (μhat (X ω))|
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hle : |h (μhat (X ω))| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    simp [F, htrunc, hle]
  have ht := tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖(Y ω - μhat (X ω)) * h (μhat (X ω))‖) hF_meas hint.norm hF_bound hF_lim
  exact tendsto_nhds_unique (ht.congr' (Filter.Eventually.of_forall fun n ↦ hF_zero n))
    tendsto_const_nhds

private theorem memLp_comp_of_forall_integral_mul_eq_zero [IsFiniteMeasure P]
    (hX : Measurable X) (hY : MemLp Y 2 P) (hμ : Measurable μhat)
    (h_orth : ∀ h : ℝ → ℝ, Measurable h → MemLp (fun ω ↦ h (μhat (X ω))) 2 P →
      ∫ ω, (Y ω - μhat (X ω)) * h (μhat (X ω)) ∂P = 0) :
    MemLp (μhat ∘ X) 2 P := by
  let trunc : ℕ → ℝ → ℝ := fun n y ↦ if |y| ≤ (n : ℝ) then y else 0
  have htrunc_meas : ∀ n, Measurable (trunc n) := fun n ↦
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const
  have hμX : Measurable (μhat ∘ X) := hμ.comp hX
  have h_sq_le : ∀ n : ℕ,
      ∫ ω, (trunc n (μhat (X ω))) ^ 2 ∂P ≤ ∫ ω, (Y ω) ^ 2 ∂P := by
    intro n
    let g : Ω → ℝ := fun ω ↦ trunc n (μhat (X ω))
    have hg_meas : Measurable g := (htrunc_meas n).comp hμX
    have hg_bound : ∀ ω, ‖g ω‖ ≤ (n : ℝ) := by
      intro ω
      dsimp only [g, trunc]
      split_ifs with hle
      · simpa [Real.norm_eq_abs] using hle
      · simp
    have hg_L2 : MemLp g 2 P :=
      MemLp.of_bound hg_meas.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall hg_bound)
    have h_zero : ∫ ω, (Y ω - μhat (X ω)) * g ω ∂P = 0 :=
      h_orth (trunc n) (htrunc_meas n) hg_L2
    have h_eq_sub :
        (fun ω ↦ (Y ω - μhat (X ω)) * g ω) = fun ω ↦ Y ω * g ω - (g ω) ^ 2 := by
      ext ω
      dsimp only [g, trunc]
      split_ifs <;> ring
    have hYg_int : Integrable (fun ω ↦ Y ω * g ω) P := by
      have h1 := (hY.integrable one_le_two).bdd_mul hg_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hg_bound)
      refine h1.congr (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
    have hg2_int : Integrable (fun ω ↦ (g ω) ^ 2) P := hg_L2.integrable_sq
    rw [h_eq_sub, integral_sub hYg_int hg2_int, sub_eq_zero] at h_zero
    have h_pt : ∀ ω, 2 * (Y ω * g ω) ≤ (Y ω) ^ 2 + (g ω) ^ 2 := fun ω ↦ by
      linarith [sq_nonneg (Y ω - g ω)]
    have h_sum_int : Integrable (fun ω ↦ (Y ω) ^ 2 + (g ω) ^ 2) P :=
      hY.integrable_sq.add hg2_int
    have h_int_le := integral_mono (hYg_int.const_mul 2) h_sum_int h_pt
    rw [integral_const_mul, integral_add hY.integrable_sq hg2_int, h_zero] at h_int_le
    linarith
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal ((trunc n (μhat (X ω))) ^ 2)
  have hf_meas : ∀ n, AEMeasurable (f n) P := fun n ↦
    (((htrunc_meas n).comp hμX).pow_const 2).ennreal_ofReal.aemeasurable
  have hf_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ f n ω := by
    filter_upwards with ω n m hnm
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [trunc]
    split_ifs with hn hm hm
    · exact le_rfl
    · exfalso
      exact hm (hn.trans (Nat.cast_le.mpr hnm))
    · simp [sq_nonneg]
    · simp
  have hf_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ f n ω) atTop (𝓝 (ENNReal.ofReal ((μhat (X ω)) ^ 2))) := by
    filter_upwards with ω
    obtain ⟨N, hN⟩ := exists_nat_ge |μhat (X ω)|
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hle : |μhat (X ω)| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    simp [f, trunc, hle]
  have ht := lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_lim
  have h_le_bound :
      ∫⁻ ω, ENNReal.ofReal ((μhat (X ω)) ^ 2) ∂P ≤ ENNReal.ofReal (∫ ω, (Y ω) ^ 2 ∂P) := by
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ ?_)
    have hg_meas : AEStronglyMeasurable (fun ω ↦ trunc n (μhat (X ω))) P :=
      ((htrunc_meas n).comp hμX).aestronglyMeasurable
    have hg_L2 : MemLp (fun ω ↦ trunc n (μhat (X ω))) 2 P :=
      MemLp.of_bound hg_meas (n : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [trunc]
        split_ifs with hle
        · simpa [Real.norm_eq_abs] using hle
        · simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hg_L2.integrable_sq
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h_sq_le n)
  have h_ne_top : ∫⁻ ω, ENNReal.ofReal ((μhat (X ω)) ^ 2) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_le_bound
  have hsq_int : Integrable (fun ω ↦ (μhat (X ω)) ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hμX.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)).mp h_ne_top
  exact (memLp_two_iff_integrable_sq hμX.aestronglyMeasurable).mpr hsq_int

/-- `L^2` orthogonality characterization of auto-calibration: under `Y ∈ L^2(P)`, `μhat` is
auto-calibrated if and only if `𝔼[(Y - μhat(X)) h(μhat(X))] = 0` for all measurable `h` with
`h(μhat(X)) ∈ L^2(P)`. -/
theorem isAutoCalibrated_iff_integral_mul_unguarded [IsFiniteMeasure P] (hX : Measurable X)
    (hY : MemLp Y 2 P) :
    IsAutoCalibrated P X Y μhat ↔
      Measurable μhat ∧
        ∀ h : ℝ → ℝ, Measurable h → MemLp (fun ω ↦ h (μhat (X ω))) 2 P →
          ∫ ω, (Y ω - μhat (X ω)) * h (μhat (X ω)) ∂P = 0 := by
  constructor
  · intro hcal
    refine ⟨hcal.measurable, fun h hh hhL2 ↦ ?_⟩
    have hres_L2 : MemLp (fun ω ↦ Y ω - μhat (X ω)) 2 P := hY.sub (hcal.memLp_comp hY)
    have hint : Integrable (fun ω ↦ (Y ω - μhat (X ω)) * h (μhat (X ω))) P :=
      hres_L2.integrable_mul hhL2
    exact integral_sub_mul_eq_zero_of_isAutoCalibrated hX (hY.integrable one_le_two) hcal hh hint
  · rintro ⟨hμ, h_orth⟩
    have hμX_L2 : MemLp (μhat ∘ X) 2 P :=
      memLp_comp_of_forall_integral_mul_eq_zero hX hY hμ h_orth
    have hμX_int : Integrable (μhat ∘ X) P := hμX_L2.integrable one_le_two
    have hμX_int' : Integrable (fun ω ↦ μhat (X ω)) P := hμX_int
    have hY_int : Integrable Y P := hY.integrable one_le_two
    refine (isAutoCalibrated_iff_setIntegral_preimage hX hY_int).mpr ⟨hμ, hμX_int, ?_⟩
    intro B hB
    let ind : ℝ → ℝ := B.indicator (fun _ ↦ 1)
    have hind_meas : Measurable ind := measurable_const.indicator hB
    have hind_L2 : MemLp (fun ω ↦ ind (μhat (X ω))) 2 P := by
      refine MemLp.of_bound (hind_meas.comp (hμ.comp hX)).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only [ind]
      by_cases hmem : μhat (X ω) ∈ B
      · simp [hmem]
      · simp [hmem]
    have hzero := h_orth ind hind_meas hind_L2
    have h_eq :
        (fun ω ↦ (Y ω - μhat (X ω)) * ind (μhat (X ω))) =
          ((μhat ∘ X) ⁻¹' B).indicator (fun ω ↦ Y ω - μhat (X ω)) := by
      ext ω
      dsimp only [ind]
      by_cases hmem : μhat (X ω) ∈ B
      · simp [hmem]
      · simp [hmem]
    rw [h_eq, integral_indicator ((hμ.comp hX) hB),
      integral_sub hY_int.integrableOn hμX_int'.integrableOn, sub_eq_zero] at hzero
    exact hzero

/-- Guarded version of `isAutoCalibrated_iff_integral_mul_unguarded` explicitly packaging
integrability of `(Y - μhat(X)) * h(μhat(X))`. -/
theorem isAutoCalibrated_iff_integral_mul [IsFiniteMeasure P] (hX : Measurable X)
    (hY : MemLp Y 2 P) :
    IsAutoCalibrated P X Y μhat ↔
      Measurable μhat ∧
        ∀ h : ℝ → ℝ, Measurable h → MemLp (fun ω ↦ h (μhat (X ω))) 2 P →
          Integrable (fun ω ↦ (Y ω - μhat (X ω)) * h (μhat (X ω))) P ∧
            ∫ ω, (Y ω - μhat (X ω)) * h (μhat (X ω)) ∂P = 0 := by
  constructor
  · intro hcal
    refine ⟨hcal.measurable, fun h hh hhL2 ↦ ?_⟩
    have hres_L2 : MemLp (fun ω ↦ Y ω - μhat (X ω)) 2 P := hY.sub (hcal.memLp_comp hY)
    have hint : Integrable (fun ω ↦ (Y ω - μhat (X ω)) * h (μhat (X ω))) P :=
      hres_L2.integrable_mul hhL2
    exact ⟨hint,
      integral_sub_mul_eq_zero_of_isAutoCalibrated hX (hY.integrable one_le_two) hcal hh hint⟩
  · rintro ⟨hμ, h_orth⟩
    exact (isAutoCalibrated_iff_integral_mul_unguarded hX hY).mpr
      ⟨hμ, fun h hh hhL2 ↦ (h_orth h hh hhL2).2⟩

/-- `L¹` test-function characterization of auto-calibration: under finite measure `P`, measurable
`X`, and `Y ∈ L¹(P)`, `μhat` is auto-calibrated for `(Y, X)` if and only if `μhat` is measurable,
`μhat ∘ X ∈ L¹(P)`, and `𝔼[(Y - μhat(X)) h(μhat(X))] = 0` for all measurable `h : ℝ → ℝ` with
`(Y - μhat(X)) * h(μhat(X)) ∈ L¹(P)`. -/
theorem isAutoCalibrated_iff_integral_mul_integrable [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) :
    IsAutoCalibrated P X Y μhat ↔
      Measurable μhat ∧ Integrable (μhat ∘ X) P ∧
        ∀ h : ℝ → ℝ, Measurable h →
          Integrable (fun ω ↦ (Y ω - μhat (X ω)) * h (μhat (X ω))) P →
            ∫ ω, (Y ω - μhat (X ω)) * h (μhat (X ω)) ∂P = 0 := by
  constructor
  · intro hcal
    refine ⟨hcal.measurable, hcal.integrable_comp, fun h hh hint ↦ ?_⟩
    exact integral_sub_mul_eq_zero_of_isAutoCalibrated hX hY hcal hh hint
  · rintro ⟨hμ, hμ_int, h_orth⟩
    have hμ_int' : Integrable (fun ω ↦ μhat (X ω)) P := hμ_int
    refine (isAutoCalibrated_iff_setIntegral_preimage hX hY).mpr ⟨hμ, hμ_int, ?_⟩
    intro B hB
    let ind : ℝ → ℝ := B.indicator (fun _ ↦ 1)
    have hind_meas : Measurable ind := measurable_const.indicator hB
    have h_eq :
        (fun ω ↦ (Y ω - μhat (X ω)) * ind (μhat (X ω))) =
          ((μhat ∘ X) ⁻¹' B).indicator (fun ω ↦ Y ω - μhat (X ω)) := by
      ext ω
      dsimp only [ind]
      by_cases hmem : μhat (X ω) ∈ B <;> simp [hmem]
    have hint_prod : Integrable (fun ω ↦ (Y ω - μhat (X ω)) * ind (μhat (X ω))) P := by
      rw [h_eq]
      exact (hY.sub hμ_int').indicator ((hμ.comp hX) hB)
    have hzero := h_orth ind hind_meas hint_prod
    rw [h_eq, integral_indicator ((hμ.comp hX) hB),
      integral_sub hY.integrableOn hμ_int'.integrableOn, sub_eq_zero] at hzero
    exact hzero

/-- `L¹` test-function characterization of auto-calibration assuming `μhat` is measurable and
`μhat ∘ X ∈ L¹(P)`: `μhat` is auto-calibrated for `(Y, X)` if and only if
`𝔼[(Y - μhat(X)) h(μhat(X))] = 0` for all measurable `h : ℝ → ℝ` with
`(Y - μhat(X)) * h(μhat(X)) ∈ L¹(P)`. -/
theorem isAutoCalibrated_iff_integral_mul_of_integrable [IsFiniteMeasure P] (hX : Measurable X)
    (hY : Integrable Y P) (hμ : Measurable μhat) (hμ_int : Integrable (μhat ∘ X) P) :
    IsAutoCalibrated P X Y μhat ↔
      ∀ h : ℝ → ℝ, Measurable h →
        Integrable (fun ω ↦ (Y ω - μhat (X ω)) * h (μhat (X ω))) P →
          ∫ ω, (Y ω - μhat (X ω)) * h (μhat (X ω)) ∂P = 0 := by
  rw [isAutoCalibrated_iff_integral_mul_integrable hX hY]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hμ, hμ_int, h⟩⟩

/-- Law-invariance of auto-calibration: if `(Y₁, X₁)` under `P₁` and `(Y₂, X₂)` under `P₂` have
equal pushforward laws, then `μhat` is auto-calibrated for `(Y₁, X₁)` iff it is auto-calibrated
for `(Y₂, X₂)`. -/
theorem isAutoCalibrated_iff_of_map_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {X₁ : Ω₁ → 𝓧} {X₂ : Ω₂ → 𝓧} {Y₁ : Ω₁ → ℝ} {Y₂ : Ω₂ → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hmap : P₁.map (fun ω ↦ (Y₁ ω, X₁ ω)) = P₂.map (fun ω ↦ (Y₂ ω, X₂ ω))) :
    IsAutoCalibrated P₁ X₁ Y₁ μhat ↔ IsAutoCalibrated P₂ X₂ Y₂ μhat := by
  by_cases hμ : Measurable μhat
  · have hYX₁ : Measurable (fun ω ↦ (Y₁ ω, X₁ ω)) := hY₁.prodMk hX₁
    have hYX₂ : Measurable (fun ω ↦ (Y₂ ω, X₂ ω)) := hY₂.prodMk hX₂
    have hmapY : P₁.map Y₁ = P₂.map Y₂ := by
      have h := congrArg (Measure.map Prod.fst) hmap
      rw [Measure.map_map measurable_fst hYX₁, Measure.map_map measurable_fst hYX₂] at h
      exact h
    have hmapX : P₁.map X₁ = P₂.map X₂ := by
      have h := congrArg (Measure.map Prod.snd) hmap
      rw [Measure.map_map measurable_snd hYX₁, Measure.map_map measurable_snd hYX₂] at h
      exact h
    have hInt_iff : Integrable Y₁ P₁ ↔ Integrable Y₂ P₂ := by
      have h1 := integrable_map_measure (μ := P₁) (f := Y₁) (g := id)
        aestronglyMeasurable_id hY₁.aemeasurable
      have h2 := integrable_map_measure (μ := P₂) (f := Y₂) (g := id)
        aestronglyMeasurable_id hY₂.aemeasurable
      simp only [Function.id_comp] at h1 h2
      rw [← h1, hmapY, h2]
    by_cases hInt₁ : Integrable Y₁ P₁
    · have hInt₂ : Integrable Y₂ P₂ := hInt_iff.mp hInt₁
      have hInt_comp_iff : Integrable (μhat ∘ X₁) P₁ ↔ Integrable (μhat ∘ X₂) P₂ := by
        rw [← integrable_map_measure hμ.aestronglyMeasurable hX₁.aemeasurable, hmapX,
          integrable_map_measure hμ.aestronglyMeasurable hX₂.aemeasurable]
      have hset_eq : ∀ B : Set ℝ, MeasurableSet B →
          (∫ ω in (μhat ∘ X₁) ⁻¹' B, Y₁ ω ∂P₁ = ∫ ω in (μhat ∘ X₁) ⁻¹' B, μhat (X₁ ω) ∂P₁ ↔
            ∫ ω in (μhat ∘ X₂) ⁻¹' B, Y₂ ω ∂P₂ =
              ∫ ω in (μhat ∘ X₂) ⁻¹' B, μhat (X₂ ω) ∂P₂) := by
        intro B hB
        let Ψ : ℝ × 𝓧 → ℝ := fun p ↦ μhat p.2
        have hΨ : Measurable Ψ := hμ.comp measurable_snd
        have hS : MeasurableSet (Ψ ⁻¹' B) := hΨ hB
        have hY_lhs :
            ∫ ω in (μhat ∘ X₁) ⁻¹' B, Y₁ ω ∂P₁ =
              ∫ p in Ψ ⁻¹' B, p.1 ∂(P₁.map (fun ω ↦ (Y₁ ω, X₁ ω))) := by
          simpa [Set.preimage, Ψ] using
            (setIntegral_map hS measurable_fst.aestronglyMeasurable hYX₁.aemeasurable).symm
        have hY_rhs :
            ∫ ω in (μhat ∘ X₂) ⁻¹' B, Y₂ ω ∂P₂ =
              ∫ p in Ψ ⁻¹' B, p.1 ∂(P₂.map (fun ω ↦ (Y₂ ω, X₂ ω))) := by
          simpa [Set.preimage, Ψ] using
            (setIntegral_map hS measurable_fst.aestronglyMeasurable hYX₂.aemeasurable).symm
        have hμ_lhs :
            ∫ ω in (μhat ∘ X₁) ⁻¹' B, μhat (X₁ ω) ∂P₁ =
              ∫ p in Ψ ⁻¹' B, Ψ p ∂(P₁.map (fun ω ↦ (Y₁ ω, X₁ ω))) := by
          simpa [Set.preimage, Ψ] using
            (setIntegral_map hS hΨ.aestronglyMeasurable hYX₁.aemeasurable).symm
        have hμ_rhs :
            ∫ ω in (μhat ∘ X₂) ⁻¹' B, μhat (X₂ ω) ∂P₂ =
              ∫ p in Ψ ⁻¹' B, Ψ p ∂(P₂.map (fun ω ↦ (Y₂ ω, X₂ ω))) := by
          simpa [Set.preimage, Ψ] using
            (setIntegral_map hS hΨ.aestronglyMeasurable hYX₂.aemeasurable).symm
        rw [hY_lhs, hY_rhs, hμ_lhs, hμ_rhs, hmap]
      rw [isAutoCalibrated_iff_setIntegral_preimage hX₁ hInt₁,
        isAutoCalibrated_iff_setIntegral_preimage hX₂ hInt₂, hInt_comp_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      exact forall₂_congr hset_eq
    · have hInt₂ : ¬ Integrable Y₂ P₂ := fun h ↦ hInt₁ (hInt_iff.mpr h)
      exact iff_of_false (fun h ↦ hInt₁ h.integrable_Y) (fun h ↦ hInt₂ h.integrable_Y)
  · simp [isAutoCalibrated_iff, hμ]

end AutoCalibrationTheory

end Papers.arxiv_2606_08084

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wilkinson, Christopher Ferro,
   "Calibrated Probability Forecast Sequences and Measure-Valued Martingales", arXiv:2606.31621,
   https://arxiv.org/abs/2606.31621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_31621.FixedEvent
public import «Papers».arxiv_2606_31621.RollingEvent
public import «Papers».arxiv_2606_31621.RevisionCore
public import «Papers».arxiv_2606_31621.GaussianCalc
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Counterexamples for Non-Auto-Calibrated Forecast Sequences (Examples 6.1 and 6.2)

This module formalizes Examples 6.1 and 6.2 of Section 6 (`\label{examples}`, lines 593–678) of
Wilkinson and Ferro, *Calibrated Probability Forecast Sequences and Measure-Valued Martingales*
(`arXiv:2606.31621v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Gaussian `CdfFun` helpers**: `gaussianCdf`, strict monotonicity, continuity, quantile inverse
  `quantileCdf (gaussianCdf μ hσ) u = μ + σ * stdNormalQuantile u` on `(0, 1)`, and PIT
  evaluation.
- **Example 6.1 (`smoothedForecast`)**: smoothed Gaussian forecasts
  `F_i(y) = Φ((y - Q_i)/√(n+1-i))` (Eqs. 599–640), forecast-mean recurrence (Eq. 615), explicit
  synthetic PIT formula (Eq. 623), conditional expectation given `A_2, ..., A_i`
  (Eqs. 628, 633, 637), filtration equality `σ(F_1, ..., F_i) = σ(A_2, ..., A_i)`, and failure of
  fixed-event auto-calibration.
- **Example 6.2 (`overdispersedForecast`)**: overdispersed Gaussian forecasts
  `F_i(y) = Φ((y - A_2 - ... - A_i)/(2√(n+1-i)))` (Eqs. 646–677), synthetic PIT formula,
  non-uniformity and mutual independence of the synthetic PITs (Eqs. 658, 663–665),
  point-efficiency `𝔼[Y | A_2, ..., A_i] = ∑_{j=2}^i A_j`, explicit revision
  `R(F_i, F_{i+1})(t)` (Eq. 671), expected revision
  `𝔼[R(F_i, F_{i+1})(t)] = Φ(2√(n+1-i)/√(4n-4i+1) · Φ⁻¹(t)) ≠ t` for `t ≠ 1/2` (Eqs. 675–677),
  and failure of the martingale property and fixed-event auto-calibration.
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ## Section 1: Gaussian Cumulative Distribution Functions -/

/-- The Gaussian cumulative distribution function `y ↦ Φ((y - μ) / σ)` with mean `μ : ℝ` and
standard deviation `σ > 0` as a `CdfFun`. -/
noncomputable def gaussianCdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) : CdfFun where
  toStieltjes :=
    { toFun := fun y ↦ stdNormalCdf ((y - μ) / σ)
      mono' := fun _ _ hab ↦
        monotone_stdNormalCdf (div_le_div_of_nonneg_right (by linarith) hσ.le)
      right_continuous' := fun y ↦
        ((continuous_stdNormalCdf.comp
          ((continuous_id.sub continuous_const).div_const σ)).continuousAt).continuousWithinAt }
  tendsto_atBot := by
    have h1 : Tendsto (fun y : ℝ ↦ (y - μ) * σ⁻¹) atBot atBot :=
      (tendsto_id.atBot_add tendsto_const_nhds).atBot_mul_const (inv_pos.mpr hσ)
    simp only [div_eq_mul_inv, sub_eq_add_neg]
    exact tendsto_stdNormalCdf_atBot.comp h1
  tendsto_atTop := by
    have h1 : Tendsto (fun y : ℝ ↦ (y - μ) * σ⁻¹) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const (inv_pos.mpr hσ)
    simp only [div_eq_mul_inv, sub_eq_add_neg]
    exact tendsto_stdNormalCdf_atTop.comp h1

/-- Evaluation lemma for `gaussianCdf`. -/
@[simp]
theorem gaussianCdf_apply (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    gaussianCdf μ hσ y = stdNormalCdf ((y - μ) / σ) := by
  rw [gaussianCdf]
  rfl

/-- Strict monotonicity of `gaussianCdf μ hσ`. -/
theorem strictMono_gaussianCdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (gaussianCdf μ hσ) := fun _ _ hab ↦
  strictMono_stdNormalCdf (div_lt_div_of_pos_right (by linarith) hσ)

/-- Continuity of `gaussianCdf μ hσ`. -/
theorem continuous_gaussianCdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (gaussianCdf μ hσ) :=
  continuous_stdNormalCdf.comp ((continuous_id.sub continuous_const).div_const σ)

/-- Generalized quantile inverse of `gaussianCdf μ hσ` on `(0, 1)`:
`F⁻¹(u) = μ + σ Φ⁻¹(u)`. -/
theorem quantileCdf_gaussianCdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantileCdf (gaussianCdf μ hσ) u = μ + σ * stdNormalQuantile u := by
  apply (strictMono_gaussianCdf μ hσ).injective
  rw [apply_quantileCdf_eq_of_strictMono_continuous
    (strictMono_gaussianCdf μ hσ) (continuous_gaussianCdf μ hσ) hu, gaussianCdf_apply]
  have harg : ((μ + σ * stdNormalQuantile u) - μ) / σ = stdNormalQuantile u := by
    rw [add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ hσ.ne'
  rw [harg, stdNormalCdf_stdNormalQuantile hu]

/-- Synthetic PIT evaluation against `gaussianCdf μ hσ`. -/
theorem pitZ_gaussianCdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y v : ℝ) :
    pitZ (gaussianCdf μ hσ) y v = stdNormalCdf ((y - μ) / σ) := by
  rw [pitZ_eq_of_continuousAt (continuous_gaussianCdf μ hσ).continuousAt v, gaussianCdf_apply]

private theorem measurable_gaussianCdf_of_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Ω → ℝ} (hμ : Measurable[mΩ] μ) {σ : ℝ} (hσ : 0 < σ) :
    Measurable[mΩ] (fun ω ↦ gaussianCdf (μ ω) hσ) := by
  refine measurable_to_cdfFun fun y ↦ ?_
  have hc : Continuous (fun m : ℝ ↦ stdNormalCdf ((y - m) / σ)) :=
    continuous_stdNormalCdf.comp ((continuous_const.sub continuous_id).div_const σ)
  exact hc.measurable.comp hμ

private lemma stdNormalCdf_mem_Ioo (x : ℝ) : stdNormalCdf x ∈ Ioo (0 : ℝ) 1 :=
  ⟨(stdNormalCdf_nonneg (x - 1)).trans_lt (strictMono_stdNormalCdf (by linarith)),
   (strictMono_stdNormalCdf (by linarith)).trans_le (stdNormalCdf_le_one (x + 1))⟩

private lemma measurable_stdNormalQuantile : Measurable stdNormalQuantile := by
  refine measurable_of_Iic fun x ↦ ?_
  have hpre : stdNormalQuantile ⁻¹' Iic x =
      (Ioo (0 : ℝ) 1 ∩ Iic (stdNormalCdf x)) ∪
        ((Ioo (0 : ℝ) 1)ᶜ ∩ {u : ℝ | Classical.arbitrary ℝ ≤ x}) := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, Set.mem_ofPred_eq]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp only [hu, true_and, not_true_eq_false, false_and, or_false]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hm := monotone_stdNormalCdf h
        rwa [stdNormalCdf_stdNormalQuantile hu] at hm
      · calc stdNormalQuantile u
          _ ≤ stdNormalQuantile (stdNormalCdf x) :=
              strictMonoOn_stdNormalQuantile.monotoneOn hu (stdNormalCdf_mem_Ioo x) h
          _ = x := stdNormalQuantile_stdNormalCdf x
    · simp only [hu, false_and, not_false_eq_true, true_and, false_or]
      have hnex : ¬ ∃ y : ℝ, stdNormalCdf y = u := by
        rintro ⟨y, rfl⟩
        exact hu (stdNormalCdf_mem_Ioo y)
      have hinv : Function.invFun stdNormalCdf u = Classical.arbitrary ℝ := by
        unfold Function.invFun
        simp only [hnex, ↓reduceDIte]
      rw [stdNormalQuantile_apply, hinv]
  rw [hpre]
  refine (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter ?_)
  by_cases hx : Classical.arbitrary ℝ ≤ x <;> simp [hx]

private lemma hasLaw_stdNormalQuantile_comp_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} (hU_meas : Measurable[mΩ] U)
    (hU_law : HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P) :
    HasLaw (fun ω ↦ stdNormalQuantile (U ω)) (gaussianReal 0 1) P := by
  have hqU : Measurable[mΩ] (fun ω ↦ stdNormalQuantile (U ω)) :=
    measurable_stdNormalQuantile.comp hU_meas
  refine ⟨hqU.aemeasurable, ?_⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have h_ae_Ioo : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)), u ∈ Ioo (0 : ℝ) 1 := by
    have hmeas : MeasurableSet {a : ℝ | a ∉ Ioo (0 : ℝ) 1} := measurableSet_Ioo.compl
    rw [ae_iff, Measure.restrict_apply hmeas]
    have hdiff : {a : ℝ | a ∉ Ioo (0 : ℝ) 1} ∩ Ioc (0 : ℝ) 1 = {1} := by
      ext u
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo, mem_Ioc, mem_singleton_iff]
      constructor
      · rintro ⟨hnot, h0, h1⟩
        by_contra hne
        exact hnot ⟨h0, lt_of_le_of_ne h1 hne⟩
      · rintro rfl
        norm_num
    rw [hdiff, Real.volume_singleton]
  have h_ae_eq : (stdNormalQuantile ⁻¹' Iic x : Set ℝ)
      =ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)] Iic (stdNormalCdf x) := by
    filter_upwards [h_ae_Ioo] with u hu
    simp only [mem_preimage, mem_Iic]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm := monotone_stdNormalCdf h
      rwa [stdNormalCdf_stdNormalQuantile hu] at hm
    · calc stdNormalQuantile u
        _ ≤ stdNormalQuantile (stdNormalCdf x) :=
            strictMonoOn_stdNormalQuantile.monotoneOn hu (stdNormalCdf_mem_Ioo x) h
        _ = x := stdNormalQuantile_stdNormalCdf x
  have h_meas_eq : ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) (stdNormalQuantile ⁻¹' Iic x) =
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) (Iic (stdNormalCdf x)) :=
    measure_congr h_ae_eq
  have h_inter : Iic (stdNormalCdf x) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (stdNormalCdf x) := by
    have hmem := stdNormalCdf_mem_Ioo x
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hmem.2.le⟩⟩
  rw [Measure.map_apply (mα := mΩ) hqU measurableSet_Iic,
    show (fun ω ↦ stdNormalQuantile (U ω)) ⁻¹' Iic x = U ⁻¹' (stdNormalQuantile ⁻¹' Iic x) from rfl,
    ← Measure.map_apply (mα := mΩ) hU_meas (measurable_stdNormalQuantile measurableSet_Iic),
    hU_law.map_eq, h_meas_eq, Measure.restrict_apply measurableSet_Iic, h_inter,
    Real.volume_Ioc, sub_zero, ← ProbabilityTheory.ofReal_cdf, ← stdNormalCdf_apply]

private lemma gaussianReal_map_const_mul (μ : ℝ) (v : ℝ≥0) (c : ℝ) :
    (gaussianReal μ v).map (fun x : ℝ ↦ c * x) =
      gaussianReal (c * μ) (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
  have heq : (fun x : ℝ ↦ c * x) = fun x : ℝ ↦ x / c⁻¹ := by
    ext x
    rw [div_inv_eq_mul, mul_comm]
  rw [heq, ProbabilityTheory.gaussianReal_map_div_const]
  congr 1
  · rw [div_inv_eq_mul, mul_comm]
  · ext
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mk]
    rw [div_eq_mul_inv, ← inv_pow, inv_inv]
    ring

private lemma indep_sup_of_indep_sup {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {mA mU Ψ : MeasurableSpace Ω}
    (hmA : mA ≤ mΩ) (hmU : mU ≤ mΩ) (hΨ : Ψ ≤ mΩ)
    (hAΨ : Indep mA Ψ P) (hUΨA : Indep mU (Ψ ⊔ mA) P) :
    Indep (mA ⊔ mU) Ψ P := by
  let p1 : Set (Set Ω) :=
    {S : Set Ω | ∃ E₁ E₂, MeasurableSet[mA] E₁ ∧ MeasurableSet[mU] E₂ ∧ S = E₁ ∩ E₂}
  have hpi1 : IsPiSystem p1 := by
    rintro _ ⟨E₁, E₂, hE₁, hE₂, rfl⟩ _ ⟨F₁, F₂, hF₁, hF₂, rfl⟩ _
    refine ⟨E₁ ∩ F₁, E₂ ∩ F₂, hE₁.inter hF₁, hE₂.inter hF₂, ?_⟩
    ext ω
    simp only [mem_inter_iff]
    tauto
  have hgen1 : mA ⊔ mU ≤ MeasurableSpace.generateFrom p1 := by
    refine sup_le (fun E₁ hE₁ ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨E₁, univ, hE₁, MeasurableSet.univ, by simp⟩)
      (fun E₂ hE₂ ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨univ, E₂, MeasurableSet.univ, hE₂, by simp⟩)
  have hgen1_eq : mA ⊔ mU = MeasurableSpace.generateFrom p1 := by
    refine le_antisymm hgen1 (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨E₁, E₂, hE₁, hE₂, rfl⟩
    exact (le_sup_left (b := mU) E₁ hE₁).inter (le_sup_right (a := mA) E₂ hE₂)
  refine IndepSets.indep (sup_le hmA hmU) hΨ hpi1
    (fun _ hB₁ _ hB₂ _ ↦ MeasurableSet.inter hB₁ hB₂) hgen1_eq
    MeasurableSpace.generateFrom_measurableSet.symm ?_
  rw [IndepSets_iff]
  rintro _ B ⟨E₁, E₂, hE₁, hE₂, rfl⟩ hB
  have hE₁B : MeasurableSet[Ψ ⊔ mA] (E₁ ∩ B) :=
    (le_sup_right (a := Ψ) E₁ hE₁).inter (le_sup_left (b := mA) B hB)
  have hE₁_sup : MeasurableSet[Ψ ⊔ mA] E₁ := le_sup_right (a := Ψ) E₁ hE₁
  have h1 : P (E₂ ∩ (E₁ ∩ B)) = P E₂ * P (E₁ ∩ B) :=
    (Indep_iff _ _ P).mp hUΨA E₂ (E₁ ∩ B) hE₂ hE₁B
  have h2 : P (E₁ ∩ B) = P E₁ * P B := (Indep_iff _ _ P).mp hAΨ E₁ B hE₁ hB
  have h3 : P (E₂ ∩ E₁) = P E₂ * P E₁ := (Indep_iff _ _ P).mp hUΨA E₂ E₁ hE₂ hE₁_sup
  have heq1 : E₁ ∩ E₂ ∩ B = E₂ ∩ (E₁ ∩ B) := by ext ω; simp only [mem_inter_iff]; tauto
  have heq2 : E₁ ∩ E₂ = E₂ ∩ E₁ := inter_comm E₁ E₂
  rw [heq1, h1, h2, heq2, h3, mul_assoc]

private lemma indep_sup_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h₁₂ : Indep m₁ m₂ P) (h₃ : Indep m₃ (m₁ ⊔ m₂) P) :
    Indep m₁ (m₂ ⊔ m₃) P := by
  have hsym := indep_sup_of_indep_sup hm₂ hm₃ hm₁ h₁₂.symm h₃
  exact hsym.symm

private lemma ae_mem_Ioo_of_hasLaw_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {U : Ω → ℝ} (hU_meas : Measurable[mΩ] U)
    (hU_law : HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P) :
    ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff, show {ω | ¬ U ω ∈ Ioo (0 : ℝ) 1} = U ⁻¹' (Ioo (0 : ℝ) 1)ᶜ from rfl,
    ← Measure.map_apply (mα := mΩ) hU_meas measurableSet_Ioo.compl, hU_law.map_eq,
    Measure.restrict_apply measurableSet_Ioo.compl]
  have hdiff : (Ioo (0 : ℝ) 1)ᶜ ∩ Ioc (0 : ℝ) 1 = {1} := by
    ext u
    simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, mem_Ioc, mem_singleton_iff]
    refine ⟨fun ⟨hnot, h0, h1⟩ ↦ ?_, by rintro rfl; norm_num⟩
    by_contra hne
    exact hnot ⟨h0, lt_of_le_of_ne h1 hne⟩
  rw [hdiff, Real.volume_singleton]

/-! ## Section 2: Example 6.1 — Smoothed Gaussian Forecasts -/

/-- The `i`-th smoothed Gaussian forecast `F_{i+1}(y) = Φ((y - Q_{i+1}) / √(n + 1 - (i + 1)))`
in Example 6.1 (Eq. 608), indexed by `i : Fin n` corresponding to paper index `i + 1`. -/
noncomputable def smoothedForecast (n : ℕ) (A : ℕ → ℝ) (i : Fin n) : CdfFun :=
  gaussianCdf (smoothedMean A (i.1 + 1))
    (Real.sqrt_pos.mpr (show (0 : ℝ) < (n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ) by
      have hi : (i.1 : ℝ) < n := Nat.cast_lt.mpr i.2
      push_cast
      linarith))

/-- Evaluation of `smoothedForecast n A i` at `y : ℝ`. -/
@[simp]
theorem smoothedForecast_apply (n : ℕ) (A : ℕ → ℝ) (i : Fin n) (y : ℝ) :
    smoothedForecast n A i y =
      stdNormalCdf ((y - smoothedMean A (i.1 + 1)) /
        Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ))) := by
  rw [smoothedForecast, gaussianCdf_apply]

/-- Synthetic PIT formula between `F_{i+1}` and `F_{i+2}` in Example 6.1 (Eq. 623):
$$F_{i+1}(F_{i+2}^{-1}(u)) = \Phi\!\left(\frac{\sum_{j=2}^{i+1} \frac{1}{2^{i+3-j}} A_j
  + \frac{1}{2} A_{i+2} + \sqrt{n - (i + 1)}\,\Phi^{-1}(u)}{\sqrt{n + 1 - (i + 1)}}\right).$$ -/
theorem smoothedForecast_pit (n : ℕ) (A : ℕ → ℝ) (i : Fin n) (hi : i.1 + 1 < n)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (v : ℝ) :
    pitZ (smoothedForecast n A i)
        (quantileCdf (smoothedForecast n A ⟨i.1 + 1, hi⟩) u) v =
      stdNormalCdf
        (((∑ j ∈ Finset.Icc 2 (i.1 + 1), (1 / (2 : ℝ) ^ (i.1 + 3 - j)) * A j) +
          (1 / 2 : ℝ) * A (i.1 + 2) +
          Real.sqrt ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) * stdNormalQuantile u) /
          Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ))) := by
  unfold smoothedForecast
  rw [quantileCdf_gaussianCdf _ _ hu, pitZ_gaussianCdf]
  have hden : (n : ℝ) + 1 - (((i.1 + 1) + 1 : ℕ) : ℝ) =
      (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hden]
  exact congrArg stdNormalCdf
    (smoothed_pit_arg_eq A (by omega : 1 ≤ i.1 + 1) n (stdNormalQuantile u))

/-- Conditional expectation of the synthetic PIT between `F_{i+1}` and `F_{i+2}` given
`A_2, ..., A_{i+1}` in Example 6.1 (Eqs. 628, 633, 637):
$$\mathbb{E}[Z(F_{i+1}, F_{i+2}^{-1}(U_{i+2}), V) \mid A_2, \ldots, A_{i+1}]
  = \Phi\!\left(\frac{\sum_{j=2}^{i+1} \frac{1}{2^{i+3-j}} A_j}
    {\sqrt{(8n - 8(i + 1) + 5)/4}}\right)$$
almost surely, which equals `1 / 2` if and only if
$\sum_{j=2}^{i+1} \frac{1}{2^{i+3-j}} A_j = 0$. -/
theorem smoothedForecast_condExp_pit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} {A : ℕ → Ω → ℝ} (hA_meas : ∀ k, Measurable[mΩ] (A k))
    {U : Ω → ℝ} (hU_meas : Measurable[mΩ] U) (V : Ω → ℝ)
    (i : Fin n) (hi : i.1 + 1 < n)
    (hA_indep : iIndepFun (fun j : Fin (i.1 + 1) ↦ A (j.1 + 2)) P)
    (hA_law : HasLaw (A (i.1 + 2)) (gaussianReal 0 1) P)
    (hU_law : HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : Indep (MeasurableSpace.comap U inferInstance)
      (tupleSigma (fun j : Fin (i.1 + 1) ↦ A (j.1 + 2))) P) :
    P[fun ω ↦ pitZ (smoothedForecast n (fun k ↦ A k ω) i)
        (quantileCdf (smoothedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, hi⟩) (U ω)) (V ω) |
      tupleSigma (fun j : Fin i.1 ↦ A (j.1 + 2))] =ᵐ[P]
    (fun ω ↦ stdNormalCdf
      ((∑ j ∈ Finset.Icc 2 (i.1 + 1), (1 / (2 : ℝ) ^ (i.1 + 3 - j)) * A j ω) /
        Real.sqrt ((8 * (n : ℝ) - 8 * ((i.1 + 1 : ℕ) : ℝ) + 5) / 4))) ∧
    ∀ ω : Ω,
      (stdNormalCdf
        ((∑ j ∈ Finset.Icc 2 (i.1 + 1), (1 / (2 : ℝ) ^ (i.1 + 3 - j)) * A j ω) /
          Real.sqrt ((8 * (n : ℝ) - 8 * ((i.1 + 1 : ℕ) : ℝ) + 5) / 4)) = 1 / 2) ↔
      (∑ j ∈ Finset.Icc 2 (i.1 + 1), (1 / (2 : ℝ) ^ (i.1 + 3 - j)) * A j ω) = 0 := by
  let Ψ : MeasurableSpace Ω := tupleSigma (fun j : Fin i.1 ↦ A (j.1 + 2))
  have hΨ : Ψ ≤ mΩ := tupleSigma_le fun j ↦ hA_meas (j.1 + 2)
  let S : Ω → ℝ := fun ω ↦
    ∑ j ∈ Finset.Icc 2 (i.1 + 1), (1 / (2 : ℝ) ^ (i.1 + 3 - j)) * A j ω
  have hS_meas : Measurable[Ψ] S := by
    refine Finset.measurable_sum _ fun j hj ↦ ?_
    obtain ⟨hj2, hji⟩ := Finset.mem_Icc.mp hj
    have hj_idx : j - 2 < i.1 := by omega
    have hAj : A j = A ((⟨j - 2, hj_idx⟩ : Fin i.1).1 + 2) := by
      congr 1; dsimp only; omega
    rw [hAj]
    exact (measurable_at_tupleSigma (fun r : Fin i.1 ↦ A (r.1 + 2))
      ⟨j - 2, hj_idx⟩).const_mul _
  let c₁ : ℝ := 1 / 2
  let c₂ : ℝ := Real.sqrt ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ))
  let σ_den : ℝ := Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ))
  have hni_pos : (0 : ℝ) < (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := by
    have : ((i.1 + 1 : ℕ) : ℝ) < n := Nat.cast_lt.mpr hi
    linarith
  have hn1i_pos : (0 : ℝ) < (n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ) := by linarith
  have hc₂_pos : 0 < c₂ := Real.sqrt_pos.mpr hni_pos
  have hσ_den_pos : 0 < σ_den := Real.sqrt_pos.mpr hn1i_pos
  let W : Ω → ℝ := fun ω ↦ c₁ * A (i.1 + 2) ω + c₂ * stdNormalQuantile (U ω)
  have hW_meas : Measurable[mΩ] W :=
    ((hA_meas (i.1 + 2)).const_mul c₁).add
      ((measurable_stdNormalQuantile.comp hU_meas).const_mul c₂)
  have h_sup_eq : tupleSigma (fun j : Fin (i.1 + 1) ↦ A (j.1 + 2)) =
      Ψ ⊔ MeasurableSpace.comap (A (i.1 + 2)) inferInstance := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun j ↦ ?_
      have hj_bound : j.1 < i.1 + 1 := j.2
      by_cases hj : j.1 < i.1
      · exact (le_tupleSigma (fun r : Fin i.1 ↦ A (r.1 + 2)) ⟨j.1, hj⟩).trans le_sup_left
      · have hj_eq : j.1 = i.1 := by omega
        have hAj : A (j.1 + 2) = A (i.1 + 2) := by congr 1; omega
        change MeasurableSpace.comap (A (j.1 + 2)) inferInstance ≤
          Ψ ⊔ MeasurableSpace.comap (A (i.1 + 2)) inferInstance
        rw [hAj]
        exact le_sup_right
    · refine sup_le (iSup_le fun r ↦ ?_) ?_
      · simpa only [] using
          le_tupleSigma (fun j : Fin (i.1 + 1) ↦ A (j.1 + 2)) ⟨r.1, by omega⟩
      · simpa only [] using
          le_tupleSigma (fun j : Fin (i.1 + 1) ↦ A (j.1 + 2)) ⟨i.1, Nat.lt_succ_self i.1⟩
  have hA2_indep_Ψ : Indep (MeasurableSpace.comap (A (i.1 + 2)) inferInstance) Ψ P := by
    have h_strict := indep_strictPrefixSigma_of_iIndepFun (fun j ↦ hA_meas (j.1 + 2)) hA_indep
      ⟨i.1, Nat.lt_succ_self i.1⟩
    have h_sp_eq : strictPrefixSigma (fun j : Fin (i.1 + 1) ↦ A (j.1 + 2))
        ⟨i.1, Nat.lt_succ_self i.1⟩ = Ψ := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun j hj ↦ ?_
        exact le_tupleSigma (fun r : Fin i.1 ↦ A (r.1 + 2)) ⟨j.1, hj⟩
      · refine iSup_le fun r ↦ ?_
        exact le_strictPrefixSigma (fun j : Fin (i.1 + 1) ↦ A (j.1 + 2))
          (i := ⟨i.1, Nat.lt_succ_self i.1⟩) (j := ⟨r.1, by omega⟩) r.2
    rw [h_sp_eq] at h_strict
    simpa only [] using h_strict
  have hU_indep_sup : Indep (MeasurableSpace.comap U inferInstance)
      (Ψ ⊔ MeasurableSpace.comap (A (i.1 + 2)) inferInstance) P := by
    rwa [← h_sup_eq]
  have hW_indep_Ψ : Indep (MeasurableSpace.comap W inferInstance) Ψ P := by
    have hAU_indep := indep_sup_of_indep_sup (hA_meas (i.1 + 2)).comap_le hU_meas.comap_le hΨ
      hA2_indep_Ψ hU_indep_sup
    have hW_le : MeasurableSpace.comap W inferInstance ≤
        MeasurableSpace.comap (A (i.1 + 2)) inferInstance ⊔
          MeasurableSpace.comap U inferInstance := by
      refine Measurable.comap_le ?_
      have hm1 : Measurable[MeasurableSpace.comap (A (i.1 + 2)) inferInstance ⊔
          MeasurableSpace.comap U inferInstance] (A (i.1 + 2)) :=
        Measurable.of_comap_le le_sup_left
      have hm2 : Measurable[MeasurableSpace.comap (A (i.1 + 2)) inferInstance ⊔
          MeasurableSpace.comap U inferInstance] U :=
        Measurable.of_comap_le le_sup_right
      exact (hm1.const_mul c₁).add ((measurable_stdNormalQuantile.comp hm2).const_mul c₂)
    rw [Indep_iff] at hAU_indep ⊢
    intro E B hE hB
    exact hAU_indep E B (hW_le E hE) hB
  let c₁2 : ℝ≥0 := ⟨c₁ ^ 2, sq_nonneg c₁⟩
  let c₂2 : ℝ≥0 := ⟨c₂ ^ 2, sq_nonneg c₂⟩
  let vW : ℝ≥0 := ⟨c₁ ^ 2 + c₂ ^ 2, by positivity⟩
  have hW_law : HasLaw W (gaussianReal 0 vW) P := by
    have hQ_law := hasLaw_stdNormalQuantile_comp_uniform hU_meas hU_law
    have hAU_indepFun : IndepFun (A (i.1 + 2)) (fun ω ↦ stdNormalQuantile (U ω)) P := by
      have h_ind : Indep (MeasurableSpace.comap U inferInstance)
          (MeasurableSpace.comap (A (i.1 + 2)) inferInstance) P := by
        rw [Indep_iff] at hU_indep_sup ⊢
        intro E₁ E₂ hE₁ hE₂
        exact hU_indep_sup E₁ E₂ hE₁ (le_sup_right (a := Ψ) E₂ hE₂)
      exact (IndepFun.symm h_ind).comp measurable_id measurable_stdNormalQuantile
    have hm_c1 : Measurable (fun x : ℝ ↦ c₁ * x) := measurable_const.mul measurable_id
    have hm_c2 : Measurable (fun x : ℝ ↦ c₂ * x) := measurable_const.mul measurable_id
    have h1_law : HasLaw (fun ω ↦ c₁ * A (i.1 + 2) ω) (gaussianReal 0 c₁2) P := by
      refine ⟨((hA_meas (i.1 + 2)).const_mul c₁).aemeasurable, ?_⟩
      refine (Measure.map_map (mα := mΩ) hm_c1 (hA_meas (i.1 + 2))).symm.trans ?_
      rw [hA_law.map_eq, gaussianReal_map_const_mul 0 1 c₁, mul_zero, mul_one]
      rfl
    have h2_law : HasLaw (fun ω ↦ c₂ * stdNormalQuantile (U ω)) (gaussianReal 0 c₂2) P := by
      refine ⟨((measurable_stdNormalQuantile.comp hU_meas).const_mul c₂).aemeasurable, ?_⟩
      refine (Measure.map_map (mα := mΩ) hm_c2
        (measurable_stdNormalQuantile.comp hU_meas)).symm.trans ?_
      rw [show @Measure.map Ω ℝ mΩ _ (stdNormalQuantile ∘ U) P =
          @Measure.map Ω ℝ mΩ _ (fun ω ↦ stdNormalQuantile (U ω)) P from rfl,
        hQ_law.map_eq, gaussianReal_map_const_mul 0 1 c₂, mul_zero, mul_one]
      rfl
    have hsum_law := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
      (hAU_indepFun.comp hm_c1 hm_c2) h1_law h2_law
    refine ⟨hW_meas.aemeasurable, ?_⟩
    have hW_eq : W = (fun x : ℝ ↦ c₁ * x) ∘ A (i.1 + 2) +
        (fun x : ℝ ↦ c₂ * x) ∘ fun ω ↦ stdNormalQuantile (U ω) := rfl
    rw [hW_eq, hsum_law]
    congr 1
    ring
  have hU_ae_Ioo : ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 := ae_mem_Ioo_of_hasLaw_uniform hU_meas hU_law
  let f : ℝ × ℝ → ℝ := fun p ↦ stdNormalCdf ((p.1 + p.2) / σ_den)
  have hf_meas : Measurable f :=
    (continuous_stdNormalCdf.comp ((continuous_fst.add continuous_snd).div_const σ_den)).measurable
  have hf_bdd : ∃ C : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ C := ⟨1, fun p ↦ by
    rw [abs_of_nonneg (stdNormalCdf_nonneg _)]
    exact stdNormalCdf_le_one _⟩
  have h_ae_pit : (fun ω ↦ pitZ (smoothedForecast n (fun k ↦ A k ω) i)
      (quantileCdf (smoothedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, hi⟩) (U ω)) (V ω)) =ᵐ[P]
      fun ω ↦ f (S ω, W ω) := by
    filter_upwards [hU_ae_Ioo] with ω hu
    rw [smoothedForecast_pit n (fun k ↦ A k ω) i hi hu (V ω)]
    dsimp only [f, S, W, c₁, c₂, σ_den]
    rw [add_assoc]
  have h_ce := condExp_comp_of_indep hΨ hS_meas hW_meas hW_indep_Ψ hf_meas hf_bdd
  refine ⟨?_, fun ω ↦ ?_⟩
  · refine (condExp_congr_ae h_ae_pit).trans (h_ce.trans (Eventually.of_forall fun ω ↦ ?_))
    dsimp only
    rw [hW_law.map_eq]
    let v_res : ℝ≥0 :=
      ⟨(4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 1) /
        (4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 4), by
        have : ((i.1 + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hi.le
        exact div_nonneg (by linarith) (by linarith)⟩
    have hlin : (gaussianReal 0 vW).map (fun w : ℝ ↦ (S ω + w) / σ_den) =
        gaussianReal (S ω / σ_den) v_res := by
      have hm1 : Measurable (fun x : ℝ ↦ x / σ_den) := measurable_id.div_const σ_den
      have hm2 : Measurable (fun w : ℝ ↦ w + S ω) := measurable_id.add_const (S ω)
      have heq : (fun w : ℝ ↦ (S ω + w) / σ_den) =
          (fun x : ℝ ↦ x / σ_den) ∘ (fun w : ℝ ↦ w + S ω) := by
        ext w; dsimp only [Function.comp_apply]; ring
      rw [heq, ← Measure.map_map hm1 hm2,
        ProbabilityTheory.gaussianReal_map_add_const,
        ProbabilityTheory.gaussianReal_map_div_const, zero_add]
      congr 1
      ext
      simp only [vW, v_res, c₁, c₂, σ_den]
      exact smoothed_variance_identity (n := n) (i := i.1 + 1) hi
    have h_int_map : ∫ w, f (S ω, w) ∂(gaussianReal 0 vW) =
        ∫ z, stdNormalCdf z ∂((gaussianReal 0 vW).map (fun w : ℝ ↦ (S ω + w) / σ_den)) := by
      exact (integral_map ((measurable_const.add measurable_id).div_const σ_den).aemeasurable
        continuous_stdNormalCdf.aestronglyMeasurable).symm
    rw [h_int_map, hlin, integral_stdNormalCdf_gaussianReal]
    congr 1
    have h4ni_pos : (0 : ℝ) < 4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 4 := by linarith
    have h8ni_pos : (0 : ℝ) < 8 * (n : ℝ) - 8 * ((i.1 + 1 : ℕ) : ℝ) + 5 := by linarith
    have hv_coe : (v_res : ℝ) =
        (4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 1) /
          (4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 4) := rfl
    have h1v : (1 : ℝ) + (v_res : ℝ) =
        (8 * (n : ℝ) - 8 * ((i.1 + 1 : ℕ) : ℝ) + 5) /
          (4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 4) := by
      rw [hv_coe]
      field_simp [h4ni_pos.ne']; ring
    have h4eq : 4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 4 =
        4 * ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)) := by ring
    rw [div_div]
    congr 1
    dsimp only [σ_den]
    rw [h1v, h4eq, Real.sqrt_div h8ni_pos.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)),
      Real.sqrt_div h8ni_pos.le,
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    have hsq : Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)) *
        (Real.sqrt (8 * (n : ℝ) - 8 * ((i.1 + 1 : ℕ) : ℝ) + 5) /
          (2 * Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)))) =
        Real.sqrt (8 * (n : ℝ) - 8 * ((i.1 + 1 : ℕ) : ℝ) + 5) / 2 := by
      field_simp [hσ_den_pos.ne', (Real.sqrt_pos.mpr hn1i_pos).ne']
    rw [hsq]
  · have h8ni_pos : (0 : ℝ) < (8 * (n : ℝ) - 8 * ((i.1 + 1 : ℕ) : ℝ) + 5) / 4 := by linarith
    rw [stdNormalCdf_eq_half_iff, div_eq_zero_iff, or_iff_left (Real.sqrt_pos.mpr h8ni_pos).ne']

private lemma smoothedMean_recover (A : ℕ → ℝ) (m : ℕ) :
    2 * smoothedMean A (m + 2) - 3 * smoothedMean A (m + 1) + smoothedMean A m = A (m + 2) := by
  rcases m with _ | m
  · simp only [smoothedMean_apply]
    have h2 : Finset.Icc 2 2 = {2} := rfl
    have h1 : Finset.Icc 2 1 = ∅ := rfl
    have h0 : Finset.Icc 2 0 = ∅ := rfl
    rw [h2, h1, h0, Finset.sum_singleton, Finset.sum_empty]
    norm_num
    ring
  · have h1 := smoothedMean_succ A (by omega : 1 ≤ m + 1)
    have h2 := smoothedMean_succ A (by omega : 1 ≤ m + 2)
    have hIcc : Finset.Icc 2 (m + 3) = insert (m + 3) (Finset.Icc 2 (m + 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 3 ∉ Finset.Icc 2 (m + 2) := by simp
    rw [show (m + 1) + 2 = m + 3 by omega, show (m + 1) + 1 = m + 2 by omega]
    rw [hIcc, Finset.sum_insert hnot] at h2
    linarith

/-- Filtration identity in Example 6.1 (line 640):
`σ(F_1, ..., F_{i+1}) = σ(A_2, ..., A_{i+1})`. -/
theorem smoothedForecast_prefixSigma_eq {Ω : Type*} {n : ℕ} (A : ℕ → Ω → ℝ) (i : Fin n) :
    prefixSigma (fun j ω ↦ smoothedForecast n (fun k ↦ A k ω) j) i =
      tupleSigma (fun r : Fin i.1 ↦ A (r.1 + 2)) := by
  let F : Fin n → Ω → CdfFun := fun j ω ↦ smoothedForecast n (fun k ↦ A k ω) j
  let Ψ : MeasurableSpace Ω := tupleSigma (fun r : Fin i.1 ↦ A (r.1 + 2))
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun j hji ↦ ?_
    have hj_le : j.1 ≤ i.1 := hji
    have hQ_meas : Measurable[Ψ] (fun ω ↦ smoothedMean (fun k ↦ A k ω) (j.1 + 1)) := by
      simp only [smoothedMean_apply]
      refine Finset.measurable_sum _ fun m hm ↦ ?_
      obtain ⟨hm2, hmj⟩ := Finset.mem_Icc.mp hm
      have hm_idx : m - 2 < i.1 := by omega
      have hAm : A m = A ((⟨m - 2, hm_idx⟩ : Fin i.1).1 + 2) := by
        congr 1; dsimp only; omega
      rw [hAm]
      exact (measurable_at_tupleSigma (fun r : Fin i.1 ↦ A (r.1 + 2))
        ⟨m - 2, hm_idx⟩).const_mul _
    exact (measurable_gaussianCdf_of_measurable hQ_meas _).comap_le
  · have hQ_meas : ∀ m : ℕ, m ≤ i.1 + 1 →
        Measurable[prefixSigma F i] (fun ω ↦ smoothedMean (fun k ↦ A k ω) m) := by
      intro m hm
      rcases m with _ | k
      · simp only [smoothedMean_apply, show Finset.Icc 2 0 = ∅ from rfl, Finset.sum_empty]
        exact measurable_const
      · have hk_le : k ≤ i.1 := by omega
        let idx : Fin n := ⟨k, Nat.lt_of_le_of_lt hk_le i.2⟩
        let σk : ℝ := Real.sqrt ((n : ℝ) + 1 - ((k + 1 : ℕ) : ℝ))
        have hσk_pos : 0 < σk := Real.sqrt_pos.mpr (by
          have : (k : ℝ) < n := Nat.cast_lt.mpr idx.2
          push_cast; linarith)
        have h_rec : (fun ω ↦ smoothedMean (fun j ↦ A j ω) (k + 1)) =
            fun ω ↦ -σk * stdNormalQuantile (F idx ω 0) := by
          ext ω
          have hval : F idx ω 0 =
              stdNormalCdf (-smoothedMean (fun j ↦ A j ω) (k + 1) / σk) := by
            simp only [F, smoothedForecast_apply, idx, σk]
            rw [zero_sub, neg_div]
          rw [hval, stdNormalQuantile_stdNormalCdf]
          field_simp [hσk_pos.ne']
        rw [h_rec]
        have hF_meas : Measurable[prefixSigma F i] (F idx) :=
          measurable_at_prefixSigma F (Fin.le_def.mpr hk_le)
        exact (measurable_stdNormalQuantile.comp
          ((measurable_eval_cdfFun 0).comp hF_meas)).const_mul (-σk)
    refine iSup_le fun r ↦ ?_
    have hA_eq : A (r.1 + 2) = fun ω ↦
        2 * smoothedMean (fun k ↦ A k ω) (r.1 + 2) -
          3 * smoothedMean (fun k ↦ A k ω) (r.1 + 1) +
          smoothedMean (fun k ↦ A k ω) r.1 := by
      ext ω; exact (smoothedMean_recover (fun k ↦ A k ω) r.1).symm
    have hm2 := hQ_meas (r.1 + 2) (by omega)
    have hm1 := hQ_meas (r.1 + 1) (by omega)
    have hm0 := hQ_meas r.1 (by omega)
    dsimp only
    rw [hA_eq]
    exact (((hm2.const_mul 2).sub (hm1.const_mul 3)).add hm0).comap_le

/-- Failure of fixed-event auto-calibration in Example 6.1 (line 640):
for `n = 2` and `Y = A_2 + A_3` with `A_2, A_3` independent `N(0, 1)`, the smoothed forecast
sequence `(F_1, F_2)` is not auto-calibrated (`¬ IsFixedAutoCalibrated`). -/
theorem smoothedForecast_not_fixedAutoCalibrated {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → ℝ} (hA_meas : ∀ k, Measurable[mΩ] (A k))
    (hA2 : HasLaw (A 2) (gaussianReal 0 1) P)
    (hA3 : HasLaw (A 3) (gaussianReal 0 1) P)
    (hA23 : IndepFun (A 2) (A 3) P) :
    ¬ IsFixedAutoCalibrated (fun ω ↦ A 2 ω + A 3 ω) P
      (fun i ω ↦ phiCdf.symm (smoothedForecast 2 (fun k ↦ A k ω) i)) := by
  intro h_auto
  let Y : Ω → ℝ := fun ω ↦ A 2 ω + A 3 ω
  let μ : Fin 2 → Ω → ProbabilityMeasure ℝ :=
    fun i ω ↦ phiCdf.symm (smoothedForecast 2 (fun k ↦ A k ω) i)
  let i₁ : Fin 2 := ⟨1, by omega⟩
  have h_ver := (isFixedAutoCalibrated_iff Y P μ).mp h_auto i₁
  have h_sigma_eq : prefixSigma μ i₁ = MeasurableSpace.comap (A 2) inferInstance := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun j _ ↦ ?_
      fin_cases j
      · have hconst : μ ⟨0, by omega⟩ = fun _ ↦
            phiCdf.symm (gaussianCdf 0 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))) := by
          funext ω
          dsimp only [μ]
          refine congrArg phiCdf.symm (DFunLike.ext _ _ fun y ↦ ?_)
          simp only [smoothedForecast_apply, gaussianCdf_apply]
          norm_num
        rw [hconst]
        exact measurable_const.comap_le
      · have hform : μ ⟨1, by omega⟩ = fun ω ↦
            phiCdf.symm (gaussianCdf ((1 / 2 : ℝ) * A 2 ω)
              (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1))) := by
          funext ω
          dsimp only [μ]
          refine congrArg phiCdf.symm (DFunLike.ext _ _ fun y ↦ ?_)
          simp only [smoothedForecast_apply, smoothedMean_apply, gaussianCdf_apply]
          have hIcc : Finset.Icc 2 2 = {2} := rfl
          rw [hIcc, Finset.sum_singleton]
          norm_num
        rw [hform]
        have hm : Measurable[MeasurableSpace.comap (A 2) inferInstance] (A 2) :=
          Measurable.of_comap_le le_rfl
        exact (phiCdf.symm.measurable.comp
          (measurable_gaussianCdf_of_measurable (hm.const_mul (1 / 2 : ℝ)) _)).comap_le
    · have hA2_rec : A 2 = fun ω ↦
          -2 * stdNormalQuantile ((μ i₁ ω : Measure ℝ).real (Iic 0)) := by
        ext ω
        have hval : (μ i₁ ω : Measure ℝ).real (Iic 0) =
            stdNormalCdf (-(1 / 2 : ℝ) * A 2 ω) := by
          simp only [μ, i₁, phiCdf_symm_measure_Iic, smoothedForecast_apply, smoothedMean_apply]
          have hIcc : Finset.Icc 2 2 = {2} := rfl
          rw [hIcc, Finset.sum_singleton]
          norm_num
        rw [hval, stdNormalQuantile_stdNormalCdf]
        ring
      have hm_eval : Measurable[MeasurableSpace.comap (μ i₁) inferInstance]
          (fun ω ↦ (μ i₁ ω : Measure ℝ).real (Iic 0)) :=
        @measurable_real_apply_of_measurable Ω ℝ (MeasurableSpace.comap (μ i₁) inferInstance) _
          (μ i₁) (Measurable.of_comap_le le_rfl) (Iic 0) measurableSet_Iic
      have hm_A2 : Measurable[MeasurableSpace.comap (μ i₁) inferInstance] (A 2) := by
        rw [hA2_rec]
        exact (measurable_stdNormalQuantile.comp hm_eval).const_mul (-2)
      exact hm_A2.comap_le.trans (le_prefixSigma μ le_rfl)
  rw [h_sigma_eq] at h_ver
  have hY_meas : Measurable[mΩ] Y := (hA_meas 2).add (hA_meas 3)
  have h_ce1 : P[(Y ⁻¹' Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (A 2) inferInstance] =ᵐ[P]
      fun ω ↦ (μ i₁ ω : Measure ℝ).real (Iic 0) :=
    (condLaw_apply_ae_eq_condExp P (hA_meas 2).comap_le hY_meas measurableSet_Iic).symm.trans
      ((isCondLawVersion_iff.mp h_ver).2 (Iic 0) measurableSet_Iic).symm
  let f : ℝ × ℝ → ℝ := fun p ↦ ({q : ℝ × ℝ | q.1 + q.2 ≤ 0}).indicator (fun _ ↦ (1 : ℝ)) p
  have hf_meas : Measurable f :=
    measurable_const.indicator
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  have h_ind_eq : (Y ⁻¹' Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ f (A 2 ω, A 3 ω) := by
    ext ω
    simp only [Y, f, Set.indicator_apply, Set.mem_ofPred_eq]
    rfl
  have h_ce2 := condExp_comp_of_indep (hA_meas 2).comap_le
    (Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap (A 2) inferInstance] (A 2))
    (hA_meas 3) hA23.symm hf_meas
    ⟨1, fun p ↦ by by_cases hp : p ∈ {q : ℝ × ℝ | q.1 + q.2 ≤ 0} <;> simp [f, hp]⟩
  rw [← h_ind_eq] at h_ce2
  have h_ae_zero : ∀ᵐ ω ∂P, A 2 ω = 0 := by
    filter_upwards [h_ce1, h_ce2] with ω h1 h2
    have h_eq := h1.symm.trans h2
    rw [hA3.map_eq] at h_eq
    have h_lhs : (μ i₁ ω : Measure ℝ).real (Iic 0) = stdNormalCdf (-(1 / 2 : ℝ) * A 2 ω) := by
      simp only [μ, i₁, phiCdf_symm_measure_Iic, smoothedForecast_apply, smoothedMean_apply]
      have hIcc : Finset.Icc 2 2 = {2} := rfl
      rw [hIcc, Finset.sum_singleton]
      norm_num
    have h_rhs : ∫ v, f (A 2 ω, v) ∂(gaussianReal 0 1) = stdNormalCdf (-A 2 ω) := by
      have h_sec : (fun v : ℝ ↦ f (A 2 ω, v)) = (Iic (-A 2 ω)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext v
        simp only [f, Set.indicator_apply, Set.mem_ofPred_eq, mem_Iic]
        by_cases hv : A 2 ω + v ≤ 0
        · have hv' : v ≤ -A 2 ω := by linarith
          simp [hv, hv']
        · have hv' : ¬ v ≤ -A 2 ω := by linarith
          simp [hv, hv']
      rw [h_sec, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
        ← ProbabilityTheory.cdf_eq_real, ← stdNormalCdf_apply]
    rw [h_lhs, h_rhs] at h_eq
    have harg := stdNormalCdf_injective h_eq
    linarith
  have h_zero_prob : P (A 2 ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply (mα := mΩ) (hA_meas 2) (measurableSet_singleton 0), hA2.map_eq]
    exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
      Real.volume_singleton
  have h_one_prob : P (A 2 ⁻¹' {0}) = 1 := by
    rw [← prob_compl_eq_zero_iff (hA_meas 2 (measurableSet_singleton 0))]
    change P {ω | ¬ A 2 ω = 0} = 0
    rwa [← ae_iff]
  rw [h_zero_prob] at h_one_prob
  exact zero_ne_one h_one_prob

/-! ## Section 3: Example 6.2 — Overdispersed Point-Efficient Gaussian Forecasts -/

/-- The `i`-th overdispersed Gaussian forecast
`F_{i+1}(y) = Φ((y - A_2 - ... - A_{i+1}) / (2√(n + 1 - (i + 1))))`
in Example 6.2 (Eq. 651), indexed by `i : Fin n` corresponding to paper index `i + 1`. -/
noncomputable def overdispersedForecast (n : ℕ) (A : ℕ → ℝ) (i : Fin n) : CdfFun :=
  gaussianCdf (∑ j ∈ Finset.Icc 2 (i.1 + 1), A j)
    (show (0 : ℝ) < 2 * Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)) by
      have hi : (i.1 : ℝ) < n := Nat.cast_lt.mpr i.2
      push_cast
      have hpos : (0 : ℝ) < (n : ℝ) + 1 - ((i.1 : ℝ) + 1) := by linarith
      exact mul_pos zero_lt_two (Real.sqrt_pos.mpr hpos))

/-- Evaluation of `overdispersedForecast n A i` at `y : ℝ`. -/
@[simp]
theorem overdispersedForecast_apply (n : ℕ) (A : ℕ → ℝ) (i : Fin n) (y : ℝ) :
    overdispersedForecast n A i y =
      stdNormalCdf ((y - ∑ j ∈ Finset.Icc 2 (i.1 + 1), A j) /
        (2 * Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)))) := by
  rw [overdispersedForecast, gaussianCdf_apply]

/-- Synthetic PIT formula between `F_{i+1}` and `F_{i+2}` in Example 6.2 (Eq. 658):
$$F_{i+1}(F_{i+2}^{-1}(u)) = \Phi\!\left(\frac{A_{i+2} + 2\sqrt{n - (i + 1)}\,\Phi^{-1}(u)}
  {2\sqrt{n + 1 - (i + 1)}}\right).$$ -/
theorem overdispersedForecast_pit (n : ℕ) (A : ℕ → ℝ) (i : Fin n) (hi : i.1 + 1 < n)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (v : ℝ) :
    pitZ (overdispersedForecast n A i)
        (quantileCdf (overdispersedForecast n A ⟨i.1 + 1, hi⟩) u) v =
      stdNormalCdf
        ((A (i.1 + 2) + 2 * Real.sqrt ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) * stdNormalQuantile u) /
          (2 * Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)))) := by
  unfold overdispersedForecast
  rw [quantileCdf_gaussianCdf _ _ hu, pitZ_gaussianCdf]
  have hIcc : Finset.Icc 2 ((i.1 + 1) + 1) =
      insert (i.1 + 2) (Finset.Icc 2 (i.1 + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : i.1 + 2 ∉ Finset.Icc 2 (i.1 + 1) := by simp
  have hden : (n : ℝ) + 1 - (((i.1 + 1) + 1 : ℕ) : ℝ) =
      (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hIcc, Finset.sum_insert hnotmem, hden]
  congr 1
  ring

/-- Non-uniformity of the synthetic PIT in Example 6.2 (Eqs. 663–665):
when `A_{i+2}` and `Φ⁻¹(U)` are independent `N(0, 1)`, the synthetic PIT between `F_{i+1}` and
`F_{i+2}` does not have distribution `𝒰([0, 1])`. -/
theorem overdispersedForecast_pit_not_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} {i : Fin n} (hi : i.1 + 1 < n)
    {A : ℕ → Ω → ℝ} (hA_meas : Measurable[mΩ] (A (i.1 + 2)))
    {U : Ω → ℝ} (hU_meas : Measurable[mΩ] U) (V : Ω → ℝ)
    (hA_law : HasLaw (A (i.1 + 2)) (gaussianReal 0 1) P)
    (hU_law : HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hAU_indep : IndepFun (A (i.1 + 2)) U P) :
    ¬ HasLaw (fun ω ↦ pitZ (overdispersedForecast n (fun k ↦ A k ω) i)
        (quantileCdf (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, hi⟩) (U ω)) (V ω))
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  intro hZ_law
  have hni_pos : (0 : ℝ) < (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := by
    have : ((i.1 + 1 : ℕ) : ℝ) < n := Nat.cast_lt.mpr hi
    linarith
  have hn1i_pos : (0 : ℝ) < (n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ) := by linarith
  let c₂ : ℝ := 2 * Real.sqrt ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ))
  let σ_den : ℝ := 2 * Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ))
  let W : Ω → ℝ := fun ω ↦ (A (i.1 + 2) ω + c₂ * stdNormalQuantile (U ω)) / σ_den
  have hW_meas : Measurable[mΩ] W :=
    ((hA_meas.add ((measurable_stdNormalQuantile.comp hU_meas).const_mul c₂)).div_const σ_den)
  let vr : ℝ := (4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 1) /
    (4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 4)
  have hvr_pos : 0 < vr := by
    have : ((i.1 + 1 : ℕ) : ℝ) < n := Nat.cast_lt.mpr hi
    exact div_pos (by linarith) (by linarith)
  let v : ℝ≥0 := ⟨vr, hvr_pos.le⟩
  have hW_law : HasLaw W (gaussianReal 0 v) P := by
    have hQ_law := hasLaw_stdNormalQuantile_comp_uniform hU_meas hU_law
    let c2 : ℝ≥0 := ⟨c₂ ^ 2, sq_nonneg c₂⟩
    have hm_c2 : Measurable (fun x : ℝ ↦ c₂ * x) := measurable_const.mul measurable_id
    have h2_law : HasLaw (fun ω ↦ c₂ * stdNormalQuantile (U ω)) (gaussianReal 0 c2) P := by
      refine ⟨((measurable_stdNormalQuantile.comp hU_meas).const_mul c₂).aemeasurable, ?_⟩
      refine (Measure.map_map (mα := mΩ) hm_c2
        (measurable_stdNormalQuantile.comp hU_meas)).symm.trans ?_
      rw [show @Measure.map Ω ℝ mΩ _ (stdNormalQuantile ∘ U) P =
          @Measure.map Ω ℝ mΩ _ (fun ω ↦ stdNormalQuantile (U ω)) P from rfl,
        hQ_law.map_eq, gaussianReal_map_const_mul 0 1 c₂, mul_zero, mul_one]
      rfl
    have hsum_law := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
      (hAU_indep.comp measurable_id (hm_c2.comp measurable_stdNormalQuantile))
      hA_law h2_law
    refine ⟨hW_meas.aemeasurable, ?_⟩
    have hm_div : Measurable (fun x : ℝ ↦ x / σ_den) := measurable_id.div_const σ_den
    have hm_sum : Measurable[mΩ]
        (id ∘ A (i.1 + 2) + ((fun x : ℝ ↦ c₂ * x) ∘ stdNormalQuantile) ∘ U) :=
      hA_meas.add ((hm_c2.comp measurable_stdNormalQuantile).comp hU_meas)
    have hW_eq : W = (fun x : ℝ ↦ x / σ_den) ∘
        (id ∘ A (i.1 + 2) + ((fun x : ℝ ↦ c₂ * x) ∘ stdNormalQuantile) ∘ U) := rfl
    rw [hW_eq, ← Measure.map_map (mα := mΩ) hm_div hm_sum,
      hsum_law, ProbabilityTheory.gaussianReal_map_div_const]
    congr 1
    · simp
    · ext
      rw [NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mk,
        show (c2 : ℝ) = c₂ ^ 2 from rfl, show (v : ℝ) = vr from rfl, ← one_pow (2 : ℕ)]
      exact overdispersed_variance_identity (n := n) (i := i.1 + 1) hi
  have hU_ae_Ioo : ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 := ae_mem_Ioo_of_hasLaw_uniform hU_meas hU_law
  have hZ_ae : (fun ω ↦ pitZ (overdispersedForecast n (fun k ↦ A k ω) i)
      (quantileCdf (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, hi⟩) (U ω)) (V ω)) =ᵐ[P]
      fun ω ↦ stdNormalCdf (W ω) := by
    filter_upwards [hU_ae_Ioo] with ω hu
    rw [overdispersedForecast_pit n (fun k ↦ A k ω) i hi hu (V ω)]
  let t : ℝ := stdNormalCdf 1
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 := stdNormalCdf_mem_Ioo 1
  have h_event_ae : {ω | pitZ (overdispersedForecast n (fun k ↦ A k ω) i)
      (quantileCdf (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, hi⟩) (U ω)) (V ω) ≤ t}
      =ᵐ[P] {ω | W ω ≤ 1} := by
    filter_upwards [hZ_ae] with ω hω
    simp only [hω, t]
    exact strictMono_stdNormalCdf.le_iff_le
  have h_lhs : P {ω | pitZ (overdispersedForecast n (fun k ↦ A k ω) i)
      (quantileCdf (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, hi⟩) (U ω)) (V ω) ≤ t} =
      ENNReal.ofReal t := by
    rw [show {ω | _ ≤ t} = _ ⁻¹' Iic t from rfl,
      ← Measure.map_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Iic,
      hZ_law.map_eq, Measure.restrict_apply measurableSet_Iic]
    have hinter : Iic t ∩ Ioc (0 : ℝ) 1 = Ioc 0 t := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht_mem.2.le⟩⟩
    rw [hinter, Real.volume_Ioc, sub_zero]
  have h_rhs : P {ω | W ω ≤ 1} = ENNReal.ofReal (stdNormalCdf (1 / Real.sqrt vr)) := by
    rw [show {ω | W ω ≤ 1} = W ⁻¹' Iic 1 from rfl,
      ← Measure.map_apply (mα := mΩ) hW_meas measurableSet_Iic, hW_law.map_eq,
      ← ProbabilityTheory.ofReal_cdf, cdf_gaussianReal_eq_stdNormalCdf 0 (by
        intro hv0
        have : vr = 0 := congrArg ((↑) : ℝ≥0 → ℝ) hv0
        linarith) 1, sub_zero]
    rfl
  rw [measure_congr h_event_ae, h_rhs, ENNReal.ofReal_eq_ofReal_iff (stdNormalCdf_nonneg _)
    (stdNormalCdf_nonneg _)] at h_lhs
  have harg := stdNormalCdf_injective h_lhs
  have hvr_ne_one : vr ≠ 1 := by
    have h4ni : 4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 4 ≠ 0 := by
      have : ((i.1 + 1 : ℕ) : ℝ) < n := Nat.cast_lt.mpr hi; linarith
    intro h1
    rw [div_eq_one_iff_eq h4ni] at h1
    linarith
  have hsqrt_ne : Real.sqrt vr ≠ 1 := by
    intro h1
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h1
    rw [Real.sq_sqrt hvr_pos.le, one_pow] at hsq
    exact hvr_ne_one hsq
  rw [div_eq_iff (Real.sqrt_pos.mpr hvr_pos).ne', one_mul] at harg
  exact hsqrt_ne harg.symm

/-- Mutual independence of the synthetic PIT values in Example 6.2 (line 665):
when `A_2, ..., A_{n+1}` and `U_2, ..., U_n ~ 𝒰([0, 1])` are mutually independent families
independent of each other, the `n - 1` synthetic PIT values
`Z(F_{i+1}, F_{i+2}^{-1}(U_{i+2}), V_{i+2})` are mutually independent. -/
theorem overdispersedForecast_pit_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} {A : ℕ → Ω → ℝ} (hA_meas : ∀ k, Measurable[mΩ] (A k))
    {U : Fin (n - 1) → Ω → ℝ} (hU_meas : ∀ i, Measurable[mΩ] (U i))
    (V : Fin (n - 1) → Ω → ℝ)
    (hA_indep : iIndepFun (fun j : Fin n ↦ A (j.1 + 2)) P)
    (hU_law : ∀ i : Fin (n - 1), HasLaw (U i) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : iIndepFun U P)
    (hUA_indep : Indep (tupleSigma U) (tupleSigma (fun j : Fin n ↦ A (j.1 + 2))) P) :
    iIndepFun (fun (i : Fin (n - 1)) ω ↦
      pitZ (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1, Nat.lt_of_lt_pred i.2⟩)
        (quantileCdf (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, by omega⟩) (U i ω))
        (V i ω)) P := by
  let A' : Fin (n - 1) → Ω → ℝ := fun j ↦ A (j.1 + 2)
  have hinj : Function.Injective (fun j : Fin (n - 1) ↦ (⟨j.1, Nat.lt_of_lt_pred j.2⟩ : Fin n)) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hA'_indep : iIndepFun A' P := hA_indep.precomp hinj
  let W : Fin (n - 1) → Ω → ℝ := fun i ω ↦
    stdNormalCdf
      ((A (i.1 + 2) ω + 2 * Real.sqrt ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) * stdNormalQuantile (U i ω)) /
        (2 * Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ))))
  have hW_indep : iIndepFun W P := by
    refine iIndepFun_of_indep_strictPrefixSigma fun i ↦ ?_
    let mAi : MeasurableSpace Ω := MeasurableSpace.comap (A (i.1 + 2)) inferInstance
    let mUi : MeasurableSpace Ω := MeasurableSpace.comap (U i) inferInstance
    let ΨA : MeasurableSpace Ω := strictPrefixSigma A' i
    let ΨU : MeasurableSpace Ω := strictPrefixSigma U i
    have hmAi : mAi ≤ mΩ := (hA_meas (i.1 + 2)).comap_le
    have hmUi : mUi ≤ mΩ := (hU_meas i).comap_le
    have hΨA : ΨA ≤ mΩ := strictPrefixSigma_le (fun j ↦ hA_meas (j.1 + 2)) i
    have hΨU : ΨU ≤ mΩ := strictPrefixSigma_le hU_meas i
    have hA_strict : Indep mAi ΨA P :=
      indep_strictPrefixSigma_of_iIndepFun (fun j ↦ hA_meas (j.1 + 2)) hA'_indep i
    have hU_strict : Indep mUi ΨU P :=
      indep_strictPrefixSigma_of_iIndepFun hU_meas hU_indep i
    have hUA_pair : Indep (ΨU ⊔ mUi) (ΨA ⊔ mAi) P := by
      have h1 : ΨU ⊔ mUi ≤ tupleSigma U :=
        sup_le ((strictPrefixSigma_le_prefixSigma U i).trans (prefixSigma_le_tupleSigma U i))
          (le_tupleSigma U i)
      have h2 : ΨA ⊔ mAi ≤ tupleSigma (fun j : Fin n ↦ A (j.1 + 2)) := by
        refine sup_le (strictPrefixSigma_le_of_forall_lt fun j _ ↦ ?_) ?_
        · exact measurable_at_tupleSigma (fun r : Fin n ↦ A (r.1 + 2))
            ⟨j.1, Nat.lt_of_lt_pred j.2⟩
        · exact (measurable_at_tupleSigma (fun r : Fin n ↦ A (r.1 + 2))
            ⟨i.1, Nat.lt_of_lt_pred i.2⟩).comap_le
      rw [Indep_iff] at hUA_indep ⊢
      intro E B hE hB
      exact hUA_indep E B (h1 E hE) (h2 B hB)
    have h_mAi_Ψ : Indep mAi (ΨA ⊔ ΨU) P := by
      refine indep_sup_right hmAi hΨA hΨU hA_strict ?_
      rw [Indep_iff] at hUA_pair ⊢
      intro E B hE hB
      exact hUA_pair E B (le_sup_left (a := ΨU) (b := mUi) E hE) (sup_comm ΨA mAi ▸ hB)
    have h_mUi_sup : Indep mUi ((ΨA ⊔ ΨU) ⊔ mAi) P := by
      have h1 : Indep mUi (ΨU ⊔ (ΨA ⊔ mAi)) P :=
        indep_sup_right hmUi hΨU (sup_le hΨA hmAi) hU_strict
          (sup_comm ΨU mUi ▸ hUA_pair.symm)
      have heq : ΨU ⊔ (ΨA ⊔ mAi) = (ΨA ⊔ ΨU) ⊔ mAi := by
        rw [← sup_assoc, sup_comm ΨU ΨA]
      rwa [heq] at h1
    have h_pair_indep : Indep (mAi ⊔ mUi) (ΨA ⊔ ΨU) P :=
      indep_sup_of_indep_sup hmAi hmUi (sup_le hΨA hΨU) h_mAi_Ψ h_mUi_sup
    have hWi_le : MeasurableSpace.comap (W i) inferInstance ≤ mAi ⊔ mUi := by
      refine Measurable.comap_le ?_
      have hm1 : Measurable[mAi ⊔ mUi] (A (i.1 + 2)) := Measurable.of_comap_le le_sup_left
      have hm2 : Measurable[mAi ⊔ mUi] (U i) := Measurable.of_comap_le le_sup_right
      exact continuous_stdNormalCdf.measurable.comp
        ((hm1.add ((measurable_stdNormalQuantile.comp hm2).const_mul _)).div_const _)
    have h_past_le : strictPrefixSigma W i ≤ ΨA ⊔ ΨU := by
      refine strictPrefixSigma_le_of_forall_lt fun j hji ↦ ?_
      have hm1 : Measurable[ΨA ⊔ ΨU] (A (j.1 + 2)) :=
        (measurable_at_strictPrefixSigma A' hji).mono le_sup_left le_rfl
      have hm2 : Measurable[ΨA ⊔ ΨU] (U j) :=
        (measurable_at_strictPrefixSigma U hji).mono le_sup_right le_rfl
      exact continuous_stdNormalCdf.measurable.comp
        ((hm1.add ((measurable_stdNormalQuantile.comp hm2).const_mul _)).div_const _)
    rw [Indep_iff] at h_pair_indep ⊢
    intro E B hE hB
    exact h_pair_indep E B (hWi_le E hE) (h_past_le B hB)
  have hZW : ∀ i : Fin (n - 1), W i =ᵐ[P] fun ω ↦
      pitZ (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1, Nat.lt_of_lt_pred i.2⟩)
        (quantileCdf (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, by omega⟩) (U i ω))
        (V i ω) := by
    intro i
    have hU_ae_Ioo : ∀ᵐ ω ∂P, U i ω ∈ Ioo (0 : ℝ) 1 :=
      ae_mem_Ioo_of_hasLaw_uniform (hU_meas i) (hU_law i)
    filter_upwards [hU_ae_Ioo] with ω hu
    exact (overdispersedForecast_pit n (fun k ↦ A k ω) ⟨i.1, Nat.lt_of_lt_pred i.2⟩
      (Nat.add_lt_of_lt_sub i.2) hu (V i ω)).symm
  exact (iIndepFun_congr hZW).mp hW_indep

/-- Point-efficiency of the forecast means in Example 6.2 (line 667):
for `Y = ∑_{j=2}^{n+1} A_j` with `A_2, ..., A_{n+1}` independent `N(0, 1)`,
$$\mathbb{E}[Y \mid A_2, \ldots, A_{i+1}] = \sum_{j=2}^{i+1} A_j$$
almost surely. -/
theorem overdispersedForecast_point_efficient {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} {A : ℕ → Ω → ℝ} (hA_meas : ∀ k, Measurable[mΩ] (A k))
    (hA_indep : iIndepFun (fun j : Fin n ↦ A (j.1 + 2)) P)
    (hA_law : ∀ j : Fin n, HasLaw (A (j.1 + 2)) (gaussianReal 0 1) P)
    (i : Fin n) :
    P[fun ω ↦ ∑ j ∈ Finset.Icc 2 (n + 1), A j ω |
      tupleSigma (fun j : Fin i.1 ↦ A (j.1 + 2))] =ᵐ[P]
    fun ω ↦ ∑ j ∈ Finset.Icc 2 (i.1 + 1), A j ω := by
  have h_int_A : ∀ j : Fin n, Integrable (A (j.1 + 2)) P := fun j ↦ by
    have hid : Integrable (id : ℝ → ℝ) (Measure.map (A (j.1 + 2)) P) := by
      rw [(hA_law j).map_eq]
      exact (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
    exact (integrable_map_measure (m := mΩ) aestronglyMeasurable_id
      (hA_meas (j.1 + 2)).aemeasurable).mp hid
  have h_int_finset : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.Icc 2 (n + 1)) →
      Integrable (fun ω ↦ ∑ j ∈ s, A j ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      have ha_mem := Finset.mem_Icc.mp (hs a (Finset.mem_insert_self a s))
      have ha_idx : a - 2 < n := by omega
      have hAa : A a = A ((⟨a - 2, ha_idx⟩ : Fin n).1 + 2) := by congr 1; dsimp only; omega
      have h1 : Integrable (A a) P := hAa ▸ h_int_A ⟨a - 2, ha_idx⟩
      have h2 : Integrable (fun ω ↦ ∑ j ∈ s, A j ω) P :=
        ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      have h_eq : (fun ω ↦ ∑ j ∈ insert a s, A j ω) = A a + fun ω ↦ ∑ j ∈ s, A j ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [h_eq]
      exact h1.add h2
  let Ψ : MeasurableSpace Ω := tupleSigma (fun j : Fin i.1 ↦ A (j.1 + 2))
  have hΨ : Ψ ≤ mΩ := tupleSigma_le fun j ↦ hA_meas (j.1 + 2)
  have hIcc_split : Finset.Icc 2 (n + 1) =
      Finset.Icc 2 (i.1 + 1) ∪ Finset.Icc (i.1 + 2) (n + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 (i.1 + 1)) (Finset.Icc (i.1 + 2) (n + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2; omega
  have h_sum_split : (fun ω ↦ ∑ j ∈ Finset.Icc 2 (n + 1), A j ω) =
      (fun ω ↦ ∑ j ∈ Finset.Icc 2 (i.1 + 1), A j ω) +
        fun ω ↦ ∑ j ∈ Finset.Icc (i.1 + 2) (n + 1), A j ω := by
    ext ω; dsimp only [Pi.add_apply]; rw [hIcc_split, Finset.sum_union hdisj]
  have h_prefix_meas : StronglyMeasurable[Ψ] (fun ω ↦ ∑ j ∈ Finset.Icc 2 (i.1 + 1), A j ω) := by
    refine Measurable.stronglyMeasurable (Finset.measurable_sum _ fun j hj ↦ ?_)
    obtain ⟨hj2, hji⟩ := Finset.mem_Icc.mp hj
    have hj_idx : j - 2 < i.1 := by omega
    have hAj : A j = A ((⟨j - 2, hj_idx⟩ : Fin i.1).1 + 2) := by
      congr 1; dsimp only; omega
    rw [hAj]
    exact measurable_at_tupleSigma (fun r : Fin i.1 ↦ A (r.1 + 2)) ⟨j - 2, hj_idx⟩
  have h_prefix_int : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 2 (i.1 + 1), A j ω) P :=
    h_int_finset _ fun j hj ↦ by
      obtain ⟨hj2, hji⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨hj2, by omega⟩
  have h_tail_int : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc (i.1 + 2) (n + 1), A j ω) P :=
    h_int_finset _ fun j hj ↦ by
      obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, hjn⟩
  have h_each_zero : ∀ j ∈ Finset.Icc (i.1 + 2) (n + 1), P[A j | Ψ] =ᵐ[P] 0 := by
    intro j hj
    obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
    have hj_idx : j - 2 < n := by omega
    let idx : Fin n := ⟨j - 2, hj_idx⟩
    have hAj : A j = A (idx.1 + 2) := by congr 1; dsimp only [idx]; omega
    rw [hAj]
    have h_ind : Indep (MeasurableSpace.comap (A (idx.1 + 2)) inferInstance) Ψ P := by
      have h_sp : Indep (MeasurableSpace.comap (A (idx.1 + 2)) inferInstance)
          (strictPrefixSigma (fun r : Fin n ↦ A (r.1 + 2)) idx) P :=
        indep_strictPrefixSigma_of_iIndepFun (fun r ↦ hA_meas (r.1 + 2)) hA_indep idx
      have hΨ_le : Ψ ≤ strictPrefixSigma (fun r : Fin n ↦ A (r.1 + 2)) idx := by
        refine iSup_le fun r ↦ ?_
        have hr_bound : r.1 < i.1 := r.2
        have hr_lt : (⟨r.1, by omega⟩ : Fin n) < idx := by
          simp only [Fin.lt_def, idx]; omega
        exact le_strictPrefixSigma (fun s : Fin n ↦ A (s.1 + 2)) hr_lt
      rw [Indep_iff] at h_sp ⊢
      intro E B hE hB
      exact h_sp E B hE (hΨ_le B hB)
    have h_ce_ind := condExp_indep_eq (hA_meas (idx.1 + 2)).comap_le hΨ
      ((Measurable.of_comap_le le_rfl :
        Measurable[MeasurableSpace.comap (A (idx.1 + 2)) inferInstance]
          (A (idx.1 + 2))).stronglyMeasurable) h_ind
    have h_mean : ∫ ω, A (idx.1 + 2) ω ∂P = 0 := by
      rw [show (∫ ω, A (idx.1 + 2) ω ∂P) = ∫ ω, id (A (idx.1 + 2) ω) ∂P from rfl,
        ← integral_map (m := mΩ) (hA_meas (idx.1 + 2)).aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _),
        (hA_law idx).map_eq]
      exact integral_id_gaussianReal (μ := 0) (v := 1)
    filter_upwards [h_ce_ind] with ω hω
    rw [hω, h_mean, Pi.zero_apply]
  have h_tail_zero : P[fun ω ↦ ∑ j ∈ Finset.Icc (i.1 + 2) (n + 1), A j ω | Ψ] =ᵐ[P] 0 := by
    have h_sub_zero : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.Icc (i.1 + 2) (n + 1)) →
        P[fun ω ↦ ∑ j ∈ s, A j ω | Ψ] =ᵐ[P] 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        have h0 : (fun ω : Ω ↦ ∑ j ∈ (∅ : Finset ℕ), A j ω) = 0 := by ext ω; simp
        rw [h0, condExp_zero]
      | @insert a s ha ih =>
        intro hs
        have ha_mem := Finset.mem_Icc.mp (hs a (Finset.mem_insert_self a s))
        have ha_idx : a - 2 < n := by omega
        have hAa : A a = A ((⟨a - 2, ha_idx⟩ : Fin n).1 + 2) := by congr 1; dsimp only; omega
        have ha_int : Integrable (A a) P := hAa ▸ h_int_A ⟨a - 2, ha_idx⟩
        have hs_int : Integrable (fun ω ↦ ∑ j ∈ s, A j ω) P :=
          h_int_finset s fun j hj ↦ by
            have hjm := Finset.mem_Icc.mp (hs j (Finset.mem_insert_of_mem hj))
            exact Finset.mem_Icc.mpr ⟨by omega, hjm.2⟩
        have h_eq : (fun ω ↦ ∑ j ∈ insert a s, A j ω) = A a + fun ω ↦ ∑ j ∈ s, A j ω := by
          ext ω; simp [Finset.sum_insert ha]
        rw [h_eq]
        have h_add := condExp_add ha_int hs_int Ψ
        have h_a0 := h_each_zero a (hs a (Finset.mem_insert_self a s))
        have h_s0 := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
        filter_upwards [h_add, h_a0, h_s0] with ω h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]
    exact h_sub_zero _ fun _ hj ↦ hj
  have h_add_all := condExp_add h_prefix_int h_tail_int Ψ
  have h_id_prefix := condExp_of_stronglyMeasurable hΨ h_prefix_meas h_prefix_int
  rw [h_sum_split]
  filter_upwards [h_add_all, h_tail_zero] with ω h1 h2
  rw [h1, Pi.add_apply, congrFun h_id_prefix ω, h2, Pi.zero_apply, add_zero]

/-- Recurrence of smoothed forecast means in terms of conditional expectation of `Y`
in Example 6.1 (Eq. 615): for `1 ≤ i.1`,
$$Q_{i+1} = \frac{1}{2} Q_i + \frac{1}{2} \mathbb{E}[Y \mid A_2, \ldots, A_{i+1}]$$
almost surely. -/
theorem smoothedForecast_mean_recurrence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} {A : ℕ → Ω → ℝ} (hA_meas : ∀ k, Measurable[mΩ] (A k))
    (hA_indep : iIndepFun (fun j : Fin n ↦ A (j.1 + 2)) P)
    (hA_law : ∀ j : Fin n, HasLaw (A (j.1 + 2)) (gaussianReal 0 1) P)
    (i : Fin n) (hi : 1 ≤ i.1) :
    (fun ω ↦ smoothedMean (fun k ↦ A k ω) (i.1 + 1)) =ᵐ[P] fun ω ↦
      (1 / 2 : ℝ) * smoothedMean (fun k ↦ A k ω) i.1 +
        (1 / 2 : ℝ) * P[fun ω' ↦ ∑ j ∈ Finset.Icc 2 (n + 1), A j ω' |
          tupleSigma (fun j : Fin i.1 ↦ A (j.1 + 2))] ω := by
  filter_upwards [overdispersedForecast_point_efficient hA_meas hA_indep hA_law i] with ω hω
  rw [hω]
  exact smoothedMean_succ (fun k ↦ A k ω) hi

/-- Explicit forecast revision `R(F_{i+1}, F_{i+2})(t)` in Example 6.2 (Eq. 671):
$$R(F_{i+1}, F_{i+2})(t) = \Phi\!\left(\frac{2\sqrt{n + 1 - (i + 1)}\,\Phi^{-1}(t) - A_{i+2}}
  {2\sqrt{n - (i + 1)}}\right).$$ -/
theorem overdispersedForecast_revision (n : ℕ) (A : ℕ → ℝ) (i : Fin n) (hi : i.1 + 1 < n)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    forecastRevision (overdispersedForecast n A i)
        (overdispersedForecast n A ⟨i.1 + 1, hi⟩) t =
      stdNormalCdf
        ((2 * Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)) * stdNormalQuantile t -
          A (i.1 + 2)) /
          (2 * Real.sqrt ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)))) := by
  unfold overdispersedForecast
  rw [forecastRevision_of_strictMono_continuous
    (strictMono_gaussianCdf _ _) (continuous_gaussianCdf _ _) (continuous_gaussianCdf _ _) ht,
    quantileCdf_gaussianCdf _ _ ht, gaussianCdf_apply]
  have hIcc : Finset.Icc 2 ((i.1 + 1) + 1) =
      insert (i.1 + 2) (Finset.Icc 2 (i.1 + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : i.1 + 2 ∉ Finset.Icc 2 (i.1 + 1) := by simp
  have hden : (n : ℝ) + 1 - (((i.1 + 1) + 1 : ℕ) : ℝ) =
      (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hIcc, Finset.sum_insert hnotmem, hden]
  congr 1
  ring

/-- Expected forecast revision in Example 6.2 (Eq. 675):
for `A_{i+2} ~ N(0, 1)` and `t ∈ (0, 1)`,
$$\mathbb{E}[R(F_{i+1}, F_{i+2})(t)]
  = \Phi\!\left(\frac{2\sqrt{n + 1 - (i + 1)}}{\sqrt{4n - 4(i + 1) + 1}}\,\Phi^{-1}(t)\right).$$ -/
theorem overdispersedForecast_expected_revision {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω}
    {n : ℕ} {A : ℕ → Ω → ℝ} (i : Fin n) (hi : i.1 + 1 < n)
    (hA : HasLaw (A (i.1 + 2)) (gaussianReal 0 1) P)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ ω, forecastRevision (overdispersedForecast n (fun k ↦ A k ω) i)
        (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, hi⟩) t ∂P =
      stdNormalCdf
        ((2 * Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)) /
          Real.sqrt (4 * (n : ℝ) - 4 * ((i.1 + 1 : ℕ) : ℝ) + 1)) * stdNormalQuantile t) := by
  simp_rw [overdispersedForecast_revision n _ i hi ht]
  let a : ℝ := 2 * Real.sqrt ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)) * stdNormalQuantile t
  let b : ℝ := 2 * Real.sqrt ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ))
  have hni_pos : (0 : ℝ) < (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := by
    have : ((i.1 + 1 : ℕ) : ℝ) < n := Nat.cast_lt.mpr hi
    linarith
  have hb_pos : 0 < b := mul_pos zero_lt_two (Real.sqrt_pos.mpr hni_pos)
  let g : ℝ → ℝ := fun x ↦ (a - x) / b
  have hg_meas : Measurable g := ((measurable_const.sub measurable_id).div_const b)
  have hc_g : Continuous (fun x : ℝ ↦ stdNormalCdf (g x)) :=
    continuous_stdNormalCdf.comp ((continuous_const.sub continuous_id).div_const b)
  have h_int_map : ∫ ω, stdNormalCdf (g (A (i.1 + 2) ω)) ∂P =
      ∫ z, stdNormalCdf z ∂((gaussianReal 0 1).map g) := by
    have h1 := (integral_map hA.aemeasurable hc_g.aestronglyMeasurable).symm
    have h2 := (integral_map (μ := gaussianReal 0 1) hg_meas.aemeasurable
      continuous_stdNormalCdf.aestronglyMeasurable).symm
    rw [h1, hA.map_eq, h2]
  let v_out : ℝ≥0 := ⟨1 / (4 * ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ))), by positivity⟩
  have h_law_g : (gaussianReal 0 1).map g = gaussianReal (a / b) v_out := by
    have hm1 : Measurable (fun x : ℝ ↦ x / b) := measurable_id.div_const b
    have hm2 : Measurable (fun x : ℝ ↦ x + a) := measurable_id.add_const a
    have hg_comp : g = (fun x : ℝ ↦ x / b) ∘ ((fun x : ℝ ↦ x + a) ∘ Neg.neg) := by
      ext x; dsimp only [g, Function.comp_apply]; ring
    rw [hg_comp, ← Measure.map_map hm1 (hm2.comp measurable_neg),
      ← Measure.map_map hm2 measurable_neg,
      ProbabilityTheory.gaussianReal_map_neg, ProbabilityTheory.gaussianReal_map_add_const,
      ProbabilityTheory.gaussianReal_map_div_const, neg_zero, zero_add]
    congr 1
    ext
    have hv_coe : (v_out : ℝ) = 1 / (4 * ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ))) := rfl
    rw [hv_coe]
    simp only [b, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk]
    rw [mul_pow, Real.sq_sqrt hni_pos.le]
    ring
  rw [h_int_map, h_law_g]
  exact overdispersed_expected_revision_eq (n := n) (i := i.1 + 1) hi t

/-- Non-identity of the expected forecast revision in Example 6.2 (Eq. 677):
for `A_{i+2} ~ N(0, 1)` and `t ∈ (0, 1) \ {1/2}`,
`𝔼[R(F_{i+1}, F_{i+2})(t)] ≠ t`. -/
theorem overdispersedForecast_expected_revision_ne_self {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω}
    {n : ℕ} {A : ℕ → Ω → ℝ} (i : Fin n) (hi : i.1 + 1 < n)
    (hA : HasLaw (A (i.1 + 2)) (gaussianReal 0 1) P)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht_half : t ≠ 1 / 2) :
    ∫ ω, forecastRevision (overdispersedForecast n (fun k ↦ A k ω) i)
        (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, hi⟩) t ∂P ≠ t := by
  rw [overdispersedForecast_expected_revision i hi hA ht]
  exact overdispersed_expected_revision_ne_self (n := n) (i := i.1 + 1) hi ht ht_half

/-- Failure of the measure-valued martingale property in Example 6.2 (Eq. 677):
for `2 ≤ n` and `A_2 ~ N(0, 1)`, the overdispersed forecast sequence `(F_1, ..., F_n)`
is not a measure-valued martingale (`¬ IsMeasureMartingale`). -/
theorem overdispersedForecast_not_measureMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {A : ℕ → Ω → ℝ} (hA_meas : ∀ k, Measurable[mΩ] (A k))
    (hA2 : HasLaw (A 2) (gaussianReal 0 1) P) :
    ¬ IsMeasureMartingale P
      (fun i ω ↦ phiCdf.symm (overdispersedForecast n (fun k ↦ A k ω) i)) := by
  intro h_mart
  let μ : Fin n → Ω → ProbabilityMeasure ℝ :=
    fun i ω ↦ phiCdf.symm (overdispersedForecast n (fun k ↦ A k ω) i)
  have hμ : ∀ i : Fin n, Measurable[mΩ] (μ i) := fun i ↦
    phiCdf.symm.measurable.comp
      (measurable_gaussianCdf_of_measurable (Finset.measurable_sum _ fun j _ ↦ hA_meas j) _)
  let i₀ : Fin n := ⟨0, by omega⟩
  have hi : i₀.1 + 1 < n := by dsimp [i₀]; omega
  let i₁ : Fin n := ⟨1, hi⟩
  have hσ₀_pos : (0 : ℝ) < 2 * Real.sqrt ((n : ℝ) + 1 - ((i₀.1 + 1 : ℕ) : ℝ)) := by
    have : ((i₀.1 + 1 : ℕ) : ℝ) < n := Nat.cast_lt.mpr hi
    exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith))
  let F₀ : CdfFun := gaussianCdf 0 hσ₀_pos
  have hF₀_eq : ∀ ω : Ω, overdispersedForecast n (fun k ↦ A k ω) i₀ = F₀ := fun ω ↦ by
    refine CdfFun.ext fun y ↦ ?_
    simp only [overdispersedForecast_apply, F₀, gaussianCdf_apply, i₀,
      show Finset.Icc 2 (0 + 1) = ∅ from rfl, Finset.sum_empty]
  let y : ℝ := quantileCdf F₀ (1 / 4)
  have ht : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hy_val : F₀ y = 1 / 4 :=
    apply_quantileCdf_eq_of_strictMono_continuous
      (strictMono_gaussianCdf 0 hσ₀_pos) (continuous_gaussianCdf 0 hσ₀_pos) ht
  have h_ce := ((isMeasureMartingale_iff P μ).mp h_mart).2 i₀ hi
  have h_ae := (isCondExpectationProbMeasure_iff _ _ _ _).mp h_ce |>.2 (Iic y) measurableSet_Iic
  have h_int_eq := integral_congr_ae h_ae
  have h_lhs : ∫ ω, (μ i₀ ω : Measure ℝ).real (Iic y) ∂P = 1 / 4 := by
    have hfun : (fun ω ↦ (μ i₀ ω : Measure ℝ).real (Iic y)) = fun _ ↦ (1 / 4 : ℝ) := by
      ext ω
      rw [show μ i₀ ω = phiCdf.symm (overdispersedForecast n (fun k ↦ A k ω) i₀) from rfl,
        phiCdf_symm_measure_Iic, hF₀_eq ω, hy_val]
    rw [hfun, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have h_rhs : ∫ ω, P[fun ω ↦ (μ i₁ ω : Measure ℝ).real (Iic y) | prefixSigma μ i₀] ω ∂P =
      ∫ ω, forecastRevision (overdispersedForecast n (fun k ↦ A k ω) i₀)
        (overdispersedForecast n (fun k ↦ A k ω) i₁) (1 / 4) ∂P := by
    rw [integral_condExp (prefixSigma_le hμ i₀)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [show μ i₁ ω = phiCdf.symm (overdispersedForecast n (fun k ↦ A k ω) i₁) from rfl,
      phiCdf_symm_measure_Iic, hF₀_eq ω]
    unfold overdispersedForecast
    rw [forecastRevision_of_strictMono_continuous
      (strictMono_gaussianCdf _ _) (continuous_gaussianCdf _ _) (continuous_gaussianCdf _ _) ht]
  rw [h_lhs, h_rhs] at h_int_eq
  exact overdispersedForecast_expected_revision_ne_self i₀ hi hA2 ht (by norm_num) h_int_eq.symm

/-- Failure of fixed-event auto-calibration in Example 6.2 (Eq. 677 & line 862):
for `2 ≤ n` and `A_2 ~ N(0, 1)`, the overdispersed forecast sequence `(F_1, ..., F_n)` is not
fixed-event auto-calibrated (`¬ IsFixedAutoCalibrated`) for any measurable observation `Y`. -/
theorem overdispersedForecast_not_fixedAutoCalibrated {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {A : ℕ → Ω → ℝ} (hA_meas : ∀ k, Measurable[mΩ] (A k))
    (hA2 : HasLaw (A 2) (gaussianReal 0 1) P)
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y) :
    ¬ IsFixedAutoCalibrated Y P
      (fun i ω ↦ phiCdf.symm (overdispersedForecast n (fun k ↦ A k ω) i)) := by
  intro h_auto
  have hμ : ∀ i : Fin n,
      Measurable[mΩ] (fun ω ↦ phiCdf.symm (overdispersedForecast n (fun k ↦ A k ω) i)) :=
    fun i ↦ phiCdf.symm.measurable.comp
      (measurable_gaussianCdf_of_measurable (Finset.measurable_sum _ fun j _ ↦ hA_meas j) _)
  have h_tfae := fixedAutoCalibrated_tfae (P := P) hY hμ
  have h_equiv := h_tfae.out 2 3
  exact overdispersedForecast_not_measureMartingale hn hA_meas hA2 (h_equiv.mp h_auto).1

end Papers.arxiv_2606_31621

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

public import «Papers».arxiv_2606_31621.Defs
public import «Papers».arxiv_2606_31621.GaussianCalc
public import «Papers».arxiv_2606_31621.Example3Defs
public import «Papers».arxiv_2606_31621.SyntheticObservations
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Example 6.3 (Part I): Marginal and Conditional Uniformity of `Z₂₃` and `Z₁₂`

This module formalizes the first half of Example 6.3 (`main.tex`, lines 680–814) of Wilkinson and
Ferro, *Calibrated Probability Forecast Sequences and Measure-Valued Martingales*
(`arXiv:2606.31621v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `ex3_Z23_condExp_given_BX`, `ex3_Z23_probReal_eq`, `ex3_Z23_hasLaw_uniform`: the synthetic PIT
  `Z₂₃ = Z(F₂, F₃⁻¹(U₃), V₂)` has conditional CDF Eqs. 715–730 given `(B, X)` and marginal law
  `𝒰([0, 1])` (Eqs. 733–741).
* `ex3_Z12_condExp_given_ABX`, `ex3_Z12_condExp_given_BX`,
  `ex3_Z12_hasLaw_uniform_and_indep_BX`: the synthetic PIT `Z₁₂ = Z(F₁, F₂⁻¹(U₂), V₁)` has
  conditional CDF Eqs. 777–812, has law `𝒰([0, 1])`, and is independent of `σ(B, X)` (line 813).
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

private lemma abs_indicator_one_le_one_ex3 {α : Type*} (S : Set α) (x : α) :
    |S.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

private lemma abs_integral_Ioc_indicator_le_one_ex3 (S : Set ℝ) :
    |∫ y in Ioc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
  have hfin : Fact ((volume : Measure ℝ) (Ioc (0 : ℝ) 1) < ⊤) := ⟨measure_Ioc_lt_top⟩
  calc |∫ y in Ioc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) y|
      ≤ ∫ y in Ioc (0 : ℝ) 1, |S.indicator (fun _ ↦ (1 : ℝ)) y| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const (1 : ℝ)) (Eventually.of_forall fun y ↦ abs_indicator_one_le_one_ex3 S y)
    _ = 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal zero_le_one]

private lemma ex3CondCdf23Branch0_abs_le_one (t : ℝ) : |ex3CondCdf23Branch0 t| ≤ 1 := by
  rw [ex3CondCdf23Branch0_apply]
  split_ifs with h0 h1
  · simp
  · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp h0, h1.le⟩
    have hc := ex3Cubic_mapsTo_Icc ht01
    rw [abs_of_nonneg hc.1]; exact hc.2
  · simp

private lemma ex3CondCdf23Branch1_abs_le_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    |ex3CondCdf23Branch1 x t| ≤ 1 := by
  have h := integral_Ioc_indicator_ex3F2_le 1 x t
  rw [ite_eq_left ⟨rfl, hx⟩] at h
  rw [← h]
  exact abs_integral_Ioc_indicator_le_one_ex3 _

private lemma comap_ae_eq_indep_ex3 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {f g : Ω → ℝ} {Ψ : MeasurableSpace Ω}
    (hfg : f =ᵐ[P] g) (hind : Indep (MeasurableSpace.comap f inferInstance) Ψ P) :
    Indep (MeasurableSpace.comap g inferInstance) Ψ P := by
  rw [Indep_iff] at hind ⊢
  rintro _ B ⟨E, hE, rfl⟩ hB
  have h1 : g ⁻¹' E =ᵐ[P] f ⁻¹' E := hfg.mono fun ω hω ↦ by simp only [mem_preimage, hω]
  have h2 : g ⁻¹' E ∩ B =ᵐ[P] f ⁻¹' E ∩ B :=
    hfg.mono fun ω hω ↦ by simp only [mem_inter_iff, mem_preimage, hω]
  rw [measure_congr h2, measure_congr h1]
  exact hind (f ⁻¹' E) B ⟨E, hE, rfl⟩ hB

private lemma ex3_BX_integral_formula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {B : Ω → Fin 2} {X : Ω → ℝ}
    (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hBX_indep : IndepFun B X P)
    {g₁ : ℝ → ℝ} (hg₁ : Measurable g₁) (hg₁_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |g₁ x| ≤ 1)
    {g₀ : ℝ} (hg₀_bdd : |g₀| ≤ 1) :
    ∫ ω, (if B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then g₁ (X ω) else g₀) ∂P =
      (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, g₁ x) + (1 / 2 : ℝ) * g₀ := by
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let h : Fin 2 × ℝ → ℝ := fun p ↦ if p.1 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 then g₁ p.2 else g₀
  have hs : MeasurableSet {p : Fin 2 × ℝ | p.1 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
    (measurable_fst (measurableSet_singleton 1)).inter (measurable_snd measurableSet_Ioo)
  have hh_meas : Measurable h := Measurable.ite hs (hg₁.comp measurable_snd) measurable_const
  have hBX_meas : Measurable[mΩ] (fun ω ↦ (B ω, X ω)) := hB.prodMk hX
  have hBX_law : HasLaw (fun ω ↦ (B ω, X ω)) (ex3BernoulliHalf.prod μ₀₁) P := by
    let _ : MeasurableSpace Ω := mΩ
    exact hBX_indep.hasLaw_prod hB_law hX_law
  have hh_int : Integrable h (ex3BernoulliHalf.prod μ₀₁) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; dsimp only [h]; split_ifs with hp
      · exact hg₁_bdd p.2 hp.2
      · exact hg₀_bdd)
  change ∫ ω, h (B ω, X ω) ∂P = _
  rw [← integral_map (m := mΩ) hBX_meas.aemeasurable hh_meas.aestronglyMeasurable,
    hBX_law.map_eq, integral_prod _ hh_int, integral_ex3BernoulliHalf]
  have h0 : ∫ x : ℝ, h (0, x) ∂μ₀₁ = g₀ := by
    have heq : (fun x : ℝ ↦ h (0, x)) = fun _ ↦ g₀ := by
      ext x; simp only [h, Fin.isValue, zero_ne_one, false_and, ↓reduceIte]
    rw [heq, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have h1 : ∫ x : ℝ, h (1, x) ∂μ₀₁ = ∫ x in Ioo (0 : ℝ) 1, g₁ x := by
    have hae : (fun x : ℝ ↦ h (1, x)) =ᵐ[μ₀₁] g₁ := by
      have h_ioo : (fun x : ℝ ↦ h (1, x)) =ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)] g₁ :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by simp only [h, true_and, hx,
          ↓reduceIte]
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_ioo
    rw [integral_congr_ae hae, integral_Ioc_eq_integral_Ioo]
  rw [h0, h1]
  ring

/-- **Example 6.3 (Eqs. 715–730)**: Conditional CDF of `Z₂₃ = Z(F₂, F₃⁻¹(U₃), V₂)` given
`(B, X)`. -/
theorem ex3_Z23_condExp_given_BX {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {B : Ω → Fin 2} {X Y U3 : Ω → ℝ} (V2 : Ω → ℝ)
    (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hY : Measurable[mΩ] Y) (hU3 : Measurable[mΩ] U3)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU3_law : HasLaw U3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_indep : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P)
    (t : ℝ) :
    P[({ω | pitZ (ex3F2 (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V2 ω) ≤ t}).indicator
        (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ if B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then ex3CondCdf23Branch1 (X ω) t
        else ex3CondCdf23Branch0 t := by
  let Ψ : MeasurableSpace Ω :=
    MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance
  have hΨ : Ψ ≤ mΩ := sup_le hB.comap_le hX.comap_le
  let Z23 : Ω → ℝ := fun ω ↦ pitZ (ex3F2 (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V2 ω)
  have hZ_ae : ({ω | Z23 ω ≤ t}).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
      fun ω ↦ ({p : (Fin 2 × ℝ) × ℝ | ex3F2 p.1.1 p.1.2 p.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ))
        ((B ω, X ω), Y ω) := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU3 hU3_law] with ω hω
    have h_eq : Z23 ω = ex3F2 (B ω) (X ω) (Y ω) := by
      dsimp only [Z23]
      rw [quantileCdf_ex3F3 (Y ω) hω,
        pitZ_eq_of_continuousAt (continuous_ex3F2 (B ω) (X ω)).continuousAt]
    change (if Z23 ω ≤ t then (1 : ℝ) else 0) = if ex3F2 (B ω) (X ω) (Y ω) ≤ t then 1 else 0
    rw [h_eq]
  let Sf : Set ((Fin 2 × ℝ) × ℝ) := {p : (Fin 2 × ℝ) × ℝ | ex3F2 p.1.1 p.1.2 p.2 ≤ t}
  let f : (Fin 2 × ℝ) × ℝ → ℝ := Sf.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := by
    refine measurable_const.indicator ?_
    have heval : Measurable (fun p : (Fin 2 × ℝ) × ℝ ↦ ex3F2 p.1.1 p.1.2 p.2) :=
      measurable_eval_cdfFun_uncurry.comp
        ((measurable_ex3F2.comp measurable_fst).prodMk measurable_snd)
    exact heval measurableSet_Iic
  have hBX_Ψ : Measurable[Ψ] (fun ω ↦ (B ω, X ω)) :=
    (Measurable.of_comap_le le_sup_left).prodMk (Measurable.of_comap_le le_sup_right)
  have h_ce := condExp_comp_of_indep hΨ hBX_Ψ hY hY_indep hf_meas
    ⟨1, fun p ↦ abs_indicator_one_le_one_ex3 Sf p⟩
  rw [hY_law.map_eq] at h_ce
  refine (condExp_congr_ae hZ_ae).trans (h_ce.trans (Eventually.of_forall fun ω ↦ ?_))
  exact integral_Ioc_indicator_ex3F2_le (B ω) (X ω) t

/-- **Example 6.3 (Eqs. 733–739)**: Marginal probability `ℙ(Z₂₃ ≤ t)`. -/
theorem ex3_Z23_probReal_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {B : Ω → Fin 2} {X Y U3 : Ω → ℝ} (V2 : Ω → ℝ)
    (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hY : Measurable[mΩ] Y) (hU3 : Measurable[mΩ] U3)
    (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU3_law : HasLaw U3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hBX_indep : IndepFun B X P)
    (hY_indep : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P)
    (t : ℝ) :
    P.real {ω | pitZ (ex3F2 (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V2 ω) ≤ t} =
      if t < 0 then 0 else if t < 1 then t else 1 := by
  let Z23 : Ω → ℝ := fun ω ↦ pitZ (ex3F2 (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V2 ω)
  let Z0 : Ω → ℝ := fun ω ↦ ex3F2 (B ω) (X ω) (Y ω)
  have hZ0_meas : Measurable[mΩ] Z0 :=
    measurable_eval_cdfFun_uncurry.comp ((measurable_ex3F2.comp (hB.prodMk hX)).prodMk hY)
  have h_set_ae : ({ω | Z23 ω ≤ t} : Set Ω) =ᵐ[P] {ω | Z0 ω ≤ t} := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU3 hU3_law] with ω hω
    have h_eq : Z23 ω = Z0 ω := by
      dsimp only [Z23, Z0]
      rw [quantileCdf_ex3F3 (Y ω) hω,
        pitZ_eq_of_continuousAt (continuous_ex3F2 (B ω) (X ω)).continuousAt]
    simp only [h_eq]
  rw [measureReal_congr h_set_ae]
  have h_ind_eq : P.real {ω | Z0 ω ≤ t} =
      ∫ ω, ({ω' | Z0 ω' ≤ t}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [show {ω | Z0 ω ≤ t} = Z0 ⁻¹' Iic t from rfl,
      integral_indicator (hZ0_meas measurableSet_Iic), setIntegral_const, smul_eq_mul, mul_one]
  have h_ce := ex3_Z23_condExp_given_BX V2 hB hX hY hU3 hY_law hU3_law hY_indep t
  have h_ce_Z0 : P[({ω' | Z0 ω' ≤ t}).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ if B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then ex3CondCdf23Branch1 (X ω) t
        else ex3CondCdf23Branch0 t := by
    refine (condExp_congr_ae ?_).trans h_ce
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU3 hU3_law] with ω hω
    have h_eq : Z23 ω = Z0 ω := by
      dsimp only [Z23, Z0]
      rw [quantileCdf_ex3F3 (Y ω) hω,
        pitZ_eq_of_continuousAt (continuous_ex3F2 (B ω) (X ω)).continuousAt]
    change (if Z0 ω ≤ t then (1 : ℝ) else 0) = if Z23 ω ≤ t then 1 else 0
    rw [h_eq]
  rw [h_ind_eq, ← integral_condExp (sup_le hB.comap_le hX.comap_le), integral_congr_ae h_ce_Z0]
  have hg1_meas : Measurable (fun x : ℝ ↦ ex3CondCdf23Branch1 x t) := by
    have heq : (fun x : ℝ ↦ ex3CondCdf23Branch1 x t) =
        fun x ↦ if t < 0 then 0 else if t < x then (2 * x / 3) * t else if t < 1 then t else 1 :=
      funext fun x ↦ ex3CondCdf23Branch1_apply x t
    rw [heq]
    refine Measurable.ite (MeasurableSet.const _) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (((measurable_const.mul measurable_id).div_const 3).mul measurable_const) measurable_const)
  rw [ex3_BX_integral_formula hB hX hB_law hX_law hBX_indep hg1_meas
    (fun x hx ↦ ex3CondCdf23Branch1_abs_le_one hx t) (ex3CondCdf23Branch0_abs_le_one t),
    ex3CondCdf23_integral_eq t]

/-- **Example 6.3 (line 741)**: `Z₂₃ = Z(F₂, F₃⁻¹(U₃), V₂)` has distribution `𝒰([0, 1])`. -/
theorem ex3_Z23_hasLaw_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {B : Ω → Fin 2} {X Y U3 V2 : Ω → ℝ}
    (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hY : Measurable[mΩ] Y) (hU3 : Measurable[mΩ] U3)
    (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU3_law : HasLaw U3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hBX_indep : IndepFun B X P)
    (hY_indep : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P) :
    HasLaw (fun ω ↦ pitZ (ex3F2 (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V2 ω))
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  let Z23 : Ω → ℝ := fun ω ↦ pitZ (ex3F2 (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V2 ω)
  let Z0 : Ω → ℝ := fun ω ↦ ex3F2 (B ω) (X ω) (Y ω)
  have hZ0_meas : Measurable[mΩ] Z0 :=
    measurable_eval_cdfFun_uncurry.comp ((measurable_ex3F2.comp (hB.prodMk hX)).prodMk hY)
  have hZ_ae : Z0 =ᵐ[P] Z23 := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU3 hU3_law] with ω hω
    dsimp only [Z23, Z0]
    rw [quantileCdf_ex3F3 (Y ω) hω,
      pitZ_eq_of_continuousAt (continuous_ex3F2 (B ω) (X ω)).continuousAt]
  have hZ0_law : HasLaw Z0 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
    refine ⟨hZ0_meas.aemeasurable, Measure.ext_of_Iic _ _ fun t ↦ ?_⟩
    rw [Measure.map_apply (mα := mΩ) hZ0_meas measurableSet_Iic]
    have h_prob : P (Z0 ⁻¹' Iic t) =
        ENNReal.ofReal (if t < 0 then 0 else if t < 1 then t else 1) := by
      have hpr := ex3_Z23_probReal_eq V2 hB hX hY hU3 hB_law hX_law hY_law hU3_law hBX_indep
        hY_indep t
      have h_eq : ({ω | Z23 ω ≤ t} : Set Ω) =ᵐ[P] Z0 ⁻¹' Iic t := by
        filter_upwards [hZ_ae] with ω hω
        simp only [mem_preimage, mem_Iic, hω]
      rw [← hpr, measureReal_congr h_eq, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top P (Z0 ⁻¹' Iic t))]
    rw [h_prob, Measure.restrict_apply measurableSet_Iic]
    rcases lt_or_ge t 0 with ht0 | ht0
    · rw [ite_eq_left ht0, ENNReal.ofReal_zero]
      have hemp : Iic t ∩ Ioc (0 : ℝ) 1 = ∅ := by
        ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩; linarith
      rw [hemp, measure_empty]
    · rcases lt_or_ge t 1 with ht1 | ht1
      · rw [ite_eq_right (not_lt_of_ge ht0), ite_eq_left ht1]
        have hinter : Iic t ∩ Ioc (0 : ℝ) 1 = Ioc 0 t := by
          ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht1.le⟩⟩
        rw [hinter, Real.volume_Ioc, sub_zero]
      · rw [ite_eq_right (not_lt_of_ge ht0), ite_eq_right (not_lt_of_ge ht1), ENNReal.ofReal_one]
        have hinter : Iic t ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 := by
          ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨h2.trans ht1, h1, h2⟩⟩
        rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  exact hZ0_law.congr hZ_ae.symm

/-- **Example 6.3 (Eqs. 777–802)**: Conditional CDF of `Z₁₂ = Z(F₁, F₂⁻¹(U₂), V₁)` given
`(A, B, X)`. -/
theorem ex3_Z12_condExp_given_ABX {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X U2 : Ω → ℝ} (V1 : Ω → ℝ)
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hU2 : Measurable[mΩ] U2)
    (hU2_law : HasLaw U2 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU2_indep : Indep (MeasurableSpace.comap U2 inferInstance)
      (MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance) P)
    (t : ℝ) :
    P[({ω | pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F2 (B ω) (X ω)) (U2 ω)) (V1 ω) ≤
      t}).indicator
        (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦
        if A ω = 0 ∧ B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then ex3CondCdf12Branch01 (X ω) t
        else if A ω = 1 ∧ B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then ex3CondCdf12Branch11 (X ω) t
        else if t < 0 then 0 else if t < 1 then t else 1 := by
  let Ψ : MeasurableSpace Ω :=
    MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
      MeasurableSpace.comap X inferInstance
  have hΨ : Ψ ≤ mΩ := sup_le (sup_le hA.comap_le hB.comap_le) hX.comap_le
  let Z12 : Ω → ℝ := fun ω ↦
    pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F2 (B ω) (X ω)) (U2 ω)) (V1 ω)
  let Sf : Set (((Fin 2 × Fin 2) × ℝ) × ℝ) :=
    {p | ex3F1 p.1.1.1 p.1.1.2 p.1.2 (quantileCdf (ex3F2 p.1.1.2 p.1.2) (clampIoo p.2).1) ≤ t}
  let f : ((Fin 2 × Fin 2) × ℝ) × ℝ → ℝ := Sf.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := by
    refine measurable_const.indicator ?_
    have hF1 : Measurable (fun p : ((Fin 2 × Fin 2) × ℝ) × ℝ ↦ ex3F1 p.1.1.1 p.1.1.2 p.1.2) :=
      measurable_ex3F1.comp measurable_fst
    have hF2 : Measurable (fun p : ((Fin 2 × Fin 2) × ℝ) × ℝ ↦ ex3F2 p.1.1.2 p.1.2) :=
      measurable_ex3F2.comp (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))
    have hq : Measurable (fun p : ((Fin 2 × Fin 2) × ℝ) × ℝ ↦
        quantileCdf (ex3F2 p.1.1.2 p.1.2) (clampIoo p.2).1) :=
      measurable_quantileCdf.comp (hF2.prodMk (measurable_clampIoo.comp measurable_snd))
    exact (measurable_eval_cdfFun_uncurry.comp (hF1.prodMk hq)) measurableSet_Iic
  have hZ_ae : ({ω | Z12 ω ≤ t}).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
      fun ω ↦ f (((A ω, B ω), X ω), U2 ω) := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU2 hU2_law] with ω hω
    have h_eq : Z12 ω = ex3F1 (A ω) (B ω) (X ω)
        (quantileCdf (ex3F2 (B ω) (X ω)) (clampIoo (U2 ω)).1) := by
      dsimp only [Z12]
      rw [clampIoo_eq_of_mem hω,
        pitZ_eq_of_continuousAt (continuous_ex3F1 (A ω) (B ω) (X ω)).continuousAt]
    change (if Z12 ω ≤ t then (1 : ℝ) else 0) =
      if ex3F1 (A ω) (B ω) (X ω) (quantileCdf (ex3F2 (B ω) (X ω)) (clampIoo (U2 ω)).1) ≤ t
        then 1 else 0
    rw [h_eq]
  have hABX_Ψ : Measurable[Ψ] (fun ω ↦ ((A ω, B ω), X ω)) :=
    ((Measurable.of_comap_le (le_sup_left.trans le_sup_left)).prodMk
      (Measurable.of_comap_le (le_sup_right.trans le_sup_left))).prodMk
      (Measurable.of_comap_le le_sup_right)
  have h_ce := condExp_comp_of_indep hΨ hABX_Ψ hU2 hU2_indep hf_meas
    ⟨1, fun p ↦ abs_indicator_one_le_one_ex3 Sf p⟩
  rw [hU2_law.map_eq] at h_ce
  refine (condExp_congr_ae hZ_ae).trans (h_ce.trans (Eventually.of_forall fun ω ↦ ?_))
  have h_ae_int :
      (fun u : ℝ ↦ f (((A ω, B ω), X ω), u)) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 1)]
      ({u : ℝ | ex3F1 (A ω) (B ω) (X ω) (quantileCdf (ex3F2 (B ω) (X ω)) u) ≤ t}).indicator
        (fun _ ↦ (1 : ℝ)) := by
    have h_ioo :
        (fun u : ℝ ↦ f (((A ω, B ω), X ω), u)) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 1)]
        ({u : ℝ | ex3F1 (A ω) (B ω) (X ω) (quantileCdf (ex3F2 (B ω) (X ω)) u) ≤ t}).indicator
          (fun _ ↦ (1 : ℝ)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
      simp only [f, Sf, Set.indicator_apply, Set.mem_ofPred_eq, clampIoo_eq_of_mem hu]
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_ioo
  dsimp only
  rw [integral_congr_ae h_ae_int]
  exact integral_Ioc_indicator_ex3F1_quantile_ex3F2_le (A ω) (B ω) (X ω) t

/-- **Example 6.3 (Eqs. 805–812)**: Conditional CDF of `Z₁₂ = Z(F₁, F₂⁻¹(U₂), V₁)` given
`(B, X)`. -/
theorem ex3_Z12_condExp_given_BX {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X U2 : Ω → ℝ} (V1 : Ω → ℝ)
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hU2 : Measurable[mΩ] U2)
    (hA_law : HasLaw A ex3BernoulliHalf P)
    (hU2_law : HasLaw U2 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hA_indep : Indep (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P)
    (hU2_indep : Indep (MeasurableSpace.comap U2 inferInstance)
      (MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance) P)
    (t : ℝ) :
    P[({ω | pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F2 (B ω) (X ω)) (U2 ω)) (V1 ω) ≤
      t}).indicator
        (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun _ ↦ if t < 0 then 0 else if t < 1 then t else 1 := by
  let Ψ₁ : MeasurableSpace Ω :=
    MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance
  let Ψ₂ : MeasurableSpace Ω := MeasurableSpace.comap A inferInstance ⊔ Ψ₁
  have hΨ₁ : Ψ₁ ≤ mΩ := sup_le hB.comap_le hX.comap_le
  have hΨ₂ : Ψ₂ ≤ mΩ := sup_le hA.comap_le hΨ₁
  have hΨ₁₂ : Ψ₁ ≤ Ψ₂ := le_sup_right
  have hΨ₂_eq : Ψ₂ = MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
      MeasurableSpace.comap X inferInstance := by
    dsimp only [Ψ₂, Ψ₁]
    rw [sup_assoc]
  let Z12 : Ω → ℝ := fun ω ↦
    pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F2 (B ω) (X ω)) (U2 ω)) (V1 ω)
  have h_step1 := ex3_Z12_condExp_given_ABX V1 hA hB hX hU2 hU2_law (hΨ₂_eq ▸ hU2_indep) t
  rw [← hΨ₂_eq] at h_step1
  let g : (Fin 2 × ℝ) × Fin 2 → ℝ := fun p ↦
    if p.2 = 0 ∧ p.1.1 = 1 ∧ p.1.2 ∈ Ioo (0 : ℝ) 1 then ex3CondCdf12Branch01 p.1.2 t
    else if p.2 = 1 ∧ p.1.1 = 1 ∧ p.1.2 ∈ Ioo (0 : ℝ) 1 then ex3CondCdf12Branch11 p.1.2 t
    else if t < 0 then 0 else if t < 1 then t else 1
  have hs0 : MeasurableSet {p : (Fin 2 × ℝ) × Fin 2 |
      p.2 = 0 ∧ p.1.1 = 1 ∧ p.1.2 ∈ Ioo (0 : ℝ) 1} :=
    (measurable_snd (measurableSet_singleton 0)).inter
      (((measurable_fst.comp measurable_fst) (measurableSet_singleton 1)).inter
        ((measurable_snd.comp measurable_fst) measurableSet_Ioo))
  have hs1 : MeasurableSet {p : (Fin 2 × ℝ) × Fin 2 |
      p.2 = 1 ∧ p.1.1 = 1 ∧ p.1.2 ∈ Ioo (0 : ℝ) 1} :=
    (measurable_snd (measurableSet_singleton 1)).inter
      (((measurable_fst.comp measurable_fst) (measurableSet_singleton 1)).inter
        ((measurable_snd.comp measurable_fst) measurableSet_Ioo))
  have hg_meas : Measurable g := by
    have h01 : Measurable (fun p : (Fin 2 × ℝ) × Fin 2 ↦ ex3CondCdf12Branch01 p.1.2 t) := by
      have heq : (fun p : (Fin 2 × ℝ) × Fin 2 ↦ ex3CondCdf12Branch01 p.1.2 t) =
          fun p ↦ if t < 0 then 0 else if t < 2 * p.1.2 / 3 then (3 / 2 : ℝ) * t
            else if t < p.1.2 then p.1.2 else if t < 1 then t else 1 :=
        funext fun p ↦ ex3CondCdf12Branch01_apply p.1.2 t
      rw [heq]
      have hx : Measurable (fun p : (Fin 2 × ℝ) × Fin 2 ↦ p.1.2) :=
        measurable_snd.comp measurable_fst
      exact Measurable.ite (MeasurableSet.const _) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const ((measurable_const.mul hx).div_const 3))
          measurable_const
          (Measurable.ite (measurableSet_lt measurable_const hx) hx measurable_const))
    have h11 : Measurable (fun p : (Fin 2 × ℝ) × Fin 2 ↦ ex3CondCdf12Branch11 p.1.2 t) := by
      have heq : (fun p : (Fin 2 × ℝ) × Fin 2 ↦ ex3CondCdf12Branch11 p.1.2 t) =
          fun p ↦ if t < 0 then 0 else if t < 2 * p.1.2 / 3 then (1 / 2 : ℝ) * t
            else if t < p.1.2 then 2 * t - p.1.2 else if t < 1 then t else 1 :=
        funext fun p ↦ ex3CondCdf12Branch11_apply p.1.2 t
      rw [heq]
      have hx : Measurable (fun p : (Fin 2 × ℝ) × Fin 2 ↦ p.1.2) :=
        measurable_snd.comp measurable_fst
      exact Measurable.ite (MeasurableSet.const _) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const ((measurable_const.mul hx).div_const 3))
          measurable_const
          (Measurable.ite (measurableSet_lt measurable_const hx)
            (measurable_const.sub hx) measurable_const))
    exact Measurable.ite hs0 h01 (Measurable.ite hs1 h11 measurable_const)
  have hg_bdd : ∃ C : ℝ, ∀ p, |g p| ≤ C := by
    refine ⟨max 1 (2 * |t| + 2), fun p ↦ ?_⟩
    dsimp only [g]
    split_ifs with h0 h1 ht0 ht1
    · rw [ex3CondCdf12Branch01_apply]; split_ifs with a b c d
      · rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)
      · have h0t : 0 ≤ t := not_lt.mp a
        rw [abs_of_nonneg (mul_nonneg (by norm_num) h0t)]
        exact (by linarith [b, h0.2.2.2] : (3 / 2 : ℝ) * t ≤ 1).trans (le_max_left _ _)
      · rw [abs_of_nonneg h0.2.2.1.le]; exact h0.2.2.2.le.trans (le_max_left _ _)
      · exact (by linarith [abs_nonneg t] : |t| ≤ 2 * |t| + 2).trans (le_max_right _ _)
      · rw [abs_one]; exact le_max_left _ _
    · rw [ex3CondCdf12Branch11_apply]; split_ifs with a b c d
      · rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)
      · have h0t : 0 ≤ t := not_lt.mp a
        rw [abs_of_nonneg (mul_nonneg (by norm_num) h0t)]
        exact (by linarith [h1.2.2.2] : (1 / 2 : ℝ) * t ≤ 1).trans (le_max_left _ _)
      · have h2t : |2 * t - p.1.2| ≤ 2 * |t| + |p.1.2| := by
          calc |2 * t - p.1.2| ≤ |2 * t| + |p.1.2| := abs_sub _ _
            _ = 2 * |t| + |p.1.2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hx1 : |p.1.2| ≤ 1 := by rw [abs_of_nonneg h1.2.2.1.le]; exact h1.2.2.2.le
        exact (by linarith : |2 * t - p.1.2| ≤ 2 * |t| + 2).trans (le_max_right _ _)
      · exact (by linarith [abs_nonneg t] : |t| ≤ 2 * |t| + 2).trans (le_max_right _ _)
      · rw [abs_one]; exact le_max_left _ _
    · rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)
    · exact (by linarith [abs_nonneg t] : |t| ≤ 2 * |t| + 2).trans (le_max_right _ _)
    · rw [abs_one]; exact le_max_left _ _
  have hBX_Ψ₁ : Measurable[Ψ₁] (fun ω ↦ (B ω, X ω)) :=
    (Measurable.of_comap_le le_sup_left).prodMk (Measurable.of_comap_le le_sup_right)
  have h_comp := condExp_comp_of_indep hΨ₁ hBX_Ψ₁ hA hA_indep hg_meas hg_bdd
  rw [hA_law.map_eq] at h_comp
  have h_tower : P[({ω | Z12 ω ≤ t}).indicator (fun _ ↦ (1 : ℝ)) | Ψ₁] =ᵐ[P]
      P[P[({ω | Z12 ω ≤ t}).indicator (fun _ ↦ (1 : ℝ)) | Ψ₂] | Ψ₁] :=
    (condExp_condExp_of_le hΨ₁₂ hΨ₂).symm
  have h_congr := condExp_congr_ae (m := Ψ₁) h_step1
  refine h_tower.trans (h_congr.trans (h_comp.trans (Eventually.of_forall fun ω ↦ ?_)))
  dsimp only
  rw [integral_ex3BernoulliHalf]
  by_cases hBX : B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1
  · have hg0 : g ((B ω, X ω), 0) = ex3CondCdf12Branch01 (X ω) t := by
      dsimp only [g]; rw [ite_eq_left ⟨rfl, hBX⟩]
    have hg1 : g ((B ω, X ω), 1) = ex3CondCdf12Branch11 (X ω) t := by
      dsimp only [g]; rw [ite_eq_right (fun h ↦ by cases h.1), ite_eq_left ⟨rfl, hBX⟩]
    rw [hg0, hg1]
    exact ex3CondCdf12_avg_eq hBX.2 t
  · have hg0 : g ((B ω, X ω), 0) = if t < 0 then 0 else if t < 1 then t else 1 := by
      dsimp only [g]; rw [ite_eq_right (fun h ↦ hBX h.2), ite_eq_right (fun h ↦ hBX h.2)]
    have hg1 : g ((B ω, X ω), 1) = if t < 0 then 0 else if t < 1 then t else 1 := by
      dsimp only [g]; rw [ite_eq_right (fun h ↦ hBX h.2), ite_eq_right (fun h ↦ hBX h.2)]
    rw [hg0, hg1]; ring

/-- **Example 6.3 (line 813)**: `Z₁₂ = Z(F₁, F₂⁻¹(U₂), V₁)` has law `𝒰([0, 1])` and is
independent of `σ(B, X)`. -/
theorem ex3_Z12_hasLaw_uniform_and_indep_BX {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X U2 V1 : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hU2 : Measurable[mΩ] U2)
    (hA_law : HasLaw A ex3BernoulliHalf P)
    (hU2_law : HasLaw U2 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hA_indep : Indep (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P)
    (hU2_indep : Indep (MeasurableSpace.comap U2 inferInstance)
      (MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance) P) :
    HasLaw (fun ω ↦ pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F2 (B ω) (X ω)) (U2 ω)) (V1 ω))
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
    Indep (MeasurableSpace.comap
        (fun ω ↦ pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F2 (B ω) (X ω)) (U2 ω)) (V1 ω))
        inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P := by
  let Z12 : Ω → ℝ := fun ω ↦
    pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F2 (B ω) (X ω)) (U2 ω)) (V1 ω)
  let Z0 : Ω → ℝ := fun ω ↦
    ex3F1 (A ω) (B ω) (X ω) (quantileCdf (ex3F2 (B ω) (X ω)) (clampIoo (U2 ω)).1)
  have hZ0_meas : Measurable[mΩ] Z0 :=
    measurable_eval_cdfFun_uncurry.comp
      ((measurable_ex3F1.comp ((hA.prodMk hB).prodMk hX)).prodMk
        (measurable_quantileCdf.comp
          ((measurable_ex3F2.comp (hB.prodMk hX)).prodMk (measurable_clampIoo.comp hU2))))
  have hZ_ae : Z0 =ᵐ[P] Z12 := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU2 hU2_law] with ω hω
    dsimp only [Z0, Z12]
    rw [clampIoo_eq_of_mem hω,
      pitZ_eq_of_continuousAt (continuous_ex3F1 (A ω) (B ω) (X ω)).continuousAt]
  have h_iff := hasLaw_uniform_and_indep_iff_condExp_Iic (P := P)
    (sup_le hB.comap_le hX.comap_le) hZ0_meas
  have h_cond : ∀ t ∈ Ioo (0 : ℝ) 1,
      P[(Z0 ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun _ ↦ t := by
    intro t ht
    have h_ae_ind : (Z0 ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        ({ω | Z12 ω ≤ t}).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hZ_ae] with ω hω
      change (if Z0 ω ≤ t then (1 : ℝ) else 0) = if Z12 ω ≤ t then 1 else 0
      rw [hω]
    refine (condExp_congr_ae h_ae_ind).trans
      ((ex3_Z12_condExp_given_BX V1 hA hB hX hU2 hA_law hU2_law hA_indep hU2_indep t).trans
        (Eventually.of_forall fun _ ↦ ?_))
    rw [ite_eq_right (not_lt_of_gt ht.1), ite_eq_left ht.2]
  obtain ⟨hLaw0, hInd0⟩ := h_iff.mpr h_cond
  exact ⟨hLaw0.congr hZ_ae.symm, comap_ae_eq_indep_ex3 hZ_ae hInd0⟩

end Papers.arxiv_2606_31621

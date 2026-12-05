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
public import «Papers».arxiv_2606_31621.SyntheticObservations
public import «Papers».arxiv_2606_31621.Revisions
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Forecast Revision Quantiles and Auto-Calibration Tests

This module formalizes the remaining Section 5 results of
*Calibrated Probability Forecast Sequences and Measure-Valued Martingales* (`arXiv:2606.31621v1`):

* `tendsto_forecastRevision_nhdsGT_zero` and `cdf_pitZ_quantile_eq`: the piecewise cumulative
  distribution function of `Z(F, G⁻¹(U), V)` for i.i.d. `𝒰([0, 1])` variables `U, V`, expressed
  via `forecastRevision F G` and its right-hand limit at `0` (Section 5, lines 477–486).
* `condExp_forecastRevision_eq_id_iff`: characterization of `𝔼[R(F, G) | Ψ] = I` in terms of
  `R(F, G)⁻¹(U)` having law `𝒰([0, 1])` and being independent of `Ψ` (Lemma 5.4, lines 556–573).
* `revPitSeq`, `fixedAutoCalibrated_revInv_iff`, and `fixedAutoCalibrated_revInv_iIndepFun`:
  equivalence between fixed-event auto-calibration of `(F_0, ..., F_n)` for `Y` and
  `𝒰([0, 1])`-uniformity plus prefix-independence (and i.i.d. `𝒰([0, 1])` joint law) of the
  revision-quantile sequence `Z_i = R(F_i, F_{i+1})⁻¹(U_i)` and `Z_n = R(F_n, φ(δ_Y))⁻¹(U_n)`
  (Corollary 5.5, lines 577–589).

## Source correspondence

* Section 5 (`\label{revisions}`), lines 477–486: `tendsto_forecastRevision_nhdsGT_zero`,
  `cdf_pitZ_quantile_eq`.
* Section 5 (`\label{revisions}`), lines 556–573: `condExp_forecastRevision_eq_id_iff` (Lemma 5.4).
* Section 5 (`\label{revisions}`), lines 577–589: `revPitSeq`, `fixedAutoCalibrated_revInv_iff`,
  `fixedAutoCalibrated_revInv_iIndepFun` (Corollary 5.5).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Piecewise CDF of `Z(F, G⁻¹(U), V)` (Section 5, lines 477–486) -/

section RevisionQuantileCDF

private lemma abs_indicator_one_le_one {α : Type*} (S : Set α) (x : α) :
    |S.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

private lemma map_quantileCdf_uniform (G : CdfFun) :
    Measure.map (fun u : ℝ ↦ quantileCdf G (clampIoo u).1)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) =
      (phiCdf.symm G : Measure ℝ) := by
  let q : ℝ → ℝ := fun u ↦ quantileCdf G (clampIoo u).1
  have hq : Measurable q :=
    measurable_quantileCdf.comp (measurable_const.prodMk measurable_clampIoo)
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [Measure.map_apply hq measurableSet_Iic]
  have h_ae_set : (q ⁻¹' Iic y : Set ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)]
      Iic (G y) := by
    have h_ioo : (q ⁻¹' Iic y : Set ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)]
        Iic (G y) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
      simp only [mem_preimage, mem_Iic, q]
      rw [clampIoo_eq_of_mem hu]
      exact quantileCdf_le_iff G hu y
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_ioo
  have hinter : Iic (G y) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (G y) := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (G.le_one y)⟩⟩
  rw [measure_congr h_ae_set, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Ioc,
    sub_zero, ← ENNReal.ofReal_toReal (measure_ne_top (phiCdf.symm G : Measure ℝ) (Iic y)),
    ← measureReal_def, phiCdf_symm_measure_Iic]

/-- Right-hand limit of `forecastRevision F G` at `0` equals the infimum of its values on
`(0, 1)` (Section 5, Eq. 481). -/
theorem tendsto_forecastRevision_nhdsGT_zero (F G : CdfFun) :
    Tendsto (forecastRevision F G) (𝓝[>] (0 : ℝ))
      (𝓝 (sInf ((forecastRevision F G) '' Ioo (0 : ℝ) 1))) := by
  let R := forecastRevision F G
  let S : Set ℝ := R '' Ioo (0 : ℝ) 1
  have hS_ne : S.Nonempty := ⟨R (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (R.mapsTo_Ioo hs).1⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨y, ⟨s₀, hs₀, rfl⟩, hy_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) hε)
  refine ⟨s₀, hs₀.1, fun {s} hs_pos hs_dist ↦ ?_⟩
  have hs_lt : s < s₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_pos), sub_zero] at hs_dist
    exact hs_dist
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs_pos, hs_lt.trans hs₀.2⟩
  have h_le : sInf S ≤ R s := csInf_le hS_bdd ⟨s, hs_Ioo, rfl⟩
  have h_ub : R s ≤ R s₀ := R.monotoneOn_Ioo hs_Ioo hs₀ hs_lt.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_le)]
  linarith

private lemma cdf_pitZ_quantile_Ioo {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] (F G : CdfFun) {U V : Ω → ℝ}
    (hU_meas : Measurable[mΩ] U) (hV_meas : Measurable[mΩ] V)
    (hU_law : ProbabilityTheory.HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV_law : ProbabilityTheory.HasLaw V ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hUV_indep : ProbabilityTheory.IndepFun U V P) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | pitZ F (quantileCdf G (U ω)) (V ω) ≤ t} = forecastRevision F G t := by
  let Z : Ω → ℝ := fun ω ↦ pitZ F (quantileCdf G (U ω)) (V ω)
  let Z₀ : Ω → ℝ := fun ω ↦ pitZ F (quantileCdf G (clampIoo (U ω)).1) (V ω)
  have hZ_ae : Z₀ =ᵐ[P] Z := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU_meas hU_law] with ω hω
    change pitZ F (quantileCdf G (clampIoo (U ω)).1) (V ω) =
      pitZ F (quantileCdf G (U ω)) (V ω)
    rw [clampIoo_eq_of_mem hω]
  have h_set_ae : ({ω | Z ω ≤ t} : Set Ω) =ᵐ[P] {ω | Z₀ ω ≤ t} := by
    filter_upwards [hZ_ae] with ω hω
    simp only [hω]
  rw [measureReal_congr h_set_ae]
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let UV : Ω → ℝ × ℝ := fun ω ↦ (U ω, V ω)
  have hUV_meas : Measurable[mΩ] UV := hU_meas.prodMk hV_meas
  have hUV_law : ProbabilityTheory.HasLaw UV (μ₀₁.prod μ₀₁) P := by
    let _ : MeasurableSpace Ω := mΩ
    exact hUV_indep.hasLaw_prod hU_law hV_law
  let q : ℝ → ℝ := fun u ↦ quantileCdf G (clampIoo u).1
  have hq : Measurable q :=
    measurable_quantileCdf.comp (measurable_const.prodMk measurable_clampIoo)
  let S_pit : Set (ℝ × ℝ) := {r : ℝ × ℝ | pitZ F r.1 r.2 ≤ t}
  have hS_pit : MeasurableSet S_pit :=
    (measurable_pitZ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      measurableSet_Iic
  let St : Set (ℝ × ℝ) := {uv : ℝ × ℝ | pitZ F (q uv.1) uv.2 ≤ t}
  have hSt : MeasurableSet St :=
    (measurable_pitZ.comp
      ((measurable_const.prodMk (hq.comp measurable_fst)).prodMk measurable_snd))
      measurableSet_Iic
  have h_pre : {ω | Z₀ ω ≤ t} = UV ⁻¹' St := rfl
  have h_real_eq : P.real {ω | Z₀ ω ≤ t} =
      ∫ uv : ℝ × ℝ, St.indicator (fun _ ↦ (1 : ℝ)) uv ∂(μ₀₁.prod μ₀₁) := by
    rw [h_pre, Measure.real, ← Measure.map_apply (mα := mΩ) hUV_meas hSt, hUV_law.map_eq,
      ← Measure.real]
    symm
    rw [integral_indicator hSt, setIntegral_const, smul_eq_mul, mul_one]
  rw [h_real_eq]
  have hSt_int : Integrable (St.indicator (fun _ ↦ (1 : ℝ))) (μ₀₁.prod μ₀₁) :=
    Integrable.of_bound (measurable_const.indicator hSt).aestronglyMeasurable 1
      (Eventually.of_forall fun uv ↦ by
        rw [Real.norm_eq_abs]
        exact abs_indicator_one_le_one St uv)
  rw [integral_prod _ hSt_int]
  let g : ℝ → ℝ := fun y ↦
    ∫ v in Ioc (0 : ℝ) 1, S_pit.indicator (fun _ ↦ (1 : ℝ)) (y, v)
  have hg_sm : StronglyMeasurable g :=
    (measurable_const.indicator hS_pit).stronglyMeasurable.integral_prod_right'
  have h_inner : (fun u : ℝ ↦ ∫ v : ℝ, St.indicator (fun _ ↦ (1 : ℝ)) (u, v) ∂μ₀₁) =
      fun u : ℝ ↦ g (q u) := rfl
  rw [h_inner, ← integral_map hq.aemeasurable hg_sm.aestronglyMeasurable,
    map_quantileCdf_uniform G, ← forecastRevision_apply_Ioo F G ht]

/-- **Section 5, Eqs. 479–485**: For independent `𝒰([0, 1])` random variables `U, V`, the
cumulative distribution function of `Z(F, G⁻¹(U), V)` is `0` for `t < 0`,
`lim_{s → 0⁺} R(F, G)(s)` at `t = 0`, `R(F, G)(t)` on `(0, 1)`, and `1` for `1 ≤ t`. -/
theorem cdf_pitZ_quantile_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] (F G : CdfFun) {U V : Ω → ℝ}
    (hU_meas : Measurable[mΩ] U) (hV_meas : Measurable[mΩ] V)
    (hU_law : ProbabilityTheory.HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV_law : ProbabilityTheory.HasLaw V ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hUV_indep : ProbabilityTheory.IndepFun U V P) (t : ℝ) :
    P.real {ω | pitZ F (quantileCdf G (U ω)) (V ω) ≤ t} =
      if t < 0 then 0
      else if t = 0 then sInf ((forecastRevision F G) '' Ioo (0 : ℝ) 1)
      else if t < 1 then forecastRevision F G t
      else 1 := by
  let Z : Ω → ℝ := fun ω ↦ pitZ F (quantileCdf G (U ω)) (V ω)
  have hV_Ioo : ∀ᵐ ω ∂P, V ω ∈ Ioo (0 : ℝ) 1 :=
    ae_mem_Ioo_of_hasLaw_uniform hV_meas hV_law
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ht0 hnot]
    have h_ae_not : ∀ᵐ ω ∂P, ¬ (Z ω ≤ t) := by
      filter_upwards [hV_Ioo] with ω hω
      have h0 : 0 ≤ Z ω := (pitZ_mem_Icc F (quantileCdf G (U ω)) ⟨hω.1.le, hω.2.le⟩).1
      linarith
    have h_eq : ({ω | Z ω ≤ t} : Set Ω) =ᵐ[P] (∅ : Set Ω) :=
      h_ae_not.mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact hω
    rw [measureReal_congr h_eq, measureReal_empty]
  · simp only [lt_irrefl, ↓reduceIte]
    let Z₀ : Ω → ℝ := fun ω ↦ pitZ F (quantileCdf G (clampIoo (U ω)).1) (V ω)
    have hq_meas : Measurable[mΩ] (fun ω ↦ quantileCdf G (clampIoo (U ω)).1) :=
      (measurable_quantileCdf.comp (measurable_const.prodMk measurable_clampIoo)).comp hU_meas
    have hZ₀_meas : Measurable[mΩ] Z₀ :=
      measurable_pitZ.comp ((measurable_const.prodMk hq_meas).prodMk hV_meas)
    have hZ_ae : Z₀ =ᵐ[P] Z := by
      filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU_meas hU_law] with ω hω
      change pitZ F (quantileCdf G (clampIoo (U ω)).1) (V ω) =
        pitZ F (quantileCdf G (U ω)) (V ω)
      rw [clampIoo_eq_of_mem hω]
    have h_set_ae : ({ω | Z ω ≤ 0} : Set Ω) =ᵐ[P] {ω | Z₀ ω ≤ 0} := by
      filter_upwards [hZ_ae] with ω hω
      simp only [hω]
    rw [measureReal_congr h_set_ae]
    let A : ℕ → Set Ω := fun n ↦ {ω | Z₀ ω ≤ 1 / ((n : ℝ) + 2)}
    have h_lim_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using h0
    have h_iInter : {ω | Z₀ ω ≤ 0} = ⋂ n : ℕ, A n := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_iInter, A]
      refine ⟨fun h n ↦ h.trans (by positivity), fun h ↦ ?_⟩
      exact ge_of_tendsto h_lim_zero (Eventually.of_forall h)
    have hA_anti : Antitone A := fun m n hmn ω (hω : Z₀ ω ≤ 1 / ((n : ℝ) + 2)) ↦
      (hω.trans (by gcongr) : Z₀ ω ≤ 1 / ((m : ℝ) + 2))
    have hA_meas : ∀ n : ℕ, NullMeasurableSet (A n) P := fun n ↦
      (hZ₀_meas measurableSet_Iic).nullMeasurableSet
    have h_meas_iInter : P {ω | Z₀ ω ≤ 0} = ⨅ n : ℕ, P (A n) := by
      rw [h_iInter]
      exact hA_anti.measure_iInter hA_meas ⟨0, measure_ne_top P _⟩
    have h_tendsto_P : Tendsto (fun n : ℕ ↦ P (A n)) atTop (𝓝 (P {ω | Z₀ ω ≤ 0})) := by
      rw [h_meas_iInter]
      exact tendsto_atTop_iInf fun _ _ hmn ↦ measure_mono (hA_anti hmn)
    have h_tendsto_real : Tendsto (fun n : ℕ ↦ P.real (A n)) atTop
        (𝓝 (P.real {ω | Z₀ ω ≤ 0})) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp h_tendsto_P
    have h_vals : (fun n : ℕ ↦ P.real (A n)) =
        fun n : ℕ ↦ forecastRevision F G (1 / ((n : ℝ) + 2)) := by
      ext n
      have h_eq_set : A n =ᵐ[P] {ω | Z ω ≤ 1 / ((n : ℝ) + 2)} := by
        filter_upwards [hZ_ae] with ω hω
        simp only [A, Set.mem_ofPred_eq, hω]
      have h_mem : 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity)]
        linarith
      rw [measureReal_congr h_eq_set,
        cdf_pitZ_quantile_Ioo F G hU_meas hV_meas hU_law hV_law hUV_indep h_mem]
    rw [h_vals] at h_tendsto_real
    have h_within : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_lim_zero
        (Eventually.of_forall fun _ ↦ by simp only [mem_Ioi]; positivity)
    have h_tendsto_rev := (tendsto_forecastRevision_nhdsGT_zero F G).comp h_within
    exact tendsto_nhds_unique h_tendsto_real h_tendsto_rev
  · have h_not_lt : ¬ t < 0 := not_lt.mpr ht0.le
    have h_ne : t ≠ 0 := ht0.ne'
    simp only [h_not_lt, h_ne, ↓reduceIte]
    rcases lt_or_ge t 1 with ht1 | ht1
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ht1 hnot]
      exact cdf_pitZ_quantile_Ioo F G hU_meas hV_meas hU_law hV_law hUV_indep ⟨ht0, ht1⟩
    · have h_not_lt1 : ¬ t < 1 := not_lt.mpr ht1
      simp only [h_not_lt1, ↓reduceIte]
      have h_ae_le : ∀ᵐ ω ∂P, Z ω ≤ t := by
        filter_upwards [hV_Ioo] with ω hω
        exact ((pitZ_mem_Icc F (quantileCdf G (U ω)) ⟨hω.1.le, hω.2.le⟩).2).trans ht1
      have h_eq : ({ω | Z ω ≤ t} : Set Ω) =ᵐ[P] (univ : Set Ω) :=
        h_ae_le.mono fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
          exact hω
      rw [measureReal_congr h_eq, probReal_univ]

end RevisionQuantileCDF

/-! ### Section 2: Revision Quantile Lemma (Lemma 5.4, lines 556–573) -/

section RevisionQuantileLemma

private lemma comap_ae_eq_indep_rq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {f g : Ω → ℝ} {Ψ : MeasurableSpace Ω}
    (hfg : f =ᵐ[P] g)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap f inferInstance) Ψ P) :
    ProbabilityTheory.Indep (MeasurableSpace.comap g inferInstance) Ψ P := by
  rw [ProbabilityTheory.Indep_iff] at hind ⊢
  rintro _ B ⟨E, hE, rfl⟩ hB
  have h1 : g ⁻¹' E =ᵐ[P] f ⁻¹' E := by
    filter_upwards [hfg] with ω hω
    simp only [mem_preimage, hω]
  have h2 : g ⁻¹' E ∩ B =ᵐ[P] f ⁻¹' E ∩ B := by
    filter_upwards [hfg] with ω hω
    simp only [mem_inter_iff, mem_preimage, hω]
  rw [measure_congr h2, measure_congr h1]
  exact hind (f ⁻¹' E) B ⟨E, hE, rfl⟩ hB

private lemma hasLaw_and_indep_congr_ae {Ω : Type*} {Ψ mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {μ : Measure ℝ}
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : Measurable[mΩ] Z₁) (h_ae : Z₁ =ᵐ[P] Z₂) :
    (ProbabilityTheory.HasLaw Z₁ μ P ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap Z₁ inferInstance) Ψ P) ↔
    (ProbabilityTheory.HasLaw Z₂ μ P ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap Z₂ inferInstance) Ψ P) := by
  have h_map : Measure.map Z₁ P = Measure.map Z₂ P := Measure.map_congr h_ae
  exact and_congr
    ⟨fun h ↦ ⟨hZ₁.aemeasurable.congr h_ae, h_map.symm.trans h.map_eq⟩,
      fun h ↦ ⟨hZ₁.aemeasurable, h_map.trans h.map_eq⟩⟩
    ⟨comap_ae_eq_indep_rq h_ae, comap_ae_eq_indep_rq h_ae.symm⟩

/-- **Lemma 5.4 (lines 556–573)**:
Let `F, G` be random distribution functions, `Ψ ≤ mΩ` a sub-`σ`-algebra, and `U ~ 𝒰([0, 1])`
independent of `σ(F, G, Ψ)`. Then `𝔼[R(F, G) | Ψ] = I` if and only if `R(F, G)⁻¹(U)` has law
`𝒰([0, 1])` and is independent of `Ψ`. -/
theorem condExp_forecastRevision_eq_id_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {F G : Ω → CdfFun} (hF : Measurable[mΩ] F) (hG : Measurable[mΩ] G)
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ)
    {U : Ω → ℝ} (hU_meas : Measurable[mΩ] U)
    (hU_law : ProbabilityTheory.HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.Indep (MeasurableSpace.comap U inferInstance)
      ((MeasurableSpace.comap F inferInstance ⊔ MeasurableSpace.comap G inferInstance) ⊔ Ψ) P) :
    IsCondExpectationRevision (fun ω ↦ forecastRevision (F ω) (G ω)) Ψ P (fun _ ↦ revId) ↔
      ProbabilityTheory.HasLaw (fun ω ↦ revInv (forecastRevision (F ω) (G ω)) (U ω))
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
      ProbabilityTheory.Indep
        (MeasurableSpace.comap
          (fun ω ↦ revInv (forecastRevision (F ω) (G ω)) (U ω)) inferInstance)
        Ψ P := by
  let R : Ω → RevisionFun := fun ω ↦ forecastRevision (F ω) (G ω)
  have hR_meas : Measurable[mΩ] R := measurable_forecastRevision.comp (hF.prodMk hG)
  let Z : Ω → ℝ := fun ω ↦ revInv (R ω) (U ω)
  let Z₀ : Ω → ℝ := fun ω ↦ revInv (R ω) (clampIoo (U ω)).1
  have hZ₀_meas : Measurable[mΩ] Z₀ :=
    measurable_revInv.comp (hR_meas.prodMk (measurable_clampIoo.comp hU_meas))
  have hZ_ae : Z₀ =ᵐ[P] Z := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU_meas hU_law] with ω hω
    change revInv (R ω) (clampIoo (U ω)).1 = revInv (R ω) (U ω)
    rw [clampIoo_eq_of_mem hω]
  rw [← hasLaw_and_indep_congr_ae (Ψ := Ψ) hZ₀_meas hZ_ae,
    hasLaw_uniform_and_indep_iff_condExp_Iic hΨ hZ₀_meas,
    isCondExpectationRevision_def, and_iff_right measurable_const]
  let Ψ₀ : MeasurableSpace Ω :=
    (MeasurableSpace.comap F inferInstance ⊔ MeasurableSpace.comap G inferInstance) ⊔ Ψ
  have hΨ₀ : Ψ₀ ≤ mΩ := sup_le (sup_le hF.comap_le hG.comap_le) hΨ
  have hR_Ψ₀ : Measurable[Ψ₀] R := by
    have hF_Ψ₀ : Measurable[Ψ₀] F := Measurable.of_comap_le (le_sup_left.trans le_sup_left)
    have hG_Ψ₀ : Measurable[Ψ₀] G := Measurable.of_comap_le (le_sup_right.trans le_sup_left)
    exact measurable_forecastRevision.comp (hF_Ψ₀.prodMk hG_Ψ₀)
  have h_ce_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      P[(Z₀ ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) | Ψ] =ᵐ[P] P[fun ω ↦ R ω t | Ψ] := by
    intro t ht
    let Sf : Set (RevisionFun × ℝ) := {p : RevisionFun × ℝ | (clampIoo p.2).1 ≤ p.1 t}
    let f : RevisionFun × ℝ → ℝ := Sf.indicator (fun _ ↦ (1 : ℝ))
    have hf : Measurable f :=
      measurable_const.indicator
        (measurableSet_le (measurable_subtype_coe.comp (measurable_clampIoo.comp measurable_snd))
          ((measurable_eval_revisionFun ht).comp measurable_fst))
    have hf_bdd : ∃ C : ℝ, ∀ p : RevisionFun × ℝ, |f p| ≤ C :=
      ⟨1, fun p ↦ abs_indicator_one_le_one Sf p⟩
    have h_indep_step := condExp_comp_of_indep hΨ₀ hR_Ψ₀ hU_meas hU_indep hf hf_bdd
    have hf_comp : (fun ω ↦ f (R ω, U ω)) = (Z₀ ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      have h_iff : (R ω, U ω) ∈ Sf ↔ ω ∈ Z₀ ⁻¹' Iic t :=
        (revInv_le_iff (R ω) (clampIoo (U ω)).2 ht).symm
      simp only [f, Set.indicator]
      split_ifs <;> tauto
    rw [hf_comp, hU_law.map_eq] at h_indep_step
    have h_int_eval : ∀ R₀ : RevisionFun,
        (∫ u : ℝ, f (R₀, u) ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) = R₀ t := by
      intro R₀
      have h_ae_eq : (fun u : ℝ ↦ f (R₀, u)) =ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)]
          (Iic (R₀ t)).indicator (fun _ ↦ (1 : ℝ)) := by
        have h_ioo : (fun u : ℝ ↦ f (R₀, u)) =ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)]
            (Iic (R₀ t)).indicator (fun _ ↦ (1 : ℝ)) := by
          refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
          simp only [f, Sf, Set.indicator_apply, Set.mem_ofPred_eq, clampIoo_eq_of_mem hu,
            Set.mem_Iic]
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_ioo
      have hR₀_mem : R₀ t ∈ Icc (0 : ℝ) 1 := R₀.mapsTo_Ioo ht
      have hinter : Iic (R₀ t) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (R₀ t) := by
        ext u
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hR₀_mem.2⟩⟩
      rw [integral_congr_ae h_ae_eq, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, hinter, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hR₀_mem.1]
    have h_step1 : P[(Z₀ ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) | Ψ₀] =ᵐ[P] fun ω ↦ R ω t := by
      filter_upwards [h_indep_step] with ω hω
      rw [hω, h_int_eval (R ω)]
    exact (condExp_condExp_of_le (le_sup_right : Ψ ≤ Ψ₀) hΨ₀).symm.trans
      (condExp_congr_ae h_step1)
  refine forall₂_congr fun t ht ↦ ?_
  constructor
  · intro h_rev
    have h1 := (h_ce_eq t ht).trans h_rev.symm
    filter_upwards [h1] with ω hω
    rw [hω, revId_apply_of_mem_Ioo ht]
  · intro h_z
    have h1 := (h_ce_eq t ht).symm.trans h_z
    filter_upwards [h1] with ω hω
    rw [revId_apply_of_mem_Ioo ht, hω]

end RevisionQuantileLemma

/-! ### Section 3: Revision Quantile Auto-Calibration Test (Corollary 5.5, lines 577–589) -/

section RevisionQuantileCorollary

/-- The revision-quantile PIT sequence `(Z_0, ..., Z_n)` associated with a fixed-event sequence
`(F_0, ..., F_n)` of random distribution functions, real observation `Y`, and independent uniform
draws `U_0, ..., U_n` (Section 5, Corollary 5.5, line 580):
`Z_j = R(F_j, F_{j+1})⁻¹(U_j)` for `0 ≤ j < n` and `Z_n = R(F_n, φ(δ_Y))⁻¹(U_n)`. -/
noncomputable def revPitSeq {Ω : Type*} {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun) (Y : Ω → ℝ) (U : Fin (n + 1) → Ω → ℝ) :
    Fin (n + 1) → Ω → ℝ :=
  Fin.snoc (α := fun _ ↦ Ω → ℝ)
    (fun j : Fin n ↦ fun ω ↦
      revInv (forecastRevision (F j.castSucc ω) (F j.succ ω)) (U j.castSucc ω))
    (fun ω ↦
      revInv (forecastRevision (F (Fin.last n) ω) (phiCdf (diracProbMeasure (Y ω))))
        (U (Fin.last n) ω))

/-- Unapplied unfolding characterization of `revPitSeq`. -/
theorem revPitSeq_def {Ω : Type*} {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun) (Y : Ω → ℝ) (U : Fin (n + 1) → Ω → ℝ) :
    revPitSeq F Y U =
      Fin.snoc (α := fun _ ↦ Ω → ℝ)
        (fun j : Fin n ↦ fun ω ↦
          revInv (forecastRevision (F j.castSucc ω) (F j.succ ω)) (U j.castSucc ω))
        (fun ω ↦
          revInv (forecastRevision (F (Fin.last n) ω) (phiCdf (diracProbMeasure (Y ω))))
            (U (Fin.last n) ω)) := by
  unfold revPitSeq
  rfl

/-- Evaluation of `revPitSeq` at an intermediate revision step `j.castSucc`. -/
@[simp] theorem revPitSeq_castSucc {Ω : Type*} {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun) (Y : Ω → ℝ) (U : Fin (n + 1) → Ω → ℝ)
    (j : Fin n) (ω : Ω) :
    revPitSeq F Y U j.castSucc ω =
      revInv (forecastRevision (F j.castSucc ω) (F j.succ ω)) (U j.castSucc ω) := by
  simp only [revPitSeq, Fin.snoc_castSucc]

/-- Evaluation of `revPitSeq` at the final observation step `Fin.last n`. -/
@[simp] theorem revPitSeq_last {Ω : Type*} {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun) (Y : Ω → ℝ) (U : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    revPitSeq F Y U (Fin.last n) ω =
      revInv (forecastRevision (F (Fin.last n) ω) (phiCdf (diracProbMeasure (Y ω))))
        (U (Fin.last n) ω) := by
  simp only [revPitSeq, Fin.snoc_last]

private lemma indep_mono_rq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {m₁ m₂ m₁' m₂' : MeasurableSpace Ω}
    (h : ProbabilityTheory.Indep m₁' m₂' P) (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') :
    ProbabilityTheory.Indep m₁ m₂ P := by
  rw [ProbabilityTheory.Indep_iff] at h ⊢
  intro A B hA hB
  exact h A B (h₁ A hA) (h₂ B hB)

private lemma indep_sup_right_of_indep_of_indep_sup_rq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h₁₂ : ProbabilityTheory.Indep m₁ m₂ P)
    (h₃ : ProbabilityTheory.Indep m₃ (m₁ ⊔ m₂) P) :
    ProbabilityTheory.Indep m₁ (m₂ ⊔ m₃) P := by
  let p₁ : Set (Set Ω) := {A : Set Ω | MeasurableSet[m₁] A}
  let p₂ : Set (Set Ω) :=
    {S : Set Ω | ∃ (B C : Set Ω), MeasurableSet[m₂] B ∧ MeasurableSet[m₃] C ∧ S = B ∩ C}
  refine ProbabilityTheory.IndepSets.indep (m1 := m₁) (m2 := m₂ ⊔ m₃) hm₁ (sup_le hm₂ hm₃)
    (p1 := p₁) (p2 := p₂) (fun _ h1 _ h2 _ ↦ h1.inter h2) ?_
    (@MeasurableSpace.generateFrom_measurableSet Ω m₁).symm ?_ ?_
  · rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    refine ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, ?_⟩
    ext ω
    simp only [mem_inter_iff]
    tauto
  · refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro B hB
        exact MeasurableSpace.measurableSet_generateFrom ⟨B, univ, hB, MeasurableSet.univ, by simp⟩
      · intro C hC
        exact MeasurableSpace.measurableSet_generateFrom ⟨univ, C, MeasurableSet.univ, hC, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨B, C, hB, hC, rfl⟩
      exact (le_sup_left (a := m₂) (b := m₃) B hB).inter (le_sup_right (a := m₂) (b := m₃) C hC)
  · rw [ProbabilityTheory.IndepSets_iff]
    rintro A _ hA ⟨B, C, hB, hC, rfl⟩
    have hAB_meas : MeasurableSet[m₁ ⊔ m₂] (A ∩ B) :=
      (le_sup_left (a := m₁) (b := m₂) A hA).inter (le_sup_right (a := m₁) (b := m₂) B hB)
    have hB_meas : MeasurableSet[m₁ ⊔ m₂] B := le_sup_right (a := m₁) (b := m₂) B hB
    have h1 : P ((A ∩ B) ∩ C) = P (A ∩ B) * P C :=
      (ProbabilityTheory.Indep_iff _ _ P).mp h₃.symm (A ∩ B) C hAB_meas hC
    have h2 : P (A ∩ B) = P A * P B :=
      (ProbabilityTheory.Indep_iff _ _ P).mp h₁₂ A B hA hB
    have h3 : P (B ∩ C) = P B * P C :=
      (ProbabilityTheory.Indep_iff _ _ P).mp h₃.symm B C hB_meas hC
    rw [← inter_assoc, h1, h2, h3, mul_assoc]

private lemma measurable_revPitSeq_clamp_castSucc {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    {F : Fin (n + 1) → Ω → CdfFun} {Y : Ω → ℝ} {U : Fin (n + 1) → Ω → ℝ} {j : Fin n}
    (hF1 : Measurable[m] (F j.castSucc)) (hF2 : Measurable[m] (F j.succ))
    (hU : Measurable[m] (U j.castSucc)) :
    Measurable[m] (revPitSeq F Y (fun i ω ↦ (clampIoo (U i ω)).1) j.castSucc) := by
  have h_eq : revPitSeq F Y (fun i ω ↦ (clampIoo (U i ω)).1) j.castSucc = fun ω ↦
      revInv (forecastRevision (F j.castSucc ω) (F j.succ ω)) (clampIoo (U j.castSucc ω)).1 :=
    funext fun ω ↦ revPitSeq_castSucc F Y _ j ω
  rw [h_eq]
  exact measurable_revInv.comp
    ((measurable_forecastRevision.comp (hF1.prodMk hF2)).prodMk (measurable_clampIoo.comp hU))

private lemma measurable_revPitSeq_clamp_last {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    {F : Fin (n + 1) → Ω → CdfFun} {Y : Ω → ℝ} {U : Fin (n + 1) → Ω → ℝ}
    (hFn : Measurable[m] (F (Fin.last n))) (hY : Measurable[m] Y)
    (hU : Measurable[m] (U (Fin.last n))) :
    Measurable[m] (revPitSeq F Y (fun i ω ↦ (clampIoo (U i ω)).1) (Fin.last n)) := by
  have h_eq : revPitSeq F Y (fun i ω ↦ (clampIoo (U i ω)).1) (Fin.last n) = fun ω ↦
      revInv (forecastRevision (F (Fin.last n) ω) (phiCdf (diracProbMeasure (Y ω))))
        (clampIoo (U (Fin.last n) ω)).1 :=
    funext fun ω ↦ revPitSeq_last F Y _ ω
  rw [h_eq]
  exact measurable_revInv.comp
    ((measurable_forecastRevision.comp
      (hFn.prodMk (phiCdf.measurable.comp (measurable_diracProbMeasure.comp hY)))).prodMk
      (measurable_clampIoo.comp hU))

/-- **Corollary 5.5 (`(i) ↔ (ii)`, lines 577–586)**:
Let `Y` be a real random variable, `(F_0, ..., F_n)` probability forecasts for `Y`, and
`U_0, ..., U_n` `𝒰([0, 1])` random variables independent of `σ(F_0, ..., F_n, Y)`. Then
`(F_0, ..., F_n)` is auto-calibrated for `Y` if and only if each revision quantile `Z_i =
revPitSeq F Y U i` has law `𝒰([0, 1])` and is independent of `σ(F_0, ..., F_i)`. -/
theorem fixedAutoCalibrated_revInv_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y)
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin (n + 1) → Ω → ℝ} (hU_meas : ∀ i, Measurable[mΩ] (U i))
    (hU_law : ∀ i, ProbabilityTheory.HasLaw (U i)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep_FY : ProbabilityTheory.Indep (tupleSigma U)
      (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance) P) :
    IsFixedAutoCalibrated Y P (fun i ω ↦ phiCdf.symm (F i ω)) ↔
      ∀ i : Fin (n + 1),
        ProbabilityTheory.HasLaw (revPitSeq F Y U i)
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        ProbabilityTheory.Indep
          (MeasurableSpace.comap (revPitSeq F Y U i) inferInstance)
          (prefixSigma F i) P := by
  rw [fixedAutoCalibrated_iff_condExp_revisions hY hF]
  have h_split :
      (∀ i : Fin (n + 1),
        ProbabilityTheory.HasLaw (revPitSeq F Y U i)
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        ProbabilityTheory.Indep
          (MeasurableSpace.comap (revPitSeq F Y U i) inferInstance)
          (prefixSigma F i) P) ↔
      (∀ j : Fin n,
        ProbabilityTheory.HasLaw (revPitSeq F Y U j.castSucc)
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        ProbabilityTheory.Indep
          (MeasurableSpace.comap (revPitSeq F Y U j.castSucc) inferInstance)
          (prefixSigma F j.castSucc) P) ∧
      (ProbabilityTheory.HasLaw (revPitSeq F Y U (Fin.last n))
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (revPitSeq F Y U (Fin.last n)) inferInstance)
        (prefixSigma F (Fin.last n)) P) :=
    ⟨fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last n)⟩, fun ⟨hm, hl⟩ i ↦ Fin.lastCases hl hm i⟩
  rw [h_split]
  refine and_congr (forall_congr' fun j ↦ ?_) ?_
  · have h_rev_eq :
        (fun ω ↦ revInv (forecastRevision (F j.castSucc ω) (F j.succ ω)) (U j.castSucc ω)) =
          revPitSeq F Y U j.castSucc :=
      funext fun ω ↦ (revPitSeq_castSucc F Y U j ω).symm
    have h_ind_j : ProbabilityTheory.Indep (MeasurableSpace.comap (U j.castSucc) inferInstance)
        ((MeasurableSpace.comap (F j.castSucc) inferInstance ⊔
          MeasurableSpace.comap (F j.succ) inferInstance) ⊔ prefixSigma F j.castSucc) P :=
      indep_mono_rq hU_indep_FY (le_tupleSigma U j.castSucc)
        (sup_le
          (sup_le ((le_tupleSigma F j.castSucc).trans le_sup_left)
            ((le_tupleSigma F j.succ).trans le_sup_left))
          ((prefixSigma_le_tupleSigma F j.castSucc).trans le_sup_left))
    have h_iff := condExp_forecastRevision_eq_id_iff (hF j.castSucc) (hF j.succ)
      (prefixSigma_le hF j.castSucc) (hU_meas j.castSucc) (hU_law j.castSucc) h_ind_j
    rw [h_rev_eq] at h_iff
    exact h_iff
  · let G_last : Ω → CdfFun := fun ω ↦ phiCdf (diracProbMeasure (Y ω))
    have hG_last : Measurable[mΩ] G_last :=
      phiCdf.measurable.comp (measurable_diracProbMeasure.comp hY)
    have hG_comap : MeasurableSpace.comap G_last inferInstance ≤
        MeasurableSpace.comap Y inferInstance :=
      Measurable.comap_le
        ((phiCdf.measurable.comp measurable_diracProbMeasure).comp
          (Measurable.of_comap_le le_rfl))
    have h_rev_eq :
        (fun ω ↦ revInv (forecastRevision (F (Fin.last n) ω) (G_last ω)) (U (Fin.last n) ω)) =
          revPitSeq F Y U (Fin.last n) :=
      funext fun ω ↦ (revPitSeq_last F Y U ω).symm
    have h_ind_last : ProbabilityTheory.Indep
        (MeasurableSpace.comap (U (Fin.last n)) inferInstance)
        ((MeasurableSpace.comap (F (Fin.last n)) inferInstance ⊔
          MeasurableSpace.comap G_last inferInstance) ⊔ prefixSigma F (Fin.last n)) P :=
      indep_mono_rq hU_indep_FY (le_tupleSigma U (Fin.last n))
        (sup_le
          (sup_le ((le_tupleSigma F (Fin.last n)).trans le_sup_left)
            (hG_comap.trans le_sup_right))
          ((prefixSigma_le_tupleSigma F (Fin.last n)).trans le_sup_left))
    have h_iff := condExp_forecastRevision_eq_id_iff (hF (Fin.last n)) hG_last
      (prefixSigma_le hF (Fin.last n)) (hU_meas (Fin.last n)) (hU_law (Fin.last n)) h_ind_last
    rw [h_rev_eq] at h_iff
    exact h_iff

/-- **Corollary 5.5 (consequence, line 588)**:
Under the hypotheses of `fixedAutoCalibrated_revInv_iff` together with mutual independence of
`(U_0, ..., U_n)`, auto-calibration of `(F_0, ..., F_n)` for `Y` implies that the revision
quantiles `(Z_0, ..., Z_n)` are i.i.d. `𝒰([0, 1])`. -/
theorem fixedAutoCalibrated_revInv_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y)
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin (n + 1) → Ω → ℝ} (hU_meas : ∀ i, Measurable[mΩ] (U i))
    (hU_law : ∀ i, ProbabilityTheory.HasLaw (U i)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    (hU_indep_FY : ProbabilityTheory.Indep (tupleSigma U)
      (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance) P)
    (hcal : IsFixedAutoCalibrated Y P (fun i ω ↦ phiCdf.symm (F i ω))) :
    ProbabilityTheory.iIndepFun (revPitSeq F Y U) P ∧
      ∀ i : Fin (n + 1),
        ProbabilityTheory.HasLaw (revPitSeq F Y U i)
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  have h_iff := (fixedAutoCalibrated_revInv_iff hY hF hU_meas hU_law hU_indep_FY).mp hcal
  refine ⟨?_, fun i ↦ (h_iff i).1⟩
  let Uc : Fin (n + 1) → Ω → ℝ := fun i ω ↦ (clampIoo (U i ω)).1
  let Z₀ : Fin (n + 1) → Ω → ℝ := revPitSeq F Y Uc
  have hZ₀_meas : ∀ i : Fin (n + 1), Measurable[mΩ] (Z₀ i) :=
    Fin.lastCases (measurable_revPitSeq_clamp_last (hF (Fin.last n)) hY (hU_meas (Fin.last n)))
      fun j ↦ measurable_revPitSeq_clamp_castSucc (hF j.castSucc) (hF j.succ) (hU_meas j.castSucc)
  have hZ₀_ae : ∀ i : Fin (n + 1), Z₀ i =ᵐ[P] revPitSeq F Y U i := by
    refine Fin.lastCases ?_ fun j ↦ ?_
    · filter_upwards [ae_mem_Ioo_of_hasLaw_uniform (hU_meas (Fin.last n))
        (hU_law (Fin.last n))] with ω hω
      simp only [Z₀, Uc, revPitSeq_last, clampIoo_eq_of_mem hω]
    · filter_upwards [ae_mem_Ioo_of_hasLaw_uniform (hU_meas j.castSucc)
        (hU_law j.castSucc)] with ω hω
      simp only [Z₀, Uc, revPitSeq_castSucc, clampIoo_eq_of_mem hω]
  refine ProbabilityTheory.iIndepFun.congr hZ₀_ae ?_
  refine iIndepFun_of_indep_strictPrefixSigma fun i ↦ ?_
  have hZ₀_pref : ProbabilityTheory.Indep
      (MeasurableSpace.comap (Z₀ i) inferInstance) (prefixSigma F i) P :=
    comap_ae_eq_indep_rq (hZ₀_ae i).symm (h_iff i).2
  have h_past_U : ProbabilityTheory.Indep (strictPrefixSigma U i)
      (MeasurableSpace.comap (U i) inferInstance ⊔
        (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance)) P := by
    refine indep_sup_right_of_indep_of_indep_sup_rq
      (strictPrefixSigma_le hU_meas i) (hU_meas i).comap_le
      (sup_le (tupleSigma_le hF) hY.comap_le)
      (indep_strictPrefixSigma_of_iIndepFun hU_meas hU_indep i).symm ?_
    exact indep_mono_rq hU_indep_FY.symm le_rfl
      (sup_le ((strictPrefixSigma_le_prefixSigma U i).trans (prefixSigma_le_tupleSigma U i))
        (le_tupleSigma U i))
  have hZ₀_le : MeasurableSpace.comap (Z₀ i) inferInstance ≤
      MeasurableSpace.comap (U i) inferInstance ⊔
        (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance) := by
    refine Measurable.comap_le ?_
    let Ψ_top := MeasurableSpace.comap (U i) inferInstance ⊔
      (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance)
    have hUi : Measurable[Ψ_top] (U i) := Measurable.of_comap_le le_sup_left
    induction i using Fin.lastCases with
    | last =>
      exact measurable_revPitSeq_clamp_last
        ((measurable_at_tupleSigma F (Fin.last n)).mono (le_sup_left.trans le_sup_right) le_rfl)
        ((Measurable.of_comap_le le_rfl).mono (le_sup_right.trans le_sup_right) le_rfl) hUi
    | cast j =>
      exact measurable_revPitSeq_clamp_castSucc
        ((measurable_at_tupleSigma F j.castSucc).mono (le_sup_left.trans le_sup_right) le_rfl)
        ((measurable_at_tupleSigma F j.succ).mono (le_sup_left.trans le_sup_right) le_rfl) hUi
  have h_U_sup : ProbabilityTheory.Indep (strictPrefixSigma U i)
      (MeasurableSpace.comap (Z₀ i) inferInstance ⊔ prefixSigma F i) P :=
    indep_mono_rq h_past_U le_rfl
      (sup_le hZ₀_le ((prefixSigma_le_tupleSigma F i).trans (le_sup_left.trans le_sup_right)))
  have h_Z₀_sup : ProbabilityTheory.Indep (MeasurableSpace.comap (Z₀ i) inferInstance)
      (prefixSigma F i ⊔ strictPrefixSigma U i) P :=
    indep_sup_right_of_indep_of_indep_sup_rq (hZ₀_meas i).comap_le (prefixSigma_le hF i)
      (strictPrefixSigma_le hU_meas i) hZ₀_pref h_U_sup
  have h_strict_Z₀_le : strictPrefixSigma Z₀ i ≤ prefixSigma F i ⊔ strictPrefixSigma U i := by
    refine strictPrefixSigma_le_of_forall_lt fun k hki ↦ ?_
    have hk_lt : k.1 < n :=
      Nat.lt_of_lt_of_le (Fin.lt_def.mp hki) (Nat.lt_succ_iff.mp i.isLt)
    let j : Fin n := ⟨k.1, hk_lt⟩
    have hk_eq : k = j.castSucc := Fin.ext rfl
    rw [hk_eq] at hki ⊢
    exact measurable_revPitSeq_clamp_castSucc
      ((measurable_at_prefixSigma F hki.le).mono le_sup_left le_rfl)
      ((measurable_at_prefixSigma F
        (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hki)))).mono le_sup_left le_rfl)
      ((measurable_at_strictPrefixSigma U hki).mono le_sup_right le_rfl)
  exact indep_mono_rq h_Z₀_sup le_rfl h_strict_Z₀_le

end RevisionQuantileCorollary

end Papers.arxiv_2606_31621

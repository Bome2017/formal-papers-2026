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
public import «Papers».arxiv_2606_31621.PITCore
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rolling-Event Probability Forecast Sequences and the PIT Calibration Test

This module formalizes Section 3 (`\label{rolling_event}`) and the Appendix proofs of
Propositions 3.4 and 3.8 of *Calibrated Probability Forecast Sequences and Measure-Valued
Martingales* (`arXiv:2606.31621v1`):

* `condCdf` and `IsCondCdfVersion`: the regular conditional distribution function `F_{Y | Ψ}` of a
  real random variable `Y` given a sub-`σ`-algebra `Ψ`, its `Ψ`-measurability, essential
  uniqueness, and equivalence `isCondCdfVersion_iff_isCondLawVersion` with `IsCondLawVersion`
  (Section 3, line 145).
* `IsCdfMartingale`: the martingale property for a sequence `(F_0, ..., F_{n-1})` of random
  cumulative distribution functions (Section 3, line 145).
* `IsProbabilisticallyCalibrated`: probabilistic calibration `Z(F, Y, V) ~ 𝒰([0, 1])` of a
  random distribution function `F` for `Y` (Section 3, line 199).
* `ideallyCalibrated_pit_iff`: characterization of ideal calibration `F = F_{Y | Ψ}` in terms of
  `Ψ`-measurability of `F` and uniformity + `Ψ`-independence of `Z(F, Y, V)`
  (Proposition 3.4 `\label{auto-calibration_PIT}`, Appendix lines 922–956).
* `IsRollingAutoCalibrated` and `IsRollingAutoCalibratedCdf`: rolling-event auto-calibration for
  random probability measures and random cumulative distribution functions (Definition 3.5
  `\label{rolling_auto-calibration}`, Eq. 218), with equivalence `isRollingAutoCalibratedCdf_iff`.
* `rollingAutoCalibrated_pit_iff` and `rollingAutoCalibrated_iIndepFun_uniform`: the PIT
  characterization of rolling-event auto-calibration and the resulting i.i.d. `𝒰([0, 1])`
  property of `(Z_0, ..., Z_{n-1})` (Proposition 3.6 `\label{PIT_values}`, lines 235–271).
* `rollingAutoCalibrated_scoreTransform`: preservation of rolling-event auto-calibration under
  proper-scoring-rule transformations `(Γ_g(μ_i), g(μ_i, Y_i))` (Proposition 3.8
  `\label{transformation}`, lines 291–295 & Appendix lines 958–977).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 3, line 145: `condCdf`, `measurable_condCdf`, `condCdf_apply_ae_eq_condExp`,
  `IsCondCdfVersion`, `isCondCdfVersion_iff_isCondLawVersion`, `IsCdfMartingale`
* Section 3, line 199: `IsProbabilisticallyCalibrated`
* Section 3, Proposition 3.4 (`\label{auto-calibration_PIT}`): `ideallyCalibrated_pit_iff`
* Section 3, Definition 3.5 (`\label{rolling_auto-calibration}`): `IsRollingAutoCalibrated`,
  `IsRollingAutoCalibratedCdf`, `isRollingAutoCalibratedCdf_iff`
* Section 3, Proposition 3.6 (`\label{PIT_values}`): `rollingAutoCalibrated_pit_iff`,
  `rollingAutoCalibrated_iIndepFun_uniform`
* Section 3, Proposition 3.8 (`\label{transformation}`): `rollingAutoCalibrated_scoreTransform`
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Conditional Distribution Functions and CDF Martingales -/

section CondCdf

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The regular conditional distribution function `F_{Y | Ψ}` of a real random variable `Y` given
a sub-`σ`-algebra `Ψ`, defined via `ω ↦ φ(ℒ(Y | Ψ)(ω))` (Section 3, line 145). -/
noncomputable def condCdf (Y : Ω → ℝ) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] : Ω → CdfFun :=
  fun ω ↦ phiCdf (condLaw Y Ψ P ω)

@[simp]
theorem condCdf_apply (Y : Ω → ℝ) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] (ω : Ω) :
    condCdf Y Ψ P ω = phiCdf (condLaw Y Ψ P ω) := by
  unfold condCdf
  rfl

/-- The regular conditional distribution function `F_{Y | Ψ}` is `Ψ`-measurable
(Section 3, line 145). -/
theorem measurable_condCdf (Y : Ω → ℝ) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] :
    Measurable[Ψ] (condCdf Y Ψ P) :=
  phiCdf.measurable.comp (measurable_condLaw Y Ψ P)

/-- Pointwise characterization `F_{Y | Ψ}(y) = ℙ(Y ≤ y | Ψ)` almost surely for every `y : ℝ`
(Section 3, line 145). -/
theorem condCdf_apply_ae_eq_condExp {Y : Ω → ℝ} {Ψ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] (hΨ : Ψ ≤ mΩ) (hY : Measurable[mΩ] Y) (y : ℝ) :
    (fun ω ↦ condCdf Y Ψ P ω y) =ᵐ[P] P[(Y ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) | Ψ] := by
  have h1 := condLaw_apply_ae_eq_condExp P hΨ hY (measurableSet_Iic (a := y))
  filter_upwards [h1] with ω hω
  rw [condCdf_apply, phiCdf_apply_eq_real]
  exact hω

/-- Predicate expressing that `F : Ω → CdfFun` is a version of the regular conditional
distribution function `F_{Y | Ψ}` (Section 3, line 145). -/
def IsCondCdfVersion (Y : Ω → ℝ) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] (F : Ω → CdfFun) : Prop :=
  Measurable[Ψ] F ∧ ∀ y : ℝ, (fun ω ↦ F ω y) =ᵐ[P] (fun ω ↦ condCdf Y Ψ P ω y)

theorem isCondCdfVersion_iff {Y : Ω → ℝ} {Ψ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {F : Ω → CdfFun} :
    IsCondCdfVersion Y Ψ P F ↔
      Measurable[Ψ] F ∧ ∀ y : ℝ, (fun ω ↦ F ω y) =ᵐ[P] (fun ω ↦ condCdf Y Ψ P ω y) := by
  unfold IsCondCdfVersion
  rfl

/-- The canonical conditional distribution function `F_{Y | Ψ}` is a version of itself. -/
theorem isCondCdfVersion_condCdf (Y : Ω → ℝ) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] :
    IsCondCdfVersion Y Ψ P (condCdf Y Ψ P) :=
  ⟨measurable_condCdf Y Ψ P, fun _ ↦ EventuallyEq.rfl⟩

private lemma cdfFun_eq_of_forall_rat {F₁ F₂ : CdfFun} (h : ∀ q : ℚ, F₁ q = F₂ q) :
    F₁ = F₂ := by
  refine CdfFun.ext fun y ↦ ?_
  have hq_ex : ∀ n : ℕ, ∃ q : ℚ, y < (q : ℝ) ∧ (q : ℝ) < y + 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_rat_btwn (lt_add_of_pos_right y (by positivity))
  let q : ℕ → ℚ := fun n ↦ (hq_ex n).choose
  have hq_gt : ∀ n : ℕ, y < (q n : ℝ) := fun n ↦ (hq_ex n).choose_spec.1
  have hq_lt : ∀ n : ℕ, (q n : ℝ) < y + 1 / ((n : ℝ) + 1) := fun n ↦ (hq_ex n).choose_spec.2
  have h_tendsto : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 y) := by
    have h_hi : Tendsto (fun n : ℕ ↦ y + 1 / ((n : ℝ) + 1)) atTop (𝓝 (y + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h_hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_hi
      (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le)
  have h_within : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[≥] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_tendsto
      (Eventually.of_forall fun n ↦ (hq_gt n).le)
  have h1 : Tendsto (fun n : ℕ ↦ F₁ (q n)) atTop (𝓝 (F₁ y)) :=
    (F₁.rightContinuous y).tendsto.comp h_within
  have h2 : Tendsto (fun n : ℕ ↦ F₂ (q n)) atTop (𝓝 (F₂ y)) :=
    (F₂.rightContinuous y).tendsto.comp h_within
  have h_eq : (fun n : ℕ ↦ F₁ (q n)) = fun n : ℕ ↦ F₂ (q n) := funext fun n ↦ h (q n)
  rw [h_eq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Equivalence between `IsCondCdfVersion Y Ψ P F` and `IsCondLawVersion Y Ψ P (φ⁻¹ ∘ F)`
(Section 3, line 145). -/
theorem isCondCdfVersion_iff_isCondLawVersion {Y : Ω → ℝ} {Ψ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {F : Ω → CdfFun} :
    IsCondCdfVersion Y Ψ P F ↔ IsCondLawVersion Y Ψ P (fun ω ↦ phiCdf.symm (F ω)) := by
  constructor
  · rintro ⟨hF_meas, hF_eq⟩
    refine isCondLawVersion_iff.mpr ⟨phiCdf.symm.measurable.comp hF_meas, fun A _ ↦ ?_⟩
    have hq : ∀ᵐ ω ∂P, ∀ q : ℚ, F ω q = condCdf Y Ψ P ω q :=
      ae_all_iff.mpr fun q ↦ hF_eq q
    filter_upwards [hq] with ω hω
    have hFω : F ω = condCdf Y Ψ P ω := cdfFun_eq_of_forall_rat hω
    rw [hFω, condCdf_apply, phiCdf.symm_apply_apply]
  · intro hμ
    rcases isCondLawVersion_iff.mp hμ with ⟨hμ_meas, hμ_eq⟩
    refine ⟨?_, fun y ↦ ?_⟩
    · have h_eq : F = fun ω ↦ phiCdf (phiCdf.symm (F ω)) := funext fun ω ↦ by simp
      rw [h_eq]
      exact phiCdf.measurable.comp hμ_meas
    · filter_upwards [hμ_eq (Iic y) measurableSet_Iic] with ω hω
      rw [← phiCdf_symm_measure_Iic (F ω) y, condCdf_apply, phiCdf_apply_eq_real]
      exact hω

/-- Essential uniqueness: any version `F` of `F_{Y | Ψ}` equals `condCdf Y Ψ P` almost surely
(Section 3, line 145). -/
theorem ae_eq_condCdf_of_isCondCdfVersion {Y : Ω → ℝ} {Ψ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {F : Ω → CdfFun} (hF : IsCondCdfVersion Y Ψ P F) :
    F =ᵐ[P] condCdf Y Ψ P := by
  have h1 := ae_eq_condLaw_of_isCondLawVersion (isCondCdfVersion_iff_isCondLawVersion.mp hF)
  filter_upwards [h1] with ω hω
  rw [condCdf_apply, ← hω, phiCdf.apply_symm_apply]

/-- A sequence `(F_0, ..., F_{n-1})` of random cumulative distribution functions is a
distribution-function martingale if each `F_i` is measurable and
`F_i(y) = 𝔼[F_{i+1}(y) | F_0, ..., F_i]` almost surely for every `y : ℝ` and `i + 1 < n`
(Section 3, line 145). -/
def IsCdfMartingale {n : ℕ} (P : Measure[mΩ] Ω)
    (F : Fin n → Ω → CdfFun) : Prop :=
  (∀ i : Fin n, Measurable[mΩ] (F i)) ∧
    ∀ i : Fin n, ∀ hi : i.1 + 1 < n,
      Measurable[prefixSigma F i] (F i) ∧
        ∀ y : ℝ, (fun ω ↦ F i ω y) =ᵐ[P] P[fun ω ↦ F ⟨i.1 + 1, hi⟩ ω y | prefixSigma F i]

theorem isCdfMartingale_iff {n : ℕ} {P : Measure[mΩ] Ω}
    {F : Fin n → Ω → CdfFun} :
    IsCdfMartingale P F ↔
      (∀ i : Fin n, Measurable[mΩ] (F i)) ∧
        ∀ i : Fin n, ∀ hi : i.1 + 1 < n,
          Measurable[prefixSigma F i] (F i) ∧
            ∀ y : ℝ, (fun ω ↦ F i ω y) =ᵐ[P] P[fun ω ↦ F ⟨i.1 + 1, hi⟩ ω y | prefixSigma F i] := by
  unfold IsCdfMartingale
  rfl

end CondCdf

/-! ### Section 2: Probabilistic Calibration and Ideal Calibration via PIT (Proposition 3.4) -/

section IdealCalibrationPIT

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A random cumulative distribution function `F` is probabilistically calibrated for a real
random variable `Y` (with auxiliary uniform variable `V`) if `Z(F, Y, V) ~ 𝒰([0, 1])`
(Section 3, line 199). -/
def IsProbabilisticallyCalibrated (F : Ω → CdfFun) (Y V : Ω → ℝ) (P : Measure[mΩ] Ω) : Prop :=
  ProbabilityTheory.HasLaw (fun ω ↦ pitZ (F ω) (Y ω) (V ω))
    ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P

theorem isProbabilisticallyCalibrated_iff {F : Ω → CdfFun} {Y V : Ω → ℝ} {P : Measure[mΩ] Ω} :
    IsProbabilisticallyCalibrated F Y V P ↔
      ProbabilityTheory.HasLaw (fun ω ↦ pitZ (F ω) (Y ω) (V ω))
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  unfold IsProbabilisticallyCalibrated
  rfl

private lemma abs_indicator_one_le_one {α : Type*} (S : Set α) (x : α) :
    |S.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

private lemma measurable_pitZ_le_indicator_prod {Ψ : MeasurableSpace Ω}
    {F : Ω → CdfFun} (hF : Measurable[Ψ] F) (t : ℝ) :
    Measurable[(Ψ.prod inferInstance).prod inferInstance]
      (fun q : (Ω × ℝ) × ℝ ↦
        ({r : ℝ × ℝ | pitZ (F q.1.1) r.1 r.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (q.1.2, q.2)) := by
  let mProd : MeasurableSpace ((Ω × ℝ) × ℝ) := (Ψ.prod inferInstance).prod inferInstance
  have hF_prod : Measurable[mProd] (fun q : (Ω × ℝ) × ℝ ↦ F q.1.1) :=
    hF.comp (measurable_fst.comp measurable_fst)
  have hy_prod : Measurable[mProd] (fun q : (Ω × ℝ) × ℝ ↦ q.1.2) :=
    measurable_snd.comp measurable_fst
  have hv_prod : Measurable[mProd] (fun q : (Ω × ℝ) × ℝ ↦ q.2) :=
    measurable_snd
  have hz_prod : Measurable[mProd] (fun q : (Ω × ℝ) × ℝ ↦ pitZ (F q.1.1) q.1.2 q.2) :=
    measurable_pitZ.comp ((hF_prod.prodMk hy_prod).prodMk hv_prod)
  let S : Set ((Ω × ℝ) × ℝ) := {q : (Ω × ℝ) × ℝ | pitZ (F q.1.1) q.1.2 q.2 ≤ t}
  have h_set : MeasurableSet[mProd] S := hz_prod measurableSet_Iic
  have h_eq : (fun q : (Ω × ℝ) × ℝ ↦
        ({r : ℝ × ℝ | pitZ (F q.1.1) r.1 r.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (q.1.2, q.2)) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext q
    by_cases hq : pitZ (F q.1.1) q.1.2 q.2 ≤ t
    · exact (Set.indicator_of_mem (s := {r : ℝ × ℝ | pitZ (F q.1.1) r.1 r.2 ≤ t}) hq
        (fun _ ↦ (1 : ℝ))).trans (Set.indicator_of_mem (s := S) hq (fun _ ↦ (1 : ℝ))).symm
    · exact (Set.indicator_of_notMem (s := {r : ℝ × ℝ | pitZ (F q.1.1) r.1 r.2 ≤ t}) hq
        (fun _ ↦ (1 : ℝ))).trans (Set.indicator_of_notMem (s := S) hq (fun _ ↦ (1 : ℝ))).symm
  rw [h_eq]
  exact measurable_const.indicator h_set

private lemma abs_integral_Ioc_indicator_le_one (S : Set ℝ) :
    |∫ v in Ioc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) v| ≤ 1 := by
  have h_fin : Fact ((volume : Measure ℝ) (Ioc (0 : ℝ) 1) < ⊤) := ⟨measure_Ioc_lt_top⟩
  calc |∫ v in Ioc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) v|
      ≤ ∫ v in Ioc (0 : ℝ) 1, |S.indicator (fun _ ↦ (1 : ℝ)) v| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const (1 : ℝ)) (Eventually.of_forall fun v ↦ abs_indicator_one_le_one S v)
    _ = 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal zero_le_one]

private lemma measurable_integral_Ioc_of_prod {α : Type*} {mα : MeasurableSpace α}
    {G : α × ℝ → ℝ} (hG : Measurable[mα.prod inferInstance] G) :
    Measurable[mα] (fun a ↦ ∫ v in Ioc (0 : ℝ) 1, G (a, v)) :=
  hG.stronglyMeasurable.integral_prod_right'.measurable

private lemma condExp_pitZ_le_eq_integral_condLaw {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ) {F : Ω → CdfFun} (hF : Measurable[Ψ] F)
    {Y V : Ω → ℝ} (hY : Measurable[mΩ] Y) (hV : Measurable[mΩ] V)
    (hV_law : ProbabilityTheory.HasLaw V ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV_indep : ProbabilityTheory.Indep
      (MeasurableSpace.comap V inferInstance) (Ψ ⊔ MeasurableSpace.comap Y inferInstance) P)
    (t : ℝ) :
    P[((fun ω ↦ pitZ (F ω) (Y ω) (V ω)) ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) | Ψ] =ᵐ[P]
      fun ω ↦ ∫ y, (∫ v in Ioc (0 : ℝ) 1,
        ({q : ℝ × ℝ | pitZ (F ω) q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
          ∂(condLaw Y Ψ P ω) := by
  let Z : Ω → ℝ := fun ω ↦ pitZ (F ω) (Y ω) (V ω)
  have hΨ₁ : Ψ ⊔ MeasurableSpace.comap Y inferInstance ≤ mΩ := sup_le hΨ hY.comap_le
  have hF_Ψ₁ : Measurable[Ψ ⊔ MeasurableSpace.comap Y inferInstance] F :=
    hF.mono le_sup_left le_rfl
  have hY_Ψ₁ : Measurable[Ψ ⊔ MeasurableSpace.comap Y inferInstance] Y :=
    Measurable.of_comap_le le_sup_right
  let Sf : Set ((CdfFun × ℝ) × ℝ) := {r : (CdfFun × ℝ) × ℝ | pitZ r.1.1 r.1.2 r.2 ≤ t}
  let f : (CdfFun × ℝ) × ℝ → ℝ := fun p ↦
    ({q : ℝ × ℝ | pitZ p.1.1 q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (p.1.2, p.2)
  have hf : Measurable f := by
    have h_eq : f = Sf.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p
      by_cases hp : pitZ p.1.1 p.1.2 p.2 ≤ t
      · exact (Set.indicator_of_mem (s := {q : ℝ × ℝ | pitZ p.1.1 q.1 q.2 ≤ t}) hp
          (fun _ ↦ (1 : ℝ))).trans (Set.indicator_of_mem (s := Sf) hp (fun _ ↦ (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem (s := {q : ℝ × ℝ | pitZ p.1.1 q.1 q.2 ≤ t}) hp
          (fun _ ↦ (1 : ℝ))).trans (Set.indicator_of_notMem (s := Sf) hp (fun _ ↦ (1 : ℝ))).symm
    rw [h_eq]
    exact measurable_const.indicator (measurable_pitZ measurableSet_Iic)
  have hf_bdd : ∃ C : ℝ, ∀ p : (CdfFun × ℝ) × ℝ, |f p| ≤ C :=
    ⟨1, fun _ ↦ abs_indicator_one_le_one _ _⟩
  have h1 := condExp_comp_of_indep hΨ₁ (hF_Ψ₁.prodMk hY_Ψ₁) hV hV_indep hf hf_bdd
  have hf_comp : (fun ω ↦ f ((F ω, Y ω), V ω)) =
      (Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : Z ω ≤ t
    · exact (Set.indicator_of_mem (s := {q : ℝ × ℝ | pitZ (F ω) q.1 q.2 ≤ t}) hω
        (fun _ ↦ (1 : ℝ))).trans (Set.indicator_of_mem (s := Z ⁻¹' Iic t) hω (fun _ ↦ (1 : ℝ))).symm
    · exact (Set.indicator_of_notMem (s := {q : ℝ × ℝ | pitZ (F ω) q.1 q.2 ≤ t}) hω
        (fun _ ↦ (1 : ℝ))).trans
        (Set.indicator_of_notMem (s := Z ⁻¹' Iic t) hω (fun _ ↦ (1 : ℝ))).symm
  rw [hf_comp, hV_law.map_eq] at h1
  let H : Ω × ℝ → ℝ := fun p ↦
    ∫ v in Ioc (0 : ℝ) 1,
      ({q : ℝ × ℝ | pitZ (F p.1) q.1 q.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (p.2, v)
  have hH : Measurable[Ψ.prod inferInstance] H :=
    measurable_integral_Ioc_of_prod (measurable_pitZ_le_indicator_prod hF t)
  have hid : Measurable[mΩ, Ψ] (id : Ω → Ω) := fun _ hs ↦ hΨ _ hs
  have hH_mΩ : Measurable[mΩ] (fun ω ↦ H (ω, Y ω)) :=
    @Measurable.comp Ω (Ω × ℝ) ℝ mΩ (Ψ.prod inferInstance) inferInstance
      H (fun ω ↦ (ω, Y ω)) hH (hid.prodMk hY)
  have hH_int : Integrable (fun ω ↦ H (ω, Y ω)) P :=
    Integrable.of_bound hH_mΩ.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_integral_Ioc_indicator_le_one
          {v : ℝ | pitZ (F ω) (Y ω) v ≤ t})
  have h_tower : P[(Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) | Ψ] =ᵐ[P]
      P[P[(Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) |
        Ψ ⊔ MeasurableSpace.comap Y inferInstance] | Ψ] :=
    (condExp_condExp_of_le (le_sup_left : Ψ ≤ Ψ ⊔ MeasurableSpace.comap Y inferInstance) hΨ₁).symm
  have h_step2 : P[P[(Z ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) |
      Ψ ⊔ MeasurableSpace.comap Y inferInstance] | Ψ] =ᵐ[P]
      P[fun ω ↦ H (ω, Y ω) | Ψ] :=
    condExp_congr_ae h1
  have h_disint := disintegration_condExp hY hΨ hH hH_int
  exact h_tower.trans (h_step2.trans h_disint)

/-- **Proposition 3.4 (`\label{auto-calibration_PIT}`, Appendix lines 922–956)**:
Let `F` be a random distribution function, `Ψ ⊆ ℱ` a sub-`σ`-algebra, `Y` a real random variable,
and `V ~ 𝒰([0, 1])` independent of `σ(Ψ, Y)`. Then `F = F_{Y | Ψ}` almost surely if and only if
`F` is `Ψ`-measurable and `Z(F, Y, V)` has law `𝒰([0, 1])` and is independent of `Ψ`. -/
theorem ideallyCalibrated_pit_iff {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ)
    {F : Ω → CdfFun} {Y V : Ω → ℝ}
    (hY : Measurable[mΩ] Y) (hV : Measurable[mΩ] V)
    (hV_law : ProbabilityTheory.HasLaw V ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV_indep : ProbabilityTheory.Indep
      (MeasurableSpace.comap V inferInstance) (Ψ ⊔ MeasurableSpace.comap Y inferInstance) P) :
    IsCondCdfVersion Y Ψ P F ↔
      Measurable[Ψ] F ∧
        ProbabilityTheory.HasLaw (fun ω ↦ pitZ (F ω) (Y ω) (V ω))
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        ProbabilityTheory.Indep
          (MeasurableSpace.comap (fun ω ↦ pitZ (F ω) (Y ω) (V ω)) inferInstance) Ψ P := by
  let Z : Ω → ℝ := fun ω ↦ pitZ (F ω) (Y ω) (V ω)
  constructor
  · rintro ⟨hF_Ψ, hF_eq⟩
    have hF_mΩ : Measurable[mΩ] F := hF_Ψ.mono hΨ le_rfl
    have hZ : Measurable[mΩ] Z := measurable_pitZ.comp ((hF_mΩ.prodMk hY).prodMk hV)
    refine ⟨hF_Ψ, (hasLaw_uniform_and_indep_iff_condExp_Iic hΨ hZ).mpr fun t ht ↦ ?_⟩
    have h_ae : F =ᵐ[P] condCdf Y Ψ P := ae_eq_condCdf_of_isCondCdfVersion ⟨hF_Ψ, hF_eq⟩
    have h_ce := condExp_pitZ_le_eq_integral_condLaw hΨ hF_Ψ hY hV hV_law hV_indep t
    filter_upwards [h_ce, h_ae] with ω hω hFω
    rw [hω]
    have h_law_eq : condLaw Y Ψ P ω = phiCdf.symm (F ω) := by
      rw [hFω, condCdf_apply, phiCdf.symm_apply_apply]
    rw [h_law_eq]
    exact (cdfFun_eq_iff_integral_pitZ_le (F ω) (F ω)).mp rfl t ht
  · rintro ⟨hF_Ψ, hZ_law, hZ_indep⟩
    have hF_mΩ : Measurable[mΩ] F := hF_Ψ.mono hΨ le_rfl
    have hZ : Measurable[mΩ] Z := measurable_pitZ.comp ((hF_mΩ.prodMk hY).prodMk hV)
    have h_unif := (hasLaw_uniform_and_indep_iff_condExp_Iic hΨ hZ).mp ⟨hZ_law, hZ_indep⟩
    have h_rat_all : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
        ∫ y, (∫ v in Ioc (0 : ℝ) 1,
          ({r : ℝ × ℝ | pitZ (F ω) r.1 r.2 ≤ (q : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) (y, v))
            ∂(condLaw Y Ψ P ω) = (q : ℝ) := by
      refine ae_all_iff.mpr fun q ↦ ?_
      by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1
      · have h_ce := condExp_pitZ_le_eq_integral_condLaw hΨ hF_Ψ hY hV hV_law hV_indep (q : ℝ)
        filter_upwards [h_ce, h_unif (q : ℝ) hq] with ω h1 h2 _
        exact h1.symm.trans h2
      · exact Eventually.of_forall fun _ hq' ↦ absurd hq' hq
    have h_ae_cdf : F =ᵐ[P] condCdf Y Ψ P := by
      filter_upwards [h_rat_all] with ω hω
      have h_law_eq : (condLaw Y Ψ P ω : Measure ℝ) =
          (phiCdf.symm (condCdf Y Ψ P ω) : Measure ℝ) := by
        rw [condCdf_apply, phiCdf.symm_apply_apply]
      refine (cdfFun_eq_iff_integral_pitZ_le (F ω) (condCdf Y Ψ P ω)).mpr fun t ht ↦ ?_
      rw [← h_law_eq]
      have hq_ex : ∀ n : ℕ, ∃ q : ℚ,
          t < (q : ℝ) ∧ (q : ℝ) < min 1 (t + 1 / ((n : ℝ) + 1)) := by
        intro n
        refine exists_rat_btwn (lt_min ht.2 ?_)
        simp only [lt_add_iff_pos_right]
        positivity
      let q : ℕ → ℚ := fun n ↦ (hq_ex n).choose
      have hq_gt : ∀ n : ℕ, t < (q n : ℝ) := fun n ↦ (hq_ex n).choose_spec.1
      have hq_lt : ∀ n : ℕ, (q n : ℝ) < min 1 (t + 1 / ((n : ℝ) + 1)) :=
        fun n ↦ (hq_ex n).choose_spec.2
      have hq_mem : ∀ n : ℕ, (q n : ℝ) ∈ Ioo (0 : ℝ) 1 := fun n ↦
        ⟨ht.1.trans (hq_gt n), lt_of_lt_of_le (hq_lt n) (min_le_left _ _)⟩
      have hq_tendsto : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) := by
        have h_hi : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h_hi
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_hi
          (fun n ↦ (hq_gt n).le)
          (fun n ↦ (hq_lt n).le.trans (min_le_right _ _))
      let φn : ℕ → ℝ → ℝ := fun n y ↦
        ∫ v in Ioc (0 : ℝ) 1,
          ({r : ℝ × ℝ | pitZ (F ω) r.1 r.2 ≤ (q n : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) (y, v)
      let φ : ℝ → ℝ := fun y ↦
        ∫ v in Ioc (0 : ℝ) 1,
          ({r : ℝ × ℝ | pitZ (F ω) r.1 r.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v)
      have hφn_meas : ∀ n : ℕ, AEStronglyMeasurable (φn n) (condLaw Y Ψ P ω : Measure ℝ) := by
        intro n
        have h_base := measurable_pitZ_le_indicator_prod
          (Ψ := ⊤) (F := fun _ : Unit ↦ F ω) measurable_const (q n : ℝ)
        have h_prod_meas : Measurable[(⊤ : MeasurableSpace Unit).prod inferInstance]
            (fun p : Unit × ℝ ↦
              ∫ v in Ioc (0 : ℝ) 1,
                ({r : ℝ × ℝ | pitZ (F ω) r.1 r.2 ≤ (q n : ℝ)}).indicator
                  (fun _ ↦ (1 : ℝ)) (p.2, v)) :=
          h_base.stronglyMeasurable.integral_prod_right'.measurable
        have hm : Measurable (φn n) :=
          Measurable.comp (mβ := (⊤ : MeasurableSpace Unit).prod inferInstance)
            h_prod_meas (measurable_const (a := ()).prodMk measurable_id)
        exact hm.aestronglyMeasurable
      have hφn_bdd : ∀ n : ℕ, ∀ᵐ y ∂(condLaw Y Ψ P ω : Measure ℝ), ‖φn n y‖ ≤ 1 :=
        fun n ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          exact abs_integral_Ioc_indicator_le_one {v : ℝ | pitZ (F ω) y v ≤ (q n : ℝ)}
      have hφ_lim : ∀ᵐ y ∂(condLaw Y Ψ P ω : Measure ℝ),
          Tendsto (fun n : ℕ ↦ φn n y) atTop (𝓝 (φ y)) := by
        refine Eventually.of_forall fun y ↦ ?_
        let ψn : ℕ → ℝ → ℝ := fun n v ↦
          ({r : ℝ × ℝ | pitZ (F ω) r.1 r.2 ≤ (q n : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) (y, v)
        let ψ : ℝ → ℝ := fun v ↦
          ({r : ℝ × ℝ | pitZ (F ω) r.1 r.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ)) (y, v)
        have hψn_meas : ∀ n : ℕ,
            AEStronglyMeasurable (ψn n) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) := by
          intro n
          have h_base := measurable_pitZ_le_indicator_prod
            (Ψ := ⊤) (F := fun _ : Unit ↦ F ω) measurable_const (q n : ℝ)
          have hm : Measurable (ψn n) :=
            Measurable.comp
              (mβ := ((⊤ : MeasurableSpace Unit).prod inferInstance).prod inferInstance)
              h_base ((measurable_const (a := ()).prodMk (measurable_const (a := y))).prodMk
                measurable_id)
          exact hm.aestronglyMeasurable
        have hψn_bdd : ∀ n : ℕ,
            ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)), ‖ψn n v‖ ≤ 1 :=
          fun _ ↦ Eventually.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs]
            exact abs_indicator_one_le_one _ _
        have hψ_lim : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)),
            Tendsto (fun n : ℕ ↦ ψn n v) atTop (𝓝 (ψ v)) := by
          refine Eventually.of_forall fun v ↦ ?_
          by_cases hz : pitZ (F ω) y v ≤ t
          · have h_eq1 : (fun n : ℕ ↦ ψn n v) = fun _ ↦ (1 : ℝ) := by
              ext n
              exact Set.indicator_of_mem (hz.trans (hq_gt n).le) (fun _ ↦ (1 : ℝ))
            have h_eq2 : ψ v = 1 := Set.indicator_of_mem hz (fun _ ↦ (1 : ℝ))
            rw [h_eq1, h_eq2]
            exact tendsto_const_nhds
          · push Not at hz
            have h_ev0 : ∀ᶠ n : ℕ in atTop, ψn n v = 0 := by
              filter_upwards [hq_tendsto.eventually (eventually_lt_nhds hz)] with n hn
              exact Set.indicator_of_notMem (not_le_of_gt hn) (fun _ ↦ (1 : ℝ))
            have h_eq2 : ψ v = 0 := Set.indicator_of_notMem (not_le_of_gt hz) (fun _ ↦ (1 : ℝ))
            rw [h_eq2]
            exact tendsto_const_nhds.congr' (h_ev0.mono fun _ h ↦ h.symm)
        have h_int_const : Integrable (fun _ : ℝ ↦ (1 : ℝ))
            ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) := by
          have h_fin : Fact ((volume : Measure ℝ) (Ioc (0 : ℝ) 1) < ⊤) := ⟨measure_Ioc_lt_top⟩
          exact integrable_const (1 : ℝ)
        exact tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
          hψn_meas h_int_const hψn_bdd hψ_lim
      have h_dom := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
        hφn_meas (integrable_const (1 : ℝ)) hφn_bdd hφ_lim
      have h_vals : (fun n : ℕ ↦ ∫ y, φn n y ∂(condLaw Y Ψ P ω : Measure ℝ)) =
          fun n : ℕ ↦ (q n : ℝ) := funext fun n ↦ hω (q n) (hq_mem n)
      rw [h_vals] at h_dom
      exact tendsto_nhds_unique h_dom hq_tendsto
    refine ⟨hF_Ψ, fun y ↦ ?_⟩
    filter_upwards [h_ae_cdf] with ω hω
    rw [hω]

end IdealCalibrationPIT

/-! ### Section 3: Rolling-Event Auto-Calibration and PIT Test (Definition 3.5 & Proposition 3.6) -/

section RollingEventPIT

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma indep_mono {P : Measure[mΩ] Ω} {m₁ m₂ m₁' m₂' : MeasurableSpace Ω}
    (h : ProbabilityTheory.Indep m₁' m₂' P) (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') :
    ProbabilityTheory.Indep m₁ m₂ P := by
  rw [ProbabilityTheory.Indep_iff] at h ⊢
  intro A B hA hB
  exact h A B (h₁ A hA) (h₂ B hB)

/-- **Definition 3.5 (`\label{rolling_auto-calibration}`, Eq. 218)**:
A sequence `(μ_0, ..., μ_{n-1})` of random probability measures on a standard Borel space `S` is
auto-calibrated as a rolling-event probability forecast sequence for observations
`(Y_0, ..., Y_{n-1})` if `μ_i` is a version of `ℒ(Y_i | μ_0, Y_0, ..., μ_{i-1}, Y_{i-1}, μ_i)`
for each `i : Fin n`. -/
def IsRollingAutoCalibrated {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {n : ℕ} (Y : Fin n → Ω → S) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P]
    (μ : Fin n → Ω → ProbabilityMeasure S) : Prop :=
  ∀ i : Fin n, IsCondLawVersion (Y i) (rollingSigma μ Y i) P (μ i)

theorem isRollingAutoCalibrated_def {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] {n : ℕ} {Y : Fin n → Ω → S} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {μ : Fin n → Ω → ProbabilityMeasure S} :
    IsRollingAutoCalibrated Y P μ ↔
      ∀ i : Fin n, IsCondLawVersion (Y i) (rollingSigma μ Y i) P (μ i) := by
  unfold IsRollingAutoCalibrated
  rfl

/-- **Definition 3.5 (`\label{rolling_auto-calibration}`, CDF form, line 221)**:
A sequence `(F_0, ..., F_{n-1})` of random cumulative distribution functions is auto-calibrated as
a rolling-event probability forecast sequence for real observations `(Y_0, ..., Y_{n-1})` if
`F_i` is a version of `F_{Y_i | F_0, Y_0, ..., F_{i-1}, Y_{i-1}, F_i}` for each `i : Fin n`. -/
def IsRollingAutoCalibratedCdf {n : ℕ} (Y : Fin n → Ω → ℝ) (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] (F : Fin n → Ω → CdfFun) : Prop :=
  ∀ i : Fin n, IsCondCdfVersion (Y i) (rollingSigma F Y i) P (F i)

theorem isRollingAutoCalibratedCdf_def {n : ℕ} {Y : Fin n → Ω → ℝ} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {F : Fin n → Ω → CdfFun} :
    IsRollingAutoCalibratedCdf Y P F ↔
      ∀ i : Fin n, IsCondCdfVersion (Y i) (rollingSigma F Y i) P (F i) := by
  unfold IsRollingAutoCalibratedCdf
  rfl

private lemma comap_phiCdf_symm (F : Ω → CdfFun) :
    MeasurableSpace.comap (fun ω ↦ phiCdf.symm (F ω)) inferInstance =
      MeasurableSpace.comap F inferInstance := by
  refine le_antisymm ?_ ?_
  · exact (phiCdf.symm.measurable.comp (Measurable.of_comap_le le_rfl)).comap_le
  · have h_eq : F = fun ω ↦ phiCdf (phiCdf.symm (F ω)) := funext fun ω ↦ by simp
    conv_lhs => rw [h_eq]
    exact (phiCdf.measurable.comp (Measurable.of_comap_le le_rfl)).comap_le

private lemma rollingSigma_phiCdf_symm {n : ℕ} (F : Fin n → Ω → CdfFun) (Y : Fin n → Ω → ℝ)
    (i : Fin n) :
    rollingSigma (fun j ω ↦ phiCdf.symm (F j ω)) Y i = rollingSigma F Y i := by
  unfold rollingSigma prefixSigma
  simp_rw [comap_phiCdf_symm]

/-- Equivalence between rolling-event auto-calibration for random distribution functions `F` and
for the corresponding random probability measures `i ω ↦ φ⁻¹(F_i(ω))` (Section 3, line 221). -/
theorem isRollingAutoCalibratedCdf_iff {n : ℕ} {Y : Fin n → Ω → ℝ} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {F : Fin n → Ω → CdfFun} :
    IsRollingAutoCalibratedCdf Y P F ↔
      IsRollingAutoCalibrated Y P (fun i ω ↦ phiCdf.symm (F i ω)) := by
  simp only [isRollingAutoCalibratedCdf_def, isRollingAutoCalibrated_def,
    isCondCdfVersion_iff_isCondLawVersion, rollingSigma_phiCdf_symm]

/-- **Proposition 3.6 (`\label{PIT_values}`, equivalence `(i) ↔ (ii)`, lines 235–245)**:
Let `(F_0, ..., F_{n-1})` be random distribution functions, `(Y_0, ..., Y_{n-1})` real random
variables, and `(V_0, ..., V_{n-1})` uniform `𝒰([0, 1])` random variables independent of
`σ(F_0, ..., F_{n-1}, Y_0, ..., Y_{n-1})`. Letting `Z_i = Z(F_i, Y_i, V_i)`, the sequence
`(F_0, ..., F_{n-1})` is auto-calibrated as a rolling-event forecast sequence for
`(Y_0, ..., Y_{n-1})` if and only if for each `i`, `Z_i ~ 𝒰([0, 1])` and `Z_i` is independent
of `σ(F_0, ..., F_i, Y_0, ..., Y_{i-1})`. -/
theorem rollingAutoCalibrated_pit_iff {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {F : Fin n → Ω → CdfFun} {Y V : Fin n → Ω → ℝ}
    (hF : ∀ i, Measurable[mΩ] (F i)) (hY : ∀ i, Measurable[mΩ] (Y i))
    (hV_meas : ∀ i, Measurable[mΩ] (V i))
    (hV_law : ∀ i, ProbabilityTheory.HasLaw (V i)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV_indep_FY : ProbabilityTheory.Indep (tupleSigma V) (tupleSigma F ⊔ tupleSigma Y) P) :
    IsRollingAutoCalibratedCdf Y P F ↔
      ∀ i : Fin n,
        ProbabilityTheory.HasLaw (fun ω ↦ pitZ (F i ω) (Y i ω) (V i ω))
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        ProbabilityTheory.Indep
          (MeasurableSpace.comap (fun ω ↦ pitZ (F i ω) (Y i ω) (V i ω)) inferInstance)
          (rollingSigma F Y i) P := by
  have h_each : ∀ i : Fin n,
      IsCondCdfVersion (Y i) (rollingSigma F Y i) P (F i) ↔
        ProbabilityTheory.HasLaw (fun ω ↦ pitZ (F i ω) (Y i ω) (V i ω))
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        ProbabilityTheory.Indep
          (MeasurableSpace.comap (fun ω ↦ pitZ (F i ω) (Y i ω) (V i ω)) inferInstance)
          (rollingSigma F Y i) P := by
    intro i
    have hΨ : rollingSigma F Y i ≤ mΩ := rollingSigma_le hF hY i
    have hVi_indep : ProbabilityTheory.Indep
        (MeasurableSpace.comap (V i) inferInstance)
        (rollingSigma F Y i ⊔ MeasurableSpace.comap (Y i) inferInstance) P := by
      refine indep_mono hV_indep_FY (le_tupleSigma V i)
        (sup_le ?_ ((le_tupleSigma Y i).trans le_sup_right))
      exact rollingSigma_le (mΩ := tupleSigma F ⊔ tupleSigma Y)
        (fun j ↦ (measurable_at_tupleSigma F j).mono le_sup_left le_rfl)
        (fun j ↦ (measurable_at_tupleSigma Y j).mono le_sup_right le_rfl) i
    rw [ideallyCalibrated_pit_iff hΨ (hY i) (hV_meas i) (hV_law i) hVi_indep]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨measurable_fst_at_rollingSigma F Y i, h⟩⟩
  simp only [isRollingAutoCalibratedCdf_def, h_each]

private lemma indep_sup_right_of_indep_of_indep_sup {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h₁₂ : ProbabilityTheory.Indep m₁ m₂ P)
    (h₃ : ProbabilityTheory.Indep m₃ (m₁ ⊔ m₂) P) :
    ProbabilityTheory.Indep m₁ (m₂ ⊔ m₃) P := by
  let p₁ : Set (Set Ω) := {A : Set Ω | MeasurableSet[m₁] A}
  let p₂ : Set (Set Ω) :=
    {S : Set Ω | ∃ (B C : Set Ω), MeasurableSet[m₂] B ∧ MeasurableSet[m₃] C ∧ S = B ∩ C}
  refine ProbabilityTheory.IndepSets.indep (m1 := m₁) (m2 := m₂ ⊔ m₃) hm₁ (sup_le hm₂ hm₃)
    (p1 := p₁) (p2 := p₂) ?_ ?_ (@MeasurableSpace.generateFrom_measurableSet Ω m₁).symm ?_ ?_
  · intro A₁ hA₁ A₂ hA₂ _
    exact hA₁.inter hA₂
  · rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    refine ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, ?_⟩
    ext ω
    simp only [mem_inter_iff]
    tauto
  · refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro B hB
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨B, univ, hB, MeasurableSet.univ, by simp⟩
      · intro C hC
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨univ, C, MeasurableSet.univ, hC, by simp⟩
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

/-- **Proposition 3.6 (`\label{PIT_values}`, consequence, line 247 & line 270)**:
If `(F_0, ..., F_{n-1})` is auto-calibrated as a rolling-event forecast sequence for
`(Y_0, ..., Y_{n-1})` and `(V_0, ..., V_{n-1})` are i.i.d. `𝒰([0, 1])` random variables
independent of `σ(F_0, ..., F_{n-1}, Y_0, ..., Y_{n-1})`, then the PIT values
`Z_i = Z(F_i, Y_i, V_i)` are i.i.d. `𝒰([0, 1])`. -/
theorem rollingAutoCalibrated_iIndepFun_uniform {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} {F : Fin n → Ω → CdfFun} {Y V : Fin n → Ω → ℝ}
    (hF : ∀ i, Measurable[mΩ] (F i)) (hY : ∀ i, Measurable[mΩ] (Y i))
    (hV_meas : ∀ i, Measurable[mΩ] (V i))
    (hV_law : ∀ i, ProbabilityTheory.HasLaw (V i)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV_indep : ProbabilityTheory.iIndepFun V P)
    (hV_indep_FY : ProbabilityTheory.Indep (tupleSigma V) (tupleSigma F ⊔ tupleSigma Y) P)
    (hcal : IsRollingAutoCalibratedCdf Y P F) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ pitZ (F i ω) (Y i ω) (V i ω)) P ∧
      ∀ i : Fin n,
        ProbabilityTheory.HasLaw (fun ω ↦ pitZ (F i ω) (Y i ω) (V i ω))
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  let Z : Fin n → Ω → ℝ := fun i ω ↦ pitZ (F i ω) (Y i ω) (V i ω)
  have h_pit := (rollingAutoCalibrated_pit_iff hF hY hV_meas hV_law hV_indep_FY).mp hcal
  have hZ_meas : ∀ i : Fin n, Measurable[mΩ] (Z i) := fun i ↦
    measurable_pitZ.comp (((hF i).prodMk (hY i)).prodMk (hV_meas i))
  refine ⟨iIndepFun_of_indep_strictPrefixSigma fun i ↦ ?_, fun i ↦ (h_pit i).1⟩
  have h_past_V : ProbabilityTheory.Indep (strictPrefixSigma V i)
      (MeasurableSpace.comap (V i) inferInstance ⊔ (tupleSigma F ⊔ tupleSigma Y)) P := by
    refine indep_sup_right_of_indep_of_indep_sup
      (strictPrefixSigma_le hV_meas i) (hV_meas i).comap_le
      (sup_le (tupleSigma_le hF) (tupleSigma_le hY))
      (indep_strictPrefixSigma_of_iIndepFun hV_meas hV_indep i).symm ?_
    exact indep_mono hV_indep_FY.symm le_rfl
      (sup_le ((strictPrefixSigma_le_prefixSigma V i).trans (prefixSigma_le_tupleSigma V i))
        (le_tupleSigma V i))
  have h_Zi_le : MeasurableSpace.comap (Z i) inferInstance ≤
      MeasurableSpace.comap (V i) inferInstance ⊔ (tupleSigma F ⊔ tupleSigma Y) := by
    refine Measurable.comap_le ?_
    have hFi : Measurable[MeasurableSpace.comap (V i) inferInstance ⊔ (tupleSigma F ⊔ tupleSigma Y)]
        (F i) :=
      (measurable_at_tupleSigma F i).mono (le_sup_left.trans le_sup_right) le_rfl
    have hYi : Measurable[MeasurableSpace.comap (V i) inferInstance ⊔ (tupleSigma F ⊔ tupleSigma Y)]
        (Y i) :=
      (measurable_at_tupleSigma Y i).mono (le_sup_right.trans le_sup_right) le_rfl
    have hVi : Measurable[MeasurableSpace.comap (V i) inferInstance ⊔ (tupleSigma F ⊔ tupleSigma Y)]
        (V i) :=
      Measurable.of_comap_le le_sup_left
    exact measurable_pitZ.comp ((hFi.prodMk hYi).prodMk hVi)
  have h_roll_le : rollingSigma F Y i ≤
      MeasurableSpace.comap (V i) inferInstance ⊔ (tupleSigma F ⊔ tupleSigma Y) :=
    rollingSigma_le
      (mΩ := MeasurableSpace.comap (V i) inferInstance ⊔ (tupleSigma F ⊔ tupleSigma Y))
      (fun j ↦ (measurable_at_tupleSigma F j).mono (le_sup_left.trans le_sup_right) le_rfl)
      (fun j ↦ (measurable_at_tupleSigma Y j).mono (le_sup_right.trans le_sup_right) le_rfl) i
  have h_Zi_past : ProbabilityTheory.Indep (MeasurableSpace.comap (Z i) inferInstance)
      (rollingSigma F Y i ⊔ strictPrefixSigma V i) P :=
    indep_sup_right_of_indep_of_indep_sup
      (hZ_meas i).comap_le (rollingSigma_le hF hY i) (strictPrefixSigma_le hV_meas i)
      (h_pit i).2 (indep_mono h_past_V le_rfl (sup_le h_Zi_le h_roll_le))
  have h_strict_Z_le : strictPrefixSigma Z i ≤ rollingSigma F Y i ⊔ strictPrefixSigma V i := by
    refine strictPrefixSigma_le_of_forall_lt fun j hji ↦ ?_
    have hFj : Measurable[rollingSigma F Y i ⊔ strictPrefixSigma V i] (F j) :=
      (measurable_at_prefixSigma F hji.le).mono
        ((prefixSigma_le_rollingSigma F Y i).trans le_sup_left) le_rfl
    have hYj : Measurable[rollingSigma F Y i ⊔ strictPrefixSigma V i] (Y j) :=
      (measurable_at_strictPrefixSigma Y hji).mono
        ((strictPrefixSigma_le_rollingSigma F Y i).trans le_sup_left) le_rfl
    have hVj : Measurable[rollingSigma F Y i ⊔ strictPrefixSigma V i] (V j) :=
      (measurable_at_strictPrefixSigma V hji).mono le_sup_right le_rfl
    exact measurable_pitZ.comp ((hFj.prodMk hYj).prodMk hVj)
  exact indep_mono h_Zi_past le_rfl h_strict_Z_le

end RollingEventPIT

/-! ### Section 4: Preservation under Proper Scoring Rule Transformations (Proposition 3.8) -/

section ScoreTransform

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  [StandardBorelSpace S] [Nonempty S]

/-- **Proposition 3.8 (`\label{transformation}`, lines 291–295 & Appendix lines 958–977)**:
Let `(μ_0, ..., μ_{n-1})` be random probability measures on a standard Borel space `S` that are
auto-calibrated as a rolling-event forecast sequence for `(Y_0, ..., Y_{n-1})`, and let
`g : ProbabilityMeasure S × S → ℝ` be jointly measurable. Then `(Γ_g(μ_0), ..., Γ_g(μ_{n-1}))`
is auto-calibrated as a rolling-event forecast sequence for
`(g(μ_0, Y_0), ..., g(μ_{n-1}, Y_{n-1}))`. -/
theorem rollingAutoCalibrated_scoreTransform {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {μ : Fin n → Ω → ProbabilityMeasure S} {Y : Fin n → Ω → S}
    (hμ : ∀ i, Measurable[mΩ] (μ i)) (hY : ∀ i, Measurable[mΩ] (Y i))
    (g : ProbabilityMeasure S × S → ℝ) (hg : Measurable g)
    (hcal : IsRollingAutoCalibrated Y P μ) :
    IsRollingAutoCalibratedCdf (fun i ω ↦ g (μ i ω, Y i ω)) P
      (fun i ω ↦ scoreTransformCdf g hg (μ i ω)) := by
  let F' : Fin n → Ω → CdfFun := fun j ω ↦ scoreTransformCdf g hg (μ j ω)
  let Y' : Fin n → Ω → ℝ := fun j ω ↦ g (μ j ω, Y j ω)
  have hY' : ∀ j : Fin n, Measurable[mΩ] (Y' j) := fun j ↦ hg.comp ((hμ j).prodMk (hY j))
  intro i
  let Ψ : MeasurableSpace Ω := rollingSigma μ Y i
  let Ψ' : MeasurableSpace Ω := rollingSigma F' Y' i
  have hΨ : Ψ ≤ mΩ := rollingSigma_le hμ hY i
  have hΨ'Ψ : Ψ' ≤ Ψ := by
    refine rollingSigma_le_of_le (fun j hji ↦ ?_) (fun j hji ↦ ?_)
    · have hμj : Measurable[Ψ] (μ j) :=
        (measurable_at_prefixSigma μ hji).mono (prefixSigma_le_rollingSigma μ Y i) le_rfl
      exact (measurable_scoreTransformCdf g hg).comp hμj
    · have hμj : Measurable[Ψ] (μ j) :=
        (measurable_at_prefixSigma μ hji.le).mono (prefixSigma_le_rollingSigma μ Y i) le_rfl
      have hYj : Measurable[Ψ] (Y j) :=
        (measurable_at_strictPrefixSigma Y hji).mono
          (strictPrefixSigma_le_rollingSigma μ Y i) le_rfl
      exact hg.comp (hμj.prodMk hYj)
  have hΨ' : Ψ' ≤ mΩ := hΨ'Ψ.trans hΨ
  refine ⟨measurable_fst_at_rollingSigma F' Y' i, fun y ↦ ?_⟩
  have h_ce_target := condCdf_apply_ae_eq_condExp P hΨ' (hY' i) y
  let Sg : Set (ProbabilityMeasure S × S) := {q : ProbabilityMeasure S × S | g q ≤ y}
  let Sp : Set (Ω × S) := {p : Ω × S | (μ i p.1, p.2) ∈ Sg}
  let H : Ω × S → ℝ := fun p ↦ Sg.indicator (fun _ ↦ (1 : ℝ)) (μ i p.1, p.2)
  have hH : Measurable[Ψ.prod inferInstance] H := by
    have h_pair : Measurable[Ψ.prod inferInstance] (fun p : Ω × S ↦ (μ i p.1, p.2)) :=
      ((measurable_fst_at_rollingSigma μ Y i).comp measurable_fst).prodMk measurable_snd
    have h_set : MeasurableSet Sg := hg measurableSet_Iic
    have h_eq : H = Sp.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p
      by_cases hp : g (μ i p.1, p.2) ≤ y
      · exact (Set.indicator_of_mem (s := Sg) hp (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_mem (s := Sp) hp (fun _ ↦ (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem (s := Sg) hp (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_notMem (s := Sp) hp (fun _ ↦ (1 : ℝ))).symm
    rw [h_eq]
    exact measurable_const.indicator (h_pair h_set)
  have hH_comp : (fun ω ↦ H (ω, Y i ω)) = (Y' i ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : g (μ i ω, Y i ω) ≤ y
    · exact (Set.indicator_of_mem (s := Sg) hω (fun _ ↦ (1 : ℝ))).trans
        (Set.indicator_of_mem (s := Y' i ⁻¹' Iic y) hω (fun _ ↦ (1 : ℝ))).symm
    · exact (Set.indicator_of_notMem (s := Sg) hω (fun _ ↦ (1 : ℝ))).trans
        (Set.indicator_of_notMem (s := Y' i ⁻¹' Iic y) hω (fun _ ↦ (1 : ℝ))).symm
  have hH_int : Integrable (fun ω ↦ H (ω, Y i ω)) P := by
    rw [hH_comp]
    exact (integrable_const (1 : ℝ)).indicator (hY' i measurableSet_Iic)
  have h_disint := disintegration_condExp (hY i) hΨ hH hH_int
  rw [hH_comp] at h_disint
  have h_law_ae : condLaw (Y i) Ψ P =ᵐ[P] μ i :=
    (ae_eq_condLaw_of_isCondLawVersion (hcal i)).symm
  have h_ce_big : P[(Y' i ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) | Ψ] =ᵐ[P]
      fun ω ↦ F' i ω y := by
    filter_upwards [h_disint, h_law_ae] with ω hω h_law
    rw [hω, h_law]
    let Ss : Set S := {s : S | g (μ i ω, s) ≤ y}
    have h_slice : MeasurableSet Ss :=
      (hg.comp (measurable_const.prodMk measurable_id)) measurableSet_Iic
    have h_ind_s : (fun s : S ↦ H (ω, s)) = Ss.indicator (fun _ ↦ (1 : ℝ)) := by
      ext s
      by_cases hs : g (μ i ω, s) ≤ y
      · exact (Set.indicator_of_mem (s := Sg) hs (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_mem (s := Ss) hs (fun _ ↦ (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem (s := Sg) hs (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_notMem (s := Ss) hs (fun _ ↦ (1 : ℝ))).symm
    rw [h_ind_s, integral_indicator h_slice, setIntegral_const, smul_eq_mul, mul_one]
    exact (scoreTransformCdf_apply g hg (μ i ω) y).symm
  have h_F'y_meas : StronglyMeasurable[Ψ'] (fun ω ↦ F' i ω y) :=
    ((measurable_eval_cdfFun y).comp (measurable_fst_at_rollingSigma F' Y' i)).stronglyMeasurable
  have h_F'y_int : Integrable (fun ω ↦ F' i ω y) P :=
    Integrable.of_bound (h_F'y_meas.mono hΨ').aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ((F' i ω).nonneg y)]
        exact (F' i ω).le_one y)
  have h_tower : P[(Y' i ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) | Ψ'] =ᵐ[P]
      fun ω ↦ F' i ω y := by
    have h1 := (condExp_condExp_of_le (μ := P) hΨ'Ψ hΨ
      (f := (Y' i ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)))).symm
    have h2 : P[P[(Y' i ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) | Ψ] | Ψ'] =ᵐ[P]
        P[fun ω ↦ F' i ω y | Ψ'] :=
      condExp_congr_ae h_ce_big
    have h3 : P[fun ω ↦ F' i ω y | Ψ'] = fun ω ↦ F' i ω y :=
      condExp_of_stronglyMeasurable hΨ' h_F'y_meas h_F'y_int
    exact h1.trans (h2.trans (EventuallyEq.of_eq h3))
  exact (h_ce_target.trans h_tower).symm

end ScoreTransform

end Papers.arxiv_2606_31621

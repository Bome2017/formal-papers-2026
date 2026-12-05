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
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Probability Forecast Revisions and Auto-Calibration

This module formalizes the first half of Section 5 (`\label{revisions}`) — conditional
expectations of random forecast revisions, Proposition 5.2, and Proposition 5.3 — of
*Calibrated Probability Forecast Sequences and Measure-Valued Martingales* (`arXiv:2606.31621v1`):

* `IsCondExpectationRevision`: conditional expectation `𝔼[R' | Ψ]` of a random forecast revision
  `R' : Ω → RevisionFun` given a sub-`σ`-algebra `Ψ` via point evaluations on `(0, 1)`
  (Section 5, line 490).
* `condCdf_quantile_eq_condExpCdf`: conditional distribution function identity
  `F_{G⁻¹(U) | Ψ} = 𝔼[G | Ψ]` when `U ~ 𝒰([0, 1])` is independent of `σ(Ψ, G)`
  (Section 5, Eq. 509).
* `cdfMartingale_iff_condExp_forecastRevision`: characterization of the distribution-function
  martingale condition `F = 𝔼[G | Ψ]` via `Ψ`-measurability of `F` and `𝔼[R(F, G) | Ψ] = I`
  (Proposition 5.2 `\label{R}`, lines 493–519).
* `fixedAutoCalibrated_iff_condExp_revisions`: characterization of fixed-event auto-calibration
  of `(F_0, ..., F_n)` for `Y` via `𝔼[R(F_i, F_{i+1}) | F_0, ..., F_i] = I` and
  `𝔼[R(F_n, φ(δ_Y)) | F_0, ..., F_n] = I` (Proposition 5.3 `\label{auto-calibrated_revisions}`,
  lines 522–552).

## Source correspondence

* Section 5 (`\label{revisions}`), lines 490–552: `IsCondExpectationRevision`,
  `condCdf_quantile_eq_condExpCdf` (Eq. 509), `cdfMartingale_iff_condExp_forecastRevision`
  (Proposition 5.2 `\label{R}`), and `fixedAutoCalibrated_iff_condExp_revisions`
  (Proposition 5.3 `\label{auto-calibrated_revisions}`).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Conditional Expectation of Random Forecast Revisions -/

section CondExpRevision

/-- Predicate expressing that `I₀ : Ω → RevisionFun` is a version of the conditional expectation
`𝔼[R' | Ψ]` of a random forecast revision `R' : Ω → RevisionFun` given a sub-`σ`-algebra `Ψ`
(Section 5, line 490). -/
def IsCondExpectationRevision {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R' : Ω → RevisionFun) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (I₀ : Ω → RevisionFun) : Prop :=
  Measurable[Ψ] I₀ ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, (fun ω ↦ I₀ ω t) =ᵐ[P] P[fun ω ↦ R' ω t | Ψ]

/-- Unfolding characterization of `IsCondExpectationRevision`. -/
theorem isCondExpectationRevision_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R' : Ω → RevisionFun) (Ψ : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (I₀ : Ω → RevisionFun) :
    IsCondExpectationRevision R' Ψ P I₀ ↔
      Measurable[Ψ] I₀ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, (fun ω ↦ I₀ ω t) =ᵐ[P] P[fun ω ↦ R' ω t | Ψ] := by
  unfold IsCondExpectationRevision
  rfl

end CondExpRevision

/-! ### Section 2: Uniform Clamping and Quantile Conditional Distribution (Eq. 509) -/

section QuantileCondCdf

private noncomputable def clampIoo (u : ℝ) : Ioo (0 : ℝ) 1 := by
  classical
  exact if hu : u ∈ Ioo (0 : ℝ) 1 then ⟨u, hu⟩ else ⟨1 / 2, by norm_num⟩

private lemma clampIoo_val_of_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (clampIoo u : ℝ) = u := by
  classical
  unfold clampIoo
  rw [dite_eq_left hu]

private lemma measurable_clampIoo : Measurable clampIoo := by
  classical
  have h_val : Measurable (fun u : ℝ ↦ (clampIoo u : ℝ)) := by
    have h_eq : (fun u : ℝ ↦ (clampIoo u : ℝ)) =
        fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then u else 1 / 2 := by
      ext u
      simp only [clampIoo]
      split_ifs <;> rfl
    rw [h_eq]
    exact Measurable.ite (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)) measurable_id measurable_const
  exact Measurable.subtype_mk h_val

private lemma ae_mem_Ioo_of_hasLaw_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {U : Ω → ℝ} (hU_meas : Measurable[mΩ] U)
    (hU_law : ProbabilityTheory.HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P) :
    ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  have h_compl : {ω : Ω | ¬ U ω ∈ Ioo (0 : ℝ) 1} = U ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := rfl
  rw [h_compl, ← Measure.map_apply (mα := mΩ) hU_meas measurableSet_Ioo.compl, hU_law.map_eq,
    Measure.restrict_apply measurableSet_Ioo.compl]
  have hdiff : (Ioo (0 : ℝ) 1)ᶜ ∩ Ioc (0 : ℝ) 1 = {1} := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, mem_Ioc, mem_singleton_iff]
    constructor
    · rintro ⟨hnot, hx0, hx1⟩
      by_contra hne
      exact hnot ⟨hx0, lt_of_le_of_ne hx1 hne⟩
    · rintro rfl
      norm_num
  rw [hdiff, Real.volume_singleton]

private lemma hasLaw_and_indep_congr_ae {Ω : Type*} {Ψ mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {μ : Measure ℝ}
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : Measurable[mΩ] Z₁) (h_ae : Z₁ =ᵐ[P] Z₂) :
    (ProbabilityTheory.HasLaw Z₁ μ P ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap Z₁ inferInstance) Ψ P) ↔
    (ProbabilityTheory.HasLaw Z₂ μ P ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap Z₂ inferInstance) Ψ P) := by
  have h_map : Measure.map Z₁ P = Measure.map Z₂ P := Measure.map_congr h_ae
  have h_law : ProbabilityTheory.HasLaw Z₁ μ P ↔ ProbabilityTheory.HasLaw Z₂ μ P := by
    constructor
    · intro h
      exact ⟨hZ₁.aemeasurable.congr h_ae, h_map.symm.trans h.map_eq⟩
    · intro h
      exact ⟨hZ₁.aemeasurable, h_map.trans h.map_eq⟩
  have h_indep :
      ProbabilityTheory.Indep (MeasurableSpace.comap Z₁ inferInstance) Ψ P ↔
      ProbabilityTheory.Indep (MeasurableSpace.comap Z₂ inferInstance) Ψ P := by
    rw [ProbabilityTheory.Indep_iff (MeasurableSpace.comap Z₁ inferInstance) Ψ P,
      ProbabilityTheory.Indep_iff (MeasurableSpace.comap Z₂ inferInstance) Ψ P]
    refine ⟨fun h S₁ S₂ hS₁ hS₂ ↦ ?_, fun h S₁ S₂ hS₁ hS₂ ↦ ?_⟩
    · rcases hS₁ with ⟨A, hA, rfl⟩
      have hA₁ : MeasurableSet[MeasurableSpace.comap Z₁ inferInstance] (Z₁ ⁻¹' A) := ⟨A, hA, rfl⟩
      have h_eq1 : P (Z₂ ⁻¹' A) = P (Z₁ ⁻¹' A) := by
        refine measure_congr ?_
        filter_upwards [h_ae] with ω hω
        simp [hω]
      have h_eq2 : P (Z₂ ⁻¹' A ∩ S₂) = P (Z₁ ⁻¹' A ∩ S₂) := by
        refine measure_congr ?_
        filter_upwards [h_ae] with ω hω
        simp [hω]
      rw [h_eq1, h_eq2]
      exact h (Z₁ ⁻¹' A) S₂ hA₁ hS₂
    · rcases hS₁ with ⟨A, hA, rfl⟩
      have hA₂ : MeasurableSet[MeasurableSpace.comap Z₂ inferInstance] (Z₂ ⁻¹' A) := ⟨A, hA, rfl⟩
      have h_eq1 : P (Z₁ ⁻¹' A) = P (Z₂ ⁻¹' A) := by
        refine measure_congr ?_
        filter_upwards [h_ae] with ω hω
        simp [hω]
      have h_eq2 : P (Z₁ ⁻¹' A ∩ S₂) = P (Z₂ ⁻¹' A ∩ S₂) := by
        refine measure_congr ?_
        filter_upwards [h_ae] with ω hω
        simp [hω]
      rw [h_eq1, h_eq2]
      exact h (Z₂ ⁻¹' A) S₂ hA₂ hS₂
  exact and_congr h_law h_indep

/-- **Section 5, Eq. 509**: If `G` is a random distribution function, `Ψ ≤ mΩ` is a sub-`σ`-algebra,
and `U ~ 𝒰([0, 1])` is independent of `σ(Ψ, G)`, then `𝔼[G | Ψ]` is a version of the regular
conditional distribution function `F_{G⁻¹(U) | Ψ}`. -/
theorem condCdf_quantile_eq_condExpCdf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {G : Ω → CdfFun} (hG : Measurable[mΩ] G)
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ)
    {U : Ω → ℝ} (hU_meas : Measurable[mΩ] U)
    (hU_law : ProbabilityTheory.HasLaw U ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.Indep
      (MeasurableSpace.comap U inferInstance) (Ψ ⊔ MeasurableSpace.comap G inferInstance) P) :
    IsCondCdfVersion (fun ω ↦ quantileCdf (G ω) (U ω)) Ψ P
      (fun ω ↦ phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G ω')) Ψ P ω)) := by
  let Q : Ω → ℝ := fun ω ↦ quantileCdf (G ω) (U ω)
  let Q₀ : Ω → ℝ := fun ω ↦ quantileCdf (G ω) (clampIoo (U ω)).1
  have hQ₀_meas : Measurable[mΩ] Q₀ :=
    measurable_quantileCdf.comp (hG.prodMk (measurable_clampIoo.comp hU_meas))
  have hU_ioo : ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 := ae_mem_Ioo_of_hasLaw_uniform hU_meas hU_law
  have hQ_ae : Q₀ =ᵐ[P] Q := by
    filter_upwards [hU_ioo] with ω hω
    change quantileCdf (G ω) (clampIoo (U ω)).1 = quantileCdf (G ω) (U ω)
    rw [clampIoo_val_of_mem hω]
  refine isCondCdfVersion_iff.mpr
    ⟨phiCdf.measurable.comp (measurable_condExpProbMeasure _ Ψ P), fun y ↦ ?_⟩
  have h_ce_Q₀ := condCdf_apply_ae_eq_condExp P hΨ hQ₀_meas y
  let Ψ₁ : MeasurableSpace Ω := Ψ ⊔ MeasurableSpace.comap G inferInstance
  have hΨ₁ : Ψ₁ ≤ mΩ := sup_le hΨ hG.comap_le
  have hG_Ψ₁ : Measurable[Ψ₁] G := Measurable.of_comap_le le_sup_right
  let Sf : Set (CdfFun × ℝ) := {p : CdfFun × ℝ | quantileCdf p.1 (clampIoo p.2).1 ≤ y}
  let f : CdfFun × ℝ → ℝ := Sf.indicator (fun _ ↦ (1 : ℝ))
  have h_qf_meas : Measurable (fun p : CdfFun × ℝ ↦ quantileCdf p.1 (clampIoo p.2).1) :=
    measurable_quantileCdf.comp (measurable_fst.prodMk (measurable_clampIoo.comp measurable_snd))
  have hf : Measurable f := measurable_const.indicator (h_qf_meas measurableSet_Iic)
  have hf_bdd : ∃ C : ℝ, ∀ p : CdfFun × ℝ, |f p| ≤ C := by
    refine ⟨1, fun p ↦ ?_⟩
    by_cases hp : p ∈ Sf <;> simp [f, hp]
  have h_indep_step := condExp_comp_of_indep hΨ₁ hG_Ψ₁ hU_meas hU_indep hf hf_bdd
  have hf_comp : (fun ω ↦ f (G ω, U ω)) = (Q₀ ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : Q₀ ω ≤ y
    · exact (Set.indicator_of_mem (s := Sf) hω (fun _ ↦ (1 : ℝ))).trans
        (Set.indicator_of_mem (s := Q₀ ⁻¹' Iic y) hω (fun _ ↦ (1 : ℝ))).symm
    · exact (Set.indicator_of_notMem (s := Sf) hω (fun _ ↦ (1 : ℝ))).trans
        (Set.indicator_of_notMem (s := Q₀ ⁻¹' Iic y) hω (fun _ ↦ (1 : ℝ))).symm
  rw [hf_comp, hU_law.map_eq] at h_indep_step
  have h_int_eval : ∀ G₀ : CdfFun,
      (∫ u, f (G₀, u) ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) = G₀ y := by
    intro G₀
    have h_ae_eq : (fun u : ℝ ↦ f (G₀, u)) =ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)]
        (Iic (G₀ y)).indicator (fun _ ↦ (1 : ℝ)) := by
      have h_ioo : (fun u : ℝ ↦ f (G₀, u)) =ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)]
          (Iic (G₀ y)).indicator (fun _ ↦ (1 : ℝ)) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
        have hiff : quantileCdf G₀ (clampIoo u).1 ≤ y ↔ u ≤ G₀ y := by
          rw [clampIoo_val_of_mem hu]
          exact quantileCdf_le_iff G₀ hu y
        by_cases huG : u ≤ G₀ y
        · exact (Set.indicator_of_mem (s := Sf) (hiff.mpr huG) (fun _ ↦ (1 : ℝ))).trans
            (Set.indicator_of_mem (s := Iic (G₀ y)) huG (fun _ ↦ (1 : ℝ))).symm
        · have hnot : (G₀, u) ∉ Sf := by
            rw [Set.mem_ofPred_eq, hiff]
            exact huG
          exact (Set.indicator_of_notMem (s := Sf) hnot (fun _ ↦ (1 : ℝ))).trans
            (Set.indicator_of_notMem (s := Iic (G₀ y)) huG (fun _ ↦ (1 : ℝ))).symm
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_ioo
    rw [integral_congr_ae h_ae_eq, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real]
    have hinter : Iic (G₀ y) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (G₀ y) := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (G₀.le_one y)⟩⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (G₀.nonneg y)]
  have h_step1 : P[(Q₀ ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) | Ψ₁] =ᵐ[P] fun ω ↦ G ω y := by
    filter_upwards [h_indep_step] with ω hω
    rw [hω, h_int_eval (G ω)]
  have h_tower : P[(Q₀ ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) | Ψ] =ᵐ[P]
      P[fun ω ↦ G ω y | Ψ] :=
    (condExp_condExp_of_le (le_sup_left : Ψ ≤ Ψ₁) hΨ₁).symm.trans (condExp_congr_ae h_step1)
  have h_nu := condExpProbMeasure_apply_ae_eq_condExp P hΨ
    (phiCdf.symm.measurable.comp hG) (measurableSet_Iic (a := y))
  have h_symm_eq : (fun ω ↦ ((⇑phiCdf.symm ∘ G) ω : Measure ℝ).real (Iic y)) =
      fun ω ↦ G ω y := by
    ext ω
    exact phiCdf_symm_measure_Iic (G ω) y
  rw [h_symm_eq] at h_nu
  have h_condLaw_eq : condLaw Q₀ Ψ P = condLaw Q Ψ P := by
    ext ω
    rw [toMeasure_condLaw, toMeasure_condLaw,
      ProbabilityTheory.condDistrib_congr_left hQ_ae]
  filter_upwards [h_ce_Q₀, h_tower, h_nu] with ω h1 h2 h3
  have h_lhs : phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G ω')) Ψ P ω) y =
      ((condExpProbMeasure (⇑phiCdf.symm ∘ G) Ψ P ω : ProbabilityMeasure ℝ) : Measure ℝ).real
        (Iic y) := by
    rw [phiCdf_apply_eq_real]
    rfl
  rw [h_lhs, h3, ← h2, ← h1, condCdf_apply Q₀, condCdf_apply Q, h_condLaw_eq]

end QuantileCondCdf

/-! ### Section 3: Martingale Characterization via Forecast Revisions (Proposition 5.2) -/

section RevisionMartingale

private lemma indep_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {m₁ m₂ m₁' m₂' : MeasurableSpace Ω}
    (h : ProbabilityTheory.Indep m₁' m₂' P) (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') :
    ProbabilityTheory.Indep m₁ m₂ P := by
  rw [ProbabilityTheory.Indep_iff] at h ⊢
  intro A B hA hB
  exact h A B (h₁ A hA) (h₂ B hB)

private lemma abs_indicator_one_le_one {α : Type*} (S : Set α) (x : α) :
    |S.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

private lemma map_quantileCdf_uniform (G₀ : CdfFun) :
    Measure.map (fun u : ℝ ↦ quantileCdf G₀ (clampIoo u).1)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) =
      (phiCdf.symm G₀ : Measure ℝ) := by
  let q : ℝ → ℝ := fun u ↦ quantileCdf G₀ (clampIoo u).1
  have hq : Measurable q :=
    measurable_quantileCdf.comp (measurable_const.prodMk measurable_clampIoo)
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [Measure.map_apply hq measurableSet_Iic]
  have h_ae_set : (q ⁻¹' Iic y : Set ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)]
      Iic (G₀ y) := by
    have h_ioo : (q ⁻¹' Iic y : Set ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)]
        Iic (G₀ y) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
      simp only [mem_preimage, mem_Iic, q]
      rw [clampIoo_val_of_mem hu]
      exact quantileCdf_le_iff G₀ hu y
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_ioo
  have hinter : Iic (G₀ y) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (G₀ y) := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (G₀.le_one y)⟩⟩
  rw [measure_congr h_ae_set, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Ioc,
    sub_zero, ← ENNReal.ofReal_toReal (measure_ne_top (phiCdf.symm G₀ : Measure ℝ) (Iic y)),
    ← measureReal_def, phiCdf_symm_measure_Iic]

private lemma forecastRevision_eq_integral_prod_uniform (F₀ G₀ : CdfFun) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    forecastRevision F₀ G₀ t =
      ∫ uv : ℝ × ℝ,
        ({r : ℝ × ℝ | pitZ F₀ r.1 r.2 ≤ t}).indicator (fun _ ↦ (1 : ℝ))
          (quantileCdf G₀ (clampIoo uv.1).1, uv.2)
        ∂(((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
            ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) := by
  rw [forecastRevision_apply_Ioo F₀ G₀ ht, ← map_quantileCdf_uniform G₀]
  let q : ℝ → ℝ := fun u ↦ quantileCdf G₀ (clampIoo u).1
  have hq : Measurable q :=
    measurable_quantileCdf.comp (measurable_const.prodMk measurable_clampIoo)
  let S : Set (ℝ × ℝ) := {r : ℝ × ℝ | pitZ F₀ r.1 r.2 ≤ t}
  have hS : MeasurableSet S :=
    (measurable_pitZ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      measurableSet_Iic
  let g : ℝ × ℝ → ℝ := fun uv ↦ S.indicator (fun _ ↦ (1 : ℝ)) (q uv.1, uv.2)
  have hg : Measurable g :=
    (measurable_const.indicator hS).comp ((hq.comp measurable_fst).prodMk measurable_snd)
  have h_inner : StronglyMeasurable
      (fun y : ℝ ↦ ∫ v in Ioc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (y, v)) :=
    ((measurable_const.indicator hS).stronglyMeasurable.integral_prod_right')
  rw [integral_map hq.aemeasurable h_inner.aestronglyMeasurable]
  have hfin : ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) :=
    ⟨lt_top_iff_ne_top.mpr hfin⟩
  have hg_int : Integrable g
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (Eventually.of_forall fun uv ↦ by
        rw [Real.norm_eq_abs]
        exact abs_indicator_one_le_one S (q uv.1, uv.2))
  exact (integral_prod g hg_int).symm

private lemma map_fst_prod_unit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) :
    Measure.map (Prod.fst : Ω × (ℝ × ℝ) → Ω)
      (P.prod (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)))) = P := by
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply measurable_fst hA, ← prod_univ, Measure.prod_prod, measure_univ, mul_one]

private lemma ae_eq_fst_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω}
    {f g : Ω → ℝ} (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    (fun p : Ω × (ℝ × ℝ) ↦ f p.1) =ᵐ[P.prod
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)))]
      (fun p : Ω × (ℝ × ℝ) ↦ g p.1) ↔ f =ᵐ[P] g := by
  let P' : Measure (Ω × (ℝ × ℝ)) :=
    P.prod (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)))
  have h_map : Measure.map (Prod.fst : Ω × (ℝ × ℝ) → Ω) P' = P := map_fst_prod_unit P
  have h_set : MeasurableSet[mΩ] {ω : Ω | f ω = g ω} := measurableSet_eq_fun hf hg
  have h_ae_map := ae_map_iff (μ := P') (p := fun ω : Ω ↦ f ω = g ω)
    measurable_fst.aemeasurable h_set
  rw [h_map] at h_ae_map
  exact h_ae_map.symm

private lemma condExp_fst_comap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ)
    {φ : Ω → ℝ} (hφ : Measurable[mΩ] φ) (hφ_bdd : ∃ C : ℝ, ∀ ω, |φ ω| ≤ C) :
    MeasureTheory.condExp (Ψ.comap Prod.fst)
      (@Measure.prod Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace P
        (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))))
      (fun p : Ω × (ℝ × ℝ) ↦ φ p.1) =ᵐ[
        @Measure.prod Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace P
          (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
            ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)))]
      fun p : Ω × (ℝ × ℝ) ↦ P[φ | Ψ] p.1 := by
  obtain ⟨C, hC⟩ := hφ_bdd
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let mΩ' : MeasurableSpace (Ω × (ℝ × ℝ)) := mΩ.prod Prod.instMeasurableSpace
  let P' : Measure[mΩ'] (Ω × (ℝ × ℝ)) :=
    @Measure.prod Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace P (μ₀₁.prod μ₀₁)
  let Ψ' : MeasurableSpace (Ω × (ℝ × ℝ)) := Ψ.comap Prod.fst
  have h_fst_mΩ : Measurable[mΩ', mΩ] (Prod.fst : Ω × (ℝ × ℝ) → Ω) :=
    @measurable_fst Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace
  have hΨ' : Ψ' ≤ mΩ' := (MeasurableSpace.comap_mono hΨ).trans h_fst_mΩ.comap_le
  have h_map : @Measure.map (Ω × (ℝ × ℝ)) Ω mΩ' mΩ Prod.fst P' = P := map_fst_prod_unit P
  have hφ'_int : Integrable (fun p : Ω × (ℝ × ℝ) ↦ φ p.1) P' :=
    Integrable.of_bound (hφ.comp h_fst_mΩ).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        exact (hC p.1).trans (le_max_left C 0))
  have h_ce_Ψ : Measurable[Ψ] (P[φ | Ψ]) := stronglyMeasurable_condExp.measurable
  have h_ce_mΩ : Measurable[mΩ] (P[φ | Ψ]) := h_ce_Ψ.mono hΨ le_rfl
  have h_ce_Ψ' : StronglyMeasurable[Ψ'] (fun p : Ω × (ℝ × ℝ) ↦ P[φ | Ψ] p.1) :=
    (h_ce_Ψ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have h_ce_mΩ' : Measurable[mΩ'] (fun p : Ω × (ℝ × ℝ) ↦ P[φ | Ψ] p.1) :=
    h_ce_mΩ.comp h_fst_mΩ
  have h_ce_int : Integrable (fun p : Ω × (ℝ × ℝ) ↦ P[φ | Ψ] p.1) P' := by
    let _ : MeasurableSpace Ω := mΩ
    have hint : Integrable (P[φ | Ψ]) P :=
      MeasureTheory.integrable_condExp (m := Ψ) (m₀ := mΩ) (μ := P) (f := φ)
    have hint' : Integrable (P[φ | Ψ]) (@Measure.map _ _ mΩ' mΩ Prod.fst P') := by
      rw [h_map]
      exact hint
    have h_ce_asm : AEStronglyMeasurable (P[φ | Ψ]) (@Measure.map _ _ mΩ' mΩ Prod.fst P') := by
      rw [h_map]
      exact h_ce_mΩ.stronglyMeasurable.aestronglyMeasurable
    exact (@integrable_map_measure (Ω × (ℝ × ℝ)) ℝ mΩ' P' _ _ Ω mΩ Prod.fst (P[φ | Ψ])
      h_ce_asm h_fst_mΩ.aemeasurable).mp hint'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hΨ' hφ'_int
    (fun B' _ _ ↦ h_ce_int.integrableOn) (fun B' hB' _ ↦ ?_)
    h_ce_Ψ'.aestronglyMeasurable).symm
  rcases hB' with ⟨B, hB, rfl⟩
  have h_set_eq : ∀ ψ : Ω → ℝ, Measurable[mΩ] ψ →
      ∫ p in Prod.fst ⁻¹' B, ψ p.1 ∂P' = ∫ ω in B, ψ ω ∂P := by
    intro ψ hψ
    let _ : MeasurableSpace Ω := mΩ
    have h_ind : ∀ p : Ω × (ℝ × ℝ),
        (Prod.fst ⁻¹' B).indicator (fun q ↦ ψ q.1) p = (B.indicator ψ) p.1 := by
      intro p
      by_cases hp : p.1 ∈ B <;> simp [hp]
    rw [← integral_indicator (h_fst_mΩ (hΨ B hB))]
    simp_rw [h_ind]
    have h_ind_asm : AEStronglyMeasurable (B.indicator ψ)
        (@Measure.map _ _ mΩ' mΩ Prod.fst P') := by
      rw [h_map]
      exact (hψ.indicator (hΨ B hB)).stronglyMeasurable.aestronglyMeasurable
    rw [← @integral_map (Ω × (ℝ × ℝ)) ℝ _ _ mΩ' P' Ω mΩ Prod.fst h_fst_mΩ.aemeasurable
      (B.indicator ψ) h_ind_asm, h_map, integral_indicator (hΨ B hB)]
  have hφ_int : Integrable φ P :=
    Integrable.of_bound hφ.aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hC ω).trans (le_max_left C 0))
  rw [h_set_eq (P[φ | Ψ]) h_ce_mΩ, h_set_eq φ hφ, setIntegral_condExp hΨ hφ_int hB]

private lemma prod_unit_indep_fst_snd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (Prod.fst : Ω × (ℝ × ℝ) → Ω) mΩ)
      (MeasurableSpace.comap (Prod.snd : Ω × (ℝ × ℝ) → ℝ × ℝ) Prod.instMeasurableSpace)
      (@Measure.prod Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace P
        (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)))) := by
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  rw [ProbabilityTheory.Indep_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨E, hE, rfl⟩
  have h_inter : (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' E) = A ×ˢ E := by
    ext ⟨ω, uv⟩
    simp [mem_prod]
  rw [h_inter, ← prod_univ, ← univ_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]

private lemma prod_unit_indep_snd_snd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun p : Ω × (ℝ × ℝ) ↦ p.2.2) inferInstance)
      (MeasurableSpace.comap (fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1))
        (mΩ.prod inferInstance))
      (@Measure.prod Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace P
        (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)))) := by
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let P' : Measure (Ω × (ℝ × ℝ)) := P.prod (μ₀₁.prod μ₀₁)
  rw [ProbabilityTheory.Indep_iff]
  rintro _ _ ⟨E, hE, rfl⟩ ⟨A, hA, rfl⟩
  have h_eval : ∀ (S : Set (Ω × (ℝ × ℝ))), MeasurableSet S →
      P' S = ∫⁻ ω : Ω, (μ₀₁.prod μ₀₁) (Prod.mk ω ⁻¹' S) ∂P :=
    fun _ hS ↦ Measure.prod_apply hS
  have h_A_map : Measurable (fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h_inter_meas : MeasurableSet ((fun p : Ω × (ℝ × ℝ) ↦ p.2.2) ⁻¹' E ∩
      (fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A) :=
    ((measurable_snd.comp measurable_snd) hE).inter (h_A_map hA)
  have h_A_meas : MeasurableSet ((fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A) := h_A_map hA
  change P' ((fun p : Ω × (ℝ × ℝ) ↦ p.2.2) ⁻¹' E ∩
      (fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A) =
    P' ((fun p : Ω × (ℝ × ℝ) ↦ p.2.2) ⁻¹' E) *
      P' ((fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A)
  rw [h_eval _ h_inter_meas, h_eval _ h_A_meas]
  have h_slice : ∀ ω : Ω,
      (μ₀₁.prod μ₀₁) (Prod.mk ω ⁻¹' ((fun p : Ω × (ℝ × ℝ) ↦ p.2.2) ⁻¹' E ∩
        (fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A)) =
      (μ₀₁.prod μ₀₁) (Prod.mk ω ⁻¹' ((fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A)) * μ₀₁ E := by
    intro ω
    have h1 : Prod.mk ω ⁻¹' ((fun p : Ω × (ℝ × ℝ) ↦ p.2.2) ⁻¹' E ∩
        (fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A) =
        (Prod.mk ω ⁻¹' A) ×ˢ E := by
      ext ⟨u, v⟩
      simp only [mem_preimage, mem_inter_iff, mem_prod]
      tauto
    have h2 : Prod.mk ω ⁻¹' ((fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A) =
        (Prod.mk ω ⁻¹' A) ×ˢ (univ : Set ℝ) := by
      ext ⟨u, v⟩
      simp [mem_prod]
    rw [h1, h2, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_comm]
  simp_rw [h_slice]
  have h_slice_meas : Measurable (fun ω : Ω ↦
      (μ₀₁.prod μ₀₁) (Prod.mk ω ⁻¹' ((fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A))) := by
    have h_eq : (fun ω : Ω ↦
        (μ₀₁.prod μ₀₁) (Prod.mk ω ⁻¹' ((fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A))) =
        fun ω : Ω ↦ ∫⁻ uv : ℝ × ℝ,
          ((fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (ω, uv) ∂(μ₀₁.prod μ₀₁) := by
      ext ω
      have hpre_meas : MeasurableSet
          (Prod.mk ω ⁻¹' ((fun p : Ω × (ℝ × ℝ) ↦ (p.1, p.2.1)) ⁻¹' A)) :=
        measurable_prodMk_left h_A_meas
      rw [← setLIntegral_one, ← lintegral_indicator hpre_meas]
      rfl
    rw [h_eq]
    exact Measurable.lintegral_prod_right' (measurable_const.indicator h_A_meas)
  rw [lintegral_mul_const _ h_slice_meas, mul_comm]
  congr 1
  have h_E_eq : (fun p : Ω × (ℝ × ℝ) ↦ p.2.2) ⁻¹' E =
      (univ : Set Ω) ×ˢ ((univ : Set ℝ) ×ˢ E) := by
    ext ⟨ω, u, v⟩
    simp [mem_prod]
  dsimp only [P']
  rw [h_E_eq, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]

/-- **Proposition 5.2 (`\label{R}`, lines 493–519)**:
For random cumulative distribution functions `F, G` and a sub-`σ`-algebra `Ψ ≤ mΩ`,
`F = 𝔼[G | Ψ]` (meaning `F` is `Ψ`-measurable and `F(y) = 𝔼[G(y) | Ψ]` a.s. for all `y : ℝ`)
if and only if `F` is `Ψ`-measurable and `𝔼[R(F, G) | Ψ] = I`. -/
theorem cdfMartingale_iff_condExp_forecastRevision {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {F G : Ω → CdfFun} (hF : Measurable[mΩ] F) (hG : Measurable[mΩ] G)
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ) :
    (Measurable[Ψ] F ∧ ∀ y : ℝ, (fun ω ↦ F ω y) =ᵐ[P] P[fun ω ↦ G ω y | Ψ]) ↔
      (Measurable[Ψ] F ∧
        IsCondExpectationRevision (fun ω ↦ forecastRevision (F ω) (G ω)) Ψ P (fun _ ↦ revId)) := by
  refine and_congr_right fun hF_Ψ ↦ ?_
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let Ω' := Ω × (ℝ × ℝ)
  let mΩ' : MeasurableSpace Ω' := mΩ.prod Prod.instMeasurableSpace
  let P' : Measure[mΩ'] Ω' :=
    @Measure.prod Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace P (μ₀₁.prod μ₀₁)
  let Ψ' : MeasurableSpace Ω' := Ψ.comap Prod.fst
  have h_fst_mΩ : Measurable[mΩ', mΩ] (Prod.fst : Ω' → Ω) :=
    @measurable_fst Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace
  have h_snd_mΩ : Measurable[mΩ', Prod.instMeasurableSpace] (Prod.snd : Ω' → ℝ × ℝ) :=
    @measurable_snd Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace
  have hΨ' : Ψ' ≤ mΩ' := (MeasurableSpace.comap_mono hΨ).trans h_fst_mΩ.comap_le
  let F' : Ω' → CdfFun := fun p ↦ F p.1
  let G' : Ω' → CdfFun := fun p ↦ G p.1
  let U : Ω' → ℝ := fun p ↦ p.2.1
  let V : Ω' → ℝ := fun p ↦ p.2.2
  let Q' : Ω' → ℝ := fun p ↦ quantileCdf (G' p) (U p)
  have hF'_Ψ' : Measurable[Ψ'] F' := hF_Ψ.comp (Measurable.of_comap_le le_rfl)
  have hF' : Measurable[mΩ'] F' := hF.comp h_fst_mΩ
  have hG' : Measurable[mΩ'] G' := hG.comp h_fst_mΩ
  have hU_meas : Measurable[mΩ'] U := measurable_fst.comp h_snd_mΩ
  have hV_meas : Measurable[mΩ'] V := measurable_snd.comp h_snd_mΩ
  have hU_law : ProbabilityTheory.HasLaw U μ₀₁ P' := by
    refine ⟨hU_meas.aemeasurable, ?_⟩
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (mα := mΩ') hU_meas hA]
    have hpre : U ⁻¹' A = (univ : Set Ω) ×ˢ (A ×ˢ (univ : Set ℝ)) := by
      ext ⟨ω, u, v⟩; exact ⟨fun h ↦ ⟨trivial, h, trivial⟩, fun h ↦ h.2.1⟩
    dsimp only [P']
    rw [hpre, @Measure.prod_prod Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace P (μ₀₁.prod μ₀₁),
      Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  have hV_law : ProbabilityTheory.HasLaw V μ₀₁ P' := by
    refine ⟨hV_meas.aemeasurable, ?_⟩
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (mα := mΩ') hV_meas hA]
    have hpre : V ⁻¹' A = (univ : Set Ω) ×ˢ ((univ : Set ℝ) ×ˢ A) := by
      ext ⟨ω, u, v⟩; exact ⟨fun h ↦ ⟨trivial, trivial, h⟩, fun h ↦ h.2.2⟩
    dsimp only [P']
    rw [hpre, @Measure.prod_prod Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace P (μ₀₁.prod μ₀₁),
      Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
  have hU_indep : ProbabilityTheory.Indep
      (MeasurableSpace.comap U inferInstance) (Ψ' ⊔ MeasurableSpace.comap G' inferInstance) P' := by
    refine indep_mono (prod_unit_indep_fst_snd P).symm ?_ ?_
    · exact (measurable_fst.comp
        (Measurable.of_comap_le (le_rfl : MeasurableSpace.comap (Prod.snd : Ω' → ℝ × ℝ)
          Prod.instMeasurableSpace ≤ _))).comap_le
    · refine sup_le (MeasurableSpace.comap_mono hΨ) ?_
      exact (hG.comp (@Measurable.of_comap_le Ω' Ω _ mΩ Prod.fst le_rfl)).comap_le
  let Q₀' : Ω' → ℝ := fun p ↦ quantileCdf (G' p) (clampIoo (U p)).1
  have hQ₀'_meas : Measurable[mΩ'] Q₀' :=
    measurable_quantileCdf.comp (hG'.prodMk (measurable_clampIoo.comp hU_meas))
  have hQ'_ae : Q₀' =ᵐ[P'] Q' := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU_meas hU_law] with p hp
    change quantileCdf (G' p) (clampIoo (U p)).1 = quantileCdf (G' p) (U p)
    rw [clampIoo_val_of_mem hp]
  have h_condLaw_Q' : condLaw Q₀' Ψ' P' = condLaw Q' Ψ' P' := by
    ext p
    rw [toMeasure_condLaw, toMeasure_condLaw,
      ProbabilityTheory.condDistrib_congr_left hQ'_ae]
  have hV_indep : ProbabilityTheory.Indep
      (MeasurableSpace.comap V inferInstance)
      (Ψ' ⊔ MeasurableSpace.comap Q₀' inferInstance) P' := by
    refine indep_mono (prod_unit_indep_snd_snd P) le_rfl (sup_le ?_ ?_)
    · have h_fst_pair :
          Measurable[MeasurableSpace.comap (fun p : Ω' ↦ (p.1, p.2.1)) (mΩ.prod inferInstance), mΩ]
            (Prod.fst : Ω' → Ω) :=
        (@measurable_fst Ω ℝ mΩ inferInstance).comp
          (@Measurable.of_comap_le Ω' (Ω × ℝ) _ (mΩ.prod inferInstance)
            (fun p : Ω' ↦ (p.1, p.2.1)) le_rfl)
      exact (MeasurableSpace.comap_mono hΨ).trans h_fst_pair.comap_le
    · have hm :
          Measurable[MeasurableSpace.comap (fun p : Ω' ↦ (p.1, p.2.1)) (mΩ.prod inferInstance)]
            (fun p : Ω' ↦ quantileCdf (G p.1) (clampIoo p.2.1).1) := by
        let q_pair : Ω × ℝ → ℝ := fun x ↦ quantileCdf (G x.1) (clampIoo x.2).1
        have hqp : Measurable[mΩ.prod inferInstance] q_pair :=
          measurable_quantileCdf.comp
            ((hG.comp (@measurable_fst Ω ℝ mΩ inferInstance)).prodMk
              (measurable_clampIoo.comp (@measurable_snd Ω ℝ mΩ inferInstance)))
        exact hqp.comp
          (@Measurable.of_comap_le Ω' (Ω × ℝ) _ (mΩ.prod inferInstance)
            (fun p : Ω' ↦ (p.1, p.2.1)) le_rfl)
      exact hm.comap_le
  have h_step_eq509 := condCdf_quantile_eq_condExpCdf hG' hΨ' hU_meas hU_law hU_indep
  let Gbar' : Ω' → CdfFun :=
    fun p ↦ phiCdf (condExpProbMeasure (fun p' ↦ phiCdf.symm (G' p')) Ψ' P' p)
  have hG'_pm : Measurable[mΩ'] (fun p' ↦ phiCdf.symm (G' p')) :=
    phiCdf.symm.measurable.comp hG'
  have h_mart_iff_ideal :
      (∀ y : ℝ, (fun ω ↦ F ω y) =ᵐ[P] P[fun ω ↦ G ω y | Ψ]) ↔
        IsCondCdfVersion Q₀' Ψ' P' F' := by
    have h_lift :
        (∀ y : ℝ, (fun ω ↦ F ω y) =ᵐ[P] P[fun ω ↦ G ω y | Ψ]) ↔
          ∀ y : ℝ, (fun p ↦ F' p y) =ᵐ[P'] P'[fun p ↦ G' p y | Ψ'] := by
      refine forall_congr' fun y ↦ ?_
      have hFy_meas : Measurable[mΩ] (fun ω ↦ F ω y) := (measurable_eval_cdfFun y).comp hF
      have hGy_meas : Measurable[mΩ] (fun ω ↦ G ω y) := (measurable_eval_cdfFun y).comp hG
      have hGy_bdd : ∃ C : ℝ, ∀ ω, |G ω y| ≤ C := ⟨1, fun ω ↦ by
        rw [abs_of_nonneg ((G ω).nonneg y)]; exact (G ω).le_one y⟩
      have h_ce_lift := condExp_fst_comap (P := P) hΨ hGy_meas hGy_bdd
      have h_ce_meas : Measurable[mΩ] (P[fun ω ↦ G ω y | Ψ]) :=
        stronglyMeasurable_condExp.measurable.mono hΨ le_rfl
      rw [← ae_eq_fst_iff (P := P) hFy_meas h_ce_meas]
      constructor
      · intro h
        exact h.trans h_ce_lift.symm
      · intro h
        exact h.trans h_ce_lift
    rw [h_lift, isCondCdfVersion_iff]
    refine ⟨fun hall ↦ ⟨hF'_Ψ', fun y ↦ ?_⟩, fun ⟨_, hall⟩ y ↦ ?_⟩
    · have h_nu := condExpProbMeasure_apply_ae_eq_condExp P' hΨ' hG'_pm (measurableSet_Iic (a := y))
      have h_symm_eq :
          (fun p ↦ (phiCdf.symm (G' p) : Measure ℝ).real (Iic y)) =
          fun p ↦ G' p y := by
        ext p; exact phiCdf_symm_measure_Iic (G' p) y
      rw [h_symm_eq] at h_nu
      have h_509 := (isCondCdfVersion_iff.mp h_step_eq509).2 y
      filter_upwards [hall y, h_nu, h_509] with p h1 h2 h3
      have h_gbar : Gbar' p y =
          (condExpProbMeasure (fun p' ↦ phiCdf.symm (G' p')) Ψ' P' p : Measure ℝ).real
            (Iic y) := by
        rw [phiCdf_apply_eq_real]
      rw [h1, ← h2, ← h_gbar, h3, condCdf_apply Q', condCdf_apply Q₀', h_condLaw_Q']
    · have h_nu := condExpProbMeasure_apply_ae_eq_condExp P' hΨ' hG'_pm (measurableSet_Iic (a := y))
      have h_symm_eq :
          (fun p ↦ (phiCdf.symm (G' p) : Measure ℝ).real (Iic y)) =
          fun p ↦ G' p y := by
        ext p; exact phiCdf_symm_measure_Iic (G' p) y
      rw [h_symm_eq] at h_nu
      have h_509 := (isCondCdfVersion_iff.mp h_step_eq509).2 y
      filter_upwards [hall y, h_nu, h_509] with p h1 h2 h3
      have h_gbar : Gbar' p y =
          (condExpProbMeasure (fun p' ↦ phiCdf.symm (G' p')) Ψ' P' p : Measure ℝ).real
            (Iic y) := by
        rw [phiCdf_apply_eq_real]
      rw [h1, condCdf_apply Q₀', h_condLaw_Q', ← condCdf_apply Q', ← h3, h_gbar, h2]
  rw [h_mart_iff_ideal,
    ideallyCalibrated_pit_iff hΨ' hQ₀'_meas hV_meas hV_law hV_indep,
    and_iff_right hF'_Ψ']
  let Z' : Ω' → ℝ := fun p ↦ pitZ (F' p) (Q₀' p) (V p)
  have hZ'_meas : Measurable[mΩ'] Z' :=
    measurable_pitZ.comp ((hF'.prodMk hQ₀'_meas).prodMk hV_meas)
  rw [hasLaw_uniform_and_indep_iff_condExp_Iic hΨ' hZ'_meas]
  let Ψ₁' : MeasurableSpace Ω' := Ψ' ⊔ MeasurableSpace.comap G' inferInstance
  have hΨ₁' : Ψ₁' ≤ mΩ' := sup_le hΨ' hG'.comap_le
  have hFG'_Ψ₁' : Measurable[Ψ₁'] (fun p : Ω' ↦ (F' p, G' p)) :=
    (hF'_Ψ'.mono le_sup_left le_rfl).prodMk (Measurable.of_comap_le le_sup_right)
  have hUV_meas : Measurable[mΩ'] (fun p : Ω' ↦ p.2) := h_snd_mΩ
  have hUV_law : ProbabilityTheory.HasLaw (fun p : Ω' ↦ p.2) (μ₀₁.prod μ₀₁) P' := by
    refine ⟨hUV_meas.aemeasurable, ?_⟩
    refine (Measure.prod_eq fun A E hA hE ↦ ?_).symm
    rw [Measure.map_apply (mα := mΩ') hUV_meas (hA.prod hE)]
    have hpre : (fun p : Ω' ↦ p.2) ⁻¹' (A ×ˢ E) = (univ : Set Ω) ×ˢ (A ×ˢ E) := by
      ext ⟨ω, u, v⟩; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
    dsimp only [P']
    rw [hpre, @Measure.prod_prod Ω (ℝ × ℝ) mΩ Prod.instMeasurableSpace P (μ₀₁.prod μ₀₁),
      Measure.prod_prod, measure_univ, one_mul]
  have hUV_indep : ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun p : Ω' ↦ p.2) inferInstance) Ψ₁' P' :=
    indep_mono (prod_unit_indep_fst_snd P).symm le_rfl
      (sup_le (MeasurableSpace.comap_mono hΨ)
        ((hG.comp (@Measurable.of_comap_le Ω' Ω _ mΩ Prod.fst le_rfl)).comap_le))
  have h_ce_rev_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      P'[(Z' ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) | Ψ'] =ᵐ[P']
        P'[fun p ↦ forecastRevision (F' p) (G' p) t | Ψ'] := by
    intro t ht
    let S3 : Set ((CdfFun × ℝ) × ℝ) := {r : (CdfFun × ℝ) × ℝ | pitZ r.1.1 r.1.2 r.2 ≤ t}
    have hS3 : MeasurableSet S3 := measurable_pitZ measurableSet_Iic
    let f_prod : (CdfFun × CdfFun) × (ℝ × ℝ) → ℝ := fun q ↦
      S3.indicator (fun _ ↦ (1 : ℝ))
        ((q.1.1, quantileCdf q.1.2 (clampIoo q.2.1).1), q.2.2)
    have hf_prod : Measurable f_prod :=
      (measurable_const.indicator hS3).comp
        (((measurable_fst.comp measurable_fst).prodMk
          (measurable_quantileCdf.comp ((measurable_snd.comp measurable_fst).prodMk
            (measurable_clampIoo.comp (measurable_fst.comp measurable_snd))))).prodMk
          (measurable_snd.comp measurable_snd))
    have hf_prod_bdd : ∃ C : ℝ, ∀ q : (CdfFun × CdfFun) × (ℝ × ℝ), |f_prod q| ≤ C :=
      ⟨1, fun q ↦ abs_indicator_one_le_one S3 _⟩
    have h_cond := condExp_comp_of_indep hΨ₁' hFG'_Ψ₁' hUV_meas hUV_indep hf_prod hf_prod_bdd
    have hf_comp : (fun p : Ω' ↦ f_prod ((F' p, G' p), p.2)) =
        (Z' ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) := by
      ext p
      by_cases hp : Z' p ≤ t
      · exact (Set.indicator_of_mem (s := S3) hp (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_mem (s := Z' ⁻¹' Iic t) hp (fun _ ↦ (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem (s := S3) hp (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_notMem (s := Z' ⁻¹' Iic t) hp (fun _ ↦ (1 : ℝ))).symm
    rw [hf_comp, hUV_law.map_eq] at h_cond
    have h_int_rev : ∀ p : Ω',
        (∫ uv : ℝ × ℝ, f_prod ((F' p, G' p), uv) ∂(μ₀₁.prod μ₀₁)) =
          forecastRevision (F' p) (G' p) t := by
      intro p
      rw [forecastRevision_eq_integral_prod_uniform (F' p) (G' p) ht]
      congr 1
    have h_step : P'[(Z' ⁻¹' Iic t).indicator (fun _ ↦ (1 : ℝ)) | Ψ₁'] =ᵐ[P']
        fun p ↦ forecastRevision (F' p) (G' p) t := by
      filter_upwards [h_cond] with p hp
      rw [hp, h_int_rev p]
    exact (condExp_condExp_of_le (le_sup_left : Ψ' ≤ Ψ₁') hΨ₁').symm.trans
      (condExp_congr_ae h_step)
  rw [isCondExpectationRevision_def]
  have h_id_meas : Measurable[Ψ] (fun _ : Ω ↦ revId) := measurable_const
  rw [and_iff_right h_id_meas]
  refine forall₂_congr fun t ht ↦ ?_
  have h_rev_meas : Measurable[mΩ] (fun ω ↦ forecastRevision (F ω) (G ω) t) :=
    (measurable_eval_revisionFun ht).comp (measurable_forecastRevision.comp (hF.prodMk hG))
  have h_rev_bdd : ∃ C : ℝ, ∀ ω, |forecastRevision (F ω) (G ω) t| ≤ C := by
    refine ⟨1, fun ω ↦ ?_⟩
    have hmem : forecastRevision (F ω) (G ω) t ∈ Icc (0 : ℝ) 1 :=
      (forecastRevision (F ω) (G ω)).mapsTo_Ioo ht
    rw [abs_of_nonneg hmem.1]
    exact hmem.2
  have h_ce_rev_lift :
      P'[fun p ↦ forecastRevision (F' p) (G' p) t | Ψ'] =ᵐ[P']
        fun p ↦ P[fun ω ↦ forecastRevision (F ω) (G ω) t | Ψ] p.1 :=
    condExp_fst_comap (P := P) hΨ h_rev_meas h_rev_bdd
  have h_ce_rev_meas : Measurable[mΩ] (P[fun ω ↦ forecastRevision (F ω) (G ω) t | Ψ]) :=
    stronglyMeasurable_condExp.measurable.mono hΨ le_rfl
  rw [← ae_eq_fst_iff (P := P) measurable_const h_ce_rev_meas]
  constructor
  · intro h_z
    have h1 := (h_ce_rev_eq t ht).symm.trans h_z
    change (fun p : Ω' ↦ revId t) =ᵐ[P']
      fun p : Ω' ↦ P[fun ω ↦ forecastRevision (F ω) (G ω) t | Ψ] p.1
    filter_upwards [h1, h_ce_rev_lift] with p hp1 hp2
    rw [revId_apply_of_mem_Ioo ht, ← hp2, hp1]
  · intro h_r
    have h_r' : (fun p : Ω' ↦ revId t) =ᵐ[P']
        fun p : Ω' ↦ P[fun ω ↦ forecastRevision (F ω) (G ω) t | Ψ] p.1 := h_r
    have h1 : P'[fun p ↦ forecastRevision (F' p) (G' p) t | Ψ'] =ᵐ[P'] fun _ ↦ t := by
      filter_upwards [h_r', h_ce_rev_lift] with p hp1 hp2
      have h_id : revId t = t := revId_apply_of_mem_Ioo ht
      rw [h_id] at hp1
      exact hp2.trans hp1.symm
    exact (h_ce_rev_eq t ht).trans h1

end RevisionMartingale

/-! ### Section 4: Auto-Calibration via Forecast Revisions (Proposition 5.3) -/

section AutoCalibratedRevisions

private lemma comap_phiCdf_symm {Ω : Type*} (F : Ω → CdfFun) :
    MeasurableSpace.comap (fun ω ↦ phiCdf.symm (F ω)) inferInstance =
      MeasurableSpace.comap F inferInstance := by
  refine le_antisymm ?_ ?_
  · exact (phiCdf.symm.measurable.comp (Measurable.of_comap_le le_rfl)).comap_le
  · have h_eq : F = fun ω ↦ phiCdf (phiCdf.symm (F ω)) := funext fun ω ↦ by simp
    conv_lhs => rw [h_eq]
    exact (phiCdf.measurable.comp (Measurable.of_comap_le le_rfl)).comap_le

private lemma prefixSigma_phiCdf_symm {Ω : Type*} {n : ℕ} (F : Fin n → Ω → CdfFun) (i : Fin n) :
    prefixSigma (fun j ω ↦ phiCdf.symm (F j ω)) i = prefixSigma F i := by
  unfold prefixSigma
  simp_rw [comap_phiCdf_symm]

private lemma isCondExpectationProbMeasure_phiCdf_symm_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {G₁ G₂ : Ω → CdfFun} (hG₂ : Measurable[mΩ] G₂)
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ) :
    IsCondExpectationProbMeasure (fun ω ↦ phiCdf.symm (G₂ ω)) Ψ P
      (fun ω ↦ phiCdf.symm (G₁ ω)) ↔
    Measurable[Ψ] G₁ ∧ ∀ y : ℝ, (fun ω ↦ G₁ ω y) =ᵐ[P] P[fun ω ↦ G₂ ω y | Ψ] := by
  constructor
  · intro h1
    rcases (isCondExpectationProbMeasure_iff _ _ _ _).mp h1 with ⟨h1_meas, h1_apply⟩
    refine ⟨?_, fun y ↦ ?_⟩
    · have h_eq : G₁ = fun ω ↦ phiCdf (phiCdf.symm (G₁ ω)) := funext fun ω ↦ by simp
      rw [h_eq]
      exact phiCdf.measurable.comp h1_meas
    · filter_upwards [h1_apply (Iic y) (measurableSet_Iic (a := y))] with ω hω
      rw [← phiCdf_symm_measure_Iic (G₁ ω) y]
      have h_rhs : P[fun ω' ↦ G₂ ω' y | Ψ] =
          P[fun ω' ↦ (phiCdf.symm (G₂ ω') : Measure ℝ).real (Iic y) | Ψ] := by
        congr 1
        ext ω'
        exact (phiCdf_symm_measure_Iic (G₂ ω') y).symm
      rw [h_rhs]
      exact hω
  · rintro ⟨hG₁_Ψ, hy_all⟩
    have hG₂_meas : Measurable[mΩ] (fun ω ↦ phiCdf.symm (G₂ ω)) :=
      phiCdf.symm.measurable.comp hG₂
    rw [isCondExpectationProbMeasure_iff_ae_eq hΨ hG₂_meas]
    refine ⟨phiCdf.symm.measurable.comp hG₁_Ψ, ?_⟩
    have h_rat : ∀ q : ℚ,
        (fun ω ↦ G₁ ω (q : ℝ)) =ᵐ[P]
          fun ω ↦ phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω) (q : ℝ) := by
      intro q
      have h_nu := condExpProbMeasure_apply_ae_eq_condExp P hΨ
        hG₂_meas (measurableSet_Iic (a := (q : ℝ)))
      have h_symm : (fun ω ↦ (phiCdf.symm (G₂ ω) : Measure ℝ).real (Iic (q : ℝ))) =
          fun ω ↦ G₂ ω (q : ℝ) := by
        ext ω; exact phiCdf_symm_measure_Iic (G₂ ω) (q : ℝ)
      rw [h_symm] at h_nu
      filter_upwards [hy_all (q : ℝ), h_nu] with ω h1 h2
      have h_rhs : phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω) (q : ℝ) =
          (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω : Measure ℝ).real
            (Iic (q : ℝ)) := by
        rw [phiCdf_apply_eq_real]
      rw [h_rhs, h2, h1]
    have h_all_rat : ∀ᵐ ω ∂P, ∀ q : ℚ,
        G₁ ω (q : ℝ) =
          phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω) (q : ℝ) :=
      ae_all_iff.mpr h_rat
    filter_upwards [h_all_rat] with ω hω
    have h_cdf_eq : G₁ ω = phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω) := by
      refine CdfFun.ext fun y ↦ ?_
      have hq_ex : ∀ k : ℕ, ∃ q : ℚ, y < (q : ℝ) ∧ (q : ℝ) < y + 1 / ((k : ℝ) + 1) :=
        fun k ↦ exists_rat_btwn (lt_add_of_pos_right y (by positivity))
      let q : ℕ → ℚ := fun k ↦ (hq_ex k).choose
      have hq_gt : ∀ k : ℕ, y < (q k : ℝ) := fun k ↦ (hq_ex k).choose_spec.1
      have hq_lt : ∀ k : ℕ, (q k : ℝ) < y + 1 / ((k : ℝ) + 1) := fun k ↦ (hq_ex k).choose_spec.2
      have h_tendsto : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 y) := by
        have h_hi : Tendsto (fun k : ℕ ↦ y + 1 / ((k : ℝ) + 1)) atTop (𝓝 (y + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h_hi
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_hi
          (fun k ↦ (hq_gt k).le) (fun k ↦ (hq_lt k).le)
      have h_within : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝[≥] y) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_tendsto
          (Eventually.of_forall fun k ↦ (hq_gt k).le)
      have h1 : Tendsto (fun k : ℕ ↦ G₁ ω (q k)) atTop (𝓝 (G₁ ω y)) :=
        (G₁ ω).rightContinuous y |>.tendsto.comp h_within
      have h2 : Tendsto
          (fun k : ℕ ↦ phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω) (q k))
          atTop (𝓝 (phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω) y)) :=
        (phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω)).rightContinuous y
          |>.tendsto.comp h_within
      have h_seq : (fun k : ℕ ↦ G₁ ω (q k)) =
          fun k : ℕ ↦ phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω) (q k) :=
        funext fun k ↦ hω (q k)
      rw [h_seq] at h1
      exact tendsto_nhds_unique h1 h2
    calc phiCdf.symm (G₁ ω)
      _ = phiCdf.symm (phiCdf (condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω)) := by
          rw [h_cdf_eq]
      _ = condExpProbMeasure (fun ω' ↦ phiCdf.symm (G₂ ω')) Ψ P ω :=
          phiCdf.symm_apply_apply _

/-- **Proposition 5.3 (`\label{auto-calibrated_revisions}`, lines 522–552)**:
A fixed-event forecast sequence `(F_0, ..., F_n)` is auto-calibrated for `Y` if and only if
`𝔼[R(F_i, F_{i+1}) | F_0, ..., F_i] = I` for every `i ∈ {0, ..., n - 1}` and
`𝔼[R(F_n, φ(δ_Y)) | F_0, ..., F_n] = I`. -/
theorem fixedAutoCalibrated_iff_condExp_revisions {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y)
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i)) :
    IsFixedAutoCalibrated Y P (fun i ω ↦ phiCdf.symm (F i ω)) ↔
      (∀ j : Fin n,
        IsCondExpectationRevision
          (fun ω ↦ forecastRevision (F j.castSucc ω) (F j.succ ω))
          (prefixSigma F j.castSucc) P (fun _ ↦ revId)) ∧
      IsCondExpectationRevision
        (fun ω ↦ forecastRevision (F (Fin.last n) ω) (phiCdf (diracProbMeasure (Y ω))))
        (prefixSigma F (Fin.last n)) P (fun _ ↦ revId) := by
  let μ : Fin (n + 1) → Ω → ProbabilityMeasure ℝ := fun i ω ↦ phiCdf.symm (F i ω)
  have hμ : ∀ i : Fin (n + 1), Measurable[mΩ] (μ i) :=
    fun i ↦ phiCdf.symm.measurable.comp (hF i)
  have h_tfae := fixedAutoCalibrated_tfae (P := P) hY hμ
  have h_equiv := h_tfae.out 2 4
  rw [h_equiv]
  let F_aug : Fin (n + 2) → Ω → CdfFun :=
    Fin.snoc (α := fun _ ↦ Ω → CdfFun) F (fun ω ↦ phiCdf (diracProbMeasure (Y ω)))
  have hF_aug : ∀ k : Fin (n + 2), Measurable[mΩ] (F_aug k) := by
    refine Fin.lastCases ?_ ?_
    · dsimp only [F_aug]
      rw [Fin.snoc_last]
      exact phiCdf.measurable.comp (measurable_diracProbMeasure.comp hY)
    · intro i
      dsimp only [F_aug]
      rw [Fin.snoc_castSucc]
      exact hF i
  have h_snoc_eq :
      Fin.snoc (α := fun _ ↦ Ω → ProbabilityMeasure ℝ) μ (fun ω ↦ diracProbMeasure (Y ω)) =
      fun k ω ↦ phiCdf.symm (F_aug k ω) := by
    ext k ω
    refine Fin.lastCases ?_ ?_ k
    · simp [F_aug]
    · intro i
      simp [F_aug, μ]
  rw [h_snoc_eq, isMeasureMartingale_iff]
  have hμ_aug : ∀ k : Fin (n + 2), Measurable[mΩ] (fun ω ↦ phiCdf.symm (F_aug k ω)) :=
    fun k ↦ phiCdf.symm.measurable.comp (hF_aug k)
  rw [and_iff_right hμ_aug]
  have h_step_iff : ∀ (k : Fin (n + 2)) (hk : k.1 + 1 < n + 2),
      IsCondExpectationProbMeasure (fun ω ↦ phiCdf.symm (F_aug ⟨k.1 + 1, hk⟩ ω))
        (prefixSigma (fun j ω ↦ phiCdf.symm (F_aug j ω)) k) P
        (fun ω ↦ phiCdf.symm (F_aug k ω)) ↔
      IsCondExpectationRevision
        (fun ω ↦ forecastRevision (F_aug k ω) (F_aug ⟨k.1 + 1, hk⟩ ω))
        (prefixSigma F_aug k) P (fun _ ↦ revId) := by
    intro k hk
    rw [prefixSigma_phiCdf_symm]
    have hΨ_k : prefixSigma F_aug k ≤ mΩ := prefixSigma_le hF_aug k
    rw [isCondExpectationProbMeasure_phiCdf_symm_iff (hF_aug ⟨k.1 + 1, hk⟩) hΨ_k,
      cdfMartingale_iff_condExp_forecastRevision (hF_aug k) (hF_aug ⟨k.1 + 1, hk⟩) hΨ_k,
      and_iff_right (measurable_at_prefixSigma F_aug le_rfl)]
  simp_rw [h_step_iff]
  constructor
  · intro hall
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj : j.castSucc.castSucc.1 + 1 < n + 2 := by
        simp only [Fin.val_castSucc]; omega
      have h_step := hall j.castSucc.castSucc hj
      have h_next : (⟨j.castSucc.castSucc.1 + 1, hj⟩ : Fin (n + 2)) = j.succ.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ])
      dsimp only [F_aug] at h_step
      rw [prefixSigma_snoc_castSucc, Fin.snoc_castSucc, h_next, Fin.snoc_castSucc] at h_step
      exact h_step
    · have hlast : (Fin.last n).castSucc.1 + 1 < n + 2 := by
        simp only [Fin.val_castSucc, Fin.val_last]; omega
      have h_step := hall (Fin.last n).castSucc hlast
      have h_next : (⟨(Fin.last n).castSucc.1 + 1, hlast⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last])
      dsimp only [F_aug] at h_step
      rw [prefixSigma_snoc_castSucc, Fin.snoc_castSucc, h_next, Fin.snoc_last] at h_step
      exact h_step
  · rintro ⟨h_mid, h_last⟩ ⟨kval, hkval⟩ hk
    have hk_lt : kval < n + 1 := Nat.lt_of_succ_lt_succ hk
    let i : Fin (n + 1) := ⟨kval, hk_lt⟩
    change IsCondExpectationRevision
      (fun ω ↦ forecastRevision (F_aug i.castSucc ω) (F_aug ⟨i.castSucc.1 + 1, hk⟩ ω))
      (prefixSigma F_aug i.castSucc) P (fun _ ↦ revId)
    dsimp only [F_aug]
    rw [prefixSigma_snoc_castSucc, Fin.snoc_castSucc]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk_lt) with hi | hi_eq
    · let j : Fin n := ⟨i.1, Nat.lt_of_succ_lt_succ hi⟩
      have hi_cast : i = j.castSucc := Fin.ext rfl
      have h_next : (⟨i.castSucc.1 + 1, hk⟩ : Fin (n + 2)) = j.succ.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ, i, j])
      rw [h_next, Fin.snoc_castSucc, hi_cast]
      exact h_mid j
    · have hi_last : i = Fin.last n := Fin.ext (Nat.succ.inj hi_eq)
      have h_next : (⟨i.castSucc.1 + 1, hk⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last, i]; exact hi_eq)
      rw [h_next, Fin.snoc_last, hi_last]
      exact h_last

end AutoCalibratedRevisions

end Papers.arxiv_2606_31621

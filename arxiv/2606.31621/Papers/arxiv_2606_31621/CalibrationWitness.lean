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
public import «Papers».arxiv_2606_31621.RevisionCore
public import «Papers».arxiv_2606_31621.FixedEvent
public import «Papers».arxiv_2606_31621.RollingEvent
public import «Papers».arxiv_2606_31621.SyntheticObservations
public import «Papers».arxiv_2606_31621.Revisions
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Non-Degenerate Positive Calibration & Martingale Witnesses

This module constructs an explicit non-degenerate (`n = 2`) joint Gaussian/uniform probability
space witnessing all positive calibration and martingale predicates across Sections 2–5
(`IsIdeallyCalibratedSeq`, `IsFixedAutoCalibrated`, `IsMeasureMartingale`, `IsCdfMartingale`,
`IsCondExpectationProbMeasure`, `IsRollingAutoCalibrated`, `IsRollingAutoCalibratedCdf`,
`IsProductCondLaw`, and `IsCondExpectationRevision`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

private noncomputable def calWitnessCoordMeasure (i : ℕ) : Measure ℝ :=
  if i < 2 then gaussianReal 0 1 else (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)

private instance instIsProbCalWitnessCoord (i : ℕ) :
    IsProbabilityMeasure (calWitnessCoordMeasure i) := by
  dsimp only [calWitnessCoordMeasure]
  split_ifs
  · infer_instance
  · exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩

/-- Joint non-degenerate (`n = 2`) witness establishing satisfiability of all positive
calibration, martingale, product-disintegration, and expected-revision predicates in Sections 2–5
with a non-degenerate `N(0, 2)` target observation `Y`. -/
theorem positive_calibration_exists_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure[mΩ] Ω),
      IsProbabilityMeasure P ∧
      ∃ (Y : Ω → ℝ) (Ψ : Fin 2 → MeasurableSpace Ω)
        (μ : Fin 2 → Ω → ProbabilityMeasure ℝ)
        (F : Fin 2 → Ω → CdfFun)
        (Yroll : Fin 2 → Ω → ℝ)
        (μroll : Fin 2 → Ω → ProbabilityMeasure ℝ)
        (Froll : Fin 2 → Ω → CdfFun)
        (U : Fin 2 → Ω → ℝ),
        (∃ ω₁ ω₂ : Ω, Y ω₁ ≠ Y ω₂) ∧
        Measurable[mΩ] Y ∧
        (∀ i : Fin 2, Measurable[mΩ] (μ i)) ∧
        (∀ i : Fin 2, Measurable[mΩ] (F i)) ∧
        (∀ i : Fin 2, Measurable[mΩ] (Yroll i)) ∧
        (∀ i : Fin 2, Measurable[mΩ] (μroll i)) ∧
        (∀ i : Fin 2, Measurable[mΩ] (Froll i)) ∧
        (∀ j : Fin 2, HasLaw (U j) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P) ∧
        (∀ [IsProbabilityMeasure P],
          IsIdeallyCalibratedSeq Y Ψ P μ ∧
          IsFixedAutoCalibrated Y P μ ∧
          IsRollingAutoCalibrated Yroll P μroll ∧
          IsRollingAutoCalibratedCdf Yroll P Froll ∧
          IsCondExpectationRevision
            (fun ω ↦ forecastRevision (F 0 ω) (F 1 ω)) (prefixSigma F 0) P (fun _ ↦ revId)) ∧
        IsMeasureMartingale P μ ∧
        IsCdfMartingale P F ∧
        IsCondExpectationProbMeasure (μ 1) (prefixSigma μ 0) P (μ 0) ∧
        IsProductCondLaw (fun j ω ↦ quantileCdf (F j ω) (U j ω))
          (tupleSigma F ⊔ tupleSigma (fun _ : Fin 2 ↦ Y)) P μ := by
  let Ω := ℕ → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure[mΩ] Ω := Measure.infinitePi calWitnessCoordMeasure
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let A₀ : Ω → ℝ := fun ω ↦ ω 0
  let A₁ : Ω → ℝ := fun ω ↦ ω 1
  let Y : Ω → ℝ := fun ω ↦ A₀ ω + A₁ ω
  let U : Fin 2 → Ω → ℝ := fun j ω ↦ ω (j.1 + 2)
  have hA₀ : Measurable[mΩ] A₀ := measurable_pi_apply 0
  have hA₁ : Measurable[mΩ] A₁ := measurable_pi_apply 1
  have hY : Measurable[mΩ] Y := hA₀.add hA₁
  have hU_meas : ∀ j : Fin 2, Measurable[mΩ] (U j) := fun j ↦ measurable_pi_apply (j.1 + 2)
  have h_all : iIndepFun (fun (r : ℕ) (ω : Ω) ↦ ω r) P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := calWitnessCoordMeasure)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hU_law : ∀ j : Fin 2, HasLaw (U j) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P :=
    fun j ↦ by
      refine ⟨(hU_meas j).aemeasurable, ?_⟩
      have hmap := Measure.infinitePi_map_eval calWitnessCoordMeasure (j.1 + 2)
      have hnot : ¬ (j.1 + 2 < 2) := by omega
      change Measure.map (U j) P = _
      rwa [show calWitnessCoordMeasure (j.1 + 2) =
          (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) from by
        simp [calWitnessCoordMeasure, hnot]] at hmap
  have hU_ind : iIndepFun U P :=
    h_all.precomp (fun a b h ↦ Fin.ext (by simpa using h))
  let Ψ : Fin 2 → MeasurableSpace Ω := ![⊥, MeasurableSpace.comap A₀ inferInstance]
  have hΨ_mono : Monotone Ψ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact bot_le
    · exact absurd hij (by decide)
    · exact le_rfl
  have hΨ_le : ∀ i : Fin 2, Ψ i ≤ mΩ := fun i ↦ by
    fin_cases i
    · exact bot_le
    · exact hA₀.comap_le
  let μ : Fin 2 → Ω → ProbabilityMeasure ℝ := fun i ↦ condLaw Y (Ψ i) P
  let F : Fin 2 → Ω → CdfFun := fun i ω ↦ phiCdf (μ i ω)
  have hμ_meas : ∀ i : Fin 2, Measurable[mΩ] (μ i) := fun i ↦
    (measurable_condLaw Y (Ψ i) P).mono (hΨ_le i) le_rfl
  have hF_meas : ∀ i : Fin 2, Measurable[mΩ] (F i) := fun i ↦
    phiCdf.measurable.comp (hμ_meas i)
  have h_ideal : IsIdeallyCalibratedSeq Y Ψ P μ :=
    (isIdeallyCalibratedSeq_iff Y Ψ P μ).mpr
      ⟨hΨ_mono, fun i ↦ ⟨hΨ_le i, (isIdeallyCalibrated_iff Y (Ψ i) P (μ i)).mpr
        (isCondLawVersion_condLaw Y (Ψ i) P)⟩⟩
  have h_ex : ∃ Ψ : Fin 2 → MeasurableSpace Ω, IsIdeallyCalibratedSeq Y Ψ P μ := ⟨Ψ, h_ideal⟩
  have h_tfae := fixedAutoCalibrated_tfae (P := P) hY hμ_meas
  have h_auto : IsFixedAutoCalibrated Y P μ := (h_tfae.out 1 2).mp h_ex
  have h_mart_all : IsMeasureMartingale P μ ∧ ∀ (hn : 0 < 2),
      IsCondLawVersion Y (prefixSigma μ ⟨2 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) P
        (μ ⟨2 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :=
    (h_tfae.out 1 3).mp h_ex
  have h_mart : IsMeasureMartingale P μ := h_mart_all.1
  have h_ce01 : IsCondExpectationProbMeasure (μ 1) (prefixSigma μ 0) P (μ 0) :=
    ((isMeasureMartingale_iff P μ).mp h_mart).2 0 (by decide : (0 : Fin 2).1 + 1 < 2)
  have h_pref_F_eq : ∀ i : Fin 2, prefixSigma F i = prefixSigma μ i := fun i ↦ by
    refine le_antisymm (iSup₂_le fun j hji ↦ ?_) (iSup₂_le fun j hji ↦ ?_)
    · have hj : Measurable[prefixSigma μ i] (F j) :=
        phiCdf.measurable.comp (measurable_at_prefixSigma μ hji)
      exact hj.comap_le
    · have heq : μ j = fun ω ↦ phiCdf.symm (F j ω) :=
      funext fun ω ↦ (phiCdf.symm_apply_apply _).symm
      have hj : Measurable[prefixSigma F i] (μ j) := by
        rw [heq]; exact phiCdf.symm.measurable.comp (measurable_at_prefixSigma F hji)
      exact hj.comap_le
  have h_cdf_mart : IsCdfMartingale P F := by
    refine isCdfMartingale_iff.mpr ⟨hF_meas, fun i hi ↦ ?_⟩
    have hce := ((isMeasureMartingale_iff P μ).mp h_mart).2 i hi
    have hce' := (isCondExpectationProbMeasure_iff _ _ _ _).mp hce
    refine ⟨?_, fun y ↦ ?_⟩
    · rw [h_pref_F_eq i]; exact phiCdf.measurable.comp hce'.1
    · rw [h_pref_F_eq i]
      have h_lhs : (fun ω ↦ F i ω y) = fun ω ↦ (μ i ω : Measure ℝ).real (Iic y) :=
        funext fun ω ↦ phiCdf_apply_eq_real (μ i ω) y
      have h_rhs : (fun ω ↦ F ⟨i.1 + 1, hi⟩ ω y) =
          fun ω ↦ (μ ⟨i.1 + 1, hi⟩ ω : Measure ℝ).real (Iic y) :=
        funext fun ω ↦ phiCdf_apply_eq_real (μ ⟨i.1 + 1, hi⟩ ω) y
      rw [h_lhs, h_rhs]
      exact hce'.2 (Iic y) measurableSet_Iic
  let Yroll : Fin 2 → Ω → ℝ := ![A₀, Y]
  let Froll : Fin 2 → Ω → CdfFun :=
    ![condCdf A₀ ⊥ P, condCdf Y (MeasurableSpace.comap A₀ inferInstance) P]
  let μroll : Fin 2 → Ω → ProbabilityMeasure ℝ := fun i ω ↦ phiCdf.symm (Froll i ω)
  have hYroll : ∀ i : Fin 2, Measurable[mΩ] (Yroll i) := fun i ↦ by
    fin_cases i <;> [exact hA₀; exact hY]
  have hFroll : ∀ i : Fin 2, Measurable[mΩ] (Froll i) := fun i ↦ by
    fin_cases i
    · exact (measurable_condCdf A₀ ⊥ P).mono bot_le le_rfl
    · exact (measurable_condCdf Y
        (MeasurableSpace.comap A₀ inferInstance) P).mono hA₀.comap_le le_rfl
  have hμroll : ∀ i : Fin 2, Measurable[mΩ] (μroll i) := fun i ↦
    phiCdf.symm.measurable.comp (hFroll i)
  have h_roll_0 : rollingSigma Froll Yroll 0 = ⊥ := by
    refine le_antisymm (sup_le (iSup₂_le fun j hj ↦ ?_)
      (iSup₂_le fun j hj ↦ absurd hj (Fin.not_lt_zero j))) bot_le
    have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hj0
    exact (measurable_condCdf A₀ ⊥ P).comap_le
  have h_roll_1 : rollingSigma Froll Yroll 1 = MeasurableSpace.comap A₀ inferInstance := by
    refine le_antisymm (sup_le (iSup₂_le fun j _ ↦ ?_) (iSup₂_le fun j hj ↦ ?_)) ?_
    · fin_cases j
      · exact (measurable_condCdf A₀ ⊥ P).comap_le.trans bot_le
      · exact (measurable_condCdf Y (MeasurableSpace.comap A₀ inferInstance) P).comap_le
    · have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      exact le_rfl
    · exact (le_strictPrefixSigma Yroll (by decide : (0 : Fin 2) < 1)).trans
        (strictPrefixSigma_le_rollingSigma Froll Yroll 1)
  have h_roll_cdf : IsRollingAutoCalibratedCdf Yroll P Froll := by
    refine isRollingAutoCalibratedCdf_def.mpr fun i ↦ ?_
    fin_cases i
    · change IsCondCdfVersion A₀ (rollingSigma Froll Yroll 0) P (condCdf A₀ ⊥ P)
      rw [h_roll_0]; exact isCondCdfVersion_condCdf A₀ ⊥ P
    · change IsCondCdfVersion Y (rollingSigma Froll Yroll 1) P
        (condCdf Y (MeasurableSpace.comap A₀ inferInstance) P)
      rw [h_roll_1]; exact isCondCdfVersion_condCdf Y _ P
  have h_roll : IsRollingAutoCalibrated Yroll P μroll :=
    isRollingAutoCalibratedCdf_iff.mp h_roll_cdf
  have h_rev : IsCondExpectationRevision
      (fun ω ↦ forecastRevision (F 0 ω) (F 1 ω)) (prefixSigma F 0) P (fun _ ↦ revId) := by
    have h_iff := cdfMartingale_iff_condExp_forecastRevision (P := P) (hF_meas 0) (hF_meas 1)
      (prefixSigma_le hF_meas 0)
    refine (h_iff.mp ⟨measurable_at_prefixSigma F le_rfl, fun y ↦ ?_⟩).2
    have h1 := (isCdfMartingale_iff.mp h_cdf_mart).2 0 (by decide : (0 : Fin 2).1 + 1 < 2)
    exact h1.2 y
  have hU_ind_FY : Indep (tupleSigma U) (tupleSigma F ⊔ tupleSigma (fun _ : Fin 2 ↦ Y)) P := by
    let SU : Set ℕ := Set.range (fun j : Fin 2 ↦ j.1 + 2)
    let SA : Set ℕ := ({0, 1} : Set ℕ)
    have hdisj : Disjoint SU SA := by
      rw [Set.disjoint_left]
      rintro x ⟨j, hj⟩ hx
      rcases hx with rfl | rfl <;> dsimp at hj <;> omega
    have hi := indep_iSup_of_disjoint (fun r ↦ (measurable_pi_apply r).comap_le) h_all.iIndep hdisj
    have hU_eq : tupleSigma U =
      ⨆ r ∈ SU, MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance := by
      refine le_antisymm (iSup_le fun j ↦ ?_)
        (iSup₂_le fun r ⟨j, hj⟩ ↦ hj ▸ le_tupleSigma U j)
      exact le_biSup (fun r : ℕ ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance)
        (Set.mem_range_self j)
    have hF_le : tupleSigma F ≤
      ⨆ r ∈ SA, MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance := by
      refine iSup_le fun i ↦ ?_
      fin_cases i
      · exact (phiCdf.measurable.comp
          ((measurable_condLaw Y ⊥ P).mono bot_le le_rfl)).comap_le
      · have hA0_le : MeasurableSpace.comap A₀ inferInstance ≤
            ⨆ r ∈ SA, MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance :=
          le_biSup (fun r : ℕ ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance)
            (mem_insert 0 {1})
        exact (phiCdf.measurable.comp ((measurable_condLaw Y _ P).mono hA0_le le_rfl)).comap_le
    have hY_le : tupleSigma (fun _ : Fin 2 ↦ Y) ≤
        ⨆ r ∈ SA, MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance := by
      refine iSup_le fun _ ↦ ?_
      have h0 : Measurable[⨆ r ∈ SA, MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance] A₀ :=
        Measurable.of_comap_le
          (le_biSup (fun r : ℕ ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance)
            (mem_insert 0 {1}))
      have h1 : Measurable[⨆ r ∈ SA, MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance] A₁ :=
        Measurable.of_comap_le
          (le_biSup (fun r : ℕ ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance)
            (mem_insert_of_mem 0 (mem_singleton 1)))
      exact (h0.add h1).comap_le
    rw [Indep_iff] at hi ⊢
    intro S₁ S₂ hS₁ hS₂
    exact hi S₁ S₂ (hU_eq ▸ hS₁) ((sup_le hF_le hY_le) S₂ hS₂)
  have h_prod_law : IsProductCondLaw (fun j ω ↦ quantileCdf (F j ω) (U j ω))
      (tupleSigma F ⊔ tupleSigma (fun _ : Fin 2 ↦ Y)) P (fun j ω ↦ phiCdf.symm (F j ω)) :=
    quantile_uniform_product_condLaw hF_meas
      (tupleSigma_le fun _ ↦ hY) hU_meas hU_law hU_ind hU_ind_FY
  have h_mu_eq : (fun j ω ↦ phiCdf.symm (F j ω)) = μ := by
    funext j ω; exact phiCdf.symm_apply_apply (μ j ω)
  rw [h_mu_eq] at h_prod_law
  have hY_ne : ∃ ω₁ ω₂ : Ω, Y ω₁ ≠ Y ω₂ :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, by simp [Y, A₀, A₁]; norm_num⟩
  refine ⟨Ω, mΩ, P, hP_prob, Y, Ψ, μ, F, Yroll, μroll, Froll, U,
    hY_ne, hY, hμ_meas, hF_meas, hYroll, hμroll, hFroll, hU_law,
    fun {_} ↦ ⟨h_ideal, h_auto, h_roll, h_roll_cdf, h_rev⟩,
    h_mart, h_cdf_mart, h_ce01, h_prod_law⟩

end Papers.arxiv_2606_31621

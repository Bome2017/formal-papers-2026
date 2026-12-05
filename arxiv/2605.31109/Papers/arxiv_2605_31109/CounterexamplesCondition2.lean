module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2; prev. v1),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.MultiscaleSurfaces
public import Papers.arxiv_2605_31109.MultiscaleOperator
public import Papers.arxiv_2605_31109.Witnesses

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Multi-Scale Shadowing Condition 2

Concrete refutations of `HasMultiscaleShadowingCondition2Literal` (`m = 1`, odd integrand wrt
time-symmetric hazard derivative) and `HasMultiscaleShadowingCondition2` (`m = 2`, exact integral
`11 / 16 ≠ 3 / 4` due to unnormalized multi-scale two-point shadowing mass `5 / 4 > 1` at `τ = 0`).

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 3164–3191):
  `\label{eq:shadowing_multi_scale_condition_2}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set KineticTransport
open scoped ENNReal Topology

noncomputable section

private def stdE2Sphere : UnitSphere 3 :=
  ⟨stdE2, mem_sphere_zero_iff_norm.mpr norm_stdE2⟩

private def uniformCondDensity : ConditionalNormalDensity where
  toFun _ _ := (sphereArea 3)⁻¹
  measurable_toFun := measurable_const
  nonneg _ _ := inv_nonneg.mpr (sphereArea_pos (by omega)).le
  integrable _ := integrable_const _
  integral_eq_one _ := by
    rw [integral_const, smul_eq_mul, ← sphereArea_def]
    exact mul_inv_cancel₀ (sphereArea_pos (by omega)).ne'

private def uniformVelCond : VelConditionalNormalDensity :=
  VelConditionalNormalDensity.ofVelIndependent uniformCondDensity

private theorem uniformVelCond_apply (nCurr nPrev : UnitSphere 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    uniformVelCond nCurr nPrev v = (sphereArea 3)⁻¹ := by
  rw [uniformVelCond, VelConditionalNormalDensity.ofVelIndependent_apply, uniformCondDensity]

private def cond2ArctanData (m : ℕ) : MultiscaleShadowingData m where
  systems _ := arctanShadowingSystem halfArctanRate halfArctanRate_pos
  condPdfs _ := uniformVelCond
  nG := stdE2Sphere

private theorem cond2ArctanData_system (m : ℕ) (k : Fin m) :
    (cond2ArctanData m).systems k =
      arctanShadowingSystem halfArctanRate halfArctanRate_pos := by
  rw [cond2ArctanData]

private theorem cond2ArctanData_condPdf (m : ℕ) (k : Fin m)
    (nCurr nPrev : UnitSphere 3) (v : EuclideanSpace ℝ (Fin 3)) :
    (cond2ArctanData m).condPdfs k nCurr nPrev v = (sphereArea 3)⁻¹ := by
  rw [cond2ArctanData]; exact uniformVelCond_apply nCurr nPrev v

private theorem cond2ArctanData_standing_axioms (m : ℕ) (k : Fin m) :
    HasShadowingLimits ((cond2ArctanData m).systems k) ∧
      HasTimeReversalSymmetry ((cond2ArctanData m).systems k) ∧
      HasShadowingReciprocity ((cond2ArctanData m).systems k) ∧
      HasCorrectedHazardRate ((cond2ArctanData m).systems k) ∧
      HasShadowingIntegralCondition ((cond2ArctanData m).systems k) := by
  rw [cond2ArctanData_system]
  exact ⟨arctanShadowingSystem_hasShadowingLimits _ _,
    arctanShadowingSystem_hasTimeReversalSymmetry _ _,
    arctanShadowingSystem_hasShadowingReciprocity _ _,
    arctanShadowingSystem_hasCorrectedHazardRate _ _,
    arctanShadowingSystem_hasShadowingIntegralCondition _ _⟩

private theorem cond2ArctanData_one_cond1 :
    HasMultiscaleShadowingCondition1 (cond2ArctanData 1) := by
  rw [hasMultiscaleShadowingCondition1_one_iff, cond2ArctanData_system]
  exact arctanShadowingSystem_hasShadowingReciprocity _ _

private theorem framePhaseState_time_eq {m : ℕ} (n : Fin m → UnitSphere 3) (φ : PhaseState)
    (k : Fin m) : (framePhaseState n φ k).2.2 = φ.2.2 := by
  rw [framePhaseState_def]
  split_ifs <;> simp [transformPhaseState_snd]

private theorem measure_pi_fin_two_dirac {α : Type*} [MeasurableSpace α] (x : Fin 2 → α) :
    Measure.pi (fun i : Fin 2 ↦ Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmem : x ∈ Set.pi Set.univ s ↔ x 0 ∈ s 0 ∧ x 1 ∈ s 1 := by simp [Fin.forall_fin_two]
  rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs), Fin.prod_univ_two]
  by_cases h0 : x 0 ∈ s 0 <;> by_cases h1 : x 1 ∈ s 1 <;> simp [hmem, h0, h1, hs 0, hs 1]

private theorem cond2ArctanData_two_condPdfProd (v : EuclideanSpace ℝ (Fin 3))
    (n : Fin 2 → UnitSphere 3) :
    multiscaleCondPdfProd (cond2ArctanData 2) v n = (sphereArea 3)⁻¹ := by
  rw [multiscaleCondPdfProd_def, Fin.prod_univ_two]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_one, Nat.zero_lt_one, one_mul,
    cond2ArctanData_condPdf]

private theorem cond2ArctanData_two_hierarchy_ae :
    ∀ᵐ n : Fin 2 → UnitSphere 3 ∂(multiscaleNormalHierarchyMeasure (cond2ArctanData 2)),
      n 0 = stdE2Sphere := by
  rw [ae_iff, multiscaleNormalHierarchyMeasure_def]
  have hset : {n : Fin 2 → UnitSphere 3 | ¬ n 0 = stdE2Sphere} =
      Set.pi Set.univ (fun k : Fin 2 ↦ if k = 0 then ({stdE2Sphere} : Set (UnitSphere 3))ᶜ
        else Set.univ) := by
    ext n
    simp
  rw [hset]
  have : ∀ k : Fin 2, SigmaFinite
      (if k.1 = 0 then Measure.dirac (cond2ArctanData 2).nG else sphereMeasure 3) :=
    fun k ↦ by split_ifs <;> infer_instance
  rw [Measure.pi_pi, Fin.prod_univ_two]
  have hnG : (cond2ArctanData 2).nG = stdE2Sphere := rfl
  simp only [Fin.val_zero, ↓reduceIte, hnG, Fin.val_one, one_ne_zero,
    Measure.dirac_apply' _ (measurableSet_singleton stdE2Sphere).compl, Set.indicator_of_notMem,
    Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false, not_false_eq_true, zero_mul]

private theorem cond2ArctanData_two_cond1 :
    HasMultiscaleShadowingCondition1 (cond2ArctanData 2) := by
  rw [HasMultiscaleShadowingCondition1_def]
  intro φi φr vPrev F hF
  let data := cond2ArctanData 2
  let S := arctanShadowingSystem halfArctanRate halfArctanRate_pos
  let μ := multiscaleNormalHierarchyMeasure data
  let c : ℝ≥0∞ := ENNReal.ofReal (sphereArea 3)⁻¹
  let w0 : PhaseState → PhaseState → ℝ := fun ψi ψr ↦
    S.onePoint ψr * S.twoPoint ψi ψr * (S.masking ψi * (sphereArea 3)⁻¹)
  let w1 : PhaseState → PhaseState → ℝ := fun ψi ψr ↦ S.twoPoint ψi ψr
  have htwo_frame : ∀ (n : Fin 2 → UnitSphere 3) (ψ1 ψ2 : PhaseState) (k : Fin 2),
      S.twoPoint (framePhaseState n ψ1 k) (framePhaseState n ψ2 k) = S.twoPoint ψ1 ψ2 := by
    intro n ψ1 ψ2 k
    simp [S, arctanShadowingSystem_twoPoint_apply, framePhaseState_time_eq]
  have hone_frame : ∀ (n : Fin 2 → UnitSphere 3) (ψ : PhaseState) (k : Fin 2),
      S.onePoint (framePhaseState n ψ k) = S.onePoint ψ := by
    intro n ψ k
    simp [S, arctanShadowingSystem_onePoint_apply, framePhaseState_time_eq]
  have hmask_frame : ∀ (n : Fin 2 → UnitSphere 3) (ψ : PhaseState) (k : Fin 2),
      S.masking (framePhaseState n ψ k) = S.masking ψ := by
    intro n ψ k
    simp [S, arctanShadowingSystem_masking_apply, framePhaseState_time_eq]
  have hterm0 : ∀ (ψi ψr : PhaseState) {a : Fin 2 → UnitSphere 3}, a 0 = stdE2Sphere →
      multiscaleShadowingTerm data ψi ψr a 0 = ENNReal.ofReal (w0 ψi ψr) • μ := by
    intro ψi ψr a ha0
    rw [multiscaleShadowingTerm_def]
    have hbase : (fun α : Fin 2 ↦ if α ≤ 0 then Measure.dirac (a α) else sphereMeasure 3) =
        fun k : Fin 2 ↦ if k.1 = 0 then Measure.dirac data.nG else sphereMeasure 3 := by
      funext α
      fin_cases α
      · have hnG : data.nG = stdE2Sphere := rfl
        simp [ha0, hnG]
      · simp
    have hw : (fun nCurr : Fin 2 → UnitSphere 3 ↦
        ENNReal.ofReal (multiscaleShadowingTermWeight data ψi ψr a 0 nCurr)) =
        fun _ ↦ ENNReal.ofReal (w0 ψi ψr) := by
      ext nCurr
      dsimp only [data, w0]
      rw [multiscaleShadowingTermWeight_def, Fin.prod_univ_two, Fin.prod_univ_two]
      simp_rw [cond2ArctanData_system, cond2ArctanData_condPdf]
      have h00 : ¬ ((0 : Fin 2) < 0) := by decide
      have h01 : (0 : Fin 2) < 1 := by decide
      simp only [h00, h01, ↓reduceIte, one_mul]
      rw [hone_frame, htwo_frame, hmask_frame]
    rw [hbase, hw, withDensity_const, ← multiscaleNormalHierarchyMeasure_def]
  have hterm1 : ∀ (ψi ψr : PhaseState) (a : Fin 2 → UnitSphere 3),
      multiscaleShadowingTerm data ψi ψr a 1 = ENNReal.ofReal (w1 ψi ψr) • Measure.dirac a := by
    intro ψi ψr a
    rw [multiscaleShadowingTerm_def]
    have hbase : (fun α : Fin 2 ↦ if α ≤ 1 then Measure.dirac (a α) else sphereMeasure 3) =
        fun α : Fin 2 ↦ Measure.dirac (a α) := by
      funext α
      fin_cases α <;> simp
    have hw : (fun nCurr : Fin 2 → UnitSphere 3 ↦
        ENNReal.ofReal (multiscaleShadowingTermWeight data ψi ψr a 1 nCurr)) =
        fun _ ↦ ENNReal.ofReal (w1 ψi ψr) := by
      ext nCurr
      dsimp only [data, w1]
      rw [multiscaleShadowingTermWeight_def, Fin.prod_univ_two, Fin.prod_univ_two]
      simp_rw [cond2ArctanData_system]
      have h10 : ¬ ((1 : Fin 2) < 0) := by decide
      have h11 : ¬ ((1 : Fin 2) < 1) := by decide
      simp only [h10, h11, ↓reduceIte, one_mul, mul_one]
      rw [htwo_frame]
    rw [hbase, measure_pi_fin_two_dirac, hw, withDensity_const]
  have hside : ∀ (ψi ψr : PhaseState) (v : EuclideanSpace ℝ (Fin 3))
      (G : (Fin 2 → UnitSphere 3) → (Fin 2 → UnitSphere 3) → ℝ≥0∞),
      Measurable (Function.uncurry G) →
      (∫⁻ a, ENNReal.ofReal (multiscaleCondPdfProd data v a) *
        ∫⁻ b, G a b ∂(multiscaleTwoPointShadowingMeasure data ψi ψr a) ∂μ) =
      c * ENNReal.ofReal (w0 ψi ψr) * (∫⁻ a, ∫⁻ b, G a b ∂μ ∂μ) +
        c * ENNReal.ofReal (w1 ψi ψr) * (∫⁻ a, G a a ∂μ) := by
    intro ψi ψr v G hG
    have hae : (fun a ↦ ENNReal.ofReal (multiscaleCondPdfProd data v a) *
        ∫⁻ b, G a b ∂(multiscaleTwoPointShadowingMeasure data ψi ψr a)) =ᵐ[μ]
        fun a ↦ c * ENNReal.ofReal (w0 ψi ψr) * (∫⁻ b, G a b ∂μ) +
          c * ENNReal.ofReal (w1 ψi ψr) * G a a := by
      filter_upwards [cond2ArctanData_two_hierarchy_ae] with a ha0
      rw [cond2ArctanData_two_condPdfProd, multiscaleTwoPointShadowingMeasure_def,
        Fin.sum_univ_two, lintegral_add_measure, hterm0 ψi ψr ha0, hterm1 ψi ψr a,
        lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
        lintegral_dirac]
      dsimp only [c]
      rw [mul_add, mul_assoc, mul_assoc]
    have hmeas_diag : Measurable (fun a ↦ c * ENNReal.ofReal (w1 ψi ψr) * G a a) :=
      measurable_const.mul (hG.comp (measurable_id.prodMk measurable_id))
    rw [lintegral_congr_ae hae, lintegral_add_right _ hmeas_diag,
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  have hTR := (HasTimeReversalSymmetry_def S).mp
    (arctanShadowingSystem_hasTimeReversalSymmetry halfArctanRate halfArctanRate_pos)
  have hRec := (HasShadowingReciprocity_def S).mp
    (arctanShadowingSystem_hasShadowingReciprocity halfArctanRate halfArctanRate_pos)
  have hw0 : w0 (timeReverseState φr) (timeReverseState φi) = w0 φi φr := by
    dsimp only [w0]
    have h1 : S.onePoint (timeReverseState φi) = S.masking φi := hTR φi
    have h2 : S.masking (timeReverseState φr) = S.onePoint φr := by
      simpa [timeReverseState_involutive] using (hTR (timeReverseState φr)).symm
    rw [h1, h2, ← hRec φi φr]
    ring
  have hw1 : w1 (timeReverseState φr) (timeReverseState φi) = w1 φi φr :=
    (hRec φi φr).symm
  change (∫⁻ a, ENNReal.ofReal (multiscaleCondPdfProd data vPrev a) *
      ∫⁻ b, F a b ∂(multiscaleTwoPointShadowingMeasure data φi φr a) ∂μ) =
    ∫⁻ b, ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 b) *
      ∫⁻ a, F a b ∂(multiscaleTwoPointShadowingMeasure data
        (timeReverseState φr) (timeReverseState φi) b) ∂μ
  rw [hside φi φr vPrev F hF,
    hside (timeReverseState φr) (timeReverseState φi) φi.2.1 (fun b a ↦ F a b)
      (hF.comp measurable_swap),
    hw0, hw1, lintegral_lintegral_swap hF.aemeasurable]

private theorem exp_neg_halfArctan_pi_div_two :
    Real.exp (-halfArctanRate * (Real.pi / 2)) = 1 / 2 := by
  simpa [arctanShadowingSystem_onePoint_apply] using halfArctanShadowing_onePoint_zero

private theorem hasDerivAt_neg_arctan_abs_pos (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ -halfArctanRate * |Real.arctan s|)
      (-halfArctanRate / (1 + t ^ 2)) t := by
  have hev : (fun s : ℝ ↦ -halfArctanRate * |Real.arctan s|) =ᶠ[𝓝 t]
      fun s ↦ -halfArctanRate * Real.arctan s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hpos : 0 < Real.arctan s := by
      rw [← Real.arctan_zero]; exact Real.arctan_lt_arctan_iff.mpr hs.out
    rw [abs_of_pos hpos]
  have hd : HasDerivAt (fun s : ℝ ↦ -halfArctanRate * Real.arctan s)
      (-halfArctanRate * (1 / (1 + t ^ 2))) t :=
    (Real.hasDerivAt_arctan t).const_mul (-halfArctanRate)
  refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
  ring

private theorem hasDerivAt_neg_arctan_abs_neg (t : ℝ) (ht : t < 0) :
    HasDerivAt (fun s : ℝ ↦ -halfArctanRate * |Real.arctan s|)
      (halfArctanRate / (1 + t ^ 2)) t := by
  have hev : (fun s : ℝ ↦ -halfArctanRate * |Real.arctan s|) =ᶠ[𝓝 t]
      fun s ↦ halfArctanRate * Real.arctan s := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hneg : Real.arctan s < 0 := by
      rw [← Real.arctan_zero]; exact Real.arctan_lt_arctan_iff.mpr hs.out
    rw [abs_of_neg hneg]; ring
  have hd : HasDerivAt (fun s : ℝ ↦ halfArctanRate * Real.arctan s)
      (halfArctanRate * (1 / (1 + t ^ 2))) t :=
    (Real.hasDerivAt_arctan t).const_mul halfArctanRate
  refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
  ring

/-- Disproof of the literal `eq:shadowing_multi_scale_condition_2`
(`HasMultiscaleShadowingCondition2Literal`) for `m = 1` under all standing single-scale shadowing
axioms and `HasMultiscaleShadowingCondition1`: the integrand in `t ∈ ℝ` is odd a.e. so its
integral vanishes while `1 - S(0) = 1 / 2`. -/
theorem erratum_multiscaleCondition2Literal_false :
    ∃ data : MultiscaleShadowingData 1,
      (∀ k, HasShadowingLimits (data.systems k) ∧
        HasTimeReversalSymmetry (data.systems k) ∧
        HasShadowingReciprocity (data.systems k) ∧
        HasCorrectedHazardRate (data.systems k) ∧
        HasShadowingIntegralCondition (data.systems k)) ∧
      HasMultiscaleShadowingCondition1 data ∧
      ¬ HasMultiscaleShadowingCondition2Literal data := by
  let data := cond2ArctanData 1
  refine ⟨data, cond2ArctanData_standing_axioms 1, cond2ArctanData_one_cond1, fun hlit ↦ ?_⟩
  let nPrev : Fin 1 → UnitSphere 3 := fun _ ↦ stdE2Sphere
  have h0 := (HasMultiscaleShadowingCondition2Literal_def data).mp hlit (0, 0, 0) nPrev
  let g : ℝ → ℝ := fun t ↦
    (multiscaleTwoPointShadowingMeasure data (0, 0, t) (0, 0, 0) nPrev).real Set.univ *
      multiscaleHazard data (0, 0, t) (0, 0, 0) nPrev
  have hmass : ∀ t : ℝ,
      (multiscaleTwoPointShadowingMeasure data (0, 0, t) (0, 0, 0) nPrev).real Set.univ =
        Real.exp (-halfArctanRate * |Real.arctan t|) := fun t ↦ by
    rw [multiscaleTwoPointShadowingMeasure_one, Measure.real, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal ((data.systems 0).twoPoint_nonneg _ _), cond2ArctanData_system,
      arctanShadowingSystem_twoPoint_apply]
    simp
  have hhaz : ∀ t : ℝ, multiscaleHazard data (0, 0, t) (0, 0, 0) nPrev =
      deriv (fun s : ℝ ↦ -halfArctanRate * |Real.arctan s|) t := fun t ↦ by
    rw [multiscaleHazard_one]
    congr 1 with s
    rw [cond2ArctanData_system, arctanShadowingSystem_twoPoint_apply]
    simp [Real.log_exp]
  have hodd : (fun t : ℝ ↦ g (-t)) =ᵐ[volume] fun t ↦ -g t := by
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne0] with t ht
    dsimp only [g]
    rw [hmass (-t), hmass t, hhaz (-t), hhaz t, Real.arctan_neg, abs_neg]
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hpos : 0 < -t := neg_pos.mpr hlt
      rw [(hasDerivAt_neg_arctan_abs_pos (-t) hpos).deriv,
        (hasDerivAt_neg_arctan_abs_neg t hlt).deriv]
      ring
    · have hneg : -t < 0 := neg_neg_of_pos hgt
      rw [(hasDerivAt_neg_arctan_abs_neg (-t) hneg).deriv,
        (hasDerivAt_neg_arctan_abs_pos t hgt).deriv]
      ring
  have hint_zero : ∫ t : ℝ, g t = 0 := by
    have h1 : ∫ t : ℝ, g t = ∫ t : ℝ, g (-t) := (integral_neg_eq_self g volume).symm
    have h2 : ∫ t : ℝ, g (-t) = ∫ t : ℝ, -g t := integral_congr_ae hodd
    have h3 : ∫ t : ℝ, -g t = -∫ t : ℝ, g t := integral_neg g
    linarith
  have hrhs : 1 - multiscaleOnePointShadowing data (0, 0, 0) nPrev = 1 / 2 := by
    rw [multiscaleOnePointShadowing_one, cond2ArctanData_system, halfArctanShadowing_onePoint_zero]
    norm_num
  change (∫ t : ℝ, g t) = 1 - multiscaleOnePointShadowing data (0, 0, 0) nPrev at h0
  rw [hint_zero, hrhs] at h0
  norm_num at h0

private def multiMass2 (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-halfArctanRate * Real.arctan t) *
      Real.exp (-halfArctanRate * (Real.pi / 2 + Real.arctan t)) +
    Real.exp (-halfArctanRate * Real.arctan t)

private theorem multiMass2_pos (t : ℝ) : 0 < multiMass2 t := by
  rw [multiMass2]; positivity

private theorem multiMass2_deriv_val (t : ℝ) :
    HasDerivAt multiMass2
      (-(halfArctanRate / (1 + t ^ 2)) *
        (Real.exp (-halfArctanRate * Real.arctan t) *
          Real.exp (-halfArctanRate * (Real.pi / 2 + Real.arctan t)) +
          Real.exp (-halfArctanRate * Real.arctan t))) t := by
  have heq' : multiMass2 = fun s ↦
      (1 / 2 : ℝ) * Real.exp (-halfArctanRate * Real.pi / 2 - 2 * halfArctanRate * Real.arctan s) +
        Real.exp (-halfArctanRate * Real.arctan s) := by
    ext s; rw [multiMass2, mul_assoc, ← Real.exp_add]; congr 3; ring
  rw [heq']
  have hd1 : HasDerivAt
      (fun s ↦ -halfArctanRate * Real.pi / 2 - 2 * halfArctanRate * Real.arctan s)
      (-2 * halfArctanRate * (1 / (1 + t ^ 2))) t := by
    simpa using ((Real.hasDerivAt_arctan t).const_mul (2 * halfArctanRate)).const_sub
      (-halfArctanRate * Real.pi / 2)
  have hd2 : HasDerivAt (fun s ↦ -halfArctanRate * Real.arctan s)
      (-halfArctanRate * (1 / (1 + t ^ 2))) t :=
    (Real.hasDerivAt_arctan t).const_mul (-halfArctanRate)
  have hcomb := (hd1.exp.const_mul (1 / 2 : ℝ)).add hd2.exp
  refine hcomb.congr_deriv ?_
  have hexp : Real.exp (-halfArctanRate * Real.pi / 2 - 2 * halfArctanRate * Real.arctan t) =
      Real.exp (-halfArctanRate * Real.arctan t) *
        Real.exp (-halfArctanRate * (Real.pi / 2 + Real.arctan t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private theorem cond2ArctanData_two_mass (t : ℝ) (ht : 0 ≤ t) (nPrev : Fin 2 → UnitSphere 3) :
    (multiscaleTwoPointShadowingMeasure (cond2ArctanData 2) (0, 0, t) (0, 0, 0) nPrev).real
      Set.univ = multiMass2 t := by
  let data := cond2ArctanData 2
  let s : ℝ := Real.exp (-halfArctanRate * Real.arctan t)
  let m : ℝ := Real.exp (-halfArctanRate * (Real.pi / 2 + Real.arctan t))
  have harc : 0 ≤ Real.arctan t := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    · rw [← Real.arctan_zero]; exact (Real.arctan_lt_arctan_iff.mpr hlt).le
  have hs_eq : (arctanShadowingSystem halfArctanRate halfArctanRate_pos).twoPoint
      (0, 0, t) (0, 0, 0) = s := by
    rw [arctanShadowingSystem_twoPoint_apply]
    simp [s, Real.arctan_zero, abs_of_nonneg harc]
  have hm_eq : (arctanShadowingSystem halfArctanRate halfArctanRate_pos).masking
      (0, 0, t) = m := by
    rw [arctanShadowingSystem_masking_apply]
  have hterm0 : multiscaleShadowingTerm data (0, 0, t) (0, 0, 0) nPrev 0 Set.univ =
      ENNReal.ofReal ((1 / 2 : ℝ) * s * m) := by
    rw [multiscaleShadowingTerm_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hw : ∀ nCurr : Fin 2 → UnitSphere 3,
        multiscaleShadowingTermWeight data (0, 0, t) (0, 0, 0) nPrev 0 nCurr =
          ((1 / 2 : ℝ) * s * m) * (sphereArea 3)⁻¹ := fun nCurr ↦ by
      dsimp only [data]
      rw [multiscaleShadowingTermWeight_def, Fin.prod_univ_two, Fin.prod_univ_two]
      simp_rw [cond2ArctanData_system, cond2ArctanData_condPdf]
      have h00 : ¬ ((0 : Fin 2) < 0) := by decide
      have h01 : (0 : Fin 2) < 1 := by decide
      simp only [h00, h01, ↓reduceIte, one_mul]
      simp_rw [framePhaseState_of_pos _ _ (by decide : 0 < (1 : Fin 2).1),
        framePhaseState_zero_idx _ _ (rfl : (0 : Fin 2).1 = 0),
        transformPhaseState_def, map_zero]
      rw [halfArctanShadowing_onePoint_zero, hs_eq, hm_eq]
      ring
    have : ∀ α : Fin 2, SigmaFinite
        (if α ≤ 0 then Measure.dirac (nPrev α) else sphereMeasure 3) :=
      fun α ↦ by split_ifs <;> infer_instance
    simp_rw [hw, lintegral_const, Measure.pi_univ, Fin.prod_univ_two]
    simp only [le_refl, ↓reduceIte, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, show ¬ ((1 : Fin 2) ≤ 0) by decide, one_mul]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (sphereMeasure 3) Set.univ),
      ← Measure.real, ← sphereArea_def]
    have hnn : 0 ≤ (1 / 2 : ℝ) * s * m := by positivity
    rw [← ENNReal.ofReal_mul (mul_nonneg hnn (inv_nonneg.mpr (sphereArea_pos (by omega)).le)),
      mul_assoc, inv_mul_cancel₀ (sphereArea_pos (by omega)).ne', mul_one]
  have hterm1 : multiscaleShadowingTerm data (0, 0, t) (0, 0, 0) nPrev 1 Set.univ =
      ENNReal.ofReal s := by
    rw [multiscaleShadowingTerm_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hw : ∀ nCurr : Fin 2 → UnitSphere 3,
        multiscaleShadowingTermWeight data (0, 0, t) (0, 0, 0) nPrev 1 nCurr = s := fun nCurr ↦ by
      dsimp only [data]
      rw [multiscaleShadowingTermWeight_def, Fin.prod_univ_two, Fin.prod_univ_two]
      simp_rw [cond2ArctanData_system]
      have h10 : ¬ ((1 : Fin 2) < 0) := by decide
      have h11 : ¬ ((1 : Fin 2) < 1) := by decide
      simp only [h10, h11, ↓reduceIte, mul_one, one_mul]
      simp_rw [framePhaseState_of_pos _ _ (by decide : 0 < (1 : Fin 2).1),
        transformPhaseState_def, map_zero]
      rw [hs_eq]
    have : ∀ α : Fin 2, SigmaFinite
        (if α ≤ 1 then Measure.dirac (nPrev α) else sphereMeasure 3) :=
      fun α ↦ by split_ifs <;> infer_instance
    simp_rw [hw, lintegral_const, Measure.pi_univ, Fin.prod_univ_two]
    simp only [show (0 : Fin 2) ≤ 1 by decide, le_refl, ↓reduceIte,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  change (multiscaleTwoPointShadowingMeasure data (0, 0, t) (0, 0, 0) nPrev).real Set.univ = _
  rw [Measure.real, multiscaleTwoPointShadowingMeasure_def, Fin.sum_univ_two, add_apply,
    hterm0, hterm1, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity), multiMass2]

/-- Disproof of the corrected multi-scale Condition 2 (`HasMultiscaleShadowingCondition2`) for
`m = 2` under all standing single-scale shadowing axioms and `HasMultiscaleShadowingCondition1`:
`eq:shadowing_multiscale` sums single- and two-scale contributions to `5 / 4 > 1` at `τ = 0`,
yielding integral `11 / 16 ≠ 3 / 4 = 1 - S^{(2)}(0)`. -/
theorem erratum_multiscaleCondition2_false :
    ∃ data : MultiscaleShadowingData 2,
      (∀ k, HasShadowingLimits (data.systems k) ∧
        HasTimeReversalSymmetry (data.systems k) ∧
        HasShadowingReciprocity (data.systems k) ∧
        HasCorrectedHazardRate (data.systems k) ∧
        HasShadowingIntegralCondition (data.systems k)) ∧
      HasMultiscaleShadowingCondition1 data ∧
      ¬ HasMultiscaleShadowingCondition2 data := by
  let data := cond2ArctanData 2
  refine ⟨data, cond2ArctanData_standing_axioms 2, cond2ArctanData_two_cond1, fun hcond ↦ ?_⟩
  let nPrev : Fin 2 → UnitSphere 3 := fun _ ↦ stdE2Sphere
  have h0 := (HasMultiscaleShadowingCondition2_def data).mp hcond (0, 0, 0) nPrev
  let g : ℝ → ℝ := fun τ ↦ -multiMass2 τ
  let g' : ℝ → ℝ := fun τ ↦
    (halfArctanRate / (1 + τ ^ 2)) *
      (Real.exp (-halfArctanRate * Real.arctan τ) *
        Real.exp (-halfArctanRate * (Real.pi / 2 + Real.arctan τ)) +
        Real.exp (-halfArctanRate * Real.arctan τ))
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    have hc : Continuous multiMass2 := by
      have heq : multiMass2 = fun s ↦
          (1 / 2 : ℝ) * Real.exp (-halfArctanRate * Real.arctan s) *
            Real.exp (-halfArctanRate * (Real.pi / 2 + Real.arctan s)) +
            Real.exp (-halfArctanRate * Real.arctan s) := by ext s; rw [multiMass2]
      rw [heq]
      exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul Real.continuous_arctan))).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.add Real.continuous_arctan)))).add
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_arctan))
    exact hc.neg.continuousWithinAt
  have hg_deriv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' τ) τ := fun τ _ ↦ by
    have hd := (multiMass2_deriv_val τ).neg
    convert hd using 1
    dsimp only [g']; ring
  have hg'_nn : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ g' τ := fun τ _ ↦ by
    dsimp only [g']
    have hc := halfArctanRate_pos.le
    positivity
  have hlim : Tendsto g atTop (nhds (-(9 / 16 : ℝ))) := by
    have harc : Tendsto Real.arctan atTop (nhds (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hexp1 : Tendsto (fun τ : ℝ ↦ Real.exp (-halfArctanRate * Real.arctan τ)) atTop
        (nhds (Real.exp (-halfArctanRate * (Real.pi / 2)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul harc)
    have hexp2 : Tendsto
        (fun τ : ℝ ↦ Real.exp (-halfArctanRate * (Real.pi / 2 + Real.arctan τ))) atTop
        (nhds (Real.exp (-halfArctanRate * (Real.pi / 2 + Real.pi / 2)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.add harc))
    have hv1 : Real.exp (-halfArctanRate * (Real.pi / 2)) = 1 / 2 :=
      exp_neg_halfArctan_pi_div_two
    have hv2 : Real.exp (-halfArctanRate * (Real.pi / 2 + Real.pi / 2)) = 1 / 4 := by
      have heq : -halfArctanRate * (Real.pi / 2 + Real.pi / 2) =
          -halfArctanRate * (Real.pi / 2) + -halfArctanRate * (Real.pi / 2) := by ring
      rw [heq, Real.exp_add, hv1]; norm_num
    rw [hv1] at hexp1; rw [hv2] at hexp2
    have hcomb := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hexp1).mul hexp2).add hexp1 |>.neg
    have hval : -((1 / 2 : ℝ) * (1 / 2) * (1 / 4) + 1 / 2) = -(9 / 16 : ℝ) := by norm_num
    simpa only [g, multiMass2, hval] using hcomb
  have hhaz_val : ∀ τ ∈ Set.Ioi (0 : ℝ),
      (multiscaleTwoPointShadowingMeasure data (ballisticState (0, 0, 0) τ) (0, 0, 0) nPrev).real
          Set.univ *
        (-multiscaleHazard data (ballisticState (0, 0, 0) τ) (0, 0, 0) nPrev) = g' τ := by
    intro τ hτ
    have hτ' : 0 < τ := hτ
    have hev : (fun t : ℝ ↦ Real.log
        ((multiscaleTwoPointShadowingMeasure data (0, 0, t) (0, 0, 0) nPrev).real Set.univ)) =ᶠ[𝓝 τ]
        fun t ↦ Real.log (multiMass2 t) := by
      filter_upwards [Ioi_mem_nhds hτ'] with t ht
      rw [cond2ArctanData_two_mass t ht.out.le nPrev]
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (multiMass2 t))
        ((-(g' τ)) / multiMass2 τ) τ := by
      have hdm : HasDerivAt multiMass2 (-(g' τ)) τ := by
        convert multiMass2_deriv_val τ using 1
        dsimp only [g']; ring
      exact hdm.log (multiMass2_pos τ).ne'
    have hbal : ballisticState (0, 0, 0) τ = (0, 0, τ) := by
      rw [ballisticState_def]; simp
    have hhaz_eq : multiscaleHazard data (ballisticState (0, 0, 0) τ) (0, 0, 0) nPrev =
        (-(g' τ)) / multiMass2 τ := by
      rw [hbal, multiscaleHazard_def]
      exact (hd_log.congr_of_eventuallyEq hev).deriv
    have hm_eq : (multiscaleTwoPointShadowingMeasure data (ballisticState (0, 0, 0) τ)
        (0, 0, 0) nPrev).real Set.univ = multiMass2 τ := by
      rw [hbal]; exact cond2ArctanData_two_mass τ hτ'.le nPrev
    rw [hm_eq, hhaz_eq, neg_div, neg_neg, mul_div_cancel₀ _ (multiMass2_pos τ).ne']
  have hint_eq : (∫ τ in Set.Ici (0 : ℝ),
      (multiscaleTwoPointShadowingMeasure data (ballisticState (0, 0, 0) τ) (0, 0, 0) nPrev).real
          Set.univ *
        (-multiscaleHazard data (ballisticState (0, 0, 0) τ) (0, 0, 0) nPrev)) = 11 / 16 := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi hhaz_val,
      integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg'_nn hlim]
    have hg0 : g 0 = -(5 / 4 : ℝ) := by
      dsimp only [g, multiMass2]
      simp only [Real.arctan_zero, mul_zero, Real.exp_zero, add_zero, mul_one]
      rw [exp_neg_halfArctan_pi_div_two]
      norm_num
    rw [hg0]; norm_num
  have hrhs : 1 - multiscaleOnePointShadowing data (0, 0, 0) nPrev = 3 / 4 := by
    dsimp only [data]
    rw [multiscaleOnePointShadowing_def, Fin.prod_univ_two]
    simp_rw [cond2ArctanData_system, framePhaseState_zero_idx _ _ (rfl : (0 : Fin 2).1 = 0),
      framePhaseState_of_pos _ _ (by decide : 0 < (1 : Fin 2).1),
      transformPhaseState_def, map_zero, halfArctanShadowing_onePoint_zero]
    norm_num
  rw [hint_eq, hrhs] at h0
  norm_num at h0

end

end Papers.arxiv_2605_31109

end

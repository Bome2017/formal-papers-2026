module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harris K. Armeniakos, Petros S. Bithas,
   Konstantinos Maliatsos, Christos Masouros, Athanasios G. Kanatas, "Communication and Sensing
   Coverage of UAV Corridor under Beam Misalignment Error", arXiv:2610.01368 (v1),
   https://arxiv.org/abs/2610.01368. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01368.Defs
public import Papers.arxiv_2610_01368.CorridorGeometry
public import Papers.arxiv_2610_01368.LaplaceTransforms
public import Papers.arxiv_2610_01368.ConditionalCoverage
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Joint JCAS Coverage Probability (Theorem 1) and Non-Vacuity Witness

This module formalizes the joint sensing and communication (JCAS) coverage probability integral
formula (Theorem 1 and Appendix B of `arXiv:2610.01368v1`) and verifies strict non-vacuity
`0 < P_{cs}(1, 1) < 1` on the baseline `defaultJCASParams` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Theorem 1** (`theorem1_jcasCoverageProb_measure`, `theorem1_jcasCoverageProb`):
  Unconditional JCAS coverage probability `P_{cs}(θ_c, θ_s)` obtained via law-of-total-probability
  conditioning on the tracked UAV-UE link state `t ∈ {LoS, NLoS}` and conditional independence of
  sensing clutter and communication interference, deconditioned over `w_0` and `ε`.
* **Non-vacuity** (`defaultJCASParams_coverageProb_nonvacuous`):
  Strict bounds `0 < jcasCoverageProb defaultJCASParams 1 1 < 1`.
-/

namespace Papers.arxiv_2610_01368

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

noncomputable section

/-! ### Section 1: Theorem 1 — Joint Sensing and Communication Coverage Probability -/

private abbrev SubTailOutcome (N : ℕ) : Type :=
  (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (Fin (N - 1) → SensingInterferer) ×
    (Fin (N - 1) → CommInterferer)

private abbrev TailOutcome (N : ℕ) : Type :=
  ℝ × SubTailOutcome N

private def subTailLaw (p : JCASParams) : Measure (SubTailOutcome p.N) :=
  (fadingPairMeasure p).prod
    ((fadingPairMeasure p).prod
      ((rcsMeasure p).prod ((sensingInterfererLaw p).prod (commInterfererLaw p))))

private instance isProbabilityMeasure_subTailLaw (p : JCASParams) :
    IsProbabilityMeasure (subTailLaw p) := by
  rw [subTailLaw]
  infer_instance

private def tailLaw (p : JCASParams) : Measure (TailOutcome p.N) :=
  unitIntervalMeasure.prod (subTailLaw p)

private instance isProbabilityMeasure_tailLaw (p : JCASParams) :
    IsProbabilityMeasure (tailLaw p) := by
  rw [tailLaw]
  infer_instance

private lemma integral_unitIntervalMeasure_ite {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a b : ℝ) :
    ∫ u, (if u ≤ q then a else b) ∂unitIntervalMeasure = a * q + b * (1 - q) := by
  have hsplit : (fun u : ℝ ↦ if u ≤ q then a else b) =
      fun u ↦ Set.indicator (Set.Iic q) (fun _ ↦ a) u +
        Set.indicator (Set.Ioi q) (fun _ ↦ b) u := by
    ext u
    by_cases hu : u ≤ q <;> simp [hu, not_le.mp]
  rw [hsplit, integral_add ((integrable_const a).indicator measurableSet_Iic)
    ((integrable_const b).indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have h1 : unitIntervalMeasure.real (Set.Iic q) = q := by
    rw [Measure.real_def, unitIntervalMeasure_def,
      Measure.restrict_apply measurableSet_Iic,
      show Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 q by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨hxq, hx0, _⟩ ↦ ⟨hx0, hxq⟩, fun ⟨hx0, hxq⟩ ↦ ⟨hxq, hx0, hxq.trans hq1⟩⟩,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hq0]
  have h2 : unitIntervalMeasure.real (Set.Ioi q) = 1 - q := by
    rw [Measure.real_def, unitIntervalMeasure_def,
      Measure.restrict_apply measurableSet_Ioi,
      show Set.Ioi q ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc q 1 by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨hxq, _, hx1⟩ ↦ ⟨hxq, hx1⟩, fun ⟨hxq, hx1⟩ ↦ ⟨hxq, hq0.trans hxq.le, hx1⟩⟩,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  rw [h1, h2]
  ring

private lemma measurePreserving_selectFading (p : JCASParams) (t : LinkState) :
    MeasurePreserving (selectFading t) (fadingPairMeasure p) (fadingMeasure p t) := by
  rw [fadingPairMeasure_def]
  cases t
  · rw [show selectFading .LoS = Prod.fst from funext selectFading_LoS]
    exact measurePreserving_fst
  · rw [show selectFading .NLoS = Prod.snd from funext selectFading_NLoS]
    exact measurePreserving_snd

private lemma subTailLaw_real_inter (p : JCASParams) (t : LinkState)
    {A : Set (ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer))} (hA : MeasurableSet A)
    {B : Set (ℝ × (Fin (p.N - 1) → CommInterferer))} (hB : MeasurableSet B) :
    (subTailLaw p).real
        {r : SubTailOutcome p.N |
          (selectFading t r.1, r.2.2.1, r.2.2.2.1) ∈ A ∧
            (selectFading t r.2.1, r.2.2.2.2) ∈ B} =
      (condCommLaw p t).real B * (condSensingLaw p t).real A := by
  let μA := fadingPairMeasure p
  let μC := (rcsMeasure p).prod (sensingInterfererLaw p)
  let μE := commInterfererLaw p
  have mp1 := (measurePreserving_prodAssoc (rcsMeasure p) (sensingInterfererLaw p) μE).symm
  have mp2 := (MeasurePreserving.id μA).prod mp1
  have mp3 := (measurePreserving_prodAssoc μA μC μE).symm.comp mp2
  have mp4 := ((Measure.measurePreserving_swap (μ := μA) (ν := μC)).prod
    (MeasurePreserving.id μE)).comp mp3
  have mp5 := (measurePreserving_prodAssoc μC μA μE).comp mp4
  have mp6 := (MeasurePreserving.id μA).prod mp5
  have mp7 := (measurePreserving_prodAssoc μA μC (μA.prod μE)).symm.comp mp6
  have mpSel : MeasurePreserving
      (Prod.map (Prod.map (selectFading t) id) (Prod.map (selectFading t) id))
      ((μA.prod μC).prod (μA.prod μE)) ((condSensingLaw p t).prod (condCommLaw p t)) := by
    rw [condSensingLaw_def, condCommLaw_def]
    exact ((measurePreserving_selectFading p t).prod (MeasurePreserving.id μC)).prod
      ((measurePreserving_selectFading p t).prod (MeasurePreserving.id μE))
  have mpAll := mpSel.comp mp7
  let φ : SubTailOutcome p.N → (ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer)) ×
      (ℝ × (Fin (p.N - 1) → CommInterferer)) :=
    fun r ↦ ((selectFading t r.1, r.2.2.1, r.2.2.2.1), (selectFading t r.2.1, r.2.2.2.2))
  have hmp_φ : MeasurePreserving φ (subTailLaw p) ((condSensingLaw p t).prod (condCommLaw p t)) :=
    mpAll
  have hpre : {r : SubTailOutcome p.N |
      (selectFading t r.1, r.2.2.1, r.2.2.2.1) ∈ A ∧ (selectFading t r.2.1, r.2.2.2.2) ∈ B} =
      φ ⁻¹' (A ×ˢ B) :=
    rfl
  rw [hpre, hmp_φ.measureReal_preimage (hA.prod hB).nullMeasurableSet, Measure.real_def,
    Measure.prod_prod, ENNReal.toReal_mul, mul_comm]
  rfl

private lemma measurableSet_jcasEvent (p : JCASParams) (θ_c θ_s : ℝ) :
    MeasurableSet {ω : JCASOutcome p.N | commSIR p ω > θ_c ∧ sensingSIR p ω > θ_s} :=
  (measurableSet_lt measurable_const (measurable_commSIR p)).inter
    (measurableSet_lt measurable_const (measurable_sensingSIR p))

private lemma tailLaw_real_eq (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (θ_c θ_s : ℝ) :
    (tailLaw p).real
        ((fun tail : TailOutcome p.N ↦ (w₀, ε, tail)) ⁻¹'
          {ω : JCASOutcome p.N | commSIR p ω > θ_c ∧ sensingSIR p ω > θ_s}) =
      ∑ t : LinkState,
        linkProb p.α p.b t w₀ * condCommCP p w₀ ε t θ_c * condSensingCP p w₀ ε t θ_s := by
  let E : Set (JCASOutcome p.N) := {ω | commSIR p ω > θ_c ∧ sensingSIR p ω > θ_s}
  have hE_meas : MeasurableSet E := measurableSet_jcasEvent p θ_c θ_s
  let ins : TailOutcome p.N → JCASOutcome p.N := fun tail ↦ (w₀, ε, tail)
  have hins : Measurable ins := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  let S : Set (TailOutcome p.N) := ins ⁻¹' E
  have hS_meas : MeasurableSet S := hE_meas.preimage hins
  rw [tailLaw, prod_measureReal_eq_integral unitIntervalMeasure (subTailLaw p) hS_meas]
  let A : LinkState → Set (ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer)) := fun t ↦
    {q | θ_s < (misalignedGainAt p ε w₀ w₀ ^ 2 * q.1 * q.2.1 * pathLoss p t w₀ ^ 2) /
      sensingInterferenceOf p w₀ ε q.2.2}
  let B : LinkState → Set (ℝ × (Fin (p.N - 1) → CommInterferer)) := fun t ↦
    {q | θ_c < (misalignedGainAt p ε w₀ w₀ * q.1 * pathLoss p t w₀) /
      commInterferenceOf p w₀ ε q.2}
  have hA_meas : ∀ t, MeasurableSet (A t) := fun t ↦ measurableSet_condSensingSlice p w₀ ε t θ_s
  have hB_meas : ∀ t, MeasurableSet (B t) := fun t ↦ measurableSet_condCommSlice p w₀ ε t θ_c
  let joint : LinkState → Set (SubTailOutcome p.N) := fun t ↦
    {r | (selectFading t r.1, r.2.2.1, r.2.2.2.1) ∈ A t ∧
      (selectFading t r.2.1, r.2.2.2.2) ∈ B t}
  have h_u_eq : ∀ u : ℝ,
      (subTailLaw p).real ((fun r : SubTailOutcome p.N ↦ (u, r)) ⁻¹' S) =
        if u ≤ losProb p.α p.b w₀
          then (subTailLaw p).real (joint .LoS)
          else (subTailLaw p).real (joint .NLoS) := by
    intro u
    have hpre : ∀ t : LinkState, stateOfMark p.α p.b w₀ u = t →
        ((fun r : SubTailOutcome p.N ↦ (u, r)) ⁻¹' S) = joint t := by
      intro t ht
      ext r
      change (commSIR p (w₀, ε, u, r) > θ_c ∧ sensingSIR p (w₀, ε, u, r) > θ_s) ↔
        ((selectFading t r.1, r.2.2.1, r.2.2.2.1) ∈ A t ∧
          (selectFading t r.2.1, r.2.2.2.2) ∈ B t)
      rw [commSIR_def, commSignalPower_def, commInterference_eq_of,
        sensingSIR_def, sensingEchoPower_def, sensingInterference_eq_of]
      dsimp only
      rw [ht]
      exact and_comm
    by_cases hu : u ≤ losProb p.α p.b w₀
    · have hst : stateOfMark p.α p.b w₀ u = .LoS :=
        (stateOfMark_def p.α p.b w₀ u).trans (ite_eq_left_iff.mpr fun h ↦ absurd hu h)
      rw [ite_eq_left hu, hpre .LoS hst]
    · have hst : stateOfMark p.α p.b w₀ u = .NLoS :=
        (stateOfMark_def p.α p.b w₀ u).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hu)
      rw [ite_eq_right hu, hpre .NLoS hst]
  simp_rw [h_u_eq]
  rw [integral_unitIntervalMeasure_ite (losProb_pos p.hα p.b w₀).le
    (losProb_lt_one p.hα p.b w₀).le,
    subTailLaw_real_inter p .LoS (hA_meas .LoS) (hB_meas .LoS),
    subTailLaw_real_inter p .NLoS (hA_meas .NLoS) (hB_meas .NLoS)]
  have huniv : (Finset.univ : Finset LinkState) = {.LoS, .NLoS} := by
    ext t; cases t <;> simp
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [linkProb_LoS, linkProb_NLoS, nlosProb_def, condCommCP_def, condSensingCP_def]
  change (condCommLaw p .LoS).real (B .LoS) * (condSensingLaw p .LoS).real (A .LoS) *
      losProb p.α p.b w₀ +
      (condCommLaw p .NLoS).real (B .NLoS) * (condSensingLaw p .NLoS).real (A .NLoS) *
      (1 - losProb p.α p.b w₀) =
    losProb p.α p.b w₀ * (condCommLaw p .LoS).real (B .LoS) *
      (condSensingLaw p .LoS).real (A .LoS) +
      (1 - losProb p.α p.b w₀) * (condCommLaw p .NLoS).real (B .NLoS) *
      (condSensingLaw p .NLoS).real (A .NLoS)
  ring

/-- Theorem 1 (measure form, `main_v2.tex:302-312`, Appendix B): for `θ_c ≥ 0` and `θ_s ≥ 0`,
`jcasCoverageProb p θ_c θ_s` equals the iterated expectation over `corridorMeasure` and
`misalignmentMeasure` of the state-averaged product `P_t(w_0) P_c(θ_c | w_0, ε, t)
P_s(θ_s | w_0, ε, t)`. -/
theorem theorem1_jcasCoverageProb_measure (p : JCASParams) {θ_c θ_s : ℝ}
    (hθc : 0 ≤ θ_c) (hθs : 0 ≤ θ_s) :
    jcasCoverageProb p θ_c θ_s =
      ∫ w₀, ∫ ε,
        (∑ t : LinkState,
          linkProb p.α p.b t w₀ * prop2CommCP p w₀ ε t θ_c * prop1SensingCP p w₀ ε t θ_s)
      ∂misalignmentMeasure p ∂corridorMeasure p.L p.R p.h := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  let E : Set (JCASOutcome p.N) := {ω | commSIR p ω > θ_c ∧ sensingSIR p ω > θ_s}
  have hE_meas : MeasurableSet E := measurableSet_jcasEvent p θ_c θ_s
  let μ_w := corridorMeasure p.L p.R p.h
  let μ_ε := misalignmentMeasure p
  let e := (MeasurableEquiv.prodAssoc (α := Vec3) (β := ℝ × ℝ) (γ := TailOutcome p.N)).symm
  have he_mp : MeasurePreserving e (μ_w.prod (μ_ε.prod (tailLaw p)))
      ((μ_w.prod μ_ε).prod (tailLaw p)) :=
    (measurePreserving_prodAssoc μ_w μ_ε (tailLaw p)).symm
  have hjcas_eq : jcasMeasure p = μ_w.prod (μ_ε.prod (tailLaw p)) := by
    rw [jcasMeasure_def, tailLaw, subTailLaw, sensingInterfererLaw_def, commInterfererLaw_def]
  have hpre_meas : MeasurableSet (e.symm ⁻¹' E) := hE_meas.preimage e.symm.measurable
  have hg_meas : Measurable fun q : Vec3 × (ℝ × ℝ) ↦
      (tailLaw p).real ((fun tail : TailOutcome p.N ↦ (q.1, q.2, tail)) ⁻¹' E) := by
    change Measurable fun q : Vec3 × (ℝ × ℝ) ↦
      (tailLaw p).real ((fun tail : TailOutcome p.N ↦ (q, tail)) ⁻¹' (e.symm ⁻¹' E))
    exact measurable_prod_slice_real (tailLaw p) hpre_meas
  have hg_int : Integrable (fun q : Vec3 × (ℝ × ℝ) ↦
      (tailLaw p).real ((fun tail : TailOutcome p.N ↦ (q.1, q.2, tail)) ⁻¹' E))
      (μ_w.prod μ_ε) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [jcasCoverageProb_def, hjcas_eq, ← he_mp.symm.measureReal_preimage hE_meas.nullMeasurableSet,
    prod_measureReal_eq_integral (μ_w.prod μ_ε) (tailLaw p) hpre_meas]
  have hslice_eq : (fun q : Vec3 × (ℝ × ℝ) ↦
      (tailLaw p).real ((fun tail ↦ (q, tail)) ⁻¹' (e.symm ⁻¹' E))) =
      fun q ↦ (tailLaw p).real ((fun tail ↦ (q.1, q.2, tail)) ⁻¹' E) :=
    rfl
  rw [hslice_eq, integral_prod _ hg_int]
  have h_congr_in : ∀ w₀ ε,
      (tailLaw p).real ((fun tail : TailOutcome p.N ↦ (w₀, ε, tail)) ⁻¹' E) =
        ∑ t : LinkState,
          linkProb p.α p.b t w₀ * condCommCP p w₀ ε t θ_c * condSensingCP p w₀ ε t θ_s :=
    fun w₀ ε ↦ tailLaw_real_eq p w₀ ε θ_c θ_s
  simp_rw [h_congr_in]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_corridorSet p.L p.R p.h] with w₀ hw₀
  refine integral_congr_ae (Filter.Eventually.of_forall fun ε ↦ ?_)
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [proposition2_condCommCP p hw₀ ε t hθc, proposition1_condSensingCP p hw₀ ε t hθs]

private lemma measurable_misalignmentPDF (p : JCASParams) :
    Measurable (misalignmentPDF p) := by
  let scale : (ℝ × ℝ) → (ℝ × ℝ) :=
    fun ε ↦ (ε.1 / misalignmentSigmaθ p, ε.2 / misalignmentSigmaφ p)
  have hscale : Measurable scale :=
    (measurable_fst.div_const _).prodMk (measurable_snd.div_const _)
  have hbiv : Measurable fun ε : ℝ × ℝ ↦
      bivariateStdGaussianPDF (scale ε).1 (scale ε).2 p.ρ :=
    (measurable_bivariateStdGaussianPDF p.ρ).comp hscale
  rw [funext (misalignmentPDF_def p)]
  exact measurable_const.mul hbiv

/-- Theorem 1 (`main_v2.tex:302-312`, Appendix B): for `θ_c ≥ 0` and `θ_s ≥ 0`,
`jcasCoverageProb p θ_c θ_s` equals the explicit integral over the cylindrical corridor `C(L, R)`
and the misalignment error space `ℝ²` weighted by `corridorPDF` and `misalignmentPDF`. -/
theorem theorem1_jcasCoverageProb (p : JCASParams) {θ_c θ_s : ℝ}
    (hθc : 0 ≤ θ_c) (hθs : 0 ≤ θ_s) :
    jcasCoverageProb p θ_c θ_s =
      ∫ w₀ in corridorSet p.L p.R p.h, ∫ ε : ℝ × ℝ,
        (∑ t : LinkState,
          linkProb p.α p.b t w₀ * prop2CommCP p w₀ ε t θ_c * prop1SensingCP p w₀ ε t θ_s) *
        corridorPDF p.L p.R p.h w₀ * misalignmentPDF p ε ∂volume ∂volume := by
  rw [theorem1_jcasCoverageProb_measure p hθc hθs]
  have hpdf_meas : Measurable fun ε : ℝ × ℝ ↦ ENNReal.ofReal (misalignmentPDF p ε) :=
    ENNReal.measurable_ofReal.comp (measurable_misalignmentPDF p)
  have hpdf_nn : ∀ ε : ℝ × ℝ, 0 ≤ misalignmentPDF p ε := fun ε ↦ by
    rw [misalignmentPDF_def]
    exact mul_nonneg (inv_nonneg.mpr (mul_pos (misalignmentSigmaθ_pos p)
      (misalignmentSigmaφ_pos p)).le) (bivariateStdGaussianPDF_nonneg _ _ _)
  have h_mis : ∀ w₀ : Vec3,
      (∫ ε, ∑ t : LinkState,
          linkProb p.α p.b t w₀ * prop2CommCP p w₀ ε t θ_c * prop1SensingCP p w₀ ε t θ_s
        ∂misalignmentMeasure p) =
      ∫ ε : ℝ × ℝ, misalignmentPDF p ε *
        (∑ t : LinkState,
          linkProb p.α p.b t w₀ * prop2CommCP p w₀ ε t θ_c * prop1SensingCP p w₀ ε t θ_s)
        ∂volume := fun w₀ ↦ by
    rw [misalignmentMeasure_eq_withDensity p, integral_withDensity_eq_integral_toReal_smul
      hpdf_meas (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ε ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpdf_nn ε), smul_eq_mul]
  simp_rw [h_mis]
  rw [integral_corridorMeasure_eq_setIntegral p.hL p.hR p.h, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_corridorSet p.L p.R p.h) fun w₀ hw₀ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [corridorPDF_def, Set.indicator_of_mem hw₀]
  ring

/-! ### Section 2: Non-Vacuity Witness on `defaultJCASParams` -/

private lemma measure_withDensity_ofReal_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_meas : Measurable f) {S : Set α} (hS : MeasurableSet S)
    (hμS : μ S ≠ 0) (hf_pos : ∀ x ∈ S, 0 < f x) :
    0 < (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) S := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ hμS ?_
  rw [withDensity_apply _ hS] at h0
  have h0' : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[μ.restrict S] 0 :=
    (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable).mp h0
  have h_empty : ∀ᵐ x ∂μ.restrict S, False := by
    filter_upwards [h0', ae_restrict_mem hS] with x hx hxS
    exact (ENNReal.ofReal_pos.mpr (hf_pos x hxS)).ne' hx
  simpa [Measure.restrict_apply_univ] using ae_iff.mp h_empty

private lemma gammaMeasure_Ioo_pos {a r b : ℝ} (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) :
    0 < gammaMeasure a r (Set.Ioo 0 b) := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  refine measure_withDensity_ofReal_pos (measurable_gammaPDFReal a r) measurableSet_Ioo ?_
    fun x hx ↦ gammaPDFReal_pos ha hr hx.1
  rw [Real.volume_Ioo, sub_zero]
  exact (ENNReal.ofReal_pos.mpr hb).ne'

private lemma gammaMeasure_Ioi_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    0 < gammaMeasure a r (Set.Ioi x) := by
  have hsub : Set.Ioi (max x 0) ⊆ Set.Ioi x := fun y hy ↦ (le_max_left x 0).trans_lt hy
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  refine measure_withDensity_ofReal_pos (measurable_gammaPDFReal a r) measurableSet_Ioi ?_
    fun y hy ↦ gammaPDFReal_pos ha hr ((le_max_right x 0).trans_lt hy)
  rw [Real.volume_Ioi]
  exact ENNReal.top_ne_zero

private lemma expMeasure_Ioo_pos {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    0 < expMeasure r (Set.Ioo 0 b) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]
  change 0 < (volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x)) (Set.Ioo 0 b)
  refine measure_withDensity_ofReal_pos (measurable_exponentialPDFReal r) measurableSet_Ioo ?_
    fun x hx ↦ exponentialPDFReal_pos hr hx.1
  rw [Real.volume_Ioo, sub_zero]
  exact (ENNReal.ofReal_pos.mpr hb).ne'

private lemma expMeasure_Ioi_pos {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 < expMeasure r (Set.Ioi x) := by
  have hsub : Set.Ioi (max x 0) ⊆ Set.Ioi x := fun y hy ↦ (le_max_left x 0).trans_lt hy
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [TauCeti.Probability.expMeasure_eq_withDensity]
  change 0 < (volume.withDensity fun y ↦ ENNReal.ofReal (exponentialPDFReal r y))
    (Set.Ioi (max x 0))
  refine measure_withDensity_ofReal_pos (measurable_exponentialPDFReal r) measurableSet_Ioi ?_
    fun y hy ↦ exponentialPDFReal_pos hr ((le_max_right x 0).trans_lt hy)
  rw [Real.volume_Ioi]
  exact ENNReal.top_ne_zero

private lemma default_corridor_measure_eq_one :
    corridorMeasure defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h
      (corridorSet defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h) = 1 := by
  have := isProbabilityMeasure_corridorMeasure defaultJCASParams.hL defaultJCASParams.hR
    defaultJCASParams.h
  have h0 : corridorMeasure defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h
      (corridorSet defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h)ᶜ = 0 :=
    ae_iff.mp (ae_mem_corridorSet defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h)
  have hcompl := prob_compl_eq_one_sub
    (measurableSet_corridorSet defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h).compl
    (μ := corridorMeasure defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h)
  rw [compl_compl, h0, tsub_zero] at hcompl
  exact hcompl

private lemma default_gain_ge (ε : ℝ × ℝ) (w w₀ : Vec3) :
    (1 / 1000 : ℝ) ≤ misalignedGainAt defaultJCASParams ε w w₀ := by
  have h1 := misalignedGainAt_ge defaultJCASParams ε w w₀
  have hG : defaultJCASParams.G_max = 8 := rfl
  have hS : defaultJCASParams.SLA = 30 := rfl
  have hpow : (10 : ℝ) ^ (-3 : ℝ) ≤ (10 : ℝ) ^ ((defaultJCASParams.G_max -
      defaultJCASParams.SLA) / 10) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hG, hS]; norm_num
  have hval : (10 : ℝ) ^ (-3 : ℝ) = 1 / 1000 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  linarith

private lemma default_gain_le (ε : ℝ × ℝ) (w w₀ : Vec3) :
    misalignedGainAt defaultJCASParams ε w w₀ ≤ 10 := by
  have h1 := misalignedGainAt_le defaultJCASParams ε w w₀
  have hG : defaultJCASParams.G_max = 8 := rfl
  have hpow : (10 : ℝ) ^ (defaultJCASParams.G_max / 10) ≤ (10 : ℝ) ^ (1 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hG]; norm_num
  rw [Real.rpow_one] at hpow
  linarith

private lemma default_dist_bounds {w : Vec3}
    (hw : w ∈ corridorSet defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h) :
    (95 : ℝ) ≤ euclidDist3D w ∧ euclidDist3D w ≤ 200 := by
  have hL : defaultJCASParams.L = 100 := rfl
  have hR : defaultJCASParams.R = 5 := rfl
  have hh : defaultJCASParams.h = 100 := rfl
  have hlo := height_sub_radius_le_euclidDist3D_of_mem_corridorSet defaultJCASParams.hR.le hw
  have hhi := euclidDist3D_le_of_mem_corridorSet defaultJCASParams.hL.le defaultJCASParams.hR.le
    (by linarith [defaultJCASParams.hR, defaultJCASParams.hh]) hw
  rw [hR, hh] at hlo
  norm_num at hlo
  rw [hL, hR, hh] at hhi
  have hsq : Real.sqrt ((100 / 2 : ℝ) ^ 2 + 5 ^ 2 + (100 + 5) ^ 2) ≤ 200 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact ⟨hlo, hhi.trans hsq⟩

private lemma default_pathLoss_bounds (t : LinkState) {w : Vec3}
    (hw : w ∈ corridorSet defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h) :
    (1 / (200 : ℝ) ^ 4) ≤ pathLoss defaultJCASParams t w ∧
      pathLoss defaultJCASParams t w ≤ 1 := by
  obtain ⟨h95, h200⟩ := default_dist_bounds hw
  have hd_pos : 0 < euclidDist3D w := by linarith
  have hd_ge1 : 1 ≤ euclidDist3D w := by linarith
  have hαL : defaultJCASParams.α_L = 21 / 10 := rfl
  have hαN : defaultJCASParams.α_N = 4 := rfl
  have h200_eq : (200 : ℝ) ^ (-4 : ℝ) = 1 / (200 : ℝ) ^ 4 := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, one_div]
  cases t
  · rw [pathLoss_LoS, hαL]
    refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos hd_ge1 (by norm_num)⟩
    calc
      (1 / (200 : ℝ) ^ 4) = (200 : ℝ) ^ (-4 : ℝ) := h200_eq.symm
      _ ≤ (200 : ℝ) ^ (-(21 / 10 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ euclidDist3D w ^ (-(21 / 10 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hd_pos h200 (by norm_num)
  · rw [pathLoss_NLoS, hαN]
    refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos hd_ge1 (by norm_num)⟩
    calc
      (1 / (200 : ℝ) ^ 4) = (200 : ℝ) ^ (-4 : ℝ) := h200_eq.symm
      _ ≤ euclidDist3D w ^ (-4 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hd_pos h200 (by norm_num)

private lemma selectFading_mem_Ioi {t : LinkState} {M : ℝ} {hP : ℝ × ℝ}
    (hh : hP ∈ Set.Ioi M ×ˢ Set.Ioi M) : M < selectFading t hP := by
  rcases hh with ⟨h1, h2⟩
  cases t <;> [exact h1; exact h2]

private lemma selectFading_mem_Ioo {t : LinkState} {a b : ℝ} {hP : ℝ × ℝ}
    (hh : hP ∈ Set.Ioo a b ×ˢ Set.Ioo a b) : a < selectFading t hP ∧ selectFading t hP < b := by
  rcases hh with ⟨h1, h2⟩
  cases t <;> [exact h1; exact h2]

private lemma defaultJCASParams_coverageProb_pos :
    0 < jcasCoverageProb defaultJCASParams 1 1 := by
  let p := defaultJCASParams
  have hN : p.N - 1 = 9 := rfl
  have _ : Nonempty (Fin (p.N - 1)) := ⟨⟨0, by norm_num [hN]⟩⟩
  let M : ℝ := (10 : ℝ) ^ 28
  let corS := corridorSet p.L p.R p.h
  let boxM : Set (ℝ × ℝ) := Set.Ioi M ×ˢ Set.Ioi M
  let sensIntSet : Set SensingInterferer :=
    corS ×ˢ Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  let commIntSet : Set CommInterferer :=
    corS ×ˢ Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
  let C : Set (JCASOutcome p.N) :=
    corS ×ˢ Set.univ ×ˢ Set.univ ×ˢ boxM ×ˢ boxM ×ˢ Set.Ioi (1 : ℝ) ×ˢ
      (Set.univ.pi fun _ : Fin (p.N - 1) ↦ sensIntSet) ×ˢ
      (Set.univ.pi fun _ : Fin (p.N - 1) ↦ commIntSet)
  have hC_sub : C ⊆ {ω : JCASOutcome p.N | commSIR p ω > 1 ∧ sensingSIR p ω > 1} := by
    intro ω hω
    rcases hω with ⟨hw₀, -, -, hh0s, hh0c, hσ₀, hΦs, hΦc⟩
    rw [Set.mem_Ioi] at hσ₀
    let t₀ := stateOfMark p.α p.b ω.1 ω.2.2.1
    have hg₀ := default_gain_ge ω.2.1 ω.1 ω.1
    have hl₀ := (default_pathLoss_bounds t₀ hw₀).1
    have hf_s0 : M < selectFading t₀ ω.2.2.2.1 := selectFading_mem_Ioi hh0s
    have hf_c0 : M < selectFading t₀ ω.2.2.2.2.1 := selectFading_mem_Ioi hh0c
    have hM_pos : 0 < M := by positivity
    have hS0_gt : (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) * M < commSignalPower p ω := by
      rw [commSignalPower_def]
      change (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) * M <
        misalignedGainAt p ω.2.1 ω.1 ω.1 * selectFading t₀ ω.2.2.2.2.1 * pathLoss p t₀ ω.1
      have hgl : (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) ≤
          misalignedGainAt p ω.2.1 ω.1 ω.1 * pathLoss p t₀ ω.1 := by nlinarith
      calc
        (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) * M
          < (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) * selectFading t₀ ω.2.2.2.2.1 :=
            mul_lt_mul_of_pos_left hf_c0 (by positivity)
        _ ≤ misalignedGainAt p ω.2.1 ω.1 ω.1 * pathLoss p t₀ ω.1 *
              selectFading t₀ ω.2.2.2.2.1 :=
            mul_le_mul_of_nonneg_right hgl (hM_pos.trans hf_c0).le
        _ = misalignedGainAt p ω.2.1 ω.1 ω.1 * selectFading t₀ ω.2.2.2.2.1 *
              pathLoss p t₀ ω.1 := by ring
    have hPe_gt : (1 / 1000 : ℝ) ^ 2 * (1 / (200 : ℝ) ^ 4) ^ 2 * M < sensingEchoPower p ω := by
      rw [sensingEchoPower_def]
      change (1 / 1000 : ℝ) ^ 2 * (1 / (200 : ℝ) ^ 4) ^ 2 * M <
        misalignedGainAt p ω.2.1 ω.1 ω.1 ^ 2 * selectFading t₀ ω.2.2.2.1 *
          ω.2.2.2.2.2.1 * pathLoss p t₀ ω.1 ^ 2
      have hg2 : (1 / 1000 : ℝ) ^ 2 ≤ misalignedGainAt p ω.2.1 ω.1 ω.1 ^ 2 := by nlinarith
      have hl2 : (1 / (200 : ℝ) ^ 4) ^ 2 ≤ pathLoss p t₀ ω.1 ^ 2 := by nlinarith
      have hgl2 : (1 / 1000 : ℝ) ^ 2 * (1 / (200 : ℝ) ^ 4) ^ 2 ≤
          misalignedGainAt p ω.2.1 ω.1 ω.1 ^ 2 * pathLoss p t₀ ω.1 ^ 2 := by
        nlinarith [sq_nonneg (misalignedGainAt p ω.2.1 ω.1 ω.1), sq_nonneg (pathLoss p t₀ ω.1)]
      have hfsig : M < selectFading t₀ ω.2.2.2.1 * ω.2.2.2.2.2.1 := by nlinarith
      calc
        (1 / 1000 : ℝ) ^ 2 * (1 / (200 : ℝ) ^ 4) ^ 2 * M
          < (1 / 1000 : ℝ) ^ 2 * (1 / (200 : ℝ) ^ 4) ^ 2 *
              (selectFading t₀ ω.2.2.2.1 * ω.2.2.2.2.2.1) :=
            mul_lt_mul_of_pos_left hfsig (by positivity)
        _ ≤ misalignedGainAt p ω.2.1 ω.1 ω.1 ^ 2 * pathLoss p t₀ ω.1 ^ 2 *
              (selectFading t₀ ω.2.2.2.1 * ω.2.2.2.2.2.1) :=
            mul_le_mul_of_nonneg_right hgl2 (hM_pos.trans hfsig).le
        _ = misalignedGainAt p ω.2.1 ω.1 ω.1 ^ 2 * selectFading t₀ ω.2.2.2.1 *
              ω.2.2.2.2.2.1 * pathLoss p t₀ ω.1 ^ 2 := by ring
    have hIc_bounds : 0 < commInterference p ω ∧ commInterference p ω < 90 := by
      have hterm : ∀ i : Fin (p.N - 1),
          0 < commInterfTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.2 i) ∧
          commInterfTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.2 i) < 10 := fun i ↦ by
        obtain ⟨hwi, -, hhi⟩ := hΦc i (Set.mem_univ i)
        let ti := stateOfMark p.α p.b (ω.2.2.2.2.2.2.2 i).1 (ω.2.2.2.2.2.2.2 i).2.1
        have hfi : 0 < selectFading ti (ω.2.2.2.2.2.2.2 i).2.2 ∧
            selectFading ti (ω.2.2.2.2.2.2.2 i).2.2 < 1 := selectFading_mem_Ioo hhi
        have hgi_pos := misalignedGainAt_pos p ω.2.1 (ω.2.2.2.2.2.2.2 i).1 ω.1
        have hgi_le := default_gain_le ω.2.1 (ω.2.2.2.2.2.2.2 i).1 ω.1
        have hli_pos := pathLoss_pos p ti hwi
        have hli_le := (default_pathLoss_bounds ti hwi).2
        rw [commInterfTerm_def]; dsimp only
        have hgf : misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.2 i).1 ω.1 *
            selectFading ti (ω.2.2.2.2.2.2.2 i).2.2 < 10 := by nlinarith
        exact ⟨mul_pos (mul_pos hgi_pos hfi.1) hli_pos, by nlinarith⟩
      rw [commInterference_def]
      refine ⟨Finset.sum_pos (fun i _ ↦ (hterm i).1) Finset.univ_nonempty, ?_⟩
      calc
        ∑ i : Fin (p.N - 1), commInterfTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.2 i)
          < ∑ _i : Fin (p.N - 1), (10 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ (hterm i).2
        _ = 90 := by norm_num [hN]
    have hIs_bounds : 0 < sensingInterference p ω ∧ sensingInterference p ω < 900 := by
      have hterm : ∀ i : Fin (p.N - 1),
          0 < sensingClutterTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.1 i) ∧
          sensingClutterTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.1 i) < 100 := fun i ↦ by
        obtain ⟨hwi, -, hhi, hσi⟩ := hΦs i (Set.mem_univ i)
        let ti := stateOfMark p.α p.b (ω.2.2.2.2.2.2.1 i).1 (ω.2.2.2.2.2.2.1 i).2.1
        have hfi : 0 < selectFading ti (ω.2.2.2.2.2.2.1 i).2.2.1 ∧
            selectFading ti (ω.2.2.2.2.2.2.1 i).2.2.1 < 1 := selectFading_mem_Ioo hhi
        have hgi_pos := misalignedGainAt_pos p ω.2.1 (ω.2.2.2.2.2.2.1 i).1 ω.1
        have hgi_le := default_gain_le ω.2.1 (ω.2.2.2.2.2.2.1 i).1 ω.1
        have hli_pos := pathLoss_pos p ti hwi
        have hli_le := (default_pathLoss_bounds ti hwi).2
        rw [sensingClutterTerm_def]; dsimp only
        have hg2 : misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.1 i).1 ω.1 ^ 2 ≤ 100 := by nlinarith
        have hgf : misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.1 i).1 ω.1 ^ 2 *
            selectFading ti (ω.2.2.2.2.2.2.1 i).2.2.1 < 100 := by nlinarith
        have hgfσ : misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.1 i).1 ω.1 ^ 2 *
            selectFading ti (ω.2.2.2.2.2.2.1 i).2.2.1 * (ω.2.2.2.2.2.2.1 i).2.2.2 < 100 := by
          nlinarith [hσi.1, hσi.2, hfi.1, sq_nonneg (misalignedGainAt p ω.2.1
            (ω.2.2.2.2.2.2.1 i).1 ω.1)]
        have hl2 : pathLoss p ti (ω.2.2.2.2.2.2.1 i).1 ^ 2 ≤ 1 := by nlinarith
        have hpos_prod : 0 ≤ misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.1 i).1 ω.1 ^ 2 *
            selectFading ti (ω.2.2.2.2.2.2.1 i).2.2.1 * (ω.2.2.2.2.2.2.1 i).2.2.2 :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hfi.1.le) hσi.1.le
        have hprod_lt : misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.1 i).1 ω.1 ^ 2 *
            selectFading ti (ω.2.2.2.2.2.2.1 i).2.2.1 * (ω.2.2.2.2.2.2.1 i).2.2.2 *
            pathLoss p ti (ω.2.2.2.2.2.2.1 i).1 ^ 2 < 100 := by
          calc
            _ ≤ misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.1 i).1 ω.1 ^ 2 *
                  selectFading ti (ω.2.2.2.2.2.2.1 i).2.2.1 * (ω.2.2.2.2.2.2.1 i).2.2.2 * 1 :=
                mul_le_mul_of_nonneg_left hl2 hpos_prod
            _ < 100 := by linarith
        exact ⟨mul_pos (mul_pos (mul_pos (sq_pos_of_pos hgi_pos) hfi.1) hσi.1)
            (sq_pos_of_pos hli_pos), hprod_lt⟩
      rw [sensingInterference_def]
      refine ⟨Finset.sum_pos (fun i _ ↦ (hterm i).1) Finset.univ_nonempty, ?_⟩
      calc
        ∑ i : Fin (p.N - 1), sensingClutterTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.1 i)
          < ∑ _i : Fin (p.N - 1), (100 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ (hterm i).2
        _ = 900 := by norm_num [hN]
    refine ⟨?_, ?_⟩
    · rw [commSIR_def, gt_iff_lt, lt_div_iff₀ hIc_bounds.1, one_mul]
      calc
        commInterference p ω < 90 := hIc_bounds.2
        _ ≤ (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) * M := by dsimp [M]; norm_num
        _ < commSignalPower p ω := hS0_gt
    · rw [sensingSIR_def, gt_iff_lt, lt_div_iff₀ hIs_bounds.1, one_mul]
      calc
        sensingInterference p ω < 900 := hIs_bounds.2
        _ ≤ (1 / 1000 : ℝ) ^ 2 * (1 / (200 : ℝ) ^ 4) ^ 2 * M := by dsimp [M]; norm_num
        _ < sensingEchoPower p ω := hPe_gt
  have hC_pos : 0 < (jcasMeasure p).real C := by
    have _ := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
    have hfad_Ioi : ∀ t, fadingMeasure p t (Set.Ioi M) ≠ 0 := fun t ↦ by
      rw [fadingMeasure_def]
      exact (gammaMeasure_Ioi_pos (nakagamiShape_pos p t) (nakagamiShape_pos p t) M).ne'
    have hfad_Ioo : ∀ t, fadingMeasure p t (Set.Ioo 0 1) ≠ 0 := fun t ↦ by
      rw [fadingMeasure_def]
      exact (gammaMeasure_Ioo_pos (nakagamiShape_pos p t) (nakagamiShape_pos p t)
        zero_lt_one).ne'
    have hrcs_Ioi : rcsMeasure p (Set.Ioi 1) ≠ 0 := by
      rw [rcsMeasure_def]; exact (expMeasure_Ioi_pos (inv_pos.mpr p.hσ) 1).ne'
    have hrcs_Ioo : rcsMeasure p (Set.Ioo 0 1) ≠ 0 := by
      rw [rcsMeasure_def]; exact (expMeasure_Ioo_pos (inv_pos.mpr p.hσ) zero_lt_one).ne'
    have hboxM_ne : fadingPairMeasure p boxM ≠ 0 := by
      rw [fadingPairMeasure_def, Measure.prod_prod]
      exact mul_ne_zero (hfad_Ioi .LoS) (hfad_Ioi .NLoS)
    have hsensInt_ne : sensingInterfererMeasure p sensIntSet ≠ 0 := by
      rw [sensingInterfererMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        fadingPairMeasure_def, Measure.prod_prod, default_corridor_measure_eq_one,
        measure_univ, one_mul, one_mul]
      exact mul_ne_zero (mul_ne_zero (hfad_Ioo .LoS) (hfad_Ioo .NLoS)) hrcs_Ioo
    have hcommInt_ne : commInterfererMeasure p commIntSet ≠ 0 := by
      rw [commInterfererMeasure_def, Measure.prod_prod, Measure.prod_prod,
        fadingPairMeasure_def, Measure.prod_prod, default_corridor_measure_eq_one,
        measure_univ, one_mul, one_mul]
      exact mul_ne_zero (hfad_Ioo .LoS) (hfad_Ioo .NLoS)
    have hC_ne : jcasMeasure p C ≠ 0 := by
      rw [jcasMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        Measure.pi_pi, Measure.pi_pi, Finset.prod_const, Finset.prod_const,
        default_corridor_measure_eq_one, measure_univ, measure_univ, one_mul, one_mul, one_mul]
      exact mul_ne_zero hboxM_ne (mul_ne_zero hboxM_ne (mul_ne_zero hrcs_Ioi
        (mul_ne_zero (pow_ne_zero _ hsensInt_ne) (pow_ne_zero _ hcommInt_ne))))
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hC_ne (measure_ne_top _ _)
  rw [jcasCoverageProb_def]
  exact lt_of_lt_of_le hC_pos (measureReal_mono hC_sub)

private lemma defaultJCASParams_coverageProb_lt_one :
    jcasCoverageProb defaultJCASParams 1 1 < 1 := by
  let p := defaultJCASParams
  have hN : p.N - 1 = 9 := rfl
  let i0 : Fin (p.N - 1) := ⟨0, by norm_num [hN]⟩
  let δ : ℝ := 1 / (10 : ℝ) ^ 16
  have hδ : 0 < δ := by positivity
  let corS := corridorSet p.L p.R p.h
  let boxδ : Set (ℝ × ℝ) := Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ
  let commIntSet : Set CommInterferer :=
    corS ×ˢ Set.univ ×ˢ (Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (1 : ℝ))
  let F : Set (JCASOutcome p.N) :=
    corS ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ boxδ ×ˢ Set.univ ×ˢ Set.univ ×ˢ
      (Set.univ.pi fun _ : Fin (p.N - 1) ↦ commIntSet)
  have hcor_meas : MeasurableSet corS := measurableSet_corridorSet p.L p.R p.h
  have hcommInt_meas : MeasurableSet commIntSet := hcor_meas.prod
    (MeasurableSet.univ.prod (measurableSet_Ioi.prod measurableSet_Ioi))
  have hF_meas : MeasurableSet F := hcor_meas.prod (MeasurableSet.univ.prod
    (MeasurableSet.univ.prod (MeasurableSet.univ.prod
      ((measurableSet_Ioo.prod measurableSet_Ioo).prod (MeasurableSet.univ.prod
        (MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ ↦ hcommInt_meas)))))))
  let E : Set (JCASOutcome p.N) := {ω | commSIR p ω > 1 ∧ sensingSIR p ω > 1}
  have hE_sub : E ⊆ Fᶜ := by
    intro ω hωE hωF
    rcases hωF with ⟨hw₀, -, -, -, hh0c, -, -, hΦc⟩
    let t₀ := stateOfMark p.α p.b ω.1 ω.2.2.1
    have hf_c0 : 0 < selectFading t₀ ω.2.2.2.2.1 ∧ selectFading t₀ ω.2.2.2.2.1 < δ :=
      selectFading_mem_Ioo hh0c
    have hg₀ := default_gain_le ω.2.1 ω.1 ω.1
    have hl₀ := (default_pathLoss_bounds t₀ hw₀).2
    have hS0_le : commSignalPower p ω ≤ 10 * δ := by
      rw [commSignalPower_def]
      change misalignedGainAt p ω.2.1 ω.1 ω.1 * selectFading t₀ ω.2.2.2.2.1 * pathLoss p t₀ ω.1 ≤
        10 * δ
      have h1 : misalignedGainAt p ω.2.1 ω.1 ω.1 * selectFading t₀ ω.2.2.2.2.1 ≤ 10 * δ := by
        nlinarith [hf_c0.1, hf_c0.2, misalignedGainAt_pos p ω.2.1 ω.1 ω.1]
      have h2 := pathLoss_pos p t₀ hw₀
      nlinarith
    have hterm_ge : ∀ i : Fin (p.N - 1),
        (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) < commInterfTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.2 i) :=
      fun i ↦ by
        obtain ⟨hwi, -, hhi⟩ := hΦc i (Set.mem_univ i)
        let ti := stateOfMark p.α p.b (ω.2.2.2.2.2.2.2 i).1 (ω.2.2.2.2.2.2.2 i).2.1
        have hfi : 1 < selectFading ti (ω.2.2.2.2.2.2.2 i).2.2 := selectFading_mem_Ioi hhi
        have hgi := default_gain_ge ω.2.1 (ω.2.2.2.2.2.2.2 i).1 ω.1
        have hli := (default_pathLoss_bounds ti hwi).1
        rw [commInterfTerm_def]; dsimp only
        have hgl : (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) ≤
            misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.2 i).1 ω.1 *
              pathLoss p ti (ω.2.2.2.2.2.2.2 i).1 := by
          have hgi_pos : 0 ≤ misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.2 i).1 ω.1 := by linarith
          have hli_pos : 0 ≤ pathLoss p ti (ω.2.2.2.2.2.2.2 i).1 := by linarith
          nlinarith
        calc
          (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4)
            < (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) *
                selectFading ti (ω.2.2.2.2.2.2.2 i).2.2 :=
              lt_mul_of_one_lt_right (by positivity) hfi
          _ ≤ misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.2 i).1 ω.1 *
                pathLoss p ti (ω.2.2.2.2.2.2.2 i).1 *
                selectFading ti (ω.2.2.2.2.2.2.2 i).2.2 :=
              mul_le_mul_of_nonneg_right hgl (by linarith)
          _ = misalignedGainAt p ω.2.1 (ω.2.2.2.2.2.2.2 i).1 ω.1 *
                selectFading ti (ω.2.2.2.2.2.2.2 i).2.2 *
                pathLoss p ti (ω.2.2.2.2.2.2.2 i).1 := by ring
    have hIc_ge : (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) < commInterference p ω := by
      rw [commInterference_def]
      have hnonneg : ∀ i : Fin (p.N - 1),
          0 ≤ commInterfTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.2 i) := fun i ↦
        ((by positivity : (0 : ℝ) ≤ (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4)).trans
          (hterm_ge i).le)
      exact lt_of_lt_of_le (hterm_ge i0)
        (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i0))
    have hIc_pos : 0 < commInterference p ω :=
      lt_trans (by positivity) hIc_ge
    have hSIR_le : commSIR p ω ≤ 1 := by
      rw [commSIR_def, div_le_one hIc_pos]
      calc
        commSignalPower p ω ≤ 10 * δ := hS0_le
        _ ≤ (1 / 1000 : ℝ) * (1 / (200 : ℝ) ^ 4) := by dsimp [δ]; norm_num
        _ ≤ commInterference p ω := hIc_ge.le
    linarith [hωE.1]
  have hF_pos : 0 < (jcasMeasure p).real F := by
    have _ := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
    have hfad_Ioo : ∀ t, fadingMeasure p t (Set.Ioo 0 δ) ≠ 0 := fun t ↦ by
      rw [fadingMeasure_def]
      exact (gammaMeasure_Ioo_pos (nakagamiShape_pos p t) (nakagamiShape_pos p t) hδ).ne'
    have hfad_Ioi : ∀ t, fadingMeasure p t (Set.Ioi 1) ≠ 0 := fun t ↦ by
      rw [fadingMeasure_def]
      exact (gammaMeasure_Ioi_pos (nakagamiShape_pos p t) (nakagamiShape_pos p t) 1).ne'
    have hboxδ_ne : fadingPairMeasure p boxδ ≠ 0 := by
      rw [fadingPairMeasure_def, Measure.prod_prod]
      exact mul_ne_zero (hfad_Ioo .LoS) (hfad_Ioo .NLoS)
    have hcommInt_ne : commInterfererMeasure p commIntSet ≠ 0 := by
      rw [commInterfererMeasure_def, Measure.prod_prod, Measure.prod_prod,
        fadingPairMeasure_def, Measure.prod_prod, default_corridor_measure_eq_one,
        measure_univ, one_mul, one_mul]
      exact mul_ne_zero (hfad_Ioi .LoS) (hfad_Ioi .NLoS)
    have hF_ne : jcasMeasure p F ≠ 0 := by
      rw [jcasMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        Measure.pi_pi, Finset.prod_const, default_corridor_measure_eq_one]
      simp only [measure_univ, one_mul]
      exact mul_ne_zero hboxδ_ne (pow_ne_zero _ hcommInt_ne)
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hF_ne (measure_ne_top _ _)
  rw [jcasCoverageProb_def]
  calc
    (jcasMeasure p).real E ≤ (jcasMeasure p).real Fᶜ := measureReal_mono hE_sub
    _ = 1 - (jcasMeasure p).real F := probReal_compl_eq_one_sub hF_meas
    _ < 1 := by linarith

/-- Genuine-domain non-vacuity and non-degeneracy check: under `defaultJCASParams` at
`θ_c = θ_s = 1`, the joint JCAS coverage probability lies strictly in `(0, 1)`. -/
theorem defaultJCASParams_coverageProb_nonvacuous :
    0 < jcasCoverageProb defaultJCASParams 1 1 ∧
      jcasCoverageProb defaultJCASParams 1 1 < 1 :=
  ⟨defaultJCASParams_coverageProb_pos, defaultJCASParams_coverageProb_lt_one⟩

end

end

end Papers.arxiv_2610_01368

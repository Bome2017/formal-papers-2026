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
public import Papers.arxiv_2610_01368.ErlangDifferentiation
public import Papers.arxiv_2610_01368.LaplaceTransforms
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Conditional Sensing and Communication Coverage Probabilities (Propositions 1 and 2)

This module defines the conditional probability laws and coverage probabilities conditioned on the
tracked UAV-UE location `w_0`, beam misalignment error `ε`, and link state `t ∈ {LoS, NLoS}`, and
proves:

* **Proposition 1** (`prop1SensingS0`, `prop1SensingCP`, `proposition1_condSensingCP`):
  Closed-form conditional sensing coverage probability `P_s(θ_s | w_0, ε, t)` averaged over the
  Swerling I target RCS `σ_0 ~ Exp(1 / σ̄)`.
* **Repaired Proposition 2** (`prop2CommS0`, `prop2CommCP`, `proposition2_condCommCP`):
  Closed-form conditional uplink communication coverage probability `P_c(θ_c | w_0, ε, t)`
  consistent with the linear antenna gain and path-loss exponents in eq. (4).
-/

namespace Papers.arxiv_2610_01368

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

noncomputable section

/-! ### Section 1: Conditional Coverage Probabilities and Product-Slice Helpers -/

/-- Conditional probability law of the sensing sub-model `(h_0^s, σ_0, Φ^!)` given `(w_0, ε, t)`. -/
@[expose] def condSensingLaw (p : JCASParams) (t : LinkState) :
    Measure (ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer)) :=
  (fadingMeasure p t).prod ((rcsMeasure p).prod (sensingInterfererLaw p))

theorem condSensingLaw_def (p : JCASParams) (t : LinkState) :
    condSensingLaw p t =
      (fadingMeasure p t).prod ((rcsMeasure p).prod (sensingInterfererLaw p)) :=
  rfl

instance isProbabilityMeasure_condSensingLaw (p : JCASParams) (t : LinkState) :
    IsProbabilityMeasure (condSensingLaw p t) := by
  rw [condSensingLaw_def]
  infer_instance

/-- Conditional sensing coverage probability `P_s(θ_s | w_0, ε, t)` (Section III-A). -/
@[expose] def condSensingCP (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_s : ℝ) : ℝ :=
  (condSensingLaw p t).real
    {q | θ_s < (misalignedGainAt p ε w₀ w₀ ^ 2 * q.1 * q.2.1 * pathLoss p t w₀ ^ 2) /
      sensingInterferenceOf p w₀ ε q.2.2}

theorem condSensingCP_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_s : ℝ) :
    condSensingCP p w₀ ε t θ_s =
      (condSensingLaw p t).real
        {q | θ_s < (misalignedGainAt p ε w₀ w₀ ^ 2 * q.1 * q.2.1 * pathLoss p t w₀ ^ 2) /
          sensingInterferenceOf p w₀ ε q.2.2} :=
  rfl

/-- Nonnegativity of `condSensingCP`. -/
theorem condSensingCP_nonneg (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_s : ℝ) : 0 ≤ condSensingCP p w₀ ε t θ_s :=
  measureReal_nonneg

/-- Unit upper bound `condSensingCP ≤ 1`. -/
theorem condSensingCP_le_one (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_s : ℝ) : condSensingCP p w₀ ε t θ_s ≤ 1 :=
  measureReal_le_one

/-- Conditional probability law of the communication sub-model `(h_0^c, Φ^{!!})`
given `(w_0, ε, t)`. -/
@[expose] def condCommLaw (p : JCASParams) (t : LinkState) :
    Measure (ℝ × (Fin (p.N - 1) → CommInterferer)) :=
  (fadingMeasure p t).prod (commInterfererLaw p)

theorem condCommLaw_def (p : JCASParams) (t : LinkState) :
    condCommLaw p t = (fadingMeasure p t).prod (commInterfererLaw p) :=
  rfl

instance isProbabilityMeasure_condCommLaw (p : JCASParams) (t : LinkState) :
    IsProbabilityMeasure (condCommLaw p t) := by
  rw [condCommLaw_def]
  infer_instance

/-- Conditional uplink communication coverage probability `P_c(θ_c | w_0, ε, t)`
(Section III-B). -/
@[expose] def condCommCP (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_c : ℝ) : ℝ :=
  (condCommLaw p t).real
    {q | θ_c < (misalignedGainAt p ε w₀ w₀ * q.1 * pathLoss p t w₀) /
      commInterferenceOf p w₀ ε q.2}

theorem condCommCP_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_c : ℝ) :
    condCommCP p w₀ ε t θ_c =
      (condCommLaw p t).real
        {q | θ_c < (misalignedGainAt p ε w₀ w₀ * q.1 * pathLoss p t w₀) /
          commInterferenceOf p w₀ ε q.2} :=
  rfl

/-- Nonnegativity of `condCommCP`. -/
theorem condCommCP_nonneg (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_c : ℝ) : 0 ≤ condCommCP p w₀ ε t θ_c :=
  measureReal_nonneg

/-- Unit upper bound `condCommCP ≤ 1`. -/
theorem condCommCP_le_one (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_c : ℝ) : condCommCP p w₀ ε t θ_c ≤ 1 :=
  measureReal_le_one

/-- Measurability of the real slice probability `x ↦ ν.real {y | (x, y) ∈ S}` for a finite
measure `ν`. -/
theorem measurable_prod_slice_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [IsFiniteMeasure ν] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable fun x : α ↦ ν.real ((fun y : β ↦ (x, y)) ⁻¹' S) := by
  have h : (fun x : α ↦ ν.real ((fun y : β ↦ (x, y)) ⁻¹' S)) =
      fun x : α ↦ (∫⁻ y : β, S.indicator (1 : α × β → ℝ≥0∞) (x, y) ∂ν).toReal := by
    ext x
    have hx : MeasurableSet ((fun y : β ↦ (x, y)) ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.real_def, ← lintegral_indicator_one hx]
    congr 1
  rw [h]
  exact ENNReal.measurable_toReal.comp
    (Measurable.lintegral_prod_right' (measurable_const.indicator hS))

/-- Fubini disintegration of `(μ.prod ν).real S` for probability measures `μ`, `ν`. -/
theorem prod_measureReal_eq_integral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x : α, ν.real ((fun y : β ↦ (x, y)) ⁻¹' S) ∂μ := by
  let f : α → ℝ := fun x ↦ ν.real ((fun y : β ↦ (x, y)) ⁻¹' S)
  have hf_meas : Measurable f := measurable_prod_slice_real ν hS
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [Measure.real_def, Measure.prod_apply hS]
  have hcongr : (fun x ↦ ν (Prod.mk x ⁻¹' S)) = fun x ↦ ENNReal.ofReal (f x) := by
    ext x
    simp only [f, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  rw [hcongr, ← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hf_int.aestronglyMeasurable]

private lemma measurable_sensingInterferenceOf_prod (p : JCASParams) :
    Measurable fun q : (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → SensingInterferer) ↦
      sensingInterferenceOf p q.1.1 q.1.2 q.2 := by
  rw [show (fun q : (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → SensingInterferer) ↦
        sensingInterferenceOf p q.1.1 q.1.2 q.2) =
      fun q ↦ ∑ i : Fin (p.N - 1), sensingClutterTerm p q.1.1 q.1.2 (q.2 i) from
    funext fun q ↦ sensingInterferenceOf_def p q.1.1 q.1.2 q.2]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  let proj : (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → SensingInterferer) →
      Vec3 × (ℝ × ℝ) × SensingInterferer := fun q ↦ (q.1.1, q.1.2, q.2 i)
  have hproj : Measurable proj :=
    measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let base : Vec3 × (ℝ × ℝ) × SensingInterferer → ℝ :=
    fun r ↦ sensingClutterTerm p r.1 r.2.1 r.2.2
  change Measurable (base ∘ proj)
  exact (measurable_sensingClutterTerm p).comp hproj

private lemma measurable_commInterferenceOf_prod (p : JCASParams) :
    Measurable fun q : (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → CommInterferer) ↦
      commInterferenceOf p q.1.1 q.1.2 q.2 := by
  rw [show (fun q : (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → CommInterferer) ↦
        commInterferenceOf p q.1.1 q.1.2 q.2) =
      fun q ↦ ∑ i : Fin (p.N - 1), commInterfTerm p q.1.1 q.1.2 (q.2 i) from
    funext fun q ↦ commInterferenceOf_def p q.1.1 q.1.2 q.2]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  let proj : (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → CommInterferer) →
      Vec3 × (ℝ × ℝ) × CommInterferer := fun q ↦ (q.1.1, q.1.2, q.2 i)
  have hproj : Measurable proj :=
    measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let base : Vec3 × (ℝ × ℝ) × CommInterferer → ℝ :=
    fun r ↦ commInterfTerm p r.1 r.2.1 r.2.2
  change Measurable (base ∘ proj)
  exact (measurable_commInterfTerm p).comp hproj

private lemma measurableSet_condSensingEvent (p : JCASParams) (t : LinkState) (θ_s : ℝ) :
    MeasurableSet
      {z : (Vec3 × (ℝ × ℝ)) × (ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer)) |
        θ_s < (misalignedGainAt p z.1.2 z.1.1 z.1.1 ^ 2 * z.2.1 * z.2.2.1 *
          pathLoss p t z.1.1 ^ 2) / sensingInterferenceOf p z.1.1 z.1.2 z.2.2.2} := by
  let Z := (Vec3 × (ℝ × ℝ)) × (ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer))
  let projG : Z → (ℝ × ℝ) × Vec3 × Vec3 := fun z ↦ (z.1.2, z.1.1, z.1.1)
  have hprojG : Measurable projG :=
    measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_fst.fst)
  let baseG : (ℝ × ℝ) × Vec3 × Vec3 → ℝ := fun q ↦ misalignedGainAt p q.1 q.2.1 q.2.2
  have hm_g : Measurable fun z : Z ↦ misalignedGainAt p z.1.2 z.1.1 z.1.1 := by
    change Measurable (baseG ∘ projG)
    exact (measurable_misalignedGainAt p).comp hprojG
  let projL : Z → Vec3 := fun z ↦ z.1.1
  have hprojL : Measurable projL := measurable_fst.fst
  have hm_l : Measurable fun z : Z ↦ pathLoss p t z.1.1 :=
    (measurable_pathLoss p t).comp hprojL
  let projI : Z → (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → SensingInterferer) :=
    fun z ↦ (z.1, z.2.2.2)
  have hprojI : Measurable projI := measurable_fst.prodMk measurable_snd.snd.snd
  let baseI : (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → SensingInterferer) → ℝ :=
    fun q ↦ sensingInterferenceOf p q.1.1 q.1.2 q.2
  have hm_I : Measurable fun z : Z ↦ sensingInterferenceOf p z.1.1 z.1.2 z.2.2.2 := by
    change Measurable (baseI ∘ projI)
    exact (measurable_sensingInterferenceOf_prod p).comp hprojI
  exact measurableSet_lt measurable_const
    (((((hm_g.pow_const 2).mul measurable_snd.fst).mul measurable_snd.snd.fst).mul
      (hm_l.pow_const 2)).div hm_I)

private lemma measurableSet_condCommEvent (p : JCASParams) (t : LinkState) (θ_c : ℝ) :
    MeasurableSet
      {z : (Vec3 × (ℝ × ℝ)) × (ℝ × (Fin (p.N - 1) → CommInterferer)) |
        θ_c < (misalignedGainAt p z.1.2 z.1.1 z.1.1 * z.2.1 * pathLoss p t z.1.1) /
          commInterferenceOf p z.1.1 z.1.2 z.2.2} := by
  let Z := (Vec3 × (ℝ × ℝ)) × (ℝ × (Fin (p.N - 1) → CommInterferer))
  let projG : Z → (ℝ × ℝ) × Vec3 × Vec3 := fun z ↦ (z.1.2, z.1.1, z.1.1)
  have hprojG : Measurable projG :=
    measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_fst.fst)
  let baseG : (ℝ × ℝ) × Vec3 × Vec3 → ℝ := fun q ↦ misalignedGainAt p q.1 q.2.1 q.2.2
  have hm_g : Measurable fun z : Z ↦ misalignedGainAt p z.1.2 z.1.1 z.1.1 := by
    change Measurable (baseG ∘ projG)
    exact (measurable_misalignedGainAt p).comp hprojG
  let projL : Z → Vec3 := fun z ↦ z.1.1
  have hprojL : Measurable projL := measurable_fst.fst
  have hm_l : Measurable fun z : Z ↦ pathLoss p t z.1.1 :=
    (measurable_pathLoss p t).comp hprojL
  let projI : Z → (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → CommInterferer) :=
    fun z ↦ (z.1, z.2.2)
  have hprojI : Measurable projI := measurable_fst.prodMk measurable_snd.snd
  let baseI : (Vec3 × (ℝ × ℝ)) × (Fin (p.N - 1) → CommInterferer) → ℝ :=
    fun q ↦ commInterferenceOf p q.1.1 q.1.2 q.2
  have hm_I : Measurable fun z : Z ↦ commInterferenceOf p z.1.1 z.1.2 z.2.2 := by
    change Measurable (baseI ∘ projI)
    exact (measurable_commInterferenceOf_prod p).comp hprojI
  exact measurableSet_lt measurable_const
    (((hm_g.mul measurable_snd.fst).mul hm_l).div hm_I)

/-- Measurability of the conditional sensing coverage event for fixed `(w₀, ε, t)`. -/
theorem measurableSet_condSensingSlice (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    (t : LinkState) (θ_s : ℝ) :
    MeasurableSet
      {q : ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer) |
        θ_s < (misalignedGainAt p ε w₀ w₀ ^ 2 * q.1 * q.2.1 * pathLoss p t w₀ ^ 2) /
          sensingInterferenceOf p w₀ ε q.2.2} := by
  let Q := ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer)
  have hm_num : Measurable fun q : Q ↦
      misalignedGainAt p ε w₀ w₀ ^ 2 * q.1 * q.2.1 * pathLoss p t w₀ ^ 2 :=
    ((measurable_const.mul measurable_fst).mul measurable_snd.fst).mul measurable_const
  have hm_den : Measurable fun q : Q ↦ sensingInterferenceOf p w₀ ε q.2.2 :=
    (measurable_sensingInterferenceOf p w₀ ε).comp measurable_snd.snd
  exact measurableSet_lt measurable_const (hm_num.div hm_den)

/-- Measurability of the conditional communication coverage event for fixed `(w₀, ε, t)`. -/
theorem measurableSet_condCommSlice (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    (t : LinkState) (θ_c : ℝ) :
    MeasurableSet
      {q : ℝ × (Fin (p.N - 1) → CommInterferer) |
        θ_c < (misalignedGainAt p ε w₀ w₀ * q.1 * pathLoss p t w₀) /
          commInterferenceOf p w₀ ε q.2} := by
  let Q := ℝ × (Fin (p.N - 1) → CommInterferer)
  have hm_num : Measurable fun q : Q ↦
      misalignedGainAt p ε w₀ w₀ * q.1 * pathLoss p t w₀ :=
    (measurable_const.mul measurable_fst).mul measurable_const
  have hm_den : Measurable fun q : Q ↦ commInterferenceOf p w₀ ε q.2 :=
    (measurable_commInterferenceOf p w₀ ε).comp measurable_snd
  exact measurableSet_lt measurable_const (hm_num.div hm_den)

/-- Joint measurability of `condSensingCP p w₀ ε t θ_s` in `(w₀, ε)`. -/
theorem measurable_condSensingCP_prod (p : JCASParams) (t : LinkState) (θ_s : ℝ) :
    Measurable fun q : Vec3 × (ℝ × ℝ) ↦ condSensingCP p q.1 q.2 t θ_s := by
  have h := measurable_prod_slice_real (condSensingLaw p t)
    (measurableSet_condSensingEvent p t θ_s)
  simpa only [condSensingCP_def, Set.preimage_ofPred_eq] using h

/-- Joint measurability of `condCommCP p w₀ ε t θ_c` in `(w₀, ε)`. -/
theorem measurable_condCommCP_prod (p : JCASParams) (t : LinkState) (θ_c : ℝ) :
    Measurable fun q : Vec3 × (ℝ × ℝ) ↦ condCommCP p q.1 q.2 t θ_c := by
  have h := measurable_prod_slice_real (condCommLaw p t)
    (measurableSet_condCommEvent p t θ_c)
  simpa only [condCommCP_def, Set.preimage_ofPred_eq] using h

/-! ### Section 2: Proposition 1 — Conditional Sensing Coverage Probability -/

/-- Evaluation point `s_0(w_0, ε) = m_t θ_s / (σ_0 g_{mis}^ε(θ_0, φ_0)^2 l_t(w_0)^2)`
from Proposition 1. -/
@[expose] def prop1SensingS0 (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_s σ₀ : ℝ) : ℝ :=
  (nakagamiShape p t : ℝ) * θ_s / (σ₀ * misalignedGainAt p ε w₀ w₀ ^ 2 * pathLoss p t w₀ ^ 2)

theorem prop1SensingS0_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_s σ₀ : ℝ) :
    prop1SensingS0 p w₀ ε t θ_s σ₀ =
      (nakagamiShape p t : ℝ) * θ_s /
        (σ₀ * misalignedGainAt p ε w₀ w₀ ^ 2 * pathLoss p t w₀ ^ 2) :=
  rfl

/-- Closed-form conditional sensing coverage probability from Proposition 1 (`main_v2.tex:260-269`).
-/
@[expose] def prop1SensingCP (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_s : ℝ) : ℝ :=
  ∫ σ₀ in Set.Ioi (0 : ℝ),
    (∑ k ∈ Finset.range (nakagamiShape p t),
      ((-prop1SensingS0 p w₀ ε t θ_s σ₀) ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k (lemma2SensingLaplace p w₀ ε) (prop1SensingS0 p w₀ ε t θ_s σ₀)) *
      (p.σ_bar⁻¹ * Real.exp (-(p.σ_bar⁻¹ * σ₀))) ∂volume

theorem prop1SensingCP_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_s : ℝ) :
    prop1SensingCP p w₀ ε t θ_s =
      ∫ σ₀ in Set.Ioi (0 : ℝ),
        (∑ k ∈ Finset.range (nakagamiShape p t),
          ((-prop1SensingS0 p w₀ ε t θ_s σ₀) ^ k / (k.factorial : ℝ)) *
            iteratedDeriv k (lemma2SensingLaplace p w₀ ε) (prop1SensingS0 p w₀ ε t θ_s σ₀)) *
          (p.σ_bar⁻¹ * Real.exp (-(p.σ_bar⁻¹ * σ₀))) ∂volume :=
  rfl

private lemma sum_range_zero_eval {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hf0 : f 0 = 1) :
    ∑ k ∈ Finset.range m, ((-0 : ℝ) ^ k / (k.factorial : ℝ)) * iteratedDeriv k f 0 = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.succ_le_iff.mp hm))
  rw [Finset.sum_range_succ']
  simp [hf0]

private lemma condSensingCP_slice_eq (p : JCASParams) {w₀ : Vec3}
    (hw₀ : w₀ ∈ corridorSet p.L p.R p.h) (ε : ℝ × ℝ) (t : LinkState)
    {θ_s : ℝ} (hθs : 0 ≤ θ_s) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ((fadingMeasure p t).prod (sensingInterfererLaw p)).real
        {r : ℝ × (Fin (p.N - 1) → SensingInterferer) |
          θ_s < (misalignedGainAt p ε w₀ w₀ ^ 2 * r.1 * σ₀ * pathLoss p t w₀ ^ 2) /
            sensingInterferenceOf p w₀ ε r.2} =
      ∑ k ∈ Finset.range (nakagamiShape p t),
        ((-prop1SensingS0 p w₀ ε t θ_s σ₀) ^ k / (k.factorial : ℝ)) *
          iteratedDeriv k (lemma2SensingLaplace p w₀ ε) (prop1SensingS0 p w₀ ε t θ_s σ₀) := by
  let g₀ := misalignedGainAt p ε w₀ w₀
  let l₀ := pathLoss p t w₀
  let m := nakagamiShape p t
  let s₀ := prop1SensingS0 p w₀ ε t θ_s σ₀
  have hg₀ : 0 < g₀ := misalignedGainAt_pos p ε w₀ w₀
  have hl₀ : 0 < l₀ := pathLoss_pos p t hw₀
  have hm1 : 1 ≤ m := one_le_nakagamiShape p t
  have hm_pos : (0 : ℝ) < (m : ℝ) := nakagamiShape_pos p t
  have _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) (m : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hm_pos hm_pos
  have hden : 0 < σ₀ * g₀ ^ 2 * l₀ ^ 2 := by positivity
  have hX_meas : AEMeasurable (sensingInterferenceOf p w₀ ε) (sensingInterfererLaw p) :=
    (measurable_sensingInterferenceOf p w₀ ε).aemeasurable
  have hX_pos : ∀ᵐ Φ ∂sensingInterfererLaw p, 0 < sensingInterferenceOf p w₀ ε Φ :=
    ae_pos_sensingInterferenceOf p w₀ ε
  have hX_nn : ∀ᵐ Φ ∂sensingInterfererLaw p, 0 ≤ sensingInterferenceOf p w₀ ε Φ := by
    filter_upwards [hX_pos] with Φ hΦ
    exact hΦ.le
  have hae_set :
      ({r : ℝ × (Fin (p.N - 1) → SensingInterferer) |
          θ_s < (g₀ ^ 2 * r.1 * σ₀ * l₀ ^ 2) / sensingInterferenceOf p w₀ ε r.2} : Set _) =ᵐ[
        (gammaMeasure (m : ℝ) (m : ℝ)).prod (sensingInterfererLaw p)]
        {r : ℝ × (Fin (p.N - 1) → SensingInterferer) |
          s₀ * sensingInterferenceOf p w₀ ε r.2 < (m : ℝ) * r.1} := by
    have h_snd : ∀ᵐ r : ℝ × (Fin (p.N - 1) → SensingInterferer)
        ∂(gammaMeasure (m : ℝ) (m : ℝ)).prod (sensingInterfererLaw p),
        0 < sensingInterferenceOf p w₀ ε r.2 :=
      measurePreserving_snd.quasiMeasurePreserving.ae hX_pos
    filter_upwards [h_snd] with r hr
    rw [lt_div_iff₀ hr]
    constructor <;> intro h
    · dsimp only [s₀]
      rw [prop1SensingS0_def, div_mul_eq_mul_div, div_lt_iff₀ hden]
      calc
        (m : ℝ) * θ_s * sensingInterferenceOf p w₀ ε r.2
          = (m : ℝ) * (θ_s * sensingInterferenceOf p w₀ ε r.2) := by ring
        _ < (m : ℝ) * (g₀ ^ 2 * r.1 * σ₀ * l₀ ^ 2) := mul_lt_mul_of_pos_left h hm_pos
        _ = (m : ℝ) * r.1 * (σ₀ * g₀ ^ 2 * l₀ ^ 2) := by ring
    · dsimp only [s₀] at h
      rw [prop1SensingS0_def, div_mul_eq_mul_div, div_lt_iff₀ hden] at h
      have h' : (m : ℝ) * (θ_s * sensingInterferenceOf p w₀ ε r.2) <
          (m : ℝ) * (g₀ ^ 2 * r.1 * σ₀ * l₀ ^ 2) := by linarith
      exact (mul_lt_mul_iff_of_pos_left hm_pos).mp h'
  rw [fadingMeasure_def, measureReal_congr hae_set]
  rcases hθs.eq_or_lt with rfl | hθs_pos
  · have hs₀_zero : s₀ = 0 := by simp [s₀, prop1SensingS0_def]
    rw [hs₀_zero, erlang_survival_prob_zero_threshold (sensingInterferenceOf p w₀ ε) hm1]
    have h0' : prop1SensingS0 p w₀ ε t 0 σ₀ = 0 := hs₀_zero
    rw [h0']
    change (1 : ℝ) = ∑ k ∈ Finset.range m,
      ((-0 : ℝ) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (lemma2SensingLaplace p w₀ ε) 0
    exact (sum_range_zero_eval hm1 (lemma2SensingLaplace_zero p w₀ ε)).symm
  · have hs₀_pos : 0 < s₀ := by
      dsimp only [s₀]
      rw [prop1SensingS0_def]
      positivity
    rw [erlang_survival_prob_eq_laplace_deriv_sum hX_meas hX_nn hm1 hs₀_pos]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← condSensingLaplace_def, iteratedDeriv_condSensingLaplace_eq_lemma2 p w₀ ε k hs₀_pos]

/-- Proposition 1 (`main_v2.tex:260-269`): for any tracked UAV-UE location `w₀` in the corridor,
beam misalignment error `ε`, link state `t`, and threshold `θ_s ≥ 0`, the conditional sensing
coverage probability equals `prop1SensingCP p w₀ ε t θ_s`. -/
theorem proposition1_condSensingCP (p : JCASParams) {w₀ : Vec3}
    (hw₀ : w₀ ∈ corridorSet p.L p.R p.h) (ε : ℝ × ℝ) (t : LinkState)
    {θ_s : ℝ} (hθs : 0 ≤ θ_s) :
    condSensingCP p w₀ ε t θ_s = prop1SensingCP p w₀ ε t θ_s := by
  let E : Set (ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer)) :=
    {q | θ_s < (misalignedGainAt p ε w₀ w₀ ^ 2 * q.1 * q.2.1 * pathLoss p t w₀ ^ 2) /
      sensingInterferenceOf p w₀ ε q.2.2}
  have hE_meas : MeasurableSet E := measurableSet_condSensingSlice p w₀ ε t θ_s
  let g : ℝ × (ℝ × (Fin (p.N - 1) → SensingInterferer)) →
      ℝ × ℝ × (Fin (p.N - 1) → SensingInterferer) := fun q ↦ (q.2.1, q.1, q.2.2)
  have hg_eq : g = (MeasurableEquiv.prodAssoc
        (α := ℝ) (β := ℝ) (γ := Fin (p.N - 1) → SensingInterferer)) ∘
      Prod.map Prod.swap id ∘
      (MeasurableEquiv.prodAssoc
        (α := ℝ) (β := ℝ) (γ := Fin (p.N - 1) → SensingInterferer)).symm :=
    rfl
  have hg_mp : MeasurePreserving g
      ((rcsMeasure p).prod ((fadingMeasure p t).prod (sensingInterfererLaw p)))
      (condSensingLaw p t) := by
    rw [condSensingLaw_def, hg_eq]
    exact (measurePreserving_prodAssoc (fadingMeasure p t) (rcsMeasure p)
        (sensingInterfererLaw p)).comp
      (((Measure.measurePreserving_swap (μ := rcsMeasure p)
          (ν := fadingMeasure p t)).prod
        (MeasurePreserving.id (sensingInterfererLaw p))).comp
        (measurePreserving_prodAssoc (rcsMeasure p) (fadingMeasure p t)
          (sensingInterfererLaw p)).symm)
  have hpre_meas : MeasurableSet (g ⁻¹' E) :=
    hE_meas.preimage (((measurable_snd.fst).prodMk
      (measurable_fst.prodMk measurable_snd.snd)))
  rw [condSensingCP_def, ← hg_mp.measureReal_preimage hE_meas.nullMeasurableSet,
    prod_measureReal_eq_integral (rcsMeasure p)
      ((fadingMeasure p t).prod (sensingInterfererLaw p)) hpre_meas]
  have hae : (fun σ₀ ↦ ((fadingMeasure p t).prod (sensingInterfererLaw p)).real
        ((fun r ↦ (σ₀, r)) ⁻¹' (g ⁻¹' E))) =ᵐ[rcsMeasure p]
      fun σ₀ ↦ ∑ k ∈ Finset.range (nakagamiShape p t),
        ((-prop1SensingS0 p w₀ ε t θ_s σ₀) ^ k / (k.factorial : ℝ)) *
          iteratedDeriv k (lemma2SensingLaplace p w₀ ε) (prop1SensingS0 p w₀ ε t θ_s σ₀) := by
    filter_upwards [ae_pos_rcsMeasure p] with σ₀ hσ₀
    have hset : (fun r : ℝ × (Fin (p.N - 1) → SensingInterferer) ↦ (σ₀, r)) ⁻¹' (g ⁻¹' E) =
        {r | θ_s < (misalignedGainAt p ε w₀ w₀ ^ 2 * r.1 * σ₀ * pathLoss p t w₀ ^ 2) /
          sensingInterferenceOf p w₀ ε r.2} := by
      ext r
      simp only [Set.mem_preimage, E, g, Set.mem_ofPred_eq]
    rw [hset]
    exact condSensingCP_slice_eq p hw₀ ε t hθs hσ₀
  rw [integral_congr_ae hae, rcsMeasure_def,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr p.hσ), prop1SensingCP_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ₀ _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-! ### Section 3: Repaired Proposition 2 — Conditional Communication Coverage Probability -/

/-- Evaluation point `s_0(w_0, ε) = m_t θ_c / (g_{mis}^ε(θ_0, φ_0) l_t(w_0))`
from repaired Proposition 2 (consistent with eq. (4)). -/
@[expose] def prop2CommS0 (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_c : ℝ) : ℝ :=
  (nakagamiShape p t : ℝ) * θ_c / (misalignedGainAt p ε w₀ w₀ * pathLoss p t w₀)

theorem prop2CommS0_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_c : ℝ) :
    prop2CommS0 p w₀ ε t θ_c =
      (nakagamiShape p t : ℝ) * θ_c / (misalignedGainAt p ε w₀ w₀ * pathLoss p t w₀) :=
  rfl

/-- Closed-form conditional communication coverage probability from repaired Proposition 2
(`main_v2.tex:287-297`, consistent with eq. (4)). -/
@[expose] def prop2CommCP (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_c : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (nakagamiShape p t),
    ((-prop2CommS0 p w₀ ε t θ_c) ^ k / (k.factorial : ℝ)) *
      iteratedDeriv k (lemma3CommLaplace p w₀ ε) (prop2CommS0 p w₀ ε t θ_c)

theorem prop2CommCP_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState)
    (θ_c : ℝ) :
    prop2CommCP p w₀ ε t θ_c =
      ∑ k ∈ Finset.range (nakagamiShape p t),
        ((-prop2CommS0 p w₀ ε t θ_c) ^ k / (k.factorial : ℝ)) *
          iteratedDeriv k (lemma3CommLaplace p w₀ ε) (prop2CommS0 p w₀ ε t θ_c) :=
  rfl

/-- Repaired Proposition 2 (`main_v2.tex:287-297`, consistent with eq. (4)): for any tracked
UAV-UE location `w₀` in the corridor, beam misalignment error `ε`, link state `t`, and threshold
`θ_c ≥ 0`, the conditional uplink communication coverage probability equals
`prop2CommCP p w₀ ε t θ_c`. -/
theorem proposition2_condCommCP (p : JCASParams) {w₀ : Vec3}
    (hw₀ : w₀ ∈ corridorSet p.L p.R p.h) (ε : ℝ × ℝ) (t : LinkState)
    {θ_c : ℝ} (hθc : 0 ≤ θ_c) :
    condCommCP p w₀ ε t θ_c = prop2CommCP p w₀ ε t θ_c := by
  let g₀ := misalignedGainAt p ε w₀ w₀
  let l₀ := pathLoss p t w₀
  let m := nakagamiShape p t
  let s₀ := prop2CommS0 p w₀ ε t θ_c
  have hg₀ : 0 < g₀ := misalignedGainAt_pos p ε w₀ w₀
  have hl₀ : 0 < l₀ := pathLoss_pos p t hw₀
  have hm1 : 1 ≤ m := one_le_nakagamiShape p t
  have hm_pos : (0 : ℝ) < (m : ℝ) := nakagamiShape_pos p t
  have _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) (m : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hm_pos hm_pos
  have hden : 0 < g₀ * l₀ := mul_pos hg₀ hl₀
  have hX_meas : AEMeasurable (commInterferenceOf p w₀ ε) (commInterfererLaw p) :=
    (measurable_commInterferenceOf p w₀ ε).aemeasurable
  have hX_pos : ∀ᵐ Φ ∂commInterfererLaw p, 0 < commInterferenceOf p w₀ ε Φ :=
    ae_pos_commInterferenceOf p w₀ ε
  have hX_nn : ∀ᵐ Φ ∂commInterfererLaw p, 0 ≤ commInterferenceOf p w₀ ε Φ := by
    filter_upwards [hX_pos] with Φ hΦ
    exact hΦ.le
  have hae_set :
      ({q : ℝ × (Fin (p.N - 1) → CommInterferer) |
          θ_c < (g₀ * q.1 * l₀) / commInterferenceOf p w₀ ε q.2} : Set _) =ᵐ[
        (gammaMeasure (m : ℝ) (m : ℝ)).prod (commInterfererLaw p)]
        {q : ℝ × (Fin (p.N - 1) → CommInterferer) |
          s₀ * commInterferenceOf p w₀ ε q.2 < (m : ℝ) * q.1} := by
    have h_snd : ∀ᵐ q : ℝ × (Fin (p.N - 1) → CommInterferer)
        ∂(gammaMeasure (m : ℝ) (m : ℝ)).prod (commInterfererLaw p),
        0 < commInterferenceOf p w₀ ε q.2 :=
      measurePreserving_snd.quasiMeasurePreserving.ae hX_pos
    filter_upwards [h_snd] with q hq
    rw [lt_div_iff₀ hq]
    constructor <;> intro h
    · dsimp only [s₀]
      rw [prop2CommS0_def, div_mul_eq_mul_div, div_lt_iff₀ hden]
      calc
        (m : ℝ) * θ_c * commInterferenceOf p w₀ ε q.2
          = (m : ℝ) * (θ_c * commInterferenceOf p w₀ ε q.2) := by ring
        _ < (m : ℝ) * (g₀ * q.1 * l₀) := mul_lt_mul_of_pos_left h hm_pos
        _ = (m : ℝ) * q.1 * (g₀ * l₀) := by ring
    · dsimp only [s₀] at h
      rw [prop2CommS0_def, div_mul_eq_mul_div, div_lt_iff₀ hden] at h
      have h' : (m : ℝ) * (θ_c * commInterferenceOf p w₀ ε q.2) <
          (m : ℝ) * (g₀ * q.1 * l₀) := by linarith
      exact (mul_lt_mul_iff_of_pos_left hm_pos).mp h'
  rw [condCommCP_def, condCommLaw_def, fadingMeasure_def, measureReal_congr hae_set,
    prop2CommCP_def]
  rcases hθc.eq_or_lt with rfl | hθc_pos
  · have hs₀_zero : s₀ = 0 := by simp [s₀, prop2CommS0_def]
    rw [hs₀_zero, erlang_survival_prob_zero_threshold (commInterferenceOf p w₀ ε) hm1]
    have h0' : prop2CommS0 p w₀ ε t 0 = 0 := hs₀_zero
    rw [h0']
    exact (sum_range_zero_eval hm1 (lemma3CommLaplace_zero p w₀ ε)).symm
  · have hs₀_pos : 0 < s₀ := by
      dsimp only [s₀]
      rw [prop2CommS0_def]
      positivity
    rw [erlang_survival_prob_eq_laplace_deriv_sum hX_meas hX_nn hm1 hs₀_pos]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← condCommLaplace_def, iteratedDeriv_condCommLaplace_eq_lemma3 p w₀ ε k hs₀_pos]

end

end

end Papers.arxiv_2610_01368

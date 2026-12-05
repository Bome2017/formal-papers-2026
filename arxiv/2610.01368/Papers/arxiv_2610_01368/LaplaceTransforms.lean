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
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Conditional Interference Laplace Transforms (Lemma 2 and Repaired Lemma 3)

This module defines the conditional interference probability laws and one-sided Laplace transforms
for sensing clutter (`I_s`) and uplink communication interference (`I_c`) conditioned on the
tracked UAV-UE location `w_0` and 3D beam misalignment error `ε`, and proves:

* **Lemma 2** (`lemma2_condSensingLaplace`, Appendix A): closed-form product integral expression for
  the conditional sensing clutter Laplace transform `ℒ_{I_s}(s | w_0, ε)`.
* **Repaired Lemma 3** (`lemma3_condCommLaplace`): closed-form product integral expression for the
  conditional uplink communication interference Laplace transform `ℒ_{I_c}(s | w_0, ε)`, matching
  the linear antenna gain and path-loss exponents in eq. (4).

## Main declarations

* `sensingInterfererLaw`, `sensingInterferenceOf`, `condSensingLaplace`: Conditional sensing law
  and Laplace transform.
* `commInterfererLaw`, `commInterferenceOf`, `condCommLaplace`: Conditional communication law and
  Laplace transform.
* `lemma2SensingLaplace`, `lemma2_condSensingLaplace_measure`, `lemma2_condSensingLaplace`,
  `lemma2SensingLaplace_zero`, `iteratedDeriv_condSensingLaplace_eq_lemma2`: Lemma 2 and its
  derivatives.
* `lemma3CommLaplace`, `lemma3_condCommLaplace_measure`, `lemma3_condCommLaplace`,
  `lemma3CommLaplace_zero`, `iteratedDeriv_condCommLaplace_eq_lemma3`: Repaired Lemma 3 and its
  derivatives.
-/

namespace Papers.arxiv_2610_01368

open MeasureTheory ProbabilityTheory

public section

noncomputable section

/-! ### Section 1: Conditional Interference Laws and Laplace Transforms -/

/-- Product probability law of the `N - 1` i.i.d. sensing clutter interferers `Φ^!`. -/
@[expose] def sensingInterfererLaw (p : JCASParams) :
    Measure (Fin (p.N - 1) → SensingInterferer) :=
  Measure.pi fun _ ↦ sensingInterfererMeasure p

theorem sensingInterfererLaw_def (p : JCASParams) :
    sensingInterfererLaw p = Measure.pi fun _ ↦ sensingInterfererMeasure p :=
  rfl

instance isProbabilityMeasure_sensingInterfererLaw (p : JCASParams) :
    IsProbabilityMeasure (sensingInterfererLaw p) := by
  rw [sensingInterfererLaw_def]
  infer_instance

/-- Aggregate sensing clutter interference `I_s` as a function of `(w₀, ε)` and `Φ^!`. -/
@[expose] def sensingInterferenceOf (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    (Φ : Fin (p.N - 1) → SensingInterferer) : ℝ :=
  ∑ i : Fin (p.N - 1), sensingClutterTerm p w₀ ε (Φ i)

theorem sensingInterferenceOf_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    (Φ : Fin (p.N - 1) → SensingInterferer) :
    sensingInterferenceOf p w₀ ε Φ = ∑ i : Fin (p.N - 1), sensingClutterTerm p w₀ ε (Φ i) :=
  rfl

/-- Identification of `sensingInterference` with `sensingInterferenceOf` at the conditioned
coordinates `(ω.1, ω.2.1)`. -/
theorem sensingInterference_eq_of (p : JCASParams) (ω : JCASOutcome p.N) :
    sensingInterference p ω = sensingInterferenceOf p ω.1 ω.2.1 ω.2.2.2.2.2.2.1 := by
  rw [sensingInterference_def, sensingInterferenceOf_def]

private lemma measurable_sensingClutterTerm_at (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    Measurable (sensingClutterTerm p w₀ ε) := by
  have h : sensingClutterTerm p w₀ ε =
      (fun q : Vec3 × (ℝ × ℝ) × SensingInterferer ↦ sensingClutterTerm p q.1 q.2.1 q.2.2) ∘
        fun ξ : SensingInterferer ↦ (w₀, ε, ξ) :=
    rfl
  rw [h]
  exact (measurable_sensingClutterTerm p).comp
    ((measurable_const (a := w₀)).prodMk ((measurable_const (a := ε)).prodMk measurable_id))

/-- Measurability of `sensingInterferenceOf p w₀ ε`. -/
theorem measurable_sensingInterferenceOf (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    Measurable (sensingInterferenceOf p w₀ ε) := by
  rw [funext (sensingInterferenceOf_def p w₀ ε)]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_sensingClutterTerm_at p w₀ ε).comp (measurable_pi_apply i)

private lemma ae_pos_fadingPairMeasure (p : JCASParams) :
    ∀ᵐ hP ∂fadingPairMeasure p, 0 < hP.1 ∧ 0 < hP.2 := by
  rw [fadingPairMeasure_def]
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_pos_fadingMeasure p .LoS)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_pos_fadingMeasure p .NLoS))

private lemma ae_pos_sensingClutterTerm (p : JCASParams) :
    ∀ᵐ ξ ∂sensingInterfererMeasure p, ∀ (w₀ : Vec3) (ε : ℝ × ℝ),
      0 < sensingClutterTerm p w₀ ε ξ := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  rw [sensingInterfererMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_corridorSet p.L p.R p.h),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_pos_fadingPairMeasure p))),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_pos_rcsMeasure p)))] with
    ξ hξw ⟨hξL, hξN⟩ hξσ w₀ ε
  rw [sensingClutterTerm_def]
  dsimp only
  have hf : 0 < selectFading (stateOfMark p.α p.b ξ.1 ξ.2.1) ξ.2.2.1 := by
    cases stateOfMark p.α p.b ξ.1 ξ.2.1 <;> simp [hξL, hξN]
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos (misalignedGainAt_pos p ε ξ.1 w₀)) hf) hξσ)
    (sq_pos_of_pos (pathLoss_pos p (stateOfMark p.α p.b ξ.1 ξ.2.1) hξw))

/-- Almost every interferer realization has strictly positive aggregate sensing clutter `I_s`. -/
theorem ae_pos_sensingInterferenceOf (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    ∀ᵐ Φ ∂sensingInterfererLaw p, 0 < sensingInterferenceOf p w₀ ε Φ := by
  rw [sensingInterfererLaw_def]
  have hπ : ∀ᵐ Φ ∂Measure.pi fun _ : Fin (p.N - 1) ↦ sensingInterfererMeasure p,
      ∀ i, 0 < sensingClutterTerm p w₀ ε (Φ i) :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [(Measure.quasiMeasurePreserving_eval
        (fun _ : Fin (p.N - 1) ↦ sensingInterfererMeasure p) i).ae
          (ae_pos_sensingClutterTerm p)] with Φ hΦ
      exact hΦ w₀ ε
  filter_upwards [hπ] with Φ hΦ
  rw [sensingInterferenceOf_def]
  exact Finset.sum_pos (fun i _ ↦ hΦ i) ⟨⟨0, by have := p.hN; omega⟩, Finset.mem_univ _⟩

/-- Conditional Laplace transform `ℒ_{I_s}(s | w₀, ε)` of aggregate sensing clutter. -/
@[expose] def condSensingLaplace (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) : ℝ :=
  laplaceTransformRV (sensingInterfererLaw p) (sensingInterferenceOf p w₀ ε) s

theorem condSensingLaplace_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    condSensingLaplace p w₀ ε =
      laplaceTransformRV (sensingInterfererLaw p) (sensingInterferenceOf p w₀ ε) :=
  rfl

@[simp, grind =]
theorem condSensingLaplace_apply (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) :
    condSensingLaplace p w₀ ε s =
      laplaceTransformRV (sensingInterfererLaw p) (sensingInterferenceOf p w₀ ε) s :=
  rfl

/-- Nonnegativity of `condSensingLaplace p w₀ ε s` for all `s : ℝ`. -/
theorem condSensingLaplace_nonneg (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) :
    0 ≤ condSensingLaplace p w₀ ε s := by
  rw [condSensingLaplace_def, laplaceTransformRV_apply]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Unit upper bound `condSensingLaplace p w₀ ε s ≤ 1` for `0 ≤ s`. -/
theorem condSensingLaplace_le_one (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    condSensingLaplace p w₀ ε s ≤ 1 := by
  rw [condSensingLaplace_def, laplaceTransformRV_apply]
  have hnonneg : ∀ᵐ Φ ∂sensingInterfererLaw p, 0 ≤ sensingInterferenceOf p w₀ ε Φ := by
    filter_upwards [ae_pos_sensingInterferenceOf p w₀ ε] with Φ hΦ
    exact hΦ.le
  have hint := integrable_exp_neg_mul
    (measurable_sensingInterferenceOf p w₀ ε).aemeasurable hnonneg hs
  have hle : (fun Φ ↦ Real.exp (-(s * sensingInterferenceOf p w₀ ε Φ))) ≤ᵐ[sensingInterfererLaw p]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hnonneg] with Φ hΦ
    rw [Real.exp_le_one_iff]
    nlinarith
  calc
    ∫ Φ, Real.exp (-(s * sensingInterferenceOf p w₀ ε Φ)) ∂sensingInterfererLaw p
      ≤ ∫ _, (1 : ℝ) ∂sensingInterfererLaw p :=
        integral_mono_ae hint (integrable_const 1) hle
    _ = 1 := by simp

/-- Product probability law of the `N - 1` i.i.d. uplink communication interferers `Φ^{!!}`. -/
@[expose] def commInterfererLaw (p : JCASParams) :
    Measure (Fin (p.N - 1) → CommInterferer) :=
  Measure.pi fun _ ↦ commInterfererMeasure p

theorem commInterfererLaw_def (p : JCASParams) :
    commInterfererLaw p = Measure.pi fun _ ↦ commInterfererMeasure p :=
  rfl

instance isProbabilityMeasure_commInterfererLaw (p : JCASParams) :
    IsProbabilityMeasure (commInterfererLaw p) := by
  rw [commInterfererLaw_def]
  infer_instance

/-- Aggregate uplink communication interference `I_c` as a function of `(w₀, ε)` and `Φ^{!!}`. -/
@[expose] def commInterferenceOf (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    (Φ : Fin (p.N - 1) → CommInterferer) : ℝ :=
  ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (Φ i)

theorem commInterferenceOf_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    (Φ : Fin (p.N - 1) → CommInterferer) :
    commInterferenceOf p w₀ ε Φ = ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (Φ i) :=
  rfl

/-- Identification of `commInterference` with `commInterferenceOf` at the conditioned
coordinates `(ω.1, ω.2.1)`. -/
theorem commInterference_eq_of (p : JCASParams) (ω : JCASOutcome p.N) :
    commInterference p ω = commInterferenceOf p ω.1 ω.2.1 ω.2.2.2.2.2.2.2 := by
  rw [commInterference_def, commInterferenceOf_def]

private lemma measurable_commInterfTerm_at (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    Measurable (commInterfTerm p w₀ ε) := by
  have h : commInterfTerm p w₀ ε =
      (fun q : Vec3 × (ℝ × ℝ) × CommInterferer ↦ commInterfTerm p q.1 q.2.1 q.2.2) ∘
        fun ξ : CommInterferer ↦ (w₀, ε, ξ) :=
    rfl
  rw [h]
  exact (measurable_commInterfTerm p).comp
    ((measurable_const (a := w₀)).prodMk ((measurable_const (a := ε)).prodMk measurable_id))

/-- Measurability of `commInterferenceOf p w₀ ε`. -/
theorem measurable_commInterferenceOf (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    Measurable (commInterferenceOf p w₀ ε) := by
  rw [funext (commInterferenceOf_def p w₀ ε)]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_commInterfTerm_at p w₀ ε).comp (measurable_pi_apply i)

private lemma ae_pos_commInterfTerm (p : JCASParams) :
    ∀ᵐ ξ ∂commInterfererMeasure p, ∀ (w₀ : Vec3) (ε : ℝ × ℝ),
      0 < commInterfTerm p w₀ ε ξ := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  rw [commInterfererMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_corridorSet p.L p.R p.h),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (ae_pos_fadingPairMeasure p))] with ξ hξw ⟨hξL, hξN⟩ w₀ ε
  rw [commInterfTerm_def]
  dsimp only
  have hf : 0 < selectFading (stateOfMark p.α p.b ξ.1 ξ.2.1) ξ.2.2 := by
    cases stateOfMark p.α p.b ξ.1 ξ.2.1 <;> simp [hξL, hξN]
  exact mul_pos (mul_pos (misalignedGainAt_pos p ε ξ.1 w₀) hf)
    (pathLoss_pos p (stateOfMark p.α p.b ξ.1 ξ.2.1) hξw)

/-- Almost every interferer realization has strictly positive uplink interference `I_c`. -/
theorem ae_pos_commInterferenceOf (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    ∀ᵐ Φ ∂commInterfererLaw p, 0 < commInterferenceOf p w₀ ε Φ := by
  rw [commInterfererLaw_def]
  have hπ : ∀ᵐ Φ ∂Measure.pi fun _ : Fin (p.N - 1) ↦ commInterfererMeasure p,
      ∀ i, 0 < commInterfTerm p w₀ ε (Φ i) :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [(Measure.quasiMeasurePreserving_eval
        (fun _ : Fin (p.N - 1) ↦ commInterfererMeasure p) i).ae
          (ae_pos_commInterfTerm p)] with Φ hΦ
      exact hΦ w₀ ε
  filter_upwards [hπ] with Φ hΦ
  rw [commInterferenceOf_def]
  exact Finset.sum_pos (fun i _ ↦ hΦ i) ⟨⟨0, by have := p.hN; omega⟩, Finset.mem_univ _⟩

/-- Conditional Laplace transform `ℒ_{I_c}(s | w₀, ε)` of aggregate uplink interference. -/
@[expose] def condCommLaplace (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) : ℝ :=
  laplaceTransformRV (commInterfererLaw p) (commInterferenceOf p w₀ ε) s

theorem condCommLaplace_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    condCommLaplace p w₀ ε =
      laplaceTransformRV (commInterfererLaw p) (commInterferenceOf p w₀ ε) :=
  rfl

@[simp, grind =]
theorem condCommLaplace_apply (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) :
    condCommLaplace p w₀ ε s =
      laplaceTransformRV (commInterfererLaw p) (commInterferenceOf p w₀ ε) s :=
  rfl

/-- Nonnegativity of `condCommLaplace p w₀ ε s` for all `s : ℝ`. -/
theorem condCommLaplace_nonneg (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) :
    0 ≤ condCommLaplace p w₀ ε s := by
  rw [condCommLaplace_def, laplaceTransformRV_apply]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Unit upper bound `condCommLaplace p w₀ ε s ≤ 1` for `0 ≤ s`. -/
theorem condCommLaplace_le_one (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    condCommLaplace p w₀ ε s ≤ 1 := by
  rw [condCommLaplace_def, laplaceTransformRV_apply]
  have hnonneg : ∀ᵐ Φ ∂commInterfererLaw p, 0 ≤ commInterferenceOf p w₀ ε Φ := by
    filter_upwards [ae_pos_commInterferenceOf p w₀ ε] with Φ hΦ
    exact hΦ.le
  have hint := integrable_exp_neg_mul
    (measurable_commInterferenceOf p w₀ ε).aemeasurable hnonneg hs
  have hle : (fun Φ ↦ Real.exp (-(s * commInterferenceOf p w₀ ε Φ))) ≤ᵐ[commInterfererLaw p]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hnonneg] with Φ hΦ
    rw [Real.exp_le_one_iff]
    nlinarith
  calc
    ∫ Φ, Real.exp (-(s * commInterferenceOf p w₀ ε Φ)) ∂commInterfererLaw p
      ≤ ∫ _, (1 : ℝ) ∂commInterfererLaw p :=
        integral_mono_ae hint (integrable_const 1) hle
    _ = 1 := by simp

/-! ### Section 2: Shared Integration Helpers -/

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

private lemma integral_fadingPair_exp_const (p : JCASParams) (t : LinkState)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ hP : ℝ × ℝ, Real.exp (-(c * selectFading t hP)) ∂fadingPairMeasure p =
      (1 + c / (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) := by
  rw [fadingPairMeasure_def]
  have hm : Measurable (fun x : ℝ ↦ Real.exp (-(c * x))) := by fun_prop
  cases t
  · simp only [selectFading_LoS]
    have hmp := measurePreserving_fst (μ := fadingMeasure p .LoS) (ν := fadingMeasure p .NLoS)
    have hmap := integral_map (φ := Prod.fst) (f := fun x : ℝ ↦ Real.exp (-(c * x)))
      hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hm.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    rw [← hmap]
    simpa [mgf, neg_mul] using mgf_fadingMeasure_nonpos p .LoS (neg_nonpos.mpr hc)
  · simp only [selectFading_NLoS]
    have hmp := measurePreserving_snd (μ := fadingMeasure p .LoS) (ν := fadingMeasure p .NLoS)
    have hmap := integral_map (φ := Prod.snd) (f := fun x : ℝ ↦ Real.exp (-(c * x)))
      hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hm.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    rw [← hmap]
    simpa [mgf, neg_mul] using mgf_fadingMeasure_nonpos p .NLoS (neg_nonpos.mpr hc)

private lemma linkState_sum_eq {α : Type*} [AddCommMonoid α] (f : LinkState → α) :
    ∑ t : LinkState, f t = f .LoS + f .NLoS := by
  have huniv : (Finset.univ : Finset LinkState) = {.LoS, .NLoS} := by
    ext t
    cases t <;> simp
  rw [huniv, Finset.sum_pair (by decide)]

private lemma sensing_kernel_bound {s σ g l m : ℝ} (hs : 0 ≤ s) (hσ : 0 ≤ σ) (hm : 0 < m) :
    0 ≤ (1 + s * σ * g ^ 2 * l ^ 2 / m) ^ (-m) ∧
      (1 + s * σ * g ^ 2 * l ^ 2 / m) ^ (-m) ≤ 1 := by
  have hfrac : 0 ≤ s * σ * g ^ 2 * l ^ 2 / m := by positivity
  have hbase : 1 ≤ 1 + s * σ * g ^ 2 * l ^ 2 / m := by linarith
  refine ⟨Real.rpow_nonneg (by linarith) _, ?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.mpr hm.le)

private lemma comm_kernel_bound {s g l m : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) (hl : 0 ≤ l)
    (hm : 0 < m) :
    0 ≤ (1 + s * g * l / m) ^ (-m) ∧ (1 + s * g * l / m) ^ (-m) ≤ 1 := by
  have hfrac : 0 ≤ s * g * l / m := by positivity
  have hbase : 1 ≤ 1 + s * g * l / m := by linarith
  refine ⟨Real.rpow_nonneg (by linarith) _, ?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.mpr hm.le)

private lemma sensing_kernel_div_eq {s σ g l m : ℝ} (hl : 0 < l) :
    s * σ * g ^ 2 * l ^ 2 / m = s * σ * g ^ 2 / (m * l ^ (-2 : ℝ)) := by
  have hr : l ^ (-2 : ℝ) = (l ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hl.le, Real.rpow_natCast]
  rw [hr]
  field_simp [hl.ne']

private lemma comm_kernel_div_eq {s g l m : ℝ} (hl : 0 < l) :
    s * g * l / m = s * g / (m * l⁻¹) := by
  field_simp [hl.ne']

/-! ### Section 3: Lemma 2 — Conditional Sensing Clutter Laplace Transform -/

/-- Closed-form conditional sensing clutter Laplace transform formula from Lemma 2. -/
@[expose] def lemma2SensingLaplace (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) : ℝ :=
  (∫ σ in Set.Ioi (0 : ℝ), ∫ w in corridorSet p.L p.R p.h,
    (∑ t : LinkState,
      (1 + s * σ * misalignedGainAt p ε w w₀ ^ 2 /
        ((nakagamiShape p t : ℝ) * pathLoss p t w ^ (-2 : ℝ))) ^ (-(nakagamiShape p t : ℝ)) *
      linkProb p.α p.b t w) *
    corridorPDF p.L p.R p.h w *
    (p.σ_bar⁻¹ * Real.exp (-(p.σ_bar⁻¹ * σ))) ∂volume ∂volume) ^ (p.N - 1)

theorem lemma2SensingLaplace_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) :
    lemma2SensingLaplace p w₀ ε s =
      (∫ σ in Set.Ioi (0 : ℝ), ∫ w in corridorSet p.L p.R p.h,
        (∑ t : LinkState,
          (1 + s * σ * misalignedGainAt p ε w w₀ ^ 2 /
            ((nakagamiShape p t : ℝ) * pathLoss p t w ^ (-2 : ℝ))) ^
              (-(nakagamiShape p t : ℝ)) *
          linkProb p.α p.b t w) *
        corridorPDF p.L p.R p.h w *
        (p.σ_bar⁻¹ * Real.exp (-(p.σ_bar⁻¹ * σ))) ∂volume ∂volume) ^ (p.N - 1) :=
  rfl

private lemma measurable_sensingIntegrand (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    (s : ℝ) (t : LinkState) :
    Measurable fun q : Vec3 × ℝ ↦
      (1 + s * q.2 * misalignedGainAt p ε q.1 w₀ ^ 2 * pathLoss p t q.1 ^ 2 /
        (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) *
      linkProb p.α p.b t q.1 := by
  have hm_g : Measurable fun q : Vec3 × ℝ ↦ misalignedGainAt p ε q.1 w₀ := by
    have h : (fun q : Vec3 × ℝ ↦ misalignedGainAt p ε q.1 w₀) =
        (fun r : (ℝ × ℝ) × Vec3 × Vec3 ↦ misalignedGainAt p r.1 r.2.1 r.2.2) ∘
          fun q : Vec3 × ℝ ↦ (ε, q.1, w₀) :=
      rfl
    rw [h]
    exact (measurable_misalignedGainAt p).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_const))
  have hm_l : Measurable fun q : Vec3 × ℝ ↦ pathLoss p t q.1 :=
    (measurable_pathLoss p t).comp measurable_fst
  have hm_p : Measurable fun q : Vec3 × ℝ ↦ linkProb p.α p.b t q.1 :=
    (measurable_linkProb p.α p.b t).comp measurable_fst
  exact (((measurable_const.add
    ((((((measurable_const.mul measurable_snd).mul (hm_g.pow_const 2)).mul
      (hm_l.pow_const 2))).div_const _))).pow_const _).mul hm_p)

private lemma lemma2_single_interferer (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ ξ : SensingInterferer, Real.exp (-(s * sensingClutterTerm p w₀ ε ξ))
        ∂sensingInterfererMeasure p =
      ∫ σ, ∫ w,
        (∑ t : LinkState,
          (1 + s * σ * misalignedGainAt p ε w w₀ ^ 2 /
            ((nakagamiShape p t : ℝ) * pathLoss p t w ^ (-2 : ℝ))) ^
              (-(nakagamiShape p t : ℝ)) *
          linkProb p.α p.b t w) ∂corridorMeasure p.L p.R p.h ∂rcsMeasure p := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  let F : SensingInterferer → ℝ := fun ξ ↦ Real.exp (-(s * sensingClutterTerm p w₀ ε ξ))
  have hF_meas : Measurable F :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_sensingClutterTerm_at p w₀ ε)).neg
  have hF_int : Integrable F (sensingInterfererMeasure p) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_pos_sensingClutterTerm p] with ξ hξ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [hξ w₀ ε]
  rw [sensingInterfererMeasure_def, integral_prod F (by rwa [← sensingInterfererMeasure_def])]
  let expT : LinkState → Vec3 → (ℝ × ℝ) × ℝ → ℝ := fun t w q ↦
    Real.exp (-(s * (misalignedGainAt p ε w w₀ ^ 2 * selectFading t q.1 * q.2 *
      pathLoss p t w ^ 2)))
  have h_w : ∀ w : Vec3,
      (∫ q : ℝ × (ℝ × ℝ) × ℝ, F (w, q)
          ∂unitIntervalMeasure.prod ((fadingPairMeasure p).prod (rcsMeasure p))) =
        ∫ σ, (∑ t : LinkState,
          (1 + s * σ * misalignedGainAt p ε w w₀ ^ 2 * pathLoss p t w ^ 2 /
            (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) *
          linkProb p.α p.b t w) ∂rcsMeasure p := by
    intro w
    have hq_meas : Measurable fun q : ℝ × (ℝ × ℝ) × ℝ ↦ F (w, q) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hq_ae : ∀ᵐ q : ℝ × (ℝ × ℝ) × ℝ
        ∂unitIntervalMeasure.prod ((fadingPairMeasure p).prod (rcsMeasure p)),
        0 ≤ sensingClutterTerm p w₀ ε (w, q) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_fst.ae (ae_pos_fadingPairMeasure p)),
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_snd.ae (ae_pos_rcsMeasure p))] with q ⟨hL, hN⟩ hσ
      rw [sensingClutterTerm_def]
      dsimp only
      have hf : 0 ≤ selectFading (stateOfMark p.α p.b w q.1) q.2.1 := by
        cases stateOfMark p.α p.b w q.1 <;> simp [hL.le, hN.le]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hf) hσ.le) (sq_nonneg _)
    have hq_int : Integrable (fun q ↦ F (w, q))
        (unitIntervalMeasure.prod ((fadingPairMeasure p).prod (rcsMeasure p))) := by
      refine Integrable.of_bound hq_meas.aestronglyMeasurable 1 ?_
      filter_upwards [hq_ae] with q hq
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith
    rw [integral_prod _ hq_int]
    have h_u_eq : ∀ u : ℝ,
        (∫ q' : (ℝ × ℝ) × ℝ, F (w, u, q') ∂((fadingPairMeasure p).prod (rcsMeasure p))) =
          if u ≤ losProb p.α p.b w
            then ∫ q', expT .LoS w q' ∂((fadingPairMeasure p).prod (rcsMeasure p))
            else ∫ q', expT .NLoS w q' ∂((fadingPairMeasure p).prod (rcsMeasure p)) := by
      intro u
      have hFu : (fun q' : (ℝ × ℝ) × ℝ ↦ F (w, u, q')) =
          if u ≤ losProb p.α p.b w then expT .LoS w else expT .NLoS w := by
        ext q'
        simp only [F, expT, sensingClutterTerm_def, stateOfMark_def]
        split_ifs <;> rfl
      by_cases hu : u ≤ losProb p.α p.b w <;> simp [hFu, hu]
    simp_rw [h_u_eq]
    rw [integral_unitIntervalMeasure_ite (losProb_pos p.hα p.b w).le
      (losProb_lt_one p.hα p.b w).le]
    have hexpT_eval : ∀ t : LinkState,
        (∫ q' : (ℝ × ℝ) × ℝ, expT t w q' ∂((fadingPairMeasure p).prod (rcsMeasure p))) =
          ∫ σ, (1 + s * σ * misalignedGainAt p ε w w₀ ^ 2 * pathLoss p t w ^ 2 /
            (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) ∂rcsMeasure p := by
      intro t
      have hm : Measurable (expT t w) := by
        have hselect : Measurable fun q' : (ℝ × ℝ) × ℝ ↦ selectFading t q'.1 :=
          measurable_selectFading.comp (measurable_const.prodMk measurable_fst)
        exact Real.measurable_exp.comp
          (measurable_const.mul
            (((measurable_const.mul hselect).mul measurable_snd).mul measurable_const)).neg
      have hint : Integrable (expT t w) ((fadingPairMeasure p).prod (rcsMeasure p)) := by
        refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_fadingPairMeasure p),
          Measure.quasiMeasurePreserving_snd.ae (ae_pos_rcsMeasure p)] with q' ⟨hL, hN⟩ hσ
        dsimp only [expT]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hf : 0 ≤ selectFading t q'.1 := by cases t <;> simp [hL.le, hN.le]
        have hterm : 0 ≤ misalignedGainAt p ε w w₀ ^ 2 * selectFading t q'.1 * q'.2 *
            pathLoss p t w ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hf) hσ.le) (sq_nonneg _)
        nlinarith
      rw [integral_prod_symm _ hint]
      refine integral_congr_ae ?_
      filter_upwards [ae_pos_rcsMeasure p] with σ hσ
      have heq : (fun hP : ℝ × ℝ ↦ expT t w (hP, σ)) = fun hP : ℝ × ℝ ↦
          Real.exp (-((s * σ * misalignedGainAt p ε w w₀ ^ 2 * pathLoss p t w ^ 2) *
            selectFading t hP)) := by
        ext hP
        dsimp only [expT]
        ring_nf
      rw [heq]
      exact integral_fadingPair_exp_const p t (by positivity)
    rw [hexpT_eval .LoS, hexpT_eval .NLoS]
    have h_int_state : ∀ t : LinkState,
        Integrable (fun σ ↦ linkProb p.α p.b t w *
          (1 + s * σ * misalignedGainAt p ε w w₀ ^ 2 * pathLoss p t w ^ 2 /
            (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ))) (rcsMeasure p) := by
      intro t
      have hm_k : Measurable fun σ : ℝ ↦
          (1 + s * σ * misalignedGainAt p ε w w₀ ^ 2 * pathLoss p t w ^ 2 /
            (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) := by
        fun_prop
      refine Integrable.of_bound (hm_k.const_mul _).aestronglyMeasurable 1 ?_
      filter_upwards [ae_pos_rcsMeasure p] with σ hσ
      obtain ⟨hk0, hk1⟩ := sensing_kernel_bound hs hσ.le (nakagamiShape_pos p t)
      have hp0 := (linkProb_pos p.hα p.b t w).le
      have hp1 := (linkProb_lt_one p.hα p.b t w).le
      rw [Real.norm_of_nonneg (mul_nonneg hp0 hk0)]
      nlinarith
    rw [mul_comm _ (losProb p.α p.b w), mul_comm _ (1 - losProb p.α p.b w),
      ← nlosProb_def, ← linkProb_LoS p.α p.b w, ← linkProb_NLoS p.α p.b w,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h_int_state .LoS) (h_int_state .NLoS)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    dsimp only
    rw [linkState_sum_eq]
    ring
  simp_rw [h_w]
  let K : Vec3 × ℝ → ℝ := fun q ↦ ∑ t : LinkState,
    (1 + s * q.2 * misalignedGainAt p ε q.1 w₀ ^ 2 * pathLoss p t q.1 ^ 2 /
      (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) *
    linkProb p.α p.b t q.1
  have hK_meas : Measurable K := by
    rw [show K = fun q ↦ ∑ t : LinkState,
        (1 + s * q.2 * misalignedGainAt p ε q.1 w₀ ^ 2 * pathLoss p t q.1 ^ 2 /
          (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) *
        linkProb p.α p.b t q.1 from rfl]
    exact Finset.measurable_sum Finset.univ fun t _ ↦
      measurable_sensingIntegrand p w₀ ε s t
  have hK_int : Integrable K ((corridorMeasure p.L p.R p.h).prod (rcsMeasure p)) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_pos_rcsMeasure p)] with q hσ
    obtain ⟨hL0, hL1⟩ := sensing_kernel_bound (g := misalignedGainAt p ε q.1 w₀)
      (l := pathLoss p .LoS q.1) hs hσ.le (nakagamiShape_pos p .LoS)
    obtain ⟨hN0, hN1⟩ := sensing_kernel_bound (g := misalignedGainAt p ε q.1 w₀)
      (l := pathLoss p .NLoS q.1) hs hσ.le (nakagamiShape_pos p .NLoS)
    have hpL := (linkProb_pos p.hα p.b .LoS q.1).le
    have hpN := (linkProb_pos p.hα p.b .NLoS q.1).le
    have hsum := linkProb_LoS_add_NLoS p.α p.b q.1
    dsimp only [K]
    rw [linkState_sum_eq, Real.norm_of_nonneg
      (add_nonneg (mul_nonneg hL0 hpL) (mul_nonneg hN0 hpN))]
    nlinarith
  have h_swap : (∫ w, ∫ σ, K (w, σ) ∂rcsMeasure p ∂corridorMeasure p.L p.R p.h) =
      ∫ σ, ∫ w, K (w, σ) ∂corridorMeasure p.L p.R p.h ∂rcsMeasure p :=
    (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
  change (∫ w, ∫ σ, K (w, σ) ∂rcsMeasure p ∂corridorMeasure p.L p.R p.h) = _
  rw [h_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_corridorSet p.L p.R p.h] with w hw
  dsimp only [K]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sensing_kernel_div_eq (pathLoss_pos p t hw)]

/-- Lemma 2 (measure form): for `0 ≤ s`, `condSensingLaplace p w₀ ε s` equals the `(N - 1)`-st
power of the double expectation over `corridorMeasure` and `rcsMeasure`. -/
theorem lemma2_condSensingLaplace_measure (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    condSensingLaplace p w₀ ε s =
      (∫ σ, ∫ w,
        (∑ t : LinkState,
          (1 + s * σ * misalignedGainAt p ε w w₀ ^ 2 /
            ((nakagamiShape p t : ℝ) * pathLoss p t w ^ (-2 : ℝ))) ^
              (-(nakagamiShape p t : ℝ)) *
          linkProb p.α p.b t w) ∂corridorMeasure p.L p.R p.h ∂rcsMeasure p) ^ (p.N - 1) := by
  rw [condSensingLaplace_def, laplaceTransformRV_apply, sensingInterfererLaw_def]
  have hprod : (fun Φ : Fin (p.N - 1) → SensingInterferer ↦
        Real.exp (-(s * sensingInterferenceOf p w₀ ε Φ))) =
      fun Φ ↦ ∏ i : Fin (p.N - 1), Real.exp (-(s * sensingClutterTerm p w₀ ε (Φ i))) := by
    ext Φ
    rw [sensingInterferenceOf_def, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hpi := integral_fintype_prod_eq_pow
    (fun ξ : SensingInterferer ↦ Real.exp (-(s * sensingClutterTerm p w₀ ε ξ)))
    (ι := Fin (p.N - 1)) (μ := sensingInterfererMeasure p)
  rw [hprod, hpi, Fintype.card_fin, lemma2_single_interferer p w₀ ε hs]

/-- Lemma 2 (`main_v2.tex:248-255`, Appendix A): for `0 ≤ s`, `condSensingLaplace p w₀ ε s`
equals `lemma2SensingLaplace p w₀ ε s`. -/
theorem lemma2_condSensingLaplace (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    condSensingLaplace p w₀ ε s = lemma2SensingLaplace p w₀ ε s := by
  rw [lemma2_condSensingLaplace_measure p w₀ ε hs, lemma2SensingLaplace_def]
  congr 1
  rw [rcsMeasure_def, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr p.hσ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
  rw [smul_eq_mul, mul_comm, integral_corridorMeasure_eq_setIntegral p.hL p.hR p.h, smul_eq_mul,
    mul_comm (corridorVolume p.L p.R)⁻¹, ← integral_mul_const, ← integral_mul_const]
  refine setIntegral_congr_fun (measurableSet_corridorSet p.L p.R p.h) fun w hw ↦ ?_
  rw [corridorPDF_def, Set.indicator_of_mem hw]

/-- At `s = 0`, the Lemma 2 sensing Laplace transform equals `1`. -/
theorem lemma2SensingLaplace_zero (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    lemma2SensingLaplace p w₀ ε 0 = 1 := by
  rw [← lemma2_condSensingLaplace p w₀ ε le_rfl, condSensingLaplace_def, laplaceTransformRV_zero]

/-- For every `s > 0` and derivative order `k : ℕ`, the `k`-th derivative of
`condSensingLaplace p w₀ ε` at `s` agrees with that of `lemma2SensingLaplace p w₀ ε`. -/
theorem iteratedDeriv_condSensingLaplace_eq_lemma2 (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k (condSensingLaplace p w₀ ε) s =
      iteratedDeriv k (lemma2SensingLaplace p w₀ ε) s :=
  iteratedDeriv_congr_Ioi (fun _ ht ↦ lemma2_condSensingLaplace p w₀ ε ht.le) k hs

/-! ### Section 4: Repaired Lemma 3 — Conditional Communication Interference Laplace Transform -/

/-- Closed-form conditional uplink interference Laplace transform formula from repaired Lemma 3
(consistent with the linear gain and path-loss exponents in eq. (4)). -/
@[expose] def lemma3CommLaplace (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) : ℝ :=
  (∫ w in corridorSet p.L p.R p.h,
    (∑ t : LinkState,
      (1 + s * misalignedGainAt p ε w w₀ /
        ((nakagamiShape p t : ℝ) * (pathLoss p t w)⁻¹)) ^ (-(nakagamiShape p t : ℝ)) *
      linkProb p.α p.b t w) *
    corridorPDF p.L p.R p.h w ∂volume) ^ (p.N - 1)

theorem lemma3CommLaplace_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) :
    lemma3CommLaplace p w₀ ε s =
      (∫ w in corridorSet p.L p.R p.h,
        (∑ t : LinkState,
          (1 + s * misalignedGainAt p ε w w₀ /
            ((nakagamiShape p t : ℝ) * (pathLoss p t w)⁻¹)) ^ (-(nakagamiShape p t : ℝ)) *
          linkProb p.α p.b t w) *
        corridorPDF p.L p.R p.h w ∂volume) ^ (p.N - 1) :=
  rfl

private lemma lemma3_single_interferer (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ ξ : CommInterferer, Real.exp (-(s * commInterfTerm p w₀ ε ξ))
        ∂commInterfererMeasure p =
      ∫ w,
        (∑ t : LinkState,
          (1 + s * misalignedGainAt p ε w w₀ /
            ((nakagamiShape p t : ℝ) * (pathLoss p t w)⁻¹)) ^ (-(nakagamiShape p t : ℝ)) *
          linkProb p.α p.b t w) ∂corridorMeasure p.L p.R p.h := by
  have := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  let F : CommInterferer → ℝ := fun ξ ↦ Real.exp (-(s * commInterfTerm p w₀ ε ξ))
  have hF_meas : Measurable F :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_commInterfTerm_at p w₀ ε)).neg
  have hF_int : Integrable F (commInterfererMeasure p) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_pos_commInterfTerm p] with ξ hξ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [hξ w₀ ε]
  rw [commInterfererMeasure_def, integral_prod F (by rwa [← commInterfererMeasure_def])]
  let expT : LinkState → Vec3 → ℝ × ℝ → ℝ := fun t w hP ↦
    Real.exp (-(s * (misalignedGainAt p ε w w₀ * selectFading t hP * pathLoss p t w)))
  have h_w : ∀ w : Vec3,
      (∫ q : ℝ × ℝ × ℝ, F (w, q) ∂unitIntervalMeasure.prod (fadingPairMeasure p)) =
        ∑ t : LinkState,
          (1 + s * misalignedGainAt p ε w w₀ * pathLoss p t w /
            (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) *
          linkProb p.α p.b t w := by
    intro w
    have hq_meas : Measurable fun q : ℝ × ℝ × ℝ ↦ F (w, q) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hq_ae : ∀ᵐ q : ℝ × ℝ × ℝ ∂unitIntervalMeasure.prod (fadingPairMeasure p),
        0 ≤ commInterfTerm p w₀ ε (w, q) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_pos_fadingPairMeasure p)] with q ⟨hL, hN⟩
      rw [commInterfTerm_def]
      dsimp only
      have hf : 0 ≤ selectFading (stateOfMark p.α p.b w q.1) q.2 := by
        cases stateOfMark p.α p.b w q.1 <;> simp [hL.le, hN.le]
      have hl : 0 ≤ pathLoss p (stateOfMark p.α p.b w q.1) w := by
        cases stateOfMark p.α p.b w q.1 <;> simp only [pathLoss_LoS, pathLoss_NLoS] <;>
          exact Real.rpow_nonneg (euclidDist3D_nonneg w) _
      exact mul_nonneg (mul_nonneg (misalignedGainAt_pos p ε w w₀).le hf) hl
    have hq_int : Integrable (fun q ↦ F (w, q))
        (unitIntervalMeasure.prod (fadingPairMeasure p)) := by
      refine Integrable.of_bound hq_meas.aestronglyMeasurable 1 ?_
      filter_upwards [hq_ae] with q hq
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith
    rw [integral_prod _ hq_int]
    have h_u_eq : ∀ u : ℝ,
        (∫ hP : ℝ × ℝ, F (w, u, hP) ∂fadingPairMeasure p) =
          if u ≤ losProb p.α p.b w
            then ∫ hP, expT .LoS w hP ∂fadingPairMeasure p
            else ∫ hP, expT .NLoS w hP ∂fadingPairMeasure p := by
      intro u
      have hFu : (fun hP : ℝ × ℝ ↦ F (w, u, hP)) =
          if u ≤ losProb p.α p.b w then expT .LoS w else expT .NLoS w := by
        ext hP
        simp only [F, expT, commInterfTerm_def, stateOfMark_def]
        split_ifs <;> rfl
      by_cases hu : u ≤ losProb p.α p.b w <;> simp [hFu, hu]
    simp_rw [h_u_eq]
    rw [integral_unitIntervalMeasure_ite (losProb_pos p.hα p.b w).le
      (losProb_lt_one p.hα p.b w).le]
    have hexpT_eval : ∀ t : LinkState,
        (∫ hP : ℝ × ℝ, expT t w hP ∂fadingPairMeasure p) =
          (1 + s * misalignedGainAt p ε w w₀ * pathLoss p t w /
            (nakagamiShape p t : ℝ)) ^ (-(nakagamiShape p t : ℝ)) := by
      intro t
      have heq : expT t w = fun hP : ℝ × ℝ ↦
          Real.exp (-((s * misalignedGainAt p ε w w₀ * pathLoss p t w) *
            selectFading t hP)) := by
        ext hP
        dsimp only [expT]
        ring_nf
      rw [heq]
      have hl0 : 0 ≤ pathLoss p t w := by
        cases t <;> simp only [pathLoss_LoS, pathLoss_NLoS] <;>
          exact Real.rpow_nonneg (euclidDist3D_nonneg w) _
      exact integral_fadingPair_exp_const p t
        (mul_nonneg (mul_nonneg hs (misalignedGainAt_pos p ε w w₀).le) hl0)
    rw [hexpT_eval .LoS, hexpT_eval .NLoS, ← nlosProb_def, ← linkProb_LoS p.α p.b w,
      ← linkProb_NLoS p.α p.b w, linkState_sum_eq]
  simp_rw [h_w]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_corridorSet p.L p.R p.h] with w hw
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [comm_kernel_div_eq (pathLoss_pos p t hw)]

/-- Repaired Lemma 3 (measure form): for `0 ≤ s`, `condCommLaplace p w₀ ε s` equals the
`(N - 1)`-st power of the corridor expectation with linear gain and path-loss exponents. -/
theorem lemma3_condCommLaplace_measure (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    condCommLaplace p w₀ ε s =
      (∫ w,
        (∑ t : LinkState,
          (1 + s * misalignedGainAt p ε w w₀ /
            ((nakagamiShape p t : ℝ) * (pathLoss p t w)⁻¹)) ^ (-(nakagamiShape p t : ℝ)) *
          linkProb p.α p.b t w) ∂corridorMeasure p.L p.R p.h) ^ (p.N - 1) := by
  rw [condCommLaplace_def, laplaceTransformRV_apply, commInterfererLaw_def]
  have hprod : (fun Φ : Fin (p.N - 1) → CommInterferer ↦
        Real.exp (-(s * commInterferenceOf p w₀ ε Φ))) =
      fun Φ ↦ ∏ i : Fin (p.N - 1), Real.exp (-(s * commInterfTerm p w₀ ε (Φ i))) := by
    ext Φ
    rw [commInterferenceOf_def, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hpi := integral_fintype_prod_eq_pow
    (fun ξ : CommInterferer ↦ Real.exp (-(s * commInterfTerm p w₀ ε ξ)))
    (ι := Fin (p.N - 1)) (μ := commInterfererMeasure p)
  rw [hprod, hpi, Fintype.card_fin, lemma3_single_interferer p w₀ ε hs]

/-- Repaired Lemma 3 (`main_v2.tex:277-283`, consistent with eq. (4)): for `0 ≤ s`,
`condCommLaplace p w₀ ε s = lemma3CommLaplace p w₀ ε s`. -/
theorem lemma3_condCommLaplace (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    condCommLaplace p w₀ ε s = lemma3CommLaplace p w₀ ε s := by
  rw [lemma3_condCommLaplace_measure p w₀ ε hs, lemma3CommLaplace_def]
  congr 1
  rw [integral_corridorMeasure_eq_setIntegral p.hL p.hR p.h, smul_eq_mul,
    mul_comm (corridorVolume p.L p.R)⁻¹, ← integral_mul_const]
  refine setIntegral_congr_fun (measurableSet_corridorSet p.L p.R p.h) fun w hw ↦ ?_
  rw [corridorPDF_def, Set.indicator_of_mem hw]

/-- At `s = 0`, the repaired Lemma 3 communication Laplace transform equals `1`. -/
theorem lemma3CommLaplace_zero (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    lemma3CommLaplace p w₀ ε 0 = 1 := by
  rw [← lemma3_condCommLaplace p w₀ ε le_rfl, condCommLaplace_def, laplaceTransformRV_zero]

/-- For every `s > 0` and derivative order `k : ℕ`, the `k`-th derivative of
`condCommLaplace p w₀ ε` at `s` agrees with that of `lemma3CommLaplace p w₀ ε`. -/
theorem iteratedDeriv_condCommLaplace_eq_lemma3 (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k (condCommLaplace p w₀ ε) s =
      iteratedDeriv k (lemma3CommLaplace p w₀ ε) s :=
  iteratedDeriv_congr_Ioi (fun _ ht ↦ lemma3_condCommLaplace p w₀ ε ht.le) k hs

end

end

end Papers.arxiv_2610_01368

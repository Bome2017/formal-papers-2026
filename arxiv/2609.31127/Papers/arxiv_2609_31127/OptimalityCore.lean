module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.Coupling
public import Papers.arxiv_2609_31127.GammaAndBinomial

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Optimality Change-of-Measure Core

Core change-of-measure, exponential-spacing Jacobian, and power-rescaled quantile constructions
proving the optimality witness (`thm_hill_optimality_witness`) for `\label{thm:hill-optimality}`
from Section 3 of Martijn Gösgens, Bart P. G. van Parys, and Bert Zwart, *Large and Moderate
Deviations for Conservative Tail-Index Estimation* (`arXiv:2609.31127`), under standard Lean
axioms.

## Main declarations

* `sum_decOrderStatFin_eq_sum`, `isTailQuantileClass_comp_rpow`: order-statistic sum invariance
  and power transformation of $\mathcal{RV}'_\gamma$.
* `ae_pos_pi_expMeasure`, `pi_rvLaw_topOrderStats_eq`: positivity and Rényi-representation
  transfer lemmas for i.i.d. tail-quantile samples.
* `thm_hill_optimality_witness`: power-rescaled tail-quantile witness for
  `\label{thm:hill-optimality}`.

## Source correspondence

Corresponds to `body.tex`: L479–608
(`\label{thm:hill-optimality}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2609_31127

/-! ### 1. Order-Statistic Sum, Product Exponential Jacobian, and Power-Quantile Class -/

/-- Sum of all decreasing order statistics equals the sum of the coordinates. -/
lemma sum_decOrderStatFin_eq_sum {m : ℕ} (y : Fin m → ℝ) :
    ∑ i : Fin m, decOrderStatFin y (i.1 + 1) = ∑ j : Fin m, y j := by
  have h1 : ∀ i : Fin m, decOrderStatFin y (i.1 + 1) = y (Tuple.sort y i.rev) := fun i ↦ by
    rw [decOrderStatFin_of_mem y (by omega) i.2, TauCeti.orderStatistic_def]
    rfl
  simp_rw [h1]
  rw [show ∑ i : Fin m, y (Tuple.sort y i.rev) = ∑ r : Fin m, y (Tuple.sort y r) from by
    simpa only [Fin.revPerm_apply] using
      Equiv.sum_comp Fin.revPerm (fun r : Fin m ↦ y (Tuple.sort y r))]
  exact Equiv.sum_comp (Tuple.sort y) y

private lemma measurable_of_monotoneOn_Ioi_zero {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Set.Ioi (0 : ℝ))) :
    Measurable (fun t : ℝ ↦ if 0 < t then φ t else 0) := by
  have hmono1 : MonotoneOn (fun s : ℝ ↦ φ (s - 1)) (Set.Ioi (1 : ℝ)) := fun _ ha _ hb hab ↦
    hmono (sub_pos.mpr ha) (sub_pos.mpr hb) (sub_le_sub_right hab 1)
  have heq : (fun t : ℝ ↦ if 0 < t then φ t else 0) =
      (fun s : ℝ ↦ if 1 < s then φ (s - 1) else 0) ∘ (fun t : ℝ ↦ t + 1) := by
    funext t; simp only [Function.comp_apply, add_sub_cancel_right]
    split_ifs <;> first | rfl | linarith
  rw [heq]; exact (measurable_of_monotoneOn_Ioi hmono1).comp (measurable_id.add_const 1)

private lemma surj_Ioi_of_mono_zero {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hcont : ContinuousOn φ (Set.Ici 0))
    (htop : Tendsto φ atTop atTop) : Set.Ioi (0 : ℝ) ⊆ φ '' Set.Ioi (0 : ℝ) := fun z hz ↦ by
  obtain ⟨y, hy0, rfl⟩ := intermediate_value_Ici hcont htop (by rw [hφ0]; exact hz.le)
  exact ⟨y, lt_of_le_of_ne hy0 (fun h ↦ by subst h; rw [hφ0] at hz; exact hz.false), rfl⟩

private lemma deriv_ite_Ioi_zero {φ φ' : ℝ → ℝ}
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (φ' y) y) {y : ℝ} (hy : 0 < y) :
    deriv (fun t ↦ if 0 < t then φ t else 0) y = φ' y :=
  ((hderiv y hy).congr_of_eventuallyEq (eventually_nhds_iff.mpr ⟨Set.Ioi 0, fun _ hu ↦
    ite_eq_left_iff.mpr fun h ↦ (h hu).elim, isOpen_Ioi, hy⟩)).deriv

private lemma map_expMeasure_withDensity_eq {φ φ' : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hmono : StrictMonoOn φ (Set.Ici 0)) (hcont : ContinuousOn φ (Set.Ici 0))
    (htop : Tendsto φ atTop atTop) (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (φ' y) y) :
    let φ₀ : ℝ → ℝ := fun y ↦ if 0 < y then φ y else 0
    let w : ℝ → ℝ≥0∞ :=
      fun y ↦ if 0 < y then ENNReal.ofReal (Real.exp (y - φ₀ y) * deriv φ₀ y) else 0
    ((expMeasure 1).withDensity w).map φ₀ = expMeasure 1 := by
  intro φ₀ w
  have hφ₀_meas : Measurable φ₀ :=
    measurable_of_monotoneOn_Ioi_zero (hmono.monotoneOn.mono Set.Ioi_subset_Ici_self)
  have hw_meas : Measurable w := Measurable.ite measurableSet_Ioi
    (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      (measurable_id.sub hφ₀_meas)).mul (measurable_deriv φ₀))) measurable_const
  have hsurj := surj_Ioi_of_mono_zero hφ0 hcont htop
  have hφ₀_eq : ∀ {y : ℝ}, 0 < y → φ₀ y = φ y := fun hy ↦
    ite_eq_left_iff.mpr fun h ↦ (h hy).elim
  have hφy_pos : ∀ {y : ℝ}, 0 < y → 0 < φ y := fun hy ↦
    hφ0 ▸ hmono (Set.mem_Ici.mpr le_rfl) hy.le hy
  have hφ₀_mono : Monotone φ₀ := fun a b hab ↦ by
    dsimp only [φ₀]; split_ifs with ha hb hb
    · exact hmono.monotoneOn ha.le hb.le hab
    · exact absurd (ha.trans_le hab) hb
    · rw [← hφ0]; exact hmono.monotoneOn le_rfl hb.le hb.le
    · exact le_rfl
  have hφ'_nn : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ φ' y := fun y hy ↦
    deriv_ite_Ioi_zero hderiv hy ▸ hφ₀_mono.deriv_nonneg
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hφ₀_meas hB, withDensity_apply _ (hB.preimage hφ₀_meas)]
  let A : Set ℝ := φ₀ ⁻¹' B ∩ Set.Ioi 0
  have hA_meas : MeasurableSet A := (hB.preimage hφ₀_meas).inter measurableSet_Ioi
  have hind : (φ₀ ⁻¹' B).indicator w = A.indicator w := by
    ext y; by_cases hy : 0 < y <;> by_cases hyB : y ∈ φ₀ ⁻¹' B <;> simp [A, hy, hyB, w]
  have himg : φ '' A = B ∩ Set.Ioi 0 := by
    ext z; constructor
    · rintro ⟨y, ⟨hyB, hy0⟩, rfl⟩; exact ⟨by simpa [hφ₀_eq hy0] using hyB, hφy_pos hy0⟩
    · rintro ⟨hzB, hz0⟩; obtain ⟨y, hy0, rfl⟩ := hsurj hz0
      exact ⟨y, ⟨by simpa [hφ₀_eq hy0] using hzB, hy0⟩, rfl⟩
  have heq_dens : ∫⁻ y in A, w y ∂(expMeasure 1) =
      ∫⁻ y in A, ENNReal.ofReal (φ' y) * exponentialPDF 1 (φ y) ∂volume := by
    have hexp_meas : AEMeasurable (exponentialPDF 1) volume :=
      (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)).aemeasurable
    rw [expMeasure_eq_withDensity 1,
      setLIntegral_withDensity_eq_lintegral_mul₀ hexp_meas hw_meas.aemeasurable hA_meas]
    refine setLIntegral_congr_fun hA_meas fun y hy ↦ ?_
    have hy0 : 0 < y := hy.2
    have hw_eq : w y = ENNReal.ofReal (Real.exp (y - φ y) * φ' y) := by
      dsimp only [w]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hy0).elim, hφ₀_eq hy0, deriv_ite_Ioi_zero hderiv hy0]
    simp only [Pi.mul_apply, hw_eq, exponentialPDF_of_nonneg hy0.le,
      exponentialPDF_of_nonneg (hφy_pos hy0).le, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (hφ'_nn y hy0)]
    congr 1; rw [mul_comm (Real.exp (y - φ y)), mul_left_comm, ← Real.exp_add,
      show -y + (y - φ y) = -φ y by ring]
  have hj := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hA_meas
    (fun y hy ↦ (hderiv y hy.2).hasDerivWithinAt)
    (hmono.monotoneOn.mono (Set.inter_subset_right.trans Set.Ioi_subset_Ici_self))
    (exponentialPDF 1)
  have hRHS : (expMeasure 1) B = (expMeasure 1) (B ∩ Set.Ioi 0) := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    exact measure_congr ((ae_pos_expMeasure 1).mono fun _ hx ↦ ⟨fun h ↦ ⟨h, hx⟩, And.left⟩)
  rw [← lintegral_indicator (hB.preimage hφ₀_meas), hind, lintegral_indicator hA_meas, heq_dens,
    ← hj, himg, ← withDensity_apply _ (hB.inter measurableSet_Ioi), ← expMeasure_eq_withDensity 1,
    ← hRHS]

private lemma pi_expMeasure_image_eq_lintegral {m : ℕ} {φ φ' : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hmono : StrictMonoOn φ (Set.Ici 0)) (hcont : ContinuousOn φ (Set.Ici 0))
    (htop : Tendsto φ atTop atTop) (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (φ' y) y)
    {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) (hS_pos : S ⊆ {y | ∀ i, 0 < y i}) :
    let ψ₀ : ℝ → ℝ := fun z ↦ if 0 < z then Function.invFunOn φ (Set.Ioi 0) z else 0
    let T : Set (Fin m → ℝ) := {z | (∀ i, 0 < z i) ∧ (fun i ↦ ψ₀ (z i)) ∈ S}
    MeasurableSet T ∧
      (∀ z ∈ T, ∃ y ∈ S, ∀ i, z i = φ (y i)) ∧
      (Measure.pi fun _ : Fin m ↦ expMeasure 1) T =
        ∫⁻ y in S, ∏ i : Fin m, ENNReal.ofReal (Real.exp (y i - φ (y i)) * φ' (y i))
          ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1) := by
  intro ψ₀ T
  let φ₀ : ℝ → ℝ := fun y ↦ if 0 < y then φ y else 0
  let w : ℝ → ℝ≥0∞ :=
    fun y ↦ if 0 < y then ENNReal.ofReal (Real.exp (y - φ₀ y) * deriv φ₀ y) else 0
  have hφ₀_meas : Measurable φ₀ :=
    measurable_of_monotoneOn_Ioi_zero (hmono.monotoneOn.mono Set.Ioi_subset_Ici_self)
  have hw_meas : Measurable w := Measurable.ite measurableSet_Ioi
    (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      (measurable_id.sub hφ₀_meas)).mul (measurable_deriv φ₀))) measurable_const
  have hmap1 : ((expMeasure 1).withDensity w).map φ₀ = expMeasure 1 :=
    map_expMeasure_withDensity_eq hφ0 hmono hcont htop hderiv
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hprob_w : IsProbabilityMeasure ((expMeasure 1).withDensity w) := ⟨by
    have huniv : ((expMeasure 1).withDensity w).map φ₀ Set.univ = 1 := by rw [hmap1, measure_univ]
    rwa [Measure.map_apply hφ₀_meas MeasurableSet.univ, Set.preimage_univ] at huniv⟩
  have hsurj := surj_Ioi_of_mono_zero hφ0 hcont htop
  have hψ_mem : ∀ z ∈ Set.Ioi (0 : ℝ), Function.invFunOn φ (Set.Ioi 0) z ∈ Set.Ioi (0 : ℝ) ∧
      φ (Function.invFunOn φ (Set.Ioi 0) z) = z := fun z hz ↦ by
    obtain ⟨y, hy0, rfl⟩ := hsurj hz
    exact ⟨Function.invFunOn_mem ⟨y, hy0, rfl⟩, Function.invFunOn_eq ⟨y, hy0, rfl⟩⟩
  have hψ_mono : MonotoneOn (Function.invFunOn φ (Set.Ioi 0)) (Set.Ioi 0) :=
    fun z₁ hz₁ z₂ hz₂ _ ↦ by
      by_contra! hgt
      linarith [hmono (hψ_mem z₂ hz₂).1.le (hψ_mem z₁ hz₁).1.le hgt,
        (hψ_mem z₁ hz₁).2, (hψ_mem z₂ hz₂).2]
  have hpos_set : MeasurableSet {z : Fin m → ℝ | ∀ i, 0 < z i} := by
    rw [show {z : Fin m → ℝ | ∀ i, 0 < z i} = ⋂ i : Fin m, {z | 0 < z i} from by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  have hT_meas : MeasurableSet T := hpos_set.inter (hS.preimage (measurable_pi_iff.mpr fun i ↦
    (measurable_of_monotoneOn_Ioi_zero hψ_mono).comp (measurable_pi_apply i)))
  have hT_img : ∀ z ∈ T, ∃ y ∈ S, ∀ i, z i = φ (y i) := fun z ⟨hz0, hzS⟩ ↦
    ⟨fun i ↦ ψ₀ (z i), hzS, fun i ↦ by
      simp only [ψ₀, ite_eq_left_iff.mpr fun h ↦ (h (hz0 i)).elim]
      exact (hψ_mem (z i) (hz0 i)).2.symm⟩
  have hφy_pos : ∀ {y : ℝ}, 0 < y → 0 < φ y := fun hy ↦
    hφ0 ▸ hmono (Set.mem_Ici.mpr le_rfl) hy.le hy
  have hleft : ∀ y : Fin m → ℝ, (∀ i, 0 < y i) → (fun i ↦ ψ₀ (φ₀ (y i))) = y :=
    fun y hy_pos ↦ funext fun i ↦ by
      have hφ₀_eq : φ₀ (y i) = φ (y i) := ite_eq_left_iff.mpr fun h ↦ (h (hy_pos i)).elim
      simp only [ψ₀, hφ₀_eq, ite_eq_left_iff.mpr fun h ↦ (h (hφy_pos (hy_pos i))).elim]
      exact (hmono.mono Set.Ioi_subset_Ici_self).injOn.leftInvOn_invFunOn (hy_pos i)
  have hpre : (fun (y : Fin m → ℝ) (i : Fin m) ↦ φ₀ (y i)) ⁻¹' T = S := by
    ext y; constructor
    · rintro ⟨hy0, hyS⟩
      have hy_pos : ∀ i, 0 < y i := fun i ↦ by
        by_contra! hle; have h := hy0 i; simp [φ₀, not_lt.mpr hle] at h
      rwa [hleft y hy_pos] at hyS
    · intro hyS; have hy_pos := hS_pos hyS
      refine ⟨fun i ↦ ?_, by rwa [hleft y hy_pos]⟩
      dsimp only [φ₀]; rw [ite_eq_left_iff.mpr fun h ↦ (h (hy_pos i)).elim]
      exact hφy_pos (hy_pos i)
  have hm_pi : Measurable (fun (y : Fin m → ℝ) (i : Fin m) ↦ φ₀ (y i)) :=
    measurable_pi_iff.mpr fun i ↦ hφ₀_meas.comp (measurable_pi_apply i)
  have hT_eq : (Measure.pi fun _ : Fin m ↦ expMeasure 1) T =
      ∫⁻ y in S, ∏ i : Fin m, w (y i) ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1) := by
    conv_lhs => rw [show (Measure.pi fun _ : Fin m ↦ expMeasure 1) =
      (Measure.pi fun _ : Fin m ↦ (expMeasure 1).withDensity w).map
        (fun (y : Fin m → ℝ) (i : Fin m) ↦ φ₀ (y i)) from by
      rw [Measure.pi_map_pi fun _ ↦ hφ₀_meas.aemeasurable]; simp_rw [hmap1]]
    rw [Measure.map_apply hm_pi hT_meas, hpre,
      TauCeti.pi_withDensity (fun _ : Fin m ↦ expMeasure 1) (fun _ ↦ hw_meas),
      withDensity_apply _ hS]
  refine ⟨hT_meas, hT_img, hT_eq.trans (setLIntegral_congr_fun hS fun y hyS ↦
    Finset.prod_congr rfl fun i _ ↦ ?_)⟩
  have hyi : 0 < y i := hS_pos hyS i
  dsimp only [w, φ₀]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hyi).elim, ite_eq_left_iff.mpr fun h ↦ (h hyi).elim,
    deriv_ite_Ioi_zero hderiv hyi]

/-- Power-rescaled quantile function $U'(t) = U(t^{1/(1-\theta)})$ belongs to
$\mathcal{RV}'_{1/((1-\theta)\alpha)}$. -/
lemma isTailQuantileClass_comp_rpow {U : ℝ → ℝ} {α θ : ℝ} (hα : 0 < α)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hU : IsTailQuantileClass U (1 / α)) :
    IsTailQuantileClass (fun t : ℝ ↦ U (t ^ (1 / (1 - θ)))) (1 / ((1 - θ) * α)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hp : 0 < 1 / (1 - θ) := one_div_pos.mpr h1θ
  refine isTailQuantileClass_iff.mpr ⟨fun _ ht ↦ hU.pos (Real.one_lt_rpow ht hp),
    fun _ hs _ ht hst ↦ hU.monotoneOn (Real.one_lt_rpow hs hp) (Real.one_lt_rpow ht hp)
      (Real.rpow_le_rpow (zero_lt_one.trans hs).le hst hp.le),
    fun t ht ↦ ?_, ⟨(eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦ hU.pos (Real.one_lt_rpow ht hp),
      fun c hc ↦ ?_⟩⟩
  · have hcont_rpow : ContinuousWithinAt (fun s : ℝ ↦ s ^ (1 / (1 - θ))) (Set.Iio t) t :=
      (ContinuousAt.rpow_const continuousAt_id
        (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
    refine (hU.continuousWithinAt (Real.one_lt_rpow ht hp)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont_rpow.tendsto ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with s hs1 hst
    exact Real.rpow_lt_rpow (zero_lt_one.trans hs1).le hst hp
  · have hlim := (hU.isRegularlyVarying.tendsto_div (Real.rpow_pos_of_pos hc (1 / (1 - θ)))).comp
      (tendsto_rpow_atTop hp)
    rw [show (c ^ (1 / (1 - θ))) ^ (1 / α) = c ^ (1 / ((1 - θ) * α)) by
      rw [← Real.rpow_mul hc.le]; congr 1; field_simp [h1θ.ne', hα.ne']] at hlim
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      simp only [Function.comp_apply, Real.mul_rpow hc.le ht.le])

/-! ### 2. Optimality of the Rescaled Hill Estimator (`\label{thm:hill-optimality}`) -/

private lemma tendsto_gammaPrefix_tail_zero {k : ℕ → ℕ} (hk : IsIntermediateSeq k) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {δ : Fin n → ℝ | ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j <
          (k n : ℝ) - (k n : ℝ) ^ ((2 : ℝ) / 3)})
      atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun n ↦ (k n : ℝ) ^ ((1 : ℝ) / 3) / 16
  have hexp_zero : Tendsto (fun n ↦ Real.exp (-b n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        (tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1)).atTop_div_const
        (by norm_num : (0 : ℝ) < 16)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hk.eventually_le 8, hk.eventually_lt] with n hk8 hkn
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hk1 : 1 < k n := by omega
  have hm1 : 1 ≤ k n - 1 := by omega
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
  have hm_cast : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let θn : ℝ := (k n : ℝ) ^ (-1 / 3 : ℝ) / 2
  have hθn_lt1 : θn < 1 := by
    dsimp only [θn]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (show (1 : ℝ) ≤ k n by exact_mod_cast hk1.le)
      (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
  have hkθ : (k n : ℝ) * θn = (k n : ℝ) ^ ((2 : ℝ) / 3) / 2 := by
    dsimp only [θn]
    rw [mul_div_assoc', ← Real.rpow_one_add' hk_pos.le (by norm_num : 1 + (-1 / 3 : ℝ) ≠ 0)]
    norm_num
  have hpow23_ge4 : (4 : ℝ) ≤ (k n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (4 : ℝ) = ((2 : ℝ) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hk8) (by norm_num)
  have hthr_le : (k n : ℝ) - (k n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((k n - 1 : ℕ) : ℝ) * (1 - θn) := by
    rw [hm_cast, show ((k n : ℝ) - 1) * (1 - θn) = (k n : ℝ) - (k n : ℝ) * θn - 1 + θn by ring, hkθ]
    linarith [show (0 : ℝ) ≤ θn by positivity]
  rw [(hasLaw_sum_renyiPrefix_gammaMeasure n (k n) hk1 hkn.le).measureReal_eq
    (p := (· < (k n : ℝ) - (k n : ℝ) ^ ((2 : ℝ) / 3))) measurableSet_Iio]
  let _ : IsProbabilityMeasure (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm1) one_pos
  refine (measureReal_mono (fun _ hx ↦ lt_of_lt_of_le hx hthr_le)).trans
    ((gammaMeasure_real_lt_le hm1 (by positivity) hθn_lt1).trans (Real.exp_le_exp.mpr ?_))
  have hsq : (k n : ℝ) * ((k n : ℝ) ^ (-1 / 3 : ℝ)) ^ 2 = (k n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast ((k n : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_one_add' hk_pos.le (by norm_num : 1 + (-1 / 3 : ℝ) * (2 : ℕ) ≠ 0)]
    norm_num
  have hlb : b n ≤ ((k n - 1 : ℕ) : ℝ) * rateFun θn := calc
    b n = ((k n : ℝ) / 2) * (θn ^ 2 / 2) := by dsimp only [b, θn]; rw [← hsq]; ring
      _ ≤ ((k n - 1 : ℕ) : ℝ) * (θn ^ 2 / 2) := mul_le_mul_of_nonneg_right
          (by rw [hm_cast]; linarith [show (8 : ℝ) ≤ k n by exact_mod_cast hk8]) (by positivity)
      _ ≤ ((k n - 1 : ℕ) : ℝ) * rateFun θn := mul_le_mul_of_nonneg_left
          (rateFun_sq_div_two_le (by positivity) hθn_lt1) (Nat.cast_nonneg _)
  linarith

private lemma tendsto_renyiOrderDec_tail_zero {k : ℕ → ℕ} (hk : IsIntermediateSeq k) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {δ : Fin n → ℝ | renyiOrderDec n δ (k n) < Real.log ((n : ℝ) / (k n : ℝ)) - 1})
      atTop (𝓝 0) := by
  let μ : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1
  have _ : ∀ n, IsProbabilityMeasure (μ n) := fun _ ↦
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    inferInstance
  let lam : ℕ → ℝ := fun n ↦ Real.sqrt (k n : ℝ)
  have hlam : Tendsto lam atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1)
  have ho : Tendsto (fun n ↦ lam n / (k n : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hlam).congr' ((hk.eventually_le 1).mono fun n hk1 ↦ ?_)
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    dsimp only [Function.comp_apply, lam]
    rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos.mpr hk_pos).ne' hk_pos.ne', one_mul,
      Real.mul_self_sqrt hk_pos.le]
  have hld := intermediate_exp_orderStat_ld_of_littleO hk (hlam.eventually_gt_atTop 0) ho
    (Real.one_lt_exp_iff.mpr one_pos)
  simp only [Real.log_exp] at hld
  let G : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
    {e : Fin n → ℝ | Real.log ((n : ℝ) / (k n : ℝ)) - 1 ≤ decOrderStatFin e (k n)}
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦
    measurableSet_le measurable_const (measurable_decOrderStatFin n (k n))
  have hcompl_eq : ∀ n, (G n)ᶜ =
      {e : Fin n → ℝ | decOrderStatFin e (k n) < Real.log ((n : ℝ) / (k n : ℝ)) - 1} :=
    fun n ↦ by ext e; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hG_one := (tendsto_measure_one_of_compl_ld (P := μ) hG_meas hlam
    (by simpa only [hcompl_eq] using hld)).2
  have hcompl_zero : Tendsto (fun n ↦ (μ n).real (G n)ᶜ) atTop (𝓝 0) := by
    rw [show (fun n ↦ (μ n).real (G n)ᶜ) = fun n ↦ 1 - (μ n).real (G n) from
      funext fun n ↦ by rw [measureReal_compl (hG_meas n), probReal_univ]]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hG_one
  refine hcompl_zero.congr' ?_
  filter_upwards [hk.eventually_le 1, hk.eventually_lt] with n hk1 hkn
  let idx : Fin n := ⟨k n - 1, by omega⟩
  have hs : MeasurableSet {y : Fin n → ℝ | y idx < Real.log ((n : ℝ) / (k n : ℝ)) - 1} :=
    measurableSet_lt (measurable_pi_apply idx) measurable_const
  have hproj := congrArg (fun m : Measure (Fin n → ℝ) ↦
    m.real {y : Fin n → ℝ | y idx < Real.log ((n : ℝ) / (k n : ℝ)) - 1})
    (map_renyiOrderDec_expMeasure_eq_map_decOrderStat n)
  rw [map_measureReal_apply (measurable_renyiOrderDec_tuple n) hs,
    map_measureReal_apply (measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin n (i.1 + 1)) hs]
    at hproj
  have h1 : (fun δ (i : Fin n) ↦ renyiOrderDec n δ (i.1 + 1)) ⁻¹'
      {y : Fin n → ℝ | y idx < Real.log ((n : ℝ) / (k n : ℝ)) - 1} =
      {δ : Fin n → ℝ | renyiOrderDec n δ (k n) < Real.log ((n : ℝ) / (k n : ℝ)) - 1} := by
    ext δ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, idx, Nat.sub_add_cancel hk1]
  have h2 : (fun e (i : Fin n) ↦ decOrderStatFin e (i.1 + 1)) ⁻¹'
      {y : Fin n → ℝ | y idx < Real.log ((n : ℝ) / (k n : ℝ)) - 1} = (G n)ᶜ := by
    ext e; simp only [Set.mem_preimage, Set.mem_ofPred_eq, idx, Nat.sub_add_cancel hk1, hcompl_eq]
  rw [h1, h2] at hproj; exact hproj.symm

private def logUExp (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (U (Real.exp t))

private def nrvSupErr (U : ℝ → ℝ) (α t : ℝ) : ℝ :=
  sSup ((fun s ↦ |α * deriv (logUExp U) s - 1|) '' Set.Ici t)

private lemma exists_nrv_threshold {U : ℝ → ℝ} {α θ : ℝ} (hα : 0 < α)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hU : IsTailQuantileClass U (1 / α))
    (hU_nrv : IsNormalizedRegularlyVarying U (1 / α)) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧
      (∀ s ≥ t₀, 0 < U (Real.exp s) ∧ DifferentiableAt ℝ (logUExp U) s ∧
        |α * deriv (logUExp U) s - 1| ≤ θ / 3) ∧
      Tendsto (nrvSupErr U α) atTop (𝓝 0) := by
  have hθ0 : 0 < θ := hθ.1
  have hnrv := (isNormalizedRegularlyVarying_def U (1 / α)).mp hU_nrv
  have hpos_ev : ∀ᶠ t in atTop, 0 < U (Real.exp t) :=
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop 1)).mono fun _ ht ↦ hU.pos ht
  have hderiv_ev : ∀ᶠ t in atTop,
      HasDerivAt (logUExp U) (Real.exp t * deriv U (Real.exp t) / U (Real.exp t)) t := by
    filter_upwards [Real.tendsto_exp_atTop.eventually hnrv.1, hpos_ev] with t hd hp
    change HasDerivAt (fun s ↦ Real.log (U (Real.exp s))) _ t
    exact ((hd.hasDerivAt.comp t (Real.hasDerivAt_exp t)).log hp.ne').congr_deriv
      (by dsimp only [Function.comp_apply]; ring)
  have hlim_err : Tendsto (fun s ↦ |α * deriv (logUExp U) s - 1|) atTop (𝓝 0) := by
    have hmul : Tendsto (fun s ↦ α * deriv (logUExp U) s - 1) atTop (𝓝 (α * (1 / α) - 1)) :=
      (tendsto_const_nhds.mul ((hnrv.2.comp Real.tendsto_exp_atTop).congr'
        (hderiv_ev.mono fun _ ht ↦ ht.deriv.symm))).sub tendsto_const_nhds
    rw [mul_one_div_cancel hα.ne', sub_self] at hmul; simpa using hmul.abs
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and
    (hpos_ev.and (hderiv_ev.and (hlim_err.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by linarith : (0 : ℝ) < θ / 3))))))
  refine ⟨t₀, (ht₀ t₀ le_rfl).1, fun s hs ↦ ?_, ?_⟩
  · obtain ⟨_, hp, hd, herr⟩ := ht₀ s hs
    rw [Real.dist_eq, sub_zero, abs_abs] at herr; exact ⟨hp, hd.differentiableAt, herr.le⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim_err.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨max t₀ T, fun t ht ↦ ?_⟩
    have hbd : ∀ x ∈ (fun s ↦ |α * deriv (logUExp U) s - 1|) '' Set.Ici t, x ≤ ε / 2 := by
      rintro _ ⟨s, hs, rfl⟩; exact (hT s ((le_max_right _ _).trans ht |>.trans hs)).le
    have hle : nrvSupErr U α t ≤ ε / 2 := csSup_le ⟨_, ⟨t, Set.self_mem_Ici, rfl⟩⟩ hbd
    have h0 : 0 ≤ nrvSupErr U α t :=
      (abs_nonneg _).trans (le_csSup ⟨ε / 2, hbd⟩ ⟨t, Set.self_mem_Ici, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; dsimp only [nrvSupErr] at *; linarith

private def rhoMap (U : ℝ → ℝ) (θ t y : ℝ) : ℝ :=
  Function.invFunOn
    (fun z ↦ logUExp U ((t + z) / (1 - θ)) - logUExp U (t / (1 - θ)))
    (Set.Ici 0) (logUExp U (t + y) - logUExp U t)

private def rhoDeriv (U : ℝ → ℝ) (θ t y : ℝ) : ℝ :=
  (1 - θ) * (deriv (logUExp U) (t + y) / deriv (logUExp U) ((t + rhoMap U θ t y) / (1 - θ)))

private lemma rho_properties {U : ℝ → ℝ} {α θ t₀ t : ℝ} (hα : 0 < α)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (ht₀_pos : 1 ≤ t₀) (ht : t₀ ≤ t)
    (hψ : ∀ s ≥ t₀, 0 < U (Real.exp s) ∧ DifferentiableAt ℝ (logUExp U) s ∧
      |α * deriv (logUExp U) s - 1| ≤ θ / 3) :
    0 ≤ nrvSupErr U α t ∧ nrvSupErr U α t ≤ θ / 3 ∧
      rhoMap U θ t 0 = 0 ∧ StrictMonoOn (rhoMap U θ t) (Set.Ici 0) ∧
      ContinuousOn (rhoMap U θ t) (Set.Ici 0) ∧ Tendsto (rhoMap U θ t) atTop atTop ∧
      (∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (rhoMap U θ t) (rhoDeriv U θ t y) y) ∧
      (∀ y ≥ (0 : ℝ),
        U (Real.exp ((t + rhoMap U θ t y) / (1 - θ))) / U (Real.exp (t / (1 - θ))) =
          U (Real.exp (t + y)) / U (Real.exp t)) ∧
      (∀ y ∈ Set.Ioi (0 : ℝ),
        (1 - θ) * ((1 - nrvSupErr U α t) / (1 + nrvSupErr U α t)) ≤ rhoDeriv U θ t y ∧
          rhoDeriv U θ t y ≤ (1 - θ) * ((1 + nrvSupErr U α t) / (1 - nrvSupErr U α t))) ∧
      (∀ y ≥ (0 : ℝ),
        rhoMap U θ t y ≤ (1 - θ) * ((1 + nrvSupErr U α t) / (1 - nrvSupErr U α t)) * y) := by
  let ψ := logUExp U; let ε' := nrvSupErr U α t
  let g₁ : ℝ → ℝ := fun z ↦ ψ ((t + z) / (1 - θ)) - ψ (t / (1 - θ))
  let g₂ : ℝ → ℝ := fun y ↦ ψ (t + y) - ψ t
  let ρ := rhoMap U θ t; let ρ' := rhoDeriv U θ t
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hε'_bdd : BddAbove ((fun s ↦ |α * deriv ψ s - 1|) '' Set.Ici t) :=
    ⟨θ / 3, by rintro _ ⟨s, hs, rfl⟩; exact (hψ s (ht.trans hs)).2.2⟩
  have hε'_nn : 0 ≤ ε' := (abs_nonneg _).trans (le_csSup hε'_bdd ⟨t, Set.self_mem_Ici, rfl⟩)
  have hε'_le : ε' ≤ θ / 3 := csSup_le ⟨_, t, Set.self_mem_Ici, rfl⟩
    (by rintro _ ⟨s, hs, rfl⟩; exact (hψ s (ht.trans hs)).2.2)
  have hderiv_lb : ∀ s ≥ t₀, 2 / (3 * α) ≤ deriv ψ s := fun s hs ↦ by
    have := (abs_le.mp (hψ s hs).2.2).1; have : 2 / 3 ≤ α * deriv ψ s := by linarith [hθ.2]
    rw [div_le_iff₀ (mul_pos (by norm_num) hα)]; linarith
  have hψ_diff : ∀ s ≥ t₀, DifferentiableAt ℝ ψ s := fun s hs ↦ (hψ s hs).2.1
  have hψ_cont : ContinuousOn ψ (Set.Ici t₀) :=
    fun s hs ↦ (hψ_diff s hs).continuousAt.continuousWithinAt
  have hψ_mono : StrictMonoOn ψ (Set.Ici t₀) := strictMonoOn_of_deriv_pos (convex_Ici t₀)
    hψ_cont fun s hs ↦ by rw [interior_Ici] at hs; linarith [hderiv_lb s hs.le,
      show (0 : ℝ) < 2 / (3 * α) by positivity]
  have hψ_top : Tendsto ψ atTop atTop := by
    have hψ_lb : ∀ s ≥ t₀, ψ t₀ + (2 / (3 * α)) * (s - t₀) ≤ ψ s := fun s hs ↦ by
      have hmvt := (convex_Ici t₀).image_sub_le_mul_sub_of_deriv_le (f := fun u ↦ -ψ u)
        hψ_cont.neg (fun u hu ↦ (hψ_diff u (interior_subset hu)).neg.differentiableWithinAt)
        (C := -(2 / (3 * α))) (fun u hu ↦ by
          rw [interior_Ici] at hu
          rw [show (fun u ↦ -ψ u) = -ψ from rfl, (hψ_diff u hu.le).hasDerivAt.neg.deriv]
          linarith [hderiv_lb u hu.le]) t₀ Set.self_mem_Ici s hs hs
      linarith
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop t₀).mono hψ_lb)
      (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_right _ (-t₀) tendsto_id)))
  have ht_div_ge : t ≤ t / (1 - θ) := le_div_self (by linarith) h1θ (sub_lt_self 1 hθ.1).le
  have ht_div_mem : ∀ z ≥ (0 : ℝ), t₀ ≤ (t + z) / (1 - θ) := fun z hz ↦
    (ht.trans ht_div_ge).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hz) h1θ.le)
  have hg₁_0 : g₁ 0 = 0 := by simp [g₁]
  have hg₂_0 : g₂ 0 = 0 := by simp [g₂]
  have hg₁_mono : StrictMonoOn g₁ (Set.Ici 0) := fun a ha b hb _ ↦ sub_lt_sub_right
    (hψ_mono (ht_div_mem a ha) (ht_div_mem b hb) (div_lt_div_of_pos_right (by linarith) h1θ)) _
  have hg₂_mono : StrictMonoOn g₂ (Set.Ici 0) := fun a ha b hb _ ↦ sub_lt_sub_right
    (hψ_mono (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ha]))
      (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hb])) (by linarith)) _
  have hg₁_cont : ContinuousOn g₁ (Set.Ici 0) :=
    (hψ_cont.comp ((continuousOn_const.add continuousOn_id).div_const (1 - θ))
      fun z hz ↦ ht_div_mem z (Set.mem_Ici.mp hz)).sub continuousOn_const
  have hg₂_cont : ContinuousOn g₂ (Set.Ici 0) :=
    (hψ_cont.comp (continuous_const.add continuous_id).continuousOn
      fun y hy ↦ by change t₀ ≤ t + y; linarith [Set.mem_Ici.mp hy]).sub continuousOn_const
  have hg₁_surj : Set.Ici (0 : ℝ) ⊆ g₁ '' Set.Ici 0 := by
    simpa only [hg₁_0] using intermediate_value_Ici hg₁_cont
      ((hψ_top.comp ((tendsto_const_nhds.add_atTop tendsto_id).atTop_div_const h1θ)).atTop_add
        tendsto_const_nhds)
  have hg₂_surj : Set.Ici (0 : ℝ) ⊆ g₂ '' Set.Ici 0 := by
    simpa only [hg₂_0] using intermediate_value_Ici hg₂_cont
      ((hψ_top.comp (tendsto_const_nhds.add_atTop tendsto_id)).atTop_add tendsto_const_nhds)
  have hρ_prop : ∀ y ≥ (0 : ℝ), 0 ≤ ρ y ∧ g₁ (ρ y) = g₂ y := fun y hy ↦
    have hmem : g₂ y ∈ g₁ '' Set.Ici 0 :=
      hg₁_surj (by rw [← hg₂_0]; exact hg₂_mono.monotoneOn le_rfl hy hy)
    ⟨Function.invFunOn_mem hmem, Function.invFunOn_eq hmem⟩
  have hρ_0 : ρ 0 = 0 := hg₁_mono.injOn (hρ_prop 0 le_rfl).1 Set.self_mem_Ici
    (by rw [(hρ_prop 0 le_rfl).2, hg₂_0, hg₁_0])
  have hρ_mono : StrictMonoOn ρ (Set.Ici 0) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    have h1 := hρ_prop y₁ hy₁; have h2 := hρ_prop y₂ hy₂
    have hglt : g₁ (ρ y₁) < g₁ (ρ y₂) := by rw [h1.2, h2.2]; exact hg₂_mono hy₁ hy₂ hlt
    by_contra! hle; exact (hg₁_mono.monotoneOn h2.1 h1.1 hle).not_gt hglt
  have hρ_surj : Set.Ici (0 : ℝ) ⊆ ρ '' Set.Ici 0 := fun z hz ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hg₂_surj (by rw [← hg₁_0]; exact hg₁_mono.monotoneOn le_rfl hz hz)
    exact ⟨y, hy, hg₁_mono.injOn (hρ_prop y hy).1 hz ((hρ_prop y hy).2.trans hy_eq)⟩
  have hρ_cont : ContinuousOn ρ (Set.Ici 0) := fun y hy ↦ by
    rcases hy.eq_or_lt with rfl | hy_pos
    · refine hρ_mono.continuousWithinAt_right_of_surjOn self_mem_nhdsWithin ?_
      rw [hρ_0]; exact Set.Ioi_subset_Ici_self.trans hρ_surj
    · have himg : ρ '' Set.Ioi 0 = Set.Ioi 0 := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; rw [← hρ_0]; exact hρ_mono Set.self_mem_Ici hw.le hw
        · intro hz; obtain ⟨w, hw, rfl⟩ := hρ_surj hz.le
          exact ⟨w, lt_of_le_of_ne hw (fun h ↦ by subst h; rw [hρ_0] at hz; exact hz.false), rfl⟩
      refine (hρ_mono.mono Set.Ioi_subset_Ici_self).continuousAt_of_image_mem_nhds
        (isOpen_Ioi.mem_nhds hy_pos) ?_ |>.continuousWithinAt
      rw [himg]; refine isOpen_Ioi.mem_nhds ?_
      rw [← hρ_0]; exact hρ_mono Set.self_mem_Ici hy_pos.le hy_pos
  have hρ_top : Tendsto ρ atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    obtain ⟨y, hy, hy_eq⟩ := hg₂_surj (by
      have := hg₁_mono.monotoneOn Set.self_mem_Ici (le_max_left (0 : ℝ) M) (le_max_left 0 M)
      rwa [hg₁_0] at this)
    refine ⟨y, fun u hu ↦ ?_⟩
    have hρy_eq : ρ y = max 0 M :=
      hg₁_mono.injOn (hρ_prop y hy).1 (le_max_left _ _) ((hρ_prop y hy).2.trans hy_eq)
    linarith [hρ_mono.monotoneOn hy (hy.trans hu) hu, le_max_right (0 : ℝ) M]
  have hρ_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt ρ (ρ' y) y := fun y hy ↦ by
    have hρy_nn : 0 ≤ ρ y := (hρ_prop y hy.le).1
    have hg₁_d : HasDerivAt g₁ (deriv ψ ((t + ρ y) / (1 - θ)) / (1 - θ)) (ρ y) := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (t + u) / (1 - θ)) (1 / (1 - θ)) (ρ y) :=
        (((hasDerivAt_id _).const_add t).div_const (1 - θ)).congr_deriv (by ring)
      exact (((hψ_diff _ (ht_div_mem (ρ y) hρy_nn)).hasDerivAt.comp (ρ y) hlin).sub_const
        (ψ (t / (1 - θ)))).congr_deriv (by ring)
    have hg₂_d : HasDerivAt g₂ (deriv ψ (t + y)) y :=
      (((hψ_diff (t + y) (by linarith [Set.mem_Ioi.mp hy])).hasDerivAt.comp y
        ((hasDerivAt_id y).const_add t)).sub_const (ψ t)).congr_deriv (by ring)
    have hderiv_nz : deriv ψ ((t + ρ y) / (1 - θ)) / (1 - θ) ≠ 0 := (div_pos
      (lt_of_lt_of_le (by positivity) (hderiv_lb _ (ht_div_mem (ρ y) hρy_nn))) h1θ).ne'
    have hcomp : g₁ ∘ ρ =ᶠ[𝓝 y] g₂ :=
      eventually_nhds_iff.mpr ⟨Set.Ioi 0, fun u hu ↦ (hρ_prop u hu.le).2, isOpen_Ioi, hy⟩
    exact (HasDerivAt.of_comp_left ((hρ_cont y hy.le).continuousAt (Ici_mem_nhds hy))
      hg₁_d hg₂_d hderiv_nz hcomp).congr_deriv
      (by dsimp only [ρ', rhoDeriv, ψ, ρ]; field_simp [h1θ.ne'])
  have hratio_eq : ∀ y ≥ (0 : ℝ), U (Real.exp ((t + ρ y) / (1 - θ))) / U (Real.exp (t / (1 - θ))) =
      U (Real.exp (t + y)) / U (Real.exp t) := fun y hy ↦ by
    have hexp := congrArg Real.exp (hρ_prop y hy).2
    dsimp only [g₁, g₂, ψ, logUExp] at hexp
    rwa [Real.exp_sub, Real.exp_sub,
      Real.exp_log (hψ ((t + ρ y) / (1 - θ)) (ht_div_mem (ρ y) (hρ_prop y hy).1)).1,
      Real.exp_log (hψ (t / (1 - θ)) (ht.trans ht_div_ge)).1,
      Real.exp_log (hψ (t + y) (by linarith)).1, Real.exp_log (hψ t ht).1] at hexp
  have hρ'_bds : ∀ y ∈ Set.Ioi (0 : ℝ),
      (1 - θ) * ((1 - ε') / (1 + ε')) ≤ ρ' y ∧ ρ' y ≤ (1 - θ) * ((1 + ε') / (1 - ε')) :=
    fun y hy ↦ by
      have hρy_nn : 0 ≤ ρ y := (hρ_prop y hy.le).1
      have hbd : ∀ s ≥ t, 1 - ε' ≤ α * deriv ψ s ∧ α * deriv ψ s ≤ 1 + ε' := fun s hs ↦
        have hle : |α * deriv ψ s - 1| ≤ ε' := le_csSup hε'_bdd ⟨s, hs, rfl⟩
        ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
      have hbd1 := hbd (t + y) (by linarith [Set.mem_Ioi.mp hy])
      have hbd2 := hbd ((t + ρ y) / (1 - θ)) (ht_div_ge.trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hρy_nn) h1θ.le))
      have hden_pos : 0 < α * deriv ψ ((t + ρ y) / (1 - θ)) :=
        mul_pos hα (lt_of_lt_of_le (by positivity) (hderiv_lb _ (ht_div_mem (ρ y) hρy_nn)))
      dsimp only [ρ', rhoDeriv]
      rw [show deriv ψ (t + y) / deriv ψ ((t + ρ y) / (1 - θ)) =
          (α * deriv ψ (t + y)) / (α * deriv ψ ((t + ρ y) / (1 - θ))) by field_simp [hα.ne']]
      exact ⟨mul_le_mul_of_nonneg_left (div_le_div₀ (by linarith [hθ.2]) hbd1.1 hden_pos hbd2.2)
          h1θ.le,
        mul_le_mul_of_nonneg_left (div_le_div₀ (by linarith [hθ.2]) hbd1.2 (by linarith [hθ.2])
          hbd2.1) h1θ.le⟩
  have hρ_ub : ∀ y ≥ (0 : ℝ), ρ y ≤ (1 - θ) * ((1 + ε') / (1 - ε')) * y := fun y hy ↦ by
    have hmvt := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le hρ_cont
      (fun u hu ↦ (hρ_deriv u (by rwa [interior_Ici] at hu)).differentiableAt
        |>.differentiableWithinAt)
      (C := (1 - θ) * ((1 + ε') / (1 - ε')))
      (fun u hu ↦ by rw [interior_Ici] at hu; rw [(hρ_deriv u hu).deriv]; exact (hρ'_bds u hu).2)
      0 Set.self_mem_Ici y hy hy
    rwa [hρ_0, sub_zero, sub_zero] at hmvt
  exact ⟨hε'_nn, hε'_le, hρ_0, hρ_mono, hρ_cont, hρ_top, hρ_deriv, hratio_eq, hρ'_bds, hρ_ub⟩

private def ckBound (θ : ℝ) (k : ℕ) (ε' : ℝ) : ℝ :=
  ((k : ℝ) - 1) * (Real.log (1 - θ) + Real.log ((1 - ε') / (1 + ε'))) +
    (θ - 2 * (1 - θ) * ε' / (1 - ε')) * ((k : ℝ) - (k : ℝ) ^ ((2 : ℝ) / 3))

private lemma ckBound_antitone {θ : ℝ} {k : ℕ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hk : 1 ≤ k)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) : ckBound θ k b ≤ ckBound θ k a := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  have hk23 : (0 : ℝ) ≤ (k : ℝ) - (k : ℝ) ^ ((2 : ℝ) / 3) := by
    have h2 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ k by exact_mod_cast hk)
      (by norm_num : (2 : ℝ) / 3 ≤ 1)
    rw [Real.rpow_one] at h2; linarith
  have hlog : Real.log ((1 - b) / (1 + b)) ≤ Real.log ((1 - a) / (1 + a)) :=
    Real.log_le_log (div_pos (by linarith) (by linarith))
      (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))
  have hfrac : a / (1 - a) ≤ b / (1 - b) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hlin : θ - 2 * (1 - θ) * b / (1 - b) ≤ θ - 2 * (1 - θ) * a / (1 - a) := by
    have h2 := mul_le_mul_of_nonneg_left hfrac (by linarith [hθ.2] : 0 ≤ 2 * (1 - θ))
    linarith [show 2 * (1 - θ) * a / (1 - a) = 2 * (1 - θ) * (a / (1 - a)) by ring,
      show 2 * (1 - θ) * b / (1 - b) = 2 * (1 - θ) * (b / (1 - b)) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) hk1)
    (mul_le_mul_of_nonneg_right hlin hk23)

private lemma exp_sub_rho_mul_deriv_ge {θ ε' y ρy ρ'y : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hε'_nn : 0 ≤ ε') (hε'_lt1 : ε' < 1)
    (hρy : ρy ≤ (1 - θ) * ((1 + ε') / (1 - ε')) * y)
    (hρ'y : (1 - θ) * ((1 - ε') / (1 + ε')) ≤ ρ'y) :
    Real.exp (Real.log (1 - θ) + Real.log ((1 - ε') / (1 + ε')) +
        (θ - 2 * (1 - θ) * ε' / (1 - ε')) * y) ≤ Real.exp (y - ρy) * ρ'y := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have h1m : 0 < 1 - ε' := sub_pos.mpr hε'_lt1
  have hid : 1 - (1 - θ) * ((1 + ε') / (1 - ε')) = θ - 2 * (1 - θ) * ε' / (1 - ε') := by
    field_simp [h1m.ne']; ring
  have hexp_ge : Real.exp ((θ - 2 * (1 - θ) * ε' / (1 - ε')) * y) ≤ Real.exp (y - ρy) :=
    Real.exp_le_exp.mpr (by rw [← hid]; linarith)
  have hcoef : (1 - θ) * ((1 - ε') / (1 + ε')) =
      Real.exp (Real.log (1 - θ) + Real.log ((1 - ε') / (1 + ε'))) := by
    rw [Real.exp_add, Real.exp_log h1θ, Real.exp_log (div_pos h1m (by linarith))]
  rw [Real.exp_add, ← hcoef, mul_comm (Real.exp (y - ρy))]
  exact mul_le_mul hρ'y hexp_ge (Real.exp_pos _).le
    ((mul_pos h1θ (div_pos h1m (by linarith))).le.trans hρ'y)

private lemma prod_ofReal_exp_sub_rho_ge {k : ℕ} {θ ε' ε'_k : ℝ} {y : Fin (k - 1) → ℝ}
    {ρ ρ' : ℝ → ℝ} (hk : 2 ≤ k) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hε'_nn : 0 ≤ ε') (hε'_le : ε' ≤ ε'_k) (hε'_k : ε'_k ≤ θ / 3)
    (hysum : (k : ℝ) - (k : ℝ) ^ ((2 : ℝ) / 3) ≤ ∑ i : Fin (k - 1), y i)
    (hρ_ub : ∀ i, ρ (y i) ≤ (1 - θ) * ((1 + ε') / (1 - ε')) * y i)
    (hρ'_lb : ∀ i, (1 - θ) * ((1 - ε') / (1 + ε')) ≤ ρ' (y i)) :
    ENNReal.ofReal (Real.exp (ckBound θ k ε'_k)) ≤
      ∏ i : Fin (k - 1), ENNReal.ofReal (Real.exp (y i - ρ (y i)) * ρ' (y i)) := by
  have hε'_k_lt1 : ε'_k < 1 := by linarith [hθ.2]
  have hε'_lt1 : ε' < 1 := hε'_le.trans_lt hε'_k_lt1
  have hcoeff_nn : 0 ≤ θ - 2 * (1 - θ) * ε' / (1 - ε') := by
    have hε'3 : ε' ≤ θ / 3 := hε'_le.trans hε'_k
    rw [sub_nonneg, div_le_iff₀ (sub_pos.mpr hε'_lt1)]; nlinarith [hθ.1, hθ.2]
  refine le_trans ?_ (Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal
    (exp_sub_rho_mul_deriv_ge hθ hε'_nn hε'_lt1 (hρ_ub i) (hρ'_lb i)))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    ((ckBound_antitone hθ (by omega) hε'_nn hε'_le hε'_k_lt1).trans ?_))
  dsimp only [ckBound]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_left hysum hcoeff_nn]

private lemma tendsto_ckBound_div {k : ℕ → ℕ} {θ : ℝ} {ε_seq : ℕ → ℝ}
    (hk : IsIntermediateSeq k) (hε : Tendsto ε_seq atTop (𝓝 0)) :
    Tendsto (fun n ↦ ckBound θ (k n) (ε_seq n) / (k n : ℝ)) atTop (𝓝 (-rateFun θ)) := by
  have hk_top : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1
  have hk1_lim : Tendsto (fun n ↦ ((k n : ℝ) - 1) / (k n : ℝ)) atTop (𝓝 1) :=
    (by simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hk_top) :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k n : ℝ)⁻¹) atTop (𝓝 1)).congr'
      ((hk.eventually_le 1).mono fun n hk1 ↦ by field_simp [(Nat.cast_pos.mpr hk1).ne'])
  have hk23_lim : Tendsto (fun n ↦ ((k n : ℝ) - (k n : ℝ) ^ ((2 : ℝ) / 3)) / (k n : ℝ))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hk_top)
    refine hsub.congr' ((hk.eventually_le 1).mono fun n hk1 ↦ ?_)
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    dsimp only; rw [eq_comm, sub_div, div_self hk_pos.ne']; congr 1
    conv_lhs => rhs; rw [← Real.rpow_one (k n : ℝ)]
    rw [← Real.rpow_sub hk_pos]; norm_num
  have hlog_lim : Tendsto (fun n ↦ Real.log (1 - θ) + Real.log ((1 - ε_seq n) / (1 + ε_seq n)))
      atTop (𝓝 (Real.log (1 - θ))) := by
    have hcont : ContinuousAt (fun e : ℝ ↦ Real.log (1 - θ) + Real.log ((1 - e) / (1 + e))) 0 :=
      continuousAt_const.add (((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num)).log (by norm_num))
    simpa [Function.comp_def] using hcont.tendsto.comp hε
  have hcoef_lim : Tendsto (fun n ↦ θ - 2 * (1 - θ) * ε_seq n / (1 - ε_seq n)) atTop (𝓝 θ) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul hε).div (tendsto_const_nhds.sub hε) (by norm_num))
  have hcomb := (hk1_lim.mul hlog_lim).add (hcoef_lim.mul hk23_lim)
  rw [one_mul, mul_one, show Real.log (1 - θ) + θ = -rateFun θ by rw [rateFun_def]; ring] at hcomb
  exact hcomb.congr' ((hk.eventually_le 1).mono fun n hk1 ↦ by
    dsimp only [ckBound]; field_simp [(Nat.cast_pos.mpr hk1).ne'])

/-- Almost every sample from a finite product of standard exponential measures has strictly
positive coordinates. -/
lemma ae_pos_pi_expMeasure (n : ℕ) :
    ∀ᵐ δ ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1), ∀ j : Fin n, 0 < δ j := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ae_all_iff.mpr fun j ↦
    (Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)

private lemma ae_pos_renyiOrderDec_pi (n : ℕ) :
    ∀ᵐ δ ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1),
      ∀ i : Fin n, 0 < renyiOrderDec n δ (i.1 + 1) := by
  filter_upwards [ae_pos_pi_expMeasure n] with δ hδ i
  rw [renyiOrderDec_def]
  have hsingle := Finset.single_le_sum
    (f := fun j : Fin n ↦ if i.1 + 1 ≤ j.1 + 1 then δ j / ((j.1 : ℝ) + 1) else 0)
    (fun j _ ↦ by split_ifs <;> [exact div_nonneg (hδ j).le (by positivity); exact le_rfl])
    (Finset.mem_univ i)
  rw [ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)] at hsingle
  exact (div_pos (hδ i) (by positivity)).trans_le hsingle

/-- Expresses the tail probability of an estimator applied to the top `k'` order statistics of
`n` i.i.d. `rvLaw U` samples in terms of Rényi exponential order statistics. -/
lemma pi_rvLaw_topOrderStats_eq {n k' : ℕ} (hkn : k' ≤ n) {U : ℝ → ℝ}
    (hmono : MonotoneOn U (Set.Ioi 1)) {α' : ℝ} {αhat : (Fin k' → ℝ) → ℝ≥0∞}
    (hmeas : Measurable αhat) :
    (Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal α' < αhat (topOrderStats k' x)} =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | ENNReal.ofReal α' <
          αhat (fun i : Fin k' ↦ tailRestrict U (Real.exp (renyiOrderDec n δ (i.1 + 1))))} := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  have hmap := map_topOrderStats_rvLaw_eq_map_renyiOrderDec hmono hkn
  have hs : MeasurableSet {y : Fin k' → ℝ | ENNReal.ofReal α' < αhat y} :=
    measurableSet_lt measurable_const hmeas
  have hm2 : Measurable (fun δ : Fin n → ℝ ↦
      fun i : Fin k' ↦ tailRestrict U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_tailRestrict hmono).comp Real.measurable_exp).comp
        (measurable_renyiOrderDec n (i.1 + 1))
  have hmap_tr : μ.map (fun δ (i : Fin k') ↦ U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) =
      μ.map (fun δ (i : Fin k') ↦
        tailRestrict U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_pos_renyiOrderDec_pi n] with δ hδ; funext i
    rw [tailRestrict_def, ite_eq_left_iff.mpr
      (fun h ↦ (h (Real.one_lt_exp_iff.mpr (hδ ⟨i.1, lt_of_lt_of_le i.2 hkn⟩))).elim)]
  rw [hmap_tr] at hmap
  have hpe := congrArg (fun m : Measure (Fin k' → ℝ) ↦
    m {y : Fin k' → ℝ | ENNReal.ofReal α' < αhat y}) hmap
  rwa [Measure.map_apply (measurable_topOrderStats n k') hs, Measure.map_apply hm2 hs] at hpe

private lemma prod_measure_Ici_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₁ : Measure α) (ν₂ : Measure β) [SFinite ν₁] [SFinite ν₂]
    {s : Set β} (hs : MeasurableSet s) {B : Set (α × β)} (hB : MeasurableSet B)
    (hsub : ∀ a b, (a, b) ∈ B → b ∈ s) :
    (ν₁.prod ν₂) B = ∫⁻ b in s, ν₁ {a | (a, b) ∈ B} ∂ν₂ := by
  rw [Measure.prod_apply_symm hB, ← lintegral_indicator hs]
  refine lintegral_congr fun b ↦ ?_
  by_cases hb : b ∈ s
  · rw [Set.indicator_of_mem hb]; rfl
  · rw [Set.indicator_of_notMem hb,
      show (fun a ↦ (a, b)) ⁻¹' B = ∅ from
        Set.eq_empty_of_forall_notMem fun a ha ↦ hb (hsub a b ha), measure_empty]

private def combineOrder (k' : ℕ) (t : ℝ) (u : Fin (k' - 1) → ℝ) (i : Fin k') : ℝ :=
  if h : i.1 < k' - 1 then t + u ⟨i.1, h⟩ else t

private def shiftEval {k' : ℕ} (αhat : (Fin k' → ℝ) → ℝ≥0∞) (U₁ : ℝ → ℝ)
    (u : Fin (k' - 1) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  αhat (fun i : Fin k' ↦ tailRestrict U₁ (Real.exp (combineOrder k' t u i)))

private def sliceB₁ {k' : ℕ} (αhat : (Fin k' → ℝ) → ℝ≥0∞) (U : ℝ → ℝ)
    (t_k_n α' : ℝ) : Set ((Fin (k' - 1) → ℝ) × ℝ) :=
  {p | t_k_n ≤ p.2 ∧ ENNReal.ofReal α' < shiftEval αhat U p.1 p.2 ∧
    (k' : ℝ) - (k' : ℝ) ^ ((2 : ℝ) / 3) ≤ ∑ i : Fin (k' - 1), p.1 i ∧
    ∀ i : Fin (k' - 1), 0 ≤ p.1 i}

private def sliceB₂ {k' : ℕ} (αhat : (Fin k' → ℝ) → ℝ≥0∞) (U' : ℝ → ℝ)
    (t_k_n α' : ℝ) : Set ((Fin (k' - 1) → ℝ) × ℝ) :=
  {p | t_k_n ≤ p.2 ∧ ENNReal.ofReal α' < shiftEval αhat U' p.1 p.2 ∧
    ∀ i : Fin (k' - 1), 0 ≤ p.1 i}

private lemma measurable_shiftEval {k' : ℕ} {αhat : (Fin k' → ℝ) → ℝ≥0∞}
    (hmeas : Measurable αhat) {U₁ : ℝ → ℝ} (hmono₁ : MonotoneOn U₁ (Set.Ioi 1)) :
    Measurable (fun p : (Fin (k' - 1) → ℝ) × ℝ ↦ shiftEval αhat U₁ p.1 p.2) := by
  have hcomb : Measurable (fun p : (Fin (k' - 1) → ℝ) × ℝ ↦ combineOrder k' p.2 p.1) :=
    measurable_pi_iff.mpr fun i ↦ by
      dsimp only [combineOrder]; split_ifs with h
      · exact measurable_snd.add
          ((measurable_pi_apply (⟨i.1, h⟩ : Fin (k' - 1))).comp measurable_fst)
      · exact measurable_snd
  exact hmeas.comp (measurable_pi_iff.mpr fun i ↦
    ((measurable_tailRestrict hmono₁).comp Real.measurable_exp).comp
      ((measurable_pi_apply i).comp hcomb))

private lemma rho_slice_lower_bound {k' : ℕ} (hk2 : 2 ≤ k') {θ α t₀ t_k_n t α' : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (ht₀1 : 1 ≤ t₀) (htk_ge : t₀ ≤ t_k_n)
    (htk_pos : 0 < t_k_n) (ht : t_k_n ≤ t) {U : ℝ → ℝ}
    (hU : IsTailQuantileClass U (1 / α))
    (hψ_good : ∀ s ≥ t₀, 0 < U (Real.exp s) ∧ DifferentiableAt ℝ (logUExp U) s ∧
      |α * deriv (logUExp U) s - 1| ≤ θ / 3)
    {αhat : (Fin k' → ℝ) → ℝ≥0∞} (hsi : IsScaleInvariant k' αhat)
    (hB₁_meas : MeasurableSet (sliceB₁ αhat U t_k_n α'))
    (hB₂_meas : MeasurableSet (sliceB₂ αhat (fun s ↦ U (s ^ (1 / (1 - θ)))) t_k_n α')) :
    let ν_Y : Measure (Fin (k' - 1) → ℝ) :=
      (Measure.pi fun _ : Fin (k' - 1) ↦ expMeasure 1).map
        (fun y (i : Fin (k' - 1)) ↦ decOrderStatFin y (i.1 + 1))
    ENNReal.ofReal (Real.exp (ckBound θ k' (nrvSupErr U α t_k_n))) *
        ν_Y {u | (u, t) ∈ sliceB₁ αhat U t_k_n α'} ≤
      ν_Y {u | (u, t) ∈ sliceB₂ αhat (fun s ↦ U (s ^ (1 / (1 - θ)))) t_k_n α'} := by
  intro ν_Y
  let U' : ℝ → ℝ := fun s : ℝ ↦ U (s ^ (1 / (1 - θ)))
  let μm : Measure (Fin (k' - 1) → ℝ) := Measure.pi fun _ : Fin (k' - 1) ↦ expMeasure 1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rcases rho_properties hα hθ ht₀1 (htk_ge.trans ht) hψ_good with
    ⟨hε't_nn, _, hρ0, hρ_mono, hρ_cont, hρ_top, hρ_deriv, hratio, hρ'_bds, hρ_ub⟩
  let S_t : Set (Fin (k' - 1) → ℝ) := {y | (∀ j, 0 < y j) ∧
    ((fun i : Fin (k' - 1) ↦ decOrderStatFin y (i.1 + 1)), t) ∈ sliceB₁ αhat U t_k_n α'}
  have hm_dec : Measurable (fun y : Fin (k' - 1) → ℝ ↦
      fun i : Fin (k' - 1) ↦ decOrderStatFin y (i.1 + 1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin (k' - 1) (i.1 + 1)
  have hpos_m : MeasurableSet {y : Fin (k' - 1) → ℝ | ∀ j, 0 < y j} := by
    rw [show {y : Fin (k' - 1) → ℝ | ∀ j, 0 < y j} = ⋂ j, {y | 0 < y j} from by ext; simp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  have hS_t_meas : MeasurableSet S_t :=
    hpos_m.inter (hB₁_meas.preimage (hm_dec.prodMk measurable_const))
  have hB₁_slice : MeasurableSet {u | (u, t) ∈ sliceB₁ αhat U t_k_n α'} :=
    hB₁_meas.preimage (measurable_id.prodMk measurable_const)
  have hνY_B₁ : ν_Y {u | (u, t) ∈ sliceB₁ αhat U t_k_n α'} = μm S_t := by
    dsimp only [ν_Y]; rw [Measure.map_apply hm_dec hB₁_slice]
    exact measure_congr ((ae_pos_pi_expMeasure (k' - 1)).mono fun y hy ↦
      ⟨fun h ↦ ⟨hy, h⟩, And.right⟩)
  let ψ₀ : ℝ → ℝ := fun z ↦ if 0 < z then Function.invFunOn (rhoMap U θ t) (Set.Ioi 0) z else 0
  let T_t : Set (Fin (k' - 1) → ℝ) := {z | (∀ i, 0 < z i) ∧ (fun i ↦ ψ₀ (z i)) ∈ S_t}
  obtain ⟨_, hT_img, hT_eq⟩ := pi_expMeasure_image_eq_lintegral hρ0 hρ_mono hρ_cont
    hρ_top hρ_deriv hS_t_meas (fun _ hy ↦ hy.1)
  have hT_sub : (fun z (i : Fin (k' - 1)) ↦ decOrderStatFin z (i.1 + 1)) '' T_t ⊆
      {u | (u, t) ∈ sliceB₂ αhat U' t_k_n α'} := by
    rintro _ ⟨z, hzT, rfl⟩; obtain ⟨y, hyS, hzy⟩ := hT_img z hzT
    let u_y : Fin (k' - 1) → ℝ := fun i ↦ decOrderStatFin y (i.1 + 1)
    let u_z : Fin (k' - 1) → ℝ := fun i ↦ decOrderStatFin z (i.1 + 1)
    have huz_eq : u_z = fun i ↦ rhoMap U θ t (u_y i) := funext fun i ↦ by
      dsimp only [u_z, u_y]; rw [funext hzy]
      exact decOrderStatFin_comp_of_monotoneOn (rhoMap U θ t)
        (hρ_mono.monotoneOn.mono Set.Ioi_subset_Ici_self) hyS.1 (by omega) i.2
    have huy_nn : ∀ i, 0 ≤ u_y i := fun i ↦ by
      dsimp only [u_y]; rw [decOrderStatFin_of_mem y (by omega) i.2, TauCeti.orderStatistic_def]
      exact (hyS.1 _).le
    have huz_nn : ∀ i, 0 ≤ u_z i := fun i ↦ by
      rw [huz_eq, ← hρ0]; exact hρ_mono.monotoneOn Set.self_mem_Ici (huy_nn i) (huy_nn i)
    have hpos_t : 0 < t := lt_of_lt_of_le htk_pos ht
    have hcomb_pos : ∀ u : Fin (k' - 1) → ℝ, (∀ j, 0 ≤ u j) →
        ∀ i : Fin k', 0 < combineOrder k' t u i := fun u hu i ↦ by
      dsimp only [combineOrder]; split_ifs with hi
      · exact lt_of_lt_of_le hpos_t (le_add_of_nonneg_right (hu ⟨i.1, hi⟩))
      · exact hpos_t
    have hUt_pos : 0 < U (Real.exp t) := hU.pos (Real.one_lt_exp_iff.mpr hpos_t)
    have hUt_div_pos : 0 < U (Real.exp (t / (1 - θ))) :=
      hU.pos (Real.one_lt_exp_iff.mpr (div_pos hpos_t h1θ))
    let c : ℝ := U (Real.exp (t / (1 - θ))) / U (Real.exp t)
    have harg_eq : (fun i : Fin k' ↦ tailRestrict U' (Real.exp (combineOrder k' t u_z i))) =
        fun i : Fin k' ↦ c * tailRestrict U (Real.exp (combineOrder k' t u_y i)) := by
      ext i
      rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr
            (hcomb_pos u_z huz_nn i))).elim), tailRestrict_def, ite_eq_left_iff.mpr
          (fun h ↦ (h (Real.one_lt_exp_iff.mpr (hcomb_pos u_y huy_nn i))).elim)]
      dsimp only [U']; rw [← Real.exp_mul, mul_one_div]; dsimp only [combineOrder]
      split_ifs with hi
      · let j : Fin (k' - 1) := ⟨i.1, hi⟩
        have hr := hratio (u_y j) (huy_nn j)
        rw [show u_z j = rhoMap U θ t (u_y j) from congrFun huz_eq j]
        rw [div_eq_div_iff hUt_div_pos.ne' hUt_pos.ne',
          mul_comm (U (Real.exp (t + u_y j)))] at hr
        change U (Real.exp ((t + rhoMap U θ t (u_y j)) / (1 - θ))) =
          c * U (Real.exp (t + u_y j))
        dsimp only [c]; rw [← mul_div_right_comm, ← hr, mul_div_cancel_right₀ _ hUt_pos.ne']
      · dsimp only [c]; field_simp [hUt_pos.ne']
    have hq_eq : shiftEval αhat U' u_z t = shiftEval αhat U u_y t := by
      dsimp only [shiftEval]; rw [harg_eq]
      exact (isScaleInvariant_def _ _).mp hsi c (div_pos hUt_div_pos hUt_pos) _ fun i ↦ by
        have hcy_pos := hcomb_pos u_y huy_nn i
        rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦
          (h (Real.one_lt_exp_iff.mpr hcy_pos)).elim]
        exact (hU.pos (Real.one_lt_exp_iff.mpr hcy_pos)).le
    refine ⟨ht, ?_, huz_nn⟩; dsimp only [u_z, u_y] at hq_eq; rw [hq_eq]; exact hyS.2.2.1
  have hB₂_slice : MeasurableSet {u | (u, t) ∈ sliceB₂ αhat U' t_k_n α'} :=
    hB₂_meas.preimage (measurable_id.prodMk measurable_const)
  have hT_le_νY : μm T_t ≤ ν_Y {u | (u, t) ∈ sliceB₂ αhat U' t_k_n α'} := by
    dsimp only [ν_Y]; rw [Measure.map_apply hm_dec hB₂_slice]
    exact measure_mono fun z hzT ↦ hT_sub ⟨z, hzT, rfl⟩
  have hε'k_le : nrvSupErr U α t_k_n ≤ θ / 3 :=
    csSup_le ⟨_, t_k_n, Set.self_mem_Ici, rfl⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact (hψ_good s (htk_ge.trans hs)).2.2)
  have hε'_ant : nrvSupErr U α t ≤ nrvSupErr U α t_k_n :=
    csSup_le ⟨_, t, Set.self_mem_Ici, rfl⟩ (by
      rintro _ ⟨s, hs, rfl⟩; exact le_csSup ⟨θ / 3, by
        rintro _ ⟨u, hu, rfl⟩; exact (hψ_good u (htk_ge.trans hu)).2.2⟩ ⟨s, ht.trans hs, rfl⟩)
  have hlint_ge : ENNReal.ofReal (Real.exp (ckBound θ k' (nrvSupErr U α t_k_n))) * μm S_t ≤
      μm T_t := by
    rw [show μm T_t = _ from hT_eq, ← setLIntegral_const S_t]
    refine setLIntegral_mono_ae' hS_t_meas (ae_of_all _ fun y hyS ↦
      prod_ofReal_exp_sub_rho_ge hk2 hθ hε't_nn hε'_ant hε'k_le
        (by rw [← sum_decOrderStatFin_eq_sum y]; exact hyS.2.2.2.1)
        (fun i ↦ hρ_ub (y i) (hyS.1 i).le) (fun i ↦ (hρ'_bds (y i) (hyS.1 i)).1))
  rw [hνY_B₁]; exact hlint_ge.trans hT_le_νY

/-- Optimality witness for `\label{thm:hill-optimality}`: if a scale-invariant estimator achieves
asymptotically positive exceedance probability above `(1 - θ) * α` on some NRV distribution `U`,
then its exponential decay rate on the power-rescaled tail quantile
`U' t := U (t ^ (1 / (1 - θ)))` is at most `k * rateFun θ + o(k)`. -/
theorem thm_hill_optimality_witness {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {θ α : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    {U : ℝ → ℝ} (hU : IsTailQuantileClass U (1 / α))
    (hU_nrv : IsNormalizedRegularlyVarying U (1 / α))
    {αhat : (n : ℕ) → (Fin (k n) → ℝ) → ℝ≥0∞}
    (hmeas : ∀ n, Measurable (αhat n)) (hsi : ∀ n, IsScaleInvariant (k n) (αhat n))
    (hliminf : (0 : ℝ≥0∞) < Filter.liminf (fun n ↦
        (Measure.pi fun _ : Fin n ↦ rvLaw U)
          {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < αhat n (topOrderStats (k n) x)})
      atTop) :
    let α' : ℝ := (1 - θ) * α
    let U' : ℝ → ℝ := fun t : ℝ ↦ U (t ^ (1 / (1 - θ)))
    0 < α' ∧ IsTailQuantileClass U' (1 / α') ∧
      Filter.limsup (fun n ↦
        (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U')
          {x : Fin n → ℝ | ENNReal.ofReal α' < αhat n (topOrderStats (k n) x)})) /
          ((k n : ℝ) : EReal)) atTop ≤ ((rateFun θ : ℝ) : EReal) := by
  intro α' U'
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hα' : 0 < α' := mul_pos h1θ hα
  have hU' : IsTailQuantileClass U' (1 / α') := isTailQuantileClass_comp_rpow hα hθ hU
  refine ⟨hα', hU', ?_⟩
  obtain ⟨t₀, ht₀1, hψ_good, hε'_lim⟩ := exists_nrv_threshold hα hθ hU hU_nrv
  let t_k : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) / (k n : ℝ)) - 1
  have htk_top : Tendsto t_k atTop atTop :=
    (Real.tendsto_log_atTop.comp hk.tendsto_div_atTop).atTop_add tendsto_const_nhds
  let μ : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1
  let μ_rvU : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ rvLaw U
  let μ_rvU' : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ rvLaw U'
  let _ : IsProbabilityMeasure (rvLaw U) := isProbabilityMeasure_rvLaw_of_monotoneOn hU.monotoneOn
  let _ : IsProbabilityMeasure (rvLaw U') :=
    isProbabilityMeasure_rvLaw_of_monotoneOn hU'.monotoneOn
  let Llim := Filter.liminf (fun n ↦ μ_rvU n
    {x : Fin n → ℝ | ENNReal.ofReal α' < αhat n (topOrderStats (k n) x)}) atTop
  have hL_ne : min 1 Llim ≠ 0 := (lt_min zero_lt_one hliminf).ne'
  let c₀_enn : ℝ≥0∞ := min 1 Llim / 2
  have hc₀_lt : c₀_enn < Llim := (ENNReal.half_lt_self hL_ne
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))).trans_le (min_le_right _ _)
  let c₀ : ℝ := c₀_enn.toReal / 2
  have hc₀_real_pos : 0 < c₀ := half_pos (ENNReal.toReal_pos
    (ENNReal.div_pos hL_ne (by norm_num)).ne'
    (ne_top_of_lt (hc₀_lt.trans_le (Filter.liminf_le_of_frequently_le
      (Eventually.of_forall fun _ ↦ prob_le_one).frequently))))
  have hliminf_ev : ∀ᶠ n in atTop, 2 * c₀ ≤ (μ_rvU n).real
      {x : Fin n → ℝ | ENNReal.ofReal α' < αhat n (topOrderStats (k n) x)} :=
    (Filter.eventually_lt_of_lt_liminf hc₀_lt).mono fun n hn ↦ by
      rw [show 2 * c₀ = c₀_enn.toReal by dsimp only [c₀]; ring, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hn.le
  have hck_lim := tendsto_ckBound_div (θ := θ) hk (hε'_lim.comp htk_top)
  have hmain_lb : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (ckBound θ (k n) (nrvSupErr U α (t_k n))) * c₀) ≤
        μ_rvU' n {x : Fin n → ℝ | ENNReal.ofReal α' < αhat n (topOrderStats (k n) x)} := by
    filter_upwards [hk.eventually_le 2, hk.eventually_lt, htk_top.eventually_ge_atTop t₀,
      hliminf_ev,
      (tendsto_gammaPrefix_tail_zero hk).eventually (Iio_mem_nhds (half_pos hc₀_real_pos)),
      (tendsto_renyiOrderDec_tail_zero hk).eventually (Iio_mem_nhds (half_pos hc₀_real_pos))]
      with n hk2 hkn htk_ge hprob_ev hgam_lt hEk_lt
    let k' : ℕ := k n
    have hk1 : 1 ≤ k' := by omega
    have htk_pos : 0 < t_k n := by linarith
    let Y_vec : (Fin n → ℝ) → (Fin (k' - 1) → ℝ) := fun δ i ↦
      renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k'
    let E_k : (Fin n → ℝ) → ℝ := fun δ ↦ renyiOrderDec n δ k'
    let ν_Y : Measure (Fin (k' - 1) → ℝ) :=
      (μ (k' - 1)).map (fun y (i : Fin (k' - 1)) ↦ decOrderStatFin y (i.1 + 1))
    let ν_E : Measure ℝ := (μ n).map E_k
    have hY_meas : Measurable Y_vec := measurable_pi_iff.mpr fun i ↦
      (measurable_renyiOrderDec n (i.1 + 1)).sub (measurable_renyiOrderDec n k')
    have hLaw_Y : HasLaw Y_vec ν_Y (μ n) := hasLaw_renyiDiff_sub_orderStats n k' hk1 hkn.le
    have hLaw_E : HasLaw E_k ν_E (μ n) := ⟨(measurable_renyiOrderDec n k').aemeasurable, rfl⟩
    have hmap_prod : (μ n).map (fun δ ↦ (Y_vec δ, E_k δ)) = ν_Y.prod ν_E :=
      ((indepFun_iff_hasLaw_prodMk_prod hLaw_Y hLaw_E).mp
        (indepFun_renyiDiff_renyiOrderDec n k' hk1 hkn.le)).map_eq
    have _ : IsProbabilityMeasure ν_Y := hLaw_Y.isProbabilityMeasure_iff.mp inferInstance
    have _ : IsProbabilityMeasure ν_E := hLaw_E.isProbabilityMeasure_iff.mp inferInstance
    let B₁ := sliceB₁ (αhat n) U (t_k n) α'; let B₂ := sliceB₂ (αhat n) U' (t_k n) α'
    have hm_nonneg : MeasurableSet {p : (Fin (k' - 1) → ℝ) × ℝ | ∀ i, 0 ≤ p.1 i} := by
      rw [show {p : (Fin (k' - 1) → ℝ) × ℝ | ∀ i : Fin (k' - 1), 0 ≤ p.1 i} =
          ⋂ i : Fin (k' - 1), {p | 0 ≤ p.1 i} from by ext; simp]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst)
    have hB₁_meas : MeasurableSet B₁ := (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_const (measurable_shiftEval (hmeas n) hU.monotoneOn)).inter
        ((measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_pi_apply i).comp measurable_fst)).inter hm_nonneg))
    have hB₂_meas : MeasurableSet B₂ := (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_const
        (measurable_shiftEval (hmeas n) hU'.monotoneOn)).inter hm_nonneg)
    have hcomb_renyi : ∀ δ : Fin n → ℝ,
        combineOrder k' (E_k δ) (Y_vec δ) = fun i : Fin k' ↦ renyiOrderDec n δ (i.1 + 1) := by
      intro δ; ext i; dsimp only [combineOrder, E_k, Y_vec]; split_ifs with hi
      · ring
      · have hieq : i.1 = k' - 1 := by omega
        rw [hieq, Nat.sub_add_cancel hk1]
    have h_rvU_eq :
        μ_rvU n {x : Fin n → ℝ | ENNReal.ofReal α' < αhat n (topOrderStats k' x)} =
          μ n {δ : Fin n → ℝ | ENNReal.ofReal α' < shiftEval (αhat n) U (Y_vec δ) (E_k δ)} := by
      rw [pi_rvLaw_topOrderStats_eq hkn.le hU.monotoneOn (hmeas n)]
      exact congrArg (μ n) (Set.ext fun δ ↦ by
        simp only [Set.mem_ofPred_eq, shiftEval,
          show combineOrder (k n) (E_k δ) (Y_vec δ) = fun i ↦ renyiOrderDec n δ (i.1 + 1) from
            hcomb_renyi δ])
    have h_rvU'_ge : μ n {δ : Fin n → ℝ | (Y_vec δ, E_k δ) ∈ B₂} ≤
        μ_rvU' n {x : Fin n → ℝ | ENNReal.ofReal α' < αhat n (topOrderStats k' x)} := by
      rw [pi_rvLaw_topOrderStats_eq hkn.le hU'.monotoneOn (hmeas n)]
      exact measure_mono fun δ hδ ↦ by
        have h21 := hδ.2.1; dsimp only [shiftEval] at h21; rwa [hcomb_renyi δ] at h21
    have hB₁_lb : ENNReal.ofReal c₀ ≤ (ν_Y.prod ν_E) B₁ := by
      rw [← hmap_prod, Measure.map_apply (hY_meas.prodMk (measurable_renyiOrderDec n k')) hB₁_meas]
      let A₀ : Set (Fin n → ℝ) := (fun δ ↦ (Y_vec δ, E_k δ)) ⁻¹' B₁
      let E₁ : Set (Fin n → ℝ) := {δ : Fin n → ℝ | E_k δ < t_k n}
      let E₂ : Set (Fin n → ℝ) := {δ : Fin n → ℝ |
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k' - 1), δ j <
          (k' : ℝ) - (k' : ℝ) ^ ((2 : ℝ) / 3)}
      let E₃ : Set (Fin n → ℝ) := {δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j}
      have hsub_union : {δ : Fin n → ℝ |
          ENNReal.ofReal α' < shiftEval (αhat n) U (Y_vec δ) (E_k δ)} ⊆
          A₀ ∪ (E₁ ∪ (E₂ ∪ E₃)) := by
        intro δ hδ; by_cases hpos : ∀ j : Fin n, 0 < δ j
        · by_cases hEk : t_k n ≤ E_k δ
          · by_cases hgam : (k' : ℝ) - (k' : ℝ) ^ ((2 : ℝ) / 3) ≤
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k' - 1), δ j
            · refine Or.inl ⟨hEk, hδ, ?_, fun i ↦
                  sub_nonneg.mpr (renyiOrderDec_antitone (fun j ↦ (hpos j).le) (by omega))⟩
              rw [← sum_renyiOrderDec_sub_eq n k' δ] at hgam
              exact hgam.trans_eq (Finset.sum_bij (fun m hm ↦ ⟨m - 1, by
                  have := Finset.mem_Icc.mp hm; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
                (fun m₁ hm₁ m₂ hm₂ h ↦ by
                  have h1 := Finset.mem_Icc.mp hm₁; have h2 := Finset.mem_Icc.mp hm₂
                  have hv := congrArg Fin.val h; dsimp only at hv; omega)
                (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
                (fun m hm ↦ by simp only [Y_vec, Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1]))
            · exact Or.inr (Or.inr (Or.inl (lt_of_not_ge hgam)))
          · exact Or.inr (Or.inl (lt_of_not_ge hEk))
        · exact Or.inr (Or.inr (Or.inr hpos))
      have hnull : (μ n).real E₃ = 0 := by
        rw [measureReal_def, ae_iff.mp (ae_pos_pi_expMeasure n), ENNReal.toReal_zero]
      have hprob_U_real : 2 * c₀ ≤ (μ n).real
          {δ : Fin n → ℝ | ENNReal.ofReal α' < shiftEval (αhat n) U (Y_vec δ) (E_k δ)} := by
        rwa [measureReal_def, ← h_rvU_eq, ← measureReal_def]
      have hm_sub := measureReal_mono (μ := μ n) hsub_union (measure_ne_top (μ n) _)
      have hm_u1 := measureReal_union_le (μ := μ n) A₀ (E₁ ∪ (E₂ ∪ E₃))
      have hm_u2 := measureReal_union_le (μ := μ n) E₁ (E₂ ∪ E₃)
      have hm_u3 := measureReal_union_le (μ := μ n) E₂ E₃
      rw [← ofReal_measureReal (measure_ne_top (μ n) _)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have htonelli :
        ENNReal.ofReal (Real.exp (ckBound θ k' (nrvSupErr U α (t_k n)))) * (ν_Y.prod ν_E) B₁ ≤
          (ν_Y.prod ν_E) B₂ := by
      rw [prod_measure_Ici_slice ν_Y ν_E measurableSet_Ici hB₁_meas fun _ _ h ↦ h.1,
        prod_measure_Ici_slice ν_Y ν_E measurableSet_Ici hB₂_meas fun _ _ h ↦ h.1,
        ← lintegral_const_mul' _ (fun t ↦ ν_Y {u | (u, t) ∈ B₁}) ENNReal.ofReal_ne_top]
      exact setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ fun t ht ↦
        rho_slice_lower_bound hk2 hθ hα ht₀1 htk_ge htk_pos ht hU hψ_good (hsi n)
          hB₁_meas hB₂_meas)
    refine (ENNReal.ofReal_mul (Real.exp_pos _).le).trans_le ?_
    refine (mul_le_mul' le_rfl hB₁_lb).trans (htonelli.trans ?_)
    rw [← hmap_prod, Measure.map_apply (hY_meas.prodMk (measurable_renyiOrderDec n k')) hB₂_meas]
    exact h_rvU'_ge
  have hlimsup_ub : ∀ x : ℝ, rateFun θ < x → ∀ᶠ n in atTop,
        (-ENNReal.log (μ_rvU' n
          {x : Fin n → ℝ | ENNReal.ofReal α' < αhat n (topOrderStats (k n) x)})) /
            ((k n : ℝ) : EReal) < (x : EReal) := fun x hx ↦ by
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        (-ckBound θ (k n) (nrvSupErr U α (t_k n)) - Real.log c₀) / (k n : ℝ))
        atTop (𝓝 (rateFun θ)) :=
      (by simpa using hck_lim.neg.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1)) :
        Tendsto (fun n ↦ -(ckBound θ (k n) (nrvSupErr U α (t_k n)) / (k n : ℝ)) -
          Real.log c₀ / (k n : ℝ)) atTop (𝓝 (rateFun θ))).congr'
        ((hk.eventually_le 1).mono fun n hk1 ↦ by field_simp [(Nat.cast_pos.mpr hk1).ne'])
    filter_upwards [hk.eventually_le 1, hmain_lb,
      hlim_rhs.eventually (Iio_mem_nhds (by linarith : rateFun θ < (rateFun θ + x) / 2))] with
      n hk1 hlb hrhs
    have hneg_le : -ENNReal.log (μ_rvU' n
            {x : Fin n → ℝ | ENNReal.ofReal α' < αhat n (topOrderStats (k n) x)}) ≤
          ((-ckBound θ (k n) (nrvSupErr U α (t_k n)) - Real.log c₀ : ℝ) : EReal) := by
      have h1 := ENNReal.log_monotone hlb
      rw [ENNReal.log_ofReal_of_pos (mul_pos (Real.exp_pos _) hc₀_real_pos),
        Real.log_mul (Real.exp_pos _).ne' hc₀_real_pos.ne', Real.log_exp] at h1
      have h2 := EReal.neg_le_neg_iff.mpr h1
      rwa [← EReal.coe_neg, show -(ckBound θ (k n) (nrvSupErr U α (t_k n)) + Real.log c₀) =
        -ckBound θ (k n) (nrvSupErr U α (t_k n)) - Real.log c₀ by ring] at h2
    exact (EReal.div_le_div_right_of_nonneg (EReal.coe_pos.mpr (Nat.cast_pos.mpr hk1)).le
      hneg_le).trans_lt (by rw [← EReal.coe_div]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [Filter.limsup_le_iff]; intro b hb
  cases b with
  | bot => exact absurd hb (by simp)
  | top =>
    exact (hlimsup_ub (rateFun θ + 1) (by linarith)).mono fun _ h ↦ h.trans (EReal.coe_lt_top _)
  | coe x => exact hlimsup_ub x (EReal.coe_lt_coe_iff.mp hb)

end Papers.arxiv_2609_31127

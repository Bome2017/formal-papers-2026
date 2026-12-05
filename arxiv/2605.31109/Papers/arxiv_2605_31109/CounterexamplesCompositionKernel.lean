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
public import Papers.arxiv_2605_31109.SingleReflection
public import Papers.arxiv_2605_31109.Witnesses

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-!
# Counterexample Local Kernel for Scattering Operator Composition

Constructs the normalized, non-negative, pointwise-reciprocal local kernel `compKernel` in
`pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) compFφ0` used to refute
`SatisfiesCompositionEquation 1 1`, `SatisfiesCompositionAdmissibility 1 1`, and
`SatisfiesSummationActionLaw` (`theorem:scattering_kernel_composition`,
`theorem:scattering_kernel_summation`), together with separable `ℝ³` integration helpers.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 3104–4831):
  `\label{theorem:scattering_kernel_composition}`, `\label{theorem:scattering_kernel_summation}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

noncomputable section

/-! ### 1. Separable `ℝ³` coordinate isomorphism -/

private def r3ToPi : ℝ × ℝ × ℝ ≃ᵐ (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv p := by simp
  right_inv f := by ext i; fin_cases i <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i <;> [exact measurable_fst; exact measurable_fst.comp measurable_snd;
      exact measurable_snd.comp measurable_snd]
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))

private lemma measurePreserving_r3ToPi :
    MeasurePreserving r3ToPi (volume.prod (volume.prod volume)) (volume : Measure (Fin 3 → ℝ)) := by
  refine ⟨r3ToPi.measurable, ?_⟩
  rw [MeasureTheory.volume_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : r3ToPi ⁻¹' (Set.univ.pi s) = s 0 ×ˢ (s 1 ×ˢ s 2) := by
    ext ⟨a, b, c⟩
    simp [r3ToPi, Fin.forall_fin_succ]
  rw [r3ToPi.measurableEmbedding.map_apply, hpre, Measure.prod_prod, Measure.prod_prod,
    Fin.prod_univ_three, mul_assoc]

/-- Measurable equivalence `ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3)` preserving Lebesgue measure. -/
def r3ToEuclid : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  r3ToPi.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem r3ToEuclid_apply (a b c : ℝ) :
    r3ToEuclid (a, b, c) = WithLp.toLp 2 ![a, b, c] := by
  rfl

theorem measurePreserving_r3ToEuclid :
    MeasurePreserving r3ToEuclid (volume.prod (volume.prod volume))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hsymm : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hfwd : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume := by
    simpa using hsymm.symm
  exact hfwd.comp measurePreserving_r3ToPi

/-- Separable product integration on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_euclid_sep {f0 f1 f2 : ℝ → ℝ}
    (h0 : Integrable f0) (h1 : Integrable f1) (h2 : Integrable f2) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ f0 (v 0) * f1 (v 1) * f2 (v 2)) ∧
      (∫ v : EuclideanSpace ℝ (Fin 3), f0 (v 0) * f1 (v 1) * f2 (v 2)) =
        (∫ x, f0 x) * (∫ y, f1 y) * (∫ z, f2 z) := by
  have hprod : Integrable (fun p : ℝ × ℝ × ℝ ↦ f0 p.1 * (f1 p.2.1 * f2 p.2.2))
      (volume.prod (volume.prod volume)) :=
    h0.mul_prod (h1.mul_prod h2)
  have heq : (fun p : ℝ × ℝ × ℝ ↦ f0 p.1 * (f1 p.2.1 * f2 p.2.2)) =
      fun p ↦ (fun v : EuclideanSpace ℝ (Fin 3) ↦ f0 (v 0) * f1 (v 1) * f2 (v 2))
        (r3ToEuclid p) := by
    ext ⟨a, b, c⟩
    simp [r3ToEuclid_apply, mul_assoc]
  rw [heq] at hprod
  refine ⟨(measurePreserving_r3ToEuclid.integrable_comp_emb
    r3ToEuclid.measurableEmbedding).mp hprod, ?_⟩
  rw [← measurePreserving_r3ToEuclid.integral_comp'
    (fun v : EuclideanSpace ℝ (Fin 3) ↦ f0 (v 0) * f1 (v 1) * f2 (v 2)), ← heq,
    integral_prod_mul (f := f0) (g := fun q : ℝ × ℝ ↦ f1 q.1 * f2 q.2),
    integral_prod_mul (f := f1) (g := f2), mul_assoc]

/-! ### 2. Paired velocity boxes `boxU` and `boxV` -/

/-- Open incident velocity box `(-5/4, 5/4) × (-32/5, 32/5) × (0, 5/4)` with flux `25`. -/
def boxU : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ∈ Set.Ioo (-(5 / 4 : ℝ)) (5 / 4) ∧
    v 1 ∈ Set.Ioo (-(32 / 5 : ℝ)) (32 / 5) ∧ v 2 ∈ Set.Ioo 0 (5 / 4)}

/-- Open outgoing velocity box `(0, 5/2) × (-5/2, 5/2) × (3/2, 5/2)` with flux `25`. -/
def boxV : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ∈ Set.Ioo (0 : ℝ) (5 / 2) ∧
    v 1 ∈ Set.Ioo (-(5 / 2 : ℝ)) (5 / 2) ∧ v 2 ∈ Set.Ioo (3 / 2 : ℝ) (5 / 2)}

theorem mem_boxU_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ boxU ↔ v 0 ∈ Set.Ioo (-(5 / 4 : ℝ)) (5 / 4) ∧
      v 1 ∈ Set.Ioo (-(32 / 5 : ℝ)) (32 / 5) ∧ v 2 ∈ Set.Ioo 0 (5 / 4) := by
  rw [boxU]; rfl

theorem mem_boxV_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ boxV ↔ v 0 ∈ Set.Ioo (0 : ℝ) (5 / 2) ∧
      v 1 ∈ Set.Ioo (-(5 / 2 : ℝ)) (5 / 2) ∧ v 2 ∈ Set.Ioo (3 / 2 : ℝ) (5 / 2) := by
  rw [boxV]; rfl

theorem isOpen_boxU : IsOpen boxU := by
  have heq : boxU = (((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ⁻¹' Set.Ioo (-(5 / 4 : ℝ)) (5 / 4)) ∩
      ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ⁻¹' Set.Ioo (-(32 / 5 : ℝ)) (32 / 5)) ∩
      ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ⁻¹' Set.Ioo 0 (5 / 4))) := by
    ext v; simp [boxU, and_assoc]
  rw [heq]
  exact ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1))).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))

theorem isOpen_boxV : IsOpen boxV := by
  have heq : boxV = (((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ⁻¹' Set.Ioo (0 : ℝ) (5 / 2)) ∩
      ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ⁻¹' Set.Ioo (-(5 / 2 : ℝ)) (5 / 2)) ∩
      ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ⁻¹' Set.Ioo (3 / 2 : ℝ) (5 / 2))) := by
    ext v; simp [boxV, and_assoc]
  rw [heq]
  exact ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1))).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))

private theorem boxU_disjoint_boxV : Disjoint boxU boxV := by
  rw [Set.disjoint_iff_forall_ne]
  intro u hu v hv heq
  rw [← heq] at hv
  linarith [hu.2.2.2, hv.2.2.1]

private theorem norm_lt_eight_of_mem_boxU {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ boxU) :
    ‖v‖ < 8 := by
  have hsq : ‖v‖ ^ 2 < 8 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : v 0 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := sq_le_sq' hv.1.1.le hv.1.2.le
    have h1 : v 1 ^ 2 ≤ (32 / 5 : ℝ) ^ 2 := sq_le_sq' hv.2.1.1.le hv.2.1.2.le
    have h2 : v 2 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith [hv.2.2.1, hv.2.2.2]
    nlinarith
  nlinarith [norm_nonneg v]

private theorem norm_lt_eight_of_mem_boxV {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ boxV) :
    ‖v‖ < 8 := by
  have hsq : ‖v‖ ^ 2 < 8 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : v 0 ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [hv.1.1, hv.1.2]
    have h1 : v 1 ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := sq_le_sq' hv.2.1.1.le hv.2.1.2.le
    have h2 : v 2 ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [hv.2.2.1, hv.2.2.2]
    nlinarith
  nlinarith [norm_nonneg v]

private theorem unit_neg_vel_mem_neg_boxU {v : EuclideanSpace ℝ (Fin 3)}
    (hnorm : ‖v‖ = 1) (hv2 : v 2 < 0) : -v ∈ boxU := by
  have hc0 : |v 0| ≤ 1 := by
    simpa [Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le (p := 2) v 0
  have hc1 : |v 1| ≤ 1 := by
    simpa [Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le (p := 2) v 1
  have hc2 : |v 2| ≤ 1 := by
    simpa [Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le (p := 2) v 2
  rcases abs_le.mp hc0 with ⟨h0l, h0r⟩
  rcases abs_le.mp hc1 with ⟨h1l, h1r⟩
  rcases abs_le.mp hc2 with ⟨h2l, _⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [PiLp.neg_apply] <;> linarith

private theorem setIntegral_Ioo_const_one {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) ∧
      ∫ x : ℝ, (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x = b - a := by
  have hint : Integrable ((Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  refine ⟨hint, ?_⟩
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem setIntegral_Ioo_id {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ (Set.Ioo a b).indicator id x) ∧
      ∫ x : ℝ, (Set.Ioo a b).indicator id x = (b ^ 2 - a ^ 2) / 2 := by
  have hint_on : IntegrableOn id (Set.Ioo a b) :=
    continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint : Integrable ((Set.Ioo a b).indicator id) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hint_on
  refine ⟨hint, ?_⟩
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  exact integral_id

private theorem boxU_flux_integral :
    Integrable (boxU.indicator (fun v : EuclideanSpace ℝ (Fin 3) ↦
        visibleFluxSmooth (-v) stdE2)) ∧
      (∫ v : EuclideanSpace ℝ (Fin 3),
        boxU.indicator (fun v ↦ visibleFluxSmooth (-v) stdE2) v) = 25 := by
  classical
  let f0 := (Set.Ioo (-(5 / 4 : ℝ)) (5 / 4)).indicator (fun _ ↦ (1 : ℝ))
  let f1 := (Set.Ioo (-(32 / 5 : ℝ)) (32 / 5)).indicator (fun _ ↦ (1 : ℝ))
  let f2 := (Set.Ioo (0 : ℝ) (5 / 4)).indicator id
  obtain ⟨h0i, h0v⟩ := setIntegral_Ioo_const_one (by norm_num : -(5 / 4 : ℝ) ≤ 5 / 4)
  obtain ⟨h1i, h1v⟩ := setIntegral_Ioo_const_one (by norm_num : -(32 / 5 : ℝ) ≤ 32 / 5)
  obtain ⟨h2i, h2v⟩ := setIntegral_Ioo_id (by norm_num : (0 : ℝ) ≤ 5 / 4)
  obtain ⟨hi, hv⟩ := integral_euclid_sep h0i h1i h2i
  have heq : boxU.indicator (fun v : EuclideanSpace ℝ (Fin 3) ↦ visibleFluxSmooth (-v) stdE2) =
      fun v ↦ f0 (v 0) * f1 (v 1) * f2 (v 2) := by
    ext v
    by_cases hmem : v ∈ boxU
    · have hinner : ⟪-v, stdE2⟫_ℝ < 0 := by
        rw [inner_neg_left, stdE2_def, EuclideanSpace.inner_single_right]
        simp only [one_mul, starRingEnd_apply, star_trivial, neg_lt_zero]
        exact hmem.2.2.1
      rw [Set.indicator_of_mem hmem, visibleFluxSmooth_eq_neg_of_neg hinner,
        inner_neg_left, neg_neg, stdE2_def, EuclideanSpace.inner_single_right]
      simp [f0, f1, f2, hmem.1, hmem.2.1, hmem.2.2]
    · rw [Set.indicator_of_notMem hmem]
      simp only [boxU, Set.mem_ofPred_eq, not_and] at hmem
      by_cases h0m : v 0 ∈ Set.Ioo (-(5 / 4 : ℝ)) (5 / 4)
      · by_cases h1m : v 1 ∈ Set.Ioo (-(32 / 5 : ℝ)) (32 / 5)
        · have h2m := hmem h0m h1m; simp [f2, h2m]
        · simp [f1, h1m]
      · simp [f0, h0m]
  rw [heq]; refine ⟨hi, ?_⟩; rw [hv, h0v, h1v, h2v]; norm_num

private theorem boxV_flux_integral :
    Integrable (boxV.indicator (fun v : EuclideanSpace ℝ (Fin 3) ↦
        visibleFluxSmooth (-v) stdE2)) ∧
      (∫ v : EuclideanSpace ℝ (Fin 3),
        boxV.indicator (fun v ↦ visibleFluxSmooth (-v) stdE2) v) = 25 := by
  classical
  let f0 := (Set.Ioo (0 : ℝ) (5 / 2)).indicator (fun _ ↦ (1 : ℝ))
  let f1 := (Set.Ioo (-(5 / 2 : ℝ)) (5 / 2)).indicator (fun _ ↦ (1 : ℝ))
  let f2 := (Set.Ioo (3 / 2 : ℝ) (5 / 2)).indicator id
  obtain ⟨h0i, h0v⟩ := setIntegral_Ioo_const_one (by norm_num : (0 : ℝ) ≤ 5 / 2)
  obtain ⟨h1i, h1v⟩ := setIntegral_Ioo_const_one (by norm_num : -(5 / 2 : ℝ) ≤ 5 / 2)
  obtain ⟨h2i, h2v⟩ := setIntegral_Ioo_id (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2)
  obtain ⟨hi, hv⟩ := integral_euclid_sep h0i h1i h2i
  have heq : boxV.indicator (fun v : EuclideanSpace ℝ (Fin 3) ↦ visibleFluxSmooth (-v) stdE2) =
      fun v ↦ f0 (v 0) * f1 (v 1) * f2 (v 2) := by
    ext v
    by_cases hmem : v ∈ boxV
    · have hinner : ⟪-v, stdE2⟫_ℝ < 0 := by
        rw [inner_neg_left, stdE2_def, EuclideanSpace.inner_single_right]
        simp only [one_mul, starRingEnd_apply, star_trivial, neg_lt_zero]
        linarith [hmem.2.2.1]
      rw [Set.indicator_of_mem hmem, visibleFluxSmooth_eq_neg_of_neg hinner,
        inner_neg_left, neg_neg, stdE2_def, EuclideanSpace.inner_single_right]
      simp [f0, f1, f2, hmem.1, hmem.2.1, hmem.2.2]
    · rw [Set.indicator_of_notMem hmem]
      simp only [boxV, Set.mem_ofPred_eq, not_and] at hmem
      by_cases h0m : v 0 ∈ Set.Ioo (0 : ℝ) (5 / 2)
      · by_cases h1m : v 1 ∈ Set.Ioo (-(5 / 2 : ℝ)) (5 / 2)
        · have h2m := hmem h0m h1m; simp [f2, h2m]
        · simp [f1, h1m]
      · simp [f0, h0m]
  rw [heq]; refine ⟨hi, ?_⟩; rw [hv, h0v, h1v, h2v]; norm_num

/-! ### 3. Equilibrium cutoff weight, remainder integrals, and `compKernel` -/

private def compEqWeight (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖v‖ < 8 then 1 else Real.exp (-‖v‖ ^ 2)

private theorem compEqWeight_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < compEqWeight v := by
  rw [compEqWeight]; split_ifs <;> [exact one_pos; exact Real.exp_pos _]

@[simp] private theorem compEqWeight_neg (v : EuclideanSpace ℝ (Fin 3)) :
    compEqWeight (-v) = compEqWeight v := by
  simp [compEqWeight]

private theorem measurable_compEqWeight : Measurable compEqWeight := by
  have heq : compEqWeight = fun v ↦ if ‖v‖ < 8 then (1 : ℝ) else Real.exp (-‖v‖ ^ 2) := by
    ext v; rw [compEqWeight]
  rw [heq]
  exact Measurable.ite (measurableSet_Iio.preimage continuous_norm.measurable) measurable_const
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable

private theorem integrable_abs_coord2_mul_compEqWeight :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v 2| * compEqWeight v) := by
  let b1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (Metric.closedBall 0 8).indicator (fun _ ↦ (8 : ℝ))
  let b2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    Real.exp (-1 * v 0 ^ 2) * Real.exp (-1 * v 1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * v 2 ^ 2)
  have hb1 : Integrable b1 := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hb2 : Integrable b2 :=
    (integral_euclid_sep (integrable_exp_neg_mul_sq one_pos)
      (integrable_exp_neg_mul_sq one_pos)
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))).1
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v 2| * compEqWeight v) :=
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)).measurable.mul
      measurable_compEqWeight
  refine (hb1.add hb2).mono' hm.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (compEqWeight_pos v).le)]
  have h1 : (if ‖v‖ < 8 then |v 2| else 0) ≤ b1 v := by
    by_cases hv : ‖v‖ < 8
    · have hm_ball : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 8 := by
        simp [Metric.mem_closedBall, dist_zero_right, hv.le]
      dsimp only [b1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, Set.indicator_of_mem hm_ball]
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) v 2).trans hv.le
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) v
  have h2 : |v 2| * Real.exp (-‖v‖ ^ 2) ≤ b2 v := by
    have hnorm_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have hexp_split : Real.exp (-‖v‖ ^ 2) =
        Real.exp (-1 * v 0 ^ 2) * Real.exp (-1 * v 1 ^ 2) * Real.exp (-(v 2) ^ 2) := by
      rw [hnorm_sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hz : |v 2| ≤ Real.exp ((1 / 2 : ℝ) * v 2 ^ 2) := by
      have hquad : |v 2| ≤ (1 / 2 : ℝ) * v 2 ^ 2 + 1 := by
        have hsq : 0 ≤ (|v 2| - 1) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (v 2)]
      exact hquad.trans (Real.add_one_le_exp ((1 / 2 : ℝ) * v 2 ^ 2))
    have hexp2 : |v 2| * Real.exp (-(v 2) ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * v 2 ^ 2) := by
      calc |v 2| * Real.exp (-(v 2) ^ 2)
          ≤ Real.exp ((1 / 2 : ℝ) * v 2 ^ 2) * Real.exp (-(v 2) ^ 2) :=
            mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
        _ = Real.exp (-(1 / 2 : ℝ) * v 2 ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hmul : 0 ≤ Real.exp (-1 * v 0 ^ 2) * Real.exp (-1 * v 1 ^ 2) := by positivity
    calc |v 2| * (Real.exp (-1 * v 0 ^ 2) * Real.exp (-1 * v 1 ^ 2) * Real.exp (-(v 2) ^ 2))
        = Real.exp (-1 * v 0 ^ 2) * Real.exp (-1 * v 1 ^ 2) *
            (|v 2| * Real.exp (-(v 2) ^ 2)) := by ring
      _ ≤ b2 v := mul_le_mul_of_nonneg_left hexp2 hmul
  rw [compEqWeight]
  split_ifs with hv
  · have hpos2 : 0 ≤ b2 v := by dsimp only [b2]; positivity
    calc |v 2| * 1 = (if ‖v‖ < 8 then |v 2| else 0) := by simp [hv]
      _ ≤ b1 v + b2 v := le_add_of_le_of_nonneg h1 hpos2
      _ = (b1 + b2) v := rfl
  · have hnn1 : 0 ≤ b1 v := Set.indicator_nonneg (fun _ _ ↦ by norm_num) v
    calc |v 2| * Real.exp (-‖v‖ ^ 2) ≤ b2 v := h2
      _ ≤ b1 v + b2 v := le_add_of_nonneg_of_le hnn1 le_rfl
      _ = (b1 + b2) v := rfl

private def boxRemPos : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | 0 < v 2} \ (boxU ∪ boxV)

private theorem measurableSet_boxRemPos : MeasurableSet boxRemPos :=
  ((measurableSet_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable).diff
    (isOpen_boxU.measurableSet.union isOpen_boxV.measurableSet))

private def remNorm : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), boxRemPos.indicator (fun v ↦ v 2 * compEqWeight v) v

private def negHalfNorm : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), if v 2 < 0 then (-v 2) * compEqWeight v else 0

private theorem measurable_remIntegrand :
    Measurable (boxRemPos.indicator (fun v : EuclideanSpace ℝ (Fin 3) ↦
      v 2 * compEqWeight v)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable.mul measurable_compEqWeight).indicator
    measurableSet_boxRemPos

private theorem integrable_remIntegrand :
    Integrable (boxRemPos.indicator (fun v : EuclideanSpace ℝ (Fin 3) ↦
      v 2 * compEqWeight v)) := by
  classical
  refine integrable_abs_coord2_mul_compEqWeight.mono' measurable_remIntegrand.aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  by_cases h : v ∈ boxRemPos
  · rw [Set.indicator_of_mem h,
      Real.norm_of_nonneg (mul_nonneg h.1.out.le (compEqWeight_pos v).le)]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (compEqWeight_pos v).le
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact mul_nonneg (abs_nonneg _) (compEqWeight_pos v).le

private theorem remNorm_pos : 0 < remNorm := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | v 0 ∈ Set.Ioo (10 : ℝ) 11 ∧ v 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ v 2 ∈ Set.Ioo (1 : ℝ) 2}
  have hB_open : IsOpen B := by
    have heq : B = (((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ⁻¹' Set.Ioo (10 : ℝ) 11) ∩
        ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
        ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ⁻¹' Set.Ioo (1 : ℝ) 2)) := by
      ext v; simp [B, and_assoc]
    rw [heq]
    exact ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1))).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))
  have hB_ne : B.Nonempty := ⟨WithLp.toLp 2 ![10 + 1 / 2, 1 / 2, 3 / 2], by simp [B]; norm_num⟩
  have hsub : B ⊆ Metric.closedBall 0 15 := fun v hv ↦ by
    rcases hv with ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 ≤ 15 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg v]
  have hB_pos : 0 < (volume B).toReal := ENNReal.toReal_pos
    (hB_open.measure_pos volume hB_ne).ne'
    (lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top).ne
  let c : ℝ := Real.exp (-225)
  have hc_pos : 0 < c := Real.exp_pos _
  have hintB : Integrable (B.indicator (fun _ ↦ c)) := by
    rw [integrable_indicator_iff hB_open.measurableSet]
    exact integrableOn_const
      (lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top).ne
  have hle : ∀ v, B.indicator (fun _ ↦ c) v ≤
      boxRemPos.indicator (fun v ↦ v 2 * compEqWeight v) v := fun v ↦ by
    by_cases hv : v ∈ B
    · rw [Set.indicator_of_mem hv]
      rcases hv with ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩
      have hrem : v ∈ boxRemPos := by
        refine ⟨show (0 : ℝ) < v 2 by linarith, ?_⟩
        rintro (hu | hvb)
        · linarith [hu.1.2]
        · linarith [hvb.1.2]
      rw [Set.indicator_of_mem hrem]
      have hnorm_sq : ‖v‖ ^ 2 ≤ 225 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith
      have h8 : ¬ ‖v‖ < 8 := by
        have hsq8 : 8 ^ 2 < ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith
        nlinarith [norm_nonneg v]
      have hcw : c ≤ compEqWeight v := by
        rw [compEqWeight, ite_eq_right_iff.mpr fun h ↦ absurd h h8, Real.exp_le_exp]
        linarith
      nlinarith [hc_pos]
    · rw [Set.indicator_of_notMem hv]
      exact Set.indicator_nonneg (fun w (hw : w ∈ boxRemPos) ↦
        mul_nonneg (show 0 ≤ w 2 from hw.1.out.le) (compEqWeight_pos w).le) v
  have hmono := integral_mono hintB integrable_remIntegrand hle
  rw [integral_indicator hB_open.measurableSet, setIntegral_const, smul_eq_mul,
    Measure.real] at hmono
  rw [remNorm]
  linarith [mul_pos hB_pos hc_pos]

private theorem measurable_negHalfIntegrand :
    Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      if v 2 < 0 then (-v 2) * compEqWeight v else 0) :=
  Measurable.ite
    (measurableSet_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable)
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable.neg.mul measurable_compEqWeight)
    measurable_const

private theorem integrable_negHalfIntegrand :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      if v 2 < 0 then (-v 2) * compEqWeight v else 0) := by
  refine integrable_abs_coord2_mul_compEqWeight.mono'
    measurable_negHalfIntegrand.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  split_ifs with h
  · rw [Real.norm_of_nonneg (mul_nonneg (neg_pos.mpr h).le (compEqWeight_pos v).le),
      ← abs_of_neg h]
  · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (compEqWeight_pos v).le

private theorem negHalfNorm_pos : 0 < negHalfNorm := by
  classical
  have hle : ∀ v : EuclideanSpace ℝ (Fin 3),
      boxRemPos.indicator (fun w ↦ w 2 * compEqWeight w) v ≤
        if (-v) 2 < 0 then (-(-v) 2) * compEqWeight (-v) else 0 := fun v ↦ by
    by_cases h1 : v ∈ boxRemPos <;> by_cases h2 : (-v) 2 < 0
    · rw [Set.indicator_of_mem h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      simp only [PiLp.neg_apply, neg_neg, compEqWeight_neg, le_rfl]
    · exfalso; apply h2; simp only [PiLp.neg_apply, neg_lt_zero]; exact h1.1
    · rw [Set.indicator_of_notMem h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      simp only [PiLp.neg_apply, neg_neg, compEqWeight_neg]
      simp only [PiLp.neg_apply, neg_lt_zero] at h2
      exact mul_nonneg h2.le (compEqWeight_pos v).le
    · rw [Set.indicator_of_notMem h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  have hint_neg : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      if (-v) 2 < 0 then (-(-v) 2) * compEqWeight (-v) else 0) :=
    integrable_negHalfIntegrand.comp_neg
  have hmono := integral_mono integrable_remIntegrand hint_neg hle
  rw [integral_neg_eq_self (fun v : EuclideanSpace ℝ (Fin 3) ↦
    if v 2 < 0 then (-v 2) * compEqWeight v else 0) volume] at hmono
  exact lt_of_lt_of_le remNorm_pos hmono

private def compVelFactor (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if u 2 < 0 then
    boxU.indicator (fun _ ↦ boxV.indicator (fun w ↦ visibleFluxSmooth (-w) stdE2 / 25) v) (-u) +
    boxV.indicator (fun _ ↦ boxU.indicator (fun w ↦ visibleFluxSmooth (-w) stdE2 / 25) v) (-u) +
    boxRemPos.indicator (fun _ ↦
      boxRemPos.indicator (fun w ↦ visibleFluxSmooth (-w) stdE2 * compEqWeight w / remNorm) v) (-u)
  else
    if v 2 < 0 then
      visibleFluxSmooth v stdE2 * compEqWeight v / negHalfNorm
    else 0

private theorem compVelFactor_nonneg (u v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ compVelFactor u v := by
  rw [compVelFactor]; split_ifs
  · exact add_nonneg (add_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ Set.indicator_nonneg
        (fun _ _ ↦ div_nonneg (visibleFluxSmooth_nonneg _ _) (by norm_num)) _) _)
      (Set.indicator_nonneg (fun _ _ ↦ Set.indicator_nonneg
        (fun _ _ ↦ div_nonneg (visibleFluxSmooth_nonneg _ _) (by norm_num)) _) _))
      (Set.indicator_nonneg (fun _ _ ↦ Set.indicator_nonneg
        (fun _ _ ↦ div_nonneg (mul_nonneg (visibleFluxSmooth_nonneg _ _) (compEqWeight_pos _).le)
          remNorm_pos.le) _) _)
  · exact div_nonneg (mul_nonneg (visibleFluxSmooth_nonneg _ _) (compEqWeight_pos _).le)
      negHalfNorm_pos.le
  · exact le_rfl

private theorem compVelFactor_integral (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (compVelFactor u) ∧ ∫ v : EuclideanSpace ℝ (Fin 3), compVelFactor u v = 1 := by
  classical
  by_cases hneg : u 2 < 0
  · by_cases hU : -u ∈ boxU
    · have hV : -u ∉ boxV := Set.disjoint_left.mp boxU_disjoint_boxV hU
      have hR : -u ∉ boxRemPos := fun h ↦ h.2 (Or.inl hU)
      have heq : compVelFactor u =
          fun v ↦ boxV.indicator (fun w ↦ visibleFluxSmooth (-w) stdE2) v / 25 := by
        ext v
        rw [compVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd hneg h,
          Set.indicator_of_mem hU, Set.indicator_of_notMem hV, Set.indicator_of_notMem hR,
          add_zero, add_zero]
        by_cases hv : v ∈ boxV <;> simp [hv]
      rw [heq]; refine ⟨boxV_flux_integral.1.div_const 25, ?_⟩
      rw [integral_div, boxV_flux_integral.2]; norm_num
    · by_cases hV : -u ∈ boxV
      · have hR : -u ∉ boxRemPos := fun h ↦ h.2 (Or.inr hV)
        have heq : compVelFactor u =
            fun v ↦ boxU.indicator (fun w ↦ visibleFluxSmooth (-w) stdE2) v / 25 := by
          ext v
          rw [compVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd hneg h,
            Set.indicator_of_notMem hU, Set.indicator_of_mem hV, Set.indicator_of_notMem hR,
            zero_add, add_zero]
          by_cases hv : v ∈ boxU <;> simp [hv]
        rw [heq]; refine ⟨boxU_flux_integral.1.div_const 25, ?_⟩
        rw [integral_div, boxU_flux_integral.2]; norm_num
      · have hR : -u ∈ boxRemPos := ⟨by simp [hneg], fun hm ↦ hm.elim hU hV⟩
        have heq : compVelFactor u = fun v ↦
            boxRemPos.indicator (fun w ↦ w 2 * compEqWeight w) v / remNorm := by
          ext v
          rw [compVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd hneg h,
            Set.indicator_of_notMem hU, Set.indicator_of_notMem hV, Set.indicator_of_mem hR,
            zero_add, zero_add]
          by_cases hr : v ∈ boxRemPos
          · have hvi : ⟪-v, stdE2⟫_ℝ < 0 := by
              rw [inner_neg_left, stdE2_def, EuclideanSpace.inner_single_right]
              simp only [one_mul, starRingEnd_apply, star_trivial, neg_lt_zero]
              exact hr.1
            rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr,
              visibleFluxSmooth_eq_neg_of_neg hvi, inner_neg_left, neg_neg, stdE2_def,
              EuclideanSpace.inner_single_right]
            simp only [one_mul, starRingEnd_apply, star_trivial]
          · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, zero_div]
        rw [heq]; refine ⟨integrable_remIntegrand.div_const remNorm, ?_⟩
        rw [integral_div, ← remNorm, div_self remNorm_pos.ne']
  · have heq : compVelFactor u = fun v ↦
        (if v 2 < 0 then (-v 2) * compEqWeight v else 0) / negHalfNorm := by
      ext v; rw [compVelFactor, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
      split_ifs with hv
      · have hvi : ⟪v, stdE2⟫_ℝ < 0 := by
          rw [stdE2_def, EuclideanSpace.inner_single_right]
          simp only [one_mul, starRingEnd_apply, star_trivial]
          exact hv
        rw [visibleFluxSmooth_eq_neg_of_neg hvi, stdE2_def, EuclideanSpace.inner_single_right]
        simp only [one_mul, starRingEnd_apply, star_trivial]
      · rw [zero_div]
    rw [heq]; refine ⟨integrable_negHalfIntegrand.div_const negHalfNorm, ?_⟩
    rw [integral_div, ← negHalfNorm, div_self negHalfNorm_pos.ne']

private theorem compVelFactor_reciprocal (u v : EuclideanSpace ℝ (Fin 3)) :
    compVelFactor u v * visibleFluxSmooth u stdE2 * compEqWeight u =
      compVelFactor (-v) (-u) * visibleFluxSmooth (-v) stdE2 * compEqWeight v := by
  classical
  have hcoord : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪w, stdE2⟫_ℝ = w 2 := fun w ↦ by
    rw [stdE2_def, EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]
  rcases lt_or_ge (u 2) 0 with hu | hu <;> rcases lt_or_ge ((-v) 2) 0 with hv | hv
  · have hrem : ∀ w : EuclideanSpace ℝ (Fin 3),
        w 2 < 0 → (-w ∈ boxRemPos ↔ -w ∉ boxU ∧ -w ∉ boxV) := fun w hw ↦ by
      simp only [boxRemPos, Set.mem_sdiff, Set.mem_ofPred_eq, PiLp.neg_apply, neg_pos, hw,
        true_and, Set.mem_union, not_or]
    have hv_pos : 0 < v 2 := by simp only [PiLp.neg_apply, neg_lt_zero] at hv; exact hv
    simp only [compVelFactor, hu, hv, ↓reduceIte, neg_neg]
    by_cases hUu : -u ∈ boxU <;> by_cases hVv : v ∈ boxV
    · have hw1 : compEqWeight u = 1 := by
        rw [← compEqWeight_neg, compEqWeight,
          ite_eq_left_iff.mpr fun h ↦ absurd (norm_lt_eight_of_mem_boxU hUu) h]
      have hw2 : compEqWeight v = 1 := by
        rw [compEqWeight, ite_eq_left_iff.mpr fun h ↦ absurd (norm_lt_eight_of_mem_boxV hVv) h]
      have hnVu : -u ∉ boxV := Set.disjoint_left.mp boxU_disjoint_boxV hUu
      have hnRu : -u ∉ boxRemPos := fun h ↦ h.2 (Or.inl hUu)
      have hnUv : v ∉ boxU := Set.disjoint_right.mp boxU_disjoint_boxV hVv
      have hnRv : v ∉ boxRemPos := fun h ↦ h.2 (Or.inr hVv)
      simp [hUu, hVv, hnVu, hnRu, hnUv, hnRv, hw1, hw2]
      ring
    · have hnVu : -u ∉ boxV := Set.disjoint_left.mp boxU_disjoint_boxV hUu
      have hnRu : -u ∉ boxRemPos := fun h ↦ h.2 (Or.inl hUu)
      by_cases hUv : v ∈ boxU
      · have hnRv : v ∉ boxRemPos := fun h ↦ h.2 (Or.inl hUv)
        simp [hUu, hVv, hnVu, hnRu, hUv, hnRv]
      · have hRv : v ∈ boxRemPos := ⟨hv_pos, fun hm ↦ hm.elim hUv hVv⟩
        simp [hUu, hVv, hnVu, hnRu, hUv, hRv]
    · have hnUv : v ∉ boxU := Set.disjoint_right.mp boxU_disjoint_boxV hVv
      have hnRv : v ∉ boxRemPos := fun h ↦ h.2 (Or.inr hVv)
      by_cases hVu : -u ∈ boxV
      · have hnRu : -u ∉ boxRemPos := fun h ↦ h.2 (Or.inr hVu)
        simp [hUu, hVv, hVu, hnRu, hnUv, hnRv]
      · have hRu : -u ∈ boxRemPos := (hrem u hu).mpr ⟨hUu, hVu⟩
        simp [hUu, hVv, hVu, hRu, hnUv, hnRv]
    · by_cases hVu : -u ∈ boxV <;> by_cases hUv : v ∈ boxU
      · have hw1 : compEqWeight u = 1 := by
          rw [← compEqWeight_neg, compEqWeight,
            ite_eq_left_iff.mpr fun h ↦ absurd (norm_lt_eight_of_mem_boxV hVu) h]
        have hw2 : compEqWeight v = 1 := by
          rw [compEqWeight, ite_eq_left_iff.mpr fun h ↦ absurd (norm_lt_eight_of_mem_boxU hUv) h]
        have hnRu : -u ∉ boxRemPos := fun h ↦ h.2 (Or.inr hVu)
        have hnRv : v ∉ boxRemPos := fun h ↦ h.2 (Or.inl hUv)
        simp [hUu, hVv, hVu, hnRu, hUv, hnRv, hw1, hw2]
        ring
      · have hnRu : -u ∉ boxRemPos := fun h ↦ h.2 (Or.inr hVu)
        have hRv : v ∈ boxRemPos := ⟨hv_pos, fun hm ↦ hm.elim hUv hVv⟩
        simp [hUu, hVv, hVu, hnRu, hUv, hRv]
      · have hRu : -u ∈ boxRemPos := (hrem u hu).mpr ⟨hUu, hVu⟩
        have hnRv : v ∉ boxRemPos := fun h ↦ h.2 (Or.inl hUv)
        simp [hUu, hVv, hVu, hRu, hUv, hnRv]
      · have hRu : -u ∈ boxRemPos := (hrem u hu).mpr ⟨hUu, hVu⟩
        have hRv : v ∈ boxRemPos := ⟨hv_pos, fun hm ↦ hm.elim hUv hVv⟩
        simp [hUu, hVv, hVu, hRu, hUv, hRv, compEqWeight_neg]
        ring
  · have hfr : visibleFluxSmooth (-v) stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg (by rw [hcoord]; exact hv)
    have hv_le : v 2 ≤ 0 := by
      have hv' : 0 ≤ (-v) 2 := hv
      simp only [PiLp.neg_apply] at hv'
      linarith
    have hrem : v ∉ boxRemPos := fun h ↦ not_lt.mpr hv_le h.1
    have hV : v ∉ boxV := fun h ↦ not_lt.mpr hv_le (by linarith [h.2.2.1])
    have hU : v ∉ boxU := fun h ↦ not_lt.mpr hv_le h.2.2.1
    have hl : compVelFactor u v = 0 := by
      simp [compVelFactor, hu, hU, hV, hrem]
    rw [hl, hfr, zero_mul, zero_mul, mul_zero, zero_mul]
  · have hfi : visibleFluxSmooth u stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg (by rw [hcoord]; exact hu)
    have hu_le : (-u) 2 ≤ 0 := by simp only [PiLp.neg_apply]; linarith
    have hrem : -u ∉ boxRemPos := fun h ↦ not_lt.mpr hu_le h.1
    have hV : -u ∉ boxV := fun h ↦ not_lt.mpr hu_le (by linarith [h.2.2.1])
    have hU : -u ∉ boxU := fun h ↦ not_lt.mpr hu_le h.2.2.1
    have hr : compVelFactor (-v) (-u) = 0 := by
      rw [compVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
      simp [hU, hV, hrem]
    rw [hfi, hr]; simp only [mul_zero, zero_mul]
  · have hfi : visibleFluxSmooth u stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg (by rw [hcoord]; exact hu)
    have hfr : visibleFluxSmooth (-v) stdE2 = 0 :=
      visibleFluxSmooth_eq_zero_of_nonneg (by rw [hcoord]; exact hv)
    rw [hfi, hfr, mul_zero, zero_mul, mul_zero, zero_mul]

/-- Local kernel on `PhaseState` belonging to
`pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) compFφ0`, pairing
`-boxU ↔ boxV` and `boxRemPos⁻ ↔ boxRemPos` on `{u 2 < 0}` and `negHalf` on `{0 ≤ u 2}` with
ballistic time jump `Δt ∈ (1, 3/2)`. -/
def compKernel (φi φr : PhaseState) : ℝ :=
  unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φr.1 - φi.1) *
    ((2 : ℝ) * (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (φr.2.2 - φi.2.2)) *
    compVelFactor φi.2.1 φr.2.1

/-- Reciprocity equilibrium weight `fφ0` paired with `compKernel`. -/
def compFφ0 (φ : PhaseState) : ℝ := compEqWeight φ.2.1

theorem compKernel_nonneg : IsNonneg compKernel := by
  rw [IsNonneg_iff]; intro φi φr; rw [compKernel]
  exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))
    (compVelFactor_nonneg _ _)

theorem compKernel_normalised : IsNormalised compKernel := by
  rw [IsNormalised_iff]; intro φi
  let f1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun r ↦ unitCube3.indicator (fun _ ↦ (1 : ℝ)) (r - φi.1)
  let f2 : EuclideanSpace ℝ (Fin 3) → ℝ := compVelFactor φi.2.1
  let f3 : ℝ → ℝ := fun t ↦
    (2 : ℝ) * (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (t - φi.2.2)
  have hf1 := integrable_unitCube3_sub φi.1
  have hf2 := compVelFactor_integral φi.2.1
  have hf3 : Integrable f3 ∧ ∫ t : ℝ, f3 t = 1 := by
    obtain ⟨hi, hv⟩ := setIntegral_Ioo_const_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hcomp : Integrable (fun t : ℝ ↦
        (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (t - φi.2.2)) :=
      hi.comp_sub_right φi.2.2
    refine ⟨by simpa only [f3] using hcomp.const_mul 2, ?_⟩
    simp only [f3, integral_const_mul, integral_sub_right_eq_self _ φi.2.2, hv]
    norm_num
  have heqK : compKernel φi = fun φr : PhaseState ↦ f1 φr.1 * (f2 φr.2.1 * f3 φr.2.2) := by
    ext φr; rw [compKernel]; ring
  rw [heqK]
  refine ⟨?_, ?_⟩
  · rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
      Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) ℝ]
    exact hf1.1.mul_prod (hf2.1.mul_prod hf3.1)
  · rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
      Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) ℝ,
      integral_prod_mul (f := f1) (g := fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f2 q.1 * f3 q.2),
      integral_prod_mul (f := f2) (g := f3), hf1.2, hf2.2, hf3.2, mul_one, mul_one]

theorem compKernel_pointwiseReciprocal :
    IsPointwiseReciprocal compKernel (fun v ↦ visibleFluxSmooth v stdE2) compFφ0 := by
  classical
  rw [IsPointwiseReciprocal_iff]; intro φi φr
  have hcube : unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φr.1 - φi.1) =
      unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) := by
    have hsub : φi.1 - φr.1 = -(φr.1 - φi.1) := by simp [sub_eq_add_neg]
    by_cases hm : φr.1 - φi.1 ∈ unitCube3
    · have hm' : φi.1 - φr.1 ∈ unitCube3 := by rw [hsub, unitCube3_neg_mem_iff]; exact hm
      simp [hm, hm']
    · have hm' : φi.1 - φr.1 ∉ unitCube3 := by rw [hsub, unitCube3_neg_mem_iff]; exact hm
      simp [hm, hm']
  have htime : (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (φr.2.2 - φi.2.2) =
      (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (-φi.2.2 - -φr.2.2) := by
    congr 1; ring
  simp only [compKernel, timeReverseState_fst, timeReverseState_snd, compFφ0, compEqWeight_neg]
  rw [hcube, htime]
  have hvel := compVelFactor_reciprocal φi.2.1 φr.2.1
  calc unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
        (2 * (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (-φi.2.2 - -φr.2.2)) *
        compVelFactor φi.2.1 φr.2.1 * visibleFluxSmooth φi.2.1 stdE2 * compEqWeight φi.2.1
      = unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
          (2 * (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (-φi.2.2 - -φr.2.2)) *
          (compVelFactor φi.2.1 φr.2.1 * visibleFluxSmooth φi.2.1 stdE2 *
            compEqWeight φi.2.1) := by ring
    _ = unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
          (2 * (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (-φi.2.2 - -φr.2.2)) *
          (compVelFactor (-φr.2.1) (-φi.2.1) * visibleFluxSmooth (-φr.2.1) stdE2 *
            compEqWeight φr.2.1) := by rw [hvel]
    _ = unitCube3.indicator (fun _ ↦ (1 : ℝ)) (φi.1 - φr.1) *
          (2 * (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (-φi.2.2 - -φr.2.2)) *
          compVelFactor (-φr.2.1) (-φi.2.1) * visibleFluxSmooth (-φr.2.1) stdE2 *
          compEqWeight φr.2.1 := by ring

theorem compKernel_mem_pointwise :
    compKernel ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) compFφ0 :=
  (mem_pointwiseScatteringKernelSet_iff _ _ _).mpr
    ⟨compKernel_pointwiseReciprocal, compKernel_normalised, compKernel_nonneg⟩

theorem compKernel_mem_kernelSet : compKernel ∈ kernelSet :=
  pointwiseScatteringKernelSet_subset_kernelSet _ _ compKernel_mem_pointwise

theorem compKernel_eq_zero_of_time_le {a b : PhaseState} (hab : b.2.2 ≤ a.2.2 + 1) :
    compKernel a b = 0 := by
  have hnot : b.2.2 - a.2.2 ∉ Set.Ioo (1 : ℝ) (3 / 2) := fun h ↦ by linarith [h.1]
  rw [compKernel, Set.indicator_of_notMem hnot]
  ring

theorem compKernel_eq_zero_of_unit_neg_coord0_nonpos {a b : PhaseState} (hnorm : ‖a.2.1‖ = 1)
    (ha2 : a.2.1 2 < 0) (hb0 : b.2.1 0 ≤ 0) : compKernel a b = 0 := by
  classical
  have haU : -a.2.1 ∈ boxU := unit_neg_vel_mem_neg_boxU hnorm ha2
  have haV : -a.2.1 ∉ boxV := Set.disjoint_left.mp boxU_disjoint_boxV haU
  have haR : -a.2.1 ∉ boxRemPos := fun h ↦ h.2 (Or.inl haU)
  have hbV : b.2.1 ∉ boxV := fun h ↦ by linarith [h.1.1]
  rw [compKernel, compVelFactor, ite_eq_left_iff.mpr fun h ↦ absurd ha2 h,
    Set.indicator_of_mem haU, Set.indicator_of_notMem hbV, Set.indicator_of_notMem haV,
    Set.indicator_of_notMem haR]
  ring

theorem compKernel_pos_lower_bound {a b : PhaseState} (hr : b.1 - a.1 ∈ unitCube3)
    (ht1 : 1 < b.2.2 - a.2.2) (ht2 : b.2.2 - a.2.2 < 3 / 2)
    (ha : -a.2.1 ∈ boxU) (hb : b.2.1 ∈ boxV) : (3 / 25 : ℝ) ≤ compKernel a b := by
  classical
  have ha2 : a.2.1 2 < 0 := by
    have h0 : 0 < (-a.2.1) 2 := ha.2.2.1
    simp only [PiLp.neg_apply, neg_pos] at h0; exact h0
  have haV : -a.2.1 ∉ boxV := Set.disjoint_left.mp boxU_disjoint_boxV ha
  have haR : -a.2.1 ∉ boxRemPos := fun h ↦ h.2 (Or.inl ha)
  have hinner : ⟪-b.2.1, stdE2⟫_ℝ < 0 := by
    rw [inner_neg_left, stdE2_def, EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]
    exact neg_lt_zero.mpr (lt_trans (by norm_num) hb.2.2.1)
  have hvis : 3 / 2 ≤ visibleFluxSmooth (-b.2.1) stdE2 := by
    rw [visibleFluxSmooth_eq_neg_of_neg hinner, inner_neg_left, neg_neg, stdE2_def,
      EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]
    exact hb.2.2.1.le
  have htmem : b.2.2 - a.2.2 ∈ Set.Ioo (1 : ℝ) (3 / 2) := ⟨ht1, ht2⟩
  rw [compKernel, compVelFactor, Set.indicator_of_mem hr, Set.indicator_of_mem htmem,
    ite_eq_left_iff.mpr fun h ↦ absurd ha2 h, Set.indicator_of_mem ha,
    Set.indicator_of_mem hb, Set.indicator_of_notMem haV, Set.indicator_of_notMem haR,
    add_zero, add_zero]
  linarith

theorem compKernel_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ a b : PhaseState, compKernel a b ≤ M := by
  classical
  let B : ℝ := max (1 / 10 : ℝ) (max (8 / remNorm) (8 / negHalfNorm))
  have hB1 : (1 / 10 : ℝ) ≤ B := le_max_left _ _
  have hB2 : 8 / remNorm ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3 : 8 / negHalfNorm ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hB_nn : 0 ≤ B := le_trans (by norm_num) hB1
  refine ⟨2 * B, mul_nonneg (by norm_num) hB_nn, fun a b ↦ ?_⟩
  have hst : unitCube3.indicator (fun _ ↦ (1 : ℝ)) (b.1 - a.1) *
      ((2 : ℝ) * (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ)) (b.2.2 - a.2.2)) ≤ 2 := by
    have h1 : unitCube3.indicator (fun _ ↦ (1 : ℝ)) (b.1 - a.1) ≤ 1 := by
      by_cases h : b.1 - a.1 ∈ unitCube3 <;> simp [h]
    have h2 : (2 : ℝ) * (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ))
        (b.2.2 - a.2.2) ≤ 2 := by
      by_cases h : b.2.2 - a.2.2 ∈ Set.Ioo (1 : ℝ) (3 / 2) <;> simp [h]
    have h2n : 0 ≤ (2 : ℝ) * (Set.Ioo (1 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ))
        (b.2.2 - a.2.2) := mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    calc _ ≤ 1 * 2 := mul_le_mul h1 h2 h2n zero_le_one
      _ = 2 := one_mul 2
  have hvis_bound : ∀ v : EuclideanSpace ℝ (Fin 3),
      visibleFluxSmooth v stdE2 * compEqWeight v ≤ 8 := fun v ↦ by
    have hv_le : visibleFluxSmooth v stdE2 ≤ ‖v‖ := by
      rw [visibleFluxSmooth_def]; split_ifs
      · calc |⟪v, stdE2⟫_ℝ| ≤ ‖v‖ * ‖stdE2‖ := abs_real_inner_le_norm _ _
          _ = ‖v‖ := by rw [norm_stdE2, mul_one]
      · exact norm_nonneg v
    by_cases hv8 : ‖v‖ < 8
    · rw [compEqWeight, ite_eq_left_iff.mpr fun h ↦ absurd hv8 h, mul_one]; linarith
    · have hnorm_ge : 8 ≤ ‖v‖ := not_lt.mp hv8
      have he : ‖v‖ * Real.exp (-‖v‖ ^ 2) ≤ 1 := by
        have h1 : ‖v‖ ≤ Real.exp (‖v‖ ^ 2) :=
          (by nlinarith [norm_nonneg v] : ‖v‖ ≤ ‖v‖ ^ 2 + 1).trans (Real.add_one_le_exp _)
        calc ‖v‖ * Real.exp (-‖v‖ ^ 2)
            ≤ Real.exp (‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [compEqWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hv8]
      have hmul := mul_le_mul_of_nonneg_right hv_le (Real.exp_pos (-‖v‖ ^ 2)).le
      linarith
  have hbox_vis : ∀ v : EuclideanSpace ℝ (Fin 3), (v ∈ boxV ∨ v ∈ boxU) →
      visibleFluxSmooth (-v) stdE2 ≤ 5 / 2 := fun v hv ↦ by
    rw [visibleFluxSmooth_def]; split_ifs with hlt
    · have hpos : 0 < v 2 := hv.elim (fun h ↦ by linarith [h.2.2.1]) (fun h ↦ h.2.2.1)
      have hhi : v 2 < 5 / 2 := hv.elim (fun h ↦ h.2.2.2) (fun h ↦ by linarith [h.2.2.2])
      rw [inner_neg_left, stdE2_def, EuclideanSpace.inner_single_right]
      simp only [one_mul, starRingEnd_apply, star_trivial, abs_neg, abs_of_pos hpos]
      exact hhi.le
    · norm_num
  have hval_le : compVelFactor a.2.1 b.2.1 ≤ B := by
    rw [compVelFactor]
    by_cases ha2 : a.2.1 2 < 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha2 h]
      by_cases haU : -a.2.1 ∈ boxU
      · have haV : -a.2.1 ∉ boxV := Set.disjoint_left.mp boxU_disjoint_boxV haU
        have haR : -a.2.1 ∉ boxRemPos := fun h ↦ h.2 (Or.inl haU)
        rw [Set.indicator_of_mem haU, Set.indicator_of_notMem haV, Set.indicator_of_notMem haR,
          add_zero, add_zero]
        by_cases hbV : b.2.1 ∈ boxV
        · rw [Set.indicator_of_mem hbV]
          exact (div_le_div_of_nonneg_right (hbox_vis _ (Or.inl hbV)) (by norm_num)).trans
            (by linarith)
        · rw [Set.indicator_of_notMem hbV]; exact hB_nn
      · by_cases haV : -a.2.1 ∈ boxV
        · have haR : -a.2.1 ∉ boxRemPos := fun h ↦ h.2 (Or.inr haV)
          rw [Set.indicator_of_notMem haU, Set.indicator_of_mem haV, Set.indicator_of_notMem haR,
            zero_add, add_zero]
          by_cases hbU : b.2.1 ∈ boxU
          · rw [Set.indicator_of_mem hbU]
            exact (div_le_div_of_nonneg_right (hbox_vis _ (Or.inr hbU)) (by norm_num)).trans
              (by linarith)
          · rw [Set.indicator_of_notMem hbU]; exact hB_nn
        · rw [Set.indicator_of_notMem haU, Set.indicator_of_notMem haV, zero_add, zero_add]
          by_cases haR : -a.2.1 ∈ boxRemPos
          · rw [Set.indicator_of_mem haR]
            by_cases hbR : b.2.1 ∈ boxRemPos
            · rw [Set.indicator_of_mem hbR]
              have hb := hvis_bound (-b.2.1); rw [compEqWeight_neg] at hb
              exact (div_le_div_of_nonneg_right hb remNorm_pos.le).trans hB2
            · rw [Set.indicator_of_notMem hbR]; exact hB_nn
          · rw [Set.indicator_of_notMem haR]; exact hB_nn
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha2]
      split_ifs
      · exact (div_le_div_of_nonneg_right (hvis_bound b.2.1) negHalfNorm_pos.le).trans hB3
      · exact hB_nn
  rw [compKernel]
  exact mul_le_mul hst hval_le (compVelFactor_nonneg _ _) (by norm_num)

end

end Papers.arxiv_2605_31109

end

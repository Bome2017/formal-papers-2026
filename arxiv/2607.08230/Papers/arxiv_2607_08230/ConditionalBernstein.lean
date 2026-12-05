module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Marina Meila, "Selecting
   Interpretable Circular Coordinates from Data", arXiv:2607.08230v1,
   https://arxiv.org/abs/2607.08230. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08230.StochasticBigO

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Bernstein

/-!
# Conditional Bernstein Concentration and Empirical Reciprocal Replacement

This module formalizes Step 1 of Proposition A.7 of *Selecting Interpretable Circular Coordinates
from Data*:

1. **Continuum kernel mass and empirical reciprocal discrepancy**: `contKernelMass`
   (`q_h(x) = ∫ y, K x y ∂ν`) and `reciprocalDiff`
   (`Δ_{N,h} = sup_i |r_i - (q_h(x_i))⁻¹|`).
2. **Conditional Bernstein tail bounds**: fixed-`N`
   (`measureReal_empiricalKernelMass_div_pred_sub_ge_le`) and asymptotic
   (`exists_bernstein_empiricalKernelMass_tail`) exponential tail bounds for the
   leave-one-out empirical kernel mass `q_i / (N - 1)` around `q_h(x_i)` via product-measure
   splitting (`TauCeti.measurePreserving_piSplitAt`) and two-sided Bernstein
   (`ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_abs_le`).
3. **Uniform supremum and reciprocal replacement rates**: `O_P(√(log N / (N h_N^d)))` bounds for
   `sup_i |q_i / (N - 1) - q_h(x_i)|`, `sup_i |q_i / N - q_h(x_i)|`, `Δ_{N,h}`, and the
   reciprocal replacement error `⟨c_a, c_b⟩_M - tildeInner`.

All declarations live under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2607_08230

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ## Part 3: Conditional Bernstein Concentration and Reciprocal Replacement -/

section ConditionalBernstein

/-- Continuum kernel mass `q_h(x) = ∫ y, K x y ∂ν`. -/
noncomputable def contKernelMass {M : Type*} [MeasurableSpace M] (ν : Measure M)
    (K : M → M → ℝ) (x : M) : ℝ :=
  ∫ y, K x y ∂ν

/-- Unapplied definitional equation for `contKernelMass`. -/
theorem contKernelMass_def {M : Type*} [MeasurableSpace M] (ν : Measure M) (K : M → M → ℝ) :
    contKernelMass ν K = fun x ↦ ∫ y, K x y ∂ν := by rfl

/-- Pointwise evaluation of `contKernelMass`. -/
@[simp]
theorem contKernelMass_apply {M : Type*} [MeasurableSpace M] (ν : Measure M) (K : M → M → ℝ)
    (x : M) :
    contKernelMass ν K x = ∫ y, K x y ∂ν := by rfl

/-- Uniform maximum discrepancy `Δ_{N,h} = sup_i |r_i - (q_h(x_i))⁻¹|` between empirical and
continuum kernel-mass reciprocals (defined as `0` when `N = 0`). -/
noncomputable def reciprocalDiff {M : Type*} [MeasurableSpace M] {N : ℕ} (ν : Measure M)
    (K : M → M → ℝ) (x : Fin N → M) : ℝ :=
  if hN : 0 < N then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦
      |empiricalReciprocal K x i - (contKernelMass ν K (x i))⁻¹|
  else 0

/-- Evaluation of `reciprocalDiff` when `0 < N`. -/
theorem reciprocalDiff_of_pos {M : Type*} [MeasurableSpace M] {N : ℕ} (hN : 0 < N)
    (ν : Measure M) (K : M → M → ℝ) (x : Fin N → M) :
    reciprocalDiff ν K x =
      (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦
        |empiricalReciprocal K x i - (contKernelMass ν K (x i))⁻¹| :=
  dite_eq_left hN

/-- Evaluation of `reciprocalDiff` when `N = 0`. -/
@[simp]
theorem reciprocalDiff_zero {M : Type*} [MeasurableSpace M] (ν : Measure M) (K : M → M → ℝ)
    (x : Fin 0 → M) :
    reciprocalDiff ν K x = 0 :=
  dite_eq_right (Nat.not_lt_zero 0)

/-- Nonnegativity of `reciprocalDiff`. -/
theorem reciprocalDiff_nonneg {M : Type*} [MeasurableSpace M] {N : ℕ} (ν : Measure M)
    (K : M → M → ℝ) (x : Fin N → M) :
    0 ≤ reciprocalDiff ν K x := by
  by_cases hN : 0 < N
  · rw [reciprocalDiff_of_pos hN]
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i : Fin N ↦
        |empiricalReciprocal K x i - (contKernelMass ν K (x i))⁻¹|) (Finset.mem_univ ⟨0, hN⟩))
  · dsimp only [reciprocalDiff]
    rw [dite_eq_right hN]

/-- Every coordinate difference `|r_i - (q_h(x_i))⁻¹|` is bounded by `reciprocalDiff`. -/
theorem abs_empiricalReciprocal_sub_le_reciprocalDiff {M : Type*} [MeasurableSpace M] {N : ℕ}
    (ν : Measure M) (K : M → M → ℝ) (x : Fin N → M) (i : Fin N) :
    |empiricalReciprocal K x i - (contKernelMass ν K (x i))⁻¹| ≤ reciprocalDiff ν K x := by
  have hN : 0 < N := i.pos
  rw [reciprocalDiff_of_pos hN]
  exact Finset.le_sup' (fun j : Fin N ↦
    |empiricalReciprocal K x j - (contKernelMass ν K (x j))⁻¹|) (Finset.mem_univ i)

private lemma tendsto_sqrt_log_div_atTop {d : ℕ} {h : ℕ → ℝ}
    (hh_rate : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N ^ d / Real.log (N : ℝ))
      Filter.atTop Filter.atTop) :
    Tendsto (fun N : ℕ ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d)))
      Filter.atTop (𝓝 0) := by
  have h_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) * h N ^ d / Real.log (N : ℝ))⁻¹)
      Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hh_rate
  have h_eq : (fun N : ℕ ↦ Real.log (N : ℝ) / ((N : ℝ) * h N ^ d)) =
      (fun N : ℕ ↦ ((N : ℝ) * h N ^ d / Real.log (N : ℝ))⁻¹) := by
    ext N; rw [inv_div]
  rw [← Real.sqrt_zero]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp (h_eq ▸ h_inv)

/-- **Fixed-`N` conditional Bernstein tail bound** for leave-one-out empirical kernel masses:
conditioning on `X_i` via `TauCeti.measurePreserving_piSplitAt` and applying two-sided Bernstein
yields an exponential tail bound uniform in `i : Fin N` for all `N ≥ 2` and `t > 0`. -/
theorem measureReal_empiricalKernelMass_div_pred_sub_ge_le
    {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {N : ℕ} (hN2 : 2 ≤ N) {K₀ : M → M → ℝ}
    (hK_meas : Measurable (Function.uncurry K₀))
    (hK_nonneg : ∀ x y, 0 ≤ K₀ x y)
    {B C₀ h_pow t : ℝ} (hB : 0 < B) (hC₀ : 0 ≤ C₀) (hh : 0 < h_pow) (ht : 0 < t)
    (hK_le : ∀ x y, K₀ x y ≤ B * h_pow⁻¹)
    (hq_le : ∀ x, contKernelMass ν K₀ x ≤ C₀)
    {X₀ : Fin N → Ω₀ → M} (hX_indep : iIndepFun X₀ P₀)
    (hX_meas : ∀ j, Measurable (X₀ j)) (hX_law : ∀ j, P₀.map (X₀ j) = ν)
    (i : Fin N) :
    P₀.real {ω | t ≤
        |empiricalKernelMass K₀ (fun j ↦ X₀ j ω) i / ((N : ℝ) - 1) -
          contKernelMass ν K₀ (X₀ i ω)|} ≤
      2 * Real.exp (-(((N : ℝ) - 1) * h_pow * t ^ 2) / (2 * (B * C₀ + B * t / 3))) := by
  have : IsProbabilityMeasure P₀ := hX_indep.isProbabilityMeasure
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2
    linarith
  have hK_slice : ∀ x : M, Measurable (fun y : M ↦ K₀ x y) := fun x ↦
    hK_meas.comp (measurable_const.prodMk measurable_id)
  have hK_int : ∀ x : M, Integrable (fun y : M ↦ K₀ x y) ν := fun x ↦
    (integrable_const (B * h_pow⁻¹)).mono' (hK_slice x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hK_nonneg x y)]
        exact hK_le x y)
  have hq_meas : Measurable (contKernelMass ν K₀) := by
    have heq : contKernelMass ν K₀ =
        fun x ↦ (∫⁻ y, ENNReal.ofReal (Function.uncurry K₀ (x, y)) ∂ν).toReal := by
      ext x
      rw [contKernelMass_apply,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y ↦ hK_nonneg x y)
          (hK_slice x).aestronglyMeasurable]
      rfl
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp hK_meas).lintegral_prod_right'.ennreal_toReal
  let Φ : Ω₀ → (Fin N → M) := fun ω j ↦ X₀ j ω
  have hΦ_meas : Measurable Φ := Measurable.of_eval hX_meas
  have hΦ_law : P₀.map Φ = Measure.pi fun _ : Fin N ↦ ν := by
    rw [hX_indep.map_fun_eq_pi_map fun j ↦ (hX_meas j).aemeasurable]
    congr 1; exact funext hX_law
  let S : Set (Fin N → M) := {w | t ≤ |empiricalKernelMass K₀ w i / ((N : ℝ) - 1) -
    contKernelMass ν K₀ (w i)|}
  have hS_meas : MeasurableSet S := by
    have h_pi_i : Measurable (fun w : Fin N → M ↦ w i) := measurable_pi_apply i
    have h_sub : Measurable (fun w : Fin N → M ↦
        empiricalKernelMass K₀ w i / ((N : ℝ) - 1) - contKernelMass ν K₀ (w i)) := by
      simp_rw [empiricalKernelMass_apply]
      exact ((Finset.measurable_sum _ fun l _ ↦
        hK_meas.comp (h_pi_i.prodMk (measurable_pi_apply l))).div_const _).sub
        (hq_meas.comp h_pi_i)
    have h_abs : Measurable (fun w : Fin N → M ↦
        |empiricalKernelMass K₀ w i / ((N : ℝ) - 1) - contKernelMass ν K₀ (w i)|) := by
      simpa only [Real.norm_eq_abs] using h_sub.norm
    exact measurableSet_Ici.preimage h_abs
  let e := Equiv.piSplitAt i (fun _ : Fin N ↦ M)
  let π_rem : Measure ({j : Fin N // j ≠ i} → M) := Measure.pi fun _ ↦ ν
  let U : Set (M × ({j : Fin N // j ≠ i} → M)) :=
    {p | t ≤ |(∑ j : {j : Fin N // j ≠ i}, K₀ p.1 (p.2 j)) / ((N : ℝ) - 1) -
      contKernelMass ν K₀ p.1|}
  have hU_meas : MeasurableSet U := by
    have h_sub : Measurable (fun p : M × ({j : Fin N // j ≠ i} → M) ↦
        (∑ j : {j : Fin N // j ≠ i}, K₀ p.1 (p.2 j)) / ((N : ℝ) - 1) -
          contKernelMass ν K₀ p.1) := by
      refine ((Finset.measurable_sum _ fun j _ ↦ ?_).div_const _).sub (hq_meas.comp measurable_fst)
      have h_eval_j : Measurable (fun q : {j : Fin N // j ≠ i} → M ↦ q j) := measurable_pi_apply j
      exact hK_meas.comp (measurable_fst.prodMk (h_eval_j.comp measurable_snd))
    have h_abs : Measurable (fun p : M × ({j : Fin N // j ≠ i} → M) ↦
        |(∑ j : {j : Fin N // j ≠ i}, K₀ p.1 (p.2 j)) / ((N : ℝ) - 1) -
          contKernelMass ν K₀ p.1|) := by
      simpa only [Real.norm_eq_abs] using h_sub.norm
    exact measurableSet_Ici.preimage h_abs
  have h_sum_eq : ∀ w : Fin N → M,
      empiricalKernelMass K₀ w i = ∑ j : {j : Fin N // j ≠ i}, K₀ (w i) (w j.1) := fun w ↦ by
    rw [empiricalKernelMass_apply]
    refine Finset.sum_bij (fun (j : {j : Fin N // j ≠ i}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun l hl ↦ ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl) |>.symm
  have hS_pre : e ⁻¹' U = S := by
    ext w
    simp only [mem_preimage, U, S, mem_ofPred_eq, e, Equiv.piSplitAt_apply, h_sum_eq w]
  have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin N ↦ ν) i
  have h_event_eq :
      {ω | t ≤ |empiricalKernelMass K₀ (fun j ↦ X₀ j ω) i / ((N : ℝ) - 1) -
        contKernelMass ν K₀ (X₀ i ω)|} = Φ ⁻¹' S := rfl
  have hP_eq : P₀.real (Φ ⁻¹' S) = ∫ x₀, π_rem.real {y | (x₀, y) ∈ U} ∂ν := by
    have h_split_meas : (Measure.pi fun _ : Fin N ↦ ν) (e ⁻¹' U) = (ν.prod π_rem) U := by
      dsimp only [e, π_rem]
      exact hmp.measure_preimage hU_meas.nullMeasurableSet
    have h_meas_fiber : Measurable (fun x₀ : M ↦ (π_rem (Prod.mk x₀ ⁻¹' U)).toReal) := by
      have h_ind : (fun x₀ : M ↦ (π_rem (Prod.mk x₀ ⁻¹' U)).toReal) =
          fun x₀ : M ↦ (∫⁻ y, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀, y) ∂π_rem).toReal := by
        ext x₀
        congr 1
        have hpre : MeasurableSet (Prod.mk x₀ ⁻¹' U) := hU_meas.preimage measurable_prodMk_left
        exact ((lintegral_indicator_const hpre 1).trans (one_mul _)).symm
      rw [h_ind]
      exact ((measurable_const.indicator hU_meas).lintegral_prod_right').ennreal_toReal
    have hrhs : (∫ x₀, π_rem.real {y | (x₀, y) ∈ U} ∂ν) =
        ∫ x₀, (π_rem (Prod.mk x₀ ⁻¹' U)).toReal ∂ν := rfl
    rw [hrhs, Measure.real, ← Measure.map_apply hΦ_meas hS_meas, hΦ_law, ← hS_pre,
      h_split_meas, Measure.prod_apply hU_meas,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        h_meas_fiber.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x₀ ↦ ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top π_rem _)).symm
  let R : ℝ := 2 * Real.exp (-(((N : ℝ) - 1) * h_pow * t ^ 2) / (2 * (B * C₀ + B * t / 3)))
  have h_fiber : ∀ x₀ : M, π_rem.real {y | (x₀, y) ∈ U} ≤ R := fun x₀ ↦ by
    let Z : {j : Fin N // j ≠ i} → ({j : Fin N // j ≠ i} → M) → ℝ :=
      fun j y ↦ K₀ x₀ (y j) - contKernelMass ν K₀ x₀
    have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦
      ((hK_slice x₀).sub measurable_const).comp (measurable_pi_apply j)
    have hZ_indep : iIndepFun Z π_rem :=
      ProbabilityTheory.iIndepFun_pi fun j ↦
        ((hK_slice x₀).sub measurable_const).aemeasurable
    have hZ_mean : ∀ j, π_rem[Z j] = 0 := fun j ↦ by
      have hmp_j := measurePreserving_eval (fun _ : {j : Fin N // j ≠ i} ↦ ν) j
      have h_sub_meas : Measurable (fun w : M ↦ K₀ x₀ w - contKernelMass ν K₀ x₀) :=
        (hK_slice x₀).sub measurable_const
      have h_eq := (integral_map (μ := π_rem) hmp_j.measurable.aemeasurable
        h_sub_meas.aestronglyMeasurable).symm
      rw [hmp_j.map_eq, integral_sub (hK_int x₀) (integrable_const _), integral_const,
        probReal_univ, one_smul, contKernelMass_apply, sub_self] at h_eq
      dsimp only [Z, π_rem]
      exact h_eq
    have hq_bounds : 0 ≤ contKernelMass ν K₀ x₀ ∧ contKernelMass ν K₀ x₀ ≤ B * h_pow⁻¹ := by
      refine ⟨integral_nonneg fun y ↦ hK_nonneg x₀ y, ?_⟩
      exact (integral_mono (hK_int x₀) (integrable_const (B * h_pow⁻¹)) (hK_le x₀)).trans_eq
        (by simp)
    have hZ_bound : ∀ j y, |Z j y| ≤ B * h_pow⁻¹ := fun j y ↦ by
      dsimp only [Z]
      rw [abs_le]
      have h1 := hK_nonneg x₀ (y j)
      have h2 := hK_le x₀ (y j)
      exact ⟨by linarith [hq_bounds.2], by linarith [hq_bounds.1]⟩
    have h_card : ((Finset.univ : Finset {j : Fin N // j ≠ i}).card : ℝ) = (N : ℝ) - 1 := by
      have hcard1 : Fintype.card {j : Fin N // j = i} = 1 := Fintype.card_unique
      rw [Finset.card_univ, Fintype.card_subtype_compl, hcard1, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have h_set_sub : {y | (x₀, y) ∈ U} ⊆
        {y | ((N : ℝ) - 1) * t ≤ |∑ j : {j : Fin N // j ≠ i}, Z j y|} := fun y hy ↦ by
      simp only [U, mem_ofPred_eq] at hy
      have hsum_id : ∑ j : {j : Fin N // j ≠ i}, Z j y =
          (∑ j : {j : Fin N // j ≠ i}, K₀ x₀ (y j)) - ((N : ℝ) - 1) * contKernelMass ν K₀ x₀ := by
        simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h_card]
      have hmul_sub : ((N : ℝ) - 1) *
          ((∑ j : {j : Fin N // j ≠ i}, K₀ x₀ (y j)) / ((N : ℝ) - 1) - contKernelMass ν K₀ x₀) =
          ∑ j : {j : Fin N // j ≠ i}, Z j y := by
        rw [hsum_id]; field_simp [hN1_pos.ne']
      have hmul : ((N : ℝ) - 1) * t ≤ |∑ j : {j : Fin N // j ≠ i}, Z j y| := by
        calc ((N : ℝ) - 1) * t
            ≤ ((N : ℝ) - 1) *
                |(∑ j : {j : Fin N // j ≠ i}, K₀ x₀ (y j)) / ((N : ℝ) - 1) -
                  contKernelMass ν K₀ x₀| :=
              mul_le_mul_of_nonneg_left hy hN1_pos.le
          _ = |((N : ℝ) - 1) *
                ((∑ j : {j : Fin N // j ≠ i}, K₀ x₀ (y j)) / ((N : ℝ) - 1) -
                  contKernelMass ν K₀ x₀)| := by
              rw [abs_mul, abs_of_pos hN1_pos]
          _ = |∑ j : {j : Fin N // j ≠ i}, Z j y| := by
              rw [hmul_sub]
      simpa only [mem_ofPred_eq] using hmul
    have hbern := hZ_indep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ)
      (b := B * h_pow⁻¹) (ε := ((N : ℝ) - 1) * t)
      (fun j _ ↦ (hZ_meas j).aemeasurable) (fun j _ ↦ hZ_mean j)
      (fun j _ ↦ Filter.Eventually.of_forall (hZ_bound j)) (mul_nonneg hN1_pos.le ht.le)
    have h_var_term : ∀ j : {j : Fin N // j ≠ i},
        ∫ y, Z j y ^ 2 ∂π_rem ≤ B * C₀ * h_pow⁻¹ := fun j ↦ by
      have hmp_j := measurePreserving_eval (fun _ : {j : Fin N // j ≠ i} ↦ ν) j
      have hsq_eq : ∫ y, Z j y ^ 2 ∂π_rem = ∫ w, (K₀ x₀ w - contKernelMass ν K₀ x₀) ^ 2 ∂ν := by
        have h_sq_meas : Measurable (fun w : M ↦ (K₀ x₀ w - contKernelMass ν K₀ x₀) ^ 2) :=
          ((hK_slice x₀).sub measurable_const).pow_const 2
        have h_eq := (integral_map (μ := π_rem) hmp_j.measurable.aemeasurable
          h_sq_meas.aestronglyMeasurable).symm
        rw [hmp_j.map_eq] at h_eq
        exact h_eq
      have hK_sq_int : Integrable (fun w : M ↦ K₀ x₀ w ^ 2) ν := by
        simpa only [sq] using (hK_int x₀).bdd_mul (hK_slice x₀).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w ↦ by
            rw [Real.norm_of_nonneg (hK_nonneg x₀ w)]; exact hK_le x₀ w)
      have hid_sq : ∫ w, (K₀ x₀ w - contKernelMass ν K₀ x₀) ^ 2 ∂ν =
          ∫ w, K₀ x₀ w ^ 2 ∂ν - contKernelMass ν K₀ x₀ ^ 2 := by
        let f₁ : M → ℝ := fun w ↦ K₀ x₀ w ^ 2 - 2 * contKernelMass ν K₀ x₀ * K₀ x₀ w
        let f₂ : M → ℝ := fun _ ↦ contKernelMass ν K₀ x₀ ^ 2
        calc ∫ w, (K₀ x₀ w - contKernelMass ν K₀ x₀) ^ 2 ∂ν
            = ∫ w, (f₁ w + f₂ w) ∂ν := by
                congr 1; exact funext fun w ↦ by dsimp only [f₁, f₂]; ring
          _ = ∫ w, f₁ w ∂ν + ∫ w, f₂ w ∂ν :=
                integral_add (hK_sq_int.sub ((hK_int x₀).const_mul _)) (integrable_const _)
          _ = (∫ w, K₀ x₀ w ^ 2 ∂ν - ∫ w, 2 * contKernelMass ν K₀ x₀ * K₀ x₀ w ∂ν) +
                ∫ w, contKernelMass ν K₀ x₀ ^ 2 ∂ν := by
                dsimp only [f₁, f₂]
                rw [integral_sub hK_sq_int ((hK_int x₀).const_mul _)]
          _ = ∫ w, K₀ x₀ w ^ 2 ∂ν - contKernelMass ν K₀ x₀ ^ 2 := by
                rw [integral_const_mul, integral_const, probReal_univ, one_smul,
                  ← contKernelMass_apply ν K₀ x₀]
                ring
      have hK_sq_le : ∫ w, K₀ x₀ w ^ 2 ∂ν ≤ (B * h_pow⁻¹) * contKernelMass ν K₀ x₀ := by
        rw [contKernelMass_apply, ← integral_const_mul]
        refine integral_mono hK_sq_int ((hK_int x₀).const_mul _) fun w ↦ ?_
        calc K₀ x₀ w ^ 2 = K₀ x₀ w * K₀ x₀ w := sq _
          _ ≤ (B * h_pow⁻¹) * K₀ x₀ w :=
            mul_le_mul_of_nonneg_right (hK_le x₀ w) (hK_nonneg x₀ w)
      rw [hsq_eq, hid_sq]
      have h1 : ∫ w, K₀ x₀ w ^ 2 ∂ν - contKernelMass ν K₀ x₀ ^ 2 ≤
          (B * h_pow⁻¹) * contKernelMass ν K₀ x₀ := by
        linarith [sq_nonneg (contKernelMass ν K₀ x₀)]
      calc ∫ w, K₀ x₀ w ^ 2 ∂ν - contKernelMass ν K₀ x₀ ^ 2
          ≤ (B * h_pow⁻¹) * contKernelMass ν K₀ x₀ := h1
        _ ≤ (B * h_pow⁻¹) * C₀ :=
          mul_le_mul_of_nonneg_left (hq_le x₀) (by positivity)
        _ = B * C₀ * h_pow⁻¹ := by ring
    let v : ℝ := ∑ j : {j : Fin N // j ≠ i}, ∫ y, Z j y ^ 2 ∂π_rem
    have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hv_le : v ≤ ((N : ℝ) - 1) * (B * C₀ * h_pow⁻¹) :=
      (Finset.sum_le_sum fun j _ ↦ h_var_term j).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, h_card])
    let D₁ : ℝ := v + (B * h_pow⁻¹) * (((N : ℝ) - 1) * t) / 3
    let D₂ : ℝ := ((N : ℝ) - 1) * h_pow⁻¹ * (B * C₀ + B * t / 3)
    have hD₁_pos : 0 < D₁ := by
      have : 0 < (B * h_pow⁻¹) * (((N : ℝ) - 1) * t) / 3 := by positivity
      dsimp only [D₁]; linarith
    have hD₁_le_D₂ : D₁ ≤ D₂ := by
      dsimp only [D₁, D₂]
      linarith [show (B * h_pow⁻¹) * (((N : ℝ) - 1) * t) / 3 =
        ((N : ℝ) - 1) * h_pow⁻¹ * (B * t / 3) by ring]
    have h_exp_le :
        Real.exp (-(((N : ℝ) - 1) * t) ^ 2 / (2 * D₁)) ≤
          Real.exp (-(((N : ℝ) - 1) * h_pow * t ^ 2) / (2 * (B * C₀ + B * t / 3))) := by
      refine Real.exp_le_exp.mpr ?_
      have h_alg :
          (((N : ℝ) - 1) * t) ^ 2 / (2 * D₂) =
            (((N : ℝ) - 1) * h_pow * t ^ 2) / (2 * (B * C₀ + B * t / 3)) := by
        dsimp only [D₂]
        have hden : 2 * (B * C₀ + B * t / 3) ≠ 0 := by positivity
        field_simp [hN1_pos.ne', hh.ne', hden]
      rw [neg_div, neg_div, neg_le_neg_iff, ← h_alg]
      gcongr
    exact (measureReal_mono h_set_sub).trans
      (hbern.trans (mul_le_mul_of_nonneg_left h_exp_le zero_le_two))
  rw [h_event_eq, hP_eq]
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (integrable_const R) (Filter.Eventually.of_forall h_fiber)).trans_eq (by simp [R])

/-- **Asymptotic conditional Bernstein tail bound** (eq. `conditional-bernstein`): eventually for
all `N ≥ 2`, all `i : Fin N`, and all `t > 0`, the exceedance probability of
`|q_i / (N - 1) - q_h(x_i)|` is bounded by
`2 * exp (-((N - 1) h_N^d t^2) / (2 (B C₀ + B t / 3)))`. -/
theorem exists_bernstein_empiricalKernelMass_tail
    {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {d : ℕ} {h : ℕ → ℝ} (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    {K : ℕ → M → M → ℝ}
    (hK_meas : ∀ᶠ N in Filter.atTop, Measurable (Function.uncurry (K N)))
    (hK_nonneg : ∀ᶠ N in Filter.atTop, ∀ x y, 0 ≤ K N x y)
    {B : ℝ} (hB : 0 < B)
    (hK_le : ∀ᶠ N in Filter.atTop, ∀ x y, K N x y ≤ B * (h N ^ d)⁻¹)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hq_le : ∀ᶠ N in Filter.atTop, ∀ x, contKernelMass ν (K N) x ≤ C₀)
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = ν) :
    ∀ᶠ N in Filter.atTop, ∀ (i : Fin N) {t : ℝ}, 0 < t →
      (P N).real {ω | t ≤
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
            contKernelMass ν (K N) (X N i ω)|} ≤
        2 * Real.exp (-(((N : ℝ) - 1) * h N ^ d * t ^ 2) / (2 * (B * C₀ + B * t / 3))) := by
  refine ((Filter.eventually_ge_atTop 2).and
    (hh_pos.and (hK_meas.and (hK_nonneg.and (hK_le.and hq_le))))).mono fun N hN i t ht ↦ ?_
  rcases hN with ⟨hN2, hhN, hKm, hKn, hKl, hql⟩
  exact measureReal_empiricalKernelMass_div_pred_sub_ge_le hN2 hKm hKn hB hC₀
    (pow_pos hhN d) ht hKl hql (hX_indep N) (hX_meas N) (hX_law N) i

/-- **Uniform leave-one-out kernel-mass rate** (eq. `q-over-n-minus-one`):
`sup_i |q_i / (N - 1) - q_h(x_i)| = O_P(√(log N / (N h_N^d)))`. -/
theorem isBigOInProbAtTop_sup_empiricalKernelMass_div_pred
    {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {d : ℕ} {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_rate : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N ^ d / Real.log (N : ℝ)) Filter.atTop Filter.atTop)
    {K : ℕ → M → M → ℝ}
    (hK_meas : ∀ᶠ N in Filter.atTop, Measurable (Function.uncurry (K N)))
    (hK_nonneg : ∀ᶠ N in Filter.atTop, ∀ x y, 0 ≤ K N x y)
    {B : ℝ} (hB : 0 < B)
    (hK_le : ∀ᶠ N in Filter.atTop, ∀ x y, K N x y ≤ B * (h N ^ d)⁻¹)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hq_le : ∀ᶠ N in Filter.atTop, ∀ x, contKernelMass ν (K N) x ≤ C₀)
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = ν) :
    IsBigOInProbAtTop P
      (fun N ω ↦ if hN : 0 < N then
        (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
            contKernelMass ν (K N) (X N i ω)|
        else 0)
      (fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))) := by
  have : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX_indep N).isProbabilityMeasure
  let r : ℕ → ℝ := fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))
  let M_const : ℝ := Real.sqrt (8 * B * (C₀ + 1))
  have hM_pos : 0 < M_const := Real.sqrt_pos.mpr (by positivity)
  have hbern := exists_bernstein_empiricalKernelMass_tail hh_pos hK_meas hK_nonneg hB hK_le
    hC₀ hq_le hX_indep hX_meas hX_law
  have hr_tendsto : Tendsto r Filter.atTop (𝓝 0) := tendsto_sqrt_log_div_atTop hh_rate
  have hr_lt_one : ∀ᶠ N in Filter.atTop, M_const * |r N| < 1 := by
    have h1 := Metric.tendsto_nhds.mp hr_tendsto (1 / M_const) (div_pos zero_lt_one hM_pos)
    refine h1.mono fun N hN ↦ ?_
    rw [Real.dist_eq, sub_zero] at hN
    exact (lt_div_iff₀' hM_pos).mp hN
  rw [isBigOInProbAtTop_def]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / ε)
  refine ⟨M_const, hM_pos,
    ((Filter.eventually_ge_atTop (max 3 N₁)).and
      (hh_pos.and (hbern.and hr_lt_one))).mono fun N hN ↦ ?_⟩
  rcases hN with ⟨hN_ge, hhN, hbernN, hr1N⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left 3 N₁) hN_ge
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN1_real_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
  have h_half_N : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3; linarith
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hh_pow_pos : 0 < h N ^ d := pow_pos hhN d
  have hrN_pos : 0 < r N :=
    Real.sqrt_pos.mpr (div_pos hlog_pos (mul_pos hN_real_pos hh_pow_pos))
  set t : ℝ := M_const * |r N|
  have ht_pos : 0 < t := mul_pos hM_pos (abs_pos.mpr hrN_pos.ne')
  have ht_lt_one : t < 1 := hr1N
  have ht_sq : t ^ 2 = (8 * B * (C₀ + 1)) * (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d)) := by
    dsimp only [t, M_const, r]
    rw [abs_of_pos hrN_pos, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h_den_le : B * C₀ + B * t / 3 ≤ B * (C₀ + 1) := by
    have : B * t ≤ B * 1 := mul_le_mul_of_nonneg_left ht_lt_one.le hB.le
    linarith
  have h_exp_ge : 2 * Real.log (N : ℝ) ≤
      (((N : ℝ) - 1) * h N ^ d * t ^ 2) / (2 * (B * C₀ + B * t / 3)) := by
    have h_step1 :
        (((N : ℝ) - 1) * h N ^ d * t ^ 2) / (2 * (B * (C₀ + 1))) ≤
          (((N : ℝ) - 1) * h N ^ d * t ^ 2) / (2 * (B * C₀ + B * t / 3)) := by
      gcongr
    have h_step2 :
        2 * Real.log (N : ℝ) ≤
          (((N : ℝ) - 1) * h N ^ d * t ^ 2) / (2 * (B * (C₀ + 1))) := by
      have h_num :
          ((N : ℝ) / 2) * h N ^ d * t ^ 2 ≤ ((N : ℝ) - 1) * h N ^ d * t ^ 2 := by
        gcongr
      have h_cancel :
          (((N : ℝ) / 2) * h N ^ d * t ^ 2) / (2 * (B * (C₀ + 1))) = 2 * Real.log (N : ℝ) := by
        rw [ht_sq]
        have hden : 2 * (B * (C₀ + 1)) ≠ 0 := by positivity
        field_simp [hN_real_pos.ne', hh_pow_pos.ne', hden]
        ring
      calc 2 * Real.log (N : ℝ)
          = (((N : ℝ) / 2) * h N ^ d * t ^ 2) / (2 * (B * (C₀ + 1))) := h_cancel.symm
        _ ≤ (((N : ℝ) - 1) * h N ^ d * t ^ 2) / (2 * (B * (C₀ + 1))) := by gcongr
    exact h_step2.trans h_step1
  have h_sup_le :
      (P N).real {ω | M_const * |r N| <
        |if hN0 : 0 < N then
          (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ fun i ↦
            |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
              contKernelMass ν (K N) (X N i ω)|
          else 0|} ≤
        (P N).real {ω | t ≤
          (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ fun i ↦
            |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
              contKernelMass ν (K N) (X N i ω)|} := by
    refine measureReal_mono fun ω hω ↦ ?_
    have hdite : (if hN0 : 0 < N then
        (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ fun i ↦
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
            contKernelMass ν (K N) (X N i ω)|
        else 0) =
      (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ fun i ↦
        |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
          contKernelMass ν (K N) (X N i ω)| :=
      dite_eq_left hN_pos
    have hω' : M_const * |r N| <
        abs ((Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ fun i ↦
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
            contKernelMass ν (K N) (X N i ω)|) :=
      lt_of_lt_of_eq hω (congrArg abs hdite)
    have hnn : 0 ≤ (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ fun i ↦
        |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
          contKernelMass ν (K N) (X N i ω)| :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i : Fin N ↦
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
            contKernelMass ν (K N) (X N i ω)|) (Finset.mem_univ ⟨0, hN_pos⟩))
    rw [abs_of_nonneg hnn] at hω'
    exact le_of_lt hω'
  have h_union := ProbabilityTheory.measureReal_sup'_ge_le_sum (μ := P N)
    (Finset.univ : Finset (Fin N)) ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    (fun i ω ↦ |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
      contKernelMass ν (K N) (X N i ω)|) t
  have h_sum_le :
      (∑ i : Fin N, (P N).real {ω | t ≤
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
            contKernelMass ν (K N) (X N i ω)|}) ≤
        (N : ℝ) * (2 * Real.exp (-(2 * Real.log (N : ℝ)))) := by
    refine (Finset.sum_le_sum (g := fun _ : Fin N ↦ 2 * Real.exp (-(2 * Real.log (N : ℝ))))
      fun i _ ↦ (hbernN i ht_pos).trans ?_).trans_eq (by simp)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [neg_div]
    exact neg_le_neg h_exp_ge
  have h_exp_log : Real.exp (-(2 * Real.log (N : ℝ))) = ((N : ℝ) ^ 2)⁻¹ := by
    rw [Real.exp_neg, ← Real.log_rpow hN_real_pos 2,
      Real.exp_log (Real.rpow_pos_of_pos hN_real_pos 2), Real.rpow_two]
  have h_final : (N : ℝ) * (2 * Real.exp (-(2 * Real.log (N : ℝ)))) ≤ ε := by
    rw [h_exp_log]
    have h_eq : (N : ℝ) * (2 * ((N : ℝ) ^ 2)⁻¹) = 2 / (N : ℝ) := by
      field_simp [hN_real_pos.ne']
    rw [h_eq, div_le_iff₀ hN_real_pos]
    have hN_gt : (2 / ε : ℝ) < (N : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_right 3 N₁) hN_ge))
    have h2_lt : 2 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN_gt
      linarith
    linarith
  exact h_sup_le.trans (h_union.trans (h_sum_le.trans h_final))

/-- **Uniform `N`-normalized kernel-mass rate** (eq. `q-over-n`):
`sup_i |q_i / N - q_h(x_i)| = O_P(√(log N / (N h_N^d)))`. -/
theorem isBigOInProbAtTop_sup_empiricalKernelMass_div
    {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {d : ℕ} {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0))
    (hh_rate : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N ^ d / Real.log (N : ℝ)) Filter.atTop Filter.atTop)
    {K : ℕ → M → M → ℝ}
    (hK_meas : ∀ᶠ N in Filter.atTop, Measurable (Function.uncurry (K N)))
    (hK_nonneg : ∀ᶠ N in Filter.atTop, ∀ x y, 0 ≤ K N x y)
    {B : ℝ} (hB : 0 < B)
    (hK_le : ∀ᶠ N in Filter.atTop, ∀ x y, K N x y ≤ B * (h N ^ d)⁻¹)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hq_le : ∀ᶠ N in Filter.atTop, ∀ x, contKernelMass ν (K N) x ≤ C₀)
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = ν) :
    IsBigOInProbAtTop P
      (fun N ω ↦ if hN : 0 < N then
        (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / (N : ℝ) -
            contKernelMass ν (K N) (X N i ω)|
        else 0)
      (fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))) := by
  have : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX_indep N).isProbabilityMeasure
  let r : ℕ → ℝ := fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))
  let S_pred : ∀ N, Ω N → ℝ := fun N ω ↦ if hN : 0 < N then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦
      |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
        contKernelMass ν (K N) (X N i ω)|
    else 0
  let S_div : ∀ N, Ω N → ℝ := fun N ω ↦ if hN : 0 < N then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦
      |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / (N : ℝ) -
        contKernelMass ν (K N) (X N i ω)|
    else 0
  have hS_pred : IsBigOInProbAtTop P S_pred r :=
    isBigOInProbAtTop_sup_empiricalKernelMass_div_pred hh_pos hh_rate hK_meas hK_nonneg hB
      hK_le hC₀ hq_le hX_indep hX_meas hX_law
  have hh_le_one : ∀ᶠ N in Filter.atTop, h N ≤ 1 := by
    refine (Metric.tendsto_nhds.mp hh_zero 1 zero_lt_one).mono fun N hN ↦ ?_
    rw [Real.dist_eq, sub_zero] at hN
    exact le_of_lt (lt_of_abs_lt hN)
  have h_invN_le_r : ∀ᶠ N : ℕ in Filter.atTop, |1 / (N : ℝ)| ≤ 1 * |r N| := by
    obtain ⟨N_log, hN_log⟩ := exists_nat_gt (Real.log 3)⁻¹
    refine ((Filter.eventually_ge_atTop (max 3 N_log)).and (hh_pos.and hh_le_one)).mono
      fun N ⟨hN_ge, hhN, hh1⟩ ↦ ?_
    have hN3 : 3 ≤ N := le_trans (le_max_left 3 N_log) hN_ge
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hlog_ge : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 3) (Nat.cast_le.mpr hN3)
    have hN_log_prod : 1 ≤ (N : ℝ) * Real.log (N : ℝ) := by
      have hN_gt : (Real.log 3)⁻¹ < (N : ℝ) :=
        lt_of_lt_of_le hN_log (Nat.cast_le.mpr (le_trans (le_max_right 3 N_log) hN_ge))
      have h1 : 1 < (N : ℝ) * Real.log 3 := by
        rw [inv_eq_one_div, div_lt_iff₀ hlog3_pos] at hN_gt
        exact hN_gt
      nlinarith
    have hhd_le : h N ^ d ≤ (N : ℝ) * Real.log (N : ℝ) :=
      (pow_le_one₀ hhN.le hh1).trans hN_log_prod
    have hsq : (1 / (N : ℝ)) ^ 2 ≤ (r N) ^ 2 := by
      dsimp only [r]
      rw [Real.sq_sqrt (by positivity), one_div_pow]
      refine (div_le_div_iff₀ (sq_pos_of_pos hN_pos) (mul_pos hN_pos (pow_pos hhN d))).mpr ?_
      nlinarith
    have hr_nn : 0 ≤ r N := Real.sqrt_nonneg _
    rw [one_mul, abs_of_pos (one_div_pos.mpr hN_pos), abs_of_nonneg hr_nn]
    nlinarith [one_div_nonneg.mpr hN_pos.le]
  have h_invN : IsBigOInProbAtTop P (fun N _ ↦ 1 / (N : ℝ)) r :=
    (isBigOInProbAtTop_of_eventually_le (C := 1) (r := fun N ↦ 1 / (N : ℝ))
      (Filter.Eventually.of_forall fun _ _ ↦ by rw [one_mul])).mono ⟨1, h_invN_le_r⟩
  have h_dom : ∀ᶠ N in Filter.atTop, ∀ ω, |S_div N ω| ≤ 1 * |S_pred N ω + C₀ * (1 / (N : ℝ))| := by
    refine ((Filter.eventually_ge_atTop 2).and (hK_nonneg.and hq_le)).mono
      fun N ⟨hN2, hKn, hql⟩ ω ↦ ?_
    have hN_pos : 0 < N := by omega
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN1_real_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; linarith
    have hS_div_nn : 0 ≤ S_div N ω := by
      dsimp only [S_div]; simp only [hN_pos, ↓reduceDIte]
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i : Fin N ↦
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / (N : ℝ) -
            contKernelMass ν (K N) (X N i ω)|) (Finset.mem_univ ⟨0, hN_pos⟩))
    have hS_pred_nn : 0 ≤ S_pred N ω := by
      dsimp only [S_pred]; simp only [hN_pos, ↓reduceDIte]
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i : Fin N ↦
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / ((N : ℝ) - 1) -
            contKernelMass ν (K N) (X N i ω)|) (Finset.mem_univ ⟨0, hN_pos⟩))
    have h_sup_bound : S_div N ω ≤ S_pred N ω + C₀ * (1 / (N : ℝ)) := by
      dsimp only [S_div]
      simp only [hN_pos, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      let qi : ℝ := empiricalKernelMass (K N) (fun j ↦ X N j ω) i
      let qh : ℝ := contKernelMass ν (K N) (X N i ω)
      have hqh_nn : 0 ≤ qh := integral_nonneg fun y ↦ hKn (X N i ω) y
      have hid : qi / (N : ℝ) - qh =
          (((N : ℝ) - 1) / (N : ℝ)) * (qi / ((N : ℝ) - 1) - qh) - (1 / (N : ℝ)) * qh := by
        field_simp [hN_real_pos.ne', hN1_real_pos.ne']
        ring
      have hratio_le : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_real_pos]; linarith
      have hratio_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg hN1_real_pos.le hN_real_pos.le
      calc |qi / (N : ℝ) - qh|
          = |(((N : ℝ) - 1) / (N : ℝ)) * (qi / ((N : ℝ) - 1) - qh) - (1 / (N : ℝ)) * qh| := by
            rw [hid]
        _ ≤ |(((N : ℝ) - 1) / (N : ℝ)) * (qi / ((N : ℝ) - 1) - qh)| + |(1 / (N : ℝ)) * qh| :=
            abs_sub _ _
        _ = (((N : ℝ) - 1) / (N : ℝ)) * |qi / ((N : ℝ) - 1) - qh| + (1 / (N : ℝ)) * qh := by
            rw [abs_mul, abs_mul, abs_of_nonneg hratio_nn,
              abs_of_nonneg (one_div_nonneg.mpr hN_real_pos.le), abs_of_nonneg hqh_nn]
        _ ≤ 1 * S_pred N ω + (1 / (N : ℝ)) * C₀ := by
            have hi_le : |qi / ((N : ℝ) - 1) - qh| ≤ S_pred N ω := by
              dsimp only [S_pred]; simp only [hN_pos, ↓reduceDIte]
              exact Finset.le_sup' (fun j : Fin N ↦
                |empiricalKernelMass (K N) (fun l ↦ X N l ω) j / ((N : ℝ) - 1) -
                  contKernelMass ν (K N) (X N j ω)|) (Finset.mem_univ i)
            gcongr
            exact hql (X N i ω)
        _ = S_pred N ω + C₀ * (1 / (N : ℝ)) := by ring
    have hrhs_nn : 0 ≤ S_pred N ω + C₀ * (1 / (N : ℝ)) := by positivity
    rw [one_mul, abs_of_nonneg hS_div_nn, abs_of_nonneg hrhs_nn]
    exact h_sup_bound
  exact (hS_pred.add (h_invN.smul C₀)).of_eventually_le_on_event (E := fun _ ↦ Set.univ)
    (by simp only [Set.compl_univ, measureReal_empty, tendsto_const_nhds])
    (h_dom.mono fun N hN ω _ ↦ hN ω)

/-- **Uniform reciprocal replacement rate** (eq. `reciprocal-rate`):
`Δ_{N,h} = sup_i |r_i - (q_h(x_i))⁻¹| = O_P(√(log N / (N h_N^d)))`. -/
theorem isBigOInProbAtTop_reciprocalDiff
    {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {d : ℕ} {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0))
    (hh_rate : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N ^ d / Real.log (N : ℝ)) Filter.atTop Filter.atTop)
    {K : ℕ → M → M → ℝ}
    (hK_meas : ∀ᶠ N in Filter.atTop, Measurable (Function.uncurry (K N)))
    (hK_nonneg : ∀ᶠ N in Filter.atTop, ∀ x y, 0 ≤ K N x y)
    {B : ℝ} (hB : 0 < B)
    (hK_le : ∀ᶠ N in Filter.atTop, ∀ x y, K N x y ≤ B * (h N ^ d)⁻¹)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hc₀C₀ : c₀ ≤ C₀)
    (hq_bounds : ∀ᶠ N in Filter.atTop, ∀ x, c₀ ≤ contKernelMass ν (K N) x ∧
      contKernelMass ν (K N) x ≤ C₀)
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = ν) :
    IsBigOInProbAtTop P
      (fun N ω ↦ reciprocalDiff ν (K N) (fun j ↦ X N j ω))
      (fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))) := by
  have : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX_indep N).isProbabilityMeasure
  let r : ℕ → ℝ := fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))
  let Y : ∀ N, Ω N → ℝ := fun N ω ↦ if hN : 0 < N then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦
      |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / (N : ℝ) -
        contKernelMass ν (K N) (X N i ω)|
    else 0
  have hY : IsBigOInProbAtTop P Y r :=
    isBigOInProbAtTop_sup_empiricalKernelMass_div hh_pos hh_zero hh_rate hK_meas hK_nonneg hB
      hK_le (le_trans hc₀.le hc₀C₀) (hq_bounds.mono fun _ hq x ↦ (hq x).2) hX_indep hX_meas hX_law
  have hr_tendsto : Tendsto r Filter.atTop (𝓝 0) := tendsto_sqrt_log_div_atTop hh_rate
  let E : ∀ N : ℕ, Set (Ω N) := fun N ↦ {ω | |Y N ω| < c₀ / 2}
  have hE : Tendsto (fun N ↦ (P N).real (E N)ᶜ) Filter.atTop (𝓝 0) := by
    have h_eq : (fun N ↦ (P N).real (E N)ᶜ) = (fun N ↦ (P N).real {ω | c₀ / 2 ≤ |Y N ω|}) := by
      ext N; congr 1; ext ω; simp [E]
    rw [h_eq]
    exact hY.tendsto_measureReal_zero hr_tendsto (half_pos hc₀)
  have h_dom : ∀ᶠ N in Filter.atTop, ∀ ω ∈ E N,
      |reciprocalDiff ν (K N) (fun j ↦ X N j ω)| ≤ (2 / c₀ ^ 2) * |Y N ω| := by
    refine ((Filter.eventually_ge_atTop 1).and hq_bounds).mono fun N ⟨hN1, hqN⟩ ω hω ↦ ?_
    have hN_pos : 0 < N := by omega
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hY_nn : 0 ≤ Y N ω := by
      dsimp only [Y]; simp only [hN_pos, ↓reduceDIte]
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i : Fin N ↦
          |empiricalKernelMass (K N) (fun j ↦ X N j ω) i / (N : ℝ) -
            contKernelMass ν (K N) (X N i ω)|) (Finset.mem_univ ⟨0, hN_pos⟩))
    have hY_lt : Y N ω < c₀ / 2 := by
      simpa only [E, mem_ofPred_eq, abs_of_nonneg hY_nn] using hω
    rw [abs_of_nonneg (reciprocalDiff_nonneg _ _ _), reciprocalDiff_of_pos hN_pos]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    let qi : ℝ := empiricalKernelMass (K N) (fun j ↦ X N j ω) i
    let qh : ℝ := contKernelMass ν (K N) (X N i ω)
    have hqh_ge : c₀ ≤ qh := (hqN (X N i ω)).1
    have hqh_pos : 0 < qh := lt_of_lt_of_le hc₀ hqh_ge
    have hi_le_Y : |qi / (N : ℝ) - qh| ≤ Y N ω := by
      dsimp only [Y]; simp only [hN_pos, ↓reduceDIte]
      exact Finset.le_sup' (fun j : Fin N ↦
        |empiricalKernelMass (K N) (fun l ↦ X N l ω) j / (N : ℝ) -
          contKernelMass ν (K N) (X N j ω)|) (Finset.mem_univ i)
    have hi_lt : |qi / (N : ℝ) - qh| < c₀ / 2 := lt_of_le_of_lt hi_le_Y hY_lt
    have hqi_div_ge : c₀ / 2 ≤ qi / (N : ℝ) := by
      linarith [(abs_lt.mp hi_lt).1]
    have hqi_pos : 0 < qi := by
      have : 0 < qi / (N : ℝ) := lt_of_lt_of_le (half_pos hc₀) hqi_div_ge
      exact (div_pos_iff_of_pos_right hN_real_pos).mp this
    rw [empiricalReciprocal_apply, ite_eq_left_iff.mpr fun h ↦ absurd hqi_pos h]
    have hid : (N : ℝ) / qi - qh⁻¹ = (qh - qi / (N : ℝ)) / ((qi / (N : ℝ)) * qh) := by
      field_simp [hN_real_pos.ne', hqi_pos.ne', hqh_pos.ne']
    have hden_pos : 0 < (qi / (N : ℝ)) * qh := mul_pos (div_pos hqi_pos hN_real_pos) hqh_pos
    have hden_ge : c₀ ^ 2 / 2 ≤ (qi / (N : ℝ)) * qh := by
      have := mul_le_mul hqi_div_ge hqh_ge hc₀.le (div_nonneg hqi_pos.le hN_real_pos.le)
      linarith [show (c₀ / 2) * c₀ = c₀ ^ 2 / 2 by ring]
    rw [hid, abs_div, abs_of_pos hden_pos, abs_sub_comm]
    calc |qi / (N : ℝ) - qh| / ((qi / (N : ℝ)) * qh)
        ≤ Y N ω / (c₀ ^ 2 / 2) := by
          gcongr
      _ = (2 / c₀ ^ 2) * |Y N ω| := by
          rw [abs_of_nonneg hY_nn]
          field_simp [hc₀.ne']
  exact hY.of_eventually_le_on_event hE h_dom

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Density-normalized continuum-denominator pairwise comparison functional `Ĩ_{N,h}` on a finite
point cloud `x : Fin N → M`. -/
noncomputable def tildeInner {M : Type*} [MeasurableSpace M] {N : ℕ} (ν : Measure M)
    (normConst : ℝ) (K a b : M → M → ℝ) (x : Fin N → M) : ℝ :=
  (normConst / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    (K (x i) (x j) / (contKernelMass ν K (x i) * contKernelMass ν K (x j))) *
      (a (x i) (x j) * b (x i) (x j))

/-- Definitional equation for `tildeInner`. -/
theorem tildeInner_def {M : Type*} [MeasurableSpace M] {N : ℕ} (ν : Measure M)
    (normConst : ℝ) (K a b : M → M → ℝ) (x : Fin N → M) :
    tildeInner ν normConst K a b x =
      (normConst / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (K (x i) (x j) / (contKernelMass ν K (x i) * contKernelMass ν K (x j))) *
          (a (x i) (x j) * b (x i) (x j)) := by rfl

/-- **Reciprocal replacement bound** (Step 1 of Proposition A.7,
eq. `reciprocal-replacement-error`): replacing empirical denominators `q_i q_j` in
`discreteCochainInner` by `N^2 q_h(x_i) q_h(x_j)` incurs an error of order
`O_P(√(log N / (N h_N^d)))`. -/
theorem isBigOInProbAtTop_discreteInner_sub_tilde
    {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {d : ℕ} {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0))
    (hh_rate : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N ^ d / Real.log (N : ℝ)) Filter.atTop Filter.atTop)
    {K : ℕ → M → M → ℝ}
    (hK_meas : ∀ᶠ N in Filter.atTop, Measurable (Function.uncurry (K N)))
    (hK_symm : ∀ᶠ N in Filter.atTop, ∀ x y, K N y x = K N x y)
    (hK_nonneg : ∀ᶠ N in Filter.atTop, ∀ x y, 0 ≤ K N x y)
    {B : ℝ} (hB : 0 < B)
    (hK_le : ∀ᶠ N in Filter.atTop, ∀ x y, K N x y ≤ B * (h N ^ d)⁻¹)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hc₀C₀ : c₀ ≤ C₀)
    (hq_bounds : ∀ᶠ N in Filter.atTop, ∀ x, c₀ ≤ contKernelMass ν (K N) x ∧
      contKernelMass ν (K N) x ≤ C₀)
    {a b : M → M → ℝ}
    (ha_anti : ∀ x y, a y x = -a x y) (hb_anti : ∀ x y, b y x = -b x y)
    {C_ab : ℝ} (hC_ab : 0 ≤ C_ab)
    (hab_le : ∀ᶠ N in Filter.atTop, ∀ x y, 0 < K N x y →
      |a x y| ≤ C_ab * h N ∧ |b x y| ≤ C_ab * h N)
    {normConst : ℕ → ℝ} {C_norm : ℝ} (hC_norm : 0 ≤ C_norm)
    (hnorm_le : ∀ᶠ N in Filter.atTop, |normConst N| ≤ C_norm / (h N) ^ 2)
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = ν)
    {G : ∀ N, Ω N → SimpleGraph (Fin N)}
    {E₁ : ∀ N, Ω N → Finset (Fin N × Fin N)}
    (hE : ∀ᶠ N in Filter.atTop, ∀ ω, IsEdgeOrientation (G N ω) (E₁ N ω))
    (hcov : ∀ᶠ N in Filter.atTop, ∀ ω,
      CoversKernelSupport (K N) (fun j ↦ X N j ω) (G N ω)) :
    IsBigOInProbAtTop P
      (fun N ω ↦
        discreteCochainInner (normConst N) (K N) (fun j ↦ X N j ω) (E₁ N ω)
            (fun e ↦ a (X N e.1 ω) (X N e.2 ω)) (fun e ↦ b (X N e.1 ω) (X N e.2 ω)) -
          tildeInner ν (normConst N) (K N) a b (fun j ↦ X N j ω))
      (fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))) := by
  have : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX_indep N).isProbabilityMeasure
  let r : ℕ → ℝ := fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))
  let Δ : ∀ N, Ω N → ℝ := fun N ω ↦ reciprocalDiff ν (K N) (fun j ↦ X N j ω)
  have hΔ : IsBigOInProbAtTop P Δ r :=
    isBigOInProbAtTop_reciprocalDiff hh_pos hh_zero hh_rate hK_meas hK_nonneg hB hK_le
      hc₀ hc₀C₀ hq_bounds hX_indep hX_meas hX_law
  have hr_tendsto : Tendsto r Filter.atTop (𝓝 0) := tendsto_sqrt_log_div_atTop hh_rate
  let W : ∀ N, Ω N → ℝ := fun N ω ↦
    ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, K N (X N i ω) (X N j ω)
  have hW_int : ∀ᶠ N in Filter.atTop, Integrable (fun ω ↦ |W N ω|) (P N) := by
    refine ((Filter.eventually_ge_atTop 2).and
      (hh_pos.and (hK_meas.and (hK_nonneg.and hK_le)))).mono fun N ⟨_, hhN, hKm, hKn, hKl⟩ ↦ ?_
    have hK_ij : ∀ i j : Fin N, Integrable (fun ω ↦ K N (X N i ω) (X N j ω)) (P N) := fun i j ↦
      (integrable_const (B * (h N ^ d)⁻¹)).mono'
        ((hKm.comp ((hX_meas N i).prodMk (hX_meas N j))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hKn _ _)]
          exact hKl _ _)
    have hW_eq : (fun ω ↦ |W N ω|) = W N := funext fun ω ↦
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hKn _ _))
    rw [hW_eq]
    exact (integrable_finset_sum_aux _ fun i _ ↦
      integrable_finset_sum_aux _ fun j _ ↦ hK_ij i j).const_mul _
  have hW_moment : ∀ᶠ N in Filter.atTop, ∫ ω, |W N ω| ∂(P N) ≤ C₀ * |(1 : ℝ)| := by
    refine ((Filter.eventually_ge_atTop 2).and
      (hh_pos.and (hK_meas.and (hK_nonneg.and (hK_le.and hq_bounds))))).mono fun N hN ↦ ?_
    rcases hN with ⟨hN2, hhN, hKm, hKn, hKl, hqN⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW_eq : (fun ω ↦ |W N ω|) = W N := funext fun ω ↦
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hKn _ _))
    let Φ : Ω N → (Fin N → M) := fun ω l ↦ X N l ω
    have hΦ_meas : Measurable Φ := Measurable.of_eval (hX_meas N)
    have hΦ_law : (P N).map Φ = Measure.pi fun _ : Fin N ↦ ν := by
      rw [(hX_indep N).map_fun_eq_pi_map fun l ↦ (hX_meas N l).aemeasurable]
      congr 1; exact funext fun l ↦ hX_law N l
    have hK_prod_int : Integrable (Function.uncurry (K N)) (ν.prod ν) :=
      (integrable_const (B * (h N ^ d)⁻¹)).mono' hKm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (hKn p.1 p.2)]
          exact hKl p.1 p.2)
    have h_pair_exp : ∀ (i : Fin N) {j : Fin N}, j ∈ Finset.univ.erase i →
        ∫ ω, K N (X N i ω) (X N j ω) ∂(P N) ≤ C₀ := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin N ↦ ν) hij
      have h_eq1 : ∫ ω, K N (X N i ω) (X N j ω) ∂(P N) =
          ∫ w : Fin N → M, Function.uncurry (K N) (w i, w j) ∂(Measure.pi fun _ : Fin N ↦ ν) := by
        rw [← hΦ_law]
        exact (integral_map hΦ_meas.aemeasurable
          (hKm.comp ((measurable_pi_apply i).prodMk
            (measurable_pi_apply j))).aestronglyMeasurable).symm
      have h_eq2 : ∫ w : Fin N → M, Function.uncurry (K N) (w i, w j)
            ∂(Measure.pi fun _ : Fin N ↦ ν) =
          ∫ p : M × M, Function.uncurry (K N) p ∂(ν.prod ν) := by
        change ∫ w : Fin N → M, Function.uncurry (K N) (w i, w j)
          ∂(Measure.pi fun _ : Fin N ↦ ν) = _
        rw [← integral_map hmp.measurable.aemeasurable hKm.aestronglyMeasurable, hmp.map_eq]
      rw [h_eq1, h_eq2, MeasureTheory.integral_prod _ hK_prod_int]
      exact (integral_mono hK_prod_int.integral_prod_left (integrable_const C₀)
        fun x ↦ (hqN x).2).trans_eq (by simp)
    have hK_ij : ∀ i j : Fin N, Integrable (fun ω ↦ K N (X N i ω) (X N j ω)) (P N) := fun i j ↦
      (integrable_const (B * (h N ^ d)⁻¹)).mono'
        ((hKm.comp ((hX_meas N i).prodMk (hX_meas N j))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hKn _ _)]
          exact hKl _ _)
    rw [hW_eq]
    dsimp only [W]
    rw [integral_const_mul,
      integral_finset_sum_aux _ fun i _ ↦ integrable_finset_sum_aux _ fun j _ ↦ hK_ij i j]
    simp_rw [integral_finset_sum_aux _ fun j _ ↦ hK_ij _ j]
    have h_inner : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        (∑ j ∈ Finset.univ.erase i, ∫ ω, K N (X N i ω) (X N j ω) ∂(P N)) ≤
          ((N : ℝ) - 1) * C₀ := by
      intro i _
      refine (Finset.sum_le_sum fun j hj ↦ h_pair_exp i hj).trans_eq ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have h_outer :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∫ ω, K N (X N i ω) (X N j ω) ∂(P N)) ≤
          (N : ℝ) * (((N : ℝ) - 1) * C₀) :=
      (Finset.sum_le_sum h_inner).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have h_ratio : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (((N : ℝ) - 1) * C₀)) ≤ C₀ := by
      have h1 : ((N : ℝ) * ((N : ℝ) - 1)) / (N : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hN_pos)]
        nlinarith
      calc ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (((N : ℝ) - 1) * C₀))
          = (((N : ℝ) * ((N : ℝ) - 1)) / (N : ℝ) ^ 2) * C₀ := by ring
        _ ≤ 1 * C₀ := mul_le_mul_of_nonneg_right h1 (le_trans hc₀.le hc₀C₀)
        _ = C₀ := one_mul _
    calc ((N : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∫ ω, K N (X N i ω) (X N j ω) ∂(P N)
        ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (((N : ℝ) - 1) * C₀)) := by gcongr
      _ ≤ C₀ := h_ratio
      _ = C₀ * |(1 : ℝ)| := by simp
  have hW : IsBigOInProbAtTop P W (fun _ ↦ (1 : ℝ)) :=
    isBigOInProbAtTop_of_first_moment hW_int hW_moment
  let E_Δ : ∀ N : ℕ, Set (Ω N) := fun N ↦ {ω | |Δ N ω| < 1}
  have hE_Δ : Tendsto (fun N ↦ (P N).real (E_Δ N)ᶜ) Filter.atTop (𝓝 0) := by
    have h_eq : (fun N ↦ (P N).real (E_Δ N)ᶜ) = (fun N ↦ (P N).real {ω | 1 ≤ |Δ N ω|}) := by
      ext N; congr 1; ext ω; simp [E_Δ]
    rw [h_eq]
    exact hΔ.tendsto_measureReal_zero hr_tendsto zero_lt_one
  let C_tot : ℝ := C_norm * C_ab ^ 2 * (2 * c₀⁻¹ + 1)
  have h_dom : ∀ᶠ N in Filter.atTop, ∀ ω ∈ E_Δ N,
      |discreteCochainInner (normConst N) (K N) (fun j ↦ X N j ω) (E₁ N ω)
          (fun e ↦ a (X N e.1 ω) (X N e.2 ω)) (fun e ↦ b (X N e.1 ω) (X N e.2 ω)) -
        tildeInner ν (normConst N) (K N) a b (fun j ↦ X N j ω)| ≤
      C_tot * |Δ N ω * W N ω| := by
    refine ((Filter.eventually_ge_atTop 2).and
      (hh_pos.and (hK_symm.and (hK_nonneg.and (hq_bounds.and
        (hab_le.and (hnorm_le.and (hE.and hcov)))))))).mono fun N hN ω hω ↦ ?_
    rcases hN with ⟨hN2, hhN, hKs, hKn, hqN, habN, hnormN, hEN, hcovN⟩
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let x : Fin N → M := fun j ↦ X N j ω
    have hΔ_nn : 0 ≤ Δ N ω := reciprocalDiff_nonneg _ _ _
    have hΔ_lt : Δ N ω < 1 := by
      simpa only [E_Δ, mem_ofPred_eq, abs_of_nonneg hΔ_nn] using hω
    have h_disc_eq := discreteCochainInner_eq_offDiag (normConst N) (hEN ω) (hcovN ω)
      hKs ha_anti hb_anti
    have h_diff_eq :
        discreteCochainInner (normConst N) (K N) x (E₁ N ω)
            (fun e ↦ a (x e.1) (x e.2)) (fun e ↦ b (x e.1) (x e.2)) -
          tildeInner ν (normConst N) (K N) a b x =
        (normConst N / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          K N (x i) (x j) *
            (empiricalReciprocal (K N) x i * empiricalReciprocal (K N) x j -
              (contKernelMass ν (K N) (x i))⁻¹ * (contKernelMass ν (K N) (x j))⁻¹) *
            (a (x i) (x j) * b (x i) (x j)) := by
      rw [h_disc_eq, tildeInner_def, div_eq_mul_inv, mul_assoc (normConst N)]
      have h_lhs_fac :
          normConst N * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (if 0 < K N (x i) (x j) then
              K N (x i) (x j) / (empiricalKernelMass (K N) x i * empiricalKernelMass (K N) x j)
            else 0) * (a (x i) (x j) * b (x i) (x j)) =
          normConst N * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            K N (x i) (x j) * (empiricalReciprocal (K N) x i * empiricalReciprocal (K N) x j) *
              (a (x i) (x j) * b (x i) (x j))) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [kernel_div_empiricalKernelMass_eq_mul_empiricalReciprocal hN1 hKs hKn x hij]
        ring
      rw [h_lhs_fac, mul_assoc (normConst N) (((N : ℝ) ^ 2)⁻¹),
        ← mul_sub (normConst N), ← mul_sub (((N : ℝ) ^ 2)⁻¹)]
      congr 1
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h_term_le : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        |K N (x i) (x j) *
          (empiricalReciprocal (K N) x i * empiricalReciprocal (K N) x j -
            (contKernelMass ν (K N) (x i))⁻¹ * (contKernelMass ν (K N) (x j))⁻¹) *
          (a (x i) (x j) * b (x i) (x j))| ≤
        (C_ab ^ 2 * (h N) ^ 2 * (2 * c₀⁻¹ + 1) * Δ N ω) * K N (x i) (x j) := by
      intro i j _
      let ri : ℝ := empiricalReciprocal (K N) x i
      let rj : ℝ := empiricalReciprocal (K N) x j
      let si : ℝ := (contKernelMass ν (K N) (x i))⁻¹
      let sj : ℝ := (contKernelMass ν (K N) (x j))⁻¹
      have hsi_nn : 0 ≤ si := inv_nonneg.mpr (le_trans hc₀.le (hqN (x i)).1)
      have hsj_nn : 0 ≤ sj := inv_nonneg.mpr (le_trans hc₀.le (hqN (x j)).1)
      have hsi_le : si ≤ c₀⁻¹ := inv_anti₀ hc₀ (hqN (x i)).1
      have hsj_le : sj ≤ c₀⁻¹ := inv_anti₀ hc₀ (hqN (x j)).1
      have hri_diff : |ri - si| ≤ Δ N ω := abs_empiricalReciprocal_sub_le_reciprocalDiff _ _ _ i
      have hrj_diff : |rj - sj| ≤ Δ N ω := abs_empiricalReciprocal_sub_le_reciprocalDiff _ _ _ j
      have hrj_abs : |rj| ≤ c₀⁻¹ + 1 := by
        have htri : |rj| ≤ |rj - sj| + |sj| := by
          simpa [sub_add_cancel] using abs_add_le (rj - sj) sj
        rw [abs_of_nonneg hsj_nn] at htri
        linarith
      have hprod_diff : |ri * rj - si * sj| ≤ (2 * c₀⁻¹ + 1) * Δ N ω := by
        have hid : ri * rj - si * sj = (ri - si) * rj + si * (rj - sj) := by ring
        rw [hid]
        calc |(ri - si) * rj + si * (rj - sj)|
            ≤ |(ri - si) * rj| + |si * (rj - sj)| := abs_add_le _ _
          _ = |ri - si| * |rj| + |si| * |rj - sj| := by rw [abs_mul, abs_mul]
          _ ≤ Δ N ω * (c₀⁻¹ + 1) + c₀⁻¹ * Δ N ω := by
              rw [abs_of_nonneg hsi_nn]
              gcongr
          _ = (2 * c₀⁻¹ + 1) * Δ N ω := by ring
      have hKab : K N (x i) (x j) * |a (x i) (x j) * b (x i) (x j)| ≤
          K N (x i) (x j) * (C_ab ^ 2 * (h N) ^ 2) := by
        by_cases hpos : 0 < K N (x i) (x j)
        · obtain ⟨ha_b, hb_b⟩ := habN (x i) (x j) hpos
          refine mul_le_mul_of_nonneg_left ?_ hpos.le
          rw [abs_mul]
          calc |a (x i) (x j)| * |b (x i) (x j)|
              ≤ (C_ab * h N) * (C_ab * h N) :=
                mul_le_mul ha_b hb_b (abs_nonneg _) (mul_nonneg hC_ab hhN.le)
            _ = C_ab ^ 2 * (h N) ^ 2 := by ring
        · have hzero : K N (x i) (x j) = 0 :=
            le_antisymm (not_lt.mp hpos) (hKn (x i) (x j))
          simp [hzero]
      rw [abs_mul, abs_mul, abs_of_nonneg (hKn (x i) (x j))]
      calc K N (x i) (x j) * |ri * rj - si * sj| * |a (x i) (x j) * b (x i) (x j)|
          = |ri * rj - si * sj| * (K N (x i) (x j) * |a (x i) (x j) * b (x i) (x j)|) := by ring
        _ ≤ ((2 * c₀⁻¹ + 1) * Δ N ω) * (K N (x i) (x j) * (C_ab ^ 2 * (h N) ^ 2)) :=
            mul_le_mul hprod_diff hKab
              (mul_nonneg (hKn (x i) (x j)) (abs_nonneg _)) (by positivity)
        _ = (C_ab ^ 2 * (h N) ^ 2 * (2 * c₀⁻¹ + 1) * Δ N ω) * K N (x i) (x j) := by ring
    have h_sum_le :
        |∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          K N (x i) (x j) *
            (empiricalReciprocal (K N) x i * empiricalReciprocal (K N) x j -
              (contKernelMass ν (K N) (x i))⁻¹ * (contKernelMass ν (K N) (x j))⁻¹) *
            (a (x i) (x j) * b (x i) (x j))| ≤
        (C_ab ^ 2 * (h N) ^ 2 * (2 * c₀⁻¹ + 1) * Δ N ω) *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, K N (x i) (x j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ h_term_le i j hj
    have hW_nn : 0 ≤ W N ω := mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hKn (x i) (x j))
    rw [h_diff_eq, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hN_pos)]
    calc (|normConst N| / (N : ℝ) ^ 2) *
          |∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            K N (x i) (x j) *
              (empiricalReciprocal (K N) x i * empiricalReciprocal (K N) x j -
                (contKernelMass ν (K N) (x i))⁻¹ * (contKernelMass ν (K N) (x j))⁻¹) *
              (a (x i) (x j) * b (x i) (x j))|
        ≤ ((C_norm / (h N) ^ 2) / (N : ℝ) ^ 2) *
          ((C_ab ^ 2 * (h N) ^ 2 * (2 * c₀⁻¹ + 1) * Δ N ω) *
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, K N (x i) (x j)) := by
          gcongr
      _ = C_tot * (Δ N ω * W N ω) := by
          dsimp only [C_tot, W, x]
          field_simp [hhN.ne', hN_pos.ne']
      _ = C_tot * |Δ N ω * W N ω| := by
          rw [abs_of_nonneg (mul_nonneg hΔ_nn hW_nn)]
  have h_prod : IsBigOInProbAtTop P (fun N ω ↦ Δ N ω * W N ω) r := by
    simpa only [mul_one] using hΔ.mul hW
  exact h_prod.of_eventually_le_on_event hE_Δ h_dom

end ConditionalBernstein

end Papers.arxiv_2607_08230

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

public import PaperLib.Statistics.Asymptotic.UStatistic
public import Papers.arxiv_2607_08230.ConditionalBernstein

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Order-2 U-Statistic Hoeffding Decomposition and General Sampling Error

This module formalizes Step 2 and the combined sampling error bound of Proposition A.7 in
*Selecting Interpretable Circular Coordinates from Data*:

1. **Density-corrected U-statistic setup**: `uKernel`, `contFunctional`, `uStat`, symmetry of the
   order-2 kernel (`isSymmetricKernel_uKernel`), identification of `uStat` with
   `ProbabilityTheory.orderedUStatistic` (`uStat_eq_orderedUStatistic`), and the exact prefactor
   relation `tildeInner = ((N - 1) / N) * uStat` (`tildeInner_eq_mul_uStat`).
2. **Kernel moment bounds**: uniform `L^∞`, `L^2`, and first-projection moment bounds
   (`uKernel_bounds`).
3. **Hoeffding decomposition and general sampling error**: `O_P(√(1 / (N h_N^d)))` bounds for
   `uStat - contFunctional` and `tildeInner - contFunctional` via
   `ProbabilityTheory.variance_uStatHajekProj_pi` and
   `ProbabilityTheory.integral_sub_uStatHajekProj_sq_le` + Chebyshev, combined with
   `isBigOInProbAtTop_discreteInner_sub_tilde` to yield
   `⟨c_a, c_b⟩_M - contFunctional = O_P(√(log N / (N h_N^d)))`
   (`isBigOInProbAtTop_samplingError_general`).

All declarations live under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2607_08230

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ## Part 4: Order-2 U-Statistic Hoeffding Decomposition and General Sampling Error -/

section UStatisticSamplingError

/-- Density-corrected pairwise U-statistic kernel
`Φ_h(x, y) = normConst * (K(x, y) / (q_h(x) q_h(y))) * (a(x, y) b(x, y))`. -/
noncomputable def uKernel {M : Type*} [MeasurableSpace M] (ν : Measure M) (normConst : ℝ)
    (K a b : M → M → ℝ) (x y : M) : ℝ :=
  normConst * (K x y / (contKernelMass ν K x * contKernelMass ν K y)) * (a x y * b x y)

/-- Definitional equation for `uKernel`. -/
theorem uKernel_def {M : Type*} [MeasurableSpace M] (ν : Measure M) (normConst : ℝ)
    (K a b : M → M → ℝ) :
    uKernel ν normConst K a b = fun x y ↦
      normConst * (K x y / (contKernelMass ν K x * contKernelMass ν K y)) * (a x y * b x y) :=
  by rfl

/-- Pointwise evaluation of `uKernel`. -/
@[simp]
theorem uKernel_apply {M : Type*} [MeasurableSpace M] (ν : Measure M) (normConst : ℝ)
    (K a b : M → M → ℝ) (x y : M) :
    uKernel ν normConst K a b x y =
      normConst * (K x y / (contKernelMass ν K x * contKernelMass ν K y)) * (a x y * b x y) :=
  by rfl

/-- Symmetry of `uKernel` in `(x, y)` whenever `K` is symmetric and `a, b` are antisymmetric. -/
theorem uKernel_symm {M : Type*} [MeasurableSpace M] (ν : Measure M) (normConst : ℝ)
    {K a b : M → M → ℝ} (hK_symm : ∀ x y, K y x = K x y)
    (ha_anti : ∀ x y, a y x = -a x y) (hb_anti : ∀ x y, b y x = -b x y) (x y : M) :
    uKernel ν normConst K a b y x = uKernel ν normConst K a b x y := by
  simp only [uKernel_apply]
  rw [hK_symm x y, ha_anti x y, hb_anti x y, neg_mul_neg,
    mul_comm (contKernelMass ν K y) (contKernelMass ν K x)]

/-- `fun v : Fin 2 → M ↦ uKernel ν normConst K a b (v 0) (v 1)` is a symmetric order-2 kernel in
the sense of `ProbabilityTheory.IsSymmetricKernel`. -/
theorem isSymmetricKernel_uKernel {M : Type*} [MeasurableSpace M] (ν : Measure M) (normConst : ℝ)
    {K a b : M → M → ℝ} (hK_symm : ∀ x y, K y x = K x y)
    (ha_anti : ∀ x y, a y x = -a x y) (hb_anti : ∀ x y, b y x = -b x y) :
    ProbabilityTheory.IsSymmetricKernel
      (fun v : Fin 2 → M ↦ uKernel ν normConst K a b (v 0) (v 1)) := by
  rw [ProbabilityTheory.isSymmetricKernel_iff]
  intro σ v
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 2, σ 0 = i0 := ⟨σ 0, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin 2, σ 1 = i1 := ⟨σ 1, rfl⟩
  fin_cases i0 <;> fin_cases i1
  · exact absurd (hi0.trans hi1.symm) hne
  · simp [hi0, hi1]
  · simp only [Function.comp_apply, hi0, hi1]
    exact uKernel_symm ν normConst hK_symm ha_anti hb_anti (v 0) (v 1)
  · exact absurd (hi0.trans hi1.symm) hne

/-- Continuum comparison functional `I_h = ∫ x, ∫ y, Φ_h(x, y) ∂ν ∂ν`. -/
noncomputable def contFunctional {M : Type*} [MeasurableSpace M] (ν : Measure M) (normConst : ℝ)
    (K a b : M → M → ℝ) : ℝ :=
  ∫ x, ∫ y, uKernel ν normConst K a b x y ∂ν ∂ν

/-- Definitional equation for `contFunctional`. -/
theorem contFunctional_def {M : Type*} [MeasurableSpace M] (ν : Measure M) (normConst : ℝ)
    (K a b : M → M → ℝ) :
    contFunctional ν normConst K a b = ∫ x, ∫ y, uKernel ν normConst K a b x y ∂ν ∂ν := by rfl

/-- Under `ν^{\otimes 2}`, `ProbabilityTheory.uStatMean` of the order-2 kernel `(v 0, v 1) ↦ Φ_h`
equals `contFunctional`. -/
theorem uStatMean_uKernel_eq_contFunctional {M : Type*} [MeasurableSpace M]
    (ν : Measure M) [IsProbabilityMeasure ν] (normConst : ℝ) (K a b : M → M → ℝ)
    (hint : Integrable (Function.uncurry (uKernel ν normConst K a b)) (ν.prod ν)) :
    ProbabilityTheory.uStatMean ν
        (fun v : Fin 2 → M ↦ uKernel ν normConst K a b (v 0) (v 1)) =
      contFunctional ν normConst K a b := by
  rw [ProbabilityTheory.uStatMean_def, contFunctional_def]
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ ν) (by decide : (0 : Fin 2) ≠ 1)
  change ∫ v : Fin 2 → M, Function.uncurry (uKernel ν normConst K a b) (v 0, v 1)
      ∂(Measure.pi fun _ : Fin 2 ↦ ν) = _
  have h_eq := (integral_map (μ := Measure.pi fun _ : Fin 2 ↦ ν)
    hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)).symm
  rw [h_eq, hmp.map_eq, MeasureTheory.integral_prod _ hint]
  rfl

/-- Empirical order-2 U-statistic
`U_{N,h}(x) = (N (N - 1))⁻¹ * ∑ i, ∑ j ≠ i, Φ_h(x_i, x_j)`. -/
noncomputable def uStat {M : Type*} [MeasurableSpace M] {N : ℕ} (ν : Measure M) (normConst : ℝ)
    (K a b : M → M → ℝ) (x : Fin N → M) : ℝ :=
  ((N : ℝ) * ((N : ℝ) - 1))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    uKernel ν normConst K a b (x i) (x j)

/-- Definitional equation for `uStat`. -/
theorem uStat_def {M : Type*} [MeasurableSpace M] {N : ℕ} (ν : Measure M) (normConst : ℝ)
    (K a b : M → M → ℝ) (x : Fin N → M) :
    uStat ν normConst K a b x =
      ((N : ℝ) * ((N : ℝ) - 1))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        uKernel ν normConst K a b (x i) (x j) := by rfl

/-- Exact identification of `uStat` with `ProbabilityTheory.orderedUStatistic` for all `N : ℕ`. -/
theorem uStat_eq_orderedUStatistic {M : Type*} [MeasurableSpace M] {N : ℕ} (ν : Measure M)
    (normConst : ℝ) (K a b : M → M → ℝ) (x : Fin N → M) :
    uStat ν normConst K a b x =
      ProbabilityTheory.orderedUStatistic
        (fun v : Fin 2 → M ↦ uKernel ν normConst K a b (v 0) (v 1)) x := by
  rw [uStat_def, ProbabilityTheory.orderedUStatistic_def, smul_eq_mul]
  have hcard_nat : Fintype.card (Fin 2 ↪ Fin N) = N * (N - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    cases N with
    | zero => simp
    | succ m => simp [Nat.descFactorial_succ, mul_comm]
  have hcard_real : (Fintype.card (Fin 2 ↪ Fin N) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [hcard_nat]
    cases N with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  rw [hcard_real]
  congr 1
  let S_ne : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2)
  have h_sum_ne : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, uKernel ν normConst K a b (x i) (x j) =
      ∑ p ∈ S_ne, uKernel ν normConst K a b (x p.1) (x p.2) := by
    dsimp only [S_ne]
    rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [ne_comm]
  rw [h_sum_ne]
  symm
  refine Finset.sum_bij (fun (e : Fin 2 ↪ Fin N) _ ↦ (e 0, e 1))
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.ne (by decide)⟩)
    (fun e₁ _ e₂ _ h ↦ ?_)
    (fun p hp ↦ ?_)
    (fun _ _ ↦ rfl)
  · obtain ⟨h0, h1⟩ := Prod.mk.inj h
    refine Function.Embedding.ext fun k ↦ ?_
    fin_cases k
    · exact h0
    · exact h1
  · obtain ⟨_, hp_ne⟩ := Finset.mem_filter.mp hp
    refine ⟨⟨![p.1, p.2], fun i j hij ↦ ?_⟩, Finset.mem_univ _, rfl⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hp_ne
    · exact absurd hij hp_ne.symm
    · rfl

/-- Exact algebraic relation `Ĩ_{N,h} = ((N - 1) / N) * U_{N,h}` for all `N ≥ 2`
(eq. `Itilde-vs-U`). -/
theorem tildeInner_eq_mul_uStat {M : Type*} [MeasurableSpace M] {N : ℕ} (hN2 : 2 ≤ N)
    (ν : Measure M) (normConst : ℝ) (K a b : M → M → ℝ) (x : Fin N → M) :
    tildeInner ν normConst K a b x = (((N : ℝ) - 1) / (N : ℝ)) * uStat ν normConst K a b x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; linarith
  rw [tildeInner_def, uStat_def]
  have h_sum_eq :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, uKernel ν normConst K a b (x i) (x j)) =
        normConst * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (K (x i) (x j) / (contKernelMass ν K (x i) * contKernelMass ν K (x j))) *
            (a (x i) (x j) * b (x i) (x j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [uKernel_apply, mul_assoc]
  rw [h_sum_eq]
  have h_pref : normConst / (N : ℝ) ^ 2 =
      (((N : ℝ) - 1) / (N : ℝ)) * (((N : ℝ) * ((N : ℝ) - 1))⁻¹ * normConst) := by
    field_simp [hN_pos.ne', hN1_pos.ne']
  rw [h_pref]
  ring

/-- Uniform `L^∞`, `L^2`, and first-projection moment bounds for the density-corrected kernel
`uKernel` (eqs. `phi-moments` and `g_h` bound). -/
theorem uKernel_bounds
    {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {K a b : M → M → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (ha_meas : Measurable (Function.uncurry a))
    (hb_meas : Measurable (Function.uncurry b))
    (hK_nonneg : ∀ x y, 0 ≤ K x y)
    {B h_pow h_val : ℝ} (hB : 0 < B) (hh_pow : 0 < h_pow) (hh_val : 0 < h_val)
    (hK_le : ∀ x y, K x y ≤ B * h_pow⁻¹)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hc₀C₀ : c₀ ≤ C₀)
    (hq_bounds : ∀ x, c₀ ≤ contKernelMass ν K x ∧ contKernelMass ν K x ≤ C₀)
    {C_ab : ℝ} (hC_ab : 0 ≤ C_ab)
    (hab_le : ∀ x y, 0 < K x y → |a x y| ≤ C_ab * h_val ∧ |b x y| ≤ C_ab * h_val)
    {normConst C_norm : ℝ} (hC_norm : 0 ≤ C_norm)
    (hnorm_le : |normConst| ≤ C_norm / h_val ^ 2) :
    let C_pair : ℝ := C_norm * C_ab ^ 2 / c₀ ^ 2
    Measurable (Function.uncurry (uKernel ν normConst K a b)) ∧
    (∀ x y, |uKernel ν normConst K a b x y| ≤ C_pair * K x y) ∧
    (∀ x y, |uKernel ν normConst K a b x y| ≤ (C_pair * B) * h_pow⁻¹) ∧
    (∫ p : M × M, (uKernel ν normConst K a b p.1 p.2) ^ 2 ∂(ν.prod ν) ≤
      (C_pair ^ 2 * B * C₀) * h_pow⁻¹) ∧
    (∀ x, |∫ y, uKernel ν normConst K a b x y ∂ν| ≤ C_pair * C₀) ∧
    |contFunctional ν normConst K a b| ≤ C_pair * C₀ := by
  intro C_pair
  have hK_slice : ∀ x : M, Measurable (fun y : M ↦ K x y) := fun x ↦
    hK_meas.comp (measurable_const.prodMk measurable_id)
  have hq_meas : Measurable (contKernelMass ν K) := by
    have heq : contKernelMass ν K =
        fun x ↦ (∫⁻ y, ENNReal.ofReal (Function.uncurry K (x, y)) ∂ν).toReal := by
      ext x
      rw [contKernelMass_apply,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y ↦ hK_nonneg x y)
          (hK_slice x).aestronglyMeasurable]
      rfl
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp hK_meas).lintegral_prod_right'.ennreal_toReal
  have hu_meas : Measurable (Function.uncurry (uKernel ν normConst K a b)) := by
    have hfun : Function.uncurry (uKernel ν normConst K a b) = fun p : M × M ↦
        normConst * (Function.uncurry K p /
          (contKernelMass ν K p.1 * contKernelMass ν K p.2)) *
          (Function.uncurry a p * Function.uncurry b p) := rfl
    rw [hfun]
    exact (measurable_const.mul (hK_meas.div
      ((hq_meas.comp measurable_fst).mul (hq_meas.comp measurable_snd)))).mul
      (ha_meas.mul hb_meas)
  have h_ptwise : ∀ x y, |uKernel ν normConst K a b x y| ≤ C_pair * K x y := fun x y ↦ by
    by_cases hpos : 0 < K x y
    · obtain ⟨ha_b, hb_b⟩ := hab_le x y hpos
      have hqx : c₀ ≤ contKernelMass ν K x := (hq_bounds x).1
      have hqy : c₀ ≤ contKernelMass ν K y := (hq_bounds y).1
      have hqx_pos : 0 < contKernelMass ν K x := lt_of_lt_of_le hc₀ hqx
      have hqy_pos : 0 < contKernelMass ν K y := lt_of_lt_of_le hc₀ hqy
      have hden_ge : c₀ ^ 2 ≤ contKernelMass ν K x * contKernelMass ν K y := by
        have := mul_le_mul hqx hqy hc₀.le hqx_pos.le
        linarith [show c₀ * c₀ = c₀ ^ 2 by ring]
      rw [uKernel_apply, abs_mul, abs_mul, abs_div, abs_of_pos hpos,
        abs_of_pos (mul_pos hqx_pos hqy_pos), abs_mul]
      have h1 : K x y / (contKernelMass ν K x * contKernelMass ν K y) ≤ K x y / c₀ ^ 2 := by
        gcongr
      have h2 : |a x y| * |b x y| ≤ C_ab ^ 2 * h_val ^ 2 := by
        calc |a x y| * |b x y|
            ≤ (C_ab * h_val) * (C_ab * h_val) :=
              mul_le_mul ha_b hb_b (abs_nonneg _) (mul_nonneg hC_ab hh_val.le)
          _ = C_ab ^ 2 * h_val ^ 2 := by ring
      calc |normConst| * (K x y / (contKernelMass ν K x * contKernelMass ν K y)) *
            (|a x y| * |b x y|)
          ≤ (C_norm / h_val ^ 2) * (K x y / c₀ ^ 2) * (C_ab ^ 2 * h_val ^ 2) := by
            gcongr
        _ = C_pair * K x y := by
            dsimp only [C_pair]
            field_simp [hh_val.ne', hc₀.ne']
    · have hzero : K x y = 0 := le_antisymm (not_lt.mp hpos) (hK_nonneg x y)
      simp [uKernel_apply, hzero]
  have h_linf : ∀ x y, |uKernel ν normConst K a b x y| ≤ (C_pair * B) * h_pow⁻¹ := fun x y ↦ by
    have hCp_nn : 0 ≤ C_pair := by dsimp only [C_pair]; positivity
    calc |uKernel ν normConst K a b x y|
        ≤ C_pair * K x y := h_ptwise x y
      _ ≤ C_pair * (B * h_pow⁻¹) := mul_le_mul_of_nonneg_left (hK_le x y) hCp_nn
      _ = (C_pair * B) * h_pow⁻¹ := by ring
  have hCp_nn : 0 ≤ C_pair := by dsimp only [C_pair]; positivity
  have hC₀_nn : 0 ≤ C₀ := le_trans hc₀.le hc₀C₀
  have hK_prod_int : Integrable (Function.uncurry K) (ν.prod ν) :=
    (integrable_const (B * h_pow⁻¹)).mono' hK_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (hK_nonneg p.1 p.2)]
        exact hK_le p.1 p.2)
  have h_sq_int : Integrable (fun p : M × M ↦ (uKernel ν normConst K a b p.1 p.2) ^ 2) (ν.prod ν) :=
    (integrable_const (((C_pair * B) * h_pow⁻¹) ^ 2)).mono'
      ((hu_meas.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h_linf p.1 p.2) 2)
  have h_l2 : ∫ p : M × M, (uKernel ν normConst K a b p.1 p.2) ^ 2 ∂(ν.prod ν) ≤
      (C_pair ^ 2 * B * C₀) * h_pow⁻¹ := by
    have h_pt_sq : ∀ p : M × M,
        (uKernel ν normConst K a b p.1 p.2) ^ 2 ≤
          (C_pair ^ 2 * B * h_pow⁻¹) * Function.uncurry K p := fun p ↦ by
      have h1 : (uKernel ν normConst K a b p.1 p.2) ^ 2 ≤ (C_pair * K p.1 p.2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h_ptwise p.1 p.2) 2
      have h2 : (C_pair * K p.1 p.2) ^ 2 ≤ (C_pair ^ 2 * B * h_pow⁻¹) * K p.1 p.2 := by
        have hK1 := hK_le p.1 p.2
        have hKn := hK_nonneg p.1 p.2
        calc (C_pair * K p.1 p.2) ^ 2
            = C_pair ^ 2 * (K p.1 p.2 * K p.1 p.2) := by ring
          _ ≤ C_pair ^ 2 * ((B * h_pow⁻¹) * K p.1 p.2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK1 hKn) (sq_nonneg _)
          _ = (C_pair ^ 2 * B * h_pow⁻¹) * K p.1 p.2 := by ring
      exact h1.trans h2
    have hK_prod_le : ∫ p : M × M, Function.uncurry K p ∂(ν.prod ν) ≤ C₀ := by
      rw [MeasureTheory.integral_prod _ hK_prod_int]
      exact (integral_mono hK_prod_int.integral_prod_left (integrable_const C₀)
        fun x ↦ by
          dsimp only [Function.uncurry]
          rw [← contKernelMass_apply ν K x]
          exact (hq_bounds x).2).trans_eq (by simp)
    calc ∫ p : M × M, (uKernel ν normConst K a b p.1 p.2) ^ 2 ∂(ν.prod ν)
        ≤ ∫ p : M × M, (C_pair ^ 2 * B * h_pow⁻¹) * Function.uncurry K p ∂(ν.prod ν) :=
          integral_mono h_sq_int (hK_prod_int.const_mul _) h_pt_sq
      _ = (C_pair ^ 2 * B * h_pow⁻¹) * ∫ p : M × M, Function.uncurry K p ∂(ν.prod ν) :=
          integral_const_mul _ _
      _ ≤ (C_pair ^ 2 * B * h_pow⁻¹) * C₀ :=
          mul_le_mul_of_nonneg_left hK_prod_le (by positivity)
      _ = (C_pair ^ 2 * B * C₀) * h_pow⁻¹ := by ring
  have hu_prod_int : Integrable (Function.uncurry (uKernel ν normConst K a b)) (ν.prod ν) :=
    (integrable_const ((C_pair * B) * h_pow⁻¹)).mono' hu_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs]
        exact h_linf p.1 p.2)
  have h_proj1 : ∀ x, |∫ y, uKernel ν normConst K a b x y ∂ν| ≤ C_pair * C₀ := fun x ↦ by
    have h_slice_int : Integrable (fun y ↦ K x y) ν :=
      (integrable_const (B * h_pow⁻¹)).mono'
        ((hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hK_nonneg x y)]
          exact hK_le x y)
    calc |∫ y, uKernel ν normConst K a b x y ∂ν|
        ≤ ∫ y, |uKernel ν normConst K a b x y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ y, C_pair * K x y ∂ν :=
          integral_mono
            ((integrable_const ((C_pair * B) * h_pow⁻¹)).mono'
              ((hu_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg (abs_nonneg _)]
                exact h_linf x y))
            (h_slice_int.const_mul C_pair)
            (fun y ↦ h_ptwise x y)
      _ = C_pair * contKernelMass ν K x := by
          rw [integral_const_mul, contKernelMass_apply]
      _ ≤ C_pair * C₀ := mul_le_mul_of_nonneg_left (hq_bounds x).2 hCp_nn
  have h_cont : |contFunctional ν normConst K a b| ≤ C_pair * C₀ := by
    rw [contFunctional_def]
    calc |∫ x, ∫ y, uKernel ν normConst K a b x y ∂ν ∂ν|
        ≤ ∫ x, |∫ y, uKernel ν normConst K a b x y ∂ν| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _ : M, C_pair * C₀ ∂ν :=
          integral_mono hu_prod_int.integral_prod_left.norm (integrable_const _) h_proj1
      _ = C_pair * C₀ := by simp
  exact ⟨hu_meas, h_ptwise, h_linf, h_l2, h_proj1, h_cont⟩

/-- **Order-2 U-statistic convergence rate** (Step 2 of Proposition A.7, eq. `u-stat-rate`):
via Hoeffding decomposition (`ProbabilityTheory.variance_uStatHajekProj_pi` and
`ProbabilityTheory.integral_sub_uStatHajekProj_sq_le`) and Chebyshev's inequality,
`U_{N,h} - I_h = O_P(√(1 / (N h_N^d)))`. -/
theorem isBigOInProbAtTop_uStat_sub_contFunctional
    {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {d : ℕ} {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0))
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
    (ha_meas : Measurable (Function.uncurry a))
    (hb_meas : Measurable (Function.uncurry b))
    (ha_anti : ∀ x y, a y x = -a x y) (hb_anti : ∀ x y, b y x = -b x y)
    {C_ab : ℝ} (hC_ab : 0 ≤ C_ab)
    (hab_le : ∀ᶠ N in Filter.atTop, ∀ x y, 0 < K N x y →
      |a x y| ≤ C_ab * h N ∧ |b x y| ≤ C_ab * h N)
    {normConst : ℕ → ℝ} {C_norm : ℝ} (hC_norm : 0 ≤ C_norm)
    (hnorm_le : ∀ᶠ N in Filter.atTop, |normConst N| ≤ C_norm / (h N) ^ 2)
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = ν) :
    IsBigOInProbAtTop P
      (fun N ω ↦ uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
        contFunctional ν (normConst N) (K N) a b)
      (fun N ↦ Real.sqrt (1 / ((N : ℝ) * h N ^ d))) := by
  have : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX_indep N).isProbabilityMeasure
  let C_pair : ℝ := C_norm * C_ab ^ 2 / c₀ ^ 2
  have hCp_nn : 0 ≤ C_pair := by dsimp only [C_pair]; positivity
  have hC₀_nn : 0 ≤ C₀ := le_trans hc₀.le hc₀C₀
  let C_tot : ℝ := 32 * C_pair ^ 2 * C₀ ^ 2 + 64 * C_pair ^ 2 * B * C₀
  have hh_le_one : ∀ᶠ N in Filter.atTop, h N ≤ 1 := by
    refine (Metric.tendsto_nhds.mp hh_zero 1 zero_lt_one).mono fun N hN ↦ ?_
    rw [Real.dist_eq, sub_zero] at hN
    exact le_of_lt (lt_of_abs_lt hN)
  have h_prep : ∀ᶠ N in Filter.atTop,
      Integrable (fun ω ↦
        (uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
          contFunctional ν (normConst N) (K N) a b) ^ 2) (P N) ∧
      ∫ ω,
        (uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
          contFunctional ν (normConst N) (K N) a b) ^ 2 ∂(P N) ≤
        C_tot * (Real.sqrt (1 / ((N : ℝ) * h N ^ d))) ^ 2 := by
    refine ((Filter.eventually_ge_atTop 2).and
      (hh_pos.and (hh_le_one.and (hK_meas.and (hK_symm.and (hK_nonneg.and
        (hK_le.and (hq_bounds.and (hab_le.and hnorm_le))))))))).mono fun N hN ↦ ?_
    rcases hN with ⟨hN2, hhN, hh1, hKm, hKs, hKn, hKl, hqN, habN, hnormN⟩
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; linarith
    have h_half_N : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; linarith
    have hh_pow_pos : 0 < h N ^ d := pow_pos hhN d
    have hh_pow_le_one : h N ^ d ≤ 1 := pow_le_one₀ hhN.le hh1
    obtain ⟨hu_meas, _, hu_linf, hu_l2, hu_proj1, hu_cont⟩ :=
      uKernel_bounds hKm ha_meas hb_meas hKn hB hh_pow_pos hhN hKl hc₀ hc₀C₀ hqN
        hC_ab habN hC_norm hnormN
    let h_ker : (Fin 2 → M) → ℝ := fun v ↦ uKernel ν (normConst N) (K N) a b (v 0) (v 1)
    let π₂ : Measure (Fin 2 → M) := Measure.pi fun _ : Fin 2 ↦ ν
    let πN : Measure (Fin N → M) := Measure.pi fun _ : Fin N ↦ ν
    have hpair : Measurable (fun v : Fin 2 → M ↦ (v 0, v 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hh_ker_meas : Measurable h_ker := hu_meas.comp hpair
    have hh_ker_symm : ProbabilityTheory.IsSymmetricKernel h_ker :=
      isSymmetricKernel_uKernel ν (normConst N) hKs ha_anti hb_anti
    let M_linf : ℝ := (C_pair * B) * (h N ^ d)⁻¹
    have hh_ker_bound : ∀ v : Fin 2 → M, |h_ker v| ≤ M_linf := fun v ↦ hu_linf (v 0) (v 1)
    have hh_ker_L2 : MemLp h_ker 2 π₂ :=
      MemLp.of_bound hh_ker_meas.aestronglyMeasurable M_linf
        (Filter.Eventually.of_forall hh_ker_bound)
    have hh_ker_int : Integrable h_ker π₂ := hh_ker_L2.integrable one_le_two
    have hu_prod_int :
        Integrable (Function.uncurry (uKernel ν (normConst N) (K N) a b)) (ν.prod ν) :=
      (integrable_const M_linf).mono' hu_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs]
          exact hu_linf p.1 p.2)
    have h_mean_eq : ProbabilityTheory.uStatMean ν h_ker =
        contFunctional ν (normConst N) (K N) a b :=
      uStatMean_uKernel_eq_contFunctional ν (normConst N) (K N) a b hu_prod_int
    let Φ : Ω N → (Fin N → M) := fun ω j ↦ X N j ω
    have hΦ_meas : Measurable Φ := Measurable.of_eval (hX_meas N)
    have hΦ_law : (P N).map Φ = πN := by
      rw [(hX_indep N).map_fun_eq_pi_map fun j ↦ (hX_meas N j).aemeasurable]
      congr 1; exact funext fun j ↦ hX_law N j
    let g_diff : (Fin N → M) → ℝ := fun w ↦
      ProbabilityTheory.orderedUStatistic h_ker w - ProbabilityTheory.uStatMean ν h_ker
    have hg_diff_meas : Measurable g_diff := by
      have hcomp_e : ∀ e : Fin 2 ↪ Fin N, Measurable (fun w : Fin N → M ↦ w ∘ e) := fun e ↦
        Measurable.of_eval fun k ↦ measurable_pi_apply (e k)
      have heq : g_diff = fun w : Fin N → M ↦
          ((Fintype.card (Fin 2 ↪ Fin N) : ℝ))⁻¹ * ∑ e : Fin 2 ↪ Fin N, h_ker (w ∘ e) -
            ProbabilityTheory.uStatMean ν h_ker := by
        ext w
        simp only [g_diff, ProbabilityTheory.orderedUStatistic_def, smul_eq_mul]
      rw [heq]
      refine ((Finset.measurable_sum (Finset.univ : Finset (Fin 2 ↪ Fin N)) fun e _ ↦
        hh_ker_meas.comp (hcomp_e e)).const_smul
        ((Fintype.card (Fin 2 ↪ Fin N) : ℝ))⁻¹).sub measurable_const
    have hg_diff_bound : ∀ w : Fin N → M, |g_diff w| ≤ 2 * M_linf := fun w ↦ by
      dsimp only [g_diff]
      have hU_le : |ProbabilityTheory.orderedUStatistic h_ker w| ≤ M_linf := by
        rw [ProbabilityTheory.orderedUStatistic_def, smul_eq_mul, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hcard_pos : 0 < Fintype.card (Fin 2 ↪ Fin N) :=
          Fintype.card_pos_iff.mpr ⟨⟨![⟨0, by omega⟩, ⟨1, by omega⟩], fun i j hij ↦ by
            fin_cases i <;> fin_cases j
            · rfl
            · exfalso
              have : (0 : ℕ) = 1 := congrArg Fin.val hij
              omega
            · exfalso
              have : (1 : ℕ) = 0 := congrArg Fin.val hij
              omega
            · rfl⟩⟩
        calc ((Fintype.card (Fin 2 ↪ Fin N) : ℝ))⁻¹ * |∑ e : Fin 2 ↪ Fin N, h_ker (w ∘ e)|
            ≤ ((Fintype.card (Fin 2 ↪ Fin N) : ℝ))⁻¹ *
                ∑ _e : Fin 2 ↪ Fin N, M_linf := by
              gcongr
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun e _ ↦ hh_ker_bound (w ∘ e))
          _ = M_linf := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')]
      have hm_le : |ProbabilityTheory.uStatMean ν h_ker| ≤ M_linf := by
        rw [ProbabilityTheory.uStatMean_def]
        exact (abs_integral_le_integral_abs).trans
          ((integral_mono hh_ker_int.norm (integrable_const M_linf) hh_ker_bound).trans_eq
            (by simp))
      calc |ProbabilityTheory.orderedUStatistic h_ker w - ProbabilityTheory.uStatMean ν h_ker|
          ≤ |ProbabilityTheory.orderedUStatistic h_ker w| + |ProbabilityTheory.uStatMean ν h_ker| :=
            abs_sub _ _
        _ ≤ M_linf + M_linf := add_le_add hU_le hm_le
        _ = 2 * M_linf := by ring
    have h_comp_eq :
        (fun ω ↦
          (uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
            contFunctional ν (normConst N) (K N) a b) ^ 2) =
        (fun w ↦ (g_diff w) ^ 2) ∘ Φ := by
      ext ω
      simp only [Function.comp_apply, g_diff, h_mean_eq, uStat_eq_orderedUStatistic]
      rfl
    have hg_sq_int : Integrable (fun w ↦ (g_diff w) ^ 2) πN :=
      (integrable_const ((2 * M_linf) ^ 2)).mono'
        ((hg_diff_meas.pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_diff_bound w) 2)
    have h_int_ω : Integrable (fun ω ↦
        (uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
          contFunctional ν (normConst N) (K N) a b) ^ 2) (P N) := by
      rw [h_comp_eq]
      exact (hΦ_law ▸ hg_sq_int).comp_measurable hΦ_meas
    have h_exp_eq :
        (∫ ω,
          (uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
            contFunctional ν (normConst N) (K N) a b) ^ 2 ∂(P N)) =
        ∫ w, (g_diff w) ^ 2 ∂πN := by
      rw [h_comp_eq]
      have h_eq := (integral_map (μ := P N) hΦ_meas.aemeasurable
        (by rw [hΦ_law]; exact (hg_diff_meas.pow_const 2).aestronglyMeasurable)).symm
      change ∫ ω, g_diff (Φ ω) ^ 2 ∂(P N) = _
      rw [h_eq, hΦ_law]
    let H_proj : (Fin N → M) → ℝ := ProbabilityTheory.uStatHajekProj (n := N) ν h_ker
    let R_rem : (Fin N → M) → ℝ := fun w ↦ g_diff w - H_proj w
    have hH_L2 : MemLp H_proj 2 πN :=
      ProbabilityTheory.memLp_two_uStatHajekProj (n := N) ν hh_ker_L2
    have hg_L2 : MemLp g_diff 2 πN :=
      (memLp_two_iff_integrable_sq hg_diff_meas.aestronglyMeasurable).mpr hg_sq_int
    have hR_L2 : MemLp R_rem 2 πN := hg_L2.sub hH_L2
    have h_split_sq :
        ∫ w, (g_diff w) ^ 2 ∂πN ≤
          2 * ∫ w, (H_proj w) ^ 2 ∂πN + 2 * ∫ w, (R_rem w) ^ 2 ∂πN := by
      have hpt : ∀ w : Fin N → M, (g_diff w) ^ 2 ≤ 2 * (H_proj w) ^ 2 + 2 * (R_rem w) ^ 2 := by
        intro w
        have hid : g_diff w = H_proj w + R_rem w := by dsimp only [R_rem]; ring
        rw [hid]
        nlinarith [sq_nonneg (H_proj w - R_rem w)]
      calc ∫ w, (g_diff w) ^ 2 ∂πN
          ≤ ∫ w, (2 * (H_proj w) ^ 2 + 2 * (R_rem w) ^ 2) ∂πN :=
            integral_mono hg_sq_int
              ((hH_L2.integrable_sq.const_mul 2).add (hR_L2.integrable_sq.const_mul 2)) hpt
        _ = 2 * ∫ w, (H_proj w) ^ 2 ∂πN + 2 * ∫ w, (R_rem w) ^ 2 ∂πN := by
            rw [integral_add (hH_L2.integrable_sq.const_mul 2) (hR_L2.integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
    have h_proj1_bound : ∀ x : M, |ProbabilityTheory.uStatProj1 ν h_ker x| ≤ 2 * C_pair * C₀ := by
      intro x
      rw [ProbabilityTheory.uStatProj1_eq_integral_finCons, h_mean_eq]
      have h_cons_eq : (∫ u : Fin 1 → M, h_ker (Fin.cons x u) ∂(Measure.pi fun _ : Fin 1 ↦ ν)) =
          ∫ y : M, uKernel ν (normConst N) (K N) a b x y ∂ν := by
        have hmp1 := measurePreserving_eval (fun _ : Fin 1 ↦ ν) (0 : Fin 1)
        change ∫ u : Fin 1 → M, (fun y : M ↦ uKernel ν (normConst N) (K N) a b x y)
            (Function.eval (0 : Fin 1) u) ∂(Measure.pi fun _ : Fin 1 ↦ ν) = _
        have h_eq := (integral_map (μ := Measure.pi fun _ : Fin 1 ↦ ν)
          hmp1.measurable.aemeasurable
          (by
            rw [hmp1.map_eq]
            exact (hu_meas.comp
              (measurable_const (a := x).prodMk measurable_id)).aestronglyMeasurable)).symm
        dsimp only [Function.comp_apply, Function.uncurry, id] at h_eq
        rw [h_eq, hmp1.map_eq]
      rw [h_cons_eq]
      calc |∫ y, uKernel ν (normConst N) (K N) a b x y ∂ν -
              contFunctional ν (normConst N) (K N) a b|
          ≤ |∫ y, uKernel ν (normConst N) (K N) a b x y ∂ν| +
              |contFunctional ν (normConst N) (K N) a b| := abs_sub _ _
        _ ≤ C_pair * C₀ + C_pair * C₀ := add_le_add (hu_proj1 x) hu_cont
        _ = 2 * C_pair * C₀ := by ring
    have h_hajek_sq : ∫ w, (H_proj w) ^ 2 ∂πN ≤ (16 * C_pair ^ 2 * C₀ ^ 2) / (N : ℝ) := by
      have hvar_eq : ∫ w, (H_proj w) ^ 2 ∂πN = Var[H_proj; πN] := by
        rw [variance_eq_integral hH_L2.aemeasurable,
          ProbabilityTheory.integral_uStatHajekProj_pi (n := N) ν hh_ker_int]
        simp
      rw [hvar_eq, ProbabilityTheory.variance_uStatHajekProj_pi (r := 1) ν hN1 hh_ker_L2,
        ProbabilityTheory.variance_uStatProj1_eq_integral_sq (r := 1) ν hh_ker_L2]
      have h_int_g1 : ∫ x, (ProbabilityTheory.uStatProj1 ν h_ker x) ^ 2 ∂ν ≤
          (2 * C_pair * C₀) ^ 2 := by
        calc ∫ x, (ProbabilityTheory.uStatProj1 ν h_ker x) ^ 2 ∂ν
            ≤ ∫ _ : M, (2 * C_pair * C₀) ^ 2 ∂ν :=
              integral_mono (ProbabilityTheory.memLp_two_uStatProj1 ν hh_ker_L2).integrable_sq
                (integrable_const _) fun x ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (h_proj1_bound x) 2
          _ = (2 * C_pair * C₀) ^ 2 := by simp
      calc (((1 : ℕ) + 1 : ℝ) ^ 2) *
              (∫ x, (ProbabilityTheory.uStatProj1 ν h_ker x) ^ 2 ∂ν) / (N : ℝ)
          ≤ (((1 : ℕ) + 1 : ℝ) ^ 2) * ((2 * C_pair * C₀) ^ 2) / (N : ℝ) := by gcongr
        _ = (16 * C_pair ^ 2 * C₀ ^ 2) / (N : ℝ) := by ring
    have h_rem_sq :
        ∫ w, (R_rem w) ^ 2 ∂πN ≤ (32 * C_pair ^ 2 * B * C₀) / ((N : ℝ) * h N ^ d) := by
      have h_rem_le := ProbabilityTheory.integral_sub_uStatHajekProj_sq_le (r := 1) (n := N) ν
        hN2 hN2 hh_ker_symm hh_ker_L2
      have h_var_h : Var[h_ker; π₂] ≤ (C_pair ^ 2 * B * C₀) * (h N ^ d)⁻¹ := by
        have h_var_le_sq : Var[h_ker; π₂] ≤ ∫ v, (h_ker v) ^ 2 ∂π₂ := by
          rw [variance_eq_sub hh_ker_L2]
          dsimp only [Pi.pow_apply]
          linarith [sq_nonneg (π₂[h_ker])]
        have hmp2 := TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ ν)
          (by decide : (0 : Fin 2) ≠ 1)
        have h_pi2_eq : ∫ v, (h_ker v) ^ 2 ∂π₂ =
            ∫ p : M × M, (uKernel ν (normConst N) (K N) a b p.1 p.2) ^ 2 ∂(ν.prod ν) := by
          change ∫ v : Fin 2 → M,
            (fun p : M × M ↦ (uKernel ν (normConst N) (K N) a b p.1 p.2) ^ 2) (v 0, v 1)
            ∂(Measure.pi fun _ : Fin 2 ↦ ν) = _
          have h_eq := (integral_map (μ := Measure.pi fun _ : Fin 2 ↦ ν)
            hmp2.measurable.aemeasurable
            (by rw [hmp2.map_eq]; exact (hu_meas.pow_const 2).aestronglyMeasurable)).symm
          dsimp only [Function.uncurry] at h_eq
          rw [h_eq, hmp2.map_eq]
        exact h_var_le_sq.trans (h_pi2_eq ▸ hu_l2)
      have h_num : (1 + 1 : ℝ) ^ 4 * Var[h_ker; π₂] ≤
          (16 * C_pair ^ 2 * B * C₀) * (h N ^ d)⁻¹ := by
        calc (1 + 1 : ℝ) ^ 4 * Var[h_ker; π₂]
            ≤ (1 + 1 : ℝ) ^ 4 * ((C_pair ^ 2 * B * C₀) * (h N ^ d)⁻¹) := by gcongr
          _ = (16 * C_pair ^ 2 * B * C₀) * (h N ^ d)⁻¹ := by ring
      have h_den_ge : (N : ℝ) ^ 2 / 2 ≤ (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
      calc ∫ w, (R_rem w) ^ 2 ∂πN
          ≤ ((1 + 1 : ℝ) ^ 4 * Var[h_ker; π₂]) / ((N : ℝ) * ((N : ℝ) - 1)) := by
            simpa only [πN, π₂, R_rem, g_diff, H_proj, Nat.cast_one] using h_rem_le
        _ ≤ ((16 * C_pair ^ 2 * B * C₀) * (h N ^ d)⁻¹) / ((N : ℝ) ^ 2 / 2) := by
            gcongr
        _ = ((32 * C_pair ^ 2 * B * C₀) / ((N : ℝ) * h N ^ d)) * (1 / (N : ℝ)) := by
            field_simp [hN_pos.ne', hh_pow_pos.ne']
            ring
        _ ≤ ((32 * C_pair ^ 2 * B * C₀) / ((N : ℝ) * h N ^ d)) * 1 := by
            have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
              have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; linarith
            have hinv1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; exact hN_ge1
            gcongr
        _ = (32 * C_pair ^ 2 * B * C₀) / ((N : ℝ) * h N ^ d) := mul_one _
    have h_term1 : (16 * C_pair ^ 2 * C₀ ^ 2) / (N : ℝ) ≤
        (16 * C_pair ^ 2 * C₀ ^ 2) / ((N : ℝ) * h N ^ d) := by
      have h_le : (N : ℝ) * h N ^ d ≤ (N : ℝ) := by nlinarith
      gcongr
    refine ⟨h_int_ω, ?_⟩
    rw [h_exp_eq]
    calc ∫ w, (g_diff w) ^ 2 ∂πN
        ≤ 2 * ∫ w, (H_proj w) ^ 2 ∂πN + 2 * ∫ w, (R_rem w) ^ 2 ∂πN := h_split_sq
      _ ≤ 2 * ((16 * C_pair ^ 2 * C₀ ^ 2) / ((N : ℝ) * h N ^ d)) +
            2 * ((32 * C_pair ^ 2 * B * C₀) / ((N : ℝ) * h N ^ d)) := by
          linarith [h_hajek_sq.trans h_term1, h_rem_sq]
      _ = C_tot * (1 / ((N : ℝ) * h N ^ d)) := by
          dsimp only [C_tot]
          ring
      _ = C_tot * (Real.sqrt (1 / ((N : ℝ) * h N ^ d))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
  exact isBigOInProbAtTop_of_second_moment
    (h_prep.mono fun _ h ↦ h.1) (h_prep.mono fun _ h ↦ h.2)

/-- **Continuum-denominator pairwise average convergence rate** (eq. `Itilde-minus-Ih`):
`Ĩ_{N,h} - I_h = O_P(√(1 / (N h_N^d)))`. -/
theorem isBigOInProbAtTop_tildeInner_sub_contFunctional
    {M : Type*} [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N : ℕ, Measure (Ω N)}
    {d : ℕ} {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ N in Filter.atTop, 0 < h N)
    (hh_zero : Tendsto h Filter.atTop (𝓝 0))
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
    (ha_meas : Measurable (Function.uncurry a))
    (hb_meas : Measurable (Function.uncurry b))
    (ha_anti : ∀ x y, a y x = -a x y) (hb_anti : ∀ x y, b y x = -b x y)
    {C_ab : ℝ} (hC_ab : 0 ≤ C_ab)
    (hab_le : ∀ᶠ N in Filter.atTop, ∀ x y, 0 < K N x y →
      |a x y| ≤ C_ab * h N ∧ |b x y| ≤ C_ab * h N)
    {normConst : ℕ → ℝ} {C_norm : ℝ} (hC_norm : 0 ≤ C_norm)
    (hnorm_le : ∀ᶠ N in Filter.atTop, |normConst N| ≤ C_norm / (h N) ^ 2)
    {X : ∀ N, Fin N → Ω N → M}
    (hX_indep : ∀ N, iIndepFun (X N) (P N))
    (hX_meas : ∀ N j, Measurable (X N j))
    (hX_law : ∀ N j, (P N).map (X N j) = ν) :
    IsBigOInProbAtTop P
      (fun N ω ↦ tildeInner ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
        contFunctional ν (normConst N) (K N) a b)
      (fun N ↦ Real.sqrt (1 / ((N : ℝ) * h N ^ d))) := by
  have : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX_indep N).isProbabilityMeasure
  let r_u : ℕ → ℝ := fun N ↦ Real.sqrt (1 / ((N : ℝ) * h N ^ d))
  let C_pair : ℝ := C_norm * C_ab ^ 2 / c₀ ^ 2
  have hCp_nn : 0 ≤ C_pair := by dsimp only [C_pair]; positivity
  have hU : IsBigOInProbAtTop P
      (fun N ω ↦ uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
        contFunctional ν (normConst N) (K N) a b) r_u :=
    isBigOInProbAtTop_uStat_sub_contFunctional hh_pos hh_zero hK_meas hK_symm hK_nonneg
      hB hK_le hc₀ hc₀C₀ hq_bounds ha_meas hb_meas ha_anti hb_anti hC_ab hab_le hC_norm
      hnorm_le hX_indep hX_meas hX_law
  have hh_le_one : ∀ᶠ N in Filter.atTop, h N ≤ 1 := by
    refine (Metric.tendsto_nhds.mp hh_zero 1 zero_lt_one).mono fun N hN ↦ ?_
    rw [Real.dist_eq, sub_zero] at hN
    exact le_of_lt (lt_of_abs_lt hN)
  have h_dom : ∀ᶠ N in Filter.atTop, ∀ ω,
      |tildeInner ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
        contFunctional ν (normConst N) (K N) a b| ≤
      1 * |(|uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
        contFunctional ν (normConst N) (K N) a b|) + (C_pair * C₀) * r_u N| := by
    refine ((Filter.eventually_ge_atTop 2).and
      (hh_pos.and (hh_le_one.and (hK_meas.and (hK_nonneg.and
        (hK_le.and (hq_bounds.and (hab_le.and hnorm_le)))))))).mono fun N hN ω ↦ ?_
    rcases hN with ⟨hN2, hhN, hh1, hKm, hKn, hKl, hqN, habN, hnormN⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; linarith
    have hh_pow_pos : 0 < h N ^ d := pow_pos hhN d
    have hh_pow_le1 : h N ^ d ≤ 1 := pow_le_one₀ hhN.le hh1
    obtain ⟨_, _, _, _, _, hu_cont⟩ :=
      uKernel_bounds hKm ha_meas hb_meas hKn hB hh_pow_pos hhN hKl hc₀ hc₀C₀ hqN
        hC_ab habN hC_norm hnormN
    have h_itilde := tildeInner_eq_mul_uStat hN2 ν (normConst N) (K N) a b (fun j ↦ X N j ω)
    have hid :
        tildeInner ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
          contFunctional ν (normConst N) (K N) a b =
        (((N : ℝ) - 1) / (N : ℝ)) *
          (uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
            contFunctional ν (normConst N) (K N) a b) -
          (1 / (N : ℝ)) * contFunctional ν (normConst N) (K N) a b := by
      rw [h_itilde]
      field_simp [hN_pos.ne']
      ring
    have hratio_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2
      exact div_nonneg (by linarith) hN_pos.le
    have hratio_le : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; linarith
    have h_inv_le_ru : 1 / (N : ℝ) ≤ r_u N := by
      have hsq : (1 / (N : ℝ)) ^ 2 ≤ (r_u N) ^ 2 := by
        dsimp only [r_u]
        rw [Real.sq_sqrt (by positivity), one_div_pow]
        refine (div_le_div_iff₀ (sq_pos_of_pos hN_pos) (mul_pos hN_pos hh_pow_pos)).mpr ?_
        nlinarith
      nlinarith [one_div_nonneg.mpr hN_pos.le, Real.sqrt_nonneg (1 / ((N : ℝ) * h N ^ d))]
    have h_tri :
        |tildeInner ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
          contFunctional ν (normConst N) (K N) a b| ≤
        |uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
          contFunctional ν (normConst N) (K N) a b| + (C_pair * C₀) * r_u N := by
      rw [hid]
      calc |(((N : ℝ) - 1) / (N : ℝ)) *
              (uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
                contFunctional ν (normConst N) (K N) a b) -
              (1 / (N : ℝ)) * contFunctional ν (normConst N) (K N) a b|
          ≤ |(((N : ℝ) - 1) / (N : ℝ)) *
              (uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
                contFunctional ν (normConst N) (K N) a b)| +
              |(1 / (N : ℝ)) * contFunctional ν (normConst N) (K N) a b| := abs_sub _ _
        _ = (((N : ℝ) - 1) / (N : ℝ)) *
              |uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
                contFunctional ν (normConst N) (K N) a b| +
              (1 / (N : ℝ)) * |contFunctional ν (normConst N) (K N) a b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hratio_nn,
              abs_of_nonneg (one_div_nonneg.mpr hN_pos.le)]
        _ ≤ 1 * |uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
              contFunctional ν (normConst N) (K N) a b| +
              r_u N * (C_pair * C₀) := by gcongr
        _ = |uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
              contFunctional ν (normConst N) (K N) a b| + (C_pair * C₀) * r_u N := by ring
    have hrhs_nn : 0 ≤ |uStat ν (normConst N) (K N) a b (fun j ↦ X N j ω) -
        contFunctional ν (normConst N) (K N) a b| + (C_pair * C₀) * r_u N := by
      have : 0 ≤ C₀ := le_trans hc₀.le hc₀C₀
      dsimp only [r_u]; positivity
    rw [one_mul, abs_of_nonneg hrhs_nn]
    exact h_tri
  have h_det : IsBigOInProbAtTop P (fun N _ ↦ (C_pair * C₀) * r_u N) (fun N ↦ |r_u N|) :=
    isBigOInProbAtTop_of_eventually_le (C := C_pair * C₀)
      (Filter.Eventually.of_forall fun N _ ↦ by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hCp_nn (le_trans hc₀.le hc₀C₀)), abs_abs])
  have h_res :=
    ((isBigOInProbAtTop_iff_abs P _ r_u).mpr
      (by simpa [r_u, abs_of_nonneg (Real.sqrt_nonneg _)] using hU) |>.add
      h_det).of_eventually_le_on_event
    (E := fun _ ↦ Set.univ)
    (by simp only [Set.compl_univ, measureReal_empty, tendsto_const_nhds])
    (h_dom.mono fun N hN ω _ ↦ hN ω)
  have hr_abs : (fun N ↦ |r_u N|) = r_u :=
    funext fun N ↦ abs_of_nonneg (Real.sqrt_nonneg _)
  rwa [hr_abs] at h_res

/-- **Combined general sampling error bound** (Proposition A.7, eq. `sampling-error`):
combining Step 1 (`⟨c_a, c_b⟩_M - Ĩ_{N,h} = O_P(√(log N / (N h_N^d)))`) and Step 2
(`Ĩ_{N,h} - I_h = O_P(√(1 / (N h_N^d)))`) yields
`⟨c_a, c_b⟩_M - I_h = O_P(√(log N / (N h_N^d)))`. -/
theorem isBigOInProbAtTop_samplingError_general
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
    (ha_meas : Measurable (Function.uncurry a))
    (hb_meas : Measurable (Function.uncurry b))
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
          contFunctional ν (normConst N) (K N) a b)
      (fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))) := by
  have : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hX_indep N).isProbabilityMeasure
  let r : ℕ → ℝ := fun N ↦ Real.sqrt (Real.log (N : ℝ) / ((N : ℝ) * h N ^ d))
  let r_u : ℕ → ℝ := fun N ↦ Real.sqrt (1 / ((N : ℝ) * h N ^ d))
  have hStep1 := isBigOInProbAtTop_discreteInner_sub_tilde hh_pos hh_zero hh_rate hK_meas hK_symm
    hK_nonneg hB hK_le hc₀ hc₀C₀ hq_bounds ha_anti hb_anti hC_ab hab_le hC_norm hnorm_le
    hX_indep hX_meas hX_law hE hcov
  have hStep2 := isBigOInProbAtTop_tildeInner_sub_contFunctional hh_pos hh_zero hK_meas hK_symm
    hK_nonneg hB hK_le hc₀ hc₀C₀ hq_bounds ha_meas hb_meas ha_anti hb_anti hC_ab hab_le
    hC_norm hnorm_le hX_indep hX_meas hX_law
  have h_rate_mono : ∃ C : ℝ, ∀ᶠ N in Filter.atTop, |r_u N| ≤ C * |r N| := by
    refine ⟨(Real.log 2)⁻¹, ((Filter.eventually_ge_atTop 2).and hh_pos).mono fun N ⟨hN2, hhN⟩ ↦ ?_⟩
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hN2)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hh_pow_pos : 0 < h N ^ d := pow_pos hhN d
    have h_ratio_ge1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (N : ℝ) := by
      rw [← div_eq_inv_mul, one_le_div hlog2_pos]
      exact hlogN_ge
    have h_sqrt_le : 1 ≤ (Real.log 2)⁻¹ * Real.sqrt (Real.log (N : ℝ)) := by
      have hsq : 1 ^ 2 ≤ ((Real.log 2)⁻¹ * Real.sqrt (Real.log (N : ℝ))) ^ 2 := by
        rw [one_pow, mul_pow, Real.sq_sqrt (le_trans hlog2_pos.le hlogN_ge)]
        have hinv_ge : 1 ≤ (Real.log 2)⁻¹ := by
          rw [one_le_inv₀ hlog2_pos]
          linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]
        nlinarith [inv_nonneg.mpr hlog2_pos.le, le_trans hlog2_pos.le hlogN_ge]
      nlinarith [mul_nonneg (inv_nonneg.mpr hlog2_pos.le) (Real.sqrt_nonneg (Real.log (N : ℝ)))]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_div (le_trans hlog2_pos.le hlogN_ge)]
    have hden_pos : 0 < Real.sqrt ((N : ℝ) * h N ^ d) :=
      Real.sqrt_pos.mpr (mul_pos hN_pos hh_pow_pos)
    calc 1 / Real.sqrt ((N : ℝ) * h N ^ d)
        ≤ ((Real.log 2)⁻¹ * Real.sqrt (Real.log (N : ℝ))) / Real.sqrt ((N : ℝ) * h N ^ d) := by
          gcongr
      _ = (Real.log 2)⁻¹ * (Real.sqrt (Real.log (N : ℝ)) / Real.sqrt ((N : ℝ) * h N ^ d)) := by
          ring
  exact (isBigOInProbAtTop_congr (Filter.Eventually.of_forall fun N ω ↦ by ring)
    (Filter.Eventually.of_forall fun _ ↦ rfl)).mpr
    (hStep1.add (hStep2.mono h_rate_mono))

end UStatisticSamplingError

end Papers.arxiv_2607_08230

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Balázs Szegedy,
"Holographic functions and neural networks", arXiv:2605.22666 (v1),
https://arxiv.org/abs/2605.22666. Original paper copyright (c) 2026 Balázs Szegedy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Two-Sided Hoeffding Concentration and Bounded Affine Sampling

Two-sided Hoeffding concentration inequalities for finite averages of independent bounded real
random variables and independent coordinate samples, together with the bounded linear-form
sampling lemma from Balázs Szegedy, *Holographic functions and neural networks*
(`arXiv:2605.22666v1`).

## Main declarations

- **Two-sided Hoeffding concentration**:
  - `ProbabilityTheory.measureReal_abs_inv_mul_sum_sub_gt_le_of_mem_Icc`: upper bound on the
    strict two-sided deviation of an empirical average of independent `[a, b]`-valued random
    variables from their average expectation.
  - `ProbabilityTheory.one_sub_le_measureReal_abs_inv_mul_sum_sub_le_of_mem_Icc`: complementary
    lower bound on the accuracy event for measurable independent `[a, b]`-valued variables.
  - `ProbabilityTheory.one_sub_le_measureReal_abs_inv_mul_sum_sub_le_of_mem_Icc_symm`:
    specialization to `[-B, B]`-valued independent random variables.
  - `ProbabilityTheory.one_sub_le_measureReal_pi_abs_inv_mul_sum_sub_integral_le`: specialization
    to i.i.d. coordinate sampling of `[0, 1]`-valued functions on `Fin n`.
- **Sampling a bounded linear form**:
  - `ProbabilityTheory.affineSampleCount`, `ProbabilityTheory.affineSampleCount_def`,
    `ProbabilityTheory.affineSampleCount_pos`: explicit Hoeffding sample-count threshold
    `⌈2 * B ^ 2 * δ⁻¹ ^ 2 * Real.log (2 / ρ)⌉₊` and its positivity.
  - `ProbabilityTheory.exists_affine_sampling_estimator`: dimension-free randomized estimator
    querying at most `affineSampleCount B δ ρ` coordinates (`0` queries when all linear weights
    vanish).
  - `ProbabilityTheory.exists_fixed_affine_sampling_estimator`: fixed-length variant querying
    exactly `affineSampleCount B δ ρ` coordinates whenever `NeZero N`.
- **Non-vacuity witness**:
  - `ProbabilityTheory.exists_affine_sampling_estimator_witness_four`: concrete instantiation on
    `N = 4` and `B = 2` with nonzero offset and mixed-sign weights.

## Source correspondence

Formalizes the Hoeffding concentration step used in Example 2.1 (`lines 238–255`) and Lemma 5.1
(`\label{lem:sample-affine}`, `lines 556–587`) of `holoarxiv.tex`
(`arXiv:2605.22666v1`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Two-Sided Hoeffding Concentration -/

/-- Two-sided Hoeffding tail bound for the empirical average of `r > 0` independent
`[a, b]`-valued random variables (`a < b`). -/
theorem measureReal_abs_inv_mul_sum_sub_gt_le_of_mem_Icc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} (hr : 0 < r) {a b δ : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    {X : Fin r → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ j, AEMeasurable (X j) P)
    (hbdd : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc a b) :
    P.real {ω | δ < |(r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
      (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P|} ≤
      2 * Real.exp (- 2 * (r : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let Z : Fin r → Ω → ℝ := fun j ω ↦ X j ω - ∫ ω', X j ω' ∂P
  let c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun j x ↦ x - ∫ ω', X j ω' ∂P) fun _ ↦ measurable_id.sub measurable_const
  have hZ_subG : ∀ j ∈ (Finset.univ : Finset (Fin r)), HasSubgaussianMGF (Z j) c₀ P :=
    fun j _ ↦ hasSubgaussianMGF_of_mem_Icc (hmeas j) (hbdd j)
  have hcard : (∑ _j : Fin r, (c₀ : ℝ)) = (r : ℝ) * ((b - a) ^ 2 / 4) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    dsimp only [c₀]
    push_cast
    rw [Real.norm_of_nonneg hba_pos.le]
    ring
  have hexp : -((r : ℝ) * δ) ^ 2 / (2 * ∑ _j : Fin r, (c₀ : ℝ)) =
      - 2 * (r : ℝ) * δ ^ 2 / (b - a) ^ 2 := by
    rw [hcard]
    field_simp [hr_pos.ne', hba_pos.ne']
    ring
  have hup : P.real {ω | (r : ℝ) * δ ≤ ∑ j : Fin r, Z j ω} ≤
      Real.exp (- 2 * (r : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG
      (mul_nonneg hr_pos.le hδ)
    push_cast at h
    rwa [hexp] at h
  have hlo : P.real {ω | (r : ℝ) * δ ≤ ∑ j : Fin r, -Z j ω} ≤
      Real.exp (- 2 * (r : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (hZ_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
      (fun j hj ↦ (hZ_subG j hj).neg) (mul_nonneg hr_pos.le hδ)
    push_cast at h
    simpa only [Function.comp_apply, hexp] using h
  have hsub : {ω | δ < |(r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
        (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P|} ⊆
      {ω | (r : ℝ) * δ ≤ |∑ j : Fin r, Z j ω|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    have havg : (r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
        (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P =
        (r : ℝ)⁻¹ * ∑ j : Fin r, Z j ω := by
      dsimp only [Z]
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)] at hω
    have hlt := (mul_lt_mul_iff_right₀ hr_pos).mpr hω
    have hcancel : (r : ℝ) * ((r : ℝ)⁻¹ * |∑ j : Fin r, Z j ω|) = |∑ j : Fin r, Z j ω| := by
      rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    linarith
  have htail : P.real {ω | (r : ℝ) * δ ≤ |∑ j : Fin r, Z j ω|} ≤
      P.real {ω | (r : ℝ) * δ ≤ ∑ j : Fin r, Z j ω} +
        P.real {ω | (r : ℝ) * δ ≤ -∑ j : Fin r, Z j ω} :=
    TauCeti.measureReal_le_abs_le_add
  simp_rw [← Finset.sum_neg_distrib] at htail
  calc
    P.real {ω | δ < |(r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
        (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P|}
        ≤ P.real {ω | (r : ℝ) * δ ≤ |∑ j : Fin r, Z j ω|} := measureReal_mono hsub
    _ ≤ P.real {ω | (r : ℝ) * δ ≤ ∑ j : Fin r, Z j ω} +
          P.real {ω | (r : ℝ) * δ ≤ ∑ j : Fin r, -Z j ω} := htail
    _ ≤ Real.exp (- 2 * (r : ℝ) * δ ^ 2 / (b - a) ^ 2) +
          Real.exp (- 2 * (r : ℝ) * δ ^ 2 / (b - a) ^ 2) := add_le_add hup hlo
    _ = 2 * Real.exp (- 2 * (r : ℝ) * δ ^ 2 / (b - a) ^ 2) := by ring

/-- Complementary Hoeffding accuracy bound for the empirical average of `r > 0` measurable
independent `[a, b]`-valued random variables (`a < b`). -/
theorem one_sub_le_measureReal_abs_inv_mul_sum_sub_le_of_mem_Icc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} (hr : 0 < r) {a b δ : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    {X : Fin r → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ j, Measurable (X j))
    (hbdd : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc a b) :
    1 - 2 * Real.exp (- 2 * (r : ℝ) * δ ^ 2 / (b - a) ^ 2) ≤
      P.real {ω | |(r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
        (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P| ≤ δ} := by
  have hmeas_evt : MeasurableSet {ω | |(r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
      (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P| ≤ δ} := by
    have hfun : Measurable (fun ω ↦ |(r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
        (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P|) :=
      continuous_abs.measurable.comp
        (((Finset.measurable_fun_sum Finset.univ fun j _ ↦ hmeas j).const_mul
          (r : ℝ)⁻¹).sub_const _)
    exact hfun measurableSet_Iic
  have hcompl : {ω | |(r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
      (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P| ≤ δ}ᶜ =
      {ω | δ < |(r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
        (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P|} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hprob := probReal_compl_eq_one_sub (μ := P) hmeas_evt
  rw [hcompl] at hprob
  have htail := measureReal_abs_inv_mul_sum_sub_gt_le_of_mem_Icc hr hab hδ hindep
    (fun j ↦ (hmeas j).aemeasurable) hbdd
  linarith

/-- Two-sided Hoeffding accuracy bound specialized to `[-B, B]`-valued independent random
variables (`0 < B`). -/
theorem one_sub_le_measureReal_abs_inv_mul_sum_sub_le_of_mem_Icc_symm
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} (hr : 0 < r) {B δ : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    {X : Fin r → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ j, Measurable (X j))
    (hbdd : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (-B) B) :
    1 - 2 * Real.exp (- (r : ℝ) * δ ^ 2 / (2 * B ^ 2)) ≤
      P.real {ω | |(r : ℝ)⁻¹ * ∑ j : Fin r, X j ω -
        (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ ω', X j ω' ∂P| ≤ δ} := by
  have h := one_sub_le_measureReal_abs_inv_mul_sum_sub_le_of_mem_Icc
    hr (neg_lt_self hB) hδ hindep hmeas hbdd
  have hexp : - 2 * (r : ℝ) * δ ^ 2 / (B - -B) ^ 2 = - (r : ℝ) * δ ^ 2 / (2 * B ^ 2) := by
    field_simp [hB.ne']
    ring
  rwa [hexp] at h

/-- Two-sided Hoeffding accuracy bound for `r > 0` i.i.d. coordinate samples of a
`[0, 1]`-valued function on `Fin n` under a probability measure `μ`. -/
theorem one_sub_le_measureReal_pi_abs_inv_mul_sum_sub_integral_le
    {n r : ℕ} (hr : 0 < r) {μ : Measure (Fin n)} [IsProbabilityMeasure μ]
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - 2 * Real.exp (- 2 * (r : ℝ) * δ ^ 2) ≤
      (Measure.pi (fun _ : Fin r ↦ μ)).real
        {s : Fin r → Fin n | |(r : ℝ)⁻¹ * ∑ j : Fin r, x (s j) - ∫ i, x i ∂μ| ≤ δ} := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let P : Measure (Fin r → Fin n) := Measure.pi (fun _ : Fin r ↦ μ)
  let X : Fin r → (Fin r → Fin n) → ℝ := fun j s ↦ x (s j)
  have hx_meas : Measurable x := measurable_of_countable x
  have hindep : iIndepFun X P :=
    iIndepFun_pi (X := fun _ ↦ x) (μ := fun _ : Fin r ↦ μ) (fun _ ↦ hx_meas.aemeasurable)
  have hmeas : ∀ j, Measurable (X j) := fun j ↦ hx_meas.comp (measurable_pi_apply j)
  have hbdd : ∀ j, ∀ᵐ s ∂P, X j s ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ ae_of_all _ fun s ↦ hx (s j)
  have hmean : (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ s', X j s' ∂P = ∫ i, x i ∂μ := by
    have hcoord : ∀ j : Fin r, ∫ s', X j s' ∂P = ∫ i, x i ∂μ := fun j ↦
      integral_comp_eval (μ := fun _ : Fin r ↦ μ) hx_meas.aestronglyMeasurable
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
  have h := one_sub_le_measureReal_abs_inv_mul_sum_sub_le_of_mem_Icc
    hr zero_lt_one hδ hindep hmeas hbdd
  have hexp : - 2 * (r : ℝ) * δ ^ 2 / ((1 : ℝ) - 0) ^ 2 = - 2 * (r : ℝ) * δ ^ 2 := by ring
  simpa only [X, hmean, hexp] using h

/-! ### 2. Sampling a Bounded Linear Form -/

/-- Explicit Hoeffding sample-count threshold `⌈2 * B ^ 2 * δ⁻¹ ^ 2 * log (2 / ρ)⌉₊` for
estimating a bounded affine form to additive error `δ` with failure probability at most `ρ`. -/
@[expose] noncomputable def affineSampleCount (B δ ρ : ℝ) : ℕ :=
  ⌈2 * B ^ 2 * δ⁻¹ ^ 2 * Real.log (2 / ρ)⌉₊

/-- Unfolding formula for `affineSampleCount`. -/
theorem affineSampleCount_def (B δ ρ : ℝ) :
    affineSampleCount B δ ρ = ⌈2 * B ^ 2 * δ⁻¹ ^ 2 * Real.log (2 / ρ)⌉₊ :=
  rfl

/-- Positivity of `affineSampleCount B δ ρ` for `1 ≤ B`, `δ ∈ (0, 1)`, and `ρ ∈ (0, 1)`. -/
theorem affineSampleCount_pos {B : ℝ} (hB : 1 ≤ B) {δ ρ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < affineSampleCount B δ ρ := by
  rw [affineSampleCount_def, Nat.ceil_pos]
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hδ0 : 0 < δ := hδ.1
  have hdiv : 1 < 2 / ρ := (one_lt_div hρ.1).mpr (by linarith [hρ.2])
  have hlog : 0 < Real.log (2 / ρ) := Real.log_pos hdiv
  positivity

private lemma two_mul_exp_neg_affineSampleCount_le {B : ℝ} (hB : 1 ≤ B) {δ ρ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    2 * Real.exp (- (affineSampleCount B δ ρ : ℝ) * δ ^ 2 / (2 * B ^ 2)) ≤ ρ := by
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hδ0 : 0 < δ := hδ.1
  have hρ0 : 0 < ρ := hρ.1
  have hceil : 2 * B ^ 2 * δ⁻¹ ^ 2 * Real.log (2 / ρ) ≤ (affineSampleCount B δ ρ : ℝ) := by
    rw [affineSampleCount_def]
    exact Nat.le_ceil _
  have hfac_pos : 0 < δ ^ 2 / (2 * B ^ 2) := by positivity
  have hlog : Real.log (2 / ρ) ≤ (affineSampleCount B δ ρ : ℝ) * δ ^ 2 / (2 * B ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hceil hfac_pos.le
    have hcancel : 2 * B ^ 2 * δ⁻¹ ^ 2 * Real.log (2 / ρ) * (δ ^ 2 / (2 * B ^ 2)) =
        Real.log (2 / ρ) := by
      field_simp [hB0.ne', hδ0.ne']
    rw [hcancel] at hmul
    simpa only [mul_div_assoc] using hmul
  have hexp_arg : - (affineSampleCount B δ ρ : ℝ) * δ ^ 2 / (2 * B ^ 2) ≤ Real.log (ρ / 2) := by
    have hneg := neg_le_neg hlog
    rw [← Real.log_inv (2 / ρ), inv_div] at hneg
    have hform : -((affineSampleCount B δ ρ : ℝ) * δ ^ 2 / (2 * B ^ 2)) =
        - (affineSampleCount B δ ρ : ℝ) * δ ^ 2 / (2 * B ^ 2) := by ring
    linarith [hform]
  calc
    2 * Real.exp (- (affineSampleCount B δ ρ : ℝ) * δ ^ 2 / (2 * B ^ 2))
        ≤ 2 * Real.exp (Real.log (ρ / 2)) := by gcongr
    _ = 2 * (ρ / 2) := by rw [Real.exp_log (by positivity)]
    _ = ρ := by ring

private lemma exists_affine_sampling_estimator_of_pos_weight
    {B : ℝ} (hB : 1 ≤ B) {δ ρ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (c : ℝ) (w : Fin N → ℝ)
    (hA : 0 < ∑ i : Fin N, |w i|) :
    ∃ (ν : Fin (affineSampleCount B δ ρ) → Measure (Fin N))
      (_ : ∀ j, IsProbabilityMeasure (ν j))
      (est : (Fin (affineSampleCount B δ ρ) → Fin N) →
        (Fin (affineSampleCount B δ ρ) → ℝ) → ℝ),
      ∀ (z : Fin N → ℝ),
        (∀ i : Fin N, z i ∈ Set.Icc (0 : ℝ) 1) →
        |c| + ∑ i : Fin N, |w i| ≤ B →
        1 - ρ ≤ (Measure.pi ν).real
          {I : Fin (affineSampleCount B δ ρ) → Fin N |
            |est I (z ∘ I) - (c + ∑ i : Fin N, w i * z i)| ≤ δ} := by
  let r : ℕ := affineSampleCount B δ ρ
  have hr_pos : 0 < r := affineSampleCount_pos hB hδ hρ
  have hr_real_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let A : ℝ := ∑ i : Fin N, |w i|
  have hsum_one : ∑ i : Fin N, ENNReal.ofReal (|w i| / A) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (abs_nonneg (w i)) hA.le),
      ← Finset.sum_div, div_self hA.ne', ENNReal.ofReal_one]
  let p : PMF (Fin N) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (|w i| / A)) hsum_one
  let μ₀ : Measure (Fin N) := p.toMeasure
  let ν : Fin r → Measure (Fin N) := fun _ ↦ μ₀
  have hν : ∀ j, IsProbabilityMeasure (ν j) := fun _ ↦ PMF.toMeasure.isProbabilityMeasure p
  let est : (Fin r → Fin N) → (Fin r → ℝ) → ℝ :=
    fun I v ↦ c + (r : ℝ)⁻¹ * ∑ j : Fin r, A * Real.sign (w (I j)) * v j
  refine ⟨ν, hν, est, fun z hz hBw ↦ ?_⟩
  let P : Measure (Fin r → Fin N) := Measure.pi ν
  let g : Fin N → ℝ := fun i ↦ A * Real.sign (w i) * z i
  let Y : Fin r → (Fin r → Fin N) → ℝ := fun j I ↦ g (I j)
  have hg_meas : Measurable g := measurable_of_countable g
  have hindep : iIndepFun Y P :=
    iIndepFun_pi (X := fun _ ↦ g) (μ := ν) (fun _ ↦ hg_meas.aemeasurable)
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ hg_meas.comp (measurable_pi_apply j)
  have hY_bdd : ∀ j, ∀ᵐ I ∂P, Y j I ∈ Set.Icc (-B) B := by
    intro j
    refine ae_of_all _ fun I ↦ ?_
    have hsign : |Real.sign (w (I j))| ≤ 1 := by
      rcases Real.sign_apply_eq (w (I j)) with h | h | h <;> norm_num [h]
    have hz01 := hz (I j)
    have hz_abs : |z (I j)| ≤ 1 := abs_le.mpr ⟨by linarith [hz01.1], hz01.2⟩
    have hA_le : A ≤ B := le_trans (le_add_of_nonneg_left (abs_nonneg c)) hBw
    have habs : |Y j I| ≤ B := by
      dsimp only [Y, g]
      rw [abs_mul, abs_mul, abs_of_pos hA]
      calc
        A * |Real.sign (w (I j))| * |z (I j)| ≤ A * 1 * 1 := by gcongr
        _ = A := by ring
        _ ≤ B := hA_le
    exact abs_le.mp habs
  have hY_mean : ∀ j : Fin r, ∫ I', Y j I' ∂P = ∑ i : Fin N, w i * z i := by
    intro j
    have hcomp : ∫ I', Y j I' ∂P = ∫ i, g i ∂μ₀ :=
      integral_comp_eval (μ := ν) (i := j) hg_meas.aestronglyMeasurable
    rw [hcomp, PMF.integral_eq_sum p g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (abs_nonneg (w i)) hA.le)]
    have hsign_abs : |w i| * Real.sign (w i) = w i := by
      obtain hn | hz0 | hp := lt_trichotomy (w i) 0
      · rw [abs_of_neg hn, Real.sign_of_neg hn]; ring
      · rw [hz0, abs_zero, Real.sign_zero, mul_zero]
      · rw [abs_of_pos hp, Real.sign_of_pos hp]; ring
    dsimp only [g]
    calc
      |w i| / A * (A * Real.sign (w i) * z i) = (A / A) * (|w i| * Real.sign (w i)) * z i := by
        ring
      _ = (|w i| * Real.sign (w i)) * z i := by rw [div_self hA.ne', one_mul]
      _ = w i * z i := by rw [hsign_abs]
  have havg_mean : (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ I', Y j I' ∂P = ∑ i : Fin N, w i * z i := by
    simp_rw [hY_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hr_real_pos.ne', one_mul]
  have hhoeff := one_sub_le_measureReal_abs_inv_mul_sum_sub_le_of_mem_Icc_symm
    hr_pos hB0 hδ.1.le hindep hY_meas hY_bdd
  have htail : 2 * Real.exp (- (r : ℝ) * δ ^ 2 / (2 * B ^ 2)) ≤ ρ :=
    two_mul_exp_neg_affineSampleCount_le hB hδ hρ
  have hest_eq : ∀ I : Fin r → Fin N,
      est I (z ∘ I) - (c + ∑ i : Fin N, w i * z i) =
        (r : ℝ)⁻¹ * ∑ j : Fin r, Y j I - (r : ℝ)⁻¹ * ∑ j : Fin r, ∫ I', Y j I' ∂P := by
    intro I
    rw [havg_mean]
    dsimp only [est, Y, g, Function.comp_apply]
    ring
  simp_rw [hest_eq]
  linarith

/-- **Sampling a bounded linear form**: for `B ≥ 1` and `δ, ρ ∈ (0, 1)`, any bounded affine
form `c + ∑ i, w i * z i` (`|c| + ∑ |w i| ≤ B`, `z i ∈ [0, 1]`) can be estimated to additive
error `δ` with probability at least `1 - ρ` by querying at most `affineSampleCount B δ ρ`
independently sampled coordinates from distributions depending only on `w`. -/
theorem exists_affine_sampling_estimator
    {B : ℝ} (hB : 1 ≤ B) {δ ρ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : ℕ, r = affineSampleCount B δ ρ ∧
      ∀ {N : ℕ} (c : ℝ) (w : Fin N → ℝ),
        ∃ (q : ℕ) (_ : q ≤ r)
          (ν : Fin q → Measure (Fin N))
          (_ : ∀ j, IsProbabilityMeasure (ν j))
          (est : (Fin q → Fin N) → (Fin q → ℝ) → ℝ),
          ∀ (z : Fin N → ℝ),
            (∀ i : Fin N, z i ∈ Set.Icc (0 : ℝ) 1) →
            |c| + ∑ i : Fin N, |w i| ≤ B →
            1 - ρ ≤ (Measure.pi ν).real
              {I : Fin q → Fin N |
                |est I (z ∘ I) - (c + ∑ i : Fin N, w i * z i)| ≤ δ} := by
  refine ⟨affineSampleCount B δ ρ, rfl, fun {N} c w ↦ ?_⟩
  by_cases hA0 : ∑ i : Fin N, |w i| = 0
  · refine ⟨0, Nat.zero_le _, Fin.elim0, fun j ↦ j.elim0, fun _ _ ↦ c, fun z _ _ ↦ ?_⟩
    have hw0 : ∀ i : Fin N, w i = 0 := by
      have habs0 : ∀ i ∈ Finset.univ, |w i| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (w i)).mp hA0
      exact fun i ↦ abs_eq_zero.mp (habs0 i (Finset.mem_univ i))
    have hsum0 : ∑ i : Fin N, w i * z i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hw0 i]
    have hset : {I : Fin 0 → Fin N |
        |(fun _ _ ↦ c) I (z ∘ I) - (c + ∑ i : Fin N, w i * z i)| ≤ δ} = Set.univ := by
      ext I
      simp [hsum0, hδ.1.le]
    have hprob : (Measure.pi (Fin.elim0 : Fin 0 → Measure (Fin N))).real Set.univ = 1 := by
      rw [measureReal_def, Measure.pi_empty_univ, ENNReal.toReal_one]
    rw [hset, hprob]
    linarith [hρ.1]
  · have hA : 0 < ∑ i : Fin N, |w i| :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)) (Ne.symm hA0)
    obtain ⟨ν, hν, est, hest⟩ :=
      exists_affine_sampling_estimator_of_pos_weight hB hδ hρ c w hA
    exact ⟨affineSampleCount B δ ρ, le_rfl, ν, hν, est, hest⟩

/-- Fixed-length variant of `exists_affine_sampling_estimator` for `NeZero N`: always uses
exactly `r = affineSampleCount B δ ρ` coordinate samples (padding with a Dirac measure when
all weights vanish). -/
theorem exists_fixed_affine_sampling_estimator
    {B : ℝ} (hB : 1 ≤ B) {δ ρ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} [NeZero N] (c : ℝ) (w : Fin N → ℝ) :
    ∃ (ν : Fin (affineSampleCount B δ ρ) → Measure (Fin N))
      (_ : ∀ j, IsProbabilityMeasure (ν j))
      (est : (Fin (affineSampleCount B δ ρ) → Fin N) →
        (Fin (affineSampleCount B δ ρ) → ℝ) → ℝ),
      ∀ (z : Fin N → ℝ),
        (∀ i : Fin N, z i ∈ Set.Icc (0 : ℝ) 1) →
        |c| + ∑ i : Fin N, |w i| ≤ B →
        1 - ρ ≤ (Measure.pi ν).real
          {I : Fin (affineSampleCount B δ ρ) → Fin N |
            |est I (z ∘ I) - (c + ∑ i : Fin N, w i * z i)| ≤ δ} := by
  by_cases hA0 : ∑ i : Fin N, |w i| = 0
  · refine ⟨fun _ ↦ Measure.dirac 0, fun _ ↦ Measure.dirac.isProbabilityMeasure,
      fun _ _ ↦ c, fun z _ _ ↦ ?_⟩
    have hw0 : ∀ i : Fin N, w i = 0 := by
      have habs0 : ∀ i ∈ Finset.univ, |w i| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (w i)).mp hA0
      exact fun i ↦ abs_eq_zero.mp (habs0 i (Finset.mem_univ i))
    have hsum0 : ∑ i : Fin N, w i * z i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hw0 i]
    have hset : {I : Fin (affineSampleCount B δ ρ) → Fin N |
        |(fun _ _ ↦ c) I (z ∘ I) - (c + ∑ i : Fin N, w i * z i)| ≤ δ} = Set.univ := by
      ext I
      simp [hsum0, hδ.1.le]
    rw [hset, probReal_univ]
    linarith [hρ.1]
  · have hA : 0 < ∑ i : Fin N, |w i| :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)) (Ne.symm hA0)
    exact exists_affine_sampling_estimator_of_pos_weight hB hδ hρ c w hA

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness instantiating `exists_affine_sampling_estimator` on `N = 4`
and `B = 2` with `c = 1 / 2`, mixed-sign weights `w = ![1 / 2, -1 / 4, 1 / 2, -1 / 4]`,
and non-binary input `z = ![1, 1 / 2, 0, 1]`. -/
theorem exists_affine_sampling_estimator_witness_four :
    ∃ (r q : ℕ) (ν : Fin q → Measure (Fin 4))
      (_ : ∀ j, IsProbabilityMeasure (ν j))
      (est : (Fin q → Fin 4) → (Fin q → ℝ) → ℝ),
      r = affineSampleCount 2 (1 / 4) (1 / 2) ∧ 0 < r ∧ q ≤ r ∧
        (1 / 2 : ℝ) ≤ (Measure.pi ν).real
          {I : Fin q → Fin 4 |
            |est I (fun j ↦ (![1, 1 / 2, 0, 1] : Fin 4 → ℝ) (I j)) - 5 / 8| ≤ 1 / 4} := by
  have hB : (1 : ℝ) ≤ 2 := by norm_num
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨r, rfl, haff⟩ := exists_affine_sampling_estimator hB hδ hρ
  let c : ℝ := 1 / 2
  let w : Fin 4 → ℝ := ![1 / 2, -1 / 4, 1 / 2, -1 / 4]
  let z : Fin 4 → ℝ := ![1, 1 / 2, 0, 1]
  obtain ⟨q, hq, ν, hν, est, hest⟩ := haff (N := 4) c w
  have hz : ∀ i : Fin 4, z i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> norm_num [z]
  have hBw : |c| + ∑ i : Fin 4, |w i| ≤ 2 := by
    norm_num [c, w, Fin.sum_univ_four]
  have hval : c + ∑ i : Fin 4, w i * z i = 5 / 8 := by
    norm_num [c, w, z, Fin.sum_univ_four]
  have hprob := hest z hz hBw
  rw [hval] at hprob
  norm_num at hprob
  exact ⟨affineSampleCount 2 (1 / 4) (1 / 2), q, ν, hν, est, rfl,
    affineSampleCount_pos hB hδ hρ, hq, hprob⟩

end ProbabilityTheory

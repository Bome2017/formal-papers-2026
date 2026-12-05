module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Birthday Estimators Are
   Uniformly Optimal for Renyi Entropy", arXiv:2610.28581 (v1),
   https://arxiv.org/abs/2610.28581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Hellinger

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# General-Space Chi-Square Hypothesis Testing Bound

Formalization of Lemma 8 of Maciej Skórski, *Birthday Estimators Are
Uniformly Optimal for Rényi Entropy* (`arXiv:2610.28581v1`) on arbitrary probability spaces,
together with finite-space $\chi^2$-divergence evaluation identities.

## Main declarations

- General measurable spaces:
  - `Papers.arxiv_2610_28581.measure_sq_le_one_add_chiSqDiv_mul`: Cauchy–Schwarz inequality
    $Q(A)^2 \le (1 + \chi^2(Q \Vert P)) P(A)$ in `[0, ∞]` for `Q ≪ P`.
  - `Papers.arxiv_2610_28581.measureReal_sq_le_one_add_chiSqDiv_mul`: real-valued Cauchy–Schwarz
    inequality for any set `A` when `InformationTheory.chiSqDiv Q P ≠ ∞`.
  - `Papers.arxiv_2610_28581.ofReal_chiSq_testing_bound_event`: unconditional `[0, ∞]` testing
    bound $\mathrm{ofReal}((1 - \delta)^2 / \delta) \le 1 + \chi^2(Q \Vert P)$ on any probability
    space.
  - `Papers.arxiv_2610_28581.chiSq_testing_bound_event`,
    `Papers.arxiv_2610_28581.chiSq_testing_bound_test_of_ge`, and
    `Papers.arxiv_2610_28581.chiSq_testing_bound_test`: real-valued $\chi^2$ testing lower
    bound $(1 - \delta)^2 / \delta \le 1 + \chi^2(Q \Vert P)$ on arbitrary probability spaces
    under the finiteness guard `InformationTheory.chiSqDiv Q P ≠ ∞`.
- Finite measurable spaces:
  - `Papers.arxiv_2610_28581.chiSqDiv_ne_top_of_forall_singleton_ne_zero`,
    `Papers.arxiv_2610_28581.chiSqDiv_toReal_eq_sum`,
    `Papers.arxiv_2610_28581.one_add_chiSqDiv_toReal_eq_sum`,
    `Papers.arxiv_2610_28581.sq_measureReal_le_one_add_chiSqDiv_mul`,
    `Papers.arxiv_2610_28581.chiSq_testing_bound_event_of_finite`, and
    `Papers.arxiv_2610_28581.chiSq_testing_bound_test_of_finite`: finite-space singleton
    formulas and specializations when $P$ charges every singleton.

## Source correspondence

In `main.tex`:
- Section 4.2, Lemma 8 (`\label{lemma:testing}`, lines 493–501):
  `measure_sq_le_one_add_chiSqDiv_mul`, `measureReal_sq_le_one_add_chiSqDiv_mul`,
  `ofReal_chiSq_testing_bound_event`, `chiSq_testing_bound_event`,
  `chiSq_testing_bound_test_of_ge`, `chiSq_testing_bound_test`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2610_28581

/-! ### General-space Cauchy–Schwarz and chi-square testing bounds (Lemma 8) -/

/-- General Cauchy–Schwarz event inequality in `ℝ≥0∞`: for probability measures $Q \ll P$ on an
arbitrary measurable space and measurable $A$, $Q(A)^2 \le (1 + \chi^2(Q \Vert P)) P(A)$. -/
theorem measure_sq_le_one_add_chiSqDiv_mul {Ω : Type*} [MeasurableSpace Ω]
    (Q P : Measure Ω) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hQac : Q ≪ P) {A : Set Ω} (hA : MeasurableSet A) :
    (Q A) ^ 2 ≤ (1 + InformationTheory.chiSqDiv Q P) * P A := by
  let f : Ω → ℝ≥0∞ := fun x ↦ (Q.rnDeriv P x) ^ (2 : ℝ)
  let g : Ω → ℝ≥0∞ := A.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf_meas : AEMeasurable f P := ((Measure.measurable_rnDeriv Q P).pow_const 2).aemeasurable
  have hg_meas : AEMeasurable g P := (measurable_const.indicator hA).aemeasurable
  have hQ_eq : Q A = ∫⁻ x, f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ) ∂P := by
    rw [← Measure.setLIntegral_rnDeriv' hQac hA, ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    have hf_half : f x ^ (1 / 2 : ℝ) = Q.rnDeriv P x := by
      dsimp only [f]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
    have hg_half : g x ^ (1 / 2 : ℝ) = g x := by
      dsimp only [g]
      by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx]
    rw [hf_half, hg_half]
    by_cases hx : x ∈ A <;> simp [g, hx]
  have hCS : Q A ≤ (∫⁻ x, f x ∂P) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ∂P) ^ (1 / 2 : ℝ) := by
    rw [hQ_eq]
    exact ENNReal.lintegral_mul_norm_pow_le hf_meas hg_meas
      (by norm_num) (by norm_num) (by norm_num)
  have hf_int : ∫⁻ x, f x ∂P = 1 + InformationTheory.chiSqDiv Q P := by
    change ∫⁻ x, Q.rnDeriv P x ^ (2 : ℝ) ∂P = 1 + InformationTheory.chiSqDiv Q P
    rw [← InformationTheory.hellingerIntegral_of_one_lt_of_ac one_lt_two hQac,
      InformationTheory.hellingerIntegral_two_eq_chiSqDiv_add_one, add_comm]
  have hg_int : ∫⁻ x, g x ∂P = P A := by
    dsimp only [g]
    rw [lintegral_indicator hA, setLIntegral_const, one_mul]
  rw [hf_int, hg_int] at hCS
  refine (pow_le_pow_left' hCS 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- Real-valued Cauchy–Schwarz event inequality on an arbitrary measurable space: when
$\chi^2(Q \Vert P) < \infty$, $Q(A)^2 \le (1 + \chi^2(Q \Vert P)) P(A)$ for any set $A$. -/
theorem measureReal_sq_le_one_add_chiSqDiv_mul {Ω : Type*} [MeasurableSpace Ω]
    (Q P : Measure Ω) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hfin : InformationTheory.chiSqDiv Q P ≠ ∞) (A : Set Ω) :
    (Q.real A) ^ 2 ≤ (1 + (InformationTheory.chiSqDiv Q P).toReal) * P.real A := by
  have hQac : Q ≪ P := by
    by_contra hnac
    exact hfin (InformationTheory.chiSqDiv_of_not_ac hnac)
  let S : Set Ω := toMeasurable P A
  have hS : MeasurableSet S := measurableSet_toMeasurable P A
  have hAS : A ⊆ S := subset_toMeasurable P A
  have hPS : P S = P A := measure_toMeasurable A
  have hbound : (Q A) ^ 2 ≤ (1 + InformationTheory.chiSqDiv Q P) * P A :=
    (pow_le_pow_left' (measure_mono hAS) 2).trans
      ((measure_sq_le_one_add_chiSqDiv_mul Q P hQac hS).trans_eq (by rw [hPS]))
  have htop : (1 + InformationTheory.chiSqDiv Q P) * P A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hfin⟩) (measure_ne_top P A)
  have hreal := (ENNReal.toReal_le_toReal (ENNReal.pow_ne_top (measure_ne_top Q A)) htop).mpr hbound
  simpa only [Measure.real, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.one_ne_top hfin, ENNReal.toReal_one] using hreal

/-- Extended-nonnegative (`ℝ≥0∞`) **$\chi^2$ testing bound** on an arbitrary probability space: if
$P(T^c) \le \delta$ and $Q(T^c) \ge 1 - \delta$ for $0 < \delta \le 1$, then
$\mathrm{ofReal}((1 - \delta)^2 / \delta) \le 1 + \chi^2(Q \Vert P)$. -/
theorem ofReal_chiSq_testing_bound_event {Ω : Type*} [MeasurableSpace Ω]
    {Q P : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {T : Set Ω} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hPT : P.real Tᶜ ≤ δ) (hQT : 1 - δ ≤ Q.real Tᶜ) :
    ENNReal.ofReal ((1 - δ) ^ 2 / δ) ≤ 1 + InformationTheory.chiSqDiv Q P := by
  by_cases hQac : Q ≪ P
  · let S : Set Ω := toMeasurable P Tᶜ
    have hS : MeasurableSet S := measurableSet_toMeasurable P Tᶜ
    have hTS : Tᶜ ⊆ S := subset_toMeasurable P Tᶜ
    have hPS : P S = P Tᶜ := measure_toMeasurable Tᶜ
    have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    have hQS_ge : ENNReal.ofReal (1 - δ) ≤ Q S := by
      have h1 : ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (Q.real Tᶜ) :=
        ENNReal.ofReal_le_ofReal hQT
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top Q Tᶜ)] at h1
      exact h1.trans (measure_mono hTS)
    have hPT_le : P Tᶜ ≤ ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P Tᶜ)]
      exact ENNReal.ofReal_le_ofReal hPT
    have hsq : ENNReal.ofReal ((1 - δ) ^ 2) ≤
        (1 + InformationTheory.chiSqDiv Q P) * ENNReal.ofReal δ :=
      calc
        ENNReal.ofReal ((1 - δ) ^ 2)
          = (ENNReal.ofReal (1 - δ)) ^ 2 := by rw [sq, ENNReal.ofReal_mul h1δ_nn, sq]
        _ ≤ (Q S) ^ 2 := pow_le_pow_left' hQS_ge 2
        _ ≤ (1 + InformationTheory.chiSqDiv Q P) * P S :=
          measure_sq_le_one_add_chiSqDiv_mul Q P hQac hS
        _ = (1 + InformationTheory.chiSqDiv Q P) * P Tᶜ := by rw [hPS]
        _ ≤ (1 + InformationTheory.chiSqDiv Q P) * ENNReal.ofReal δ :=
          mul_le_mul_right hPT_le _
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_inv_of_pos hδ0]
    exact (ENNReal.mul_inv_le_iff (ENNReal.ofReal_pos.mpr hδ0).ne' ENNReal.ofReal_ne_top).mpr hsq
  · rw [InformationTheory.chiSqDiv_of_not_ac hQac, add_top]
    exact le_top

/-- **$\chi^2$ testing bound (event form)** on an arbitrary probability space: if
$\chi^2(Q \Vert P) < \infty$, $P(T^c) \le \delta$, and $Q(T^c) \ge 1 - \delta$ for
$0 < \delta \le 1$, then $(1 - \delta)^2 / \delta \le 1 + \chi^2(Q \Vert P)$. -/
theorem chiSq_testing_bound_event {Ω : Type*} [MeasurableSpace Ω]
    {Q P : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hfin : InformationTheory.chiSqDiv Q P ≠ ∞) {T : Set Ω} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hPT : P.real Tᶜ ≤ δ) (hQT : 1 - δ ≤ Q.real Tᶜ) :
    (1 - δ) ^ 2 / δ ≤ 1 + (InformationTheory.chiSqDiv Q P).toReal := by
  have h := ofReal_chiSq_testing_bound_event (T := T) hδ0 hδ1 hPT hQT
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg zero_le_one ENNReal.toReal_nonneg)).mp h

/-- **$\chi^2$ testing bound (test-function form with rejection probability lower bound)** on an
arbitrary probability space: for any $\phi : \Omega \to \mathbb{R}$ and $0 < \delta \le 1$, if
$\chi^2(Q \Vert P) < \infty$, $P(\phi = 1) \le \delta$, and $Q(\phi = 1) \ge 1 - \delta$, then
$(1 - \delta)^2 / \delta \le 1 + \chi^2(Q \Vert P)$. -/
theorem chiSq_testing_bound_test_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {Q P : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hfin : InformationTheory.chiSqDiv Q P ≠ ∞) {φ : Ω → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hPφ : P.real {ω | φ ω = 1} ≤ δ)
    (hQφ : 1 - δ ≤ Q.real {ω | φ ω = 1}) :
    (1 - δ) ^ 2 / δ ≤ 1 + (InformationTheory.chiSqDiv Q P).toReal := by
  simpa only [compl_compl] using
    chiSq_testing_bound_event hfin hδ0 hδ1 (T := {ω | φ ω = 1}ᶜ)
      (by simpa only [compl_compl] using hPφ) (by simpa only [compl_compl] using hQφ)

/-- **$\chi^2$ testing bound (binary test-function form)** on an arbitrary probability space: for
any measurable $\{0, 1\}$-valued test $\phi : \Omega \to \mathbb{R}$ and $0 < \delta \le 1$, if
$\chi^2(Q \Vert P) < \infty$, $P(\phi = 1) \le \delta$, and $Q(\phi = 0) \le \delta$, then
$(1 - \delta)^2 / \delta \le 1 + \chi^2(Q \Vert P)$. -/
theorem chiSq_testing_bound_test {Ω : Type*} [MeasurableSpace Ω]
    {Q P : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hfin : InformationTheory.chiSqDiv Q P ≠ ∞) {φ : Ω → ℝ} {δ : ℝ}
    (hφ_meas : MeasurableSet {ω : Ω | φ ω = 1})
    (hφ : ∀ ω : Ω, φ ω = 0 ∨ φ ω = 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hPφ : P.real {ω | φ ω = 1} ≤ δ) (hQφ : Q.real {ω | φ ω = 0} ≤ δ) :
    (1 - δ) ^ 2 / δ ≤ 1 + (InformationTheory.chiSqDiv Q P).toReal := by
  refine chiSq_testing_bound_test_of_ge hfin hδ0 hδ1 hPφ ?_
  have hcompl : ({ω : Ω | φ ω = 1}ᶜ : Set Ω) = {ω : Ω | φ ω = 0} := by
    ext ω; rcases hφ ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hprob := probReal_compl_eq_one_sub (μ := Q) (s := {ω : Ω | φ ω = 1}) hφ_meas
  rw [hcompl] at hprob; linarith

/-! ### Finite-space chi-square formulas and specializations -/

/-- On a finite measurable space where $P$ charges every singleton, `InformationTheory.chiSqDiv Q P`
is finite. -/
theorem chiSqDiv_ne_top_of_forall_singleton_ne_zero {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) {P : Measure Ω} [IsFiniteMeasure P]
    (hP : ∀ ω : Ω, P {ω} ≠ 0) :
    InformationTheory.chiSqDiv Q P ≠ ∞ := by
  cases nonempty_fintype Ω
  have hac : Q ≪ P := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hP
  rw [InformationTheory.chiSqDiv_of_ac hac, lintegral_fintype]
  exact (ENNReal.sum_lt_top.mpr fun ω _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P {ω})).ne

/-- Finite-space singleton-mass formula for `(InformationTheory.chiSqDiv Q P).toReal` when $P$
charges every singleton. -/
theorem chiSqDiv_toReal_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) {P : Measure Ω} [IsFiniteMeasure P]
    (hP : ∀ ω : Ω, P {ω} ≠ 0) :
    (InformationTheory.chiSqDiv Q P).toReal =
      ∑ ω : Ω, (Q.real {ω} / P.real {ω} - 1) ^ 2 * P.real {ω} := by
  have hac : Q ≪ P := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hP
  rw [InformationTheory.chiSqDiv_of_ac hac, lintegral_fintype,
    ENNReal.toReal_sum fun ω _ ↦
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P {ω})).ne]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    Measure.rnDeriv_eq_measure_singleton_div (hP ω) (measure_ne_top P {ω}),
    ENNReal.toReal_div]
  rfl

/-- For probability measures $P, Q$ on a finite measurable space with $P(\{\omega\}) \ne 0$ for all
$\omega$, $1 + \chi^2(Q \Vert P) = \sum_\omega Q(\{\omega\})^2 / P(\{\omega\})$. -/
theorem one_add_chiSqDiv_toReal_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q P : Measure Ω) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hP : ∀ ω : Ω, P {ω} ≠ 0) :
    1 + (InformationTheory.chiSqDiv Q P).toReal =
      ∑ ω : Ω, (Q.real {ω}) ^ 2 / P.real {ω} := by
  rw [chiSqDiv_toReal_eq_sum Q hP]
  have hterm : ∀ ω : Ω,
      (Q.real {ω} / P.real {ω} - 1) ^ 2 * P.real {ω} =
        (Q.real {ω}) ^ 2 / P.real {ω} - 2 * Q.real {ω} + P.real {ω} := fun ω ↦ by
    have hPω : P.real {ω} ≠ 0 := (ENNReal.toReal_pos (hP ω) (measure_ne_top P {ω})).ne'
    field_simp [hPω]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hQ_sum : ∑ ω : Ω, Q.real {ω} = 1 := by
    simp [sum_measureReal_singleton (μ := Q) (s := Finset.univ)]
  have hP_sum : ∑ ω : Ω, P.real {ω} = 1 := by
    simp [sum_measureReal_singleton (μ := P) (s := Finset.univ)]
  rw [hQ_sum, hP_sum]; ring

/-- Cauchy–Schwarz event inequality $Q(A)^2 \le (1 + \chi^2(Q \Vert P)) P(A)$ on a finite
measurable space where $P$ charges every singleton. -/
theorem sq_measureReal_le_one_add_chiSqDiv_mul {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q P : Measure Ω) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hP : ∀ ω : Ω, P {ω} ≠ 0) (A : Set Ω) :
    (Q.real A) ^ 2 ≤ (1 + (InformationTheory.chiSqDiv Q P).toReal) * P.real A :=
  measureReal_sq_le_one_add_chiSqDiv_mul Q P
    (chiSqDiv_ne_top_of_forall_singleton_ne_zero Q hP) A

/-- Finite-space specialization of `chiSq_testing_bound_event` when $P$ charges every singleton. -/
theorem chiSq_testing_bound_event_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {Q P : Measure Ω} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hP : ∀ ω : Ω, P {ω} ≠ 0) {T : Set Ω} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hPT : P.real Tᶜ ≤ δ) (hQT : 1 - δ ≤ Q.real Tᶜ) :
    (1 - δ) ^ 2 / δ ≤ 1 + (InformationTheory.chiSqDiv Q P).toReal :=
  chiSq_testing_bound_event (chiSqDiv_ne_top_of_forall_singleton_ne_zero Q hP)
    hδ0 hδ1 hPT hQT

/-- Finite-space specialization of `chiSq_testing_bound_test` when $P$ charges every singleton. -/
theorem chiSq_testing_bound_test_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {Q P : Measure Ω} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hP : ∀ ω : Ω, P {ω} ≠ 0) {φ : Ω → ℝ} {δ : ℝ}
    (hφ : ∀ ω : Ω, φ ω = 0 ∨ φ ω = 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hPφ : P.real {ω | φ ω = 1} ≤ δ) (hQφ : Q.real {ω | φ ω = 0} ≤ δ) :
    (1 - δ) ^ 2 / δ ≤ 1 + (InformationTheory.chiSqDiv Q P).toReal :=
  chiSq_testing_bound_test (chiSqDiv_ne_top_of_forall_singleton_ne_zero Q hP)
    MeasurableSet.of_discrete hφ hδ0 hδ1 hPφ hQφ

end Papers.arxiv_2610_28581

end

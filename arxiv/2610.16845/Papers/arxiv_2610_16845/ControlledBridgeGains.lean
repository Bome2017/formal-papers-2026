module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.ControlledBridgeMatrix
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Controlled Study Bridge: Selection Gains, Cancellation, and Joint Satisfiability

Formalization of selection gains, intercept--rare cancellation, paired 4-term accounting, and
joint satisfiability (`sec:theory-bridge` lines 624–734, `sec:empirical-methods` lines 2261–2449
of `arXiv:2610.16845v1`) under standard Lean axioms (re-exporting `ControlledBridgeMatrix`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix

/-! ### 5. Selection Gains, Adaptation Gain, Per-Run Gap & Cancellation (`main.tex:2261-2426`) -/

section GainsAndCancellation

private lemma integrable_finset_inf' {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Finset α) (hA : A.Nonempty) (r : α → Ω → ℝ)
    (hr : ∀ a ∈ A, Integrable (r a) P) :
    Integrable (fun ω ↦ A.inf' hA fun a ↦ r a ω) P := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
      have ha : a ∈ ({a} : Finset α) := Finset.mem_singleton_self a
      simpa using hr a ha
  | cons a s has hs ih =>
      have ha : a ∈ Finset.cons a s has := Finset.mem_cons_self a s
      have hrs : ∀ b ∈ s, Integrable (r b) P := fun b hb ↦ hr b (Finset.mem_cons_of_mem hb)
      have hmin : (fun ω ↦ (Finset.cons a s has).inf' ⟨a, ha⟩ fun x ↦ r x ω) =
          fun ω ↦ (r a ω) ⊓ (s.inf' hs fun x ↦ r x ω) := by
        ext ω
        exact Finset.inf'_cons hs (fun x ↦ r x ω)
      rw [hmin]
      exact (hr a ha).inf (ih hrs)

/-- Empirical selection gain `G_s(D) = r_R(f_{D,s,cal}) - r_R(f_{D,s,sel})`
(`main.tex:2261-2265`). -/
def empiricalSelectionGain {Ω : Type*} (rCal rSel : Ω → ℝ) (ω : Ω) : ℝ :=
  rCal ω - rSel ω

lemma empiricalSelectionGain_def {Ω : Type*} (rCal rSel : Ω → ℝ) :
    empiricalSelectionGain rCal rSel = fun ω ↦ rCal ω - rSel ω := by rfl

@[simp]
lemma empiricalSelectionGain_apply {Ω : Type*} (rCal rSel : Ω → ℝ) (ω : Ω) :
    empiricalSelectionGain rCal rSel ω = rCal ω - rSel ω := by rfl

/-- Exact-risk selection including the calibrated candidate has nonnegative gain on every run
(`main.tex:2270-2271`). -/
theorem empiricalSelectionGain_nonneg {α Ω : Type*} (A : Finset α) (hA : A.Nonempty)
    (r : α → Ω → ℝ) {cal : α} (hcal : cal ∈ A) (ω : Ω) :
    0 ≤ empiricalSelectionGain (r cal) (fun ω' ↦ A.inf' hA fun a ↦ r a ω') ω := by
  rw [empiricalSelectionGain_apply, sub_nonneg]
  exact Finset.inf'_le (fun a ↦ r a ω) hcal

/-- Theoretical adaptation gain `A_s = min_{a ∈ A} E[r_a] - E[min_{a ∈ A} r_a]`
(`main.tex:2274-2279`). -/
noncomputable def theoreticalAdaptationGain {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Finset α) (hA : A.Nonempty) (r : α → Ω → ℝ) : ℝ :=
  (A.inf' hA fun a ↦ ∫ ω, r a ω ∂P) - ∫ ω, (A.inf' hA fun a ↦ r a ω) ∂P

lemma theoreticalAdaptationGain_def {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Finset α) (hA : A.Nonempty) (r : α → Ω → ℝ) :
    theoreticalAdaptationGain P A hA r =
      (A.inf' hA fun a ↦ ∫ ω, r a ω ∂P) - ∫ ω, (A.inf' hA fun a ↦ r a ω) ∂P := by rfl

/-- Nonnegativity of `theoreticalAdaptationGain` (`main.tex:2184-2187, 2274-2279`). -/
theorem theoreticalAdaptationGain_nonneg {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Finset α) (hA : A.Nonempty) (r : α → Ω → ℝ)
    (hr : ∀ a ∈ A, Integrable (r a) P) :
    0 ≤ theoreticalAdaptationGain P A hA r := by
  rw [theoreticalAdaptationGain_def, sub_nonneg]
  exact expected_min_risk_le_min_expected_risk P A hA r hr

/-- Decomposition of mean empirical selection gain into adaptation gain plus calibration
suboptimality (`main.tex:2280-2286`). -/
theorem integral_empiricalSelectionGain_eq {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Finset α) (hA : A.Nonempty) (r : α → Ω → ℝ)
    (hr : ∀ a ∈ A, Integrable (r a) P) {cal : α} (hcal : cal ∈ A) :
    ∫ ω, empiricalSelectionGain (r cal) (fun ω' ↦ A.inf' hA fun a ↦ r a ω') ω ∂P =
      theoreticalAdaptationGain P A hA r +
        ((∫ ω, r cal ω ∂P) - A.inf' hA fun a ↦ ∫ ω, r a ω ∂P) := by
  have hint_inf : Integrable (fun ω ↦ A.inf' hA fun a ↦ r a ω) P :=
    integrable_finset_inf' P A hA r hr
  rw [empiricalSelectionGain_def, integral_sub (hr cal hcal) hint_inf,
    theoreticalAdaptationGain_def]
  ring

/-- Nonnegativity of the calibration suboptimality term `E[r_cal] - min_{a ∈ A} E[r_a]`. -/
theorem calibrationSuboptimality_nonneg {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Finset α) (hA : A.Nonempty) (r : α → Ω → ℝ)
    {cal : α} (hcal : cal ∈ A) :
    0 ≤ (∫ ω, r cal ω ∂P) - A.inf' hA fun a ↦ ∫ ω, r a ω ∂P :=
  sub_nonneg.mpr (Finset.inf'_le (fun a ↦ ∫ ω, r a ω ∂P) hcal)

/-- Per-run SD-minus-U gap identity (`main.tex:2332-2336`):
`gap_sel(D) = gap_cal(D) + G_U(D) - G_SD(D)`. -/
theorem per_run_gap_identity {Ω : Type*} (rU_cal rU_sel rSD_cal rSD_sel : Ω → ℝ) (ω : Ω) :
    (rSD_sel ω - rU_sel ω) =
      (rSD_cal ω - rU_cal ω) +
        empiricalSelectionGain rU_cal rU_sel ω -
        empiricalSelectionGain rSD_cal rSD_sel ω := by
  simp only [empiricalSelectionGain_apply]
  ring

/-- Expected SD-minus-U gap identity over training runs (`main.tex:2332-2337`). -/
theorem integral_per_run_gap_identity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {rU_cal rU_sel rSD_cal rSD_sel : Ω → ℝ}
    (hUc : Integrable rU_cal P) (hUs : Integrable rU_sel P)
    (hSc : Integrable rSD_cal P) (hSs : Integrable rSD_sel P) :
    ∫ ω, (rSD_sel ω - rU_sel ω) ∂P =
      (∫ ω, (rSD_cal ω - rU_cal ω) ∂P) +
        (∫ ω, empiricalSelectionGain rU_cal rU_sel ω ∂P) -
        (∫ ω, empiricalSelectionGain rSD_cal rSD_sel ω ∂P) := by
  rw [empiricalSelectionGain_def, empiricalSelectionGain_def, integral_sub hSs hUs,
    integral_sub hSc hUc, integral_sub hUc hUs, integral_sub hSc hSs]
  ring

/-- Pooled intercept--rare cancellation fraction `-E[a d] / E[(a² + d²) / 2]`
(`main.tex:2384-2386`). -/
noncomputable def pooledCancellationFraction {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a d : Ω → ℝ) : ℝ :=
  -(∫ ω, a ω * d ω ∂P) / ∫ ω, (a ω ^ 2 + d ω ^ 2) / 2 ∂P

lemma pooledCancellationFraction_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a d : Ω → ℝ) :
    pooledCancellationFraction P a d =
      -(∫ ω, a ω * d ω ∂P) / ∫ ω, (a ω ^ 2 + d ω ^ 2) / 2 ∂P := by rfl

private lemma integrable_sq_add_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a d : Ω → ℝ} (ha : MemLp a 2 P) (hd : MemLp d 2 P) :
    Integrable (fun ω ↦ (a ω ^ 2 + d ω ^ 2) / 2) P := by
  have ha2 := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  have hd2 := (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd
  exact (ha2.add hd2).div_const 2

private lemma integral_add_sq_half_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a d : Ω → ℝ} (ha : MemLp a 2 P) (hd : MemLp d 2 P) :
    ∫ ω, (a ω + d ω) ^ 2 / 2 ∂P =
      (∫ ω, (a ω ^ 2 + d ω ^ 2) / 2 ∂P) + ∫ ω, a ω * d ω ∂P := by
  have h1 := integrable_sq_add_half ha hd
  have h2 : Integrable (fun ω ↦ a ω * d ω) P := ha.integrable_mul hd
  have heq : (fun ω ↦ (a ω + d ω) ^ 2 / 2) =
      fun ω ↦ (a ω ^ 2 + d ω ^ 2) / 2 + a ω * d ω := by
    ext ω; ring
  rw [heq, integral_add h1 h2]

/-- The pooled cancellation fraction is at most `1` (`main.tex:2385`). -/
theorem pooledCancellationFraction_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {a d : Ω → ℝ} (ha : MemLp a 2 P) (hd : MemLp d 2 P)
    (hpos : 0 < ∫ ω, (a ω ^ 2 + d ω ^ 2) / 2 ∂P) :
    pooledCancellationFraction P a d ≤ 1 := by
  rw [pooledCancellationFraction_def, div_le_one hpos]
  have hnn : 0 ≤ ∫ ω, (a ω + d ω) ^ 2 / 2 ∂P := integral_nonneg fun ω ↦ by positivity
  rw [integral_add_sq_half_eq ha hd] at hnn
  linarith

/-- Complete cancellation (`pooledCancellationFraction = 1`) holds iff `E[(a + d)²] = 0`
(`main.tex:2385-2386`). -/
theorem pooledCancellationFraction_eq_one_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {a d : Ω → ℝ} (ha : MemLp a 2 P) (hd : MemLp d 2 P)
    (hpos : 0 < ∫ ω, (a ω ^ 2 + d ω ^ 2) / 2 ∂P) :
    pooledCancellationFraction P a d = 1 ↔ ∫ ω, (a ω + d ω) ^ 2 ∂P = 0 := by
  rw [pooledCancellationFraction_def, div_eq_one_iff_eq hpos.ne']
  have hsq : ∫ ω, (a ω + d ω) ^ 2 / 2 ∂P = (∫ ω, (a ω + d ω) ^ 2 ∂P) / 2 :=
    integral_div 2 _
  rw [integral_add_sq_half_eq ha hd] at hsq
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Complete cancellation (`pooledCancellationFraction = 1`) holds iff `a + d = 0` a.e. -/
theorem pooledCancellationFraction_eq_one_iff_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {a d : Ω → ℝ} (ha : MemLp a 2 P) (hd : MemLp d 2 P)
    (hpos : 0 < ∫ ω, (a ω ^ 2 + d ω ^ 2) / 2 ∂P) :
    pooledCancellationFraction P a d = 1 ↔ (fun ω ↦ a ω + d ω) =ᵐ[P] 0 := by
  rw [pooledCancellationFraction_eq_one_iff P ha hd hpos]
  have had_sq : Integrable (fun ω ↦ (a ω + d ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq (ha.add hd).aestronglyMeasurable).mp (ha.add hd)
  rw [integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _) had_sq]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    simpa [sq_eq_zero_iff] using hω
  · intro h
    filter_upwards [h] with ω hω
    simp [hω]

/-- Exact variance-reduction identity (`main.tex:2385-2388`):
`E[(a + d)² / 2] = (1 - pooledCancellationFraction P a d) * E[(a² + d²) / 2]`. -/
theorem integral_add_sq_half_eq_cancellation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {a d : Ω → ℝ} (ha : MemLp a 2 P) (hd : MemLp d 2 P) :
    ∫ ω, (a ω + d ω) ^ 2 / 2 ∂P =
      (1 - pooledCancellationFraction P a d) * ∫ ω, (a ω ^ 2 + d ω ^ 2) / 2 ∂P := by
  let D : ℝ := ∫ ω, (a ω ^ 2 + d ω ^ 2) / 2 ∂P
  have hD_nonneg : 0 ≤ D := integral_nonneg fun ω ↦ by positivity
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hDpos
  · have hD0' : ∫ ω, (a ω ^ 2 + d ω ^ 2) / 2 ∂P = 0 := hD0.symm
    have hnn : 0 ≤ᵐ[P] fun ω ↦ (a ω ^ 2 + d ω ^ 2) / 2 :=
      Filter.Eventually.of_forall fun ω ↦ by positivity
    have hae0 : (fun ω ↦ (a ω ^ 2 + d ω ^ 2) / 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_sq_add_half ha hd)).mp hD0'
    have had0 : (fun ω ↦ (a ω + d ω) ^ 2 / 2) =ᵐ[P] 0 := by
      filter_upwards [hae0] with ω hω
      simp only [Pi.zero_apply] at hω
      have hsum0 : a ω ^ 2 + d ω ^ 2 = 0 := by linarith
      have ha0 : a ω = 0 := by nlinarith [sq_nonneg (a ω), sq_nonneg (d ω)]
      have hd0 : d ω = 0 := by nlinarith [sq_nonneg (a ω), sq_nonneg (d ω)]
      simp [ha0, hd0]
    have h0 : ∫ ω, (a ω + d ω) ^ 2 / 2 ∂P = 0 := by
      rw [integral_congr_ae had0]; simp only [Pi.zero_apply, integral_zero]
    rw [h0, hD0', mul_zero]
  · rw [pooledCancellationFraction_def, integral_add_sq_half_eq ha hd]
    change D + ∫ ω, a ω * d ω ∂P = (1 - -(∫ ω, a ω * d ω ∂P) / D) * D
    field_simp [hDpos.ne']
    ring

/-- Per-run paired 4-term accounting identity (`main.tex:2414-2420`) separating the SD-minus-U
gap into common, intercept, rare, and cross contributions. -/
theorem paired_four_term_gap_accounting {Ω : Type*}
    (eCS aS dS eCU aU dU : Ω → ℝ) (ω : Ω) :
    let rS := fun x ↦ eCS x ^ 2 / 8 + aS x ^ 2 / 2 + dS x ^ 2 / 2 + aS x * dS x
    let rU := fun x ↦ eCU x ^ 2 / 8 + aU x ^ 2 / 2 + dU x ^ 2 / 2 + aU x * dU x
    rS ω - rU ω =
      (eCS ω ^ 2 / 8 - eCU ω ^ 2 / 8) +
        (aS ω ^ 2 / 2 - aU ω ^ 2 / 2) +
        (dS ω ^ 2 / 2 - dU ω ^ 2 / 2) +
        (aS ω * dS ω - aU ω * dU ω) := by
  ring

/-- Mean paired 4-term accounting identity (`main.tex:2414-2420`). -/
theorem integral_paired_four_term_gap_accounting {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {eCS aS dS eCU aU dU : Ω → ℝ}
    (heCS : MemLp eCS 2 P) (haS : MemLp aS 2 P) (hdS : MemLp dS 2 P)
    (heCU : MemLp eCU 2 P) (haU : MemLp aU 2 P) (hdU : MemLp dU 2 P) :
    let rS : Ω → ℝ := fun ω ↦ eCS ω ^ 2 / 8 + aS ω ^ 2 / 2 + dS ω ^ 2 / 2 + aS ω * dS ω
    let rU : Ω → ℝ := fun ω ↦ eCU ω ^ 2 / 8 + aU ω ^ 2 / 2 + dU ω ^ 2 / 2 + aU ω * dU ω
    ∫ ω, (rS ω - rU ω) ∂P =
      (∫ ω, (eCS ω ^ 2 / 8 - eCU ω ^ 2 / 8) ∂P) +
        (∫ ω, (aS ω ^ 2 / 2 - aU ω ^ 2 / 2) ∂P) +
        (∫ ω, (dS ω ^ 2 / 2 - dU ω ^ 2 / 2) ∂P) +
        (∫ ω, (aS ω * dS ω - aU ω * dU ω) ∂P) := by
  let f1 : Ω → ℝ := fun ω ↦ eCS ω ^ 2 / 8 - eCU ω ^ 2 / 8
  let f2 : Ω → ℝ := fun ω ↦ aS ω ^ 2 / 2 - aU ω ^ 2 / 2
  let f3 : Ω → ℝ := fun ω ↦ dS ω ^ 2 / 2 - dU ω ^ 2 / 2
  let f4 : Ω → ℝ := fun ω ↦ aS ω * dS ω - aU ω * dU ω
  have h1 : Integrable f1 P :=
    ((memLp_two_iff_integrable_sq heCS.aestronglyMeasurable).mp heCS |>.div_const 8).sub
      ((memLp_two_iff_integrable_sq heCU.aestronglyMeasurable).mp heCU |>.div_const 8)
  have h2 : Integrable f2 P :=
    ((memLp_two_iff_integrable_sq haS.aestronglyMeasurable).mp haS |>.div_const 2).sub
      ((memLp_two_iff_integrable_sq haU.aestronglyMeasurable).mp haU |>.div_const 2)
  have h3 : Integrable f3 P :=
    ((memLp_two_iff_integrable_sq hdS.aestronglyMeasurable).mp hdS |>.div_const 2).sub
      ((memLp_two_iff_integrable_sq hdU.aestronglyMeasurable).mp hdU |>.div_const 2)
  have h4 : Integrable f4 P := (haS.integrable_mul hdS).sub (haU.integrable_mul hdU)
  have heq :
      (fun ω ↦ (eCS ω ^ 2 / 8 + aS ω ^ 2 / 2 + dS ω ^ 2 / 2 + aS ω * dS ω) -
        (eCU ω ^ 2 / 8 + aU ω ^ 2 / 2 + dU ω ^ 2 / 2 + aU ω * dU ω)) =
      fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω :=
    funext fun ω ↦ by dsimp [f1, f2, f3, f4]; ring
  dsimp only
  have h12 : ∫ ω, (f1 ω + f2 ω) ∂P = ∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P := integral_add h1 h2
  have h123 : ∫ ω, (f1 ω + f2 ω + f3 ω) ∂P = ∫ ω, (f1 ω + f2 ω) ∂P + ∫ ω, f3 ω ∂P :=
    integral_add (h1.add h2) h3
  have h1234 : ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω) ∂P =
      ∫ ω, (f1 ω + f2 ω + f3 ω) ∂P + ∫ ω, f4 ω ∂P :=
    integral_add ((h1.add h2).add h3) h4
  rw [heq, h1234, h123, h12]

end GainsAndCancellation

/-! ### 6. Joint-Satisfiability Check (`n = 3` Fitted-Intercept Model) -/

section NonVacuity

/-- Three-dimensional augmented centered-rescaled feature vector `((I - 1/2)/s_C, (J - q)/s_R, 1)`
for the fitted-intercept binary model on the 4 cells `Bool × Bool`. -/
noncomputable def fittedInterceptCell (q sC sR : ℝ) : Bool × Bool → Fin 3 → ℝ
  | (true, true)   => ![(1 - 1 / 2) / sC, (1 - q) / sR, 1]
  | (true, false)  => ![(1 - 1 / 2) / sC, (0 - q) / sR, 1]
  | (false, true)  => ![(0 - 1 / 2) / sC, (1 - q) / sR, 1]
  | (false, false) => ![(0 - 1 / 2) / sC, (0 - q) / sR, 1]

lemma fittedInterceptCell_def (q sC sR : ℝ) (c : Bool × Bool) :
    fittedInterceptCell q sC sR c =
      match c with
      | (true, true)   => ![(1 - 1 / 2) / sC, (1 - q) / sR, 1]
      | (true, false)  => ![(1 - 1 / 2) / sC, (0 - q) / sR, 1]
      | (false, true)  => ![(0 - 1 / 2) / sC, (1 - q) / sR, 1]
      | (false, false) => ![(0 - 1 / 2) / sC, (0 - q) / sR, 1] := by
  rcases c with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Joint-satisfiability check: for any `0 < q < 1/2`, `0 ≤ σSq`, nonzero feature scales
`sC, sR ≠ 0`, and rate factor `0 < t < 2`, the `n = 3` fitted-intercept binary model on
`Measure.infinitePi` simultaneously satisfies `IsFreshGeneralSGD`, the rare-risk trace hypotheses,
positive cell Lipschitz constant `1 ≤ L` (`0 < η`), and nonexpansiveness on all 4 cells. -/
theorem exists_fittedInterceptBinaryModel {q σSq sC sR t : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 ≤ σSq) (hsC : sC ≠ 0) (hsR : sR ≠ 0)
    (ht0 : 0 < t) (ht2 : t < 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (z : ℕ → Ω → Fin 3 → ℝ) (ε : ℕ → Ω → ℝ) (zTest : Ω → Fin 3 → ℝ) (JTest : Ω → ℝ),
      IsFreshGeneralSGD P z ε σSq ∧
      Measurable zTest ∧ Measurable JTest ∧ P {ω | JTest ω = 1} ≠ 0 ∧
      (∃ B : ℝ, ∀ᵐ ω ∂P, ∀ i : Fin 3, |zTest ω i| ≤ B) ∧
      IndepFun (fun ω ↦ (zTest ω, JTest ω)) (fun ω k ↦ (z k ω, ε k ω)) P ∧
      let L := Finset.univ.sup' Finset.univ_nonempty
        (fun c ↦ fittedInterceptCell q sC sR c ⬝ᵥ fittedInterceptCell q sC sR c)
      let η := t / L
      1 ≤ L ∧ 0 < η ∧
      ∀ c : Bool × Bool, ∀ v : Fin 3 → ℝ,
        ∑ i : Fin 3,
          ((rankOneStepMatrix η (fittedInterceptCell q sC sR c) *ᵥ v) i) ^ 2 ≤
            ∑ i : Fin 3, v i ^ 2 := by
  obtain ⟨Ω, _, P, _, I, J, ε, ITest, JTest, hsgd⟩ := exists_isFreshBinarySGD hq0 hq1 hσ
  let φ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![x 0 / sC, x 1 / sR, 1]
  let ψ : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun v ↦ ![sC * v 0, sR * v 1]
  have hφ_m : Measurable φ := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i <;> simp only [φ] <;> fun_prop
  have hψ_m : Measurable ψ := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i <;> simp only [ψ] <;> fun_prop
  have hψφ : ∀ x : Fin 2 → ℝ, ψ (φ x) = x := fun x ↦ by
    ext i
    fin_cases i <;> simp [φ, ψ, mul_div_cancel₀ _ hsC, mul_div_cancel₀ _ hsR]
  let z : ℕ → Ω → Fin 3 → ℝ := fun k ω ↦ φ (centeredFeature q I J k ω)
  let zTest : Ω → Fin 3 → ℝ := fun ω ↦ φ (centeredTestFeature q ITest JTest ω)
  have hz_m : ∀ k, Measurable (z k) := fun k ↦
    hφ_m.comp (measurable_centeredFeature hsgd.measurable_I hsgd.measurable_J q k)
  have hzTest_m : Measurable zTest :=
    hφ_m.comp (measurable_centeredTestFeature hsgd.measurable_ITest hsgd.measurable_JTest q)
  have hcomap : ∀ k,
      MeasurableSpace.comap (z k) inferInstance =
        MeasurableSpace.comap (centeredFeature q I J k) inferInstance := fun k ↦ by
    apply le_antisymm
    · have : z k = φ ∘ centeredFeature q I J k := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hφ_m.comap_le
    · have : centeredFeature q I J k = ψ ∘ z k := by
        ext ω i; exact congrFun (hψφ (centeredFeature q I J k ω)).symm i
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hψ_m.comap_le
  have hbdd_pair : ∀ (X Y : Ω → ℝ),
      HasLaw X (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) P →
      HasLaw Y (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq0.le, by linarith⟩) P →
      ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ i : Fin 3,
        |φ ![X ω - 1 / 2, Y ω - q] i| ≤ B := fun X Y hX hY ↦ by
    let B : ℝ := max (1 / |sC|) (max (1 / |sR|) 1)
    refine ⟨B, ?_⟩
    have hX01 : ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = 0 := by
      have hs : MeasurableSet ({0, 1} : Set ℝ)ᶜ :=
        ((measurableSet_singleton (1 : ℝ)).insert 0).compl
      have hset : {a | ¬(X a = 1 ∨ X a = 0)} = {ω | X ω ∉ ({0, 1} : Set ℝ)} := by
        ext ω; simp [or_comm]
      exact ae_iff.mpr (by
        rw [hset, hX.measure_eq hs]
        exact bernoulliMeasure_apply_of_notMem_of_notMem _ hs (by simp) (by simp))
    have hY01 : ∀ᵐ ω ∂P, Y ω = 1 ∨ Y ω = 0 := by
      have hs : MeasurableSet ({0, 1} : Set ℝ)ᶜ :=
        ((measurableSet_singleton (1 : ℝ)).insert 0).compl
      have hset : {a | ¬(Y a = 1 ∨ Y a = 0)} = {ω | Y ω ∉ ({0, 1} : Set ℝ)} := by
        ext ω; simp [or_comm]
      exact ae_iff.mpr (by
        rw [hset, hY.measure_eq hs]
        exact bernoulliMeasure_apply_of_notMem_of_notMem _ hs (by simp) (by simp))
    filter_upwards [hX01, hY01] with ω hωX hωY i
    fin_cases i
    · have h1 : |X ω - 1 / 2| ≤ 1 := by
        rcases hωX with h1 | h1 <;> rw [h1] <;> norm_num
      have hdiv : |(X ω - 1 / 2) / sC| ≤ 1 / |sC| := by
        rw [abs_div]; exact div_le_div_of_nonneg_right h1 (abs_nonneg sC)
      exact hdiv.trans (le_max_left _ _)
    · have h1 : |Y ω - q| ≤ 1 := by
        rcases hωY with h1 | h1 <;> rw [h1, abs_le] <;> constructor <;> linarith
      have hdiv : |(Y ω - q) / sR| ≤ 1 / |sR| := by
        rw [abs_div]; exact div_le_div_of_nonneg_right h1 (abs_nonneg sR)
      exact hdiv.trans ((le_max_left _ _).trans (le_max_right _ _))
    · change |(1 : ℝ)| ≤ B
      norm_num [B]
  have hgen : IsFreshGeneralSGD P z ε σSq :=
    { hσSq_nonneg := hσ
      measurable_z := hz_m
      measurable_ε := hsgd.measurable_ε
      bdd_z := fun k ↦ by
        obtain ⟨B, hB⟩ := hbdd_pair (I k) (J k) (hsgd.hasLaw_I k) (hsgd.hasLaw_J k)
        exact ⟨B, by filter_upwards [hB] with ω hω i; simpa [z, centeredFeature_def] using hω i⟩
      memLp_ε := hsgd.memLp_ε
      condExp_ε := fun k ↦ by rw [hcomap k]; exact hsgd.condExp_ε k
      condExp_ε_sq := fun k ↦ by rw [hcomap k]; exact hsgd.condExp_ε_sq k
      indep_obs := by
        let g : ℝ × ℝ × ℝ → (Fin 3 → ℝ) × ℝ := fun p ↦ (φ ![p.1 - 1 / 2, p.2.1 - q], p.2.2)
        have hg_m : Measurable g :=
          (hφ_m.comp (by
            rw [measurable_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop)).prodMk
            (measurable_snd.comp measurable_snd)
        have hze : (fun k ω ↦ (z k ω, ε k ω)) =
            fun k ↦ g ∘ (fun ω ↦ (I k ω, J k ω, ε k ω)) := by
          funext k ω; simp [z, g, centeredFeature_def]
        rw [hze]
        exact hsgd.indep_obs.comp (fun _ ↦ g) (fun _ ↦ hg_m) }
  have hzTest_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ i : Fin 3, |zTest ω i| ≤ B := by
    obtain ⟨B, hB⟩ := hbdd_pair ITest JTest hsgd.hasLaw_ITest hsgd.hasLaw_JTest
    exact ⟨B, by filter_upwards [hB] with ω hω i; simpa [zTest, centeredTestFeature_def] using hω i⟩
  have hindep_test :
      IndepFun (fun ω ↦ (zTest ω, JTest ω)) (fun ω k ↦ (z k ω, ε k ω)) P := by
    let f : ℝ × ℝ → (Fin 3 → ℝ) × ℝ := fun p ↦ (φ ![p.1 - 1 / 2, p.2 - q], p.2)
    have hf : Measurable f :=
      (hφ_m.comp (by
        rw [measurable_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop)).prodMk
        measurable_snd
    let g : (ℕ → ℝ × ℝ × ℝ) → (ℕ → (Fin 3 → ℝ) × ℝ) := fun x k ↦
      (φ ![(x k).1 - 1 / 2, (x k).2.1 - q], (x k).2.2)
    have hg : Measurable g := by
      rw [measurable_pi_iff]
      intro k
      have hk : Measurable (fun x : ℕ → ℝ × ℝ × ℝ ↦ x k) := measurable_pi_apply k
      exact (hφ_m.comp (by
        rw [measurable_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop)).prodMk
        (measurable_snd.comp (measurable_snd.comp hk))
    have h1 : (fun ω ↦ (zTest ω, JTest ω)) = f ∘ (fun ω ↦ (ITest ω, JTest ω)) := by
      funext ω; simp [zTest, f, centeredTestFeature_def]
    have h2 : (fun ω k ↦ (z k ω, ε k ω)) = g ∘ (fun ω k ↦ (I k ω, J k ω, ε k ω)) := by
      funext ω k; simp [z, g, centeredFeature_def]
    rw [h1, h2]
    exact hsgd.indep_test_train.comp hf hg
  refine ⟨Ω, inferInstance, P, inferInstance, z, ε, zTest, JTest, hgen, hzTest_m,
    hsgd.measurable_JTest, measure_JTest_eq_one_ne_zero hsgd, hzTest_bdd, hindep_test, ?_⟩
  let L := Finset.univ.sup' Finset.univ_nonempty
    (fun c ↦ fittedInterceptCell q sC sR c ⬝ᵥ fittedInterceptCell q sC sR c)
  let η := t / L
  have h1_le_L : 1 ≤ L := by
    have hcell : (1 : ℝ) ≤ fittedInterceptCell q sC sR (true, true) ⬝ᵥ
        fittedInterceptCell q sC sR (true, true) := by
      simp only [dotProduct, Fin.sum_univ_three, fittedInterceptCell,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg ((1 - 1 / 2 : ℝ) / sC), sq_nonneg ((1 - q) / sR)]
    exact hcell.trans (Finset.le_sup'
      (fun c ↦ fittedInterceptCell q sC sR c ⬝ᵥ fittedInterceptCell q sC sR c)
      (Finset.mem_univ (true, true)))
  have hη_pos : 0 < η := div_pos ht0 (by linarith)
  obtain ⟨_, hc⟩ := fourCellLipschitzBound (fittedInterceptCell q sC sR) ht0.le ht2
  exact ⟨h1_le_L, hη_pos, fun c v ↦ (hc c).2.2.2 v⟩

end NonVacuity

end Papers.arxiv_2610_16845

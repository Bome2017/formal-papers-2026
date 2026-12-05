module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqas Khalid, Chiew Foong Kwong, David
   Chieng, Qianyu Liu, "Beam Squint and Aperture--Bandwidth Limitations in Wideband RIS-Assisted
   THz Links", arXiv:2609.14037 (v1), https://arxiv.org/abs/2609.14037v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14037.ElementaryMoments
public import Papers.arxiv_2609_14037.SystemModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Exact First and Second Moments of the Normalized Channel Power (`arXiv:2609.14037`, Lemma 1)

This module formalizes Lemma 1 (eqs. `(14)`–`(15)`) of Waqas Khalid, Chiew Foong Kwong, David
Chieng, and Qianyu Liu, *Beam Squint and Aperture--Bandwidth Limitations in Wideband RIS-Assisted
THz Links* (`arXiv:2609.14037v1`), proved under standard Lean axioms:

1. **Sample channel sum and power**: `sampleChannelSum` ($S_k$) and `sampleChannelPower` ($Z_k =
   |S_k|^2$) on the canonical product probability space `ChannelSample N`, together with the
   bridge `sampleChannelSum_eq_normalizedChannelSum` to the deterministic model in `SystemModel`.
2. **Closed-form power moments**: `firstPowerMoment` ($M_{1,k}$, eq. `(14)`) and
   `secondPowerMoment` ($M_{2,k}$, eq. `(15)`).
3. **Lemma 1 (`integral_sampleChannelPower`, `integral_sampleChannelPower_sq`)**: exact
   expectations $\mathbb{E}[Z_k] = M_{1,k}$ and $\mathbb{E}[Z_k^2] = M_{2,k}$ under
   `channelMeasure N B Omega_g Omega_h` via the centered decomposition $Y_n = \alpha +
   \widetilde{Y}_n$.
4. **Non-degeneracy and specializations**: strict positivity $M_{1,k} > 0$
   (`firstPowerMoment_pos`), strict positive variance $M_{1,k}^2 < M_{2,k}$
   (`firstPowerMoment_sq_lt_secondPowerMoment`), and zero-phase evaluation
   (`firstPowerMoment_zero_phase`).

## Source correspondence

* `conference_101719.tex` (`arXiv:2609.14037v1`):
  Section III-A, eqs. `(14)`–`(15)`
  (`\label{eq:first_power_moment}`, lines 357–404).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14037

open Complex Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Section 1: Sample Channel Sum and Normalized Channel Power -/

section SampleChannel

/-- Normalized complex channel sum $S_k = \sum_{n=0}^{N-1} e^{j n \nu} Y_n$ evaluated on a
sample `ω : ChannelSample N`. -/
noncomputable def sampleChannelSum (N : ℕ) (nu : ℝ) (ω : ChannelSample N) : ℂ :=
  ∑ n : Fin N, Complex.exp (Complex.I * (n.1 : ℂ) * (nu : ℂ)) * elementChannel N n ω

/-- Definitional formula for `sampleChannelSum`. -/
theorem sampleChannelSum_def (N : ℕ) (nu : ℝ) (ω : ChannelSample N) :
    sampleChannelSum N nu ω =
      ∑ n : Fin N, Complex.exp (Complex.I * (n.1 : ℂ) * (nu : ℂ)) * elementChannel N n ω := by
  unfold sampleChannelSum
  rfl

/-- At zero RIS elements $N = 0$, the sample channel sum vanishes. -/
@[simp]
theorem sampleChannelSum_zero (nu : ℝ) (ω : ChannelSample 0) :
    sampleChannelSum 0 nu ω = 0 := by
  rw [sampleChannelSum_def, Finset.univ_eq_empty, Finset.sum_empty]

/-- Bridge between `sampleChannelSum` on `ChannelSample N` and the deterministic
`normalizedChannelSum` from `SystemModel`. -/
theorem sampleChannelSum_eq_normalizedChannelSum (N : ℕ) (nu : ℝ) (ω : ChannelSample N) :
    sampleChannelSum N nu ω =
      normalizedChannelSum N
        (fun n ↦ if h : n < N then doubleRayleighAmp N ⟨n, h⟩ ω else 0)
        (fun n ↦ if h : n < N then phaseError N ⟨n, h⟩ ω else 0)
        nu := by
  rw [sampleChannelSum_def, normalizedChannelSum_def, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hlt : n < N := Finset.mem_range.mp hn
  simp only [hlt, reduceDIte, elementChannel_apply]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- Normalized channel power $Z_k = |S_k|^2$ evaluated on a sample `ω : ChannelSample N`. -/
noncomputable def sampleChannelPower (N : ℕ) (nu : ℝ) (ω : ChannelSample N) : ℝ :=
  ‖sampleChannelSum N nu ω‖ ^ 2

/-- Definitional formula for `sampleChannelPower`. -/
theorem sampleChannelPower_def (N : ℕ) (nu : ℝ) (ω : ChannelSample N) :
    sampleChannelPower N nu ω = ‖sampleChannelSum N nu ω‖ ^ 2 := by
  unfold sampleChannelPower
  rfl

/-- Nonnegativity of `sampleChannelPower`. -/
theorem sampleChannelPower_nonneg (N : ℕ) (nu : ℝ) (ω : ChannelSample N) :
    0 ≤ sampleChannelPower N nu ω := by
  rw [sampleChannelPower_def]
  positivity

/-- At zero RIS elements $N = 0$, the sample channel power vanishes. -/
@[simp]
theorem sampleChannelPower_zero (nu : ℝ) (ω : ChannelSample 0) :
    sampleChannelPower 0 nu ω = 0 := by
  simp [sampleChannelPower_def]

/-- Bridge between `sampleChannelPower` on `ChannelSample N` and `normalizedChannelPower`. -/
theorem sampleChannelPower_eq_normalizedChannelPower (N : ℕ) (nu : ℝ) (ω : ChannelSample N) :
    sampleChannelPower N nu ω =
      normalizedChannelPower N
        (fun n ↦ if h : n < N then doubleRayleighAmp N ⟨n, h⟩ ω else 0)
        (fun n ↦ if h : n < N then phaseError N ⟨n, h⟩ ω else 0)
        nu := by
  rw [sampleChannelPower_def, normalizedChannelPower_def,
    sampleChannelSum_eq_normalizedChannelSum]

end SampleChannel

/-! ### Section 2: Closed-Form First and Second Power Moments (eqs. 14–15) -/

section ClosedFormMoments

/-- Closed-form first moment $M_{1,k} = N\mu_2 + \alpha^2(|D_{1,k}|^2 - N)$ of the normalized
channel power (eq. `(14)`). -/
noncomputable def firstPowerMoment (N B : ℕ) (Omega_g Omega_h nu : ℝ) : ℝ :=
  (N : ℝ) * doubleRayleighMoment Omega_g Omega_h 2 +
    (alphaParam B Omega_g Omega_h) ^ 2 * (‖arrayFactor 1 N nu‖ ^ 2 - (N : ℝ))

/-- Definitional formula for `firstPowerMoment`. -/
theorem firstPowerMoment_def (N B : ℕ) (Omega_g Omega_h nu : ℝ) :
    firstPowerMoment N B Omega_g Omega_h nu =
      (N : ℝ) * doubleRayleighMoment Omega_g Omega_h 2 +
        (alphaParam B Omega_g Omega_h) ^ 2 * (‖arrayFactor 1 N nu‖ ^ 2 - (N : ℝ)) := by
  unfold firstPowerMoment
  rfl

/-- Closed-form second moment $M_{2,k}$ of the normalized channel power (eq. `(15)`). -/
noncomputable def secondPowerMoment (N B : ℕ) (Omega_g Omega_h nu : ℝ) : ℝ :=
  (alphaParam B Omega_g Omega_h) ^ 4 * ‖arrayFactor 1 N nu‖ ^ 4 +
    4 * (N : ℝ) * (alphaParam B Omega_g Omega_h) ^ 2 *
      xiParam B Omega_g Omega_h * ‖arrayFactor 1 N nu‖ ^ 2 +
    2 * (alphaParam B Omega_g Omega_h) ^ 2 * zetaParam B Omega_g Omega_h *
      (arrayFactor 2 N nu * (starRingEnd ℂ (arrayFactor 1 N nu)) ^ 2).re +
    4 * alphaParam B Omega_g Omega_h * tParam B Omega_g Omega_h * ‖arrayFactor 1 N nu‖ ^ 2 +
    (N : ℝ) * uParam B Omega_g Omega_h +
    (zetaParam B Omega_g Omega_h) ^ 2 * (‖arrayFactor 2 N nu‖ ^ 2 - (N : ℝ)) +
    2 * (N : ℝ) * ((N : ℝ) - 1) * (xiParam B Omega_g Omega_h) ^ 2

/-- Definitional formula for `secondPowerMoment`. -/
theorem secondPowerMoment_def (N B : ℕ) (Omega_g Omega_h nu : ℝ) :
    secondPowerMoment N B Omega_g Omega_h nu =
      (alphaParam B Omega_g Omega_h) ^ 4 * ‖arrayFactor 1 N nu‖ ^ 4 +
        4 * (N : ℝ) * (alphaParam B Omega_g Omega_h) ^ 2 *
          xiParam B Omega_g Omega_h * ‖arrayFactor 1 N nu‖ ^ 2 +
        2 * (alphaParam B Omega_g Omega_h) ^ 2 * zetaParam B Omega_g Omega_h *
          (arrayFactor 2 N nu * (starRingEnd ℂ (arrayFactor 1 N nu)) ^ 2).re +
        4 * alphaParam B Omega_g Omega_h * tParam B Omega_g Omega_h * ‖arrayFactor 1 N nu‖ ^ 2 +
        (N : ℝ) * uParam B Omega_g Omega_h +
        (zetaParam B Omega_g Omega_h) ^ 2 * (‖arrayFactor 2 N nu‖ ^ 2 - (N : ℝ)) +
        2 * (N : ℝ) * ((N : ℝ) - 1) * (xiParam B Omega_g Omega_h) ^ 2 := by
  unfold secondPowerMoment
  rfl

/-- At zero RIS elements $N = 0$, the first power moment vanishes. -/
@[simp]
theorem firstPowerMoment_zero (B : ℕ) (Omega_g Omega_h nu : ℝ) :
    firstPowerMoment 0 B Omega_g Omega_h nu = 0 := by
  simp [firstPowerMoment_def]

/-- At zero RIS elements $N = 0$, the second power moment vanishes. -/
@[simp]
theorem secondPowerMoment_zero (B : ℕ) (Omega_g Omega_h nu : ℝ) :
    secondPowerMoment 0 B Omega_g Omega_h nu = 0 := by
  simp [secondPowerMoment_def]

end ClosedFormMoments

/-! ### Section 3: Centered Channel Sum and Mixed-Order Expectations -/

section CenteredSumMoments

private theorem integral_ofReal_complex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) : ∫ ω, (f ω : ℂ) ∂μ = ((∫ ω, f ω ∂μ : ℝ) : ℂ) := by
  simpa using integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f)

private theorem integrable_add_fun {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg

private theorem integral_add_fun {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ ω, (f ω + g ω) ∂μ = (∫ ω, f ω ∂μ) + (∫ ω, g ω ∂μ) := integral_add hf hg

private theorem integrable_starRingEnd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ starRingEnd ℂ (f ω)) μ := by
  change Integrable (starRingEnd ℂ ∘ f) μ
  rw [← integrable_norm_iff
    (Complex.continuous_conj.measurable.comp_aemeasurable hf.1.aemeasurable).aestronglyMeasurable]
  simpa only [Function.comp_apply, RingHomIsometric.norm_map] using hf.norm

private theorem integrable_finset_sum_fun {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_fun {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      rw [integral_add (hf x (Finset.mem_insert_self x s))
        (integrable_finset_sum_fun μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def phaseWeight (nu : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (n : ℂ) * (nu : ℂ))

private theorem norm_phaseWeight (nu : ℝ) (n : ℕ) : ‖phaseWeight nu n‖ = 1 := by
  unfold phaseWeight
  rw [show Complex.I * (n : ℂ) * (nu : ℂ) = (((n : ℝ) * nu : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private theorem phaseWeight_mul_conj (nu : ℝ) (n : ℕ) :
    phaseWeight nu n * starRingEnd ℂ (phaseWeight nu n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phaseWeight]; norm_num

private theorem phaseWeight_sq (nu : ℝ) (n : ℕ) :
    phaseWeight nu n ^ 2 = Complex.exp (Complex.I * 2 * (n : ℂ) * (nu : ℂ)) := by
  unfold phaseWeight; rw [sq, ← Complex.exp_add]; congr 1; ring

private theorem sum_phaseWeight_eq_arrayFactor (N : ℕ) (nu : ℝ) :
    (∑ n : Fin N, phaseWeight nu n.1) = arrayFactor 1 N nu := by
  rw [arrayFactor_def, Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn, phaseWeight]

private theorem sum_phaseWeight_sq_eq_arrayFactor (N : ℕ) (nu : ℝ) :
    (∑ n : Fin N, phaseWeight nu n.1 ^ 2) = arrayFactor 2 N nu := by
  rw [arrayFactor_def, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [Finset.mem_range.mp hn, reduceDIte, phaseWeight_sq]; norm_num

private noncomputable def centeredChannelSum (N B : ℕ) (Omega_g Omega_h nu : ℝ)
    (ω : ChannelSample N) : ℂ :=
  ∑ n : Fin N, phaseWeight nu n.1 * centeredElementChannel N B Omega_g Omega_h n ω

private theorem sampleChannelSum_eq_add_centered (N B : ℕ) (Omega_g Omega_h nu : ℝ)
    (ω : ChannelSample N) :
    sampleChannelSum N nu ω =
      (alphaParam B Omega_g Omega_h : ℂ) * arrayFactor 1 N nu +
        centeredChannelSum N B Omega_g Omega_h nu ω := by
  rw [sampleChannelSum_def, centeredChannelSum, ← sum_phaseWeight_eq_arrayFactor,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hdecomp : elementChannel N n ω =
      (alphaParam B Omega_g Omega_h : ℂ) + centeredElementChannel N B Omega_g Omega_h n ω := by
    simp [centeredElementChannel_apply]
  rw [hdecomp]; dsimp only [phaseWeight]; ring

private theorem measurable_weightedCentered (N B : ℕ) (Omega_g Omega_h nu : ℝ) (i : Fin N) :
    Measurable
      (fun ω ↦ phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) :=
  measurable_const.mul (measurable_centeredElementChannel N B Omega_g Omega_h i)

private theorem measurable_conj_weightedCentered
    (N B : ℕ) (Omega_g Omega_h nu : ℝ) (i : Fin N) :
    Measurable
      (fun ω ↦ starRingEnd ℂ
        (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω)) :=
  Complex.continuous_conj.measurable.comp (measurable_weightedCentered N B Omega_g Omega_h nu i)

private theorem measurable_centeredChannelSum (N B : ℕ) (Omega_g Omega_h nu : ℝ) :
    Measurable (centeredChannelSum N B Omega_g Omega_h nu) :=
  Finset.measurable_sum Finset.univ fun n _ ↦ measurable_weightedCentered N B Omega_g Omega_h nu n

private theorem measurable_sampleChannelSum (N : ℕ) (nu : ℝ) :
    Measurable (sampleChannelSum N nu) :=
  Finset.measurable_sum Finset.univ fun n _ ↦
    measurable_const.mul (measurable_elementChannel N n)

private theorem measurable_sampleChannelPower (N : ℕ) (nu : ℝ) :
    Measurable (sampleChannelPower N nu) :=
  (continuous_norm.measurable.comp (measurable_sampleChannelSum N nu)).pow_const 2

private theorem sum_pow_le_two_pow_mul_sum_pow {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ s, a i) ^ k ≤ ((2 : ℝ) ^ s.card) ^ k * ∑ i ∈ s, a i ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_pow (by omega : k ≠ 0), mul_zero, le_refl]
  | @insert x s hx ih =>
      have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
      have hstep : (a x + ∑ i ∈ s, a i) ^ k ≤
          (2 : ℝ) ^ k * (a x ^ k + (∑ i ∈ s, a i) ^ k) := by
        have hle : a x + ∑ i ∈ s, a i ≤ 2 * max (a x) (∑ i ∈ s, a i) := by
          linarith [le_max_left (a x) (∑ i ∈ s, a i), le_max_right (a x) (∑ i ∈ s, a i)]
        calc
          (a x + ∑ i ∈ s, a i) ^ k
              ≤ (2 * max (a x) (∑ i ∈ s, a i)) ^ k :=
                pow_le_pow_left₀ (add_nonneg hx0 hsum0) hle k
          _ = (2 : ℝ) ^ k * max (a x) (∑ i ∈ s, a i) ^ k := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ k * (a x ^ k + (∑ i ∈ s, a i) ^ k) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total (a x) (∑ i ∈ s, a i) with h | h
                · rw [max_eq_right h]; linarith [pow_nonneg hx0 k]
                · rw [max_eq_left h]; linarith [pow_nonneg hsum0 k]
      have hih := ih hs0
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
      have hpow_succ : ((2 : ℝ) ^ (s.card + 1)) ^ k = (2 : ℝ) ^ k * ((2 : ℝ) ^ s.card) ^ k := by
        rw [pow_succ', mul_pow]
      have hone_le : (1 : ℝ) ≤ ((2 : ℝ) ^ s.card) ^ k :=
        one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      calc
        (a x + ∑ i ∈ s, a i) ^ k
            ≤ (2 : ℝ) ^ k * (a x ^ k + (∑ i ∈ s, a i) ^ k) := hstep
        _ ≤ (2 : ℝ) ^ k * (a x ^ k + ((2 : ℝ) ^ s.card) ^ k * ∑ i ∈ s, a i ^ k) := by gcongr
        _ ≤ (2 : ℝ) ^ k * (((2 : ℝ) ^ s.card) ^ k * a x ^ k +
              ((2 : ℝ) ^ s.card) ^ k * ∑ i ∈ s, a i ^ k) := by
              gcongr; exact le_mul_of_one_le_left (pow_nonneg hx0 k) hone_le
        _ = ((2 : ℝ) ^ (s.card + 1)) ^ k * (a x ^ k + ∑ i ∈ s, a i ^ k) := by
              rw [hpow_succ]; ring

private theorem integrable_norm_centeredChannelSum_pow
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    (nu : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ k)
      (channelMeasure N B Omega_g Omega_h) := by
  have hsum_int : Integrable
      (fun ω ↦ ((2 : ℝ) ^ N) ^ k *
        ∑ n : Fin N, ‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ k)
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_finset_sum_fun _ Finset.univ _ fun n _ ↦
      integrable_norm_centeredElementChannel_pow N B hg hh n k).const_mul _
  refine hsum_int.mono'
    ((continuous_norm.measurable.comp
      (measurable_centeredChannelSum N B Omega_g Omega_h nu)).pow_const k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have htri : ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ≤
      ∑ n : Fin N, ‖centeredElementChannel N B Omega_g Omega_h n ω‖ := by
    unfold centeredChannelSum
    calc
      ‖∑ n : Fin N, phaseWeight nu n.1 * centeredElementChannel N B Omega_g Omega_h n ω‖
          ≤ ∑ n : Fin N,
              ‖phaseWeight nu n.1 * centeredElementChannel N B Omega_g Omega_h n ω‖ :=
            norm_sum_le Finset.univ _
      _ = ∑ n : Fin N, ‖centeredElementChannel N B Omega_g Omega_h n ω‖ := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul, norm_phaseWeight, one_mul]
  calc
    ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ k
        ≤ (∑ n : Fin N, ‖centeredElementChannel N B Omega_g Omega_h n ω‖) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) htri k
    _ ≤ ((2 : ℝ) ^ (Finset.univ : Finset (Fin N)).card) ^ k *
          ∑ n : Fin N, ‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ k :=
          sum_pow_le_two_pow_mul_sum_pow Finset.univ (fun n _ ↦ norm_nonneg _) hk
    _ = ((2 : ℝ) ^ N) ^ k *
          ∑ n : Fin N, ‖centeredElementChannel N B Omega_g Omega_h n ω‖ ^ k := by simp

private theorem integrable_centeredChannelSum
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    Integrable (centeredChannelSum N B Omega_g Omega_h nu)
      (channelMeasure N B Omega_g Omega_h) := by
  rw [← integrable_norm_iff
    (measurable_centeredChannelSum N B Omega_g Omega_h nu).aestronglyMeasurable]
  simpa using integrable_norm_centeredChannelSum_pow N B hg hh nu (k := 1) le_rfl

private theorem integrable_centeredChannelSum_sq
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    Integrable (fun ω ↦ centeredChannelSum N B Omega_g Omega_h nu ω ^ 2)
      (channelMeasure N B Omega_g Omega_h) := by
  rw [← integrable_norm_iff
    ((measurable_centeredChannelSum N B Omega_g Omega_h nu).pow_const 2).aestronglyMeasurable]
  simpa [norm_pow] using integrable_norm_centeredChannelSum_pow N B hg hh nu (k := 2) (by omega)

private theorem integrable_centeredChannelSum_sq_mul_conj
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    Integrable
      (fun ω ↦ centeredChannelSum N B Omega_g Omega_h nu ω ^ 2 *
        starRingEnd ℂ (centeredChannelSum N B Omega_g Omega_h nu ω))
      (channelMeasure N B Omega_g Omega_h) := by
  have hm : Measurable
      (fun ω ↦ centeredChannelSum N B Omega_g Omega_h nu ω ^ 2 *
        starRingEnd ℂ (centeredChannelSum N B Omega_g Omega_h nu ω)) :=
    ((measurable_centeredChannelSum N B Omega_g Omega_h nu).pow_const 2).mul
      (Complex.continuous_conj.measurable.comp
        (measurable_centeredChannelSum N B Omega_g Omega_h nu))
  rw [← integrable_norm_iff hm.aestronglyMeasurable]
  have heq : (fun ω ↦ ‖centeredChannelSum N B Omega_g Omega_h nu ω ^ 2 *
      starRingEnd ℂ (centeredChannelSum N B Omega_g Omega_h nu ω)‖) =
      fun ω ↦ ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 3 := by
    ext ω; rw [norm_mul, norm_pow, RingHomIsometric.norm_map]; ring
  rw [heq]
  exact integrable_norm_centeredChannelSum_pow N B hg hh nu (k := 3) (by omega)

private theorem integral_conj_centeredElementChannel
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (n : Fin N) :
    ∫ ω, starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h n ω)
        ∂channelMeasure N B Omega_g Omega_h = 0 := by
  rw [integral_conj, integral_centeredElementChannel N B hg hh n, map_zero]

private theorem integral_mul_centered_of_notMem
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    {S : Finset (Fin N)} {k : Fin N} (hk : k ∉ S) {F : (S → ℂ) → ℂ} (hF : Measurable F) :
    ∫ ω, F (fun i : S ↦ centeredElementChannel N B Omega_g Omega_h i.1 ω) *
        centeredElementChannel N B Omega_g Omega_h k ω
        ∂channelMeasure N B Omega_g Omega_h = 0 := by
  have hind := (iIndepFun_centeredElementChannel N B Omega_g Omega_h).indepFun_finset S {k}
    (Finset.disjoint_singleton_right.mpr hk)
    (fun i ↦ measurable_centeredElementChannel N B Omega_g Omega_h i)
  have hcomp := hind.comp hF
    (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset (Fin N))))
  have hmS : Measurable
      (fun ω (i : S) ↦ centeredElementChannel N B Omega_g Omega_h i.1 ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_centeredElementChannel N B Omega_g Omega_h i.1
  change ∫ ω, (F ∘ fun a (i : S) ↦ centeredElementChannel N B Omega_g Omega_h i.1 a) ω *
      ((fun f : ({k} : Finset (Fin N)) → ℂ ↦ f ⟨k, Finset.mem_singleton_self k⟩) ∘
        fun a (i : ({k} : Finset (Fin N))) ↦
          centeredElementChannel N B Omega_g Omega_h i.1 a) ω
      ∂channelMeasure N B Omega_g Omega_h = 0
  rw [hcomp.integral_fun_mul_eq_mul_integral (hF.comp hmS).aestronglyMeasurable
    (measurable_centeredElementChannel N B Omega_g Omega_h k).aestronglyMeasurable]
  dsimp only [Function.comp_apply]
  rw [integral_centeredElementChannel N B hg hh k, mul_zero]

private theorem integral_mul_conj_centered_of_notMem
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    {S : Finset (Fin N)} {k : Fin N} (hk : k ∉ S) {F : (S → ℂ) → ℂ} (hF : Measurable F) :
    ∫ ω, F (fun i : S ↦ centeredElementChannel N B Omega_g Omega_h i.1 ω) *
        starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h k ω)
        ∂channelMeasure N B Omega_g Omega_h = 0 := by
  have hind := (iIndepFun_centeredElementChannel N B Omega_g Omega_h).indepFun_finset S {k}
    (Finset.disjoint_singleton_right.mpr hk)
    (fun i ↦ measurable_centeredElementChannel N B Omega_g Omega_h i)
  have hψ : Measurable
      (fun g : ({k} : Finset (Fin N)) → ℂ ↦
        starRingEnd ℂ (g ⟨k, Finset.mem_singleton_self k⟩)) :=
    Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
  have hcomp := hind.comp hF hψ
  have hmS : Measurable
      (fun ω (i : S) ↦ centeredElementChannel N B Omega_g Omega_h i.1 ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_centeredElementChannel N B Omega_g Omega_h i.1
  have hm2 : AEStronglyMeasurable
      (fun ω ↦ starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h k ω))
      (channelMeasure N B Omega_g Omega_h) :=
    (Complex.continuous_conj.measurable.comp
      (measurable_centeredElementChannel N B Omega_g Omega_h k)).aestronglyMeasurable
  change ∫ ω, (F ∘ fun a (i : S) ↦ centeredElementChannel N B Omega_g Omega_h i.1 a) ω *
      ((fun g : ({k} : Finset (Fin N)) → ℂ ↦
        starRingEnd ℂ (g ⟨k, Finset.mem_singleton_self k⟩)) ∘
        fun a (i : ({k} : Finset (Fin N))) ↦
          centeredElementChannel N B Omega_g Omega_h i.1 a) ω
      ∂channelMeasure N B Omega_g Omega_h = 0
  rw [hcomp.integral_fun_mul_eq_mul_integral (hF.comp hmS).aestronglyMeasurable hm2]
  dsimp only [Function.comp_apply]
  rw [integral_conj_centeredElementChannel N B hg hh k, mul_zero]

private theorem integral_centeredChannelSum
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    ∫ ω, centeredChannelSum N B Omega_g Omega_h nu ω
        ∂channelMeasure N B Omega_g Omega_h = 0 := by
  unfold centeredChannelSum
  rw [integral_finset_sum_fun]
  · refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [integral_const_mul, integral_centeredElementChannel N B hg hh n, mul_zero]
  · intro n _
    refine Integrable.const_mul ?_ _
    rw [← integrable_norm_iff
      (measurable_centeredElementChannel N B Omega_g Omega_h n).aestronglyMeasurable]
    simpa using integrable_norm_centeredElementChannel_pow N B hg hh n 1

private theorem integral_centeredChannelSum_sq
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    ∫ ω, centeredChannelSum N B Omega_g Omega_h nu ω ^ 2
        ∂channelMeasure N B Omega_g Omega_h =
      (zetaParam B Omega_g Omega_h : ℂ) * arrayFactor 2 N nu := by
  have hint_pair : ∀ i j : Fin N,
      Integrable
        (fun ω ↦ (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω))
        (channelMeasure N B Omega_g Omega_h) := by
    intro i j
    have hm : Measurable
        (fun ω ↦ (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω)) :=
      (measurable_weightedCentered N B Omega_g Omega_h nu i).mul
        (measurable_weightedCentered N B Omega_g Omega_h nu j)
    rw [← integrable_norm_iff hm.aestronglyMeasurable]
    refine ((integrable_norm_centeredElementChannel_pow N B hg hh i 2).add
      (integrable_norm_centeredElementChannel_pow N B hg hh j 2)).mono'
      hm.aestronglyMeasurable.norm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_mul,
      norm_phaseWeight, norm_phaseWeight, one_mul, one_mul]
    nlinarith [sq_nonneg (‖centeredElementChannel N B Omega_g Omega_h i ω‖ -
      ‖centeredElementChannel N B Omega_g Omega_h j ω‖)]
  have hexp : ∀ ω, centeredChannelSum N B Omega_g Omega_h nu ω ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω) := fun ω ↦ by
    rw [sq, centeredChannelSum, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finset_sum_fun _ _ _ fun i _ ↦
    integrable_finset_sum_fun _ Finset.univ _ fun j _ ↦ hint_pair i j]
  simp_rw [integral_finset_sum_fun _ _ _ fun j _ ↦ hint_pair _ j]
  have hterm : ∀ i j : Fin N,
      (∫ ω, (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω)
          ∂channelMeasure N B Omega_g Omega_h) =
        if j = i then phaseWeight nu i.1 ^ 2 * (zetaParam B Omega_g Omega_h : ℂ) else 0 := by
    intro i j
    have hfactor :
        (fun ω ↦ (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω)) =
        fun ω ↦ (phaseWeight nu i.1 * phaseWeight nu j.1) *
          (centeredElementChannel N B Omega_g Omega_h i ω *
            centeredElementChannel N B Omega_g Omega_h j ω) := by ext ω; ring
    rw [hfactor, integral_const_mul]
    by_cases hij : j = i
    · simp only [hij, reduceIte]
      simp_rw [← sq]
      rw [integral_sq_centeredElementChannel N B hg hh i]
    · simp only [hij, reduceIte]
      have hind := (iIndepFun_centeredElementChannel N B Omega_g Omega_h).indepFun (Ne.symm hij)
      rw [hind.integral_fun_mul_eq_mul_integral
        (measurable_centeredElementChannel N B Omega_g Omega_h i).aestronglyMeasurable
        (measurable_centeredElementChannel N B Omega_g Omega_h j).aestronglyMeasurable,
        integral_centeredElementChannel N B hg hh i, zero_mul, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, ← Finset.sum_mul,
    sum_phaseWeight_sq_eq_arrayFactor]
  ring

private theorem integral_norm_sq_centeredChannelSum
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    ∫ ω, ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 2
        ∂channelMeasure N B Omega_g Omega_h =
      (N : ℝ) * xiParam B Omega_g Omega_h := by
  refine Complex.ofReal_injective ?_
  rw [← integral_ofReal_complex]
  have hint_pair : ∀ i j : Fin N,
      Integrable
        (fun ω ↦ (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          starRingEnd ℂ (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω))
        (channelMeasure N B Omega_g Omega_h) := by
    intro i j
    have hm : Measurable
        (fun ω ↦ (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          starRingEnd ℂ (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω)) :=
      (measurable_weightedCentered N B Omega_g Omega_h nu i).mul
        (measurable_conj_weightedCentered N B Omega_g Omega_h nu j)
    rw [← integrable_norm_iff hm.aestronglyMeasurable]
    refine ((integrable_norm_centeredElementChannel_pow N B hg hh i 2).add
      (integrable_norm_centeredElementChannel_pow N B hg hh j 2)).mono'
      hm.aestronglyMeasurable.norm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, RingHomIsometric.norm_map,
      norm_mul, norm_mul, norm_phaseWeight, norm_phaseWeight, one_mul, one_mul]
    nlinarith [sq_nonneg (‖centeredElementChannel N B Omega_g Omega_h i ω‖ -
      ‖centeredElementChannel N B Omega_g Omega_h j ω‖)]
  have hexp : ∀ ω, ((‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N,
        (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          starRingEnd ℂ (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω) := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, centeredChannelSum, map_sum,
      Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finset_sum_fun _ _ _ fun i _ ↦
    integrable_finset_sum_fun _ Finset.univ _ fun j _ ↦ hint_pair i j]
  simp_rw [integral_finset_sum_fun _ _ _ fun j _ ↦ hint_pair _ j]
  have hterm : ∀ i j : Fin N,
      (∫ ω, (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          starRingEnd ℂ (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω)
          ∂channelMeasure N B Omega_g Omega_h) =
        if j = i then (xiParam B Omega_g Omega_h : ℂ) else 0 := by
    intro i j
    have hfactor :
        (fun ω ↦ (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          starRingEnd ℂ (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω)) =
        fun ω ↦ (phaseWeight nu i.1 * starRingEnd ℂ (phaseWeight nu j.1)) *
          (centeredElementChannel N B Omega_g Omega_h i ω *
            starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h j ω)) := by
      ext ω; simp only [map_mul]; ring
    rw [hfactor, integral_const_mul]
    by_cases hij : j = i
    · simp only [hij, reduceIte]
      rw [phaseWeight_mul_conj, one_mul, integral_centeredElementChannel_mul_conj N B hg hh i]
    · simp only [hij, reduceIte]
      have hind := ((iIndepFun_centeredElementChannel N B Omega_g Omega_h).indepFun
        (Ne.symm hij)).comp measurable_id Complex.continuous_conj.measurable
      have hm2 := (Complex.continuous_conj.measurable.comp
        (measurable_centeredElementChannel N B Omega_g Omega_h j)).aestronglyMeasurable
          (μ := channelMeasure N B Omega_g Omega_h)
      change (phaseWeight nu i.1 * starRingEnd ℂ (phaseWeight nu j.1)) *
          ∫ ω, (id ∘ centeredElementChannel N B Omega_g Omega_h i) ω *
            (starRingEnd ℂ ∘ centeredElementChannel N B Omega_g Omega_h j) ω
            ∂channelMeasure N B Omega_g Omega_h = 0
      rw [hind.integral_fun_mul_eq_mul_integral
        (measurable_centeredElementChannel N B Omega_g Omega_h i).aestronglyMeasurable hm2]
      dsimp only [Function.comp_apply, id_eq]
      rw [integral_centeredElementChannel N B hg hh i, zero_mul, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

private theorem integral_triple_centered
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (i j k : Fin N) :
    ∫ ω, centeredElementChannel N B Omega_g Omega_h i ω *
        centeredElementChannel N B Omega_g Omega_h j ω *
        starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h k ω)
        ∂channelMeasure N B Omega_g Omega_h =
      if j = i ∧ k = i then (tParam B Omega_g Omega_h : ℂ) else 0 := by
  set Y := centeredElementChannel N B Omega_g Omega_h
  by_cases hijk : j = i ∧ k = i
  · simp only [hijk, and_self, reduceIte]
    simp_rw [← sq]
    exact integral_sq_mul_conj_centeredElementChannel N B hg hh i
  · simp only [hijk, reduceIte]
    by_cases hi : i ≠ j ∧ i ≠ k
    · have hkmem : i ∉ ({j, k} : Finset (Fin N)) := by simp [hi.1, hi.2]
      let F : (({j, k} : Finset (Fin N)) → ℂ) → ℂ := fun g ↦
        g ⟨j, by simp⟩ * starRingEnd ℂ (g ⟨k, by simp⟩)
      have heq : (fun ω ↦ Y i ω * Y j ω * starRingEnd ℂ (Y k ω)) =
          fun ω ↦ F (fun r : ({j, k} : Finset (Fin N)) ↦ Y r.1 ω) * Y i ω := by
        ext ω; dsimp only [F]; ring
      rw [heq]; exact integral_mul_centered_of_notMem N B hg hh hkmem (by fun_prop)
    · by_cases hj : j ≠ i ∧ j ≠ k
      · have hkmem : j ∉ ({i, k} : Finset (Fin N)) := by simp [hj.1, hj.2]
        let F : (({i, k} : Finset (Fin N)) → ℂ) → ℂ := fun g ↦
          g ⟨i, by simp⟩ * starRingEnd ℂ (g ⟨k, by simp⟩)
        have heq : (fun ω ↦ Y i ω * Y j ω * starRingEnd ℂ (Y k ω)) =
            fun ω ↦ F (fun r : ({i, k} : Finset (Fin N)) ↦ Y r.1 ω) * Y j ω := by
          ext ω; dsimp only [F]; ring
        rw [heq]; exact integral_mul_centered_of_notMem N B hg hh hkmem (by fun_prop)
      · have hk : k ≠ i ∧ k ≠ j := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · subst h; exact hj ⟨fun h' ↦ hijk ⟨h', rfl⟩, fun h' ↦ hijk ⟨h', rfl⟩⟩
          · subst h; exact hi ⟨fun h' ↦ hijk ⟨h'.symm, h'.symm⟩, fun h' ↦ hijk ⟨h'.symm, h'.symm⟩⟩
        have hkmem : k ∉ ({i, j} : Finset (Fin N)) := by simp [hk.1, hk.2]
        let F : (({i, j} : Finset (Fin N)) → ℂ) → ℂ := fun g ↦ g ⟨i, by simp⟩ * g ⟨j, by simp⟩
        have hF : Measurable F := (measurable_pi_apply _).mul (measurable_pi_apply _)
        exact integral_mul_conj_centered_of_notMem N B hg hh hkmem hF

private theorem integral_centeredChannelSum_sq_mul_conj
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    ∫ ω, centeredChannelSum N B Omega_g Omega_h nu ω ^ 2 *
        starRingEnd ℂ (centeredChannelSum N B Omega_g Omega_h nu ω)
        ∂channelMeasure N B Omega_g Omega_h =
      (tParam B Omega_g Omega_h : ℂ) * arrayFactor 1 N nu := by
  have hint_triple : ∀ i j k : Fin N,
      Integrable
        (fun ω ↦ (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω) *
          starRingEnd ℂ (phaseWeight nu k.1 * centeredElementChannel N B Omega_g Omega_h k ω))
        (channelMeasure N B Omega_g Omega_h) := by
    intro i j k
    have hm : Measurable
        (fun ω ↦ (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω) *
          starRingEnd ℂ (phaseWeight nu k.1 * centeredElementChannel N B Omega_g Omega_h k ω)) :=
      ((measurable_weightedCentered N B Omega_g Omega_h nu i).mul
        (measurable_weightedCentered N B Omega_g Omega_h nu j)).mul
        (measurable_conj_weightedCentered N B Omega_g Omega_h nu k)
    rw [← integrable_norm_iff hm.aestronglyMeasurable]
    refine (((integrable_norm_centeredElementChannel_pow N B hg hh i 3).add
      (integrable_norm_centeredElementChannel_pow N B hg hh j 3)).add
      (integrable_norm_centeredElementChannel_pow N B hg hh k 3)).mono'
      hm.aestronglyMeasurable.norm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, RingHomIsometric.norm_map,
      norm_mul, norm_mul, norm_mul, norm_phaseWeight, norm_phaseWeight, norm_phaseWeight,
      one_mul, one_mul, one_mul]
    set a := ‖centeredElementChannel N B Omega_g Omega_h i ω‖
    set b := ‖centeredElementChannel N B Omega_g Omega_h j ω‖
    set c := ‖centeredElementChannel N B Omega_g Omega_h k ω‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    have h3 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by positivity
    nlinarith [pow_nonneg ha 3, pow_nonneg hb 3, pow_nonneg hc 3, h3]
  have hexp : ∀ ω, centeredChannelSum N B Omega_g Omega_h nu ω ^ 2 *
      starRingEnd ℂ (centeredChannelSum N B Omega_g Omega_h nu ω) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω) *
          starRingEnd ℂ (phaseWeight nu k.1 * centeredElementChannel N B Omega_g Omega_h k ω) := by
    intro ω
    rw [sq, mul_assoc, centeredChannelSum, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum_fun _ _ _ fun i _ ↦
    integrable_finset_sum_fun _ Finset.univ _ fun j _ ↦
      integrable_finset_sum_fun _ Finset.univ _ fun k _ ↦ hint_triple i j k]
  simp_rw [integral_finset_sum_fun _ _ _ fun j _ ↦
    integrable_finset_sum_fun _ Finset.univ _ fun k _ ↦ hint_triple _ j k]
  simp_rw [integral_finset_sum_fun _ _ _ fun k _ ↦ hint_triple _ _ k]
  have hterm : ∀ i j k : Fin N,
      (∫ ω, (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω) *
          starRingEnd ℂ (phaseWeight nu k.1 * centeredElementChannel N B Omega_g Omega_h k ω)
          ∂channelMeasure N B Omega_g Omega_h) =
        if j = i then
          if k = i then phaseWeight nu i.1 * (tParam B Omega_g Omega_h : ℂ) else 0
        else 0 := by
    intro i j k
    have hfactor :
        (fun ω ↦ (phaseWeight nu i.1 * centeredElementChannel N B Omega_g Omega_h i ω) *
          (phaseWeight nu j.1 * centeredElementChannel N B Omega_g Omega_h j ω) *
          starRingEnd ℂ (phaseWeight nu k.1 * centeredElementChannel N B Omega_g Omega_h k ω)) =
        fun ω ↦ (phaseWeight nu i.1 * phaseWeight nu j.1 * starRingEnd ℂ (phaseWeight nu k.1)) *
          (centeredElementChannel N B Omega_g Omega_h i ω *
            centeredElementChannel N B Omega_g Omega_h j ω *
            starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h k ω)) := by
      ext ω; simp only [map_mul]; ring
    rw [hfactor, integral_const_mul, integral_triple_centered N B hg hh i j k]
    by_cases hij : j = i
    · simp only [hij, reduceIte]
      by_cases hki : k = i
      · simp only [hki, and_self, reduceIte]
        have hw : phaseWeight nu i.1 * phaseWeight nu i.1 * starRingEnd ℂ (phaseWeight nu i.1) =
            phaseWeight nu i.1 := by
          calc
            phaseWeight nu i.1 * phaseWeight nu i.1 * starRingEnd ℂ (phaseWeight nu i.1)
                = phaseWeight nu i.1 * (phaseWeight nu i.1 *
                    starRingEnd ℂ (phaseWeight nu i.1)) := by ring
            _ = phaseWeight nu i.1 := by rw [phaseWeight_mul_conj, mul_one]
        rw [hw]
      · simp only [hki, and_false, reduceIte, mul_zero]
    · simp only [hij, false_and, reduceIte, mul_zero]
  simp_rw [hterm]
  have hsum :
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if j = i then
          if k = i then phaseWeight nu i.1 * (tParam B Omega_g Omega_h : ℂ) else 0
        else 0) =
      ∑ i : Fin N, phaseWeight nu i.1 * (tParam B Omega_g Omega_h : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp
  rw [hsum, ← Finset.sum_mul, sum_phaseWeight_eq_arrayFactor]
  ring

private theorem integral_mul_conj_pair
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    {p q : Fin N} (hpq : p ≠ q) :
    ∫ ω, (centeredElementChannel N B Omega_g Omega_h p ω *
          starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h p ω)) *
        (centeredElementChannel N B Omega_g Omega_h q ω *
          starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h q ω))
        ∂channelMeasure N B Omega_g Omega_h =
      (xiParam B Omega_g Omega_h : ℂ) ^ 2 := by
  have hind := (iIndepFun_centeredElementChannel N B Omega_g Omega_h).indepFun hpq
  let φ : ℂ → ℂ := fun z ↦ z * starRingEnd ℂ z
  have hφ : Measurable φ := measurable_id.mul Complex.continuous_conj.measurable
  change ∫ ω, (φ ∘ centeredElementChannel N B Omega_g Omega_h p) ω *
      (φ ∘ centeredElementChannel N B Omega_g Omega_h q) ω
      ∂channelMeasure N B Omega_g Omega_h = _
  rw [(hind.comp hφ hφ).integral_fun_mul_eq_mul_integral
    (hφ.comp (measurable_centeredElementChannel N B Omega_g Omega_h p)).aestronglyMeasurable
    (hφ.comp (measurable_centeredElementChannel N B Omega_g Omega_h q)).aestronglyMeasurable]
  dsimp only [Function.comp_apply, φ]
  rw [integral_centeredElementChannel_mul_conj N B hg hh p,
    integral_centeredElementChannel_mul_conj N B hg hh q, sq]

private theorem integral_quad_centered
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (i j k l : Fin N) :
    ∫ ω, centeredElementChannel N B Omega_g Omega_h i ω *
        centeredElementChannel N B Omega_g Omega_h j ω *
        starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h k ω) *
        starRingEnd ℂ (centeredElementChannel N B Omega_g Omega_h l ω)
        ∂channelMeasure N B Omega_g Omega_h =
      (if j = i ∧ k = i ∧ l = i then (uParam B Omega_g Omega_h : ℂ) else 0) +
      (if j = i ∧ l = k ∧ i ≠ k then (zetaParam B Omega_g Omega_h : ℂ) ^ 2 else 0) +
      (if k = i ∧ l = j ∧ i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2 else 0) +
      (if l = i ∧ k = j ∧ i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2 else 0) := by
  set Y := centeredElementChannel N B Omega_g Omega_h
  by_cases hi : i ≠ j ∧ i ≠ k ∧ i ≠ l
  · have hkmem : i ∉ ({j, k, l} : Finset (Fin N)) := by simp [hi.1, hi.2.1, hi.2.2]
    let F : (({j, k, l} : Finset (Fin N)) → ℂ) → ℂ := fun g ↦
      g ⟨j, by simp⟩ * starRingEnd ℂ (g ⟨k, by simp⟩) * starRingEnd ℂ (g ⟨l, by simp⟩)
    have heq : (fun ω ↦ Y i ω * Y j ω * starRingEnd ℂ (Y k ω) * starRingEnd ℂ (Y l ω)) =
        fun ω ↦ F (fun r : ({j, k, l} : Finset (Fin N)) ↦ Y r.1 ω) * Y i ω := by
      ext ω; dsimp only [F]; ring
    rw [heq, integral_mul_centered_of_notMem N B hg hh hkmem (by fun_prop)]
    simp [hi.1.symm, hi.2.1.symm, hi.2.2.symm]
  · by_cases hj : j ≠ i ∧ j ≠ k ∧ j ≠ l
    · have hkmem : j ∉ ({i, k, l} : Finset (Fin N)) := by simp [hj.1, hj.2.1, hj.2.2]
      let F : (({i, k, l} : Finset (Fin N)) → ℂ) → ℂ := fun g ↦
        g ⟨i, by simp⟩ * starRingEnd ℂ (g ⟨k, by simp⟩) * starRingEnd ℂ (g ⟨l, by simp⟩)
      have heq : (fun ω ↦ Y i ω * Y j ω * starRingEnd ℂ (Y k ω) * starRingEnd ℂ (Y l ω)) =
          fun ω ↦ F (fun r : ({i, k, l} : Finset (Fin N)) ↦ Y r.1 ω) * Y j ω := by
        ext ω; dsimp only [F]; ring
      rw [heq, integral_mul_centered_of_notMem N B hg hh hkmem (by fun_prop)]
      simp [hj.1, hj.2.1.symm, hj.2.2.symm]
    · by_cases hk : k ≠ i ∧ k ≠ j ∧ k ≠ l
      · have hkmem : k ∉ ({i, j, l} : Finset (Fin N)) := by simp [hk.1, hk.2.1, hk.2.2]
        let F : (({i, j, l} : Finset (Fin N)) → ℂ) → ℂ := fun g ↦
          g ⟨i, by simp⟩ * g ⟨j, by simp⟩ * starRingEnd ℂ (g ⟨l, by simp⟩)
        have heq : (fun ω ↦ Y i ω * Y j ω * starRingEnd ℂ (Y k ω) * starRingEnd ℂ (Y l ω)) =
            fun ω ↦ F (fun r : ({i, j, l} : Finset (Fin N)) ↦ Y r.1 ω) *
              starRingEnd ℂ (Y k ω) := by ext ω; dsimp only [F]; ring
        rw [heq, integral_mul_conj_centered_of_notMem N B hg hh hkmem (by fun_prop)]
        simp [hk.1, hk.2.1, hk.2.2.symm]
      · by_cases hl : l ≠ i ∧ l ≠ j ∧ l ≠ k
        · have hkmem : l ∉ ({i, j, k} : Finset (Fin N)) := by simp [hl.1, hl.2.1, hl.2.2]
          let F : (({i, j, k} : Finset (Fin N)) → ℂ) → ℂ := fun g ↦
            g ⟨i, by simp⟩ * g ⟨j, by simp⟩ * starRingEnd ℂ (g ⟨k, by simp⟩)
          have heq : (fun ω ↦ Y i ω * Y j ω * starRingEnd ℂ (Y k ω) * starRingEnd ℂ (Y l ω)) =
              fun ω ↦ F (fun r : ({i, j, k} : Finset (Fin N)) ↦ Y r.1 ω) *
                starRingEnd ℂ (Y l ω) := by ext ω; dsimp only [F]
          rw [heq, integral_mul_conj_centered_of_notMem N B hg hh hkmem (by fun_prop)]
          simp [hl.1, hl.2.1, hl.2.2]
        · push Not at hi hj hk hl
          by_cases hij : j = i
          · by_cases hki : k = i
            · have hli : l = i := by simp_all
              rw [hij, hki, hli]
              have heq : (fun ω ↦ Y i ω * Y i ω * starRingEnd ℂ (Y i ω) * starRingEnd ℂ (Y i ω)) =
                  fun ω ↦ ((‖Y i ω‖ ^ 4 : ℝ) : ℂ) := by
                ext ω
                have hsq : ((‖Y i ω‖ ^ 2 : ℝ) : ℂ) = Y i ω * starRingEnd ℂ (Y i ω) := by
                  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
                calc
                  Y i ω * Y i ω * starRingEnd ℂ (Y i ω) * starRingEnd ℂ (Y i ω)
                      = (Y i ω * starRingEnd ℂ (Y i ω)) ^ 2 := by ring
                  _ = (((‖Y i ω‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by rw [hsq]
                  _ = ((‖Y i ω‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
              rw [heq, integral_ofReal_complex,
                integral_norm_pow_four_centeredElementChannel N B hg hh i]
              simp
            · have hlk : l = k := by simp_all
              rw [hij, hlk]
              have heq : (fun ω ↦ Y i ω * Y i ω * starRingEnd ℂ (Y k ω) * starRingEnd ℂ (Y k ω)) =
                  fun ω ↦ ((fun a : ℂ ↦ a ^ 2) ∘ Y i) ω *
                    (((fun a : ℂ ↦ a ^ 2) ∘ starRingEnd ℂ) ∘ Y k) ω := by ext ω; dsimp; ring
              rw [heq]
              have hind := ((iIndepFun_centeredElementChannel N B Omega_g Omega_h).indepFun
                (Ne.symm hki)).comp (continuous_pow 2).measurable
                ((continuous_pow 2).measurable.comp Complex.continuous_conj.measurable)
              have hm1 := ((measurable_centeredElementChannel N B Omega_g Omega_h i).pow_const
                2).aestronglyMeasurable (μ := channelMeasure N B Omega_g Omega_h)
              have hm2 := ((Complex.continuous_conj.measurable.comp
                (measurable_centeredElementChannel N B Omega_g Omega_h k)).pow_const
                2).aestronglyMeasurable (μ := channelMeasure N B Omega_g Omega_h)
              rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2]
              dsimp only [Function.comp_apply]
              rw [integral_sq_centeredElementChannel N B hg hh i,
                integral_sq_conj_centeredElementChannel N B hg hh k]
              simp [hki, Ne.symm hki, sq]
          · by_cases hki : k = i
            · have hlj : l = j := by simp_all
              rw [hki, hlj]
              have heq : (fun ω ↦ Y i ω * Y j ω * starRingEnd ℂ (Y i ω) * starRingEnd ℂ (Y j ω)) =
                  fun ω ↦ (Y i ω * starRingEnd ℂ (Y i ω)) * (Y j ω * starRingEnd ℂ (Y j ω)) := by
                ext ω; ring
              rw [heq, integral_mul_conj_pair N B hg hh (Ne.symm hij)]
              simp [hij, Ne.symm hij]
            · have hli : l = i := (hi (Ne.symm hij) (Ne.symm hki)).symm
              have hkj : k = j := by simp_all
              rw [hli, hkj]
              have heq : (fun ω ↦ Y i ω * Y j ω * starRingEnd ℂ (Y j ω) * starRingEnd ℂ (Y i ω)) =
                  fun ω ↦ (Y i ω * starRingEnd ℂ (Y i ω)) * (Y j ω * starRingEnd ℂ (Y j ω)) := by
                ext ω; ring
              rw [heq, integral_mul_conj_pair N B hg hh (Ne.symm hij)]
              simp [hij, Ne.symm hij]

private theorem integral_norm_pow_four_centeredChannelSum
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    ∫ ω, ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 4
        ∂channelMeasure N B Omega_g Omega_h =
      (N : ℝ) * uParam B Omega_g Omega_h +
        (zetaParam B Omega_g Omega_h) ^ 2 * (‖arrayFactor 2 N nu‖ ^ 2 - (N : ℝ)) +
        2 * (N : ℝ) * ((N : ℝ) - 1) * (xiParam B Omega_g Omega_h) ^ 2 := by
  refine Complex.ofReal_injective ?_
  rw [← integral_ofReal_complex]
  set Y := centeredElementChannel N B Omega_g Omega_h
  set w := phaseWeight nu
  set S := centeredChannelSum N B Omega_g Omega_h nu
  have hint_quad : ∀ i j k l : Fin N,
      Integrable (fun ω ↦ (w i.1 * Y i ω) * (w j.1 * Y j ω) *
        starRingEnd ℂ (w k.1 * Y k ω) * starRingEnd ℂ (w l.1 * Y l ω))
        (channelMeasure N B Omega_g Omega_h) := by
    intro i j k l
    have hm : Measurable (fun ω ↦ (w i.1 * Y i ω) * (w j.1 * Y j ω) *
        starRingEnd ℂ (w k.1 * Y k ω) * starRingEnd ℂ (w l.1 * Y l ω)) :=
      (((measurable_weightedCentered N B Omega_g Omega_h nu i).mul
        (measurable_weightedCentered N B Omega_g Omega_h nu j)).mul
        (measurable_conj_weightedCentered N B Omega_g Omega_h nu k)).mul
        (measurable_conj_weightedCentered N B Omega_g Omega_h nu l)
    rw [← integrable_norm_iff hm.aestronglyMeasurable]
    refine ((((integrable_norm_centeredElementChannel_pow N B hg hh i 4).add
      (integrable_norm_centeredElementChannel_pow N B hg hh j 4)).add
      (integrable_norm_centeredElementChannel_pow N B hg hh k 4)).add
      (integrable_norm_centeredElementChannel_pow N B hg hh l 4)).mono'
      hm.aestronglyMeasurable.norm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_mul,
      RingHomIsometric.norm_map, RingHomIsometric.norm_map, norm_mul, norm_mul, norm_mul, norm_mul]
    simp only [w, norm_phaseWeight, one_mul]
    set a := ‖Y i ω‖; set b := ‖Y j ω‖; set c := ‖Y k ω‖; set d := ‖Y l ω‖
    have ha4 : 0 ≤ a ^ 4 := by positivity
    have hb4 : 0 ≤ b ^ 4 := by positivity
    have hc4 : 0 ≤ c ^ 4 := by positivity
    have hd4 : 0 ≤ d ^ 4 := by positivity
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
      sq_nonneg (a * b - c * d), ha4, hb4, hc4, hd4]
  have hexp : ∀ ω, ((‖S ω‖ ^ 4 : ℝ) : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (w i.1 * Y i ω) * (w j.1 * Y j ω) *
          starRingEnd ℂ (w k.1 * Y k ω) * starRingEnd ℂ (w l.1 * Y l ω) := by
    intro ω
    have hsq : ((‖S ω‖ ^ 2 : ℝ) : ℂ) = S ω * starRingEnd ℂ (S ω) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hnorm4 : ((‖S ω‖ ^ 4 : ℝ) : ℂ) = (S ω * starRingEnd ℂ (S ω)) ^ 2 := by
      rw [← hsq]; push_cast; ring
    rw [hnorm4, sq, show S ω = ∑ n : Fin N, w n.1 * Y n ω from rfl,
      map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum_fun _ Finset.univ _ fun i _ ↦
    integrable_finset_sum_fun _ Finset.univ _ fun j _ ↦
      integrable_finset_sum_fun _ Finset.univ _ fun k _ ↦
        integrable_finset_sum_fun _ Finset.univ _ fun l _ ↦ hint_quad i j k l]
  simp_rw [integral_finset_sum_fun _ Finset.univ _ fun j _ ↦
    integrable_finset_sum_fun _ Finset.univ _ fun k _ ↦
      integrable_finset_sum_fun _ Finset.univ _ fun l _ ↦ hint_quad _ j k l]
  simp_rw [integral_finset_sum_fun _ Finset.univ _ fun k _ ↦
    integrable_finset_sum_fun _ Finset.univ _ fun l _ ↦ hint_quad _ _ k l]
  simp_rw [integral_finset_sum_fun _ Finset.univ _ fun l _ ↦ hint_quad _ _ _ l]
  have hterm : ∀ i j k l : Fin N,
      (∫ ω, (w i.1 * Y i ω) * (w j.1 * Y j ω) *
          starRingEnd ℂ (w k.1 * Y k ω) * starRingEnd ℂ (w l.1 * Y l ω)
          ∂channelMeasure N B Omega_g Omega_h) =
        (if j = i then if k = i then if l = i then (uParam B Omega_g Omega_h : ℂ)
          else 0 else 0 else 0) +
        (if j = i then if l = k then if i ≠ k then
          w i.1 ^ 2 * starRingEnd ℂ (w k.1) ^ 2 * (zetaParam B Omega_g Omega_h : ℂ) ^ 2
          else 0 else 0 else 0) +
        (if k = i then if l = j then if i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2
          else 0 else 0 else 0) +
        (if l = i then if k = j then if i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2
          else 0 else 0 else 0) := by
    intro i j k l
    have hfactor : (fun ω ↦ (w i.1 * Y i ω) * (w j.1 * Y j ω) *
          starRingEnd ℂ (w k.1 * Y k ω) * starRingEnd ℂ (w l.1 * Y l ω)) =
        fun ω ↦ (w i.1 * w j.1 * starRingEnd ℂ (w k.1) * starRingEnd ℂ (w l.1)) *
          (Y i ω * Y j ω * starRingEnd ℂ (Y k ω) * starRingEnd ℂ (Y l ω)) := by
      ext ω; simp only [map_mul]; ring
    rw [hfactor, integral_const_mul, integral_quad_centered N B hg hh i j k l]
    have hw_pair : ∀ m r : Fin N,
        w m.1 * w r.1 * starRingEnd ℂ (w m.1) * starRingEnd ℂ (w r.1) = 1 := by
      intro m r
      calc
        w m.1 * w r.1 * starRingEnd ℂ (w m.1) * starRingEnd ℂ (w r.1)
            = (w m.1 * starRingEnd ℂ (w m.1)) * (w r.1 * starRingEnd ℂ (w r.1)) := by ring
        _ = 1 := by simp [w, phaseWeight_mul_conj]
    by_cases h1 : j = i ∧ k = i ∧ l = i
    · rw [h1.1, h1.2.1, h1.2.2]; simp [hw_pair i i]
    · by_cases h2 : j = i ∧ l = k ∧ i ≠ k
      · rw [h2.1, h2.2.1]
        have hw2 : w i.1 * w i.1 * starRingEnd ℂ (w k.1) * starRingEnd ℂ (w k.1) =
            w i.1 ^ 2 * starRingEnd ℂ (w k.1) ^ 2 := by ring
        rw [hw2]; simp [h2.2.2, h2.2.2.symm]
      · by_cases h3 : k = i ∧ l = j ∧ i ≠ j
        · rw [h3.1, h3.2.1, hw_pair i j, one_mul]; simp [h3.2.2, h3.2.2.symm]
        · by_cases h4 : l = i ∧ k = j ∧ i ≠ j
          · rw [h4.1, h4.2.1]
            have hw4 : w i.1 * w j.1 * starRingEnd ℂ (w j.1) * starRingEnd ℂ (w i.1) = 1 := by
              calc
                w i.1 * w j.1 * starRingEnd ℂ (w j.1) * starRingEnd ℂ (w i.1)
                    = w i.1 * w j.1 * starRingEnd ℂ (w i.1) * starRingEnd ℂ (w j.1) := by ring
                _ = 1 := hw_pair i j
            rw [hw4, one_mul]; simp [h4.2.2, h4.2.2.symm]
          · by_cases hij : j = i
            · by_cases hki : k = i
              · have hli : l ≠ i := fun h ↦ h1 ⟨hij, hki, h⟩
                simp [hij, hki, hli]
              · have hlk : l ≠ k := fun h ↦ h2 ⟨hij, h, Ne.symm hki⟩
                simp [hij, hki, hlk]
            · by_cases hki : k = i
              · have hlj : l ≠ j := fun h ↦ h3 ⟨hki, h, Ne.symm hij⟩
                simp [hij, hki, hlj, Ne.symm hij]
              · by_cases hli : l = i
                · have hkj : k ≠ j := fun h ↦ h4 ⟨hli, h, Ne.symm hij⟩
                  simp [hij, hki, hli, hkj, Ne.symm hij]
                · simp [hij, hki, hli, Ne.symm hij]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        if j = i then if k = i then if l = i then (uParam B Omega_g Omega_h : ℂ)
        else 0 else 0 else 0) = ∑ _i : Fin N, (uParam B Omega_g Omega_h : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j l ↦ if j = i then if _ = i then if l = i then
        (uParam B Omega_g Omega_h : ℂ) else 0 else 0 else 0)]
    simp
  have hsum2 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        if j = i then if l = k then if i ≠ k then
          w i.1 ^ 2 * starRingEnd ℂ (w k.1) ^ 2 * (zetaParam B Omega_g Omega_h : ℂ) ^ 2
        else 0 else 0 else 0) =
      ∑ i : Fin N, ∑ k : Fin N, if i ≠ k then
        w i.1 ^ 2 * starRingEnd ℂ (w k.1) ^ 2 * (zetaParam B Omega_g Omega_h : ℂ) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; simp
  have hsum3 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        if k = i then if l = j then if i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2
        else 0 else 0 else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; simp
  have hsum4 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        if l = i then if k = j then if i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2
        else 0 else 0 else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum1, hsum2, hsum3, hsum4]
  have hsum_zeta : (∑ i : Fin N, ∑ k : Fin N, if i ≠ k then
        w i.1 ^ 2 * starRingEnd ℂ (w k.1) ^ 2 * (zetaParam B Omega_g Omega_h : ℂ) ^ 2 else 0) =
      (zetaParam B Omega_g Omega_h : ℂ) ^ 2 *
        (((‖arrayFactor 2 N nu‖ ^ 2 : ℝ) : ℂ) - (N : ℂ)) := by
    have hsplit : ∀ i : Fin N, (∑ k : Fin N, if i ≠ k then
          w i.1 ^ 2 * starRingEnd ℂ (w k.1) ^ 2 * (zetaParam B Omega_g Omega_h : ℂ) ^ 2 else 0) =
        (∑ k : Fin N, w i.1 ^ 2 * starRingEnd ℂ (w k.1) ^ 2 *
          (zetaParam B Omega_g Omega_h : ℂ) ^ 2) - (zetaParam B Omega_g Omega_h : ℂ) ^ 2 := by
      intro i
      have herase : (∑ k ∈ Finset.univ.erase i, if i ≠ k then
            w i.1 ^ 2 * starRingEnd ℂ (w k.1) ^ 2 * (zetaParam B Omega_g Omega_h : ℂ) ^ 2 else 0) =
          ∑ k ∈ Finset.univ.erase i,
            w i.1 ^ 2 * starRingEnd ℂ (w k.1) ^ 2 * (zetaParam B Omega_g Omega_h : ℂ) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), herase]
      have hdiag : w i.1 ^ 2 * starRingEnd ℂ (w i.1) ^ 2 = 1 := by
        calc
          w i.1 ^ 2 * starRingEnd ℂ (w i.1) ^ 2 = (w i.1 * starRingEnd ℂ (w i.1)) ^ 2 := by ring
          _ = 1 := by simp [w, phaseWeight_mul_conj]
      simp [hdiag]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← map_pow, ← map_sum,
      show (∑ n : Fin N, w n.1 ^ 2) = arrayFactor 2 N nu from
        sum_phaseWeight_sq_eq_arrayFactor N nu,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    ring
  have hsum_xi :
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2 else 0) =
        (N : ℂ) * ((N : ℂ) - 1) * (xiParam B Omega_g Omega_h : ℂ) ^ 2 := by
    have hsplit : ∀ i : Fin N,
        (∑ j : Fin N, if i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2 else 0) =
          ((N : ℂ) - 1) * (xiParam B Omega_g Omega_h : ℂ) ^ 2 := by
      intro i
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      have herase : (∑ j ∈ Finset.univ.erase i,
            if i ≠ j then (xiParam B Omega_g Omega_h : ℂ) ^ 2 else 0) =
          ∑ _j ∈ Finset.univ.erase i, (xiParam B Omega_g Omega_h : ℂ) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [ne_eq, not_true_eq_false, reduceIte, add_zero]
      by_cases hN : N = 0
      · exact Fin.elim0 (hN ▸ i)
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN), Nat.cast_one]
    simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_zeta, hsum_xi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end CenteredSumMoments

/-! ### Section 4: Lemma 1 — Exact First and Second Moments of `sampleChannelPower` -/

section Lemma1

/-- Integrability of `sampleChannelPower` under `channelMeasure` (`Ω_g, Ω_h > 0`). -/
theorem integrable_sampleChannelPower
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    Integrable (sampleChannelPower N nu) (channelMeasure N B Omega_g Omega_h) := by
  let a : ℂ := (alphaParam B Omega_g Omega_h : ℂ) * arrayFactor 1 N nu
  have hdom : Integrable
      (fun ω ↦ 2 * (‖a‖ ^ 2 + ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 2))
      (channelMeasure N B Omega_g Omega_h) :=
    ((integrable_const (‖a‖ ^ 2)).add
      (integrable_norm_centeredChannelSum_pow N B hg hh nu (k := 2) (by omega))).const_mul 2
  refine hdom.mono' (measurable_sampleChannelPower N nu).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sampleChannelPower_nonneg N nu ω), sampleChannelPower_def,
    sampleChannelSum_eq_add_centered N B Omega_g Omega_h nu ω]
  have htri : ‖a + centeredChannelSum N B Omega_g Omega_h nu ω‖ ≤
      ‖a‖ + ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ := norm_add_le _ _
  calc
    ‖a + centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 2
        ≤ (‖a‖ + ‖centeredChannelSum N B Omega_g Omega_h nu ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ 2 * (‖a‖ ^ 2 + ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 2) := by
          nlinarith [sq_nonneg (‖a‖ - ‖centeredChannelSum N B Omega_g Omega_h nu ω‖)]

/-- Integrability of `sampleChannelPower ^ 2` under `channelMeasure` (`Ω_g, Ω_h > 0`). -/
theorem integrable_sampleChannelPower_sq
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    Integrable (fun ω ↦ sampleChannelPower N nu ω ^ 2)
      (channelMeasure N B Omega_g Omega_h) := by
  let a : ℂ := (alphaParam B Omega_g Omega_h : ℂ) * arrayFactor 1 N nu
  have hdom : Integrable
      (fun ω ↦ 8 * (‖a‖ ^ 4 + ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 4))
      (channelMeasure N B Omega_g Omega_h) :=
    ((integrable_const (‖a‖ ^ 4)).add
      (integrable_norm_centeredChannelSum_pow N B hg hh nu (k := 4) (by omega))).const_mul 8
  refine hdom.mono' ((measurable_sampleChannelPower N nu).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sampleChannelPower_def,
    sampleChannelSum_eq_add_centered N B Omega_g Omega_h nu ω]
  have htri : ‖a + centeredChannelSum N B Omega_g Omega_h nu ω‖ ≤
      ‖a‖ + ‖centeredChannelSum N B Omega_g Omega_h nu ω‖ := norm_add_le _ _
  set x := ‖a‖
  set y := ‖centeredChannelSum N B Omega_g Omega_h nu ω‖
  calc
    (‖a + centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 2) ^ 2
        = ‖a + centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 4 := by ring
    _ ≤ (x + y) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
    _ ≤ 8 * (x ^ 4 + y ^ 4) := by
          nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2)]

/-- **Lemma 1, eq. `(14)`**: exact first moment $\mathbb{E}[Z_k] = M_{1,k}$ of the normalized
channel power under `channelMeasure N B Omega_g Omega_h`. -/
theorem integral_sampleChannelPower
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    ∫ ω, sampleChannelPower N nu ω ∂channelMeasure N B Omega_g Omega_h =
      firstPowerMoment N B Omega_g Omega_h nu := by
  refine Complex.ofReal_injective ?_
  rw [← integral_ofReal_complex]
  let a : ℂ := (alphaParam B Omega_g Omega_h : ℂ) * arrayFactor 1 N nu
  have h1 : Integrable (fun _ : ChannelSample N ↦ a * starRingEnd ℂ a)
      (channelMeasure N B Omega_g Omega_h) := integrable_const _
  have h2 : Integrable
      (fun ω ↦ a * starRingEnd ℂ (centeredChannelSum N B Omega_g Omega_h nu ω))
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_starRingEnd (integrable_centeredChannelSum N B hg hh nu)).const_mul a
  have h3 : Integrable
      (fun ω ↦ starRingEnd ℂ a * centeredChannelSum N B Omega_g Omega_h nu ω)
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_centeredChannelSum N B hg hh nu).const_mul (starRingEnd ℂ a)
  have h4 : Integrable
      (fun ω ↦ ((‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 2 : ℝ) : ℂ))
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_norm_centeredChannelSum_pow N B hg hh nu (k := 2) (by omega)).ofReal
  have hexp : ∀ ω, ((sampleChannelPower N nu ω : ℝ) : ℂ) =
      (a * starRingEnd ℂ a) +
        (a * starRingEnd ℂ (centeredChannelSum N B Omega_g Omega_h nu ω)) +
        (starRingEnd ℂ a * centeredChannelSum N B Omega_g Omega_h nu ω) +
        ((‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 2 : ℝ) : ℂ) := by
    intro ω
    rw [sampleChannelPower_def, sampleChannelSum_eq_add_centered N B Omega_g Omega_h nu ω,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hwsq : ((‖centeredChannelSum N B Omega_g Omega_h nu ω‖ ^ 2 : ℝ) : ℂ) =
        centeredChannelSum N B Omega_g Omega_h nu ω *
          starRingEnd ℂ (centeredChannelSum N B Omega_g Omega_h nu ω) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [hwsq]; simp only [map_add]; dsimp only [a]; ring
  simp_rw [hexp]
  rw [integral_add_fun _ (integrable_add_fun (integrable_add_fun h1 h2) h3) h4,
    integral_add_fun _ (integrable_add_fun h1 h2) h3,
    integral_add_fun _ h1 h2, integral_const, integral_const_mul, integral_conj,
    integral_const_mul, integral_centeredChannelSum N B hg hh nu, integral_ofReal_complex,
    integral_norm_sq_centeredChannelSum N B hg hh nu]
  simp only [probReal_univ, one_smul, map_zero, mul_zero, add_zero]
  have ha_norm : a * starRingEnd ℂ a =
      (((alphaParam B Omega_g Omega_h) ^ 2 * ‖arrayFactor 1 N nu‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [a]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [ha_norm, firstPowerMoment_def, xiParam_def]
  push_cast; ring

/-- **Lemma 1, eq. `(15)`**: exact second moment $\mathbb{E}[Z_k^2] = M_{2,k}$ of the normalized
channel power under `channelMeasure N B Omega_g Omega_h`. -/
theorem integral_sampleChannelPower_sq
    (N B : ℕ) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h) (nu : ℝ) :
    ∫ ω, sampleChannelPower N nu ω ^ 2 ∂channelMeasure N B Omega_g Omega_h =
      secondPowerMoment N B Omega_g Omega_h nu := by
  refine Complex.ofReal_injective ?_
  rw [← integral_ofReal_complex]
  set S := centeredChannelSum N B Omega_g Omega_h nu
  let a : ℂ := (alphaParam B Omega_g Omega_h : ℂ) * arrayFactor 1 N nu
  let a2 : ℂ := a * starRingEnd ℂ a
  have h1 : Integrable (fun _ : ChannelSample N ↦ a2 ^ 2)
      (channelMeasure N B Omega_g Omega_h) := integrable_const _
  have h2 : Integrable (fun ω ↦ 2 * a2 * a * starRingEnd ℂ (S ω))
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_starRingEnd (integrable_centeredChannelSum N B hg hh nu)).const_mul (2 * a2 * a)
  have h3 : Integrable (fun ω ↦ 2 * a2 * starRingEnd ℂ a * S ω)
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_centeredChannelSum N B hg hh nu).const_mul (2 * a2 * starRingEnd ℂ a)
  have h4 : Integrable (fun ω ↦ 4 * a2 * ((‖S ω‖ ^ 2 : ℝ) : ℂ))
      (channelMeasure N B Omega_g Omega_h) :=
    ((integrable_norm_centeredChannelSum_pow N B hg hh nu (k := 2)
      (by omega)).ofReal).const_mul (4 * a2)
  have h5 : Integrable (fun ω ↦ a ^ 2 * starRingEnd ℂ (S ω ^ 2))
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_starRingEnd (integrable_centeredChannelSum_sq N B hg hh nu)).const_mul (a ^ 2)
  have h6 : Integrable (fun ω ↦ starRingEnd ℂ a ^ 2 * S ω ^ 2)
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_centeredChannelSum_sq N B hg hh nu).const_mul (starRingEnd ℂ a ^ 2)
  have h7 : Integrable (fun ω ↦ 2 * a * starRingEnd ℂ (S ω ^ 2 * starRingEnd ℂ (S ω)))
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_starRingEnd
      (integrable_centeredChannelSum_sq_mul_conj N B hg hh nu)).const_mul (2 * a)
  have h8 : Integrable (fun ω ↦ 2 * starRingEnd ℂ a * (S ω ^ 2 * starRingEnd ℂ (S ω)))
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_centeredChannelSum_sq_mul_conj N B hg hh nu).const_mul (2 * starRingEnd ℂ a)
  have h9 : Integrable (fun ω ↦ ((‖S ω‖ ^ 4 : ℝ) : ℂ))
      (channelMeasure N B Omega_g Omega_h) :=
    (integrable_norm_centeredChannelSum_pow N B hg hh nu (k := 4) (by omega)).ofReal
  have hexp : ∀ ω, ((sampleChannelPower N nu ω ^ 2 : ℝ) : ℂ) =
      a2 ^ 2 + 2 * a2 * a * starRingEnd ℂ (S ω) + 2 * a2 * starRingEnd ℂ a * S ω +
        4 * a2 * ((‖S ω‖ ^ 2 : ℝ) : ℂ) + a ^ 2 * starRingEnd ℂ (S ω ^ 2) +
        starRingEnd ℂ a ^ 2 * S ω ^ 2 +
        2 * a * starRingEnd ℂ (S ω ^ 2 * starRingEnd ℂ (S ω)) +
        2 * starRingEnd ℂ a * (S ω ^ 2 * starRingEnd ℂ (S ω)) +
        ((‖S ω‖ ^ 4 : ℝ) : ℂ) := by
    intro ω
    have hpow4 : ((sampleChannelPower N nu ω ^ 2 : ℝ) : ℂ) =
        ((a + S ω) * starRingEnd ℂ (a + S ω)) ^ 2 := by
      rw [sampleChannelPower_def, sampleChannelSum_eq_add_centered N B Omega_g Omega_h nu ω,
        ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      push_cast; ring
    have hw2 : ((‖S ω‖ ^ 2 : ℝ) : ℂ) = S ω * starRingEnd ℂ (S ω) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hw4 : ((‖S ω‖ ^ 4 : ℝ) : ℂ) = (S ω * starRingEnd ℂ (S ω)) ^ 2 := by
      rw [← hw2]; push_cast; ring
    rw [hpow4, hw2, hw4]
    simp only [map_add, map_mul, map_pow, starRingEnd_self_apply]
    dsimp only [a2, a]; ring
  simp_rw [hexp]
  rw [integral_add_fun _ (integrable_add_fun (integrable_add_fun (integrable_add_fun
    (integrable_add_fun (integrable_add_fun (integrable_add_fun (integrable_add_fun h1 h2) h3)
      h4) h5) h6) h7) h8) h9,
    integral_add_fun _ (integrable_add_fun (integrable_add_fun (integrable_add_fun
      (integrable_add_fun (integrable_add_fun (integrable_add_fun h1 h2) h3) h4) h5) h6) h7) h8,
    integral_add_fun _ (integrable_add_fun (integrable_add_fun (integrable_add_fun
      (integrable_add_fun (integrable_add_fun h1 h2) h3) h4) h5) h6) h7,
    integral_add_fun _ (integrable_add_fun (integrable_add_fun (integrable_add_fun
      (integrable_add_fun h1 h2) h3) h4) h5) h6,
    integral_add_fun _ (integrable_add_fun (integrable_add_fun
      (integrable_add_fun h1 h2) h3) h4) h5,
    integral_add_fun _ (integrable_add_fun (integrable_add_fun h1 h2) h3) h4,
    integral_add_fun _ (integrable_add_fun h1 h2) h3,
    integral_add_fun _ h1 h2]
  rw [integral_const, integral_const_mul, integral_conj, integral_const_mul,
    integral_centeredChannelSum N B hg hh nu, integral_const_mul, integral_ofReal_complex,
    integral_norm_sq_centeredChannelSum N B hg hh nu, integral_const_mul, integral_conj,
    integral_const_mul, integral_centeredChannelSum_sq N B hg hh nu,
    integral_const_mul, integral_conj, integral_const_mul,
    integral_centeredChannelSum_sq_mul_conj N B hg hh nu, integral_ofReal_complex,
    integral_norm_pow_four_centeredChannelSum N B hg hh nu]
  simp only [probReal_univ, one_smul, map_zero, mul_zero, add_zero, map_mul, Complex.conj_ofReal]
  set α := alphaParam B Omega_g Omega_h
  set D1 := arrayFactor 1 N nu
  set D2 := arrayFactor 2 N nu
  set ζ := zetaParam B Omega_g Omega_h
  set t := tParam B Omega_g Omega_h
  have ha2_eq : a2 = ((α ^ 2 * ‖D1‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [a2]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [a]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hzeta_pair :
      a ^ 2 * ((ζ : ℂ) * starRingEnd ℂ D2) + starRingEnd ℂ a ^ 2 * ((ζ : ℂ) * D2) =
      ((2 * α ^ 2 * ζ * (D2 * (starRingEnd ℂ D1) ^ 2).re : ℝ) : ℂ) := by
    have hre : ((2 * (D2 * (starRingEnd ℂ D1) ^ 2).re : ℝ) : ℂ) =
        D2 * (starRingEnd ℂ D1) ^ 2 + starRingEnd ℂ (D2 * (starRingEnd ℂ D1) ^ 2) := by
      rw [Complex.add_conj]
    simp only [map_mul, map_pow, starRingEnd_self_apply] at hre
    dsimp only [a]; simp only [map_mul, Complex.conj_ofReal]
    calc
      ((α : ℂ) * D1) ^ 2 * ((ζ : ℂ) * starRingEnd ℂ D2) +
          ((α : ℂ) * starRingEnd ℂ D1) ^ 2 * ((ζ : ℂ) * D2)
          = ((α : ℂ) ^ 2 * (ζ : ℂ)) *
              (D2 * (starRingEnd ℂ D1) ^ 2 + starRingEnd ℂ D2 * D1 ^ 2) := by ring
      _ = ((α : ℂ) ^ 2 * (ζ : ℂ)) * ((2 * (D2 * (starRingEnd ℂ D1) ^ 2).re : ℝ) : ℂ) := by
            rw [← hre]
      _ = ((2 * α ^ 2 * ζ * (D2 * (starRingEnd ℂ D1) ^ 2).re : ℝ) : ℂ) := by push_cast; ring
  have ht_pair :
      2 * a * ((t : ℂ) * starRingEnd ℂ D1) + 2 * starRingEnd ℂ a * ((t : ℂ) * D1) =
      ((4 * α * t * ‖D1‖ ^ 2 : ℝ) : ℂ) := by
    have hd1 : D1 * starRingEnd ℂ D1 = ((‖D1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [a]; simp only [map_mul, Complex.conj_ofReal]
    calc
      2 * ((α : ℂ) * D1) * ((t : ℂ) * starRingEnd ℂ D1) +
          2 * ((α : ℂ) * starRingEnd ℂ D1) * ((t : ℂ) * D1)
          = 4 * (α : ℂ) * (t : ℂ) * (D1 * starRingEnd ℂ D1) := by ring
      _ = ((4 * α * t * ‖D1‖ ^ 2 : ℝ) : ℂ) := by rw [hd1]; push_cast; ring
  rw [add_assoc (a2 ^ 2 + _) _ _, add_assoc (a2 ^ 2 + _ + _) _ _, hzeta_pair,
    ht_pair, ha2_eq, secondPowerMoment_def]
  push_cast; ring

end Lemma1

/-! ### Section 5: Non-Degeneracy and Specializations -/

section NonDegeneracyAndSpecializations

/-- Strict positivity $M_{1,k} > 0$ of the first power moment whenever $N \ge 1$ and
$\Omega_g, \Omega_h > 0$. -/
theorem firstPowerMoment_pos
    {N : ℕ} (B : ℕ) (hN : 1 ≤ N) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    (nu : ℝ) :
    0 < firstPowerMoment N B Omega_g Omega_h nu := by
  have hrewrite : firstPowerMoment N B Omega_g Omega_h nu =
      (N : ℝ) * xiParam B Omega_g Omega_h +
        (alphaParam B Omega_g Omega_h) ^ 2 * ‖arrayFactor 1 N nu‖ ^ 2 := by
    rw [firstPowerMoment_def, xiParam_def]; ring
  rw [hrewrite]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hterm1 : 0 < (N : ℝ) * xiParam B Omega_g Omega_h :=
    mul_pos hN_pos (xiParam_pos B hg hh)
  have hterm2 : 0 ≤ (alphaParam B Omega_g Omega_h) ^ 2 * ‖arrayFactor 1 N nu‖ ^ 2 := by
    positivity
  linarith

/-- At zero beam-squint phase progression $\nu = 0$, the first power moment specializes to
$M_{1,k} = N \mu_2 + \alpha^2 (N^2 - N)$. -/
theorem firstPowerMoment_zero_phase (N B : ℕ) (Omega_g Omega_h : ℝ) :
    firstPowerMoment N B Omega_g Omega_h 0 =
      (N : ℝ) * doubleRayleighMoment Omega_g Omega_h 2 +
        (alphaParam B Omega_g Omega_h) ^ 2 * ((N : ℝ) ^ 2 - (N : ℝ)) := by
  rw [firstPowerMoment_def, arrayFactor_zero_phase, Complex.norm_natCast]

private theorem weibullMeasure_two_Iic_pos {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    0 < TauCeti.Probability.weibullMeasure 2 lam (Set.Iic r) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 2 lam) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos hlam
  have hreal_ioi : (TauCeti.Probability.weibullMeasure 2 lam).real (Set.Ioi r) =
      Real.exp (-(r / lam) ^ (2 : ℝ)) :=
    TauCeti.Probability.measureReal_Ioi_weibullMeasure two_pos hlam hr
  have hreal_iic : (TauCeti.Probability.weibullMeasure 2 lam).real (Set.Iic r) =
      1 - Real.exp (-(r / lam) ^ (2 : ℝ)) := by
    rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, hreal_ioi]
  have hexp_lt : Real.exp (-(r / lam) ^ (2 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff, Left.neg_neg_iff]
    exact Real.rpow_pos_of_pos (div_pos hr hlam) 2
  have hpos_real : 0 < (TauCeti.Probability.weibullMeasure 2 lam).real (Set.Iic r) := by linarith
  exact (ENNReal.toReal_pos_iff.mp hpos_real).1

/-- Strict positivity of the variance $M_{2,k} - M_{1,k}^2 > 0$, i.e. $M_{1,k}^2 < M_{2,k}$,
whenever $N \ge 1$ and $\Omega_g, \Omega_h > 0$. -/
theorem firstPowerMoment_sq_lt_secondPowerMoment
    {N : ℕ} (B : ℕ) (hN : 1 ≤ N) {Omega_g Omega_h : ℝ} (hg : 0 < Omega_g) (hh : 0 < Omega_h)
    (nu : ℝ) :
    (firstPowerMoment N B Omega_g Omega_h nu) ^ 2 < secondPowerMoment N B Omega_g Omega_h nu := by
  set M1 := firstPowerMoment N B Omega_g Omega_h nu
  set M2 := secondPowerMoment N B Omega_g Omega_h nu
  have hM1_pos : 0 < M1 := firstPowerMoment_pos B hN hg hh nu
  have hZ1 := integrable_sampleChannelPower N B hg hh nu
  have hZ2 := integrable_sampleChannelPower_sq N B hg hh nu
  have heq_sq : (fun ω ↦ (sampleChannelPower N nu ω - M1) ^ 2) =
      fun ω ↦ (sampleChannelPower N nu ω ^ 2 + (-2 * M1) * sampleChannelPower N nu ω) +
        M1 ^ 2 := by ext ω; ring
  have hvar_int : Integrable (fun ω ↦ (sampleChannelPower N nu ω - M1) ^ 2)
      (channelMeasure N B Omega_g Omega_h) := by
    rw [heq_sq]
    exact integrable_add_fun (integrable_add_fun hZ2 (hZ1.const_mul (-2 * M1)))
      (integrable_const (M1 ^ 2))
  have hvar_eq : ∫ ω, (sampleChannelPower N nu ω - M1) ^ 2 ∂channelMeasure N B Omega_g Omega_h =
      M2 - M1 ^ 2 := by
    rw [heq_sq, integral_add_fun _ (integrable_add_fun hZ2 (hZ1.const_mul (-2 * M1)))
      (integrable_const (M1 ^ 2)), integral_add_fun _ hZ2 (hZ1.const_mul (-2 * M1)),
      integral_const_mul, integral_const,
      integral_sampleChannelPower_sq N B hg hh nu, integral_sampleChannelPower N B hg hh nu]
    simp only [probReal_univ, one_smul]
    change M2 + -2 * M1 * M1 + M1 ^ 2 = M2 - M1 ^ 2
    ring
  have hvar_pos : 0 < ∫ ω, (sampleChannelPower N nu ω - M1) ^ 2
      ∂channelMeasure N B Omega_g Omega_h := by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sq_nonneg _) hvar_int]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let r : ℝ := Real.sqrt (Real.sqrt (M1 / 4) / (N : ℝ))
    have hr_pos : 0 < r :=
      Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr (by linarith)) hN_pos)
    let E : Fin N → Set (ChannelSample N) := fun n ↦
      {ω | ‖hopOne N n ω‖ ≤ r ∧ ‖hopTwo N n ω‖ ≤ r}
    have hE_sub : (⋂ n : Fin N, E n) ⊆
        Function.support (fun ω ↦ (sampleChannelPower N nu ω - M1) ^ 2) := by
      intro ω hω
      rw [Set.mem_iInter] at hω
      rw [Function.mem_support, ne_eq, sq_eq_zero_iff, sub_eq_zero]
      have hsum_le : ‖sampleChannelSum N nu ω‖ ≤ Real.sqrt (M1 / 4) := by
        rw [sampleChannelSum_def]
        calc
          ‖∑ n : Fin N, Complex.exp (Complex.I * (n.1 : ℂ) * (nu : ℂ)) * elementChannel N n ω‖
              ≤ ∑ n : Fin N,
                  ‖Complex.exp (Complex.I * (n.1 : ℂ) * (nu : ℂ)) * elementChannel N n ω‖ :=
                norm_sum_le Finset.univ _
          _ = ∑ n : Fin N, ‖hopOne N n ω‖ * ‖hopTwo N n ω‖ := by
                refine Finset.sum_congr rfl fun n _ ↦ ?_
                have hexp1 : ‖Complex.exp (Complex.I * (n.1 : ℂ) * (nu : ℂ))‖ = 1 := by
                  have harg : Complex.I * (n.1 : ℂ) * (nu : ℂ) =
                      (((n.1 : ℝ) * nu : ℝ) : ℂ) * Complex.I := by push_cast; ring
                  rw [harg, Complex.norm_exp_ofReal_mul_I]
                have hexp2 : ‖Complex.exp (Complex.I * (phaseError N n ω : ℂ))‖ = 1 := by
                  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
                rw [norm_mul, hexp1, one_mul, elementChannel_apply, norm_mul, hexp2, mul_one,
                  Complex.norm_real, Real.norm_of_nonneg (doubleRayleighAmp_nonneg N n ω),
                  doubleRayleighAmp_apply]
          _ ≤ ∑ _n : Fin N, r * r :=
                Finset.sum_le_sum fun n _ ↦ mul_le_mul (hω n).1 (hω n).2 (norm_nonneg _) hr_pos.le
          _ = (N : ℝ) * r ^ 2 := by simp [sq]
          _ = Real.sqrt (M1 / 4) := by
                dsimp only [r]
                rw [Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) hN_pos.le),
                  mul_div_cancel₀ _ hN_pos.ne']
      have hpow_le : sampleChannelPower N nu ω ≤ M1 / 4 := by
        rw [sampleChannelPower_def]
        calc
          ‖sampleChannelSum N nu ω‖ ^ 2
              ≤ (Real.sqrt (M1 / 4)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
          _ = M1 / 4 := Real.sq_sqrt (by linarith)
      linarith
    have hE_meas : ∀ n : Fin N,
        MeasurableSet[MeasurableSpace.comap (fun ω : ChannelSample N ↦ ω n) inferInstance]
          (E n) := fun n ↦
      ⟨{x : ChannelElementSample | ‖x.1 0‖ ≤ r ∧ ‖x.2.1 0‖ ≤ r},
        (isClosed_le (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
          continuous_const).measurableSet.inter
          (isClosed_le (continuous_norm.comp
            ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)))
            continuous_const).measurableSet,
        by ext ω; simp [E, hopOne_apply, hopTwo_apply]⟩
    have hE_pos : ∀ n : Fin N, 0 < channelMeasure N B Omega_g Omega_h (E n) := by
      intro n
      have hind := indepFun_norm_hopOne_norm_hopTwo N B Omega_g Omega_h n
      have hEq_inter : E n =
          (fun ω ↦ ‖hopOne N n ω‖) ⁻¹' Set.Iic r ∩
            (fun ω ↦ ‖hopTwo N n ω‖) ⁻¹' Set.Iic r := by ext ω; simp [E]
      rw [hEq_inter,
        hind.meas_inter ⟨Set.Iic r, measurableSet_Iic, rfl⟩ ⟨Set.Iic r, measurableSet_Iic, rfl⟩]
      have hm1 : Measurable (fun ω : ChannelSample N ↦ ‖hopOne N n ω‖) :=
        continuous_norm.measurable.comp (measurable_hopOne N n)
      have hm2 : Measurable (fun ω : ChannelSample N ↦ ‖hopTwo N n ω‖) :=
        continuous_norm.measurable.comp (measurable_hopTwo N n)
      rw [← Measure.map_apply hm1 measurableSet_Iic, (hasLaw_norm_hopOne N B hg Omega_h n).map_eq,
        ← Measure.map_apply hm2 measurableSet_Iic, (hasLaw_norm_hopTwo N B Omega_g hh n).map_eq]
      exact ENNReal.mul_pos (weibullMeasure_two_Iic_pos (Real.sqrt_pos.mpr hg) hr_pos).ne'
        (weibullMeasure_two_Iic_pos (Real.sqrt_pos.mpr hh) hr_pos).ne'
    have hinter_pos : 0 < channelMeasure N B Omega_g Omega_h (⋂ n : Fin N, E n) := by
      rw [(iIndepFun_channelElement N B Omega_g Omega_h).meas_iInter hE_meas]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun n _ ↦ (hE_pos n).ne')
    exact lt_of_lt_of_le hinter_pos (measure_mono hE_sub)
  linarith

end NonDegeneracyAndSpecializations

end Papers.arxiv_2609_14037

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_39895.PeriodicCertificate
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Four-Sample Periodic Input Design and Individual Stabilizability Achievability

Formalizes Section IV-B (`\label{sec:construction}`) of Peregudin and Dinh (`arXiv:2609.39895v1`),
analyzing the four-sample periodic pattern `(1, 1, -1, -1)` for subcritical drifts `|a| < 1`
and the single-sample unit pulse for `|a| ≥ 1`, proving that every noise level strictly below
`ε_1^⋆` is achievable on finite horizons.

## Main declarations

* `Papers.«arxiv-2609.39895».fourSampleSeq`: four-sample periodic input `(1, 1, -1, -1)`.
* `Papers.«arxiv-2609.39895».isPeriodicSeq_fourSampleSeq`,
  `Papers.«arxiv-2609.39895».isBoundedInput_fourSampleSeq`: periodicity (`p = 4`) and unit
  amplitude bound for `fourSampleSeq`.
* `Papers.«arxiv-2609.39895».fourSampleSeq_achieves_subcritical`: for every `a ∈ ℝ` and every
  `0 ≤ δ < (1 + √((1 + a²)/2))⁻¹`, `fourSampleSeq` achieves individual stabilizability for
  all sufficiently large horizons `T ≥ T₀`.
* `Papers.«arxiv-2609.39895».singleSample_achieves_unstable`: for any `a ∈ ℝ` (applied in
  Section IV-B for `|a| ≥ 1`) and `0 ≤ δ < 1 / 2`, a single-sample unit input achieves individual
  stabilizability.
* `Papers.«arxiv-2609.39895».exists_successfulInput_individual_of_lt`: every `0 ≤ ε < ε_1^⋆`
  admits a finite-horizon individually stabilizing input.
* `Papers.«arxiv-2609.39895».individualCeilingFormula_le_liminf_noiseThreshold`: asymptotic
  achievability `ε_1^⋆ ≤ liminf_{T → ∞} ε_1(T)`.

## Source correspondence

* Section IV-B: `fourSampleSeq`, `isPeriodicSeq_fourSampleSeq`, `isBoundedInput_fourSampleSeq`,
  `fourSampleSeq_achieves_subcritical`, `singleSample_achieves_unstable`,
  `exists_successfulInput_individual_of_lt`, `individualCeilingFormula_le_liminf_noiseThreshold`.
-/

public section

namespace Papers.arxiv_2609_39895

/-! ### Section IV-B: Four-Sample Periodic Design and Single-Sample Unstable Design -/

/-- Four-sample periodic input repeating `(1, 1, -1, -1)`. -/
def fourSampleSeq (k : ℕ) : ℝ :=
  match k % 4 with
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | _ => -1

theorem fourSampleSeq_def (k : ℕ) :
    fourSampleSeq k = match k % 4 with | 0 => 1 | 1 => 1 | 2 => -1 | _ => -1 := by
  unfold fourSampleSeq; rfl

theorem isPeriodicSeq_fourSampleSeq : IsPeriodicSeq 4 fourSampleSeq := by
  rw [isPeriodicSeq_def]
  refine ⟨by norm_num, fun k ↦ ?_⟩
  simp only [fourSampleSeq_def, Nat.add_mod_right]

theorem isBoundedInput_fourSampleSeq (T : ℕ) : isBoundedInput 1 T fourSampleSeq := by
  rw [isBoundedInput_def]
  intro k _
  unfold fourSampleSeq
  split <;> norm_num

private theorem sum_range_four {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ k ∈ Finset.range 4, f k = f 0 + f 1 + f 2 + f 3 := by
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, add_assoc]

private theorem exp_neg_half_pi_mul_I (n : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / (4 : ℂ)) = (-Complex.I) ^ n := by
  have harg : -2 * Real.pi * Complex.I * (n : ℂ) / (4 : ℂ) =
      (n : ℂ) * ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, mul_assoc, Complex.exp_nat_mul, Complex.exp_mul_I]
  have hcos : Complex.cos ((-Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, neg_div, Real.cos_neg, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsin : Complex.sin ((-Real.pi / 2 : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_sin, neg_div, Real.sin_neg, Real.sin_pi_div_two, Complex.ofReal_neg,
      Complex.ofReal_one]
  rw [hcos, hsin]
  congr 1
  ring

private theorem fourSampleSeq_zero : fourSampleSeq 0 = 1 := by unfold fourSampleSeq; norm_num
private theorem fourSampleSeq_one : fourSampleSeq 1 = 1 := by unfold fourSampleSeq; norm_num
private theorem fourSampleSeq_two : fourSampleSeq 2 = -1 := by unfold fourSampleSeq; norm_num
private theorem fourSampleSeq_three : fourSampleSeq 3 = -1 := by unfold fourSampleSeq; norm_num

private theorem dftCoeff_fourSampleSeq_zero : dftCoeff 4 fourSampleSeq 0 = 0 := by
  rw [dftCoeff_def, sum_range_four]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one,
    fourSampleSeq_zero, fourSampleSeq_one, fourSampleSeq_two, fourSampleSeq_three]
  norm_num

private theorem dftCoeff_fourSampleSeq_one :
    dftCoeff 4 fourSampleSeq 1 = (1 - Complex.I) / 2 := by
  rw [dftCoeff_def, sum_range_four]
  have hterm : ∀ k : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) * (k : ℂ) / ((4 : ℕ) : ℂ)) =
        (-Complex.I) ^ k := by
    intro k
    simpa [Nat.cast_one, mul_one] using exp_neg_half_pi_mul_I k
  simp only [hterm, fourSampleSeq_zero, fourSampleSeq_one, fourSampleSeq_two,
    fourSampleSeq_three]
  norm_num [pow_succ, Complex.I_sq]
  ring

private theorem dftCoeff_fourSampleSeq_two : dftCoeff 4 fourSampleSeq 2 = 0 := by
  rw [dftCoeff_def, sum_range_four]
  have hterm : ∀ k : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) * (k : ℂ) / ((4 : ℕ) : ℂ)) =
        (-1 : ℂ) ^ k := by
    intro k
    have harg : -2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) * (k : ℂ) / ((4 : ℕ) : ℂ) =
        (k : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, mul_assoc, Complex.exp_nat_mul, Complex.exp_mul_I]
    have hcos : Complex.cos ((-Real.pi : ℝ) : ℂ) = -1 := by
      rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one]
    have hsin : Complex.sin ((-Real.pi : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi, neg_zero, Complex.ofReal_zero]
    rw [hcos, hsin]
    congr 1
    ring
  simp only [hterm, fourSampleSeq_zero, fourSampleSeq_one, fourSampleSeq_two,
    fourSampleSeq_three]
  norm_num

private theorem dftCoeff_fourSampleSeq_three :
    dftCoeff 4 fourSampleSeq 3 = (1 + Complex.I) / 2 := by
  rw [dftCoeff_def, sum_range_four]
  have hterm : ∀ k : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) * (k : ℂ) / ((4 : ℕ) : ℂ)) =
        Complex.I ^ k := by
    intro k
    have harg : -2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) * (k : ℂ) / ((4 : ℕ) : ℂ) =
        (k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
          ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_assoc,
      Complex.exp_nat_mul, Complex.exp_mul_I]
    have hcos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    rw [hcos, hsin]
    congr 1
    ring
  simp only [hterm, fourSampleSeq_zero, fourSampleSeq_one, fourSampleSeq_two,
    fourSampleSeq_three]
  norm_num [pow_succ, Complex.I_sq]
  ring

private theorem trigKernel_fourSample_one (t : ℝ) :
    trigKernel t (fourierFreq 4 1) = 1 + t ^ 2 := by
  rw [trigKernel_def, fourierFreq_def]
  have hfreq : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast; ring
  rw [hfreq, Real.cos_pi_div_two]
  ring

private theorem trigKernel_fourSample_three (t : ℝ) :
    trigKernel t (fourierFreq 4 3) = 1 + t ^ 2 := by
  rw [trigKernel_def, fourierFreq_def]
  have hfreq : 2 * Real.pi * ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 2 := by
    push_cast; ring
  rw [hfreq, Real.cos_two_pi_sub, Real.cos_pi_div_two]
  ring

/-- The four-sample periodic pattern `(1, 1, -1, -1)` establishes individual stabilizability
for every drift `a ∈ ℝ`, every noise level `0 ≤ δ < (1 + √((1 + a²)/2))⁻¹`, and all
sufficiently large integer horizons `T ≥ T₀` (Section IV-B). -/
theorem fourSampleSeq_achieves_subcritical {a delta : ℝ} (hdelta0 : 0 ≤ delta)
    (hdelta : delta < 1 / (1 + Real.sqrt ((1 + a ^ 2) / 2))) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      IsSuccessfulInput .individual a 1 1 T fourSampleSeq delta := by
  let s : ℝ := Real.sqrt ((1 + a ^ 2) / 2)
  have hs_sq : s ^ 2 = (1 + a ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let delta1 : ℝ := 1 / (1 + s)
  have hdelta1_pos : 0 < delta1 := by dsimp [delta1]; positivity
  have hpos_freq : ∀ j ∈ Finset.range 4,
      dftCoeff 4 fourSampleSeq j ≠ 0 → 0 < trigKernel a (fourierFreq 4 j) := by
    intro j hj hne
    have hj_lt : j < 4 := Finset.mem_range.mp hj
    interval_cases j
    · exact absurd dftCoeff_fourSampleSeq_zero hne
    · rw [trigKernel_fourSample_one]; positivity
    · exact absurd dftCoeff_fourSampleSeq_two hne
    · rw [trigKernel_fourSample_three]; positivity
  rcases periodic_finite_record_bound hs_pos isPeriodicSeq_fourSampleSeq hpos_freq with ⟨C, hC⟩
  have hspec_bound : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ∀ T : ℕ, 1 ≤ T → (T : ℝ) * ((1 + s * lam ^ 2) * delta1 ^ 2) - C ≤
        energyFunctional a s lam T fourSampleSeq := by
    intro lam hlam T hT1
    have hsum_eval : ∑ j ∈ Finset.range 4,
        (s * trigKernel lam (fourierFreq 4 j)) /
          (trigKernel a (fourierFreq 4 j) + s * trigKernel lam (fourierFreq 4 j)) *
          Complex.normSq (dftCoeff 4 fourSampleSeq j) =
        (1 + lam ^ 2) / (2 * s + 1 + lam ^ 2) := by
      rw [sum_range_four]
      simp only [dftCoeff_fourSampleSeq_zero, dftCoeff_fourSampleSeq_one,
        dftCoeff_fourSampleSeq_two, dftCoeff_fourSampleSeq_three,
        trigKernel_fourSample_one, trigKernel_fourSample_three, map_zero, mul_zero,
        zero_add, add_zero]
      have hnsq1 : Complex.normSq ((1 - Complex.I) / 2) = 1 / 2 := by
        simp [Complex.normSq_sub]
        norm_num
      have hnsq3 : Complex.normSq ((1 + Complex.I) / 2) = 1 / 2 := by
        simp [Complex.normSq_add]
        norm_num
      rw [hnsq1, hnsq3]
      have ha_eq : 1 + a ^ 2 = 2 * s ^ 2 := by linarith
      rw [ha_eq]
      have hden : 2 * s ^ 2 + s * (1 + lam ^ 2) ≠ 0 := by positivity
      have hden2 : 2 * s + 1 + lam ^ 2 ≠ 0 := by positivity
      field_simp [hs_pos.ne', hden, hden2]
      ring
    have hchord : (1 + s * lam ^ 2) * delta1 ^ 2 ≤ (1 + lam ^ 2) / (2 * s + 1 + lam ^ 2) := by
      have hden1 : 0 < (1 + s) ^ 2 := by positivity
      have hden2 : 0 < 2 * s + 1 + lam ^ 2 := by positivity
      dsimp [delta1]
      rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ hden1 hden2]
      have hlam_sq : lam ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_le.mpr hlam, abs_nonneg lam]
      have hdiff : (1 + lam ^ 2) * (1 + s) ^ 2 - (1 + s * lam ^ 2) * (2 * s + 1 + lam ^ 2) =
          s * (1 - lam ^ 2) * (s + lam ^ 2) := by ring
      have hnonneg : 0 ≤ s * (1 - lam ^ 2) * (s + lam ^ 2) := by
        have : 0 ≤ 1 - lam ^ 2 := by linarith
        have : 0 ≤ s + lam ^ 2 := by positivity
        positivity
      linarith
    have hC_T := hC T hT1 lam hlam
    rw [hsum_eval] at hC_T
    have hmul := mul_le_mul_of_nonneg_left hchord (Nat.cast_nonneg T)
    linarith
  have hgap_pos : 0 < delta1 ^ 2 - delta ^ 2 := by
    have hlt : delta < delta1 := hdelta
    nlinarith
  let T₀ : ℕ := max 1 (Nat.floor (max 0 C / (delta1 ^ 2 - delta ^ 2)) + 1)
  refine ⟨T₀, le_max_left _ _, fun T hT ↦ ?_⟩
  have hT_large : C < (delta1 ^ 2 - delta ^ 2) * (T : ℝ) := by
    have hfloor : max 0 C / (delta1 ^ 2 - delta ^ 2) < (T : ℝ) := by
      have hle1 : Nat.floor (max 0 C / (delta1 ^ 2 - delta ^ 2)) + 1 ≤ T :=
        le_trans (le_max_right _ _) hT
      have hlt2 : max 0 C / (delta1 ^ 2 - delta ^ 2) <
          (Nat.floor (max 0 C / (delta1 ^ 2 - delta ^ 2)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hle3 : ((Nat.floor (max 0 C / (delta1 ^ 2 - delta ^ 2)) + 1 : ℕ) : ℝ) ≤ (T : ℝ) :=
        Nat.cast_le.mpr hle1
      push_cast at hle3
      linarith
    have hmul := (div_lt_iff₀ hgap_pos).mp hfloor
    linarith [le_max_right (0 : ℝ) C]
  rw [isSuccessfulInput_def]
  refine ⟨hdelta0, isBoundedInput_fourSampleSeq T, fun w hw ↦ ?_⟩
  rw [levelProp_individual, isIndividuallyStabilizable_iff]
  intro p hp ⟨hβ, hα⟩
  have hp1_ne : p.1 ≠ 0 := by
    intro h0; simp [h0] at hα; norm_num at hα
  let lam : ℝ := 1 / p.1
  have hlam : lam ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le]
    dsimp [lam]
    rw [abs_div, abs_one]
    exact div_le_one_of_le₀ hα (abs_nonneg _)
  let x : ℕ → ℝ := scalarTrajectory a 1 fourSampleSeq w
  let y : ℕ → ℝ := fun k ↦ x (k + 1)
  have hshift : shiftBackward y = x := by
    ext k
    cases k with
    | zero => simp [x]
    | succ k => simp [y]
  have hFw : (fun k ↦ opF a y k - fourSampleSeq k) = w := by
    ext k
    simp only [opF_apply]
    rw [hshift]
    simp only [y, x, scalarTrajectory_succ]
    ring
  have hres : l2NormSq T (fun k ↦ y k - p.1 * x k) ≤ delta ^ 2 * (T : ℝ) := by
    have hp_mem := (mem_consistentModels_iff T fourSampleSeq x delta p).mp hp
    simp only [hβ, zero_mul, sub_zero] at hp_mem
    exact hp_mem
  have hGy : opG lam y = fun k ↦ -lam * (y k - p.1 * x k) := by
    ext k
    simp only [opG_apply]
    rw [hshift]
    dsimp [lam]
    field_simp [hp1_ne]
    ring
  have hGy_norm : l2NormSq T (opG lam y) ≤ lam ^ 2 * (delta ^ 2 * (T : ℝ)) := by
    rw [hGy, l2NormSq_smul, neg_sq]
    exact mul_le_mul_of_nonneg_left hres (sq_nonneg lam)
  have hw_sq : l2NormSq T w ≤ delta ^ 2 * (T : ℝ) :=
    (isAdmissibleDisturbance_iff_sq hdelta0 T w).mp hw
  have hJ_ub : energyFunctional a s lam T fourSampleSeq ≤
      (T : ℝ) * ((1 + s * lam ^ 2) * delta ^ 2) := by
    have h1 : energyFunctional a s lam T fourSampleSeq ≤
        l2NormSq T (fun k ↦ opF a y k - fourSampleSeq k) + s * l2NormSq T (opG lam y) :=
      energyFunctional_le hs_pos.le T fourSampleSeq y
    rw [hFw] at h1
    nlinarith
  have hJ_lb := hspec_bound lam hlam T (le_trans (le_max_left _ _) hT)
  have hquad_ge : (delta1 ^ 2 - delta ^ 2) * (T : ℝ) ≤
      (T : ℝ) * (1 + s * lam ^ 2) * (delta1 ^ 2 - delta ^ 2) := by
    have h1 : 1 ≤ 1 + s * lam ^ 2 := by nlinarith [sq_nonneg lam]
    have h2 : 0 ≤ (T : ℝ) * (delta1 ^ 2 - delta ^ 2) :=
      mul_nonneg (Nat.cast_nonneg T) hgap_pos.le
    nlinarith
  linarith

/-- For any drift `a ∈ ℝ` (applied for `|a| ≥ 1` in Section IV-B), a single sample with unit input
`q_0 = 1` achieves individual stabilizability at every noise level `0 ≤ δ < 1 / 2`. -/
theorem singleSample_achieves_unstable {a delta : ℝ} (hdelta0 : 0 ≤ delta)
    (hdelta : delta < 1 / 2) :
    IsSuccessfulInput .individual a 1 1 1 (fun _ ↦ 1) delta := by
  rw [isSuccessfulInput_def]
  refine ⟨hdelta0, ?_, fun w hw ↦ ?_⟩
  · rw [isBoundedInput_def]
    intro k _
    norm_num
  rw [levelProp_individual, isIndividuallyStabilizable_iff]
  intro p hp ⟨hβ, _⟩
  have hw0_sq : (w 0) ^ 2 ≤ delta ^ 2 := by
    have h1 := (isAdmissibleDisturbance_iff_sq hdelta0 1 w).mp hw
    simpa [l2NormSq_def] using h1
  have hw0_abs : |w 0| ≤ delta := by
    rw [← sq_le_sq₀ (abs_nonneg _) hdelta0, sq_abs]
    exact hw0_sq
  have hp_mem := (mem_consistentModels_iff 1 (fun _ ↦ 1)
    (scalarTrajectory a 1 (fun _ ↦ 1) w) delta p).mp hp
  simp only [l2NormSq_def, Finset.range_one, Finset.sum_singleton, scalarTrajectory_succ,
    scalarTrajectory_zero, mul_zero, zero_add, one_mul, hβ, sub_zero, Nat.cast_one] at hp_mem
  have h1w_abs : |1 + w 0| ≤ delta := by
    rw [← sq_le_sq₀ (abs_nonneg _) hdelta0, sq_abs]
    linarith
  have htri : (1 : ℝ) ≤ |1 + w 0| + |w 0| := by
    have h1 := abs_add_le (1 + w 0) (-w 0)
    simpa using h1
  linarith

/-- Every noise level strictly below the closed-form individual ceiling `ε_1^⋆` admits a
finite-horizon successful input. -/
theorem exists_successfulInput_individual_of_lt {a b uBar eps : ℝ} (hb : b ≠ 0)
    (huBar : 0 < uBar) (heps0 : 0 ≤ eps) (heps : eps < individualCeilingFormula a b uBar) :
    ∃ T : ℕ, 1 ≤ T ∧ ∃ u : ℕ → ℝ, IsSuccessfulInput .individual a b uBar T u eps := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  have hsgn_sq : (b / |b|) * (b / |b|) = 1 := by
    have habs : |b| * |b| = b * b := abs_mul_abs_self b
    field_simp [hb, abs_ne_zero.mpr hb]
    linarith
  rw [individualCeilingFormula_def] at heps
  split_ifs at heps with ha
  · have hdelta0 : 0 ≤ eps / (|b| * uBar) := div_nonneg heps0 hbu.le
    have hdelta : eps / (|b| * uBar) < 1 / (1 + Real.sqrt ((1 + a ^ 2) / 2)) := by
      rw [div_lt_div_iff₀ hbu (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at heps
      linarith
    rcases fourSampleSeq_achieves_subcritical hdelta0 hdelta with ⟨T₀, hT₀, hsucc⟩
    refine ⟨T₀, hT₀, fun k ↦ (b / |b|) * uBar * fourSampleSeq k, ?_⟩
    rw [isSuccessfulInput_norm_iff hb huBar]
    have hq_eq : (fun k ↦ (b / |b|) * ((b / |b|) * uBar * fourSampleSeq k / uBar)) =
        fourSampleSeq := by
      ext k
      have h1 : (b / |b|) * uBar * fourSampleSeq k / uBar =
          (b / |b|) * fourSampleSeq k := by
        field_simp [huBar.ne']
      rw [h1, ← mul_assoc, hsgn_sq, one_mul]
    rw [hq_eq]
    exact hsucc T₀ le_rfl
  · push Not at ha
    have hdelta0 : 0 ≤ eps / (|b| * uBar) := div_nonneg heps0 hbu.le
    have hdelta : eps / (|b| * uBar) < 1 / 2 := by
      rw [div_lt_iff₀ hbu]
      linarith
    refine ⟨1, le_rfl, fun _ ↦ (b / |b|) * uBar, ?_⟩
    rw [isSuccessfulInput_norm_iff hb huBar]
    have hq_eq : (fun _ : ℕ ↦ (b / |b|) * ((b / |b|) * uBar / uBar)) = fun _ ↦ 1 := by
      ext _
      have h1 : (b / |b|) * uBar / uBar = b / |b| := mul_div_cancel_right₀ _ huBar.ne'
      rw [h1, hsgn_sq]
    rw [hq_eq]
    exact singleSample_achieves_unstable hdelta0 hdelta

private theorem bddAbove_successful_individual (a b uBar : ℝ) (T : ℕ) :
    BddAbove { r : ℝ | ∃ u : ℕ → ℝ, IsSuccessfulInput .individual a b uBar T u r } := by
  refine ⟨|b| * uBar, ?_⟩
  rintro r ⟨u, hsucc⟩
  rw [isSuccessfulInput_def] at hsucc
  rcases hsucc with ⟨hr0, hub, hsucc⟩
  by_contra hgt
  push Not at hgt
  let w : ℕ → ℝ := fun k ↦ -b * u k
  have hw : isAdmissibleDisturbance r T w := by
    rw [isAdmissibleDisturbance_def]
    refine ⟨hr0, ?_⟩
    by_cases hT0 : T = 0
    · subst hT0
      simp [l2Norm_def, l2NormSq_def]
    · have hub' := (isBoundedInput_def uBar T u).mp hub
      have huBar : 0 ≤ uBar :=
        le_trans (abs_nonneg (u 0)) (hub' 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hT0)))
      have hw_norm : l2Norm T w = |b| * l2Norm T u := by
        simpa [w, abs_neg] using l2Norm_smul T (-b) u
      rw [hw_norm]
      calc
        |b| * l2Norm T u ≤ |b| * (uBar * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left (l2Norm_le_of_isBoundedInput huBar hub) (abs_nonneg b)
        _ = (|b| * uBar) * Real.sqrt T := by ring
        _ ≤ r * Real.sqrt T := mul_le_mul_of_nonneg_right hgt.le (Real.sqrt_nonneg T)
  have htraj0 : ∀ k : ℕ, scalarTrajectory a b u w k = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [scalarTrajectory_succ, ih, w]
      ring
  have hcons : (1, 0) ∈ consistentModels T u (scalarTrajectory a b u w) r := by
    rw [mem_consistentModels_iff]
    have hres : (fun k ↦ scalarTrajectory a b u w (k + 1) - 1 * scalarTrajectory a b u w k -
        0 * u k) = fun _ ↦ 0 := by
      ext k
      rw [htraj0 (k + 1), htraj0 k]
      ring
    rw [hres, l2NormSq_const_zero]
    exact mul_nonneg (sq_nonneg r) (Nat.cast_nonneg T)
  have hlvl := hsucc w hw
  rw [levelProp_individual, isIndividuallyStabilizable_iff] at hlvl
  have hstab := hlvl (1, 0) hcons
  simp at hstab

/-- Every noise level strictly below `|b| * uBar / (1 + √((1 + a²)/2))` is eventually
achieved by `noiseThreshold .individual a b uBar T` for all sufficiently large `T`. -/
theorem individualCeilingFormula_le_liminf_noiseThreshold {a b uBar eps : ℝ} (hb : b ≠ 0)
    (huBar : 0 < uBar) (heps0 : 0 ≤ eps)
    (heps : eps < |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2))) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → eps ≤ noiseThreshold .individual a b uBar T := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  have hsgn_sq : (b / |b|) * (b / |b|) = 1 := by
    have habs : |b| * |b| = b * b := abs_mul_abs_self b
    field_simp [hb, abs_ne_zero.mpr hb]
    linarith
  have hdelta0 : 0 ≤ eps / (|b| * uBar) := div_nonneg heps0 hbu.le
  have hdelta : eps / (|b| * uBar) < 1 / (1 + Real.sqrt ((1 + a ^ 2) / 2)) := by
    rw [div_lt_div_iff₀ hbu (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at heps
    linarith
  rcases fourSampleSeq_achieves_subcritical hdelta0 hdelta with ⟨T₀, hT₀, hsucc⟩
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  rw [noiseThreshold_def]
  refine le_csSup (bddAbove_successful_individual a b uBar T) ?_
  refine ⟨fun k ↦ (b / |b|) * uBar * fourSampleSeq k, ?_⟩
  rw [isSuccessfulInput_norm_iff hb huBar]
  have hq_eq : (fun k ↦ (b / |b|) * ((b / |b|) * uBar * fourSampleSeq k / uBar)) =
      fourSampleSeq := by
    ext k
    have h1 : (b / |b|) * uBar * fourSampleSeq k / uBar =
        (b / |b|) * fourSampleSeq k := by
      field_simp [huBar.ne']
    rw [h1, ← mul_assoc, hsgn_sq, one_mul]
  rw [hq_eq]
  exact hsucc T hT

end Papers.arxiv_2609_39895

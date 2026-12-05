module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Buchholz, Stephanie Riedmüller,
   Matthew Passage, Janina Zittel, "Benchmarking Realistic Synthetic Instances Against a
   Large-Scale District Heating Network: A Multi-Objective Optimization Study for Berlin",
   arXiv:2606.02195, https://arxiv.org/abs/2606.02195. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Temporal Profiles for Synthetic District Heating Instances

This module formalizes the temporal-profile generation procedures from the paper in Lean with
standard axioms:

1. **Temperature forecast profiles**: A seasonal monthly mean combined with a 6-step periodic
   diurnal cosine wave modulated by independent uniform amplitudes on `[-4, 4]`.
2. **Aggregate heat demand profiles**: A seasonally structured first-order autoregressive process
   with segment-specific midpoint level and six-sigma-range dispersion, Gaussian innovations,
   uniform initial draw, and interval clipping to prescribed seasonal bounds.
3. **Spatial demand disaggregation**: Splitting the aggregate demand across `n` demand nodes via
   persistent symmetric Dirichlet shares perturbed by independent unit-scale Gamma multipliers.

## Main definitions

* `Papers.arxiv_2606_02195.intradayPos`, `Papers.arxiv_2606_02195.diurnalHarmonic`,
  `Papers.arxiv_2606_02195.tempProfile`, `Papers.arxiv_2606_02195.tempAmpLaw`
* `Papers.arxiv_2606_02195.segmentMean`, `Papers.arxiv_2606_02195.segmentDisp`,
  `Papers.arxiv_2606_02195.clipInterval`, `Papers.arxiv_2606_02195.ar1ClippedStep`,
  `Papers.arxiv_2606_02195.ar1ClippedTrajectory`,
  `Papers.arxiv_2606_02195.demandNoiseLaw`
* `Papers.arxiv_2606_02195.dirichletShape`, `Papers.arxiv_2606_02195.spatialBaseLaw`,
  `Papers.arxiv_2606_02195.gammaNoiseLaw`, `Papers.arxiv_2606_02195.spatialShare`,
  `Papers.arxiv_2606_02195.nodalDemand`

## Source correspondence

Corresponds to the generation of temporal profiles (temperature forecast profiles, aggregate heat
demand AR(1) process with clipping, and Dirichlet-Gamma spatial disaggregation) of
`arXiv:2606.02195`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace Papers.arxiv_2606_02195

/-! ### Temperature forecast profiles -/

/-- Intra-day position `k(t) = (t - 1) mod 6` for 4-hour time steps starting at `t = 1`. -/
def intradayPos (t : ℕ) : ℕ :=
  (t - 1) % 6

/-- Definitional unfolding lemma for `intradayPos`. -/
theorem intradayPos_def (t : ℕ) : intradayPos t = (t - 1) % 6 := rfl

/-- The intra-day position takes values strictly below `6`. -/
theorem intradayPos_lt_six (t : ℕ) : intradayPos t < 6 :=
  Nat.mod_lt _ (by decide)

/-- The intra-day position is `6`-periodic on positive time steps `t ≥ 1`. -/
theorem intradayPos_add_six {t : ℕ} (ht : 1 ≤ t) :
    intradayPos (t + 6) = intradayPos t := by
  have hsub : t + 6 - 1 = t - 1 + 6 := by omega
  simp only [intradayPos, hsub, Nat.add_mod_right]

/-- Adding any multiple of `6` steps preserves the intra-day position for `t ≥ 1`. -/
theorem intradayPos_add_mul_six {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    intradayPos (t + 6 * m) = intradayPos t := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_add, mul_one, ← add_assoc, intradayPos_add_six (by omega), ih]

noncomputable section

/-- Stylized diurnal cosine factor `-cos((π / 3) * k(t))`. -/
def diurnalHarmonic (t : ℕ) : ℝ :=
  -Real.cos (Real.pi / 3 * (intradayPos t : ℝ))

/-- Definitional unfolding lemma for `diurnalHarmonic`. -/
theorem diurnalHarmonic_def (t : ℕ) :
    diurnalHarmonic t = -Real.cos (Real.pi / 3 * (intradayPos t : ℝ)) := rfl

/-- The diurnal harmonic is `6`-periodic on positive time steps `t ≥ 1`. -/
theorem diurnalHarmonic_add_six {t : ℕ} (ht : 1 ≤ t) :
    diurnalHarmonic (t + 6) = diurnalHarmonic t := by
  simp only [diurnalHarmonic, intradayPos_add_six ht]

/-- Adding any multiple of `6` steps preserves the diurnal harmonic for `t ≥ 1`. -/
theorem diurnalHarmonic_add_mul_six {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    diurnalHarmonic (t + 6 * m) = diurnalHarmonic t := by
  simp only [diurnalHarmonic, intradayPos_add_mul_six ht m]

/-- Exact value of the diurnal harmonic at intra-day position `0`. -/
theorem diurnalHarmonic_of_intradayPos_zero {t : ℕ} (h : intradayPos t = 0) :
    diurnalHarmonic t = -1 := by
  rw [diurnalHarmonic, h, Nat.cast_zero, mul_zero, Real.cos_zero]

/-- Exact value of the diurnal harmonic at intra-day position `1`. -/
theorem diurnalHarmonic_of_intradayPos_one {t : ℕ} (h : intradayPos t = 1) :
    diurnalHarmonic t = -1 / 2 := by
  rw [diurnalHarmonic, h, Nat.cast_one, mul_one, Real.cos_pi_div_three]
  ring

/-- Exact value of the diurnal harmonic at intra-day position `2`. -/
theorem diurnalHarmonic_of_intradayPos_two {t : ℕ} (h : intradayPos t = 2) :
    diurnalHarmonic t = 1 / 2 := by
  rw [diurnalHarmonic, h]
  norm_num
  rw [show Real.pi / 3 * 2 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

/-- Exact value of the diurnal harmonic at intra-day position `3`. -/
theorem diurnalHarmonic_of_intradayPos_three {t : ℕ} (h : intradayPos t = 3) :
    diurnalHarmonic t = 1 := by
  rw [diurnalHarmonic, h]
  norm_num

/-- Exact value of the diurnal harmonic at intra-day position `4`. -/
theorem diurnalHarmonic_of_intradayPos_four {t : ℕ} (h : intradayPos t = 4) :
    diurnalHarmonic t = 1 / 2 := by
  rw [diurnalHarmonic, h]
  norm_num
  rw [show Real.pi / 3 * 4 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]
  ring

/-- Exact value of the diurnal harmonic at intra-day position `5`. -/
theorem diurnalHarmonic_of_intradayPos_five {t : ℕ} (h : intradayPos t = 5) :
    diurnalHarmonic t = -1 / 2 := by
  rw [diurnalHarmonic, h]
  norm_num
  rw [show Real.pi / 3 * 5 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
    Real.cos_pi_div_three]

@[simp]
theorem diurnalHarmonic_one : diurnalHarmonic 1 = -1 :=
  diurnalHarmonic_of_intradayPos_zero rfl

@[simp]
theorem diurnalHarmonic_two : diurnalHarmonic 2 = -1 / 2 :=
  diurnalHarmonic_of_intradayPos_one rfl

@[simp]
theorem diurnalHarmonic_three : diurnalHarmonic 3 = 1 / 2 :=
  diurnalHarmonic_of_intradayPos_two rfl

@[simp]
theorem diurnalHarmonic_four : diurnalHarmonic 4 = 1 :=
  diurnalHarmonic_of_intradayPos_three rfl

@[simp]
theorem diurnalHarmonic_five : diurnalHarmonic 5 = 1 / 2 :=
  diurnalHarmonic_of_intradayPos_four rfl

@[simp]
theorem diurnalHarmonic_six : diurnalHarmonic 6 = -1 / 2 :=
  diurnalHarmonic_of_intradayPos_five rfl

/-- Over any `6` consecutive positive time steps, the diurnal harmonic values sum to zero. -/
theorem sum_diurnalHarmonic_six {t₀ : ℕ} (ht : 1 ≤ t₀) :
    ∑ i ∈ Finset.range 6, diurnalHarmonic (t₀ + i) = 0 := by
  induction t₀, ht using Nat.le_induction with
  | base =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
  | succ t₀ ht ih =>
      have h1 : ∑ i ∈ Finset.range 6, diurnalHarmonic (t₀ + 1 + i) =
          (∑ i ∈ Finset.range 5, diurnalHarmonic (t₀ + (i + 1))) +
            diurnalHarmonic (t₀ + 6) := by
        rw [Finset.sum_range_succ]
        refine congrArg₂ (· + ·) ?_ (congrArg diurnalHarmonic (by omega))
        exact Finset.sum_congr rfl fun i _ ↦ congrArg diurnalHarmonic (by omega)
      have h0 : ∑ i ∈ Finset.range 6, diurnalHarmonic (t₀ + i) =
          diurnalHarmonic t₀ + ∑ i ∈ Finset.range 5, diurnalHarmonic (t₀ + (i + 1)) := by
        rw [Finset.sum_range_succ', add_comm, add_zero]
      rw [h1, diurnalHarmonic_add_six ht, add_comm, ← h0, ih]

/-- Finite-index `Fin 6` version of `sum_diurnalHarmonic_six`. -/
theorem sum_diurnalHarmonic_fin_six {t₀ : ℕ} (ht : 1 ≤ t₀) :
    ∑ i : Fin 6, diurnalHarmonic (t₀ + i.1) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (f := fun i ↦ diurnalHarmonic (t₀ + i))]
  exact sum_diurnalHarmonic_six ht

/-- The diurnal harmonic has magnitude at most `1` at every time step. -/
theorem abs_diurnalHarmonic_le_one (t : ℕ) : |diurnalHarmonic t| ≤ 1 := by
  rw [diurnalHarmonic, abs_neg]
  exact Real.abs_cos_le_one _

/-- Intra-day temperature deviation `δ_t = ξ_t * (-cos((π / 3) * k(t)))` for amplitude `ξ`. -/
def tempDeviation (ξ : ℝ) (t : ℕ) : ℝ :=
  ξ * diurnalHarmonic t

/-- Definitional unfolding lemma for `tempDeviation`. -/
theorem tempDeviation_def (ξ : ℝ) (t : ℕ) :
    tempDeviation ξ t = ξ * diurnalHarmonic t := rfl

/-- Temperature forecast profile `θ_t = θ̄_{s(t)} + ξ_t * (-cos((π / 3) * k(t)))`. -/
def tempProfile (month : ℕ → Fin 12) (meanTemp : Fin 12 → ℝ) (ξ : ℕ → ℝ) (t : ℕ) : ℝ :=
  meanTemp (month t) + ξ t * diurnalHarmonic t

/-- Definitional unfolding lemma for `tempProfile`. -/
theorem tempProfile_def (month : ℕ → Fin 12) (meanTemp : Fin 12 → ℝ) (ξ : ℕ → ℝ) (t : ℕ) :
    tempProfile month meanTemp ξ t = meanTemp (month t) + ξ t * diurnalHarmonic t := rfl

/-- Deviation of the temperature profile from the monthly mean is bounded by `|ξ t|`. -/
theorem abs_tempProfile_sub_mean_le (month : ℕ → Fin 12) (meanTemp : Fin 12 → ℝ)
    (ξ : ℕ → ℝ) (t : ℕ) :
    |tempProfile month meanTemp ξ t - meanTemp (month t)| ≤ |ξ t| := by
  rw [tempProfile, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_diurnalHarmonic_le_one t)

/-- Uniform probability law `U(-4, 4)` for the diurnal temperature amplitude factor `ξ_t`. -/
def tempAmpLaw : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-4) 4

/-- Definitional unfolding lemma for `tempAmpLaw`. -/
theorem tempAmpLaw_def : tempAmpLaw = TauCeti.Probability.uniformMeasure (-4) 4 := rfl

/-- `tempAmpLaw` is a probability measure. -/
instance isProbabilityMeasure_tempAmpLaw : IsProbabilityMeasure tempAmpLaw :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- The mean of the temperature amplitude law `tempAmpLaw` is `0`. -/
theorem integral_id_tempAmpLaw : ∫ x, x ∂tempAmpLaw = 0 := by
  rw [tempAmpLaw, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
  norm_num

/-- The variance of the temperature amplitude law `tempAmpLaw` is `16 / 3`. -/
theorem variance_id_tempAmpLaw : variance id tempAmpLaw = 16 / 3 := by
  rw [tempAmpLaw, TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]
  norm_num

/-- Under `tempAmpLaw`, the intra-day temperature deviation has expectation `0`. -/
theorem integral_tempDeviation_tempAmpLaw (t : ℕ) :
    ∫ x, tempDeviation x t ∂tempAmpLaw = 0 := by
  simp_rw [tempDeviation]
  rw [integral_mul_const, integral_id_tempAmpLaw, zero_mul]

/-- Almost every sample under `tempAmpLaw` satisfies `|x| ≤ 4`. -/
theorem ae_abs_id_tempAmpLaw_le_four : ∀ᵐ x ∂tempAmpLaw, |x| ≤ 4 := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (-4 : ℝ)) (b := 4)]
    with x hx
  exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

/-- Almost surely under `tempAmpLaw`, the intra-day temperature deviation has magnitude at most
`4` at every time step. -/
theorem ae_abs_tempDeviation_le_four :
    ∀ᵐ x ∂tempAmpLaw, ∀ t : ℕ, |tempDeviation x t| ≤ 4 := by
  filter_upwards [ae_abs_id_tempAmpLaw_le_four] with x hx t
  rw [tempDeviation, abs_mul]
  calc |x| * |diurnalHarmonic t|
    _ ≤ 4 * 1 := mul_le_mul hx (abs_diurnalHarmonic_le_one t) (abs_nonneg _) (by norm_num)
    _ = 4 := mul_one 4

/-! ### Heat demand AR(1) and clipping -/

/-- Segment-specific reference level `μ_s = (dLo + dHi) / 2`. -/
def segmentMean (dLo dHi : ℝ) : ℝ :=
  (dLo + dHi) / 2

/-- Definitional unfolding lemma for `segmentMean`. -/
theorem segmentMean_def (dLo dHi : ℝ) : segmentMean dLo dHi = (dLo + dHi) / 2 := rfl

/-- Segment-specific dispersion `σ_s = (dHi - dLo) / 6`. -/
def segmentDisp (dLo dHi : ℝ) : ℝ :=
  (dHi - dLo) / 6

/-- Definitional unfolding lemma for `segmentDisp`. -/
theorem segmentDisp_def (dLo dHi : ℝ) : segmentDisp dLo dHi = (dHi - dLo) / 6 := rfl

/-- Lower endpoint expressed as `μ_s - 3 * σ_s`. -/
theorem segmentMean_sub_three_mul_segmentDisp (dLo dHi : ℝ) :
    segmentMean dLo dHi - 3 * segmentDisp dLo dHi = dLo := by
  rw [segmentMean, segmentDisp]
  ring

/-- Upper endpoint expressed as `μ_s + 3 * σ_s`. -/
theorem segmentMean_add_three_mul_segmentDisp (dLo dHi : ℝ) :
    segmentMean dLo dHi + 3 * segmentDisp dLo dHi = dHi := by
  rw [segmentMean, segmentDisp]
  ring

/-- When `dLo ≤ dHi`, the segment midpoint lies in `[dLo, dHi]`. -/
theorem segmentMean_mem_Icc {dLo dHi : ℝ} (h : dLo ≤ dHi) :
    segmentMean dLo dHi ∈ Set.Icc dLo dHi := by
  rw [segmentMean]
  exact ⟨by linarith, by linarith⟩

/-- When `dLo ≤ dHi`, the segment dispersion is nonnegative. -/
theorem segmentDisp_nonneg {dLo dHi : ℝ} (h : dLo ≤ dHi) : 0 ≤ segmentDisp dLo dHi := by
  rw [segmentDisp]
  linarith

/-- When `dLo < dHi`, the segment dispersion is strictly positive. -/
theorem segmentDisp_pos {dLo dHi : ℝ} (h : dLo < dHi) : 0 < segmentDisp dLo dHi := by
  rw [segmentDisp]
  linarith

/-- Interval clipping map `min b (max a x)` onto `[a, b]`. -/
def clipInterval (a b x : ℝ) : ℝ :=
  min b (max a x)

/-- Definitional unfolding lemma for `clipInterval`. -/
theorem clipInterval_def (a b x : ℝ) : clipInterval a b x = min b (max a x) := rfl

/-- Clipping into a nonempty interval `[a, b]` always produces an element of `[a, b]`. -/
theorem clipInterval_mem_Icc {a b x : ℝ} (hab : a ≤ b) :
    clipInterval a b x ∈ Set.Icc a b :=
  ⟨le_min hab (le_max_left a x), min_le_left b (max a x)⟩

/-- Points already in `[a, b]` are fixed by `clipInterval a b`. -/
theorem clipInterval_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clipInterval a b x = x := by
  rw [clipInterval, max_eq_right hx.1, min_eq_right hx.2]

/-- Interval clipping is idempotent. -/
theorem clipInterval_idempotent (a b x : ℝ) :
    clipInterval a b (clipInterval a b x) = clipInterval a b x := by
  rcases le_total a b with hab | hba
  · exact clipInterval_eq_self (clipInterval_mem_Icc hab)
  · simp only [clipInterval]
    have h1 : b ≤ max a x := hba.trans (le_max_left a x)
    rw [min_eq_left h1, max_eq_left hba, min_eq_left hba]

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this a y x (le_of_not_ge hxy)
  have hmax : max a x ≤ max a y := max_le_max le_rfl hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hmax), abs_of_nonpos (sub_nonpos.mpr hxy)]
  simp only [max_def]
  split_ifs <;> linarith

private lemma abs_min_sub_min_le (b x y : ℝ) : |min b x - min b y| ≤ |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this b y x (le_of_not_ge hxy)
  have hmin : min b x ≤ min b y := min_le_min le_rfl hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hmin), abs_of_nonpos (sub_nonpos.mpr hxy)]
  simp only [min_def]
  split_ifs <;> linarith

/-- Interval clipping is `1`-Lipschitz. -/
theorem abs_clipInterval_sub_le (a b x y : ℝ) :
    |clipInterval a b x - clipInterval a b y| ≤ |x - y| :=
  (abs_min_sub_min_le b (max a x) (max a y)).trans (abs_max_sub_max_le a x y)

/-- Single unclipped AR(1) transition step `μ_curr + φ * (d_prev - μ_prev) + ε`. -/
def ar1RawStep (μCurr φ μPrev dPrev ε : ℝ) : ℝ :=
  μCurr + φ * (dPrev - μPrev) + ε

/-- Definitional unfolding lemma for `ar1RawStep`. -/
theorem ar1RawStep_def (μCurr φ μPrev dPrev ε : ℝ) :
    ar1RawStep μCurr φ μPrev dPrev ε = μCurr + φ * (dPrev - μPrev) + ε := rfl

/-- Single clipped AR(1) transition step onto `[dLo, dHi]`. -/
def ar1ClippedStep (dLo dHi φ μPrev dPrev ε : ℝ) : ℝ :=
  clipInterval dLo dHi (segmentMean dLo dHi + φ * (dPrev - μPrev) + ε)

/-- Definitional unfolding lemma for `ar1ClippedStep`. -/
theorem ar1ClippedStep_def (dLo dHi φ μPrev dPrev ε : ℝ) :
    ar1ClippedStep dLo dHi φ μPrev dPrev ε =
      clipInterval dLo dHi (segmentMean dLo dHi + φ * (dPrev - μPrev) + ε) := rfl

/-- `ar1ClippedStep` equals clipping the corresponding `ar1RawStep`. -/
theorem ar1ClippedStep_eq_clip_ar1RawStep (dLo dHi φ μPrev dPrev ε : ℝ) :
    ar1ClippedStep dLo dHi φ μPrev dPrev ε =
      clipInterval dLo dHi (ar1RawStep (segmentMean dLo dHi) φ μPrev dPrev ε) := rfl

/-- When `dLo ≤ dHi`, the clipped AR(1) step lies in `[dLo, dHi]`. -/
theorem ar1ClippedStep_mem_Icc {dLo dHi : ℝ} (h : dLo ≤ dHi) (φ μPrev dPrev ε : ℝ) :
    ar1ClippedStep dLo dHi φ μPrev dPrev ε ∈ Set.Icc dLo dHi :=
  clipInterval_mem_Icc h

/-- Lipschitz dependence of `ar1ClippedStep` on the previous state `dPrev`, with constant `|φ|`. -/
theorem abs_ar1ClippedStep_sub_le (dLo dHi φ μPrev x y ε : ℝ) :
    |ar1ClippedStep dLo dHi φ μPrev x ε - ar1ClippedStep dLo dHi φ μPrev y ε| ≤
      |φ| * |x - y| := by
  calc |ar1ClippedStep dLo dHi φ μPrev x ε - ar1ClippedStep dLo dHi φ μPrev y ε|
    _ ≤ |(segmentMean dLo dHi + φ * (x - μPrev) + ε) -
          (segmentMean dLo dHi + φ * (y - μPrev) + ε)| :=
        abs_clipInterval_sub_le dLo dHi _ _
    _ = |φ * (x - y)| := by
        congr 1
        ring
    _ = |φ| * |x - y| := abs_mul φ (x - y)

/-- Unclipped seasonally structured AR(1) trajectory starting from `d1` at `t = 1`. -/
def ar1RawTrajectory {S : Type*} (month : ℕ → S) (dLo dHi : S → ℝ)
    (φ d1 : ℝ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => d1
  | 1 => d1
  | t + 2 =>
      ar1RawStep (segmentMean (dLo (month (t + 2))) (dHi (month (t + 2)))) φ
        (segmentMean (dLo (month (t + 1))) (dHi (month (t + 1))))
        (ar1RawTrajectory month dLo dHi φ d1 ε (t + 1)) (ε (t + 2))

/-- Clipped seasonally structured AR(1) trajectory starting from `d1` at `t = 1`. -/
def ar1ClippedTrajectory {S : Type*} (month : ℕ → S) (dLo dHi : S → ℝ)
    (φ d1 : ℝ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => d1
  | 1 => d1
  | t + 2 =>
      ar1ClippedStep (dLo (month (t + 2))) (dHi (month (t + 2))) φ
        (segmentMean (dLo (month (t + 1))) (dHi (month (t + 1))))
        (ar1ClippedTrajectory month dLo dHi φ d1 ε (t + 1)) (ε (t + 2))

/-- Initial value at `t = 1` of the clipped AR(1) trajectory. -/
@[simp]
theorem ar1ClippedTrajectory_one {S : Type*} (month : ℕ → S) (dLo dHi : S → ℝ)
    (φ d1 : ℝ) (ε : ℕ → ℝ) :
    ar1ClippedTrajectory month dLo dHi φ d1 ε 1 = d1 := rfl

/-- Step equation at `t + 1` for `t ≥ 1` of the clipped AR(1) trajectory. -/
theorem ar1ClippedTrajectory_succ {S : Type*} (month : ℕ → S) (dLo dHi : S → ℝ)
    (φ d1 : ℝ) (ε : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ar1ClippedTrajectory month dLo dHi φ d1 ε (t + 1) =
      ar1ClippedStep (dLo (month (t + 1))) (dHi (month (t + 1))) φ
        (segmentMean (dLo (month t)) (dHi (month t)))
        (ar1ClippedTrajectory month dLo dHi φ d1 ε t) (ε (t + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Every state `t ≥ 1` of `ar1ClippedTrajectory` remains within the segment range
`[dLo (month t), dHi (month t)]`. -/
theorem ar1ClippedTrajectory_mem_Icc {S : Type*} (month : ℕ → S) (dLo dHi : S → ℝ)
    (φ d1 : ℝ) (ε : ℕ → ℝ) (hRange : ∀ s, dLo s ≤ dHi s)
    (hd1 : d1 ∈ Set.Icc (dLo (month 1)) (dHi (month 1))) {t : ℕ} (ht : 1 ≤ t) :
    ar1ClippedTrajectory month dLo dHi φ d1 ε t ∈
      Set.Icc (dLo (month t)) (dHi (month t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · exact hd1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht2
    exact ar1ClippedStep_mem_Icc (hRange _) _ _ _ _

/-- Post-hoc clipping of `ar1RawTrajectory` also respects all seasonal bounds. -/
theorem clipInterval_ar1RawTrajectory_mem_Icc {S : Type*} (month : ℕ → S) (dLo dHi : S → ℝ)
    (φ d1 : ℝ) (ε : ℕ → ℝ) (hRange : ∀ s, dLo s ≤ dHi s) (t : ℕ) :
    clipInterval (dLo (month t)) (dHi (month t))
      (ar1RawTrajectory month dLo dHi φ d1 ε t) ∈
        Set.Icc (dLo (month t)) (dHi (month t)) :=
  clipInterval_mem_Icc (hRange (month t))

/-- Perturbation bound on `ar1ClippedTrajectory` with respect to the initial demand `d1`. -/
theorem abs_ar1ClippedTrajectory_sub_le {S : Type*} (month : ℕ → S) (dLo dHi : S → ℝ)
    (φ d1 d1' : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    |ar1ClippedTrajectory month dLo dHi φ d1 ε (k + 1) -
      ar1ClippedTrajectory month dLo dHi φ d1' ε (k + 1)| ≤
      |φ| ^ k * |d1 - d1'| := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [ar1ClippedTrajectory_succ (ht := Nat.succ_pos k),
        ar1ClippedTrajectory_succ (ht := Nat.succ_pos k)]
      calc |ar1ClippedStep (dLo (month (k + 2))) (dHi (month (k + 2))) φ
              (segmentMean (dLo (month (k + 1))) (dHi (month (k + 1))))
              (ar1ClippedTrajectory month dLo dHi φ d1 ε (k + 1)) (ε (k + 2)) -
            ar1ClippedStep (dLo (month (k + 2))) (dHi (month (k + 2))) φ
              (segmentMean (dLo (month (k + 1))) (dHi (month (k + 1))))
              (ar1ClippedTrajectory month dLo dHi φ d1' ε (k + 1)) (ε (k + 2))|
        _ ≤ |φ| * |ar1ClippedTrajectory month dLo dHi φ d1 ε (k + 1) -
              ar1ClippedTrajectory month dLo dHi φ d1' ε (k + 1)| :=
            abs_ar1ClippedStep_sub_le _ _ _ _ _ _ _
        _ ≤ |φ| * (|φ| ^ k * |d1 - d1'|) :=
            mul_le_mul_of_nonneg_left ih (abs_nonneg φ)
        _ = |φ| ^ (k + 1) * |d1 - d1'| := by rw [pow_succ', mul_assoc]

/-- Gaussian innovation law `N(0, σ_s^2)` for segment bounds `dLo`, `dHi`. -/
def demandNoiseLaw (dLo dHi : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (NNReal.mk (segmentDisp dLo dHi ^ 2) (sq_nonneg _))

/-- Definitional unfolding lemma for `demandNoiseLaw`. -/
theorem demandNoiseLaw_def (dLo dHi : ℝ) :
    demandNoiseLaw dLo dHi =
      ProbabilityTheory.gaussianReal 0 (NNReal.mk (segmentDisp dLo dHi ^ 2) (sq_nonneg _)) := rfl

/-- `demandNoiseLaw` is a probability measure. -/
instance isProbabilityMeasure_demandNoiseLaw (dLo dHi : ℝ) :
    IsProbabilityMeasure (demandNoiseLaw dLo dHi) := by
  rw [demandNoiseLaw]
  infer_instance

/-- The mean of the Gaussian demand innovation `demandNoiseLaw` is `0`. -/
theorem integral_id_demandNoiseLaw (dLo dHi : ℝ) :
    ∫ x, x ∂demandNoiseLaw dLo dHi = 0 := by
  rw [demandNoiseLaw, ProbabilityTheory.integral_id_gaussianReal]

/-- The variance of the Gaussian demand innovation `demandNoiseLaw` is `segmentDisp dLo dHi ^ 2`. -/
theorem variance_id_demandNoiseLaw (dLo dHi : ℝ) :
    variance id (demandNoiseLaw dLo dHi) = segmentDisp dLo dHi ^ 2 := by
  rw [demandNoiseLaw, ProbabilityTheory.variance_id_gaussianReal, NNReal.coe_mk]

/-- Uniform initial demand law `U(dLo, dHi)` on the first segment interval. -/
def initialDemandLaw (dLo dHi : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure dLo dHi

/-- Definitional unfolding lemma for `initialDemandLaw`. -/
theorem initialDemandLaw_def (dLo dHi : ℝ) :
    initialDemandLaw dLo dHi = TauCeti.Probability.uniformMeasure dLo dHi := rfl

/-- When `dLo < dHi`, `initialDemandLaw dLo dHi` is a probability measure. -/
theorem isProbabilityMeasure_initialDemandLaw {dLo dHi : ℝ} (h : dLo < dHi) :
    IsProbabilityMeasure (initialDemandLaw dLo dHi) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure h

/-- When `dLo < dHi`, the initial demand law has expectation `segmentMean dLo dHi`. -/
theorem integral_id_initialDemandLaw {dLo dHi : ℝ} (h : dLo < dHi) :
    ∫ x, x ∂initialDemandLaw dLo dHi = segmentMean dLo dHi := by
  rw [initialDemandLaw, TauCeti.Probability.integral_id_uniformMeasure h, segmentMean]

/-- When `dLo < dHi`, the initial demand law has variance `3 * segmentDisp dLo dHi ^ 2`. -/
theorem variance_id_initialDemandLaw {dLo dHi : ℝ} (h : dLo < dHi) :
    variance id (initialDemandLaw dLo dHi) = 3 * segmentDisp dLo dHi ^ 2 := by
  rw [initialDemandLaw, TauCeti.Probability.variance_id_uniformMeasure h, segmentDisp]
  ring

/-- Almost every initial demand sample under `initialDemandLaw dLo dHi` lies in `[dLo, dHi]`. -/
theorem ae_mem_Icc_initialDemandLaw (dLo dHi : ℝ) :
    ∀ᵐ d1 ∂initialDemandLaw dLo dHi, d1 ∈ Set.Icc dLo dHi :=
  TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ Set.Ioc_subset_Icc_self h

/-! ### Spatial demand disaggregation -/

/-- Symmetric Dirichlet concentration parameter `(0.3, ..., 0.3)` across `n` demand nodes. -/
def dirichletShape (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ (3 : ℝ) / 10

/-- Definitional unfolding lemma for `dirichletShape`. -/
theorem dirichletShape_def (n : ℕ) :
    dirichletShape n = fun _ ↦ (3 : ℝ) / 10 := rfl

/-- Structural spatial-share distribution `Dirichlet(0.3, ..., 0.3)`. -/
def spatialBaseLaw (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.Probability.dirichletMeasure (dirichletShape n)

/-- Definitional unfolding lemma for `spatialBaseLaw`. -/
theorem spatialBaseLaw_def (n : ℕ) :
    spatialBaseLaw n = TauCeti.Probability.dirichletMeasure (dirichletShape n) := rfl

/-- Multiplicative Gamma perturbation distribution `Gamma(50, 1)` (shape `50`, scale/rate `1`). -/
def gammaNoiseLaw : Measure ℝ :=
  ProbabilityTheory.gammaMeasure 50 1

/-- Definitional unfolding lemma for `gammaNoiseLaw`. -/
theorem gammaNoiseLaw_def : gammaNoiseLaw = ProbabilityTheory.gammaMeasure 50 1 := rfl

/-- When `0 < n`, `spatialBaseLaw n` is a probability measure. -/
theorem isProbabilityMeasure_spatialBaseLaw {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (spatialBaseLaw n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ by
    rw [dirichletShape]
    norm_num

/-- `gammaNoiseLaw` is a probability measure. -/
instance isProbabilityMeasure_gammaNoiseLaw : IsProbabilityMeasure gammaNoiseLaw :=
  ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

/-- The mean of the Gamma multiplier `gammaNoiseLaw` is `50`. -/
theorem integral_id_gammaNoiseLaw : ∫ x, x ∂gammaNoiseLaw = 50 := by
  rw [gammaNoiseLaw, TauCeti.Probability.integral_id_gammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- The variance of the Gamma multiplier `gammaNoiseLaw` is `50`. -/
theorem variance_id_gammaNoiseLaw : variance id gammaNoiseLaw = 50 := by
  rw [gammaNoiseLaw, TauCeti.Probability.variance_id_gammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Under `spatialBaseLaw n` (`0 < n`), each node's expected structural share is `1 / n`. -/
theorem integral_eval_spatialBaseLaw {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∫ ω, ω i ∂spatialBaseLaw n = (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [spatialBaseLaw, TauCeti.Probability.integral_eval_dirichletMeasure
    (fun _ ↦ by rw [dirichletShape]; norm_num)]
  simp only [dirichletShape, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Perturbed time-dependent spatial share `ω_i * η_i / ∑_j (ω_j * η_j)`. -/
def spatialShare {n : ℕ} (ω η : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (ω i * η i) / ∑ j, ω j * η j

/-- Coordinate evaluation of `spatialShare`. -/
@[simp]
theorem spatialShare_apply {n : ℕ} (ω η : Fin n → ℝ) (i : Fin n) :
    spatialShare ω η i = (ω i * η i) / ∑ j, ω j * η j := rfl

/-- Bridge expressing `spatialShare` via `TauCeti.Probability.dirichletNormalize`. -/
theorem spatialShare_eq_dirichletNormalize {n : ℕ} (ω η : Fin n → ℝ) (i : Fin n) :
    spatialShare ω η i = TauCeti.Probability.dirichletNormalize (fun j ↦ ω j * η j) i := by
  rw [spatialShare_apply, TauCeti.Probability.dirichletNormalize_apply]

/-- Disaggregated nodal heat demand `d_{i,t} = ω_{i,t} * d_t`. -/
def nodalDemand {n : ℕ} (ω η : Fin n → ℝ) (d : ℝ) (i : Fin n) : ℝ :=
  spatialShare ω η i * d

/-- Definitional unfolding lemma for `nodalDemand`. -/
theorem nodalDemand_def {n : ℕ} (ω η : Fin n → ℝ) (d : ℝ) (i : Fin n) :
    nodalDemand ω η d i = spatialShare ω η i * d := rfl

/-- When `0 < n` and all `ω_i, η_i > 0`, every perturbed spatial share is strictly positive. -/
theorem spatialShare_pos {n : ℕ} (hn : 0 < n) {ω η : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (hη : ∀ i, 0 < η i) (i : Fin n) :
    0 < spatialShare ω η i := by
  have hsum : 0 < ∑ j : Fin n, ω j * η j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hω j) (hη j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact div_pos (mul_pos (hω i) (hη i)) hsum

/-- Nonnegative weights yield nonnegative spatial shares. -/
theorem spatialShare_nonneg {n : ℕ} {ω η : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hη : ∀ i, 0 ≤ η i) (i : Fin n) :
    0 ≤ spatialShare ω η i :=
  div_nonneg (mul_nonneg (hω i) (hη i)) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hω j) (hη j))

/-- Nonnegative weights yield spatial shares bounded above by `1`. -/
theorem spatialShare_le_one {n : ℕ} {ω η : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hη : ∀ i, 0 ≤ η i) (i : Fin n) :
    spatialShare ω η i ≤ 1 := by
  have hterm : 0 ≤ ω i * η i := mul_nonneg (hω i) (hη i)
  have hle : ω i * η i ≤ ∑ j, ω j * η j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hω j) (hη j)) (Finset.mem_univ i)
  exact div_le_one_of_le₀ hle (hterm.trans hle)

/-- Whenever `∑ j, ω j * η j ≠ 0`, the spatial shares sum to `1`. -/
theorem sum_spatialShare_eq_one {n : ℕ} {ω η : Fin n → ℝ}
    (hsum : ∑ j, ω j * η j ≠ 0) :
    ∑ i, spatialShare ω η i = 1 := by
  simp only [spatialShare_apply]
  rw [← Finset.sum_div, div_self hsum]

/-- Strictly positive weights over `0 < n` nodes give spatial shares summing to `1`. -/
theorem sum_spatialShare_eq_one_of_pos {n : ℕ} (hn : 0 < n) {ω η : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (hη : ∀ i, 0 < η i) :
    ∑ i, spatialShare ω η i = 1 :=
  sum_spatialShare_eq_one <|
    (Finset.sum_pos (fun j _ ↦ mul_pos (hω j) (hη j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩).ne'

/-- Whenever `∑ j, ω j * η j ≠ 0`, the nodal demands sum back to the aggregate demand `d`. -/
theorem sum_nodalDemand_eq {n : ℕ} {ω η : Fin n → ℝ}
    (hsum : ∑ j, ω j * η j ≠ 0) (d : ℝ) :
    ∑ i, nodalDemand ω η d i = d := by
  simp only [nodalDemand]
  rw [← Finset.sum_mul, sum_spatialShare_eq_one hsum, one_mul]

/-- Strictly positive weights over `0 < n` nodes preserve aggregate demand `d`. -/
theorem sum_nodalDemand_eq_of_pos {n : ℕ} (hn : 0 < n) {ω η : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (hη : ∀ i, 0 < η i) (d : ℝ) :
    ∑ i, nodalDemand ω η d i = d :=
  sum_nodalDemand_eq
    (Finset.sum_pos (fun j _ ↦ mul_pos (hω j) (hη j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩).ne' d

/-- Scaling the structural weights `ω` by a nonzero constant leaves `spatialShare` invariant. -/
theorem spatialShare_scale_left {n : ℕ} {c : ℝ} (hc : c ≠ 0) (ω η : Fin n → ℝ) :
    spatialShare (fun i ↦ c * ω i) η = spatialShare ω η := by
  ext i
  simp only [spatialShare_apply, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Scaling the multiplicative noise `η` by a nonzero constant leaves `spatialShare` invariant. -/
theorem spatialShare_scale_right {n : ℕ} {c : ℝ} (hc : c ≠ 0) (ω η : Fin n → ℝ) :
    spatialShare ω (fun i ↦ c * η i) = spatialShare ω η := by
  ext i
  simp only [spatialShare_apply, mul_left_comm (ω _), ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Almost surely under the product of `spatialBaseLaw n` and independent `gammaNoiseLaw`
perturbations, all perturbed spatial shares are strictly positive. -/
theorem ae_pos_spatialShare {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p ∂(spatialBaseLaw n).prod (Measure.pi fun _ : Fin n ↦ gammaNoiseLaw),
      ∀ i, 0 < spatialShare (fun j ↦ p.1 j) p.2 i := by
  have : IsProbabilityMeasure (spatialBaseLaw n) := isProbabilityMeasure_spatialBaseLaw hn
  have hω : ∀ᵐ p ∂(spatialBaseLaw n).prod (Measure.pi fun _ : Fin n ↦ gammaNoiseLaw),
      ∀ i, 0 < p.1 i :=
    measurePreserving_fst.quasiMeasurePreserving.ae
      TauCeti.Probability.ae_pos_dirichletMeasure
  have hη : ∀ᵐ p ∂(spatialBaseLaw n).prod (Measure.pi fun _ : Fin n ↦ gammaNoiseLaw),
      ∀ i, 0 < p.2 i :=
    measurePreserving_snd.quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ : Fin n ↦ (50 : ℝ)) fun _ ↦ 1)
  filter_upwards [hω, hη] with p hp1 hp2 i
  exact spatialShare_pos hn hp1 hp2 i

/-- Almost surely under the product of `spatialBaseLaw n` and independent `gammaNoiseLaw`
perturbations, the perturbed spatial shares sum to `1`. -/
theorem ae_sum_spatialShare_eq_one {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p ∂(spatialBaseLaw n).prod (Measure.pi fun _ : Fin n ↦ gammaNoiseLaw),
      ∑ i, spatialShare (fun j ↦ p.1 j) p.2 i = 1 := by
  have : IsProbabilityMeasure (spatialBaseLaw n) := isProbabilityMeasure_spatialBaseLaw hn
  have hω : ∀ᵐ p ∂(spatialBaseLaw n).prod (Measure.pi fun _ : Fin n ↦ gammaNoiseLaw),
      ∀ i, 0 < p.1 i :=
    measurePreserving_fst.quasiMeasurePreserving.ae
      TauCeti.Probability.ae_pos_dirichletMeasure
  have hη : ∀ᵐ p ∂(spatialBaseLaw n).prod (Measure.pi fun _ : Fin n ↦ gammaNoiseLaw),
      ∀ i, 0 < p.2 i :=
    measurePreserving_snd.quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ : Fin n ↦ (50 : ℝ)) fun _ ↦ 1)
  filter_upwards [hω, hη] with p hp1 hp2
  exact sum_spatialShare_eq_one_of_pos hn hp1 hp2

/-- Almost surely under the product of `spatialBaseLaw n` and independent `gammaNoiseLaw`
perturbations, the disaggregated nodal demands sum to the aggregate demand `d`. -/
theorem ae_sum_nodalDemand_eq {n : ℕ} (hn : 0 < n) (d : ℝ) :
    ∀ᵐ p ∂(spatialBaseLaw n).prod (Measure.pi fun _ : Fin n ↦ gammaNoiseLaw),
      ∑ i, nodalDemand (fun j ↦ p.1 j) p.2 d i = d := by
  filter_upwards [ae_sum_spatialShare_eq_one hn] with p hp
  simp only [nodalDemand]
  rw [← Finset.sum_mul, hp, one_mul]

end

end Papers.arxiv_2606_02195

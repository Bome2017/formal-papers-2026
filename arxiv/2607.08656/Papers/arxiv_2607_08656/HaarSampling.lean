module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Dios Pont, Lukas Liehr,
   Mitchell A. Taylor, "Cantor measures with odd base do not admit Fourier frames",
   arXiv:2607.08656, https://arxiv.org/abs/2607.08656. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08656/README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2607_08656.CantorMeasure
public import Papers.arxiv_2607_08656.CirclePolynomials

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Fourier Transform, Cantor Haar Basis, and Circle Sampling Inequality

Formalization of Section 3 (`\label{FS:Lemma}`, Haar orthonormal basis of $W_n = V_n \ominus
V_{n-1}$, Proposition `\label{prop:haar-coefficient-identity}`, and Proposition
`\label{prop:sampling}`) and the Section 5.2 exponential-system / Hilbert-frame predicates
(`IsExpSystem`, `IsFrame`, bridged to `InnerProductSpace.IsHilbertFrame`) for `arXiv:2607.08656`.

## Main declarations

- **Measure Fourier transform & self-similarity**:
  - `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasure`,
    `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasure_eq_charFun`,
    `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasure_zero`,
    `Papers.arxiv_2607_08656.CantorFourier.continuous_fourierCantorMeasure`,
    `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasureModSq`,
    `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasureModSq_mul`.
- **Exponential systems & Fourier frames**:
  - `Papers.arxiv_2607_08656.CantorFourier.expWave`,
    `Papers.arxiv_2607_08656.CantorFourier.expWaveLp`,
    `Papers.arxiv_2607_08656.CantorFourier.constOneLp`,
    `Papers.arxiv_2607_08656.CantorFourier.norm_inner_constOneLp_expWaveLp_sq`.
  - `Papers.arxiv_2607_08656.CantorFourier.IsExpSystem`,
    `Papers.arxiv_2607_08656.CantorFourier.IsExpFamily`,
    `Papers.arxiv_2607_08656.CantorFourier.IsFrame`,
    `Papers.arxiv_2607_08656.CantorFourier.isFrame_iff_exists_isHilbertFrame`,
    `Papers.arxiv_2607_08656.CantorFourier.IsFourierFrame`.
- **Cantor Haar functions & $W_n$ orthonormal basis**:
  - `Papers.arxiv_2607_08656.CantorFourier.cantorIndicatorLp`,
    `Papers.arxiv_2607_08656.CantorFourier.cantorApproxSubspace`,
    `Papers.arxiv_2607_08656.CantorFourier.finrank_cantorApproxSubspace`,
    `Papers.arxiv_2607_08656.CantorFourier.cantorDetailSubspace`,
    `Papers.arxiv_2607_08656.CantorFourier.finrank_cantorDetailSubspace`.
  - `Papers.arxiv_2607_08656.CantorFourier.cantorHaarLp`,
    `Papers.arxiv_2607_08656.CantorFourier.cantorHaarLp_mem_cantorDetailSubspace`,
    `Papers.arxiv_2607_08656.CantorFourier.orthonormal_cantorHaarLp`,
    `Papers.arxiv_2607_08656.CantorFourier.span_cantorHaarLp_eq_cantorDetailSubspace`,
    `Papers.arxiv_2607_08656.CantorFourier.cantorHaarBasis`.
- **Haar coefficient identity & circle sampling measure**:
  - `Papers.arxiv_2607_08656.CantorFourier.cantorWeight`,
    `Papers.arxiv_2607_08656.CantorFourier.cantorPhase`,
    `Papers.arxiv_2607_08656.CantorFourier.cantorHaarByDigit`,
    `Papers.arxiv_2607_08656.CantorFourier.inner_expWaveLp_cantorHaarLp_norm_sq`,
    `Papers.arxiv_2607_08656.CantorFourier.norm_inner_sum_cantorHaarByDigit_sq`.
  - `Papers.arxiv_2607_08656.CantorFourier.samplingMeasure`,
    `Papers.arxiv_2607_08656.CantorFourier.samplingMeasure_univ_le`,
    `Papers.arxiv_2607_08656.CantorFourier.isFiniteMeasure_samplingMeasure`,
    `Papers.arxiv_2607_08656.CantorFourier.integral_samplingMeasure_eq_tsum`,
    `Papers.arxiv_2607_08656.CantorFourier.sampling_frame_ineq`.

## Source correspondence

From `paper.tex`:
- Section 1 (lines 116–128) & Section 5.2 (lines 902–933):
  `Papers.arxiv_2607_08656.CantorFourier.expWave`,
  `Papers.arxiv_2607_08656.CantorFourier.expWaveLp`,
  `Papers.arxiv_2607_08656.CantorFourier.IsExpSystem`,
  `Papers.arxiv_2607_08656.CantorFourier.IsFrame`,
  `Papers.arxiv_2607_08656.CantorFourier.isFrame_iff_exists_isHilbertFrame`,
  `Papers.arxiv_2607_08656.CantorFourier.IsFourierFrame`.
- Section 3, Lemma 3.1 (`\label{FS:Lemma}`, lines 345–354):
  `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasure`,
  `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasureModSq`,
  `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasureModSq_mul`.
- Section 3, unlabelled Lemma (lines 362–424):
  `Papers.arxiv_2607_08656.CantorFourier.cantorIndicatorLp`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorApproxSubspace`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorDetailSubspace`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorHaarLp`,
  `Papers.arxiv_2607_08656.CantorFourier.orthonormal_cantorHaarLp`,
  `Papers.arxiv_2607_08656.CantorFourier.span_cantorHaarLp_eq_cantorDetailSubspace`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorHaarBasis`.
- Section 3, Proposition 3.5 (`\label{prop:haar-coefficient-identity}`, lines 478–548):
  `Papers.arxiv_2607_08656.CantorFourier.cantorWeight`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorPhase`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorHaarByDigit`,
  `Papers.arxiv_2607_08656.CantorFourier.norm_inner_sum_cantorHaarByDigit_sq`.
- Section 3, Proposition 3.6 (`\label{prop:sampling}`, lines 550–620):
  `Papers.arxiv_2607_08656.CantorFourier.samplingMeasure`,
  `Papers.arxiv_2607_08656.CantorFourier.samplingMeasure_univ_le`,
  `Papers.arxiv_2607_08656.CantorFourier.sampling_frame_ineq`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2607_08656.CantorFourier

private lemma uniformBoolSeq_singleton_eq_zero (ω : BoolSeq) : uniformBoolSeq {ω} = 0 := by
  refine le_antisymm ?_ bot_le
  have htend : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  calc
    uniformBoolSeq {ω}
      ≤ uniformBoolSeq {ω' : BoolSeq | ∀ i : Fin m, ω' i.1 = ω i.1} :=
          measure_mono (Set.singleton_subset_iff.mpr fun _ ↦ rfl)
    _ = (2⁻¹ : ℝ≥0∞) ^ m := uniformBoolSeq_cylinder_fin _

private lemma aemeasurable_cantorCode (b : ℝ) : AEMeasurable (cantorCode b) uniformBoolSeq := by
  by_cases hb1 : 1 < |b|
  · have hbabs : 0 < |b| := zero_lt_one.trans hb1
    have hcont : Continuous (cantorCode b) := by
      refine continuous_tsum (u := fun n : ℕ ↦ (2 / |b|) * (|b|⁻¹ : ℝ) ^ n) (fun n ↦ ?_)
        (Summable.mul_left _ (summable_geometric_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hb1)))
        fun n ω ↦ ?_
      · have hcoord : Continuous (fun ω : BoolSeq ↦ ((ω n : ℕ) : ℝ)) :=
          (continuous_of_discreteTopology (f := fun d : Fin 2 ↦ ((d : ℕ) : ℝ))).comp
            (continuous_apply n)
        fun_prop
      · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_two, Nat.abs_cast, abs_pow]
        have hdigit : ((ω n : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast Nat.le_of_lt_succ (ω n).isLt
        calc
          2 * ((ω n : ℕ) : ℝ) / |b| ^ (n + 1)
            ≤ 2 * 1 / |b| ^ (n + 1) := by gcongr
          _ = (2 / |b|) * |b|⁻¹ ^ n := by rw [pow_succ', inv_pow]; ring
    exact hcont.measurable.aemeasurable
  · by_cases hb0 : b = 0
    · subst hb0
      have hzero : cantorCode 0 = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [cantorCode_def]
      rw [hzero]
      exact measurable_const.aemeasurable
    · have hb_le : |b| ≤ 1 := le_of_not_gt hb1
      have hsub : {ω : BoolSeq | Summable (fun n : ℕ ↦ 2 * ((ω n : ℕ) : ℝ) / b ^ (n + 1))} ⊆
          ⋃ N : ℕ, {ω : BoolSeq | ∀ n ≥ N, ω n = 0} := by
        intro ω hsum
        rw [Set.mem_iUnion]
        have htend := hsum.tendsto_atTop_zero
        rw [Metric.tendsto_atTop] at htend
        obtain ⟨N, hN⟩ := htend 1 zero_lt_one
        refine ⟨N, fun n hn ↦ ?_⟩
        have hlt := hN n hn
        rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_two, Nat.abs_cast, abs_pow] at hlt
        by_contra hne
        have h1 : (ω n : ℕ) = 1 := by omega
        have hpow_le : |b| ^ (n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg b) hb_le
        have hpow_pos : 0 < |b| ^ (n + 1) := pow_pos (abs_pos.mpr hb0) (n + 1)
        have hge : (1 : ℝ) ≤ 2 * ((ω n : ℕ) : ℝ) / |b| ^ (n + 1) := by
          rw [h1, Nat.cast_one, mul_one, le_div_iff₀ hpow_pos, one_mul]
          linarith
        linarith
      have hcount : (⋃ N : ℕ, {ω : BoolSeq | ∀ n ≥ N, ω n = 0}).Countable := by
        refine Set.countable_iUnion fun N ↦ Set.Finite.countable ?_
        refine Set.Finite.of_finite_image (f := fun ω : BoolSeq ↦ fun i : Fin N ↦ ω i.1)
          (Set.toFinite _) ?_
        intro ω₁ h₁ ω₂ h₂ heq
        funext n
        by_cases hn : n < N
        · exact congrFun heq ⟨n, hn⟩
        · have hn' : N ≤ n := Nat.le_of_not_lt hn
          rw [h₁ n hn', h₂ n hn']
      have hnull : uniformBoolSeq {ω : BoolSeq |
          Summable (fun n : ℕ ↦ 2 * ((ω n : ℕ) : ℝ) / b ^ (n + 1))} = 0 := by
        refine measure_mono_null hsub ?_
        rw [← Set.biUnion_of_singleton (⋃ N : ℕ, {ω : BoolSeq | ∀ n ≥ N, ω n = 0}),
          measure_biUnion_null_iff hcount]
        exact fun ω _ ↦ uniformBoolSeq_singleton_eq_zero ω
      have hae : cantorCode b =ᵐ[uniformBoolSeq] fun _ ↦ (0 : ℝ) := by
        have hmeas : ∀ᵐ ω ∂uniformBoolSeq,
            ¬ Summable (fun n : ℕ ↦ 2 * ((ω n : ℕ) : ℝ) / b ^ (n + 1)) := by
          rw [ae_iff]
          simpa using hnull
        filter_upwards [hmeas] with ω hns
        exact tsum_eq_zero_of_not_summable hns
      exact aemeasurable_const.congr hae.symm

instance (b : ℝ) : IsProbabilityMeasure (cantorMeasure b) :=
  ⟨by rw [cantorMeasure_def, Measure.map_apply_of_aemeasurable (aemeasurable_cantorCode b) .univ,
    Set.preimage_univ, measure_univ]⟩

section FourierTransform

/-- The Fourier transform `ξ ↦ ∫ x, exp (-2π i ξ x) ∂(cantorMeasure b)` of the base-`b`
Cantor measure. -/
noncomputable def fourierCantorMeasure (b : ℝ) (ξ : ℝ) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (ξ : ℂ) * (x : ℂ)) ∂(cantorMeasure b)

/-- Definitional unfolding of `fourierCantorMeasure`. -/
theorem fourierCantorMeasure_def (b ξ : ℝ) :
    fourierCantorMeasure b ξ =
      ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (ξ : ℂ) * (x : ℂ)) ∂(cantorMeasure b) :=
  rfl

/-- Bridge between `fourierCantorMeasure` and Mathlib's `charFun`. -/
theorem fourierCantorMeasure_eq_charFun (b ξ : ℝ) :
    fourierCantorMeasure b ξ = charFun (cantorMeasure b) (-(2 * Real.pi) * ξ) := by
  rw [fourierCantorMeasure_def, charFun_apply_real]
  congr 1
  ext x
  congr 1
  push_cast
  ring

/-- At frequency `0`, `fourierCantorMeasure b 0 = 1`. -/
@[simp]
theorem fourierCantorMeasure_zero (b : ℝ) : fourierCantorMeasure b 0 = 1 := by
  simp [fourierCantorMeasure_def]

/-- Continuity of `fourierCantorMeasure b`. -/
@[fun_prop]
theorem continuous_fourierCantorMeasure (b : ℝ) :
    Continuous (fourierCantorMeasure b) := by
  rw [show fourierCantorMeasure b =
      fun ξ ↦ charFun (cantorMeasure b) (-(2 * Real.pi) * ξ) from
    funext (fourierCantorMeasure_eq_charFun b)]
  exact continuous_charFun.comp (continuous_const.mul continuous_id)

/-- Upper bound `‖fourierCantorMeasure b ξ‖ ≤ 1`. -/
theorem norm_fourierCantorMeasure_le_one (b ξ : ℝ) :
    ‖fourierCantorMeasure b ξ‖ ≤ 1 := by
  rw [fourierCantorMeasure_eq_charFun]
  exact norm_charFun_le_one (-(2 * Real.pi) * ξ)

/-- Self-similarity scaling identity for `fourierCantorMeasure b` (`1 < b`). -/
theorem fourierCantorMeasure_mul_eq {b : ℝ} (hb : 1 < b) (x : ℝ) :
    fourierCantorMeasure b (b * x) =
      ((1 + Complex.exp (-((4 * Real.pi * x : ℝ) : ℂ) * Complex.I)) / 2) *
        fourierCantorMeasure b x := by
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  have := isProbabilityMeasure_cantorMeasure hb
  have hint :
      Integrable
        (fun y : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((b * x : ℝ) : ℂ) * (y : ℂ)))
        (cantorMeasure b) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ ?_)
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((b * x : ℝ) : ℂ) * (y : ℂ) =
        ((-(2 * Real.pi * (b * x) * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [fourierCantorMeasure_def, integral_cantorMeasure_eq_selfSimilar hb hint]
  have h0 :
      (fun y : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I) * ((b * x : ℝ) : ℂ) *
          (cantorContract b 0 y : ℂ))) =
        fun y : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ) * (y : ℂ)) := by
    ext y
    simp only [cantorContract_apply, Fin.val_zero, CharP.cast_eq_zero, mul_zero, add_zero]
    congr 1
    push_cast
    field_simp [hb0]
  have h1 :
      (fun y : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I) * ((b * x : ℝ) : ℂ) *
          (cantorContract b 1 y : ℂ))) =
        fun y : ℝ ↦
          Complex.exp (-((4 * Real.pi * x : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ) * (y : ℂ)) := by
    ext y
    simp only [cantorContract_apply, Fin.val_one, Nat.cast_one, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hb0]
    ring
  rw [h0, h1, integral_const_mul, ← fourierCantorMeasure_def, Complex.real_smul]
  push_cast
  ring

/-- The squared modulus `F(ξ) = ‖fourierCantorMeasure b ξ‖ ^ 2` of the Cantor measure Fourier
transform. -/
noncomputable def fourierCantorMeasureModSq (b : ℝ) (ξ : ℝ) : ℝ :=
  ‖fourierCantorMeasure b ξ‖ ^ 2

/-- Definitional unfolding of `fourierCantorMeasureModSq`. -/
theorem fourierCantorMeasureModSq_def (b ξ : ℝ) :
    fourierCantorMeasureModSq b ξ = ‖fourierCantorMeasure b ξ‖ ^ 2 :=
  rfl

/-- Nonnegativity of `fourierCantorMeasureModSq`. -/
theorem fourierCantorMeasureModSq_nonneg (b ξ : ℝ) : 0 ≤ fourierCantorMeasureModSq b ξ :=
  sq_nonneg _

/-- At frequency `0`, `fourierCantorMeasureModSq b 0 = 1`. -/
@[simp]
theorem fourierCantorMeasureModSq_zero (b : ℝ) :
    fourierCantorMeasureModSq b 0 = 1 := by
  simp [fourierCantorMeasureModSq_def]

/-- Upper bound `fourierCantorMeasureModSq b ξ ≤ 1`. -/
theorem fourierCantorMeasureModSq_le_one (b ξ : ℝ) :
    fourierCantorMeasureModSq b ξ ≤ 1 := by
  rw [fourierCantorMeasureModSq_def]
  have h1 := norm_fourierCantorMeasure_le_one b ξ
  nlinarith [norm_nonneg (fourierCantorMeasure b ξ)]

/-- Continuity of `fourierCantorMeasureModSq b`. -/
@[fun_prop]
theorem continuous_fourierCantorMeasureModSq (b : ℝ) :
    Continuous (fourierCantorMeasureModSq b) := by
  change Continuous fun ξ ↦ ‖fourierCantorMeasure b ξ‖ ^ 2
  fun_prop

/-- Self-similarity identity `F(b x) = cos^2 (2π x) F(x)` for `1 < b`. -/
theorem fourierCantorMeasureModSq_mul {b : ℝ} (hb : 1 < b) (x : ℝ) :
    fourierCantorMeasureModSq b (b * x) =
      Real.cos (2 * Real.pi * x) ^ 2 * fourierCantorMeasureModSq b x := by
  rw [fourierCantorMeasureModSq_def, fourierCantorMeasure_mul_eq hb x, norm_mul, mul_pow,
    ← fourierCantorMeasureModSq_def]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, show ((1 + Complex.exp (-((4 * Real.pi * x : ℝ) : ℂ) *
      Complex.I)) / 2 : ℂ) =
    ((1 + Real.cos (4 * Real.pi * x)) / 2 : ℝ) +
      ((-Real.sin (4 * Real.pi * x) / 2 : ℝ) : ℂ) * Complex.I by
      rw [show -((4 * Real.pi * x : ℝ) : ℂ) * Complex.I =
          ((-(4 * Real.pi * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring]
  rw [Complex.normSq_add_mul_I]
  have hcos : Real.cos (4 * Real.pi * x) = 2 * Real.cos (2 * Real.pi * x) ^ 2 - 1 := by
    rw [show 4 * Real.pi * x = 2 * (2 * Real.pi * x) by ring, Real.cos_two_mul]
  have hsin : Real.sin (4 * Real.pi * x) ^ 2 + Real.cos (4 * Real.pi * x) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  nlinarith

end FourierTransform

section ExponentialsAndFrames

/-- The complex exponential wave `x ↦ exp (2π i k x)` at frequency `k : ℝ`. -/
noncomputable def expWave (k : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional unfolding of `expWave`. -/
theorem expWave_def (k x : ℝ) :
    expWave k x = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) :=
  rfl

/-- Pointwise evaluation of `expWave`. -/
theorem expWave_apply (k x : ℝ) :
    expWave k x = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) :=
  rfl

/-- Unimodularity of `expWave`. -/
@[simp]
theorem norm_expWave (k x : ℝ) : ‖expWave k x‖ = 1 := by
  rw [expWave_def, show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
      ((2 * Real.pi * k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Continuity of `expWave k`. -/
@[fun_prop]
theorem continuous_expWave (k : ℝ) : Continuous (expWave k) := by
  change Continuous fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
  fun_prop

/-- Measurability of `expWave k`. -/
@[fun_prop]
theorem measurable_expWave (k : ℝ) : Measurable (expWave k) :=
  (continuous_expWave k).measurable

/-- `expWave k` belongs to `L^p(μ)` for any finite Borel measure `μ`. -/
theorem memLp_expWave (μ : Measure ℝ) [IsFiniteMeasure μ] (p : ℝ≥0∞) (k : ℝ) :
    MemLp (expWave k) p μ :=
  MemLp.of_bound (measurable_expWave k).aestronglyMeasurable 1
    (ae_of_all μ fun x ↦ by rw [norm_expWave])

/-- The `L^2(μ)` equivalence class of `expWave k`. -/
noncomputable def expWaveLp (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ) : Lp ℂ 2 μ :=
  (memLp_expWave μ 2 k).toLp (expWave k)

/-- Definitional unfolding of `expWaveLp`. -/
theorem expWaveLp_def (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ) :
    expWaveLp μ k = (memLp_expWave μ 2 k).toLp (expWave k) :=
  rfl

/-- Almost-everywhere evaluation of `expWaveLp μ k`. -/
theorem expWaveLp_ae_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ) :
    (expWaveLp μ k : ℝ → ℂ) =ᵐ[μ] expWave k :=
  MemLp.coeFn_toLp _

/-- Squared `L^2(μ)` norm of `expWaveLp μ k`. -/
theorem norm_expWaveLp_sq (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ) :
    ‖expWaveLp μ k‖ ^ 2 = μ.real Set.univ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have hcongr : (fun x : ℝ ↦
      ⟪(expWaveLp μ k : ℝ → ℂ) x, (expWaveLp μ k : ℝ → ℂ) x⟫_ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
    filter_upwards [expWaveLp_ae_eq μ k] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, norm_expWave]
    norm_num
  rw [integral_congr_ae hcongr, integral_const, Complex.real_smul, mul_one]
  rfl

/-- The constant function `1` in `L^2(μ)` for a finite Borel measure `μ`. -/
noncomputable def constOneLp (μ : Measure ℝ) [IsFiniteMeasure μ] : Lp ℂ 2 μ :=
  (memLp_const (1 : ℂ)).toLp (fun _ ↦ 1)

/-- Definitional unfolding of `constOneLp`. -/
theorem constOneLp_def (μ : Measure ℝ) [IsFiniteMeasure μ] :
    constOneLp μ = (memLp_const (1 : ℂ)).toLp (fun _ ↦ 1) :=
  rfl

/-- Almost-everywhere evaluation of `constOneLp μ`. -/
theorem constOneLp_ae_eq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (constOneLp μ : ℝ → ℂ) =ᵐ[μ] fun _ ↦ 1 :=
  MemLp.coeFn_toLp _

/-- Squared `L^2(μ)` norm of `constOneLp μ`. -/
theorem norm_constOneLp_sq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ‖constOneLp μ‖ ^ 2 = μ.real Set.univ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have hcongr : (fun x : ℝ ↦
      ⟪(constOneLp μ : ℝ → ℂ) x, (constOneLp μ : ℝ → ℂ) x⟫_ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
    filter_upwards [constOneLp_ae_eq μ] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, norm_one]
    norm_num
  rw [integral_congr_ae hcongr, integral_const, Complex.real_smul, mul_one]
  rfl

/-- Squared inner product `‖⟪constOneLp (cantorMeasure b), expWaveLp (cantorMeasure b) lam⟫_ℂ‖ ^ 2`
equals `fourierCantorMeasureModSq b lam`. -/
theorem norm_inner_constOneLp_expWaveLp_sq (b lam : ℝ) :
    ‖⟪constOneLp (cantorMeasure b), expWaveLp (cantorMeasure b) lam⟫_ℂ‖ ^ 2 =
      fourierCantorMeasureModSq b lam := by
  rw [norm_inner_symm]
  have hinner : ⟪expWaveLp (cantorMeasure b) lam, constOneLp (cantorMeasure b)⟫_ℂ =
      fourierCantorMeasure b lam := by
    rw [L2.inner_def, fourierCantorMeasure_def]
    refine integral_congr_ae ?_
    filter_upwards [expWaveLp_ae_eq (cantorMeasure b) lam, constOneLp_ae_eq (cantorMeasure b)]
      with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, one_mul, expWave_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hinner, fourierCantorMeasureModSq_def]

/-- A sequence of `L^p(μ)` functions is an exponential system if each element agrees
`μ`-almost everywhere with some `expWave k`. -/
def IsExpSystem {μ : Measure ℝ} {p : ℝ≥0∞} (F : ℕ → Lp ℂ p μ) : Prop :=
  ∀ j : ℕ, ∃ k : ℝ, (F j : ℝ → ℂ) =ᵐ[μ] expWave k

/-- Definitional unfolding of `IsExpSystem`. -/
theorem isExpSystem_def {μ : Measure ℝ} {p : ℝ≥0∞} (F : ℕ → Lp ℂ p μ) :
    IsExpSystem F = ∀ j : ℕ, ∃ k : ℝ, (F j : ℝ → ℂ) =ᵐ[μ] expWave k :=
  rfl

/-- Characterization of `IsExpSystem`. -/
@[simp, grind =]
theorem isExpSystem_iff {μ : Measure ℝ} {p : ℝ≥0∞} (F : ℕ → Lp ℂ p μ) :
    IsExpSystem F ↔ ∀ j : ℕ, ∃ k : ℝ, (F j : ℝ → ℂ) =ᵐ[μ] expWave k :=
  Iff.rfl

/-- An arbitrarily indexed family of `L^p(μ)` functions is an exponential family if each element
agrees `μ`-almost everywhere with some `expWave k`. -/
def IsExpFamily {ι : Type*} {μ : Measure ℝ} {p : ℝ≥0∞} (F : ι → Lp ℂ p μ) : Prop :=
  ∀ j : ι, ∃ k : ℝ, (F j : ℝ → ℂ) =ᵐ[μ] expWave k

/-- Definitional unfolding of `IsExpFamily`. -/
theorem isExpFamily_def {ι : Type*} {μ : Measure ℝ} {p : ℝ≥0∞} (F : ι → Lp ℂ p μ) :
    IsExpFamily F = ∀ j : ι, ∃ k : ℝ, (F j : ℝ → ℂ) =ᵐ[μ] expWave k :=
  rfl

/-- Characterization of `IsExpFamily`. -/
@[simp, grind =]
theorem isExpFamily_iff {ι : Type*} {μ : Measure ℝ} {p : ℝ≥0∞} (F : ι → Lp ℂ p μ) :
    IsExpFamily F ↔ ∀ j : ι, ∃ k : ℝ, (F j : ℝ → ℂ) =ᵐ[μ] expWave k :=
  Iff.rfl

/-- Every `IsExpSystem` is an `IsExpFamily`. -/
theorem IsExpSystem.isExpFamily {μ : Measure ℝ} {p : ℝ≥0∞} {F : ℕ → Lp ℂ p μ}
    (hF : IsExpSystem F) : IsExpFamily F :=
  hF

/-- A family `atoms : ι → H` in a complex inner product space `H` is a frame if there exist
`A, B > 0` such that `A * ‖f‖^2 ≤ ∑' j, ‖⟪f, atoms j⟫_ℂ‖^2 ≤ B * ‖f‖^2` for all `f : H`. -/
def IsFrame {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (atoms : ι → H) : Prop :=
  ∃ A > 0, ∃ B > 0,
    ∀ f : H,
      A * ‖f‖ ^ 2 ≤ ∑' j, ‖⟪f, atoms j⟫_ℂ‖ ^ 2 ∧
      ∑' j, ‖⟪f, atoms j⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2

/-- Definitional unfolding of `IsFrame`. -/
theorem isFrame_def {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (atoms : ι → H) :
    IsFrame atoms =
      (∃ A > 0, ∃ B > 0,
        ∀ f : H,
          A * ‖f‖ ^ 2 ≤ ∑' j, ‖⟪f, atoms j⟫_ℂ‖ ^ 2 ∧
          ∑' j, ‖⟪f, atoms j⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2) :=
  rfl

/-- Characterization of `IsFrame`. -/
@[simp, grind =]
theorem isFrame_iff {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (atoms : ι → H) :
    IsFrame atoms ↔
      ∃ A > 0, ∃ B > 0,
        ∀ f : H,
          A * ‖f‖ ^ 2 ≤ ∑' j, ‖⟪f, atoms j⟫_ℂ‖ ^ 2 ∧
          ∑' j, ‖⟪f, atoms j⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2 :=
  Iff.rfl

/-- Bridge between `IsFrame` and `InnerProductSpace.IsHilbertFrame`: a family is a frame if and
only if it satisfies `IsHilbertFrame ℂ atoms A B` for some `0 < A ≤ B`. -/
theorem isFrame_iff_exists_isHilbertFrame {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (atoms : ι → H) :
    IsFrame atoms ↔ ∃ A B, InnerProductSpace.IsHilbertFrame ℂ atoms A B := by
  constructor
  · rintro ⟨A, hA, B, hB, h⟩
    refine ⟨A, max A B, InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, le_max_left A B, fun f ↦ ?_⟩⟩
    obtain ⟨hlow, hupp⟩ := h f
    have hcomm : (fun j : ι ↦ ‖⟪atoms j, f⟫_ℂ‖ ^ 2) = fun j : ι ↦ ‖⟪f, atoms j⟫_ℂ‖ ^ 2 := by
      ext j
      rw [norm_inner_symm]
    have hsum : Summable (fun j : ι ↦ ‖⟪atoms j, f⟫_ℂ‖ ^ 2) := by
      rw [hcomm]
      by_cases hf : f = 0
      · subst hf
        simp
      · have hpos : 0 < ∑' j, ‖⟪f, atoms j⟫_ℂ‖ ^ 2 :=
          lt_of_lt_of_le (mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hf))) hlow
        by_contra hns
        rw [tsum_eq_zero_of_not_summable hns] at hpos
        exact lt_irrefl 0 hpos
    have hsum' : Summable (fun j : ι ↦ ‖⟪atoms j, f⟫_ℂ‖ ^ 2) := hsum
    exact ⟨hsum', by rw [hcomm]; exact hlow,
      by rw [hcomm]
         exact hupp.trans (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg ‖f‖))⟩
  · rintro ⟨A, B, hf⟩
    rw [InnerProductSpace.isHilbertFrame_iff] at hf
    refine ⟨A, hf.1, B, hf.1.trans_le hf.2.1, fun f ↦ ?_⟩
    have hcomm : (fun j : ι ↦ ‖⟪f, atoms j⟫_ℂ‖ ^ 2) = fun j : ι ↦ ‖⟪atoms j, f⟫_ℂ‖ ^ 2 := by
      ext j
      rw [norm_inner_symm]
    rw [hcomm]
    exact ⟨(hf.2.2 f).2.1, (hf.2.2 f).2.2⟩

/-- A countable set `Λ : Set ℝ` forms a Fourier frame for `L^2(μ)` if `{expWaveLp μ λ : λ ∈ Λ}`
is a frame. -/
def IsFourierFrame (μ : Measure ℝ) [IsFiniteMeasure μ] (Λ : Set ℝ) : Prop :=
  Λ.Countable ∧ IsFrame (fun lam : Λ ↦ expWaveLp μ lam.1)

/-- Definitional unfolding of `IsFourierFrame`. -/
theorem isFourierFrame_def (μ : Measure ℝ) [IsFiniteMeasure μ] (Λ : Set ℝ) :
    IsFourierFrame μ Λ = (Λ.Countable ∧ IsFrame (fun lam : Λ ↦ expWaveLp μ lam.1)) :=
  rfl

/-- Characterization of `IsFourierFrame`. -/
@[simp, grind =]
theorem isFourierFrame_iff (μ : Measure ℝ) [IsFiniteMeasure μ] (Λ : Set ℝ) :
    IsFourierFrame μ Λ ↔ Λ.Countable ∧ IsFrame (fun lam : Λ ↦ expWaveLp μ lam.1) :=
  Iff.rfl

end ExponentialsAndFrames

section HaarSubspaces

/-- The indicator function `1_{C_η}` of a level-`m` cylinder in `L^2(cantorMeasure b)`. -/
noncomputable def cantorIndicatorLp (b : ℝ) (hb : 1 < b) {m : ℕ} (η : Fin m → Fin 2) :
    Lp ℂ 2 (cantorMeasure b) :=
  ((memLp_const (1 : ℂ)).indicator (measurableSet_wordCylinder hb η).nullMeasurableSet).toLp
    (Set.indicator (wordCylinder b η) (fun _ ↦ 1))

/-- Definitional unfolding of `cantorIndicatorLp`. -/
theorem cantorIndicatorLp_def (b : ℝ) (hb : 1 < b) {m : ℕ} (η : Fin m → Fin 2) :
    cantorIndicatorLp b hb η =
      ((memLp_const (1 : ℂ)).indicator (measurableSet_wordCylinder hb η).nullMeasurableSet).toLp
        (Set.indicator (wordCylinder b η) (fun _ ↦ 1)) :=
  rfl

/-- Almost-everywhere evaluation of `cantorIndicatorLp`. -/
theorem cantorIndicatorLp_ae_eq (b : ℝ) (hb : 1 < b) {m : ℕ} (η : Fin m → Fin 2) :
    (cantorIndicatorLp b hb η : ℝ → ℂ) =ᵐ[cantorMeasure b]
      Set.indicator (wordCylinder b η) (fun _ ↦ 1) :=
  MemLp.coeFn_toLp _

/-- Inner product of two level-`m` cylinder indicator functions in `L^2(cantorMeasure b)`. -/
theorem inner_cantorIndicatorLp {b : ℝ} (hb : 2 < b) {m : ℕ} (η₁ η₂ : Fin m → Fin 2) :
    ⟪cantorIndicatorLp b (by linarith) η₁, cantorIndicatorLp b (by linarith) η₂⟫_ℂ =
      if η₁ = η₂ then ((2 : ℝ)⁻¹ ^ m : ℂ) else 0 := by
  have hb1 : 1 < b := by linarith
  rw [L2.inner_def]
  have hcongr :
      (fun x : ℝ ↦
        ⟪(cantorIndicatorLp b hb1 η₁ : ℝ → ℂ) x,
          (cantorIndicatorLp b hb1 η₂ : ℝ → ℂ) x⟫_ℂ) =ᵐ[cantorMeasure b]
        fun x : ℝ ↦
          Set.indicator (wordCylinder b η₁ ∩ wordCylinder b η₂) (fun _ ↦ (1 : ℂ)) x := by
    filter_upwards [cantorIndicatorLp_ae_eq b hb1 η₁, cantorIndicatorLp_ae_eq b hb1 η₂]
      with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
    by_cases hx1 : x ∈ wordCylinder b η₁ <;> by_cases hx2 : x ∈ wordCylinder b η₂ <;>
      simp [hx1, hx2]
  rw [integral_congr_ae hcongr]
  split_ifs with heq
  · subst heq
    rw [Set.inter_self, integral_indicator (measurableSet_wordCylinder hb1 η₁),
      setIntegral_const, Complex.real_smul, mul_one, cantorMeasureReal_wordCylinder hb η₁,
      Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
  · have hdisj : wordCylinder b η₁ ∩ wordCylinder b η₂ = ∅ :=
      (disjoint_wordCylinder hb heq).inter_eq
    simp [hdisj]

/-- Squared `L^2` norm of `cantorIndicatorLp` is `2⁻¹ ^ m`. -/
theorem norm_cantorIndicatorLp_sq {b : ℝ} (hb : 2 < b) {m : ℕ} (η : Fin m → Fin 2) :
    ‖cantorIndicatorLp b (by linarith) η‖ ^ 2 = (2 : ℝ)⁻¹ ^ m := by
  have h := congrArg RCLike.re (inner_cantorIndicatorLp hb η η)
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  simp only [↓reduceIte, RCLike.re_to_complex] at h
  rw [h]
  norm_cast

/-- Splitting of `cantorIndicatorLp` into its two child cylinders. -/
theorem cantorIndicatorLp_eq_add_snoc {b : ℝ} (hb : 2 < b) {m : ℕ} (η : Fin m → Fin 2) :
    cantorIndicatorLp b (by linarith) η =
      cantorIndicatorLp b (by linarith) (Fin.snoc η 0) +
        cantorIndicatorLp b (by linarith) (Fin.snoc η 1) := by
  have hb1 : 1 < b := by linarith
  have hne : (Fin.snoc η (0 : Fin 2) : Fin (m + 1) → Fin 2) ≠ Fin.snoc η 1 := by
    intro h
    have hlast := congrFun h (Fin.last m)
    simp at hlast
  have hdisj := disjoint_wordCylinder hb hne
  apply Lp.ext
  have hae := Lp.coeFn_add (cantorIndicatorLp b hb1 (Fin.snoc η 0))
    (cantorIndicatorLp b hb1 (Fin.snoc η 1))
  filter_upwards [cantorIndicatorLp_ae_eq b hb1 η,
    cantorIndicatorLp_ae_eq b hb1 (Fin.snoc η 0),
    cantorIndicatorLp_ae_eq b hb1 (Fin.snoc η 1), hae] with x hx hx0 hx1 hadd
  rw [hx, hadd, Pi.add_apply, hx0, hx1, wordCylinder_eq_union_snoc hb1 η,
    Set.indicator_union_of_disjoint hdisj]

/-- Linear independence of `{cantorIndicatorLp b hb η : η : Fin m → Fin 2}` for `2 < b`. -/
theorem linearIndependent_cantorIndicatorLp {b : ℝ} (hb : 2 < b) (m : ℕ) :
    LinearIndependent ℂ (cantorIndicatorLp b (by linarith) (m := m)) := by
  have hb1 : 1 < b := by linarith
  have hnorm_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  rw [linearIndependent_iff']
  intro s c hc η hη
  have hinner := congrArg (fun x ↦ ⟪cantorIndicatorLp b hb1 η, x⟫_ℂ) hc
  rw [inner_zero_right, inner_sum] at hinner
  have hterm : ∀ τ ∈ s,
      ⟪cantorIndicatorLp b hb1 η, c τ • cantorIndicatorLp b hb1 τ⟫_ℂ =
        if τ = η then c η * ((2 : ℝ)⁻¹ ^ m : ℂ) else 0 := by
    intro τ _
    rw [inner_smul_right, inner_cantorIndicatorLp hb η τ]
    by_cases hteq : τ = η
    · subst hteq; simp
    · simp [Ne.symm hteq, hteq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hinner
  simp only [hη, ↓reduceIte] at hinner
  have hne : ((2 : ℝ)⁻¹ ^ m : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
  exact (mul_eq_zero.mp hinner).resolve_right hne

/-- The finite-dimensional subspace `V_n = span {1_{C_η} : η ∈ {0, 1}^n}` of
`L^2(cantorMeasure b)`. -/
noncomputable def cantorApproxSubspace (b : ℝ) (hb : 1 < b) (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (cantorMeasure b)) :=
  Submodule.span ℂ (Set.range (cantorIndicatorLp b hb (m := n)))

/-- Definitional unfolding of `cantorApproxSubspace`. -/
theorem cantorApproxSubspace_def (b : ℝ) (hb : 1 < b) (n : ℕ) :
    cantorApproxSubspace b hb n =
      Submodule.span ℂ (Set.range (cantorIndicatorLp b hb (m := n))) :=
  rfl

/-- Monotonicity `V_m ≤ V_n` for `m ≤ n` and `2 < b`. -/
theorem cantorApproxSubspace_mono {b : ℝ} (hb : 2 < b) {m n : ℕ} (hmn : m ≤ n) :
    cantorApproxSubspace b (by linarith) m ≤ cantorApproxSubspace b (by linarith) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
      refine (ih (Nat.le_add_right m k)).trans ?_
      rw [← add_assoc, cantorApproxSubspace, Submodule.span_le]
      rintro _ ⟨η, rfl⟩
      rw [cantorIndicatorLp_eq_add_snoc hb η]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨Fin.snoc η 0, rfl⟩)
        (Submodule.subset_span ⟨Fin.snoc η 1, rfl⟩)

/-- Dimension `dim V_n = 2 ^ n` for `2 < b`. -/
theorem finrank_cantorApproxSubspace {b : ℝ} (hb : 2 < b) (n : ℕ) :
    Module.finrank ℂ (cantorApproxSubspace b (by linarith) n) = 2 ^ n := by
  rw [cantorApproxSubspace, finrank_span_eq_card (linearIndependent_cantorIndicatorLp hb n),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The orthogonal difference subspace `W_n = V_n ⊖ V_{n-1}` of `L^2(cantorMeasure b)`. -/
noncomputable def cantorDetailSubspace (b : ℝ) (hb : 1 < b) (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (cantorMeasure b)) :=
  cantorApproxSubspace b hb n ⊓ (cantorApproxSubspace b hb (n - 1))ᗮ

/-- Definitional unfolding of `cantorDetailSubspace`. -/
theorem cantorDetailSubspace_def (b : ℝ) (hb : 1 < b) (n : ℕ) :
    cantorDetailSubspace b hb n =
      cantorApproxSubspace b hb n ⊓ (cantorApproxSubspace b hb (n - 1))ᗮ :=
  rfl

/-- Normalized Haar function `ψ_η = 2^{m/2} (1_{C_{(η,0)}} - 1_{C_{(η,1)}})` at level `m + 1`
in `L^2(cantorMeasure b)`. -/
noncomputable def cantorHaarLp (b : ℝ) (hb : 1 < b) (m : ℕ) (η : Fin m → Fin 2) :
    Lp ℂ 2 (cantorMeasure b) :=
  ((Real.sqrt 2 ^ m : ℝ) : ℂ) •
    (cantorIndicatorLp b hb (Fin.snoc η 0) - cantorIndicatorLp b hb (Fin.snoc η 1))

/-- Definitional unfolding of `cantorHaarLp`. -/
theorem cantorHaarLp_def (b : ℝ) (hb : 1 < b) (m : ℕ) (η : Fin m → Fin 2) :
    cantorHaarLp b hb m η =
      ((Real.sqrt 2 ^ m : ℝ) : ℂ) •
        (cantorIndicatorLp b hb (Fin.snoc η 0) - cantorIndicatorLp b hb (Fin.snoc η 1)) :=
  rfl

/-- Every Haar function `cantorHaarLp b hb m η` lies in `cantorDetailSubspace b hb (m + 1)` for
`2 < b`. -/
theorem cantorHaarLp_mem_cantorDetailSubspace {b : ℝ} (hb : 2 < b) (m : ℕ) (η : Fin m → Fin 2) :
    cantorHaarLp b (by linarith) m η ∈ cantorDetailSubspace b (by linarith) (m + 1) := by
  have hb1 : 1 < b := by linarith
  have hcast : ∀ τ : Fin (m + 1) → Fin 2,
      cantorIndicatorLp b hb1 τ ∈ cantorApproxSubspace b hb1 (m + 1) := fun τ ↦
    Submodule.subset_span ⟨τ, rfl⟩
  have hmemVn : cantorHaarLp b hb1 m η ∈ cantorApproxSubspace b hb1 (m + 1) := by
    rw [cantorHaarLp_def]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hcast _) (hcast _))
  have hmemOrth : cantorHaarLp b hb1 m η ∈ (cantorApproxSubspace b hb1 m)ᗮ := by
    rw [cantorApproxSubspace, Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨τ, rfl⟩ := h
      rw [cantorHaarLp_def, inner_smul_right, inner_sub_right,
        cantorIndicatorLp_eq_add_snoc hb τ, inner_add_left, inner_add_left,
        inner_cantorIndicatorLp hb, inner_cantorIndicatorLp hb,
        inner_cantorIndicatorLp hb, inner_cantorIndicatorLp hb]
      have h01 : (Fin.snoc τ (0 : Fin 2) : Fin (m + 1) → Fin 2) ≠ Fin.snoc η 1 := by
        intro h; have := congrFun h (Fin.last m); simp at this
      have h10 : (Fin.snoc τ (1 : Fin 2) : Fin (m + 1) → Fin 2) ≠ Fin.snoc η 0 := by
        intro h; have := congrFun h (Fin.last m); simp at this
      have h00 :
          (Fin.snoc (α := fun _ ↦ Fin 2) τ 0 = Fin.snoc (α := fun _ ↦ Fin 2) η 0) ↔ τ = η := by
        constructor
        · intro h; ext i; exact congrArg Fin.val (by simpa using congrFun h i.castSucc)
        · rintro rfl; rfl
      have h11 :
          (Fin.snoc (α := fun _ ↦ Fin 2) τ 1 = Fin.snoc (α := fun _ ↦ Fin 2) η 1) ↔ τ = η := by
        constructor
        · intro h; ext i; exact congrArg Fin.val (by simpa using congrFun h i.castSucc)
        · rintro rfl; rfl
      simp only [h01, h10, h00, h11, ↓reduceIte, add_zero, zero_add, sub_self, mul_zero]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  exact ⟨hmemVn, by simpa using hmemOrth⟩

/-- Orthonormality of the Cantor Haar family `{cantorHaarLp b hb m η : η : Fin m → Fin 2}`
for `2 < b`. -/
theorem orthonormal_cantorHaarLp {b : ℝ} (hb : 2 < b) (m : ℕ) :
    Orthonormal ℂ (cantorHaarLp b (by linarith) m) := by
  have hb1 : 1 < b := by linarith
  rw [orthonormal_iff_ite]
  intro η₁ η₂
  rw [cantorHaarLp_def, cantorHaarLp_def, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right,
    inner_cantorIndicatorLp hb, inner_cantorIndicatorLp hb,
    inner_cantorIndicatorLp hb, inner_cantorIndicatorLp hb]
  have h01 : (Fin.snoc η₁ (0 : Fin 2) : Fin (m + 1) → Fin 2) ≠ Fin.snoc η₂ 1 := by
    intro h; have := congrFun h (Fin.last m); simp at this
  have h10 : (Fin.snoc η₁ (1 : Fin 2) : Fin (m + 1) → Fin 2) ≠ Fin.snoc η₂ 0 := by
    intro h; have := congrFun h (Fin.last m); simp at this
  have h00 :
      (Fin.snoc (α := fun _ ↦ Fin 2) η₁ 0 = Fin.snoc (α := fun _ ↦ Fin 2) η₂ 0) ↔ η₁ = η₂ := by
    constructor
    · intro h; ext i; exact congrArg Fin.val (by simpa using congrFun h i.castSucc)
    · rintro rfl; rfl
  have h11 :
      (Fin.snoc (α := fun _ ↦ Fin 2) η₁ 1 = Fin.snoc (α := fun _ ↦ Fin 2) η₂ 1) ↔ η₁ = η₂ := by
    constructor
    · intro h; ext i; exact congrArg Fin.val (by simpa using congrFun h i.castSucc)
    · rintro rfl; rfl
  simp only [h01, h10, h00, h11, ↓reduceIte, sub_zero, zero_sub, sub_neg_eq_add]
  by_cases heq : η₁ = η₂
  · subst heq
    simp only [↓reduceIte, Complex.conj_ofReal]
    norm_cast
    rw [← two_mul, ← mul_assoc, ← mul_pow, Real.mul_self_sqrt (by norm_num), pow_succ',
      ← mul_assoc 2, mul_inv_cancel₀ (by norm_num), one_mul, ← mul_pow,
      mul_inv_cancel₀ (by norm_num), one_pow]
  · simp [heq]

/-- Dimension `dim W_n = 2 ^ (n - 1)` for `1 ≤ n` and `2 < b`. -/
theorem finrank_cantorDetailSubspace {b : ℝ} (hb : 2 < b) {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (cantorDetailSubspace b (by linarith) n) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hb1 : 1 < b := by linarith
  have hle : cantorApproxSubspace b hb1 m ≤ cantorApproxSubspace b hb1 (m + 1) :=
    cantorApproxSubspace_mono hb (Nat.le_succ m)
  have hfd : FiniteDimensional ℂ (cantorApproxSubspace b hb1 (m + 1)) := by
    rw [cantorApproxSubspace]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hfd_sub : FiniteDimensional ℂ (cantorApproxSubspace b hb1 m) :=
    Submodule.finiteDimensional_of_le hle
  have horth : (cantorApproxSubspace b hb1 m).HasOrthogonalProjection := inferInstance
  have hsplit : cantorApproxSubspace b hb1 m ⊔ cantorDetailSubspace b hb1 (m + 1) =
      cantorApproxSubspace b hb1 (m + 1) := by
    rw [cantorDetailSubspace, Nat.add_sub_cancel, inf_comm]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  have hdisj : Disjoint (cantorApproxSubspace b hb1 m) (cantorDetailSubspace b hb1 (m + 1)) := by
    rw [cantorDetailSubspace, Nat.add_sub_cancel]
    exact (Submodule.orthogonal_disjoint (cantorApproxSubspace b hb1 m)).mono_right
      inf_le_right
  have hfd_sup :
      FiniteDimensional ℂ ↥(cantorApproxSubspace b hb1 m ⊔ cantorDetailSubspace b hb1 (m + 1)) := by
    rw [hsplit]
    exact hfd
  have hfd_det : FiniteDimensional ℂ ↥(cantorDetailSubspace b hb1 (m + 1)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (cantorApproxSubspace b hb1 m)
    (cantorDetailSubspace b hb1 (m + 1))
  rw [hsplit, hdisj.eq_bot, finrank_bot, add_zero, finrank_cantorApproxSubspace hb m,
    finrank_cantorApproxSubspace hb (m + 1)] at hadd
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hdet : Module.finrank ℂ ↥(cantorDetailSubspace b hb1 (m + 1)) = 2 ^ m := by omega
  change Module.finrank ℂ ↥(cantorDetailSubspace b hb1 (m + 1)) = 2 ^ (m + 1 - 1)
  rw [Nat.add_sub_cancel]
  exact hdet

/-- The Cantor Haar family `{cantorHaarLp b hb m η}` spans `W_{m+1}` for `2 < b`. -/
theorem span_cantorHaarLp_eq_cantorDetailSubspace {b : ℝ} (hb : 2 < b) (m : ℕ) :
    Submodule.span ℂ (Set.range (cantorHaarLp b (by linarith) m)) =
      cantorDetailSubspace b (by linarith) (m + 1) := by
  have hb1 : 1 < b := by linarith
  have hle : Submodule.span ℂ (Set.range (cantorHaarLp b hb1 m)) ≤
      cantorDetailSubspace b hb1 (m + 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨η, rfl⟩
    exact cantorHaarLp_mem_cantorDetailSubspace hb m η
  have hfd_amb : FiniteDimensional ℂ (cantorApproxSubspace b hb1 (m + 1)) := by
    rw [cantorApproxSubspace]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hfd : FiniteDimensional ℂ (cantorDetailSubspace b hb1 (m + 1)) :=
    Submodule.finiteDimensional_of_le (inf_le_left :
      cantorDetailSubspace b hb1 (m + 1) ≤ cantorApproxSubspace b hb1 (m + 1))
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card (orthonormal_cantorHaarLp hb m).linearIndependent,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    finrank_cantorDetailSubspace hb (Nat.le_add_left 1 m)]
  simp

/-- Orthonormal basis of `W_n = cantorDetailSubspace b hb n` formed by the Cantor Haar functions
for `2 < b` and `1 ≤ n`. -/
noncomputable def cantorHaarBasis {b : ℝ} (hb : 2 < b) {n : ℕ} (hn : 1 ≤ n) :
    OrthonormalBasis (Fin (n - 1) → Fin 2) ℂ (cantorDetailSubspace b (by linarith) n) :=
  let hb1 : 1 < b := by linarith
  have hmem : ∀ η : Fin (n - 1) → Fin 2,
      cantorHaarLp b hb1 (n - 1) η ∈ cantorDetailSubspace b hb1 n := fun η ↦ by
    have h := cantorHaarLp_mem_cantorDetailSubspace hb (n - 1) η
    rwa [Nat.sub_add_cancel hn] at h
  have horth : Orthonormal ℂ (fun η : Fin (n - 1) → Fin 2 ↦
      (⟨cantorHaarLp b hb1 (n - 1) η, hmem η⟩ : cantorDetailSubspace b hb1 n)) := by
    simpa [orthonormal_iff_ite] using orthonormal_cantorHaarLp hb (n - 1)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun η : Fin (n - 1) → Fin 2 ↦
      (⟨cantorHaarLp b hb1 (n - 1) η, hmem η⟩ : cantorDetailSubspace b hb1 n)) := by
    have hsp := span_cantorHaarLp_eq_cantorDetailSubspace hb (n - 1)
    rw [Nat.sub_add_cancel hn] at hsp
    rintro ⟨x, hx⟩ _
    rw [← hsp] at hx
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨c, Subtype.ext ?_⟩
    simpa [Finsupp.sum] using hc
  OrthonormalBasis.mk horth hspan

/-- Evaluation of `cantorHaarBasis`: each basis element coerces to `cantorHaarLp`. -/
@[simp]
theorem cantorHaarBasis_apply {b : ℝ} (hb : 2 < b) {n : ℕ} (hn : 1 ≤ n)
    (η : Fin (n - 1) → Fin 2) :
    ((cantorHaarBasis hb hn η : cantorDetailSubspace b (by linarith) n) :
        Lp ℂ 2 (cantorMeasure b)) =
      cantorHaarLp b (by linarith) (n - 1) η := by
  dsimp [cantorHaarBasis]
  rw [OrthonormalBasis.coe_mk]

end HaarSubspaces

section HaarCoefficientAndSampling

/-- The sampling weight `w_n(λ) = F(λ / b^n) sin^2(2π λ / b^n)`. -/
noncomputable def cantorWeight (b : ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  fourierCantorMeasureModSq b (lam / b ^ n) * Real.sin (2 * Real.pi * lam / b ^ n) ^ 2

/-- Definitional unfolding of `cantorWeight`. -/
theorem cantorWeight_def (b : ℝ) (n : ℕ) (lam : ℝ) :
    cantorWeight b n lam =
      fourierCantorMeasureModSq b (lam / b ^ n) * Real.sin (2 * Real.pi * lam / b ^ n) ^ 2 :=
  rfl

/-- Nonnegativity of `cantorWeight`. -/
theorem cantorWeight_nonneg (b : ℝ) (n : ℕ) (lam : ℝ) : 0 ≤ cantorWeight b n lam :=
  mul_nonneg (fourierCantorMeasureModSq_nonneg _ _) (sq_nonneg _)

/-- Upper bound `cantorWeight b n lam ≤ 1`. -/
theorem cantorWeight_le_one (b : ℝ) (n : ℕ) (lam : ℝ) :
    cantorWeight b n lam ≤ 1 := by
  rw [cantorWeight_def]
  calc
    fourierCantorMeasureModSq b (lam / b ^ n) * Real.sin (2 * Real.pi * lam / b ^ n) ^ 2
      ≤ 1 * 1 := mul_le_mul (fourierCantorMeasureModSq_le_one b _) (Real.sin_sq_le_one _)
          (sq_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The circle phase `z_n(λ) = (2 b λ / b^n : AddCircle 1)`. -/
noncomputable def cantorPhase (b : ℝ) (n : ℕ) (lam : ℝ) : AddCircle (1 : ℝ) :=
  ((2 * b * lam / b ^ n : ℝ) : AddCircle (1 : ℝ))

/-- Definitional unfolding of `cantorPhase`. -/
theorem cantorPhase_def (b : ℝ) (n : ℕ) (lam : ℝ) :
    cantorPhase b n lam = ((2 * b * lam / b ^ n : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

/-- The Cantor Haar function `ψ_q` indexed by integer frequency `q ∈ digitSet b (n - 1)`. -/
noncomputable def cantorHaarByDigit (b : ℕ) (hb : 1 < b) (n : ℕ) (q : ℕ) :
    Lp ℂ 2 (cantorMeasure b) :=
  let hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  if hq : q ∈ digitSet b (n - 1) then
    cantorHaarLp (b : ℝ) hbR (n - 1) ((digitWordEquiv b hb (n - 1)).symm ⟨q, hq⟩)
  else
    0

/-- Definitional unfolding of `cantorHaarByDigit`. -/
theorem cantorHaarByDigit_def (b : ℕ) (hb : 1 < b) (n q : ℕ) :
    cantorHaarByDigit b hb n q =
      if hq : q ∈ digitSet b (n - 1) then
        cantorHaarLp (b : ℝ) (by exact_mod_cast hb) (n - 1)
          ((digitWordEquiv b hb (n - 1)).symm ⟨q, hq⟩)
      else
        0 :=
  rfl

/-- Value of `cantorHaarByDigit` on `q ∈ digitSet b (n - 1)`. -/
@[simp]
theorem cantorHaarByDigit_of_mem {b : ℕ} (hb : 1 < b) {n q : ℕ} (hq : q ∈ digitSet b (n - 1)) :
    cantorHaarByDigit b hb n q =
      cantorHaarLp (b : ℝ) (by exact_mod_cast hb) (n - 1)
        ((digitWordEquiv b hb (n - 1)).symm ⟨q, hq⟩) := by
  simp [cantorHaarByDigit_def, hq]

/-- Value of `cantorHaarByDigit` outside `digitSet b (n - 1)`. -/
@[simp]
theorem cantorHaarByDigit_of_notMem {b : ℕ} (hb : 1 < b) {n q : ℕ}
    (hq : q ∉ digitSet b (n - 1)) :
    cantorHaarByDigit b hb n q = 0 := by
  simp [cantorHaarByDigit_def, hq]

/-- Orthonormality of `cantorHaarByDigit` over `q ∈ digitSet b (n - 1)` for `2 < b`. -/
theorem orthonormal_cantorHaarByDigit {b : ℕ} (hb : 2 < b) (n : ℕ) :
    Orthonormal ℂ (fun q : {q : ℕ // q ∈ digitSet b (n - 1)} ↦
      cantorHaarByDigit b (by omega) n q.1) := by
  have hb1 : 1 < b := by omega
  have hbR : (2 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hfun : (fun q : {q : ℕ // q ∈ digitSet b (n - 1)} ↦
      cantorHaarByDigit b hb1 n q.1) =
      fun q ↦ cantorHaarLp (b : ℝ) (by linarith) (n - 1)
        ((digitWordEquiv b hb1 (n - 1)).symm q) := by
    ext1 q
    rw [cantorHaarByDigit_of_mem hb1 q.2]
  rw [hfun]
  exact (orthonormal_cantorHaarLp hbR (n - 1)).comp _
    (digitWordEquiv b hb1 (n - 1)).symm.injective

private theorem inner_expWaveLp_cantorIndicatorLp {b : ℝ} (hb : 2 < b) {m : ℕ}
    (τ : Fin m → Fin 2) (lam : ℝ) :
    ⟪expWaveLp (cantorMeasure b) lam, cantorIndicatorLp b (by linarith) τ⟫_ℂ =
      ((2 : ℝ)⁻¹ ^ m : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) * (wordAffineShift b τ : ℂ)) *
        fourierCantorMeasure b (lam / b ^ m) := by
  have hb1 : 1 < b := by linarith
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb1).ne'
  have hint : Integrable (fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) * (x : ℂ))) (cantorMeasure b) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (lam : ℂ) * (x : ℂ) =
        ((-(2 * Real.pi * lam * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hL2 : ⟪expWaveLp (cantorMeasure b) lam, cantorIndicatorLp b hb1 τ⟫_ℂ =
      ∫ x in wordCylinder b τ,
        Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) * (x : ℂ)) ∂(cantorMeasure b) := by
    rw [L2.inner_def, ← integral_indicator (measurableSet_wordCylinder hb1 τ)]
    refine integral_congr_ae ?_
    filter_upwards [expWaveLp_ae_eq (cantorMeasure b) lam, cantorIndicatorLp_ae_eq b hb1 τ]
      with x h1 h2
    rw [h1, h2, RCLike.inner_apply, expWave_def, ← Complex.exp_conj]
    by_cases hx : x ∈ wordCylinder b τ
    · simp only [hx, Set.indicator_of_mem, one_mul, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I]
      congr 1; ring
    · simp [hx]
  rw [hL2, setIntegral_wordCylinder hb τ hint]
  have hfn : (fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) * (wordContract b τ x : ℂ))) =
      fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) * (wordAffineShift b τ : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I) * ((lam / b ^ m : ℝ) : ℂ) * (x : ℂ)) := by
    ext x
    rw [wordContract_eq hb0 τ x, ← Complex.exp_add]
    congr 1
    push_cast
    rw [inv_pow]
    ring
  rw [hfn, integral_const_mul, ← fourierCantorMeasure_def, Complex.real_smul]
  push_cast
  ring

private theorem inner_expWaveLp_cantorHaarLp_eq {b : ℝ} (hb : 2 < b) (m : ℕ)
    (η : Fin m → Fin 2) (lam : ℝ) :
    ⟪expWaveLp (cantorMeasure b) lam, cantorHaarLp b (by linarith) m η⟫_ℂ =
      (((Real.sqrt 2 ^ m * (2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) *
        fourierCantorMeasure b (lam / b ^ (m + 1)) *
        (1 - Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) *
          ((2 / b ^ (m + 1) : ℝ) : ℂ)))) *
        Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) * (wordAffineShift b η : ℂ)) := by
  have hb1 : 1 < b := by linarith
  rw [cantorHaarLp_def, inner_smul_right, inner_sub_right]
  have h0 : ⟪expWaveLp (cantorMeasure b) lam,
      cantorIndicatorLp b hb1 (Fin.snoc η 0)⟫_ℂ =
      ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) * (wordAffineShift b η : ℂ)) *
        fourierCantorMeasure b (lam / b ^ (m + 1)) := by
    rw [inner_expWaveLp_cantorIndicatorLp hb, wordAffineShift_snoc]
    simp
  have h1 : ⟪expWaveLp (cantorMeasure b) lam,
      cantorIndicatorLp b hb1 (Fin.snoc η 1)⟫_ℂ =
      ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) *
          ((wordAffineShift b η + 2 / b ^ (m + 1) : ℝ) : ℂ)) *
        fourierCantorMeasure b (lam / b ^ (m + 1)) := by
    rw [inner_expWaveLp_cantorIndicatorLp hb, wordAffineShift_snoc]
    simp
  rw [h0, h1, show -(2 * (Real.pi : ℂ) * Complex.I) * (lam : ℂ) *
      ((wordAffineShift b η + 2 / b ^ (m + 1) : ℝ) : ℂ) =
    (-(2 * (Real.pi : ℂ) * Complex.I) * (lam : ℂ) * (wordAffineShift b η : ℂ)) +
      (-(2 * (Real.pi : ℂ) * Complex.I) * (lam : ℂ) * ((2 / b ^ (m + 1) : ℝ) : ℂ)) by
      push_cast; ring, Complex.exp_add]
  push_cast
  ring

private theorem norm_sq_haarFactor (b : ℝ) {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    ‖(((Real.sqrt 2 ^ (n - 1) * (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
        fourierCantorMeasure b (lam / b ^ n) *
        (1 - Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) *
          ((2 / b ^ n : ℝ) : ℂ))))‖ ^ 2 =
      cantorWeight b n lam / (2 : ℝ) ^ (n - 1) := by
  rw [norm_mul, norm_mul, mul_pow, mul_pow, ← fourierCantorMeasureModSq_def]
  have hcoeff :
      ‖((Real.sqrt 2 ^ (n - 1) * (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ)‖ ^ 2 =
        (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul, mul_comm _ 2,
      pow_mul, Real.sq_sqrt (by norm_num), inv_pow, inv_pow, ← pow_mul, mul_comm n 2]
    have h2 : (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (2 * n))⁻¹ = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
      rw [show 2 * n = (n - 1) + (n + 1) by omega, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul]
    rw [h2, inv_pow]
  have hwave :
      ‖1 - Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) * ((2 / b ^ n : ℝ) : ℂ))‖ ^ 2 =
        4 * Real.sin (2 * Real.pi * lam / b ^ n) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, show -(2 * (Real.pi : ℂ) * Complex.I) * (lam : ℂ) *
        ((2 / b ^ n : ℝ) : ℂ) = ((-(4 * Real.pi * lam / b ^ n) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg,
      show (1 : ℂ) - ((Real.cos (4 * Real.pi * lam / b ^ n) : ℂ) +
        ((-Real.sin (4 * Real.pi * lam / b ^ n) : ℝ) : ℂ) * Complex.I) =
        ((1 - Real.cos (4 * Real.pi * lam / b ^ n) : ℝ) : ℂ) +
          ((Real.sin (4 * Real.pi * lam / b ^ n) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]
    have hcos : Real.cos (4 * Real.pi * lam / b ^ n) =
        1 - 2 * Real.sin (2 * Real.pi * lam / b ^ n) ^ 2 := by
      rw [show 4 * Real.pi * lam / b ^ n = 2 * (2 * Real.pi * lam / b ^ n) by ring,
        Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * lam / b ^ n)]
    have hsin : Real.sin (4 * Real.pi * lam / b ^ n) ^ 2 +
        Real.cos (4 * Real.pi * lam / b ^ n) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    nlinarith
  rw [hcoeff, hwave, cantorWeight_def]
  have hpow : (2 : ℝ)⁻¹ ^ (n + 1) * 4 = ((2 : ℝ) ^ (n - 1))⁻¹ := by
    rw [show n + 1 = (n - 1) + 2 by omega, pow_add, inv_pow, mul_assoc]
    norm_num
  rw [show (2 : ℝ)⁻¹ ^ (n + 1) * fourierCantorMeasureModSq b (lam / b ^ n) *
      (4 * Real.sin (2 * Real.pi * lam / b ^ n) ^ 2) =
    ((2 : ℝ)⁻¹ ^ (n + 1) * 4) *
      (fourierCantorMeasureModSq b (lam / b ^ n) * Real.sin (2 * Real.pi * lam / b ^ n) ^ 2) by
    ring, hpow, div_eq_mul_inv]
  ring

private theorem exp_neg_wordAffineShift_eq_fourier {b : ℕ} (hb : b ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (η : Fin (n - 1) → Fin 2) (lam : ℝ) :
    Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) * (wordAffineShift (b : ℝ) η : ℂ)) =
      fourier (-(digitWordToNat b η : ℤ)) (cantorPhase (b : ℝ) n lam) := by
  have hbR0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hpow0 : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n hbR0
  have hshift := pow_mul_sum_two_mul_div_eq b hb hn η
  have ha : wordAffineShift (b : ℝ) η =
      2 * (b : ℝ) * (digitWordToNat b η : ℝ) / (b : ℝ) ^ n := by
    rw [wordAffineShift_def, eq_div_iff hpow0, mul_comm _ ((b : ℝ) ^ n)]
    exact hshift
  rw [cantorPhase_def, fourier_coe_apply]
  congr 1
  rw [ha]
  push_cast
  field_simp [hpow0]

/-- Squared inner product of a single Cantor Haar function against `expWaveLp (cantorMeasure b) lam`
for `2 < b` and `1 ≤ n`. -/
theorem inner_expWaveLp_cantorHaarLp_norm_sq {b : ℝ} (hb : 2 < b) {n : ℕ} (hn : 1 ≤ n)
    (η : Fin (n - 1) → Fin 2) (lam : ℝ) :
    ‖⟪cantorHaarLp b (by linarith) (n - 1) η, expWaveLp (cantorMeasure b) lam⟫_ℂ‖ ^ 2 =
      (2 : ℝ)⁻¹ ^ (n - 1) * cantorWeight b n lam := by
  rw [norm_inner_symm, inner_expWaveLp_cantorHaarLp_eq hb (n - 1) η lam,
    Nat.sub_add_cancel hn, norm_mul, mul_pow, norm_sq_haarFactor b hn lam]
  have hunit :
      ‖Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) *
        (wordAffineShift b η : ℂ))‖ = 1 := by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (lam : ℂ) * (wordAffineShift b η : ℂ) =
        ((-(2 * Real.pi * lam * wordAffineShift b η) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_pow, mul_one, div_eq_mul_inv, inv_pow, mul_comm]

/-- Haar coefficient identity: for any linear combination
`f = ∑ q ∈ digitSet b (n - 1), c q • ψ_q` in `cantorDetailSubspace`,
`‖⟪f, e_λ⟫‖^2 = (w_n(λ) / 2^{n-1}) * ‖∑ q ∈ digitSet b (n - 1), c q e^{-2π i q z_n(λ)}‖^2`. -/
theorem norm_inner_sum_cantorHaarByDigit_sq {b : ℕ} (hb : 2 < b) {n : ℕ} (hn : 1 ≤ n)
    (c : ℕ → ℂ) (lam : ℝ) :
    ‖⟪∑ q ∈ digitSet b (n - 1), c q • cantorHaarByDigit b (by omega) n q,
        expWaveLp (cantorMeasure b) lam⟫_ℂ‖ ^ 2 =
      (cantorWeight (b : ℝ) n lam / (2 : ℝ) ^ (n - 1)) *
        ‖∑ q ∈ digitSet b (n - 1), c q * fourier (-(q : ℤ)) (cantorPhase (b : ℝ) n lam)‖ ^ 2 := by
  have hb1 : 1 < b := by omega
  have hb0 : b ≠ 0 := by omega
  have hbR : (2 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [norm_inner_symm, inner_sum]
  have hterm : ∀ q ∈ digitSet b (n - 1),
      ⟪expWaveLp (cantorMeasure b) lam, c q • cantorHaarByDigit b hb1 n q⟫_ℂ =
        (((Real.sqrt 2 ^ (n - 1) * (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
          fourierCantorMeasure (b : ℝ) (lam / (b : ℝ) ^ n) *
          (1 - Complex.exp (-(2 * Real.pi * Complex.I) * (lam : ℂ) *
            ((2 / (b : ℝ) ^ n : ℝ) : ℂ)))) *
          (c q * fourier (-(q : ℤ)) (cantorPhase (b : ℝ) n lam)) := by
    intro q hq
    rw [inner_smul_right, cantorHaarByDigit_of_mem hb1 hq,
      inner_expWaveLp_cantorHaarLp_eq hbR (n - 1) _ lam, Nat.sub_add_cancel hn,
      exp_neg_wordAffineShift_eq_fourier hb0 hn _ lam, digitWordToNat_digitWordEquiv_symm]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, norm_mul, mul_pow,
    norm_sq_haarFactor (b : ℝ) hn lam]

/-- The discrete circle sampling measure `σ_n = 2^{-(n-1)} ∑_{j} w_n(k_j) δ_{z_n(k_j)}` on
`AddCircle (1 : ℝ)`. -/
noncomputable def samplingMeasure (b : ℝ) {ι : Type*} (k : ι → ℝ) (n : ℕ) :
    Measure (AddCircle (1 : ℝ)) :=
  ((2⁻¹ : ℝ≥0∞) ^ (n - 1)) •
    Measure.sum (fun j : ι ↦
      ENNReal.ofReal (cantorWeight b n (k j)) • Measure.dirac (cantorPhase b n (k j)))

/-- Definitional unfolding of `samplingMeasure`. -/
theorem samplingMeasure_def (b : ℝ) {ι : Type*} (k : ι → ℝ) (n : ℕ) :
    samplingMeasure b k n =
      ((2⁻¹ : ℝ≥0∞) ^ (n - 1)) •
        Measure.sum (fun j : ι ↦
          ENNReal.ofReal (cantorWeight b n (k j)) • Measure.dirac (cantorPhase b n (k j))) :=
  rfl

/-- Total mass bound `σ_n(𝕋) ≤ B` when `{expWaveLp (cantorMeasure b) (k j)}` is an
`(A, B)`-Hilbert frame. -/
theorem samplingMeasure_univ_le {b : ℕ} (hb : 2 < b) {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B) :
    samplingMeasure (b : ℝ) k n Set.univ ≤ ENNReal.ofReal B := by
  have hbR : (2 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbR1 : (1 : ℝ) < (b : ℝ) := by linarith
  let η : Fin (n - 1) → Fin 2 := fun _ ↦ 0
  let ψ := cantorHaarLp (b : ℝ) hbR1 (n - 1) η
  have hψ_norm : ‖ψ‖ ^ 2 = 1 := by
    have h := congrArg RCLike.re
      ((orthonormal_iff_ite.mp (orthonormal_cantorHaarLp hbR (n - 1))) η η)
    rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at h
    simpa [ψ] using h
  have hupper := hf.isBesselFamily.tsum_le ψ
  rw [hψ_norm, mul_one] at hupper
  have hcomm : (fun j : ι ↦ (2 : ℝ)⁻¹ ^ (n - 1) * cantorWeight (b : ℝ) n (k j)) =
      fun j : ι ↦ ‖⟪expWaveLp (cantorMeasure b) (k j), ψ⟫_ℂ‖ ^ 2 := by
    ext j
    rw [norm_inner_symm, inner_expWaveLp_cantorHaarLp_norm_sq hbR hn η (k j)]
  have hsummable : Summable (fun j : ι ↦ (2 : ℝ)⁻¹ ^ (n - 1) * cantorWeight (b : ℝ) n (k j)) := by
    rw [hcomm]
    exact hf.isBesselFamily.summable ψ
  have htsum : (∑' j : ι, (2 : ℝ)⁻¹ ^ (n - 1) * cantorWeight (b : ℝ) n (k j)) ≤ B := by
    rw [hcomm]
    exact hupper
  rw [samplingMeasure_def, smul_apply, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.tsum_mul_left]
  calc
    ∑' j : ι, (2⁻¹ : ℝ≥0∞) ^ (n - 1) * ENNReal.ofReal (cantorWeight (b : ℝ) n (k j))
      = ∑' j : ι, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n - 1) * cantorWeight (b : ℝ) n (k j)) := by
          refine tsum_congr fun j ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (∑' j : ι, (2 : ℝ)⁻¹ ^ (n - 1) * cantorWeight (b : ℝ) n (k j)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (by positivity)
            (cantorWeight_nonneg _ _ _)) hsummable).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal htsum

/-- Finiteness of `samplingMeasure (b : ℝ) k n` under a Hilbert frame hypothesis. -/
theorem isFiniteMeasure_samplingMeasure {b : ℕ} (hb : 2 < b) {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B) :
    IsFiniteMeasure (samplingMeasure (b : ℝ) k n) :=
  ⟨lt_of_le_of_lt (samplingMeasure_univ_le hb hn hf) ENNReal.ofReal_lt_top⟩

/-- Evaluation of the integral of a continuous function `g : AddCircle (1 : ℝ) → ℝ` against
`samplingMeasure (b : ℝ) k n`. -/
theorem integral_samplingMeasure_eq_tsum {b : ℕ} (hb : 2 < b) {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B)
    (g : AddCircle (1 : ℝ) → ℝ) (hg : Continuous g) :
    ∫ z, g z ∂(samplingMeasure (b : ℝ) k n) =
      (2 : ℝ)⁻¹ ^ (n - 1) *
        ∑' j : ι, cantorWeight (b : ℝ) n (k j) * g (cantorPhase (b : ℝ) n (k j)) := by
  have := isFiniteMeasure_samplingMeasure hb hn hf
  have htoReal : ∀ j : ι,
      (ENNReal.ofReal (cantorWeight (b : ℝ) n (k j))).toReal = cantorWeight (b : ℝ) n (k j) :=
    fun j ↦ ENNReal.toReal_ofReal (cantorWeight_nonneg _ _ _)
  have hint_sum : Integrable g (Measure.sum (fun j : ι ↦
      ENNReal.ofReal (cantorWeight (b : ℝ) n (k j)) •
        Measure.dirac (cantorPhase (b : ℝ) n (k j)))) := by
    have hsm : Integrable g (samplingMeasure (b : ℝ) k n) := hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace g)
    rw [samplingMeasure_def] at hsm
    exact (integrable_smul_measure (pow_ne_zero (n - 1) (by norm_num))
      (ENNReal.pow_ne_top (by norm_num))).mp hsm
  rw [samplingMeasure_def, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, integral_sum_measure hint_sum]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [integral_smul_measure, integral_dirac, htoReal, smul_eq_mul]

private theorem norm_sq_toLp_sum_fourier_digitSet {b m : ℕ} (c : ℕ → ℂ) :
    ‖ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ
        (∑ q ∈ digitSet b m, c q • fourier (-(q : ℤ)))‖ ^ 2 =
      ∑ q ∈ digitSet b m, ‖c q‖ ^ 2 := by
  have horth : Orthonormal ℂ (fun q : ℕ ↦ fourierLp (T := (1 : ℝ)) 2 (-(q : ℤ))) :=
    (orthonormal_fourier (T := (1 : ℝ))).comp (fun q : ℕ ↦ -(q : ℤ))
      (fun _ _ h ↦ by simpa using h)
  have htoLp :
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ
          (∑ q ∈ digitSet b m, c q • fourier (-(q : ℤ))) =
        ∑ q ∈ digitSet b m, c q • fourierLp (T := (1 : ℝ)) 2 (-(q : ℤ)) := by
    simp [map_sum, map_smul, fourierLp]
  rw [htoLp, norm_sq_eq_re_inner (𝕜 := ℂ), horth.inner_sum c c (digitSet b m), map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Complex.conj_mul']
  norm_cast

/-- Circle sampling frame inequality: for every trigonometric polynomial
`P(z) = ∑ q ∈ digitSet b (n - 1), c q • fourier (-q) z`,
`A * ‖P‖_{L^2(𝕋)}^2 ≤ ∫ z, ‖P z‖^2 ∂σ_n ≤ B * ‖P‖_{L^2(𝕋)}^2`. -/
theorem sampling_frame_ineq {b : ℕ} (hb : 2 < b) {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B)
    (c : ℕ → ℂ) :
    let P : C(AddCircle (1 : ℝ), ℂ) := ∑ q ∈ digitSet b (n - 1), c q • fourier (-(q : ℤ))
    A * ‖ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ P‖ ^ 2 ≤
      ∫ z, ‖P z‖ ^ 2 ∂(samplingMeasure (b : ℝ) k n) ∧
    ∫ z, ‖P z‖ ^ 2 ∂(samplingMeasure (b : ℝ) k n) ≤
      B * ‖ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ P‖ ^ 2 := by
  intro P
  have hb1 : 1 < b := by omega
  let f : Lp ℂ 2 (cantorMeasure b) :=
    ∑ q ∈ digitSet b (n - 1), c q • cantorHaarByDigit b hb1 n q
  have hf_norm : ‖f‖ ^ 2 = ∑ q ∈ digitSet b (n - 1), ‖c q‖ ^ 2 := by
    have horth := orthonormal_cantorHaarByDigit hb n
    have hsum_sub :
        f = ∑ q : {q : ℕ // q ∈ digitSet b (n - 1)},
          c q.1 • cantorHaarByDigit b hb1 n q.1 := by
      simp only [f]
      exact (Finset.sum_coe_sort (digitSet b (n - 1))
        (fun q ↦ c q • cantorHaarByDigit b hb1 n q)).symm
    rw [hsum_sub, norm_sq_eq_re_inner (𝕜 := ℂ),
      horth.inner_sum (fun q ↦ c q.1) (fun q ↦ c q.1) Finset.univ, map_sum,
      Finset.sum_coe_sort (digitSet b (n - 1)) (fun q ↦ RCLike.re (conj (c q) * c q))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Complex.conj_mul']
    norm_cast
  have hP_norm :
      ‖ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ P‖ ^ 2 =
        ∑ q ∈ digitSet b (n - 1), ‖c q‖ ^ 2 :=
    norm_sq_toLp_sum_fourier_digitSet c
  have hcont : Continuous (fun z : AddCircle (1 : ℝ) ↦ ‖P z‖ ^ 2) := by fun_prop
  have hint_eq :
      ∫ z, ‖P z‖ ^ 2 ∂(samplingMeasure (b : ℝ) k n) =
        ∑' j : ι, ‖⟪expWaveLp (cantorMeasure b) (k j), f⟫_ℂ‖ ^ 2 := by
    rw [integral_samplingMeasure_eq_tsum hb hn hf _ hcont, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [norm_inner_symm]
    have hcoef := norm_inner_sum_cantorHaarByDigit_sq hb hn c (k j)
    simp only [f] at hcoef ⊢
    rw [hcoef]
    have hP_eval :
        P (cantorPhase (b : ℝ) n (k j)) =
          ∑ q ∈ digitSet b (n - 1), c q * fourier (-(q : ℤ)) (cantorPhase (b : ℝ) n (k j)) := by
      simp [P]
    rw [hP_eval, div_eq_mul_inv, inv_pow]
    ring
  rw [hint_eq, hP_norm, ← hf_norm]
  rw [InnerProductSpace.isHilbertFrame_iff] at hf
  exact ⟨(hf.2.2 f).2.1, (hf.2.2 f).2.2⟩

end HaarCoefficientAndSampling

end Papers.arxiv_2607_08656.CantorFourier

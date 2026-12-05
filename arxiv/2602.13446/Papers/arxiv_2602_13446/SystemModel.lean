module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selma Benouadah, Mojtaba Vaezi, Ruizhan
   Shen, Hamid Jafarkhani, "End-to-End NOMA with Perfect and Quantized CSI Over Rayleigh Fading
   Channels", arXiv:2602.13446 (v1), https://arxiv.org/abs/2602.13446. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Downlink NOMA System Model, Rayleigh Fading, and Scalar CSI Quantization

This module formalizes the downlink two-user power-domain non-orthogonal multiple access (NOMA)
signal model, complex Gaussian / Rayleigh fading channel power distributions, and $M$-level scalar
CSI quantization (uniform and Lloyd--Max optimal quantizers) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_13446.nomaSuperpose`, `nomaSuperpose_normSq_le`,
  `nomaSuperpose_expected_power`: power-domain NOMA superposition coding and power identities.
* `Papers.arxiv_2602_13446.rayleighReceived`, `channelGain`, `channelPower`,
  `hasLaw_channelPower_expMeasure`, `integral_channelPower_eq`,
  `hasLaw_scaled_channelPower_expMeasure`, `integral_scaled_channelPower_eq`: Rayleigh fading
  observation model and exponential channel-power / scaled-SNR laws.
* `Papers.arxiv_2602_13446.ScalarQuantizer`, `uniformQuantizer`, `uniformQuantizer_abs_sub_le`,
  `voronoiQuantizer`, `voronoiQuantizer_sq_sub_le`, `voronoiQuantizer_msqe_le`,
  `centroid_minimizes_cell_msqe`: $M$-level scalar and I/Q CSI quantization, MSQE, uniform
  granular error bound, and Lloyd--Max nearest-neighbor and centroid optimality.

## Source correspondence

* `arXiv:2602.13446v1`, Section II, `\eqref{Eq:noma1}` (`main.tex:103–107`): `nomaSuperpose`,
  `nomaSuperpose_normSq_le`, `nomaSuperpose_expected_power`.
* `arXiv:2602.13446v1`, Section II, `\eqref{Eq:channel}` (`main.tex:109–114`) and Section IV
  (`main.tex:322–324`): `rayleighReceived`, `channelGain`, `channelPower`,
  `hasLaw_channelPower_expMeasure`, `integral_channelPower_eq`,
  `hasLaw_scaled_channelPower_expMeasure`, `integral_scaled_channelPower_eq`.
* `arXiv:2602.13446v1`, Section III-B (`main.tex:175–190`): `ScalarQuantizer`,
  `ScalarQuantizer.eval`, `ScalarQuantizer.evalComplex`, `ScalarQuantizer.msqe`,
  `uniformQuantizer`, `voronoiQuantizer`, `centroid_minimizes_cell_msqe`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13446

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Downlink Power-Domain NOMA Superposition -/

/-- Downlink two-user power-domain NOMA superimposed transmit symbol
`√(α P) x₁ + √((1 - α) P) x₂`, allocating power fraction `α` to User 1 and `1 - α` to User 2. -/
def nomaSuperpose (α P : ℝ) (x₁ x₂ : ℂ) : ℂ :=
  Real.sqrt (α * P) * x₁ + Real.sqrt ((1 - α) * P) * x₂

theorem nomaSuperpose_def (α P : ℝ) :
    nomaSuperpose α P =
      fun (x₁ x₂ : ℂ) ↦ Real.sqrt (α * P) * x₁ + Real.sqrt ((1 - α) * P) * x₂ := by rfl

@[simp] theorem nomaSuperpose_apply (α P : ℝ) (x₁ x₂ : ℂ) :
    nomaSuperpose α P x₁ x₂ = Real.sqrt (α * P) * x₁ + Real.sqrt ((1 - α) * P) * x₂ := by rfl

/-- For unit-bounded constellation symbols `‖x₁‖ ≤ 1` and `‖x₂‖ ≤ 1` with `0 ≤ α ≤ 1` and
`0 ≤ P`, the superimposed NOMA amplitude is at most `√(α P) + √((1 - α) P)` and its squared
magnitude is at most `2 P`. -/
theorem nomaSuperpose_normSq_le {α P : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hP : 0 ≤ P)
    {x₁ x₂ : ℂ} (hx₁ : ‖x₁‖ ≤ 1) (hx₂ : ‖x₂‖ ≤ 1) :
    ‖nomaSuperpose α P x₁ x₂‖ ≤ Real.sqrt (α * P) + Real.sqrt ((1 - α) * P) ∧
      Complex.normSq (nomaSuperpose α P x₁ x₂) ≤ 2 * P := by
  have hnorm : ‖nomaSuperpose α P x₁ x₂‖ ≤ Real.sqrt (α * P) + Real.sqrt ((1 - α) * P) :=
    (norm_add_le _ _).trans <| by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [Real.sqrt_nonneg (α * P), Real.sqrt_nonneg ((1 - α) * P)]
  refine ⟨hnorm, ?_⟩
  have hsq₁ : Real.sqrt (α * P) ^ 2 = α * P := Real.sq_sqrt (mul_nonneg hα₀ hP)
  have hsq₂ : Real.sqrt ((1 - α) * P) ^ 2 = (1 - α) * P :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hα₁) hP)
  rw [← Complex.sq_norm]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [sq_nonneg (Real.sqrt (α * P) - Real.sqrt ((1 - α) * P))]

/-- For uncorrelated zero-mean unit-energy complex symbols `x₁` and `x₂` with `0 ≤ α ≤ 1` and
`0 ≤ P`, the expected transmit power of `nomaSuperpose α P (x₁ ω) (x₂ ω)` equals `P`. -/
theorem nomaSuperpose_expected_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α P : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hP : 0 ≤ P)
    {x₁ x₂ : Ω → ℂ} (hx₁ : MemLp x₁ 2 μ) (hx₂ : MemLp x₂ 2 μ)
    (hmean₁ : ∫ ω, x₁ ω ∂μ = 0) (hmean₂ : ∫ ω, x₂ ω ∂μ = 0)
    (huncorr : ∫ ω, (x₁ ω - ∫ ω', x₁ ω' ∂μ) * star (x₂ ω - ∫ ω', x₂ ω' ∂μ) ∂μ = 0)
    (hpow₁ : ∫ ω, ‖x₁ ω‖ ^ 2 ∂μ = 1) (hpow₂ : ∫ ω, ‖x₂ ω‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖nomaSuperpose α P (x₁ ω) (x₂ ω)‖ ^ 2 ∂μ = P := by
  have hcross : ∫ ω, x₁ ω * star (x₂ ω) ∂μ = 0 := by
    simpa only [hmean₁, hmean₂, sub_zero] using huncorr
  have hint₁ : Integrable (fun ω ↦ ‖x₁ ω‖ ^ 2) μ := hx₁.norm.integrable_sq
  have hint₂ : Integrable (fun ω ↦ ‖x₂ ω‖ ^ 2) μ := hx₂.norm.integrable_sq
  have hint_prod : Integrable (fun ω ↦ x₁ ω * star (x₂ ω)) μ :=
    (hint₁.add hint₂).mono' (hx₁.aestronglyMeasurable.mul hx₂.aestronglyMeasurable.star)
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [norm_mul, norm_star, Pi.add_apply]
        nlinarith [sq_nonneg (‖x₁ ω‖ - ‖x₂ ω‖), norm_nonneg (x₁ ω), norm_nonneg (x₂ ω)])
  have hint_re : Integrable (fun ω ↦ (x₁ ω * star (x₂ ω)).re) μ :=
    Complex.reCLM.integrable_comp hint_prod
  have hre_zero : ∫ ω, (x₁ ω * star (x₂ ω)).re ∂μ = 0 := by
    rw [show (fun ω ↦ (x₁ ω * star (x₂ ω)).re) = fun ω ↦ Complex.reCLM (x₁ ω * star (x₂ ω))
      from rfl, Complex.reCLM.integral_comp_comm hint_prod, hcross]
    rfl
  have hsq₁ : Real.sqrt (α * P) ^ 2 = α * P := Real.sq_sqrt (mul_nonneg hα₀ hP)
  have hsq₂ : Real.sqrt ((1 - α) * P) ^ 2 = (1 - α) * P :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hα₁) hP)
  let c : ℝ := 2 * Real.sqrt (α * P) * Real.sqrt ((1 - α) * P)
  have halg (a b r₁ i₁ r₂ i₂ : ℝ) :
      (a * r₁ + b * r₂) * (a * r₁ + b * r₂) + (a * i₁ + b * i₂) * (a * i₁ + b * i₂) =
        a ^ 2 * (r₁ * r₁ + i₁ * i₁) + b ^ 2 * (r₂ * r₂ + i₂ * i₂) +
          2 * a * b * (r₁ * r₂ - i₁ * -i₂) := by ring
  have hpt : (fun ω ↦ ‖nomaSuperpose α P (x₁ ω) (x₂ ω)‖ ^ 2) =
      fun ω ↦ ((α * P) * ‖x₁ ω‖ ^ 2 + ((1 - α) * P) * ‖x₂ ω‖ ^ 2) +
        c * (x₁ ω * star (x₂ ω)).re := by
    ext ω
    simp only [nomaSuperpose_apply, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im,
      Complex.mul_im, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im, c]
    rw [halg, hsq₁, hsq₂]
  have hint₁₂ : Integrable (fun ω ↦ (α * P) * ‖x₁ ω‖ ^ 2 + ((1 - α) * P) * ‖x₂ ω‖ ^ 2) μ :=
    (hint₁.const_mul _).add (hint₂.const_mul _)
  rw [hpt, integral_add hint₁₂ (hint_re.const_mul _),
    integral_add (hint₁.const_mul _) (hint₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hpow₁, hpow₂, hre_zero]
  ring

/-! ### Rayleigh Fading Channel and Exponential Channel-Power Law -/

/-- Baseband flat-fading noisy channel observation `y = h * x + n`. -/
def rayleighReceived (h x n : ℂ) : ℂ := h * x + n

theorem rayleighReceived_def : rayleighReceived = fun h x n ↦ h * x + n := by rfl

@[simp] theorem rayleighReceived_apply (h x n : ℂ) : rayleighReceived h x n = h * x + n := by rfl

/-- Instantaneous channel magnitude `|h| = ‖h‖` of a complex fading coefficient `h`. -/
def channelGain (h : ℂ) : ℝ := ‖h‖

theorem channelGain_def : channelGain = fun h ↦ ‖h‖ := by rfl

@[simp] theorem channelGain_apply (h : ℂ) : channelGain h = ‖h‖ := by rfl

/-- Instantaneous channel power `|h|² = Complex.normSq h` of a complex fading coefficient `h`. -/
def channelPower (h : ℂ) : ℝ := Complex.normSq h

theorem channelPower_def : channelPower = Complex.normSq := by rfl

@[simp] theorem channelPower_apply (h : ℂ) : channelPower h = Complex.normSq h := by rfl

/-- The instantaneous channel power equals `h.re ^ 2 + h.im ^ 2`. -/
theorem channelPower_eq_re_sq_add_im_sq (h : ℂ) : channelPower h = h.re ^ 2 + h.im ^ 2 := by
  simp only [channelPower_apply, Complex.normSq_apply]; ring

/-- The squared channel magnitude equals the instantaneous channel power. -/
theorem channelGain_sq_eq_channelPower (h : ℂ) : channelGain h ^ 2 = channelPower h := by
  simp [Complex.sq_norm]

private lemma indepFun_iIndepFun_pair {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → β} (hXY : IndepFun X Y P) :
    iIndepFun ![X, Y] P := by
  rw [iIndepFun_iff]
  intro s f' hf'
  have hfin (t : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ s ↔ (0 : Fin 2) ∈ t)
      (h1 : (1 : Fin 2) ∈ s ↔ (1 : Fin 2) ∈ t) : s = t :=
    Finset.ext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · have hs := hfin {0, 1} (by simp [h0]) (by simp [h1]); subst hs
    have hinter : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), f' i) = f' 0 ∩ f' 1 := by
      ext ω; simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨h 0 (Or.inl rfl), h 1 (Or.inr rfl)⟩,
        fun h i hi ↦ hi.elim (· ▸ h.1) (· ▸ h.2)⟩
    rw [hinter, Finset.prod_pair (by decide)]
    exact hXY.meas_inter (hf' 0 (by simp)) (hf' 1 (by simp))
  · have hs := hfin {0} (by simp [h0]) (by simp [h1]); subst hs; simp
  · have hs := hfin {1} (by simp [h0]) (by simp [h1]); subst hs; simp
  · have hs := hfin ∅ (by simp [h0]) (by simp [h1]); subst hs; simp

private lemma hasLaw_const_mul_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r c : ℝ} (hX : HasLaw X (expMeasure r) P) (hc : 0 < c) :
    HasLaw (fun ω ↦ c * X ω) (expMeasure (r / c)) P := by
  have hscale : HasLaw (c * ·) (expMeasure (r / c)) (expMeasure r) := by
    rw [← TauCeti.Probability.expMeasure_map_const_mul hc]
    exact hasLaw_map (measurable_const_mul c).aemeasurable
  exact hscale.fun_comp hX

/-- When `h : Ω → ℂ` has independent real and imaginary components each distributed as
`gaussianReal 0 (σ_h ^ 2)` with `0 < σ_h`, the instantaneous channel power `channelPower (h ω)`
follows `expMeasure ((2 * σ_h ^ 2)⁻¹)`. -/
theorem hasLaw_channelPower_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {σ_h : ℝ} (hσ : 0 < σ_h)
    (hindep : IndepFun (fun ω ↦ (h ω).re) (fun ω ↦ (h ω).im) P)
    (hre : HasLaw (fun ω ↦ (h ω).re) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) P)
    (him : HasLaw (fun ω ↦ (h ω).im) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) P) :
    HasLaw (fun ω ↦ channelPower (h ω)) (expMeasure ((2 * σ_h ^ 2)⁻¹)) P := by
  let v : ℝ≥0 := ⟨σ_h ^ 2, sq_nonneg σ_h⟩
  have _ : IsProbabilityMeasure P :=
    hre.isProbabilityMeasure_iff.mpr (instIsProbabilityMeasureGaussianReal 0 v)
  have hv_eq : gaussianReal (0 / σ_h) (v / .mk (σ_h ^ 2) (sq_nonneg σ_h)) = gaussianReal 0 1 := by
    rw [zero_div]; congr 1; exact NNReal.eq (div_self (pow_ne_zero 2 hσ.ne'))
  let Z : Fin 2 → Ω → ℝ := ![fun ω ↦ (h ω).re / σ_h, fun ω ↦ (h ω).im / σ_h]
  have hiIndep : iIndepFun Z P :=
    indepFun_iIndepFun_pair (hindep.comp (measurable_div_const σ_h) (measurable_div_const σ_h))
  have hZlaw : ∀ i : Fin 2, HasLaw (Z i) (gaussianReal 0 1) P := fun
    | ⟨0, _⟩ => hv_eq ▸ gaussianReal_div_const hre σ_h
    | ⟨1, _⟩ => hv_eq ▸ gaussianReal_div_const him σ_h
  have hsum : HasLaw (fun ω ↦ ∑ i : Fin 2, Z i ω ^ 2) (expMeasure (1 / 2)) P := by
    simpa [Fintype.card_fin, TauCeti.Probability.chiSquaredMeasure_two] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hiIndep hZlaw
  have hscaled := hasLaw_const_mul_expMeasure hsum (sq_pos_of_pos hσ)
  rw [show (1 / 2 : ℝ) / σ_h ^ 2 = (2 * σ_h ^ 2)⁻¹ by field_simp] at hscaled
  refine hscaled.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hσ_ne : σ_h ≠ 0 := hσ.ne'
  simp only [Z, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    channelPower_eq_re_sq_add_im_sq]
  field_simp

/-- Under a Rayleigh fading channel with component variance `σ_h ^ 2` (`0 < σ_h`), the mean
channel power is `2 * σ_h ^ 2`. -/
theorem integral_channelPower_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {σ_h : ℝ} (hσ : 0 < σ_h)
    (hindep : IndepFun (fun ω ↦ (h ω).re) (fun ω ↦ (h ω).im) P)
    (hre : HasLaw (fun ω ↦ (h ω).re) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) P)
    (him : HasLaw (fun ω ↦ (h ω).im) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) P) :
    ∫ ω, channelPower (h ω) ∂P = 2 * σ_h ^ 2 := by
  have hlaw := hasLaw_channelPower_expMeasure hσ hindep hre him
  rw [hlaw.integral_eq, TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr (by positivity)),
    inv_inv]

/-- Scaling the Rayleigh channel power by `0 < a` yields `expMeasure ((2 * a * σ_h ^ 2)⁻¹)`. -/
theorem hasLaw_scaled_channelPower_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {σ_h a : ℝ} (hσ : 0 < σ_h) (ha : 0 < a)
    (hindep : IndepFun (fun ω ↦ (h ω).re) (fun ω ↦ (h ω).im) P)
    (hre : HasLaw (fun ω ↦ (h ω).re) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) P)
    (him : HasLaw (fun ω ↦ (h ω).im) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) P) :
    HasLaw (fun ω ↦ a * channelPower (h ω)) (expMeasure ((2 * a * σ_h ^ 2)⁻¹)) P := by
  have hscaled :=
    hasLaw_const_mul_expMeasure (hasLaw_channelPower_expMeasure hσ hindep hre him) ha
  simpa only [show (2 * σ_h ^ 2)⁻¹ / a = (2 * a * σ_h ^ 2)⁻¹ by field_simp] using hscaled

/-- The expected scaled channel power `𝔼[a |h|²]` equals `2 * a * σ_h ^ 2`. -/
theorem integral_scaled_channelPower_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {σ_h a : ℝ} (hσ : 0 < σ_h) (ha : 0 < a)
    (hindep : IndepFun (fun ω ↦ (h ω).re) (fun ω ↦ (h ω).im) P)
    (hre : HasLaw (fun ω ↦ (h ω).re) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) P)
    (him : HasLaw (fun ω ↦ (h ω).im) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) P) :
    ∫ ω, a * channelPower (h ω) ∂P = 2 * a * σ_h ^ 2 := by
  have hlaw := hasLaw_scaled_channelPower_expMeasure hσ ha hindep hre him
  rw [hlaw.integral_eq, TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr (by positivity)),
    inv_inv]

/-! ### Scalar $M$-Level Quantizer and Lloyd--Max Optimality -/

/-- An `M`-level scalar quantizer (`0 < M`) with `M - 1` strictly increasing interior decision
boundaries and `M` real reconstruction levels, partitioning `ℝ` into `(-∞, b₀], (b₀, b₁], …`. -/
@[ext]
structure ScalarQuantizer (M : ℕ) where
  /-- An `M`-level scalar quantizer has at least one output level. -/
  pos : 0 < M
  /-- The `M - 1` finite interior decision thresholds. -/
  boundary : Fin (M - 1) → ℝ
  /-- The interior decision thresholds are strictly increasing. -/
  strictMono_boundary : StrictMono boundary
  /-- The `M` real reconstruction levels. -/
  level : Fin M → ℝ

namespace ScalarQuantizer

/-- Active quantization cell index in `Fin M` for `x : ℝ`, counting interior thresholds strictly
below `x` so that `x` falls in `(b_{i-1}, b_i]` with `b_0 = -∞` and `b_M = +∞`. -/
def index {M : ℕ} (q : ScalarQuantizer M) (x : ℝ) : Fin M :=
  ⟨(@Finset.filter (Fin (M - 1)) (fun k ↦ q.boundary k < x) (Classical.decPred _) Finset.univ).card,
    lt_of_le_of_lt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
      (Nat.sub_lt q.pos zero_lt_one)⟩

private lemma index_val_eq {M : ℕ} (q : ScalarQuantizer M) (x : ℝ) :
    (q.index x).val = (@Finset.filter (Fin (M - 1)) (fun k ↦ q.boundary k < x)
      (Classical.decPred _) Finset.univ).card := by rfl

/-- Half-open quantization cell `i` of `q`, representing `(b_{i-1}, b_i]` with `b_0 = -∞` and
`b_M = +∞`. -/
def cell {M : ℕ} (q : ScalarQuantizer M) (i : Fin M) : Set ℝ :=
  {x : ℝ | (∀ h : 0 < i.val, q.boundary ⟨i.val - 1, by omega⟩ < x) ∧
    (∀ h : i.val < M - 1, x ≤ q.boundary ⟨i.val, h⟩)}

@[simp] theorem mem_cell_iff {M : ℕ} (q : ScalarQuantizer M) (i : Fin M) (x : ℝ) :
    x ∈ q.cell i ↔ (∀ h : 0 < i.val, q.boundary ⟨i.val - 1, by omega⟩ < x) ∧
      (∀ h : i.val < M - 1, x ≤ q.boundary ⟨i.val, h⟩) := by rfl

private lemma boundary_lt_of_lt_index {M : ℕ} (q : ScalarQuantizer M) (x : ℝ)
    (j : Fin (M - 1)) (hj : j.val < (q.index x).val) : q.boundary j < x := by
  classical
  by_contra! hle
  let emb : Fin j.val → Fin (M - 1) := fun u ↦ ⟨u.val, lt_trans u.isLt j.isLt⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hsub : (@Finset.filter (Fin (M - 1)) (fun k ↦ q.boundary k < x)
      (Classical.decPred _) Finset.univ) ⊆ Finset.univ.image emb := fun k hk ↦ by
    rw [Finset.mem_filter] at hk
    have hkj : k < j := q.strictMono_boundary.lt_iff_lt.mp (lt_of_lt_of_le hk.2 hle)
    exact Finset.mem_image.mpr ⟨⟨k.val, hkj⟩, Finset.mem_univ _, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin,
    ← index_val_eq] at hcard
  omega

private lemma le_boundary_of_index_le {M : ℕ} (q : ScalarQuantizer M) (x : ℝ)
    (j : Fin (M - 1)) (hj : (q.index x).val ≤ j.val) : x ≤ q.boundary j := by
  classical
  by_contra! hlt
  let emb : Fin (j.val + 1) → Fin (M - 1) :=
    fun u ↦ ⟨u.val, lt_of_le_of_lt (Nat.lt_succ_iff.mp u.isLt) j.isLt⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hsub : Finset.univ.image emb ⊆ @Finset.filter (Fin (M - 1)) (fun k ↦ q.boundary k < x)
      (Classical.decPred _) Finset.univ := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨u, -, rfl⟩
    have huj : emb u ≤ j := Fin.le_def.mpr (Nat.lt_succ_iff.mp u.isLt)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_le_of_lt (q.strictMono_boundary.monotone huj) hlt⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin,
    ← index_val_eq] at hcard
  omega

/-- Every real input `x` belongs to its selected quantization cell `q.cell (q.index x)`. -/
theorem mem_cell_index {M : ℕ} (q : ScalarQuantizer M) (x : ℝ) : x ∈ q.cell (q.index x) := by
  rw [mem_cell_iff]
  exact ⟨fun h0 ↦ q.boundary_lt_of_lt_index x ⟨(q.index x).val - 1, by omega⟩
      (Nat.sub_lt h0 zero_lt_one),
    fun hi ↦ q.le_boundary_of_index_le x ⟨(q.index x).val, hi⟩ le_rfl⟩

/-- Distinct quantization cells of `q` are disjoint. -/
theorem pairwise_disjoint_cell {M : ℕ} (q : ScalarQuantizer M) :
    Pairwise fun i j ↦ Disjoint (q.cell i) (q.cell j) := by
  have hlt_disj {i j : Fin M} (hlt : i < j) {x : ℝ} (hxi : x ∈ q.cell i)
      (hxj : x ∈ q.cell j) : False := by
    rw [mem_cell_iff] at hxi hxj
    have hiM : i.val < M - 1 := by omega
    have hj0 : 0 < j.val := by omega
    have hle : (⟨i.val, hiM⟩ : Fin (M - 1)) ≤ ⟨j.val - 1, by omega⟩ :=
      Fin.le_def.mpr (by dsimp; omega)
    linarith [hxi.2 hiM, hxj.1 hj0, q.strictMono_boundary.monotone hle]
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hlt_disj hlt hxi hxj
  · exact hij rfl
  · exact hlt_disj hgt hxj hxi

/-- A point `x` belongs to `q.cell i` if and only if `q.index x = i`. -/
theorem mem_cell_iff_index_eq {M : ℕ} (q : ScalarQuantizer M) (i : Fin M) (x : ℝ) :
    x ∈ q.cell i ↔ q.index x = i := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ q.mem_cell_index x⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_cell q (Ne.symm hne)) hx (q.mem_cell_index x)

/-- Every quantization cell of `q` is Borel measurable. -/
theorem measurableSet_cell {M : ℕ} (q : ScalarQuantizer M) (i : Fin M) :
    MeasurableSet (q.cell i) := by
  have heq : q.cell i = (⋂ h : 0 < i.val, Set.Ioi (q.boundary ⟨i.val - 1, by omega⟩)) ∩
      (⋂ h : i.val < M - 1, Set.Iic (q.boundary ⟨i.val, h⟩)) := by ext x; simp [mem_cell_iff]
  rw [heq]
  exact (MeasurableSet.iInter fun _ ↦ measurableSet_Ioi).inter
    (MeasurableSet.iInter fun _ ↦ measurableSet_Iic)

/-- Scalar quantization mapping `f_Q : ℝ → ℝ` sending `x` to `q.level (q.index x)`. -/
def eval {M : ℕ} (q : ScalarQuantizer M) (x : ℝ) : ℝ := q.level (q.index x)

theorem eval_def {M : ℕ} (q : ScalarQuantizer M) : q.eval = fun x ↦ q.level (q.index x) := by rfl

@[simp] theorem eval_apply {M : ℕ} (q : ScalarQuantizer M) (x : ℝ) :
    q.eval x = q.level (q.index x) := by rfl

/-- On the half-open decision cell `q.cell i`, `q.eval` outputs `q.level i`. -/
theorem eval_eq_level_of_mem_cell {M : ℕ} (q : ScalarQuantizer M) {i : Fin M} {x : ℝ}
    (hx : x ∈ q.cell i) : q.eval x = q.level i := by
  rw [eval_apply, (q.mem_cell_iff_index_eq i x).mp hx]

/-- Every scalar quantizer mapping `q.eval` is Borel measurable. -/
theorem measurable_eval {M : ℕ} (q : ScalarQuantizer M) : Measurable q.eval := by
  have hsum : q.eval = fun x ↦ ∑ i : Fin M, (q.cell i).indicator (fun _ ↦ q.level i) x := by
    ext x; rw [Finset.sum_eq_single (q.index x)]
    · rw [Set.indicator_of_mem (q.mem_cell_index x), eval_apply]
    · exact fun j _ hj ↦
        Set.indicator_of_notMem (fun hm ↦ hj ((q.mem_cell_iff_index_eq j x).mp hm).symm) _
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (q.measurableSet_cell i)

/-- Separate real and imaginary componentwise complex CSI quantizer
`h ↦ ⟨q.eval h.re, q.eval h.im⟩`. -/
def evalComplex {M : ℕ} (q : ScalarQuantizer M) (h : ℂ) : ℂ := ⟨q.eval h.re, q.eval h.im⟩

theorem evalComplex_def {M : ℕ} (q : ScalarQuantizer M) :
    q.evalComplex = fun h ↦ ⟨q.eval h.re, q.eval h.im⟩ := by rfl

@[simp] theorem evalComplex_apply {M : ℕ} (q : ScalarQuantizer M) (h : ℂ) :
    q.evalComplex h = ⟨q.eval h.re, q.eval h.im⟩ := by rfl

/-- Mean squared quantization error `∫ x, (x - q.eval x) ^ 2 ∂μ` of `q` under `μ`. -/
def msqe {M : ℕ} (q : ScalarQuantizer M) (μ : Measure ℝ) : ℝ := ∫ x, (x - q.eval x) ^ 2 ∂μ

theorem msqe_def {M : ℕ} (q : ScalarQuantizer M) :
    q.msqe = fun μ ↦ ∫ x, (x - q.eval x) ^ 2 ∂μ := by rfl

@[simp] theorem msqe_apply {M : ℕ} (q : ScalarQuantizer M) (μ : Measure ℝ) :
    q.msqe μ = ∫ x, (x - q.eval x) ^ 2 ∂μ := by rfl

end ScalarQuantizer

/-! ### Symmetric Uniform Quantizer -/

/-- Symmetric `M`-level uniform scalar quantizer over `[-A, A]` (`0 < M`, `0 < A`) with step size
`Δ = 2 * A / M`, boundaries `-A + (i + 1) * Δ`, and midpoints `-A + (i + 1 / 2) * Δ`. -/
def uniformQuantizer (M : ℕ) (hM : 0 < M) (A : ℝ) (hA : 0 < A) : ScalarQuantizer M where
  pos := hM
  boundary i := -A + ((i.val : ℝ) + 1) * (2 * A / (M : ℝ))
  strictMono_boundary i j hij := by
    have hstep : 0 < 2 * A / (M : ℝ) := by positivity
    have hij' : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hij 1
    nlinarith
  level i := -A + ((i.val : ℝ) + 1 / 2) * (2 * A / (M : ℝ))

@[simp] theorem uniformQuantizer_boundary (M : ℕ) (hM : 0 < M) (A : ℝ) (hA : 0 < A)
    (i : Fin (M - 1)) :
    (uniformQuantizer M hM A hA).boundary i = -A + ((i.val : ℝ) + 1) * (2 * A / (M : ℝ)) := by rfl

@[simp] theorem uniformQuantizer_level (M : ℕ) (hM : 0 < M) (A : ℝ) (hA : 0 < A) (i : Fin M) :
    (uniformQuantizer M hM A hA).level i = -A + ((i.val : ℝ) + 1 / 2) * (2 * A / (M : ℝ)) := by rfl

/-- Within `[-A, A]`, the `M`-level symmetric uniform quantizer has pointwise absolute quantization
error bounded by half a step `A / M`. -/
theorem uniformQuantizer_abs_sub_le (M : ℕ) (hM : 0 < M) (A : ℝ) (hA : 0 < A)
    {x : ℝ} (hx : x ∈ Set.Icc (-A) A) :
    |x - (uniformQuantizer M hM A hA).eval x| ≤ A / (M : ℝ) := by
  let q := uniformQuantizer M hM A hA
  let i := q.index x
  let Δ : ℝ := 2 * A / (M : ℝ)
  have hcell := (q.mem_cell_iff i x).mp (q.mem_cell_index x)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hlow : -A + (i.val : ℝ) * Δ ≤ x := by
    by_cases h0 : 0 < i.val
    · have hb := hcell.1 h0
      simp only [q, uniformQuantizer_boundary] at hb
      rw [Nat.cast_sub h0, Nat.cast_one, sub_add_cancel] at hb
      exact hb.le
    · have hi0 : i.val = 0 := by omega
      simp [hi0, hx.1]
  have hhigh : x ≤ -A + ((i.val : ℝ) + 1) * Δ := by
    by_cases hi : i.val < M - 1
    · exact hcell.2 hi
    · have hi_eq : i.val = M - 1 := by omega
      have hrhs : -A + ((i.val : ℝ) + 1) * Δ = A := by
        rw [hi_eq, Nat.cast_sub hM, Nat.cast_one, sub_add_cancel]; dsimp [Δ]; field_simp; ring
      rw [hrhs]; exact hx.2
  have hhalf : Δ / 2 = A / (M : ℝ) := by dsimp [Δ]; ring
  rw [ScalarQuantizer.eval_apply, uniformQuantizer_level, abs_le]
  change -(A / (M : ℝ)) ≤ x - (-A + ((i.val : ℝ) + 1 / 2) * Δ) ∧
    x - (-A + ((i.val : ℝ) + 1 / 2) * Δ) ≤ A / (M : ℝ)
  constructor <;> linarith

/-! ### Lloyd--Max Optimality Conditions -/

/-- Nearest-neighbor (Voronoi) scalar quantizer associated with strictly increasing reconstruction
levels `c : Fin M → ℝ`, placing each interior boundary at the midpoint of adjacent levels. -/
def voronoiQuantizer (M : ℕ) (hM : 0 < M) (c : Fin M → ℝ) (hc : StrictMono c) :
    ScalarQuantizer M where
  pos := hM
  boundary i :=
    (c (i.castSucc.cast (Nat.sub_add_cancel hM)) + c (i.succ.cast (Nat.sub_add_cancel hM))) / 2
  strictMono_boundary i j hij := by
    have h1 : c (i.castSucc.cast (Nat.sub_add_cancel hM)) <
        c (j.castSucc.cast (Nat.sub_add_cancel hM)) := hc (by simpa using hij)
    have h2 : c (i.succ.cast (Nat.sub_add_cancel hM)) <
        c (j.succ.cast (Nat.sub_add_cancel hM)) := hc (by simpa using Fin.succ_lt_succ_iff.mpr hij)
    linarith
  level := c

@[simp] theorem voronoiQuantizer_boundary (M : ℕ) (hM : 0 < M) (c : Fin M → ℝ) (hc : StrictMono c)
    (i : Fin (M - 1)) :
    (voronoiQuantizer M hM c hc).boundary i =
      (c (i.castSucc.cast (Nat.sub_add_cancel hM)) +
        c (i.succ.cast (Nat.sub_add_cancel hM))) / 2 := by rfl

@[simp] theorem voronoiQuantizer_level (M : ℕ) (hM : 0 < M) (c : Fin M → ℝ) (hc : StrictMono c) :
    (voronoiQuantizer M hM c hc).level = c := by rfl

/-- Lloyd--Max nearest-neighbor optimality: for strictly increasing reconstruction levels `c`, the
midpoint-boundary quantizer `voronoiQuantizer M hM c hc` achieves
`(x - q.eval x) ^ 2 ≤ (x - c j) ^ 2` for every `x : ℝ` and `j : Fin M`. -/
theorem voronoiQuantizer_sq_sub_le (M : ℕ) (hM : 0 < M) (c : Fin M → ℝ) (hc : StrictMono c)
    (x : ℝ) (j : Fin M) :
    (x - (voronoiQuantizer M hM c hc).eval x) ^ 2 ≤ (x - c j) ^ 2 := by
  let q := voronoiQuantizer M hM c hc
  let i := q.index x
  have hcell := (q.mem_cell_iff i x).mp (q.mem_cell_index x)
  rw [ScalarQuantizer.eval_apply, voronoiQuantizer_level]
  change (x - c i) ^ 2 ≤ (x - c j) ^ 2
  have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hi0 : 0 < i.val := by omega
    let k : Fin (M - 1) := ⟨i.val - 1, by omega⟩
    have hbk : q.boundary k < x := hcell.1 hi0
    simp only [q, voronoiQuantizer_boundary] at hbk
    have hk_succ : k.succ.cast hsub = i := by ext; simp [k]; omega
    have hjk : j ≤ k.castSucc.cast hsub := by rw [Fin.le_def]; simp [k]; omega
    nlinarith [hc.monotone hjk, congrArg c hk_succ, hc hji]
  · exact le_rfl
  · have hiM : i.val < M - 1 := by omega
    let k : Fin (M - 1) := ⟨i.val, hiM⟩
    have hbk : x ≤ q.boundary k := hcell.2 hiM
    simp only [q, voronoiQuantizer_boundary] at hbk
    have hk_cast : k.castSucc.cast hsub = i := by ext; simp [k]
    have hkj : k.succ.cast hsub ≤ j := by rw [Fin.le_def]; simp [k]; omega
    nlinarith [hc.monotone hkj, congrArg c hk_cast, hc hij]

/-- Among all `M`-level scalar quantizers sharing strictly increasing levels `c`,
`voronoiQuantizer M hM c hc` minimizes the mean squared quantization error under `μ`. -/
theorem voronoiQuantizer_msqe_le (M : ℕ) (hM : 0 < M) (c : Fin M → ℝ) (hc : StrictMono c)
    (q' : ScalarQuantizer M) (hq' : q'.level = c) (μ : Measure ℝ)
    (hint : Integrable (fun x ↦ (x - q'.eval x) ^ 2) μ) :
    (voronoiQuantizer M hM c hc).msqe μ ≤ q'.msqe μ := by
  let q := voronoiQuantizer M hM c hc
  have hpt : ∀ x : ℝ, (x - q.eval x) ^ 2 ≤ (x - q'.eval x) ^ 2 := fun x ↦ by
    rw [q'.eval_apply, hq']; exact voronoiQuantizer_sq_sub_le M hM c hc x (q'.index x)
  have hmeas : AEStronglyMeasurable (fun x ↦ (x - q.eval x) ^ 2) μ :=
    ((measurable_id.sub q.measurable_eval).pow_const 2).aestronglyMeasurable
  have hint_q : Integrable (fun x ↦ (x - q.eval x) ^ 2) μ :=
    hint.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
  rw [ScalarQuantizer.msqe_apply, ScalarQuantizer.msqe_apply]
  exact integral_mono hint_q hint hpt

/-- Lloyd--Max centroid optimality: on any set `S ⊆ ℝ` with `0 < μ.real S` and
`IntegrableOn (fun x ↦ x ^ 2) S μ`, the conditional centroid `c* = (∫ x in S, x ∂μ) / μ.real S`
satisfies `∫ x in S, (x - c) ^ 2 ∂μ = ∫ x in S, (x - c*) ^ 2 ∂μ + μ.real S * (c* - c) ^ 2` and
therefore minimizes the cell distortion `∫ x in S, (x - c) ^ 2 ∂μ`. -/
theorem centroid_minimizes_cell_msqe {μ : Measure ℝ} {S : Set ℝ}
    (hμS : 0 < μ.real S) (hint : IntegrableOn (fun x : ℝ ↦ x ^ 2) S μ) (c : ℝ) :
    let cStar := (∫ x in S, x ∂μ) / μ.real S
    ∫ x in S, (x - c) ^ 2 ∂μ =
        ∫ x in S, (x - cStar) ^ 2 ∂μ + μ.real S * (cStar - c) ^ 2 ∧
      ∫ x in S, (x - cStar) ^ 2 ∂μ ≤ ∫ x in S, (x - c) ^ 2 ∂μ := by
  intro cStar
  have hS_ne_top : μ S ≠ ∞ := fun htop ↦ by simp [Measure.real, htop] at hμS
  have hint_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) S μ := integrableOn_const hS_ne_top
  have hint_id : IntegrableOn (fun x : ℝ ↦ x) S μ :=
    (hint.add hint_one).mono' measurable_id.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x])
  have hint_sq_sub : ∀ a : ℝ, IntegrableOn (fun x : ℝ ↦ (x - a) ^ 2) S μ := fun a ↦ by
    rw [show (fun x : ℝ ↦ (x - a) ^ 2) = fun x ↦ (x ^ 2 - (2 * a) * x) + a ^ 2 * (1 : ℝ)
      by ext x; ring]
    exact (hint.sub (hint_id.const_mul (2 * a))).add (hint_one.const_mul (a ^ 2))
  have hint_lin : IntegrableOn (fun x : ℝ ↦ 2 * (cStar - c) * (x - cStar)) S μ :=
    (hint_id.sub (integrableOn_const hS_ne_top)).const_mul _
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (cStar - c) ^ 2) S μ := integrableOn_const hS_ne_top
  have hint_lhs : IntegrableOn (fun x : ℝ ↦ (x - cStar) ^ 2 + 2 * (cStar - c) * (x - cStar)) S μ :=
    (hint_sq_sub cStar).add hint_lin
  have hzero : ∫ x in S, (x - cStar) ∂μ = 0 := by
    rw [integral_sub hint_id (integrableOn_const hS_ne_top), setIntegral_const, smul_eq_mul]
    dsimp [cStar]; rw [mul_div_cancel₀ _ hμS.ne', sub_self]
  have hid : ∫ x in S, (x - c) ^ 2 ∂μ =
      ∫ x in S, (x - cStar) ^ 2 ∂μ + μ.real S * (cStar - c) ^ 2 := by
    rw [show (fun x : ℝ ↦ (x - c) ^ 2) =
        fun x ↦ ((x - cStar) ^ 2 + 2 * (cStar - c) * (x - cStar)) + (cStar - c) ^ 2 by ext x; ring,
      integral_add hint_lhs hint_const, integral_add (hint_sq_sub cStar) hint_lin,
      integral_const_mul, hzero, setIntegral_const, smul_eq_mul]
    ring
  exact ⟨hid, by nlinarith [mul_nonneg hμS.le (sq_nonneg (cStar - c))]⟩

end Papers.arxiv_2602_13446

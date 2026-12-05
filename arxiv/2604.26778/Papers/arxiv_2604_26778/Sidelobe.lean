module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijiang Zhao, Yifeng Xiong, "Input
   Distribution Design for Ranging-Oriented OFDM-ISAC Systems Under Frequency-Selective Fading",
   arXiv:2604.26778 (v1), https://arxiv.org/abs/2604.26778. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# OFDM-ISAC Periodic Auto-Correlation Sidelobes, EISL, and Kurtosis Reduction

In an $N$-subcarrier OFDM-ISAC system, the received frequency-domain signal on subcarrier $i$ is
$y_i = h_i x_i + n_i$, or $\mathbf{y} = \mathbf{h} \odot \mathbf{x} + \mathbf{n}$. Ranging
performance is governed by the sidelobe levels of the normalized periodic auto-correlation
sequence (P-ACS) $\mathbf{r}_{\mathbf{x}} = \mathbf{F}^{\mathrm{H}} |\mathbf{x}|^2$, where
$[\mathbf{F}]_{j, k} = N^{-1/2} \omega_N^{j k}$ and $\omega_N = \exp(-2\pi i / N)$.

This module formalizes:
1. **OFDM system model & unitary DFT matrix**: `ofdmSubcarrierOutput`, `hadamardProd`,
   `ofdmChannelOutput`, `dftOmega`, `dftMatrix`, `dftColumn`, uniform entry magnitude
   (`norm_dftMatrix_apply_sq`), character orthogonality, two-sided unitarity
   (`conjTranspose_dftMatrix_mul_self`, `dftMatrix_mul_conjTranspose_self`), column orthogonality
   (`sum_star_dftColumn_eq_zero_of_ne_zero`), and Parseval's identity
   (`sum_norm_conjTranspose_dftMatrix_mulVec_sq`).
2. **Normalized & unnormalized P-ACS and deterministic ISL**: `symbolPowerVec`, `symbolPowerVecC`,
   `pacsVec`, `unnormalizedPacsVec`, `sum_norm_pacsVec_sq`, `norm_pacsVec_zero_sq`, and
   `integratedSidelobeLevel` (`integratedSidelobeLevel_eq_total_sub_zero`,
   `integratedSidelobeLevel_eq_fourth_sub_sq`).
3. **Expected Integrated Sidelobe Level (EISL)**: `eisl`, expectation identities
   (`integral_sum_norm_pacsVec_sq`, `integral_norm_pacsVec_zero_sq`,
   `integral_sum_norm_sq_sq_of_pairwise_indepFun`, `integral_sum_norm_sq_sq_of_iIndepFun`), and
   Proposition 1 (`eisl_eq_of_pairwise_indepFun`, `eisl_eq_of_iIndepFun`,
   `eisl_eq_of_iIndepFun_memLp`).
4. **Kurtosis, individual sidelobes, and uniform power allocation**: `subcarrierPower`,
   `subcarrierFourthMoment`, `subcarrierKurtosis`, variance identity and bound $\kappa \ge 1$
   (`subcarrierFourthMoment_sub_sq_eq_integral_sq`, `one_le_subcarrierKurtosis`), Proposition 4
   (`integral_norm_pacsVec_sq_eq_of_pairwise_indepFun`, `integral_norm_pacsVec_sq_eq`,
   `integral_norm_pacsVec_zero_sq_eq`), `avgKurtosis`, uniform power allocation corollaries
   (`integral_norm_pacsVec_sq_of_uniform_power_ne_zero`,
   `integral_norm_pacsVec_zero_sq_of_uniform_power`, `eisl_of_uniform_power`), and benchmark
   witnesses (`singleSubcarrierFour`, `twoPointAmplitudeSymbol`).

## Main declarations

* `Papers.arxiv_2604_26778.ofdmSubcarrierOutput`, `Papers.arxiv_2604_26778.hadamardProd`,
  `Papers.arxiv_2604_26778.ofdmChannelOutput`: scalar and vector frequency-domain OFDM channel
  model.
* `Papers.arxiv_2604_26778.dftOmega`, `Papers.arxiv_2604_26778.dftMatrix`,
  `Papers.arxiv_2604_26778.dftColumn`: primitive $N$-th root of unity, unitary $N$-point DFT
  matrix $\mathbf{F}$, and columns.
* `Papers.arxiv_2604_26778.conjTranspose_dftMatrix_mul_self`,
  `Papers.arxiv_2604_26778.dftMatrix_mul_conjTranspose_self`,
  `Papers.arxiv_2604_26778.sum_norm_conjTranspose_dftMatrix_mulVec_sq`: unitarity and Parseval
  identity.
* `Papers.arxiv_2604_26778.symbolPowerVec`, `Papers.arxiv_2604_26778.symbolPowerVecC`,
  `Papers.arxiv_2604_26778.pacsVec`, `Papers.arxiv_2604_26778.unnormalizedPacsVec`,
  `Papers.arxiv_2604_26778.integratedSidelobeLevel`: power vector, P-ACS, and deterministic ISL.
* `Papers.arxiv_2604_26778.eisl`, `Papers.arxiv_2604_26778.eisl_eq_of_pairwise_indepFun`,
  `Papers.arxiv_2604_26778.eisl_eq_of_iIndepFun`,
  `Papers.arxiv_2604_26778.eisl_eq_of_iIndepFun_memLp`: EISL and closed-form moment decomposition
  for independent subcarriers.
* `Papers.arxiv_2604_26778.subcarrierPower`, `Papers.arxiv_2604_26778.subcarrierFourthMoment`,
  `Papers.arxiv_2604_26778.subcarrierKurtosis`, `Papers.arxiv_2604_26778.avgKurtosis`,
  `Papers.arxiv_2604_26778.one_le_subcarrierKurtosis`: subcarrier moments, kurtosis, and
  $\kappa \ge 1$.
* `Papers.arxiv_2604_26778.integral_norm_pacsVec_sq_eq`,
  `Papers.arxiv_2604_26778.integral_norm_pacsVec_zero_sq_eq`,
  `Papers.arxiv_2604_26778.integral_norm_pacsVec_sq_of_uniform_power_ne_zero`,
  `Papers.arxiv_2604_26778.eisl_of_uniform_power`: individual P-ACS expectations and uniform
  power allocation formulas.

## Source correspondence

* Section 2 (, eqs. (1)–(5), , , Endnote 1):
  `ofdmSubcarrierOutput`, `hadamardProd`, `ofdmChannelOutput`, `dftOmega`, `dftMatrix`,
  `dftColumn`, `symbolPowerVec`, `symbolPowerVecC`, `pacsVec`, `unnormalizedPacsVec`,
  `integratedSidelobeLevel`, `eisl`, `subcarrierPower`, `subcarrierFourthMoment`,
  `subcarrierKurtosis`.
* Section 3 Proposition 1 & Appendix A:
  `sum_norm_pacsVec_sq`, `norm_pacsVec_zero_sq`, `integratedSidelobeLevel_eq_total_sub_zero`,
  `integratedSidelobeLevel_eq_fourth_sub_sq`, `integral_sum_norm_pacsVec_sq`,
  `integral_norm_pacsVec_zero_sq`, `eisl_eq_integral_total_sub_zero`,
  `integral_sum_norm_sq_sq_of_pairwise_indepFun`, `integral_sum_norm_sq_sq_of_iIndepFun`,
  `eisl_eq_of_pairwise_indepFun`, `eisl_eq_of_iIndepFun`, `eisl_eq_of_iIndepFun_memLp`.
* Section 5.1 Proposition 4, Section 6 & Appendix D:
  `norm_dftMatrix_apply_sq`, `sum_star_dftColumn_eq_zero_of_ne_zero`,
  `subcarrierFourthMoment_sub_sq_eq_integral_sq`, `one_le_subcarrierKurtosis`,
  `integral_norm_pacsVec_sq_eq_of_pairwise_indepFun`, `integral_norm_pacsVec_sq_eq`,
  `integral_norm_pacsVec_sq_eq_memLp`, `integral_norm_pacsVec_zero_sq_eq`, `avgKurtosis`,
  `integral_norm_pacsVec_sq_of_uniform_power_ne_zero`,
  `integral_norm_pacsVec_zero_sq_of_uniform_power`, `eisl_of_uniform_power`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2604_26778

/-! ### Private Algebraic and Complex Norm Helpers -/

section PrivateHelpers

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  rw [mul_comm]
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  rw [mul_comm, star_mul_self_eq_ofReal_norm_sq]

private lemma star_mul_self_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [star_mul_self_eq_ofReal_norm_sq, hz]
  simp

private lemma mul_star_self_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [mul_comm, star_mul_self_eq_one_of_norm_eq_one hz]

private lemma norm_sum_mul_ofReal_sq {N : ℕ} (c : Fin N → ℂ) (a : Fin N → ℝ) :
    ‖∑ j : Fin N, c j * (a j : ℂ)‖ ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, (c j * star (c k)).re * (a j * a k) := by
  have hcast :
      (((‖∑ j : Fin N, c j * (a j : ℂ)‖ : ℝ) : ℂ) ^ 2) =
        ∑ j : Fin N, ∑ k : Fin N, (c j * star (c k)) * ((a j * a k : ℝ) : ℂ) := by
    rw [← mul_star_self_eq_ofReal_norm_sq, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hre := congrArg Complex.re hcast
  have hre_lhs : (((‖∑ j : Fin N, c j * (a j : ℂ)‖ : ℝ) : ℂ) ^ 2).re =
      ‖∑ j : Fin N, c j * (a j : ℂ)‖ ^ 2 := by
    norm_cast
  rw [hre_lhs] at hre
  rw [hre, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Complex.mul_re]

private lemma norm_sum_mul_norm_sq_sq {N : ℕ} (c : Fin N → ℂ) (x : Fin N → ℂ) :
    ‖∑ j : Fin N, c j * (‖x j‖ ^ 2 : ℂ)‖ ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, (c j * star (c k)).re * (‖x j‖ ^ 2 * ‖x k‖ ^ 2) := by
  have hcast :
      (∑ j : Fin N, c j * (‖x j‖ ^ 2 : ℂ)) =
        ∑ j : Fin N, c j * ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    norm_cast
  rw [hcast, norm_sum_mul_ofReal_sq]

private lemma aestronglyMeasurable_norm_sq_of_integrable_pow_four
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℂ}
    (h4 : Integrable (fun ω ↦ ‖Y ω‖ ^ 4) μ) :
    AEStronglyMeasurable (fun ω ↦ ‖Y ω‖ ^ 2) μ := by
  have heq : (fun ω ↦ ‖Y ω‖ ^ 2) = fun ω ↦ Real.sqrt (‖Y ω‖ ^ 4) := by
    ext ω
    have hpow : ‖Y ω‖ ^ 4 = (‖Y ω‖ ^ 2) ^ 2 := by ring
    rw [hpow, Real.sqrt_sq (sq_nonneg ‖Y ω‖)]
  rw [heq]
  exact Real.continuous_sqrt.comp_aestronglyMeasurable h4.aestronglyMeasurable

private lemma integrable_norm_sq_mul_norm_sq_of_integrable_pow_four
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y Z : Ω → ℂ}
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 4) μ) (hZ : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ) :
    Integrable (fun ω ↦ ‖Y ω‖ ^ 2 * ‖Z ω‖ ^ 2) μ := by
  refine (hY.add hZ).mono'
    ((aestronglyMeasurable_norm_sq_of_integrable_pow_four hY).mul
      (aestronglyMeasurable_norm_sq_of_integrable_pow_four hZ))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (sq_nonneg ‖Y ω‖) (sq_nonneg ‖Z ω‖))]
  nlinarith [sq_nonneg (‖Y ω‖ ^ 2 - ‖Z ω‖ ^ 2), sq_nonneg ‖Y ω‖, sq_nonneg ‖Z ω‖]

private lemma integrable_norm_sq_of_integrable_pow_four
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℂ}
    (h4 : Integrable (fun ω ↦ ‖Y ω‖ ^ 4) μ) :
    Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := by
  refine (h4.add (integrable_const (1 : ℝ))).mono'
    (aestronglyMeasurable_norm_sq_of_integrable_pow_four h4)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg ‖Y ω‖)]
  nlinarith [sq_nonneg (‖Y ω‖ ^ 2 - 1), sq_nonneg ‖Y ω‖]

private lemma integral_norm_sq_mul_norm_sq_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y Z : Ω → ℂ}
    (hYZ : IndepFun Y Z μ)
    (hY4 : Integrable (fun ω ↦ ‖Y ω‖ ^ 4) μ)
    (hZ4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ) :
    ∫ ω, ‖Y ω‖ ^ 2 * ‖Z ω‖ ^ 2 ∂μ = (∫ ω, ‖Y ω‖ ^ 2 ∂μ) * (∫ ω, ‖Z ω‖ ^ 2 ∂μ) := by
  have hind : IndepFun (fun ω ↦ ‖Y ω‖ ^ 2) (fun ω ↦ ‖Z ω‖ ^ 2) μ :=
    hYZ.comp (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (ψ := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) (by fun_prop)
  exact hind.integral_fun_mul_eq_mul_integral
    (integrable_norm_sq_of_integrable_pow_four hY4).aestronglyMeasurable
    (integrable_norm_sq_of_integrable_pow_four hZ4).aestronglyMeasurable

private lemma integral_norm_sq_mul_norm_sq_eq_add_ite
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → ℂ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (h4 : ∀ i : Fin N, Integrable (fun ω ↦ ‖X i ω‖ ^ 4) μ) (j k : Fin N) :
    ∫ ω, ‖X j ω‖ ^ 2 * ‖X k ω‖ ^ 2 ∂μ =
      (∫ ω, ‖X j ω‖ ^ 2 ∂μ) * (∫ ω, ‖X k ω‖ ^ 2 ∂μ) +
        if j = k then (∫ ω, ‖X j ω‖ ^ 4 ∂μ) - (∫ ω, ‖X j ω‖ ^ 2 ∂μ) ^ 2 else 0 := by
  split_ifs with hjk
  · subst hjk
    have hpow : (∫ ω, ‖X j ω‖ ^ 2 * ‖X j ω‖ ^ 2 ∂μ) = ∫ ω, ‖X j ω‖ ^ 4 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [hpow]
    ring
  · rw [integral_norm_sq_mul_norm_sq_of_indepFun (hindep hjk) (h4 j) (h4 k), add_zero]

end PrivateHelpers

/-! ### Section 2: Frequency-Domain OFDM System Model & Unitary $N$-Point DFT Matrix -/

section SystemModelAndDFT

/-- Scalar frequency-domain OFDM subcarrier channel output $y_i = h_i x_i + n_i$. -/
def ofdmSubcarrierOutput (h x n : ℂ) : ℂ := h * x + n

/-- Definitional formula for `Papers.arxiv_2604_26778.ofdmSubcarrierOutput`. -/
theorem ofdmSubcarrierOutput_def (h x n : ℂ) : ofdmSubcarrierOutput h x n = h * x + n := by rfl

theorem ofdmSubcarrierOutput_apply (h x n : ℂ) : ofdmSubcarrierOutput h x n = h * x + n := by rfl

/-- Entrywise Hadamard product $(\mathbf{a} \odot \mathbf{b})_i = a_i b_i$ of two $N$-subcarrier
complex vectors. -/
def hadamardProd {N : ℕ} (a b : Fin N → ℂ) : Fin N → ℂ := fun i ↦ a i * b i

/-- Definitional formula for `Papers.arxiv_2604_26778.hadamardProd`. -/
theorem hadamardProd_def {N : ℕ} (a b : Fin N → ℂ) :
    hadamardProd a b = fun i ↦ a i * b i := by rfl

@[simp, grind =]
theorem hadamardProd_apply {N : ℕ} (a b : Fin N → ℂ) (i : Fin N) :
    hadamardProd a b i = a i * b i := by rfl

/-- Vector frequency-domain OFDM channel output $\mathbf{y} = \mathbf{h} \odot \mathbf{x} +
\mathbf{n}$ across $N$ subcarriers. -/
def ofdmChannelOutput {N : ℕ} (h x n : Fin N → ℂ) : Fin N → ℂ := fun i ↦ h i * x i + n i

/-- Definitional formula for `Papers.arxiv_2604_26778.ofdmChannelOutput`. -/
theorem ofdmChannelOutput_def {N : ℕ} (h x n : Fin N → ℂ) :
    ofdmChannelOutput h x n = fun i ↦ h i * x i + n i := by rfl

@[simp, grind =]
theorem ofdmChannelOutput_apply {N : ℕ} (h x n : Fin N → ℂ) (i : Fin N) :
    ofdmChannelOutput h x n i = h i * x i + n i := by rfl

/-- Each entry of `ofdmChannelOutput h x n` evaluates `ofdmSubcarrierOutput` on the corresponding
subcarrier. -/
theorem ofdmChannelOutput_eq_ofdmSubcarrierOutput {N : ℕ} (h x n : Fin N → ℂ) (i : Fin N) :
    ofdmChannelOutput h x n i = ofdmSubcarrierOutput (h i) (x i) (n i) := by rfl

/-- The vector OFDM channel output decomposes as the Hadamard product $\mathbf{h} \odot \mathbf{x}$
plus the additive noise vector $\mathbf{n}$. -/
theorem ofdmChannelOutput_eq_hadamardProd_add {N : ℕ} (h x n : Fin N → ℂ) :
    ofdmChannelOutput h x n = hadamardProd h x + n := by rfl

/-- Subtracting $\mathbf{h} \odot \mathbf{x}$ from the OFDM channel output $\mathbf{y} =
\mathbf{h} \odot \mathbf{x} + \mathbf{n}$ recovers the noise vector $\mathbf{n}$ appearing in the
Gaussian likelihood exponent $-\|\mathbf{y} - \mathbf{h} \odot \mathbf{x}\|_2^2$. -/
@[simp]
theorem ofdmChannelOutput_sub_hadamardProd {N : ℕ} (h x n : Fin N → ℂ) :
    ofdmChannelOutput h x n - hadamardProd h x = n := by
  ext i
  simp [ofdmChannelOutput, hadamardProd]

/-- The primitive $N$-th root of unity $\omega_N = \exp(-2\pi i / N)$. -/
noncomputable def dftOmega (N : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))

/-- Definitional formula for `Papers.arxiv_2604_26778.dftOmega`. -/
theorem dftOmega_def (N : ℕ) :
    dftOmega N = Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) := by rfl

/-- The root of unity $\omega_N = \exp(-2\pi i / N)$ has unit complex norm for every $N \neq 0$. -/
@[simp]
theorem norm_dftOmega (N : ℕ) [NeZero N] : ‖dftOmega N‖ = 1 := by
  rw [dftOmega, Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)).re = 0 := by
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hrewrite :
        -2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) =
          ((-2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [hN]
    rw [hrewrite, Complex.mul_I_re]
    simp
  rw [hre, Real.exp_zero]

/-- Every power of $\omega_N$ has unit complex norm. -/
theorem norm_dftOmega_pow (N m : ℕ) [NeZero N] : ‖dftOmega N ^ m‖ = 1 := by
  rw [norm_pow, norm_dftOmega, one_pow]

/-- Pointwise conjugate-inverse identity $\overline{\omega_N^m}\,\omega_N^m = 1$. -/
theorem star_dftOmega_pow_mul_self (N m : ℕ) [NeZero N] :
    star (dftOmega N ^ m) * dftOmega N ^ m = 1 :=
  star_mul_self_eq_one_of_norm_eq_one (norm_dftOmega_pow N m)

/-- Pointwise conjugate-inverse identity $\omega_N^m\,\overline{\omega_N^m} = 1$. -/
theorem dftOmega_pow_mul_star_self (N m : ℕ) [NeZero N] :
    dftOmega N ^ m * star (dftOmega N ^ m) = 1 :=
  mul_star_self_eq_one_of_norm_eq_one (norm_dftOmega_pow N m)

/-- For $N \neq 0$, $\omega_N^N = 1$. -/
@[simp]
theorem dftOmega_pow_self (N : ℕ) [NeZero N] : dftOmega N ^ N = 1 := by
  rw [dftOmega, ← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp :
      (N : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
        ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hN]
  rw [hexp]
  exact Complex.exp_eq_one_iff.mpr ⟨-1, rfl⟩

private lemma dftOmega_pow_ne_one_of_pos_of_lt {N d : ℕ} [NeZero N] (hd0 : 0 < d) (hdN : d < N) :
    dftOmega N ^ d ≠ 1 := by
  rw [dftOmega, ← Complex.exp_nat_mul]
  intro h1
  rcases Complex.exp_eq_one_iff.mp h1 with ⟨m, hm⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hrel : (-(d : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
    apply mul_right_cancel₀ hpi
    calc
      (-(d : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (d : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) * (N : ℂ) := by
        push_cast
        field_simp [hN]
      _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by rw [hm]
      _ = ((m * (N : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
  have hint : -(d : ℤ) = m * (N : ℤ) := by exact_mod_cast hrel
  have hd_eq : (d : ℤ) = (-m) * (N : ℤ) := by linarith
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd0
  have hd_lt : (d : ℤ) < (N : ℤ) := by exact_mod_cast hdN
  rcases le_or_gt (-m) 0 with hm0 | hm1
  · have hle : (-m) * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm0 (by omega)
    linarith
  · have hm_ge : (1 : ℤ) ≤ -m := by omega
    have hge : (N : ℤ) ≤ (-m) * (N : ℤ) := by
      simpa using mul_le_mul_of_nonneg_right hm_ge (by omega : (0 : ℤ) ≤ (N : ℤ))
    linarith

private lemma star_dftOmega_pow_mul_dftOmega_pow_ne_one_of_ne {N : ℕ} [NeZero N]
    {i k : Fin N} (hik : i ≠ k) :
    star (dftOmega N ^ (i : ℕ)) * dftOmega N ^ (k : ℕ) ≠ 1 := by
  intro h1
  have hpow_eq : dftOmega N ^ (k : ℕ) = dftOmega N ^ (i : ℕ) := by
    calc
      dftOmega N ^ (k : ℕ) =
          (dftOmega N ^ (i : ℕ) * star (dftOmega N ^ (i : ℕ))) * dftOmega N ^ (k : ℕ) := by
        rw [dftOmega_pow_mul_star_self, one_mul]
      _ = dftOmega N ^ (i : ℕ) * (star (dftOmega N ^ (i : ℕ)) * dftOmega N ^ (k : ℕ)) := by
        ring
      _ = dftOmega N ^ (i : ℕ) := by rw [h1, mul_one]
  have hval_ne : (i : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hik
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hk_decomp : (k : ℕ) = (i : ℕ) + ((k : ℕ) - (i : ℕ)) := (Nat.add_sub_of_le hlt.le).symm
    have hne0 : dftOmega N ^ (i : ℕ) ≠ 0 := by
      intro h0
      have hn := norm_dftOmega_pow N (i : ℕ)
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    have hdiff : dftOmega N ^ ((k : ℕ) - (i : ℕ)) = 1 := by
      apply mul_left_cancel₀ hne0
      rw [← pow_add, ← hk_decomp, hpow_eq, mul_one]
    exact dftOmega_pow_ne_one_of_pos_of_lt (Nat.sub_pos_of_lt hlt)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt) hdiff
  · have hi_decomp : (i : ℕ) = (k : ℕ) + ((i : ℕ) - (k : ℕ)) := (Nat.add_sub_of_le hgt.le).symm
    have hne0 : dftOmega N ^ (k : ℕ) ≠ 0 := by
      intro h0
      have hn := norm_dftOmega_pow N (k : ℕ)
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    have hdiff : dftOmega N ^ ((i : ℕ) - (k : ℕ)) = 1 := by
      apply mul_left_cancel₀ hne0
      rw [← pow_add, ← hi_decomp, hpow_eq, mul_one]
    exact dftOmega_pow_ne_one_of_pos_of_lt (Nat.sub_pos_of_lt hgt)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt) hdiff

/-- Geometric-sum orthogonality of discrete Fourier characters:
$$\sum_{j \in \mathrm{Fin}\,N} \overline{\omega_N^{j i}}\,\omega_N^{j k} = N \delta_{i, k}.$$ -/
theorem sum_star_dftOmega_pow_mul_dftOmega_pow {N : ℕ} [NeZero N] (i k : Fin N) :
    ∑ j : Fin N, star (dftOmega N ^ ((j : ℕ) * (i : ℕ))) * dftOmega N ^ ((j : ℕ) * (k : ℕ)) =
      if i = k then (N : ℂ) else 0 := by
  let ζ : ℂ := star (dftOmega N ^ (i : ℕ)) * dftOmega N ^ (k : ℕ)
  have hterm :
      ∀ j : ℕ,
        star (dftOmega N ^ (j * (i : ℕ))) * dftOmega N ^ (j * (k : ℕ)) = ζ ^ j := by
    intro j
    rw [mul_comm j (i : ℕ), pow_mul, star_pow, mul_comm j (k : ℕ), pow_mul, ← mul_pow]
  have hsum :
      (∑ j : Fin N, star (dftOmega N ^ ((j : ℕ) * (i : ℕ))) * dftOmega N ^ ((j : ℕ) * (k : ℕ))) =
        ∑ j ∈ Finset.range N, ζ ^ j := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ star (dftOmega N ^ (j * (i : ℕ))) * dftOmega N ^ (j * (k : ℕ)))]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum]
  split_ifs with hik
  · subst hik
    have hζ1 : ζ = 1 := star_dftOmega_pow_mul_self N (i : ℕ)
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := star_dftOmega_pow_mul_dftOmega_pow_ne_one_of_ne hik
    rw [geom_sum_eq hζ_ne]
    have hζN : ζ ^ N = 1 := by
      rw [← hterm N, pow_mul, pow_mul, dftOmega_pow_self N, one_pow, one_pow, star_one, mul_one]
    rw [hζN, sub_self, zero_div]

/-- The unitary $N$-point discrete Fourier transform (DFT) matrix
$\mathbf{F} \in \mathbb{C}^{N \times N}$ with entries
$[\mathbf{F}]_{j, k} = N^{-1/2} \omega_N^{j k}$. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ (1 / (Real.sqrt N : ℂ)) * (dftOmega N) ^ ((j : ℕ) * (k : ℕ))

/-- Definitional formula for `Papers.arxiv_2604_26778.dftMatrix`. -/
theorem dftMatrix_def (N : ℕ) :
    dftMatrix N =
      Matrix.of fun (j k : Fin N) ↦
        (1 / (Real.sqrt N : ℂ)) * (dftOmega N) ^ ((j : ℕ) * (k : ℕ)) := by rfl

@[simp, grind =]
theorem dftMatrix_apply (N : ℕ) (j k : Fin N) :
    dftMatrix N j k = (1 / (Real.sqrt N : ℂ)) * (dftOmega N) ^ ((j : ℕ) * (k : ℕ)) := by rfl

/-- The $N$-point DFT matrix is symmetric: $[\mathbf{F}]_{j, k} = [\mathbf{F}]_{k, j}$. -/
theorem dftMatrix_symm (N : ℕ) (j k : Fin N) :
    dftMatrix N j k = dftMatrix N k j := by
  simp only [dftMatrix_apply, mul_comm (j : ℕ) (k : ℕ)]

/-- Matrix transpose invariance $\mathbf{F}^{\mathrm{T}} = \mathbf{F}$ of the $N$-point DFT
matrix. -/
@[simp]
theorem transpose_dftMatrix (N : ℕ) : (dftMatrix N).transpose = dftMatrix N := by
  ext j k
  exact dftMatrix_symm N k j

/-- The $i$-th column vector $\mathbf{f}_i \in \mathbb{C}^N$ of the $N$-point DFT matrix
$\mathbf{F}$. -/
noncomputable def dftColumn (N : ℕ) (i : Fin N) : Fin N → ℂ :=
  fun j ↦ dftMatrix N j i

/-- Definitional formula for `Papers.arxiv_2604_26778.dftColumn`. -/
theorem dftColumn_def (N : ℕ) (i : Fin N) :
    dftColumn N i = fun j ↦ dftMatrix N j i := by rfl

@[simp, grind =]
theorem dftColumn_apply (N : ℕ) (i j : Fin N) :
    dftColumn N i j = dftMatrix N j i := by rfl

/-- Every entry of the $N$-point DFT matrix $\mathbf{F}$ has complex norm $1 / \sqrt{N}$. -/
theorem norm_dftMatrix_apply (N : ℕ) (j k : Fin N) :
    ‖dftMatrix N j k‖ = 1 / Real.sqrt N := by
  have : NeZero N := ⟨Nat.ne_of_gt j.pos⟩
  rw [dftMatrix_apply, norm_mul, norm_dftOmega_pow, mul_one, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N)]

/-- Every entry of the $N$-point unitary DFT matrix $\mathbf{F}$ has squared magnitude $1 / N$. -/
theorem norm_dftMatrix_apply_sq {N : ℕ} (j k : Fin N) :
    ‖dftMatrix N j k‖ ^ 2 = 1 / (N : ℝ) := by
  rw [norm_dftMatrix_apply, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Every entry of every column $\mathbf{f}_i$ of $\mathbf{F}$ has squared magnitude $1 / N$. -/
theorem norm_dftColumn_apply_sq {N : ℕ} (i j : Fin N) :
    ‖dftColumn N i j‖ ^ 2 = 1 / (N : ℝ) :=
  norm_dftMatrix_apply_sq j i

/-- The zero-lag (first) column $\mathbf{f}_0$ of $\mathbf{F}$ is the constant vector
$N^{-1/2}\mathbf{1}$. -/
theorem dftColumn_zero {N : ℕ} [NeZero N] (j : Fin N) :
    dftColumn N ⟨0, NeZero.pos N⟩ j = 1 / (Real.sqrt N : ℂ) := by
  simp [dftColumn, dftMatrix]

private lemma star_inv_sqrt_mul_inv_sqrt_mul_natCast {N : ℕ} [NeZero N] :
    star (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) * (N : ℂ) = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsqrt_ne : (Real.sqrt N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hreal : (1 / Real.sqrt N : ℝ) * (1 / Real.sqrt N : ℝ) * (N : ℝ) = 1 := by
    calc
      (1 / Real.sqrt N : ℝ) * (1 / Real.sqrt N : ℝ) * (N : ℝ) =
          (N : ℝ) / (Real.sqrt N ^ 2) := by ring
      _ = (N : ℝ) / (N : ℝ) := by rw [Real.sq_sqrt hN_pos.le]
      _ = 1 := div_self hN_ne
  have hcast :
      star (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) * (N : ℂ) =
        (((1 / Real.sqrt N : ℝ) * (1 / Real.sqrt N : ℝ) * (N : ℝ) : ℝ) : ℂ) := by
    simp
  rw [hcast, hreal, Complex.ofReal_one]

/-- Left unitarity $\mathbf{F}^{\mathrm{H}}\mathbf{F} = \mathbf{I}_N$ of the $N$-point DFT
matrix. -/
@[simp]
theorem conjTranspose_dftMatrix_mul_self {N : ℕ} [NeZero N] :
    (dftMatrix N).conjTranspose * dftMatrix N = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm :
      ∀ j : Fin N,
        (dftMatrix N).conjTranspose i j * dftMatrix N j k =
          (star (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ))) *
            (star (dftOmega N ^ ((j : ℕ) * (i : ℕ))) * dftOmega N ^ ((j : ℕ) * (k : ℕ))) := by
    intro j
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, star_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_star_dftOmega_pow_mul_dftOmega_pow]
  split_ifs with hik
  · exact star_inv_sqrt_mul_inv_sqrt_mul_natCast
  · exact mul_zero _

/-- Right unitarity $\mathbf{F}\mathbf{F}^{\mathrm{H}} = \mathbf{I}_N$ of the $N$-point DFT
matrix. -/
@[simp]
theorem dftMatrix_mul_conjTranspose_self {N : ℕ} [NeZero N] :
    dftMatrix N * (dftMatrix N).conjTranspose = 1 := by
  ext i k
  have hsymm :
      (dftMatrix N * (dftMatrix N).conjTranspose) i k =
        ((dftMatrix N).conjTranspose * dftMatrix N) k i := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dftMatrix_symm N i j, dftMatrix_symm N k j, mul_comm]
  rw [hsymm, conjTranspose_dftMatrix_mul_self, Matrix.one_apply, Matrix.one_apply]
  simp [eq_comm]

/-- Orthonormality of the columns $\mathbf{f}_i$ and $\mathbf{f}_k$ of the $N$-point DFT matrix:
$\mathbf{f}_i^{\mathrm{H}}\mathbf{f}_k = \sum_j \overline{[\mathbf{f}_i]_j}\,[\mathbf{f}_k]_j =
\delta_{i, k}$. -/
theorem sum_star_dftColumn_mul_dftColumn {N : ℕ} [NeZero N] (i k : Fin N) :
    ∑ j : Fin N, star (dftColumn N i j) * dftColumn N k j = if i = k then 1 else 0 := by
  have h := congrFun (congrFun (conjTranspose_dftMatrix_mul_self (N := N)) i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, dftColumn] using h

/-- Every non-zero-lag column $\mathbf{f}_i$ ($i \neq 0$) is orthogonal to the zero-lag column
$\mathbf{f}_0 = N^{-1/2}\mathbf{1}$:
$\sum_j \overline{[\mathbf{f}_i]_j}\,[\mathbf{f}_0]_j = 0$. -/
theorem sum_star_dftColumn_mul_dftColumn_zero_of_ne_zero {N : ℕ} [NeZero N] {i : Fin N}
    (hi : i ≠ ⟨0, NeZero.pos N⟩) :
    ∑ j : Fin N, star (dftColumn N i j) * dftColumn N ⟨0, NeZero.pos N⟩ j = 0 := by
  rw [sum_star_dftColumn_mul_dftColumn]
  split_ifs with h
  · exact False.elim (hi h)
  · rfl

/-- The entries of every non-zero-lag column $\mathbf{f}_i$ ($i \neq 0$) sum to zero under complex
conjugation: $\sum_j \overline{[\mathbf{f}_i]_j} = 0$. -/
theorem sum_star_dftColumn_eq_zero_of_ne_zero {N : ℕ} [NeZero N] {i : Fin N}
    (hi : i ≠ ⟨0, NeZero.pos N⟩) :
    ∑ j : Fin N, star (dftColumn N i j) = 0 := by
  have horth := sum_star_dftColumn_mul_dftColumn_zero_of_ne_zero hi
  simp_rw [dftColumn_zero, ← Finset.sum_mul] at horth
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hfac_ne : (1 / (Real.sqrt N : ℂ)) ≠ 0 :=
    one_div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN_pos).ne')
  exact (mul_eq_zero.mp horth).resolve_right hfac_ne

/-- Parseval's identity for the conjugate-transpose $N$-point DFT matrix $\mathbf{F}^{\mathrm{H}}$:
for every vector $\mathbf{v} \in \mathbb{C}^N$,
$\|\mathbf{F}^{\mathrm{H}}\mathbf{v}\|_2^2 = \sum_i \|[\mathbf{F}^{\mathrm{H}}\mathbf{v}]_i\|^2 =
\sum_i \|v_i\|^2$. -/
theorem sum_norm_conjTranspose_dftMatrix_mulVec_sq {N : ℕ} [NeZero N] (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖((dftMatrix N).conjTranspose.mulVec v) i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← star_mul_self_eq_ofReal_norm_sq]
  have hexpand :
      ∀ i : Fin N,
        star (((dftMatrix N).conjTranspose.mulVec v) i) *
            ((dftMatrix N).conjTranspose.mulVec v) i =
          ∑ j : Fin N, ∑ k : Fin N,
            star (v j) * v k * (dftMatrix N j i * (dftMatrix N).conjTranspose i k) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, star_star]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap :
      (∑ j : Fin N, ∑ i : Fin N, ∑ k : Fin N,
          star (v j) * v k * (dftMatrix N j i * (dftMatrix N).conjTranspose i k)) =
        ∑ j : Fin N, ∑ k : Fin N,
          star (v j) * v k * ((dftMatrix N * (dftMatrix N).conjTranspose) j k) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, Matrix.mul_apply]
  rw [hswap, dftMatrix_mul_conjTranspose_self]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [Matrix.one_apply_ne hkj.symm, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

end SystemModelAndDFT

/-! ### Normalized & Unnormalized P-ACS, Zero-Lag Energy, and Deterministic ISL -/

section DeterministicPACS

/-- Entrywise subcarrier power vector $|\mathbf{x}|^2 = (\|x_0\|^2, \dots, \|x_{N-1}\|^2)$ in
$\mathbb{R}^N$. -/
noncomputable def symbolPowerVec {N : ℕ} (x : Fin N → ℂ) : Fin N → ℝ :=
  fun i ↦ ‖x i‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2604_26778.symbolPowerVec`. -/
theorem symbolPowerVec_def {N : ℕ} (x : Fin N → ℂ) :
    symbolPowerVec x = fun i ↦ ‖x i‖ ^ 2 := by rfl

@[simp, grind =]
theorem symbolPowerVec_apply {N : ℕ} (x : Fin N → ℂ) (i : Fin N) :
    symbolPowerVec x i = ‖x i‖ ^ 2 := by rfl

/-- Complex embedding of the entrywise subcarrier power vector $|\mathbf{x}|^2$ in
$\mathbb{C}^N$. -/
noncomputable def symbolPowerVecC {N : ℕ} (x : Fin N → ℂ) : Fin N → ℂ :=
  fun i ↦ (‖x i‖ ^ 2 : ℂ)

/-- Definitional formula for `Papers.arxiv_2604_26778.symbolPowerVecC`. -/
theorem symbolPowerVecC_def {N : ℕ} (x : Fin N → ℂ) :
    symbolPowerVecC x = fun i ↦ (‖x i‖ ^ 2 : ℂ) := by rfl

@[simp, grind =]
theorem symbolPowerVecC_apply {N : ℕ} (x : Fin N → ℂ) (i : Fin N) :
    symbolPowerVecC x i = (‖x i‖ ^ 2 : ℂ) := by rfl

/-- Squared norm of each entry of `symbolPowerVecC x` equals the fourth power $\|x_i\|^4$. -/
theorem norm_symbolPowerVecC_sq {N : ℕ} (x : Fin N → ℂ) (i : Fin N) :
    ‖symbolPowerVecC x i‖ ^ 2 = ‖x i‖ ^ 4 := by
  rw [symbolPowerVecC_apply, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (x i))]
  ring

/-- Normalized periodic auto-correlation sequence (P-ACS) vector
$\mathbf{r}_{\mathbf{x}} = \mathbf{F}^{\mathrm{H}} |\mathbf{x}|^2 \in \mathbb{C}^N$ of an
$N$-subcarrier symbol vector $\mathbf{x}$. -/
noncomputable def pacsVec {N : ℕ} (x : Fin N → ℂ) : Fin N → ℂ :=
  (dftMatrix N).conjTranspose.mulVec (symbolPowerVecC x)

/-- Definitional formula for `Papers.arxiv_2604_26778.pacsVec`. -/
theorem pacsVec_def {N : ℕ} (x : Fin N → ℂ) :
    pacsVec x = (dftMatrix N).conjTranspose.mulVec (symbolPowerVecC x) := by rfl

@[simp, grind =]
theorem pacsVec_apply {N : ℕ} (x : Fin N → ℂ) (i : Fin N) :
    pacsVec x i = ∑ j : Fin N, star (dftColumn N i j) * (‖x j‖ ^ 2 : ℂ) := by
  simp [pacsVec, Matrix.mulVec, dotProduct, dftColumn]

/-- Unnormalized periodic auto-correlation sequence (P-ACS) vector
$\tilde{\mathbf{r}}_{\mathbf{x}} = \sqrt{N}\,\mathbf{F}^{\mathrm{H}} |\mathbf{x}|^2 =
\sqrt{N}\,\mathbf{r}_{\mathbf{x}}$. -/
noncomputable def unnormalizedPacsVec {N : ℕ} (x : Fin N → ℂ) : Fin N → ℂ :=
  (Real.sqrt N : ℂ) • pacsVec x

/-- Definitional formula for `Papers.arxiv_2604_26778.unnormalizedPacsVec`. -/
theorem unnormalizedPacsVec_def {N : ℕ} (x : Fin N → ℂ) :
    unnormalizedPacsVec x = (Real.sqrt N : ℂ) • pacsVec x := by rfl

/-- The unnormalized P-ACS equals $\sqrt{N}$ times the normalized P-ACS. -/
theorem unnormalizedPacsVec_eq_sqrt_smul {N : ℕ} (x : Fin N → ℂ) :
    unnormalizedPacsVec x = (Real.sqrt N : ℂ) • pacsVec x := by rfl

@[simp, grind =]
theorem unnormalizedPacsVec_apply {N : ℕ} (x : Fin N → ℂ) (i : Fin N) :
    unnormalizedPacsVec x i = (Real.sqrt N : ℂ) * pacsVec x i := by rfl

/-- Squared magnitude scaling $\|[\tilde{\mathbf{r}}_{\mathbf{x}}]_i\|^2 =
N \|[\mathbf{r}_{\mathbf{x}}]_i\|^2$ between the unnormalized and normalized P-ACS. -/
theorem norm_unnormalizedPacsVec_sq {N : ℕ} (x : Fin N → ℂ) (i : Fin N) :
    ‖unnormalizedPacsVec x i‖ ^ 2 = (N : ℝ) * ‖pacsVec x i‖ ^ 2 := by
  rw [unnormalizedPacsVec_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg N), mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Deterministic Parseval fourth-moment identity for the normalized P-ACS:
$$\|\mathbf{r}_{\mathbf{x}}\|_2^2 = \sum_{i \in \mathrm{Fin}\,N} \|[\mathbf{r}_{\mathbf{x}}]_i\|^2 =
\sum_{i \in \mathrm{Fin}\,N} \|x_i\|^4 = \|\mathbf{x}\|_4^4.$$ -/
theorem sum_norm_pacsVec_sq {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    ∑ i : Fin N, ‖pacsVec x i‖ ^ 2 = ∑ i : Fin N, ‖x i‖ ^ 4 := by
  rw [pacsVec_def, sum_norm_conjTranspose_dftMatrix_mulVec_sq]
  exact Finset.sum_congr rfl fun i _ ↦ norm_symbolPowerVecC_sq x i

/-- The zero-lag component $[\mathbf{r}_{\mathbf{x}}]_0$ of the normalized P-ACS equals
$N^{-1/2} \sum_i \|x_i\|^2$. -/
theorem pacsVec_zero {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    pacsVec x ⟨0, NeZero.pos N⟩ = (1 / (Real.sqrt N : ℂ)) * ∑ i : Fin N, (‖x i‖ ^ 2 : ℂ) := by
  rw [pacsVec_apply]
  simp_rw [dftColumn_zero, ← Finset.mul_sum]
  simp

/-- The squared zero-lag magnitude $\|[\mathbf{r}_{\mathbf{x}}]_0\|^2$ equals
$N^{-1} (\sum_i \|x_i\|^2)^2 = N^{-1} \|\mathbf{x}\|_2^4$. -/
theorem norm_pacsVec_zero_sq {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    ‖pacsVec x ⟨0, NeZero.pos N⟩‖ ^ 2 = (1 / (N : ℝ)) * (∑ i : Fin N, ‖x i‖ ^ 2) ^ 2 := by
  have hsum : (∑ i : Fin N, (‖x i‖ ^ 2 : ℂ)) = ((∑ i : Fin N, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [pacsVec_zero, hsum, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg N), Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖x i‖), mul_pow, div_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Deterministic integrated sidelobe level (ISL) of an $N$-subcarrier symbol vector
$\mathbf{x}$:
$$\mathrm{ISL}(\mathbf{x}) = \sum_{i \neq 0} \|[\mathbf{r}_{\mathbf{x}}]_i\|^2.$$ -/
noncomputable def integratedSidelobeLevel {N : ℕ} [NeZero N] (x : Fin N → ℂ) : ℝ :=
  ∑ i ∈ Finset.univ.erase ⟨0, NeZero.pos N⟩, ‖pacsVec x i‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2604_26778.integratedSidelobeLevel`. -/
theorem integratedSidelobeLevel_def {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    integratedSidelobeLevel x =
      ∑ i ∈ Finset.univ.erase ⟨0, NeZero.pos N⟩, ‖pacsVec x i‖ ^ 2 := by rfl

/-- The deterministic integrated sidelobe level is always non-negative. -/
theorem integratedSidelobeLevel_nonneg {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    0 ≤ integratedSidelobeLevel x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖pacsVec x i‖

/-- Decomposition of the integrated sidelobe level into total P-ACS energy minus the zero-lag
mainlobe energy:
$$\sum_{i \neq 0} \|[\mathbf{r}_{\mathbf{x}}]_i\|^2 =
\left(\sum_{i \in \mathrm{Fin}\,N} \|[\mathbf{r}_{\mathbf{x}}]_i\|^2\right) -
\|[\mathbf{r}_{\mathbf{x}}]_0\|^2.$$ -/
theorem integratedSidelobeLevel_eq_total_sub_zero {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    integratedSidelobeLevel x =
      (∑ i : Fin N, ‖pacsVec x i‖ ^ 2) - ‖pacsVec x ⟨0, NeZero.pos N⟩‖ ^ 2 := by
  rw [integratedSidelobeLevel_def]
  have hsum := Finset.sum_erase_add (s := Finset.univ)
    (f := fun i : Fin N ↦ ‖pacsVec x i‖ ^ 2) (Finset.mem_univ ⟨0, NeZero.pos N⟩)
  linarith

/-- Closed-form deterministic integrated sidelobe level in terms of fourth and second norm
moments:
$$\mathrm{ISL}(\mathbf{x}) = \left(\sum_{i \in \mathrm{Fin}\,N} \|x_i\|^4\right) -
\frac{1}{N}\left(\sum_{i \in \mathrm{Fin}\,N} \|x_i\|^2\right)^2.$$ -/
theorem integratedSidelobeLevel_eq_fourth_sub_sq {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    integratedSidelobeLevel x =
      (∑ i : Fin N, ‖x i‖ ^ 4) - (1 / (N : ℝ)) * (∑ i : Fin N, ‖x i‖ ^ 2) ^ 2 := by
  rw [integratedSidelobeLevel_eq_total_sub_zero, sum_norm_pacsVec_sq, norm_pacsVec_zero_sq]

end DeterministicPACS

/-! ### Section 3 & Appendix A: Expected Integrated Sidelobe Level (EISL) -/

section EISL

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expected Integrated Sidelobe Level (EISL) of a random $N$-subcarrier symbol vector
$X \colon \mathrm{Fin}\,N \to \Omega \to \mathbb{C}$ with respect to a measure $\mu$:
$$\mathrm{EISL} = \int_\Omega \sum_{i \neq 0} \|[\mathbf{r}_{\mathbf{X}(\omega)}]_i\|^2\,
\mathrm{d}\mu(\omega).$$ -/
noncomputable def eisl {N : ℕ} [NeZero N] (μ : Measure Ω) (X : Fin N → Ω → ℂ) : ℝ :=
  ∫ ω, integratedSidelobeLevel (fun i ↦ X i ω) ∂μ

/-- Definitional formula for `Papers.arxiv_2604_26778.eisl`. -/
theorem eisl_def {N : ℕ} [NeZero N] (μ : Measure Ω) (X : Fin N → Ω → ℂ) :
    eisl μ X = ∫ ω, integratedSidelobeLevel (fun i ↦ X i ω) ∂μ := by rfl

/-- The expected integrated sidelobe level is always non-negative. -/
theorem eisl_nonneg {N : ℕ} [NeZero N] (μ : Measure Ω) (X : Fin N → Ω → ℂ) :
    0 ≤ eisl μ X :=
  integral_nonneg fun ω ↦ integratedSidelobeLevel_nonneg (fun i ↦ X i ω)

private lemma integrable_norm_pacsVec_sq {N : ℕ} {μ : Measure Ω} {X : Fin N → Ω → ℂ}
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ) (i : Fin N) :
    Integrable (fun ω ↦ ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2) μ := by
  have hexpand :
      (fun ω ↦ ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2) =
        fun ω ↦
          ∑ j : Fin N, ∑ k : Fin N,
            (star (dftColumn N i j) * star (star (dftColumn N i k))).re *
              (‖X j ω‖ ^ 2 * ‖X k ω‖ ^ 2) := by
    ext ω
    rw [pacsVec_apply, norm_sum_mul_norm_sq_sq]
  rw [hexpand]
  refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
  exact (integrable_norm_sq_mul_norm_sq_of_integrable_pow_four (h4 j) (h4 k)).const_mul _

/-- Expectation of the total P-ACS energy equals the expectation of the $\ell_4^4$ symbol norm:
$$\int_\Omega \left(\sum_{i \in \mathrm{Fin}\,N} \|[\mathbf{r}_{\mathbf{X}(\omega)}]_i\|^2\right)
\mathrm{d}\mu(\omega) = \int_\Omega \left(\sum_{i \in \mathrm{Fin}\,N} \|X_i(\omega)\|^4\right)
\mathrm{d}\mu(\omega).$$ -/
theorem integral_sum_norm_pacsVec_sq {N : ℕ} [NeZero N] (μ : Measure Ω) (X : Fin N → Ω → ℂ) :
    (∫ ω, (∑ i : Fin N, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2) ∂μ) =
      ∫ ω, (∑ i : Fin N, ‖X i ω‖ ^ 4) ∂μ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact sum_norm_pacsVec_sq (fun j ↦ X j ω)

/-- Under fourth-moment integrability, the expected total P-ACS energy equals the sum of the
individual subcarrier fourth moments $\sum_i \int_\Omega \|X_i(\omega)\|^4\,\mathrm{d}\mu(\omega)$.
-/
theorem integral_sum_norm_pacsVec_sq_eq_sum {N : ℕ} [NeZero N] {μ : Measure Ω}
    {X : Fin N → Ω → ℂ} (h4 : ∀ i : Fin N, Integrable (fun ω ↦ ‖X i ω‖ ^ 4) μ) :
    (∫ ω, (∑ i : Fin N, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2) ∂μ) =
      ∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 4 ∂μ := by
  rw [integral_sum_norm_pacsVec_sq, integral_finsetSum _ fun i _ ↦ h4 i]

/-- Expectation of the zero-lag P-ACS energy equals $N^{-1}$ times the expected squared
$\ell_2^2$ norm:
$$\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_0\|^2\,\mathrm{d}\mu(\omega) =
\frac{1}{N} \int_\Omega \left(\sum_{i \in \mathrm{Fin}\,N} \|X_i(\omega)\|^2\right)^2
\mathrm{d}\mu(\omega).$$ -/
theorem integral_norm_pacsVec_zero_sq {N : ℕ} [NeZero N] (μ : Measure Ω) (X : Fin N → Ω → ℂ) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) ⟨0, NeZero.pos N⟩‖ ^ 2 ∂μ) =
      (1 / (N : ℝ)) * ∫ ω, (∑ i : Fin N, ‖X i ω‖ ^ 2) ^ 2 ∂μ := by
  have hcongr :
      (fun ω ↦ ‖pacsVec (fun j ↦ X j ω) ⟨0, NeZero.pos N⟩‖ ^ 2) =
        fun ω ↦ (1 / (N : ℝ)) * (∑ i : Fin N, ‖X i ω‖ ^ 2) ^ 2 := by
    ext ω
    exact norm_pacsVec_zero_sq (fun j ↦ X j ω)
  rw [hcongr, integral_const_mul]

/-- Under fourth-moment integrability, the EISL decomposes as the expected total P-ACS energy
minus the expected zero-lag energy:
$$\mathrm{EISL} = \int_\Omega \left(\sum_{i \in \mathrm{Fin}\,N}
\|[\mathbf{r}_{\mathbf{X}(\omega)}]_i\|^2\right) \mathrm{d}\mu(\omega) -
\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_0\|^2\,\mathrm{d}\mu(\omega).$$ -/
theorem eisl_eq_integral_total_sub_zero {N : ℕ} [NeZero N] {μ : Measure Ω} {X : Fin N → Ω → ℂ}
    (h4 : ∀ i : Fin N, Integrable (fun ω ↦ ‖X i ω‖ ^ 4) μ) :
    eisl μ X =
      (∫ ω, (∑ i : Fin N, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2) ∂μ) -
        ∫ ω, ‖pacsVec (fun j ↦ X j ω) ⟨0, NeZero.pos N⟩‖ ^ 2 ∂μ := by
  rw [eisl_def]
  have hsub :
      (fun ω ↦ integratedSidelobeLevel (fun i ↦ X i ω)) =
        fun ω ↦
          (∑ i : Fin N, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2) -
            ‖pacsVec (fun j ↦ X j ω) ⟨0, NeZero.pos N⟩‖ ^ 2 := by
    ext ω
    exact integratedSidelobeLevel_eq_total_sub_zero (fun i ↦ X i ω)
  rw [hsub]
  exact integral_sub (integrable_finsetSum _ fun i _ ↦ integrable_norm_pacsVec_sq h4 i)
    (integrable_norm_pacsVec_sq h4 ⟨0, NeZero.pos N⟩)

/-- For pairwise independent subcarriers with integrable fourth moments, the expected squared
total symbol power $\mathbb{E}[\|\mathbf{X}\|_2^4]$ satisfies
$$\int_\Omega \left(\sum_{i \in \mathrm{Fin}\,N} \|X_i(\omega)\|^2\right)^2 \mathrm{d}\mu(\omega) =
\left(\sum_{i \in \mathrm{Fin}\,N} \int_\Omega \|X_i(\omega)\|^4\,\mathrm{d}\mu(\omega)\right) +
\left(\sum_{i \in \mathrm{Fin}\,N} \int_\Omega \|X_i(\omega)\|^2\,\mathrm{d}\mu(\omega)\right)^2 -
\sum_{i \in \mathrm{Fin}\,N} \left(\int_\Omega \|X_i(\omega)\|^2\,\mathrm{d}\mu(\omega)\right)^2.$$
-/
theorem integral_sum_norm_sq_sq_of_pairwise_indepFun {N : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (h4 : ∀ i : Fin N, Integrable (fun ω ↦ ‖X i ω‖ ^ 4) μ) :
    (∫ ω, (∑ i : Fin N, ‖X i ω‖ ^ 2) ^ 2 ∂μ) =
      (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 4 ∂μ) +
        (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 -
        ∑ i : Fin N, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 := by
  have hexpand :
      (fun ω ↦ (∑ i : Fin N, ‖X i ω‖ ^ 2) ^ 2) =
        fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, ‖X i ω‖ ^ 2 * ‖X j ω‖ ^ 2 := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexpand,
    integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦
        integrable_norm_sq_mul_norm_sq_of_integrable_pow_four (h4 i) (h4 j)]
  have hinner :
      ∀ i : Fin N,
        (∫ ω, (∑ j : Fin N, ‖X i ω‖ ^ 2 * ‖X j ω‖ ^ 2) ∂μ) =
          (∑ j : Fin N, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) * (∫ ω, ‖X j ω‖ ^ 2 ∂μ)) +
            ((∫ ω, ‖X i ω‖ ^ 4 ∂μ) - (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2) := by
    intro i
    rw [integral_finsetSum _ fun j _ ↦
      integrable_norm_sq_mul_norm_sq_of_integrable_pow_four (h4 i) (h4 j)]
    simp_rw [integral_norm_sq_mul_norm_sq_eq_add_ite hindep h4 i]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← sq]
  ring

/-- For mutually independent subcarriers (`iIndepFun X μ`) with integrable fourth moments, the
expected squared total symbol power $\mathbb{E}[\|\mathbf{X}\|_2^4]$ satisfies
$$\int_\Omega \left(\sum_{i \in \mathrm{Fin}\,N} \|X_i(\omega)\|^2\right)^2 \mathrm{d}\mu(\omega) =
\left(\sum_{i \in \mathrm{Fin}\,N} \int_\Omega \|X_i(\omega)\|^4\,\mathrm{d}\mu(\omega)\right) +
\left(\sum_{i \in \mathrm{Fin}\,N} \int_\Omega \|X_i(\omega)\|^2\,\mathrm{d}\mu(\omega)\right)^2 -
\sum_{i \in \mathrm{Fin}\,N} \left(\int_\Omega \|X_i(\omega)\|^2\,\mathrm{d}\mu(\omega)\right)^2.$$
-/
theorem integral_sum_norm_sq_sq_of_iIndepFun {N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → ℂ} (hindep : iIndepFun X μ)
    (h4 : ∀ i : Fin N, Integrable (fun ω ↦ ‖X i ω‖ ^ 4) μ) :
    (∫ ω, (∑ i : Fin N, ‖X i ω‖ ^ 2) ^ 2 ∂μ) =
      (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 4 ∂μ) +
        (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 -
        ∑ i : Fin N, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  exact integral_sum_norm_sq_sq_of_pairwise_indepFun (fun _ _ hij ↦ hindep.indepFun hij) h4

/-- Closed-form Expected Integrated Sidelobe Level (EISL) for pairwise independent subcarriers with
integrable fourth moments:
$$\mathrm{EISL} = \frac{N - 1}{N} \sum_{i \in \mathrm{Fin}\,N} \int_\Omega \|X_i(\omega)\|^4\,
\mathrm{d}\mu(\omega) - \frac{1}{N} \left(\sum_{i \in \mathrm{Fin}\,N} \int_\Omega
\|X_i(\omega)\|^2\,\mathrm{d}\mu(\omega)\right)^2 + \frac{1}{N} \sum_{i \in \mathrm{Fin}\,N}
\left(\int_\Omega \|X_i(\omega)\|^2\,\mathrm{d}\mu(\omega)\right)^2.$$ -/
theorem eisl_eq_of_pairwise_indepFun {N : ℕ} [NeZero N] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (h4 : ∀ i : Fin N, Integrable (fun ω ↦ ‖X i ω‖ ^ 4) μ) :
    eisl μ X =
      (((N : ℝ) - 1) / (N : ℝ)) * (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 4 ∂μ) -
        (1 / (N : ℝ)) * (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 +
        (1 / (N : ℝ)) * ∑ i : Fin N, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [eisl_eq_integral_total_sub_zero h4, integral_sum_norm_pacsVec_sq_eq_sum h4,
    integral_norm_pacsVec_zero_sq, integral_sum_norm_sq_sq_of_pairwise_indepFun hindep h4]
  field_simp [hN]
  ring

/-- Closed-form Expected Integrated Sidelobe Level (EISL) for mutually independent subcarriers
(`iIndepFun X μ`) with integrable fourth moments:
$$\mathrm{EISL} = \frac{N - 1}{N} \sum_{i \in \mathrm{Fin}\,N} \int_\Omega \|X_i(\omega)\|^4\,
\mathrm{d}\mu(\omega) - \frac{1}{N} \left(\sum_{i \in \mathrm{Fin}\,N} \int_\Omega
\|X_i(\omega)\|^2\,\mathrm{d}\mu(\omega)\right)^2 + \frac{1}{N} \sum_{i \in \mathrm{Fin}\,N}
\left(\int_\Omega \|X_i(\omega)\|^2\,\mathrm{d}\mu(\omega)\right)^2.$$ -/
theorem eisl_eq_of_iIndepFun {N : ℕ} [NeZero N] {μ : Measure Ω}
    {X : Fin N → Ω → ℂ} (hindep : iIndepFun X μ)
    (h4 : ∀ i : Fin N, Integrable (fun ω ↦ ‖X i ω‖ ^ 4) μ) :
    eisl μ X =
      (((N : ℝ) - 1) / (N : ℝ)) * (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 4 ∂μ) -
        (1 / (N : ℝ)) * (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 +
        (1 / (N : ℝ)) * ∑ i : Fin N, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  exact eisl_eq_of_pairwise_indepFun (fun _ _ hij ↦ hindep.indepFun hij) h4

end EISL

/-! ### Sections 2, 5.1, 6 & Appendix D: Kurtosis, Individual Sidelobes, and Uniform Power -/

section KurtosisAndIndividualSidelobes

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expected power $p = \mathbb{E}[\|X\|^2] = \int_\Omega \|X(\omega)\|^2\,\mathrm{d}\mu(\omega)$
of a complex random symbol $X$ on a single subcarrier. -/
noncomputable def subcarrierPower (μ : Measure Ω) (X : Ω → ℂ) : ℝ :=
  ∫ ω, ‖X ω‖ ^ 2 ∂μ

/-- Definitional formula for `Papers.arxiv_2604_26778.subcarrierPower`. -/
theorem subcarrierPower_def (μ : Measure Ω) (X : Ω → ℂ) :
    subcarrierPower μ X = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by rfl

/-- The expected power of a subcarrier symbol is non-negative. -/
theorem subcarrierPower_nonneg (μ : Measure Ω) (X : Ω → ℂ) :
    0 ≤ subcarrierPower μ X :=
  integral_nonneg fun ω ↦ sq_nonneg ‖X ω‖

/-- Fourth moment $\mathbb{E}[\|X\|^4] = \int_\Omega \|X(\omega)\|^4\,\mathrm{d}\mu(\omega)$ of a
complex random symbol $X$ on a single subcarrier. -/
noncomputable def subcarrierFourthMoment (μ : Measure Ω) (X : Ω → ℂ) : ℝ :=
  ∫ ω, ‖X ω‖ ^ 4 ∂μ

/-- Definitional formula for `Papers.arxiv_2604_26778.subcarrierFourthMoment`. -/
theorem subcarrierFourthMoment_def (μ : Measure Ω) (X : Ω → ℂ) :
    subcarrierFourthMoment μ X = ∫ ω, ‖X ω‖ ^ 4 ∂μ := by rfl

/-- The fourth moment of a subcarrier symbol is non-negative. -/
theorem subcarrierFourthMoment_nonneg (μ : Measure Ω) (X : Ω → ℂ) :
    0 ≤ subcarrierFourthMoment μ X :=
  integral_nonneg fun ω ↦ by positivity

/-- Kurtosis $\kappa = \mathbb{E}[\|X\|^4] / (\mathbb{E}[\|X\|^2])^2$ of a complex random symbol
$X$ on a single subcarrier. -/
noncomputable def subcarrierKurtosis (μ : Measure Ω) (X : Ω → ℂ) : ℝ :=
  subcarrierFourthMoment μ X / (subcarrierPower μ X) ^ 2

/-- Definitional formula for `Papers.arxiv_2604_26778.subcarrierKurtosis`. -/
theorem subcarrierKurtosis_def (μ : Measure Ω) (X : Ω → ℂ) :
    subcarrierKurtosis μ X = subcarrierFourthMoment μ X / (subcarrierPower μ X) ^ 2 := by rfl

/-- The kurtosis of a subcarrier symbol is non-negative. -/
theorem subcarrierKurtosis_nonneg (μ : Measure Ω) (X : Ω → ℂ) :
    0 ≤ subcarrierKurtosis μ X :=
  div_nonneg (subcarrierFourthMoment_nonneg μ X) (sq_nonneg _)

/-- Algebraic moment-excess identity $(\kappa - 1) p^2 = \mathbb{E}[\|X\|^4] - p^2$ when the
subcarrier power $p = \mathbb{E}[\|X\|^2]$ is non-zero. -/
theorem subcarrierKurtosis_sub_one_mul_sq {μ : Measure Ω} {X : Ω → ℂ}
    (hp : subcarrierPower μ X ≠ 0) :
    (subcarrierKurtosis μ X - 1) * (subcarrierPower μ X) ^ 2 =
      subcarrierFourthMoment μ X - (subcarrierPower μ X) ^ 2 := by
  have hp2 : (subcarrierPower μ X) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  rw [subcarrierKurtosis_def, sub_mul, div_mul_cancel₀ _ hp2, one_mul]

/-- On a probability space, the excess fourth moment $\mathbb{E}[\|X\|^4] - (\mathbb{E}[\|X\|^2])^2$
equals the variance $\mathbb{E}[(\|X\|^2 - \mathbb{E}[\|X\|^2])^2]$ of the instantaneous symbol
power $\|X\|^2$. -/
theorem subcarrierFourthMoment_sub_sq_eq_integral_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} (h4 : Integrable (fun ω ↦ ‖X ω‖ ^ 4) μ) :
    subcarrierFourthMoment μ X - (subcarrierPower μ X) ^ 2 =
      ∫ ω, (‖X ω‖ ^ 2 - subcarrierPower μ X) ^ 2 ∂μ := by
  have h2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    integrable_norm_sq_of_integrable_pow_four h4
  let p : ℝ := subcarrierPower μ X
  have hsub : Integrable (fun ω ↦ ‖X ω‖ ^ 4 - 2 * p * ‖X ω‖ ^ 2) μ :=
    h4.sub (h2.const_mul (2 * p))
  have hexpand :
      (fun ω ↦ (‖X ω‖ ^ 2 - p) ^ 2) =
        fun ω ↦ (‖X ω‖ ^ 4 - 2 * p * ‖X ω‖ ^ 2) + p ^ 2 := by
    ext ω
    ring
  rw [hexpand, integral_add hsub (integrable_const (p ^ 2)),
    integral_sub h4 (h2.const_mul (2 * p)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  dsimp [p, subcarrierFourthMoment, subcarrierPower]
  ring

/-- Cauchy–Schwarz / variance inequality $(\mathbb{E}[\|X\|^2])^2 \le \mathbb{E}[\|X\|^4]$ for a
complex random symbol $X$ with integrable fourth moment on a probability space. -/
theorem sq_subcarrierPower_le_subcarrierFourthMoment {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} (h4 : Integrable (fun ω ↦ ‖X ω‖ ^ 4) μ) :
    (subcarrierPower μ X) ^ 2 ≤ subcarrierFourthMoment μ X := by
  have hvar := subcarrierFourthMoment_sub_sq_eq_integral_sq h4
  have hnonneg : 0 ≤ ∫ ω, (‖X ω‖ ^ 2 - subcarrierPower μ X) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  linarith

/-- On a probability space, every subcarrier symbol with non-zero power and integrable fourth
moment has kurtosis at least $1$ ($\kappa \ge 1$). -/
theorem one_le_subcarrierKurtosis {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} (h4 : Integrable (fun ω ↦ ‖X ω‖ ^ 4) μ) (hp : subcarrierPower μ X ≠ 0) :
    1 ≤ subcarrierKurtosis μ X := by
  rw [subcarrierKurtosis_def, one_le_div (sq_pos_of_ne_zero hp)]
  exact sq_subcarrierPower_le_subcarrierFourthMoment h4

/-- Moment form of the individual P-ACS expectation for pairwise independent subcarriers with
integrable fourth moments:
$$\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_i\|^2\,\mathrm{d}\mu(\omega) =
\left\|\sum_{j \in \mathrm{Fin}\,N} \overline{[\mathbf{f}_i]_j}\,p_j\right\|^2 +
\frac{1}{N} \sum_{j \in \mathrm{Fin}\,N} \left(\mathbb{E}[\|X_j\|^4] - p_j^2\right),$$
where $p_j = \mathbb{E}[\|X_j\|^2]$. -/
theorem integral_norm_pacsVec_sq_eq_moment_of_pairwise_indepFun {N : ℕ} [NeZero N]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ}
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ)
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ) (i : Fin N) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2 ∂μ) =
      ‖∑ j : Fin N, star (dftColumn N i j) * (subcarrierPower μ (X j) : ℂ)‖ ^ 2 +
        (1 / (N : ℝ)) * ∑ j : Fin N,
          (subcarrierFourthMoment μ (X j) - (subcarrierPower μ (X j)) ^ 2) := by
  let c : Fin N → ℂ := fun j ↦ star (dftColumn N i j)
  have hexpand :
      (fun ω ↦ ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2) =
        fun ω ↦ ∑ j : Fin N, ∑ k : Fin N, (c j * star (c k)).re * (‖X j ω‖ ^ 2 * ‖X k ω‖ ^ 2) := by
    ext ω
    rw [pacsVec_apply, norm_sum_mul_norm_sq_sq]
  rw [hexpand,
    integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦
        (integrable_norm_sq_mul_norm_sq_of_integrable_pow_four (h4 j) (h4 k)).const_mul _]
  have hinner :
      ∀ j : Fin N,
        (∫ ω, (∑ k : Fin N, (c j * star (c k)).re * (‖X j ω‖ ^ 2 * ‖X k ω‖ ^ 2)) ∂μ) =
          (∑ k : Fin N,
              (c j * star (c k)).re *
                (subcarrierPower μ (X j) * subcarrierPower μ (X k))) +
            (1 / (N : ℝ)) * (subcarrierFourthMoment μ (X j) - (subcarrierPower μ (X j)) ^ 2) := by
    intro j
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_norm_sq_mul_norm_sq_of_integrable_pow_four (h4 j) (h4 k)).const_mul _]
    have hterm :
        ∀ k : Fin N,
          (∫ ω, (c j * star (c k)).re * (‖X j ω‖ ^ 2 * ‖X k ω‖ ^ 2) ∂μ) =
            (c j * star (c k)).re * (subcarrierPower μ (X j) * subcarrierPower μ (X k)) +
              if j = k then
                (c j * star (c j)).re *
                  (subcarrierFourthMoment μ (X j) - (subcarrierPower μ (X j)) ^ 2)
              else 0 := by
      intro k
      rw [integral_const_mul, integral_norm_sq_mul_norm_sq_eq_add_ite hindep h4 j k]
      dsimp [subcarrierPower, subcarrierFourthMoment]
      split_ifs with hjk
      · subst hjk
        ring
      · ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hdiag : (c j * star (c j)).re = 1 / (N : ℝ) := by
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hmul : c j * star (c j) = (((‖dftColumn N i j‖ : ℝ) : ℂ) ^ 2) := by
        change star (dftColumn N i j) * star (star (dftColumn N i j)) = _
        rw [star_star, star_mul_self_eq_ofReal_norm_sq]
      have hre_diag := congrArg Complex.re hmul
      have hre_rhs : (((‖dftColumn N i j‖ : ℝ) : ℂ) ^ 2).re = ‖dftColumn N i j‖ ^ 2 := by
        norm_cast
      have hNmul : (N : ℝ) * (c j * star (c j)).re = 1 := by
        rw [hre_diag, hre_rhs, norm_dftColumn_apply_sq, mul_one_div_cancel hN]
      exact eq_one_div_of_mul_eq_one_right hNmul
    rw [hdiag]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [norm_sum_mul_ofReal_sq c (fun j ↦ subcarrierPower μ (X j))]

/-- Individual P-ACS expectation in terms of subcarrier powers $p_j = \mathbb{E}[\|X_j\|^2]$ and
kurtoses $\kappa_j = \mathbb{E}[\|X_j\|^4] / p_j^2$ for pairwise independent subcarriers:
$$\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_i\|^2\,\mathrm{d}\mu(\omega) =
\left\|\sum_{j \in \mathrm{Fin}\,N} \overline{[\mathbf{f}_i]_j}\,p_j\right\|^2 +
\frac{1}{N} \sum_{j \in \mathrm{Fin}\,N} (\kappa_j - 1) p_j^2.$$ -/
theorem integral_norm_pacsVec_sq_eq_of_pairwise_indepFun {N : ℕ} [NeZero N]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ}
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ)
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ)
    (hp : ∀ j : Fin N, subcarrierPower μ (X j) ≠ 0) (i : Fin N) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2 ∂μ) =
      ‖∑ j : Fin N, star (dftColumn N i j) * (subcarrierPower μ (X j) : ℂ)‖ ^ 2 +
        (1 / (N : ℝ)) * ∑ j : Fin N,
          (subcarrierKurtosis μ (X j) - 1) * (subcarrierPower μ (X j)) ^ 2 := by
  rw [integral_norm_pacsVec_sq_eq_moment_of_pairwise_indepFun hindep h4 i]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (subcarrierKurtosis_sub_one_mul_sq (hp j)).symm

/-- Individual P-ACS expectation in terms of subcarrier powers $p_j = \mathbb{E}[\|X_j\|^2]$ and
kurtoses $\kappa_j = \mathbb{E}[\|X_j\|^4] / p_j^2$ for mutually independent subcarriers
(`iIndepFun X μ`):
$$\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_i\|^2\,\mathrm{d}\mu(\omega) =
\left\|\sum_{j \in \mathrm{Fin}\,N} \overline{[\mathbf{f}_i]_j}\,p_j\right\|^2 +
\frac{1}{N} \sum_{j \in \mathrm{Fin}\,N} (\kappa_j - 1) p_j^2.$$ -/
theorem integral_norm_pacsVec_sq_eq {N : ℕ} [NeZero N]
    {μ : Measure Ω} {X : Fin N → Ω → ℂ} (hindep : iIndepFun X μ)
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ)
    (hp : ∀ j : Fin N, subcarrierPower μ (X j) ≠ 0) (i : Fin N) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2 ∂μ) =
      ‖∑ j : Fin N, star (dftColumn N i j) * (subcarrierPower μ (X j) : ℂ)‖ ^ 2 +
        (1 / (N : ℝ)) * ∑ j : Fin N,
          (subcarrierKurtosis μ (X j) - 1) * (subcarrierPower μ (X j)) ^ 2 := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  exact integral_norm_pacsVec_sq_eq_of_pairwise_indepFun
    (fun _ _ hjk ↦ hindep.indepFun hjk) h4 hp i

/-- Zero-lag specialization of the P-ACS expectation under total power budget
$\sum_j p_j = P$:
$$\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_0\|^2\,\mathrm{d}\mu(\omega) =
\frac{P^2}{N} + \frac{1}{N} \sum_{j \in \mathrm{Fin}\,N} (\kappa_j - 1) p_j^2.$$ -/
theorem integral_norm_pacsVec_zero_sq_eq {N : ℕ} [NeZero N]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ} {P : ℝ}
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ)
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ)
    (hp : ∀ j : Fin N, subcarrierPower μ (X j) ≠ 0)
    (hP : ∑ j : Fin N, subcarrierPower μ (X j) = P) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) ⟨0, NeZero.pos N⟩‖ ^ 2 ∂μ) =
      P ^ 2 / (N : ℝ) +
        (1 / (N : ℝ)) * ∑ j : Fin N,
          (subcarrierKurtosis μ (X j) - 1) * (subcarrierPower μ (X j)) ^ 2 := by
  rw [integral_norm_pacsVec_sq_eq_of_pairwise_indepFun hindep h4 hp ⟨0, NeZero.pos N⟩]
  congr 1
  simp_rw [dftColumn_zero, ← Finset.mul_sum, ← Complex.ofReal_sum, hP]
  rw [norm_mul, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N), Complex.norm_real, mul_pow,
    div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.norm_eq_abs, sq_abs]
  ring

/-- Average kurtosis $\bar{\kappa} = \frac{1}{N} \sum_{j \in \mathrm{Fin}\,N} \kappa_j$ across $N$
subcarriers. -/
noncomputable def avgKurtosis {N : ℕ} (κ : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, κ j

/-- Definitional formula for `Papers.arxiv_2604_26778.avgKurtosis`. -/
theorem avgKurtosis_def {N : ℕ} (κ : Fin N → ℝ) :
    avgKurtosis κ = (1 / (N : ℝ)) * ∑ j : Fin N, κ j := by rfl

/-- The sum of kurtosis excesses $\sum_j (\kappa_j - 1)$ equals $N (\bar{\kappa} - 1)$. -/
theorem sum_sub_one_eq_mul_avgKurtosis_sub_one {N : ℕ} [NeZero N] (κ : Fin N → ℝ) :
    (∑ j : Fin N, (κ j - 1)) = (N : ℝ) * (avgKurtosis κ - 1) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [avgKurtosis_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [hN]

/-- Under uniform power allocation $p_j = c$ for all $j$, the linear projection
$\mathbf{f}_i^{\mathrm{H}} \mathbf{p} = \sum_j \overline{[\mathbf{f}_i]_j}\,p_j$ vanishes at every
non-zero lag $i \neq 0$. -/
theorem sum_star_dftColumn_mul_const_eq_zero_of_ne_zero {N : ℕ} [NeZero N] {i : Fin N}
    (hi : i ≠ ⟨0, NeZero.pos N⟩) (c : ℂ) :
    ∑ j : Fin N, star (dftColumn N i j) * c = 0 := by
  rw [← Finset.sum_mul, sum_star_dftColumn_eq_zero_of_ne_zero hi, zero_mul]

/-- Under uniform power allocation $p_j = P / N$ across all $N$ subcarriers, every individual
non-zero-lag sidelobe level ($i \neq 0$) depends on the kurtoses exclusively through their sum:
$$\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_i\|^2\,\mathrm{d}\mu(\omega) =
\frac{P^2}{N^3} \sum_{j \in \mathrm{Fin}\,N} (\kappa_j - 1).$$ -/
theorem integral_norm_pacsVec_sq_of_uniform_power_ne_zero_eq_sum {N : ℕ} [NeZero N]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ} {P : ℝ}
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ)
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ)
    (hP : P ≠ 0) (hunif : ∀ j : Fin N, subcarrierPower μ (X j) = P / (N : ℝ))
    {i : Fin N} (hi : i ≠ ⟨0, NeZero.pos N⟩) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2 ∂μ) =
      (P ^ 2 / (N : ℝ) ^ 3) * ∑ j : Fin N, (subcarrierKurtosis μ (X j) - 1) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp : ∀ j : Fin N, subcarrierPower μ (X j) ≠ 0 := by
    intro j
    rw [hunif j]
    exact div_ne_zero hP hN
  rw [integral_norm_pacsVec_sq_eq_of_pairwise_indepFun hindep h4 hp i]
  simp_rw [hunif, sum_star_dftColumn_mul_const_eq_zero_of_ne_zero hi, norm_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add, ← Finset.sum_mul]
  ring

/-- Under uniform power allocation $p_j = P / N$ across all $N$ subcarriers, every individual
non-zero-lag sidelobe level ($i \neq 0$) is identical and determined solely by the average kurtosis
$\bar{\kappa}$:
$$\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_i\|^2\,\mathrm{d}\mu(\omega) =
\frac{P^2}{N^2} (\bar{\kappa} - 1).$$ -/
theorem integral_norm_pacsVec_sq_of_uniform_power_ne_zero {N : ℕ} [NeZero N]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ} {P : ℝ}
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ)
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ)
    (hP : P ≠ 0) (hunif : ∀ j : Fin N, subcarrierPower μ (X j) = P / (N : ℝ))
    {i : Fin N} (hi : i ≠ ⟨0, NeZero.pos N⟩) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2 ∂μ) =
      (P ^ 2 / (N : ℝ) ^ 2) * (avgKurtosis (fun j ↦ subcarrierKurtosis μ (X j)) - 1) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [integral_norm_pacsVec_sq_of_uniform_power_ne_zero_eq_sum hindep h4 hP hunif hi,
    sum_sub_one_eq_mul_avgKurtosis_sub_one]
  field_simp [hN]

/-- Under uniform power allocation $p_j = P / N$, the zero-lag mainlobe expectation satisfies
$$\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_0\|^2\,\mathrm{d}\mu(\omega) =
\frac{P^2}{N} + \frac{P^2}{N^3} \sum_{j \in \mathrm{Fin}\,N} (\kappa_j - 1).$$ -/
theorem integral_norm_pacsVec_zero_sq_of_uniform_power_eq_sum {N : ℕ} [NeZero N]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ} {P : ℝ}
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ)
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ)
    (hP : P ≠ 0) (hunif : ∀ j : Fin N, subcarrierPower μ (X j) = P / (N : ℝ)) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) ⟨0, NeZero.pos N⟩‖ ^ 2 ∂μ) =
      P ^ 2 / (N : ℝ) +
        (P ^ 2 / (N : ℝ) ^ 3) * ∑ j : Fin N, (subcarrierKurtosis μ (X j) - 1) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp : ∀ j : Fin N, subcarrierPower μ (X j) ≠ 0 := by
    intro j
    rw [hunif j]
    exact div_ne_zero hP hN
  have hsumP : ∑ j : Fin N, subcarrierPower μ (X j) = P := by
    simp_rw [hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ P hN]
  rw [integral_norm_pacsVec_zero_sq_eq hindep h4 hp hsumP]
  simp_rw [hunif, ← Finset.sum_mul]
  ring

/-- Under uniform power allocation $p_j = P / N$, the zero-lag mainlobe expectation in terms of
the average kurtosis $\bar{\kappa}$ is
$$\int_\Omega \|[\mathbf{r}_{\mathbf{X}(\omega)}]_0\|^2\,\mathrm{d}\mu(\omega) =
\frac{P^2}{N} + \frac{P^2}{N^2} (\bar{\kappa} - 1).$$ -/
theorem integral_norm_pacsVec_zero_sq_of_uniform_power {N : ℕ} [NeZero N]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ} {P : ℝ}
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ)
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ)
    (hP : P ≠ 0) (hunif : ∀ j : Fin N, subcarrierPower μ (X j) = P / (N : ℝ)) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) ⟨0, NeZero.pos N⟩‖ ^ 2 ∂μ) =
      P ^ 2 / (N : ℝ) +
        (P ^ 2 / (N : ℝ) ^ 2) * (avgKurtosis (fun j ↦ subcarrierKurtosis μ (X j)) - 1) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [integral_norm_pacsVec_zero_sq_of_uniform_power_eq_sum hindep h4 hP hunif,
    sum_sub_one_eq_mul_avgKurtosis_sub_one]
  field_simp [hN]

/-- Under uniform power allocation $p_j = P / N$, the total Expected Integrated Sidelobe Level
(EISL) simplifies to
$$\mathrm{EISL} = \frac{(\bar{\kappa} - 1)(N - 1) P^2}{N^2}.$$ -/
theorem eisl_of_uniform_power {N : ℕ} [NeZero N]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → ℂ} {P : ℝ}
    (hindep : Pairwise fun j k ↦ IndepFun (X j) (X k) μ)
    (h4 : ∀ j : Fin N, Integrable (fun ω ↦ ‖X j ω‖ ^ 4) μ)
    (hP : P ≠ 0) (hunif : ∀ j : Fin N, subcarrierPower μ (X j) = P / (N : ℝ)) :
    eisl μ X =
      (avgKurtosis (fun j ↦ subcarrierKurtosis μ (X j)) - 1) * ((N : ℝ) - 1) * P ^ 2 /
        (N : ℝ) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp : ∀ j : Fin N, subcarrierPower μ (X j) ≠ 0 := by
    intro j
    rw [hunif j]
    exact div_ne_zero hP hN
  have hfourth :
      ∀ j : Fin N,
        (∫ ω, ‖X j ω‖ ^ 4 ∂μ) = subcarrierKurtosis μ (X j) * (P / (N : ℝ)) ^ 2 := by
    intro j
    have hk := subcarrierKurtosis_sub_one_mul_sq (hp j)
    rw [hunif j] at hk
    dsimp [subcarrierFourthMoment] at hk
    linarith
  rw [eisl_eq_of_pairwise_indepFun hindep h4]
  change
    (((N : ℝ) - 1) / (N : ℝ)) * (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 4 ∂μ) -
        (1 / (N : ℝ)) * (∑ i : Fin N, subcarrierPower μ (X i)) ^ 2 +
        (1 / (N : ℝ)) * ∑ i : Fin N, (subcarrierPower μ (X i)) ^ 2 = _
  simp_rw [hfourth, hunif, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum_k :
      (∑ i : Fin N, subcarrierKurtosis μ (X i)) =
        (N : ℝ) * avgKurtosis (fun j ↦ subcarrierKurtosis μ (X j)) := by
    rw [avgKurtosis_def]
    field_simp [hN]
  rw [hsum_k]
  field_simp [hN]
  ring

end KurtosisAndIndividualSidelobes

/-! ### Constant-Modulus vs. Non-Uniform Power Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Any deterministic constant-modulus symbol vector ($\|x_j\| = c$ for all $j$) has zero P-ACS
sidelobes at every non-zero lag $i \neq 0$. -/
theorem pacsVec_eq_zero_of_norm_eq_const {N : ℕ} [NeZero N] {x : Fin N → ℂ} {c : ℝ}
    (hx : ∀ j : Fin N, ‖x j‖ = c) {i : Fin N} (hi : i ≠ ⟨0, NeZero.pos N⟩) :
    pacsVec x i = 0 := by
  rw [pacsVec_apply]
  simp_rw [hx, sum_star_dftColumn_mul_const_eq_zero_of_ne_zero hi]

/-- Any deterministic constant-modulus symbol vector ($\|x_j\| = c$ for all $j$) achieves zero
integrated sidelobe level $\mathrm{ISL}(\mathbf{x}) = 0$. -/
theorem integratedSidelobeLevel_eq_zero_of_norm_eq_const {N : ℕ} [NeZero N] {x : Fin N → ℂ}
    {c : ℝ} (hx : ∀ j : Fin N, ‖x j‖ = c) :
    integratedSidelobeLevel x = 0 := by
  rw [integratedSidelobeLevel_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 : i ≠ ⟨0, NeZero.pos N⟩ := (Finset.mem_erase.mp hi).1
  rw [pacsVec_eq_zero_of_norm_eq_const hx hi0, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- A constant-modulus random subcarrier symbol ($\|X(\omega)\| = c > 0$ everywhere) on a
probability space achieves the minimum possible kurtosis $\kappa = 1$. -/
theorem subcarrierKurtosis_eq_one_of_norm_eq_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℂ} {c : ℝ} (hc : c ≠ 0)
    (hX : ∀ ω, ‖X ω‖ = c) :
    subcarrierKurtosis μ X = 1 := by
  have hp : subcarrierPower μ X = c ^ 2 := by
    simp [subcarrierPower, hX]
  have h4 : subcarrierFourthMoment μ X = c ^ 4 := by
    simp [subcarrierFourthMoment, hX]
  rw [subcarrierKurtosis_def, h4, hp]
  have hc4 : c ^ 4 / (c ^ 2) ^ 2 = 1 := by
    have hc2 : (c ^ 2) ^ 2 ≠ 0 := by positivity
    have hpow : c ^ 4 = (c ^ 2) ^ 2 := by ring
    rw [hpow, div_self hc2]
  exact hc4

/-- Any random symbol vector with constant modulus $\|X_i(\omega)\| = c$ across all subcarriers
achieves $\mathrm{EISL} = 0$. -/
theorem eisl_eq_zero_of_norm_eq_const {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (μ : Measure Ω) (X : Fin N → Ω → ℂ) {c : ℝ} (hX : ∀ i ω, ‖X i ω‖ = c) :
    eisl μ X = 0 := by
  rw [eisl_def]
  have hzero : (fun ω ↦ integratedSidelobeLevel (fun i ↦ X i ω)) = fun _ ↦ 0 := by
    ext ω
    exact integratedSidelobeLevel_eq_zero_of_norm_eq_const (fun i ↦ hX i ω)
  rw [hzero, integral_zero]

/-- Concrete 4-subcarrier single-tone benchmark vector $\mathbf{x} = (1, 0, 0, 0) \in \mathbb{C}^4$
concentrating all power on subcarrier $0$. -/
def singleSubcarrierFour : Fin 4 → ℂ :=
  fun i ↦ if i = (0 : Fin 4) then 1 else 0

/-- Definitional formula for `singleSubcarrierFour`. -/
theorem singleSubcarrierFour_def :
    singleSubcarrierFour = fun i : Fin 4 ↦ if i = (0 : Fin 4) then (1 : ℂ) else 0 := by rfl

@[simp, grind =]
theorem singleSubcarrierFour_apply (i : Fin 4) :
    singleSubcarrierFour i = if i = (0 : Fin 4) then 1 else 0 := by rfl

/-- The 4-subcarrier single-tone vector $\mathbf{x} = (1, 0, 0, 0)$ has strictly positive
integrated sidelobe level $\mathrm{ISL}(\mathbf{x}) = 3 / 4$, contrasting with the zero ISL of
constant-modulus 4-subcarrier symbols. -/
theorem integratedSidelobeLevel_singleSubcarrierFour :
    integratedSidelobeLevel singleSubcarrierFour = 3 / 4 := by
  rw [integratedSidelobeLevel_eq_fourth_sub_sq]
  have h4 : (∑ i : Fin 4, ‖singleSubcarrierFour i‖ ^ 4) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [singleSubcarrierFour]
    · intro i _ hi0; simp [singleSubcarrierFour, hi0]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  have h2 : (∑ i : Fin 4, ‖singleSubcarrierFour i‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [singleSubcarrierFour]
    · intro i _ hi0; simp [singleSubcarrierFour, hi0]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  rw [h4, h2]
  norm_num

/-- `MemLp` $4$-moment version of Proposition 1 (`eisl_eq_of_iIndepFun`) for mutually independent
subcarriers $X_i \in L^4(\mu)$. -/
theorem eisl_eq_of_iIndepFun_memLp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {μ : Measure Ω} {X : Fin N → Ω → ℂ} (hindep : iIndepFun X μ)
    (h4 : ∀ i : Fin N, MemLp (X i) 4 μ) :
    eisl μ X =
      (((N : ℝ) - 1) / (N : ℝ)) * (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 4 ∂μ) -
        (1 / (N : ℝ)) * (∑ i : Fin N, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 +
        (1 / (N : ℝ)) * ∑ i : Fin N, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 :=
  eisl_eq_of_iIndepFun hindep fun i ↦ (h4 i).integrable_norm_pow (by decide)

/-- `MemLp` $4$-moment version of Proposition 4 (`integral_norm_pacsVec_sq_eq`) for mutually
independent subcarriers $X_j \in L^4(\mu)$. -/
theorem integral_norm_pacsVec_sq_eq_memLp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {μ : Measure Ω} {X : Fin N → Ω → ℂ} (hindep : iIndepFun X μ)
    (h4 : ∀ j : Fin N, MemLp (X j) 4 μ)
    (hp : ∀ j : Fin N, subcarrierPower μ (X j) ≠ 0) (i : Fin N) :
    (∫ ω, ‖pacsVec (fun j ↦ X j ω) i‖ ^ 2 ∂μ) =
      ‖∑ j : Fin N, star (dftColumn N i j) * (subcarrierPower μ (X j) : ℂ)‖ ^ 2 +
        (1 / (N : ℝ)) * ∑ j : Fin N,
          (subcarrierKurtosis μ (X j) - 1) * (subcarrierPower μ (X j)) ^ 2 :=
  integral_norm_pacsVec_sq_eq hindep (fun j ↦ (h4 j).integrable_norm_pow (by decide)) hp i

/-- Binary two-point amplitude symbol on `Bool`: norm $1$ on `false` and norm $\sqrt{3}$ on
`true`, with average power $p = 2$ and kurtosis $\kappa = 5 / 4 > 1$ under the uniform Bernoulli
measure. -/
noncomputable def twoPointAmplitudeSymbol : Bool → ℂ :=
  fun b ↦ if b then (Real.sqrt 3 : ℂ) else 1

/-- Definitional formula for `twoPointAmplitudeSymbol`. -/
theorem twoPointAmplitudeSymbol_def :
    twoPointAmplitudeSymbol = fun b : Bool ↦ if b then (Real.sqrt 3 : ℂ) else 1 := by rfl

@[simp, grind =]
theorem twoPointAmplitudeSymbol_apply (b : Bool) :
    twoPointAmplitudeSymbol b = if b then (Real.sqrt 3 : ℂ) else 1 := by rfl

/-- Under the uniform Bernoulli measure on `Bool`, `twoPointAmplitudeSymbol` has expected power
$p = 2$, fourth moment $5$, and kurtosis $\kappa = 5 / 4 > 1$ (versus $\kappa = 1$ for PSK). -/
theorem subcarrierKurtosis_twoPointAmplitudeSymbol :
    subcarrierKurtosis
        ((1 / 2 : ENNReal) • (Measure.dirac false + Measure.dirac true))
        twoPointAmplitudeSymbol = 5 / 4 := by
  let μB : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac false + Measure.dirac true)
  have hnorm_false : ‖twoPointAmplitudeSymbol false‖ = 1 := by simp
  have hnorm_true : ‖twoPointAmplitudeSymbol true‖ = Real.sqrt 3 := by
    simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have hint_fn : ∀ f : Bool → ℝ, ∫ b, f b ∂μB = (1 / 2 : ℝ) * (f false + f true) := by
    intro f
    have hf : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
    have ht : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
    dsimp [μB]
    rw [integral_smul_measure, integral_add_measure hf ht, integral_dirac, integral_dirac]
    simp
  have hp : subcarrierPower μB twoPointAmplitudeSymbol = 2 := by
    rw [subcarrierPower_def, hint_fn, hnorm_false, hnorm_true, one_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h4 : subcarrierFourthMoment μB twoPointAmplitudeSymbol = 5 := by
    rw [subcarrierFourthMoment_def, hint_fn, hnorm_false, hnorm_true, one_pow]
    have hsq3 : Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
    rw [hsq3, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [subcarrierKurtosis_def, h4, hp]
  norm_num

end BenchmarkWitnesses

end Papers.arxiv_2604_26778

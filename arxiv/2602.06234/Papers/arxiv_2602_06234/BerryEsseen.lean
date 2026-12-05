module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Vershynin, "Two friendly proofs of
   the Berry-Esseen theorem", arXiv:2602.06234 (v2), https://arxiv.org/abs/2602.06234. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2602_06234.CharacteristicFunctions
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Berry-Esseen Theorem and Uniform CLT Rate

This module formalizes Part I, Section 5 ("Proof of Theorem `thm: berry-esseen`") and the
introductory main theorems of Roman Vershynin's preprint `arXiv:2602.06234v2` (*Two Friendly
Proofs of the Berry--Esseen Theorem*), combining Esseen's smoothing inequality (`Smoothing.lean`)
and characteristic-function approximation (`CharacteristicFunctions.lean`).

## Main declarations

* `Papers.«arxiv-2602.06234».gaussianTailIntegral`,
  `Papers.«arxiv-2602.06234».gaussianTailIntegral_def`, and
  `Papers.«arxiv-2602.06234».gaussianTailIntegral_eq`: the second-moment Gaussian integral
  `∫ t, t^2 * exp (-t^2 / 4) dt = 4 * √π`.
* `Papers.«arxiv-2602.06234».berryEsseenConst` and
  `Papers.«arxiv-2602.06234».berryEsseenConst_def`: explicit positive absolute constant
  `2 * chfSumErrorConst * gaussianTailIntegral +
    esseenSmoothingConst * (√(2 * π))⁻¹ / chfSumRadiusConst`.
* `Papers.«arxiv-2602.06234».berryEsseen_explicit` and
  `Papers.«arxiv-2602.06234».berryEsseen`: Berry-Esseen theorem (`thm: berry-esseen`) for
  independent zero-mean random variables whose sum has unit variance, in both explicit-constant
  and existential absolute-constant forms.
* `Papers.«arxiv-2602.06234».berryEsseen_cdf`: cumulative-distribution-function reformulation
  against `cdf (gaussianReal 0 1)`.
* `Papers.«arxiv-2602.06234».berryEsseen_clt_rate`,
  `Papers.«arxiv-2602.06234».berryEsseen_clt_isBigO`,
  `Papers.«arxiv-2602.06234».berryEsseen_clt_tendsto`, and
  `Papers.«arxiv-2602.06234».berryEsseen_clt_tendstoInDistribution`: non-asymptotic `O(n^(-1/2))`
  rate (`\eqref{eq: introduction BET}`), `Asymptotics.IsBigO` bound, uniform Kolmogorov
  convergence, and classical convergence in distribution (`TendstoInDistribution`) to `G ~ N(0, 1)`.
* `Papers.«arxiv-2602.06234».berryEsseen_rademacher_witness`,
  `Papers.«arxiv-2602.06234».berryEsseen_clt_rademacher_witness`, and
  `Papers.«arxiv-2602.06234».berryEsseen_clt_tendstoInDistribution_rademacher_witness`: concrete
  non-vacuity witnesses for i.i.d. Rademacher variables on the infinite product space.

## Source correspondence

Corresponds to the introduction (`thm: berry-esseen`, `\eqref{eq: introduction BET}`) and
Part I, Section 5 of `berry-esseen.tex`:
* `\label{thm: berry-esseen}`: `berryEsseen_explicit`, `berryEsseen`, `berryEsseen_cdf`.
* `\label{eq: introduction BET}`: `berryEsseen_clt_rate`, `berryEsseen_clt_isBigO`,
  `berryEsseen_clt_tendsto`, `berryEsseen_clt_tendstoInDistribution`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_06234

/-! ### 1. Gaussian Tail Integral and Explicit Berry-Esseen Constant -/

/-- The convergent Gaussian moment integral `∫ t, t^2 * exp (-t^2 / 4) dt`. -/
def gaussianTailIntegral : ℝ :=
  ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2 / 4))

/-- Unfolding lemma for `gaussianTailIntegral`. -/
theorem gaussianTailIntegral_def :
    gaussianTailIntegral = ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2 / 4)) := by
  rw [gaussianTailIntegral]

private lemma integrable_sq_mul_exp_neg_div_four :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2 / 4))) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)
    (s := (2 : ℝ)) (by norm_num)
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  simp [mul_comm, div_eq_mul_inv]

/-- Exact evaluation `∫ t, t^2 * exp (-t^2 / 4) dt = 4 * √π` via the second moment of `N(0, 2)`. -/
theorem gaussianTailIntegral_eq : gaussianTailIntegral = 4 * √Real.pi := by
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 2] = 2 := by
    simp [variance_fun_id_gaussianReal]
  have hint0 : ∫ x : ℝ, x ∂gaussianReal 0 2 = 0 := integral_id_gaussianReal
  have hvar_eq : Var[fun x : ℝ ↦ x; gaussianReal 0 2] =
      ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 2 :=
    variance_of_integral_eq_zero aemeasurable_id hint0
  have hsmul : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 2 =
      ∫ x : ℝ, gaussianPDFReal 0 2 x * x ^ 2 := by
    simpa [smul_eq_mul] using
      integral_gaussianReal_eq_integral_smul (μ := 0) (v := 2) (f := fun x : ℝ ↦ x ^ 2)
        (by norm_num)
  have hpdf : (fun x : ℝ ↦ gaussianPDFReal 0 2 x * x ^ 2) =
      fun x : ℝ ↦ (2 * √Real.pi)⁻¹ * (x ^ 2 * Real.exp (-(x ^ 2 / 4))) := by
    ext x
    rw [gaussianPDFReal_def]
    dsimp only
    have hsqrt : √(2 * Real.pi * ((2 : ℝ≥0) : ℝ)) = 2 * √Real.pi := by
      have h4 : (2 * Real.pi * ((2 : ℝ≥0) : ℝ)) = 2 ^ 2 * Real.pi := by norm_num; ring
      rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    have hexp : -(x - 0) ^ 2 / (2 * ((2 : ℝ≥0) : ℝ)) = -(x ^ 2 / 4) := by norm_num; ring
    rw [hexp]
    ring
  have hint : (2 * √Real.pi)⁻¹ * gaussianTailIntegral = 2 := by
    rw [gaussianTailIntegral_def, ← integral_const_mul, ← hpdf, ← hsmul, ← hvar_eq, hvar]
  calc gaussianTailIntegral
      = (2 * √Real.pi) * ((2 * √Real.pi)⁻¹ * gaussianTailIntegral) := by field_simp
    _ = (2 * √Real.pi) * 2 := by rw [hint]
    _ = 4 * √Real.pi := by ring

lemma gaussianTailIntegral_pos : 0 < gaussianTailIntegral := by
  rw [gaussianTailIntegral_eq]
  positivity

/-- Explicit absolute constant in Vershynin's proof of the Berry-Esseen theorem:
`C = 2 * chfSumErrorConst * ∫ t, t^2 * exp (-t^2 / 4) dt +
  esseenSmoothingConst * (√(2 * π))⁻¹ / chfSumRadiusConst`. -/
def berryEsseenConst : ℝ :=
  2 * chfSumErrorConst * gaussianTailIntegral +
    esseenSmoothingConst * (√(2 * Real.pi))⁻¹ / chfSumRadiusConst

/-- Unfolding lemma for `berryEsseenConst`. -/
theorem berryEsseenConst_def :
    berryEsseenConst =
      2 * chfSumErrorConst * gaussianTailIntegral +
        esseenSmoothingConst * (√(2 * Real.pi))⁻¹ / chfSumRadiusConst := by
  rw [berryEsseenConst]

lemma berryEsseenConst_pos : 0 < berryEsseenConst := by
  rw [berryEsseenConst_def]
  have h1 : 0 < 2 * chfSumErrorConst * gaussianTailIntegral :=
    mul_pos (mul_pos two_pos chfSumErrorConst_pos) gaussianTailIntegral_pos
  have h2 : 0 < esseenSmoothingConst * (√(2 * Real.pi))⁻¹ / chfSumRadiusConst :=
    div_pos (mul_pos esseenSmoothingConst_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))))
      chfSumRadiusConst_pos
  linarith

/-! ### 2. Moment Helpers for Variance Sums and Positive Third-Moment Sums -/

private lemma memLp_three_of_integrable_abs_cube' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P) :
    MemLp X 3 P := by
  have h3_ne : ((3 : ℝ≥0∞)) ≠ 0 := by norm_num
  have h3_top : ((3 : ℝ≥0∞)) ≠ ⊤ := by norm_num
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top h3_ne h3_top hX.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hnorm3 : Integrable (fun ω ↦ ‖X ω‖ ^ (3 : ℕ)) P := by simpa [Real.norm_eq_abs] using hX3
  have h_eq : (fun ω ↦ ‖X ω‖ₑ ^ (3 : ℝ)) = fun ω ↦ ENNReal.ofReal (‖X ω‖ ^ (3 : ℕ)) := by
    ext ω
    rw [← ofReal_norm, ENNReal.rpow_ofNat, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h_eq]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mp
    hnorm3.hasFiniteIntegral

private lemma integrable_sq_of_integrable_abs_cube' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P) :
    Integrable (fun ω ↦ X ω ^ 2) P :=
  (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp
    ((memLp_three_of_integrable_abs_cube' hX hX3).mono_exponent (by norm_num))

private lemma integral_sq_cube_le_integral_abs_cube_sq' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P) :
    (∫ ω, X ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, |X ω| ^ (3 : ℕ) ∂P) ^ 2 := by
  have hX2_int := integrable_sq_of_integrable_abs_cube' hX hX3
  have h_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ ((3 : ℝ) / 2)) :=
    convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have h_cont : ContinuousOn (fun u : ℝ ↦ u ^ ((3 : ℝ) / 2)) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousOn
  have h_comp : (fun u : ℝ ↦ u ^ ((3 : ℝ) / 2)) ∘ (fun ω ↦ X ω ^ 2) = fun ω ↦ |X ω| ^ (3 : ℕ) := by
    ext ω
    simp only [Function.comp_apply, ← sq_abs (X ω)]
    rw [← Real.rpow_natCast (|X ω|) 2, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_natCast (|X ω|) 3]
    norm_num
  have h_jensen := ConvexOn.map_integral_le h_conv h_cont isClosed_Ici
    (ae_of_all _ fun ω ↦ sq_nonneg (X ω)) hX2_int (h_comp ▸ hX3)
  have h_eq_int : (∫ ω, (X ω ^ 2) ^ ((3 : ℝ) / 2) ∂P) = ∫ ω, |X ω| ^ (3 : ℕ) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ congrFun h_comp ω)
  rw [h_eq_int] at h_jensen
  have hnn2 : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  calc (∫ ω, X ω ^ 2 ∂P) ^ 3
      = ((∫ ω, X ω ^ 2 ∂P) ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn2]
        norm_num
    _ ≤ (∫ ω, |X ω| ^ (3 : ℕ) ∂P) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hnn2 _) h_jensen 2

private lemma sum_integral_sq_eq_one_of_variance_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k ∈ Finset.range n, AEMeasurable (X k) P)
    (hX_indep : iIndepFun ((Finset.range n).restrict X) P)
    (hX_mean : ∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0)
    (hX3 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    (hvar : Var[fun ω ↦ ∑ k ∈ Finset.range n, X k ω; P] = 1) :
    ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 1 := by
  have hmem2 : ∀ k ∈ Finset.range n, MemLp (X k) 2 P := fun k hk ↦
    (memLp_three_of_integrable_abs_cube' (hX_meas k hk) (hX3 k hk)).mono_exponent (by norm_num)
  have hpair : Set.Pairwise ↑(Finset.range n) (fun i j ↦ X i ⟂ᵢ[P] X j) := by
    intro i hi j hj hij
    exact hX_indep.indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h ↦ hij (congrArg Subtype.val h))
  have h1 := IndepFun.variance_sum hmem2 hpair
  have hfun : (∑ k ∈ Finset.range n, X k) = fun ω ↦ ∑ k ∈ Finset.range n, X k ω := by
    ext ω; simp
  rw [hfun, hvar] at h1
  calc ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P
      = ∑ k ∈ Finset.range n, Var[X k; P] :=
        Finset.sum_congr rfl fun k hk ↦
          (variance_of_integral_eq_zero (hX_meas k hk) (hX_mean k hk)).symm
    _ = 1 := h1.symm

private lemma sum_integral_abs_cube_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k ∈ Finset.range n, AEMeasurable (X k) P)
    (hX3 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    (hvar_sum : ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 1) :
    0 < ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
  have hnn : 0 ≤ ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ by positivity
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have heach3 : ∀ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P = 0 := fun k hk ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg fun ω ↦ by positivity).mp
      hzero.symm k hk
  have heach2 : ∀ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 0 := fun k hk ↦ by
    have hcube := integral_sq_cube_le_integral_abs_cube_sq' (hX_meas k hk) (hX3 k hk)
    rw [heach3 k hk, zero_pow two_ne_zero] at hcube
    have hsq_nn : 0 ≤ ∫ ω, X k ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hpow0 : (∫ ω, X k ω ^ 2 ∂P) ^ 3 = 0 := le_antisymm hcube (pow_nonneg hsq_nn 3)
    exact ((pow_eq_zero_iff' (n := 3) (a := ∫ ω, X k ω ^ 2 ∂P)).mp hpow0).1
  have hsum0 : ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 0 :=
    Finset.sum_eq_zero heach2
  linarith [hvar_sum, hsum0]

/-! ### 3. Main Berry-Esseen Theorem (`thm: berry-esseen`) -/

/-- **Berry-Esseen theorem (`thm: berry-esseen`, explicit constant)**:
for independent mean-zero random variables `X_0, …, X_{n-1}` on `(Ω, P)` whose sum
`S_n = ∑_{k < n} X_k` has variance `1` and finite third moments `𝔼[|X_k|^3] < ∞`, and any
standard normal random variable `G` on `(Ω', P')`,
`sup_{a ∈ ℝ} |P(S_n ≤ a) - P'(G ≤ a)| ≤ berryEsseenConst * ∑_{k < n} 𝔼[|X_k|^3]`. -/
theorem berryEsseen_explicit {Ω : Type*} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {n : ℕ} {X : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    (hX_meas : ∀ k ∈ Finset.range n, AEMeasurable (X k) P)
    (hX_indep : iIndepFun ((Finset.range n).restrict X) P)
    (hX_mean : ∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0)
    (hX3 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    (hvar : Var[fun ω ↦ ∑ k ∈ Finset.range n, X k ω; P] = 1)
    (hG : HasLaw G (gaussianReal 0 1) P') :
    sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k ∈ Finset.range n, X k ω) ≤ a} - P'.real {ω' | G ω' ≤ a}|) ≤
      berryEsseenConst * ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
  let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, X k ω
  have hS_meas : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum (Finset.range n) hX_meas
  have hvar_sum : ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 1 :=
    sum_integral_sq_eq_one_of_variance_sum hX_meas hX_indep hX_mean hX3 hvar
  set ρcube : ℝ := ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P
  have hρ_pos : 0 < ρcube := sum_integral_abs_cube_pos hX_meas hX3 hvar_sum
  have _instPDF : HasPDF G P' volume :=
    TauCeti.Probability.hasPDF_of_hasLaw_gaussianReal (m := 0) (v := 1) one_ne_zero hG
  have hpdf_eq : pdf G P' volume =ᵐ[volume] gaussianPDF 0 1 :=
    TauCeti.Probability.pdf_eq_gaussianPDF_of_hasLaw_gaussianReal (m := 0) (v := 1) hG
  have hM : ∀ᵐ y ∂volume, pdf G P' volume y ≤ ENNReal.ofReal (√(2 * Real.pi))⁻¹ := by
    filter_upwards [hpdf_eq] with y hy
    rw [hy, gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have hexp : Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity)
    calc (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
          Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        ≤ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * 1 := by gcongr
      _ = (√(2 * Real.pi))⁻¹ := by norm_num
  let ε : ℝ := ρcube / chfSumRadiusConst
  have hε_pos : 0 < ε := div_pos hρ_pos chfSumRadiusConst_pos
  have hε_inv : ε⁻¹ = chfSumRadiusConst / ρcube := by
    dsimp only [ε]; rw [inv_div]
  have hG_chf : ∀ t : ℝ, charFun (P'.map G) t = Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) := by
    intro t
    rw [hG.map_eq, charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
    push_cast; ring
  have hchf_bd : ∀ t ∈ Set.Icc (-ε⁻¹) ε⁻¹,
      ‖(charFun (P.map S) t - charFun (P'.map G) t) / (t : ℂ)‖ ≤
        chfSumErrorConst * ρcube * (t ^ 2 * Real.exp (-(t ^ 2 / 4))) := by
    intro t ht
    have ht_abs : |t| ≤ ε⁻¹ := abs_le.mpr ht
    have hρt : ρcube * |t| ≤ chfSumRadiusConst := by
      have h1 : ρcube * |t| ≤ ρcube * (chfSumRadiusConst / ρcube) :=
        mul_le_mul_of_nonneg_left (ht_abs.trans_eq hε_inv) hρ_pos.le
      rwa [mul_div_cancel₀ _ hρ_pos.ne'] at h1
    have hnum := chf_sum_sub_gaussian_le hX_meas hX_indep hX_mean hX3 hvar_sum hρt
    change ‖charFun (P.map S) t - Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      chfSumErrorConst * ρcube * |t| ^ 3 * Real.exp (-(t ^ 2 / 4)) at hnum
    rw [hG_chf t]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Complex.ofReal_zero, div_zero, norm_zero, sq, mul_zero, zero_mul]
      rfl
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr ht0)]
      refine hnum.trans_eq ?_
      have hcube : |t| ^ 3 = t ^ 2 * |t| := by rw [← sq_abs t]; ring
      rw [hcube]
      ring
  have hint_dom : IntegrableOn
      (fun t : ℝ ↦ chfSumErrorConst * ρcube * (t ^ 2 * Real.exp (-(t ^ 2 / 4))))
      (Set.Icc (-ε⁻¹) ε⁻¹) volume :=
    (integrable_sq_mul_exp_neg_div_four.const_mul (chfSumErrorConst * ρcube)).integrableOn
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ ‖(charFun (P.map S) t - charFun (P'.map G) t) / (t : ℂ)‖)
      (Set.Icc (-ε⁻¹) ε⁻¹) volume := by
    refine hint_dom.mono' ?_ ?_
    · have hm : Measurable (fun t : ℝ ↦
          ‖(charFun (P.map S) t - charFun (P'.map G) t) / (t : ℂ)‖) :=
        (((measurable_charFun (μ := P.map S)).sub
          (measurable_charFun (μ := P'.map G))).div continuous_ofReal.measurable).norm
      exact hm.aestronglyMeasurable.restrict
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact ae_of_all _ fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_norm]
        exact hchf_bd t ht
  have hsmoothing := esseen_smoothing_inequality_explicit hS_meas hM hε_pos hint_lhs
  have hint_mono : (∫ t in Set.Icc (-ε⁻¹) ε⁻¹,
        ‖(charFun (P.map S) t - charFun (P'.map G) t) / (t : ℂ)‖) ≤
      chfSumErrorConst * ρcube * gaussianTailIntegral := by
    calc (∫ t in Set.Icc (-ε⁻¹) ε⁻¹,
          ‖(charFun (P.map S) t - charFun (P'.map G) t) / (t : ℂ)‖)
        ≤ ∫ t in Set.Icc (-ε⁻¹) ε⁻¹,
            chfSumErrorConst * ρcube * (t ^ 2 * Real.exp (-(t ^ 2 / 4))) :=
          setIntegral_mono_on hint_lhs hint_dom measurableSet_Icc hchf_bd
      _ ≤ ∫ t : ℝ, chfSumErrorConst * ρcube * (t ^ 2 * Real.exp (-(t ^ 2 / 4))) :=
          setIntegral_le_integral
            (integrable_sq_mul_exp_neg_div_four.const_mul (chfSumErrorConst * ρcube))
            (ae_of_all _ fun t ↦ mul_nonneg (mul_nonneg chfSumErrorConst_pos.le hρ_pos.le)
              (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le))
      _ = chfSumErrorConst * ρcube * gaussianTailIntegral := by
          rw [integral_const_mul, ← gaussianTailIntegral_def]
  calc sSup (Set.range fun a : ℝ ↦ |P.real {ω | S ω ≤ a} - P'.real {ω' | G ω' ≤ a}|)
      ≤ 2 * (∫ t in Set.Icc (-ε⁻¹) ε⁻¹,
            ‖(charFun (P.map S) t - charFun (P'.map G) t) / (t : ℂ)‖) +
          esseenSmoothingConst * (√(2 * Real.pi))⁻¹ * ε := hsmoothing
    _ ≤ 2 * (chfSumErrorConst * ρcube * gaussianTailIntegral) +
          esseenSmoothingConst * (√(2 * Real.pi))⁻¹ * (ρcube / chfSumRadiusConst) := by
        gcongr
    _ = berryEsseenConst * ρcube := by
        rw [berryEsseenConst_def]; ring

/-- **Berry-Esseen theorem (`thm: berry-esseen`, existential form)**:
there exists an absolute constant `C > 0` such that for any independent zero-mean random
variables `X_0, …, X_{n-1}` whose sum has variance `1` and finite third moments, and any
standard normal random variable `G`,
`sup_{a ∈ ℝ} |P(S_n ≤ a) - P'(G ≤ a)| ≤ C * ∑_{k < n} 𝔼[|X_k|^3]`. -/
theorem berryEsseen :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
        {n : ℕ} {X : ℕ → Ω → ℝ} {G : Ω' → ℝ},
        (∀ k ∈ Finset.range n, AEMeasurable (X k) P) →
        iIndepFun ((Finset.range n).restrict X) P →
        (∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0) →
        (∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) →
        Var[fun ω ↦ ∑ k ∈ Finset.range n, X k ω; P] = 1 →
        HasLaw G (gaussianReal 0 1) P' →
        sSup (Set.range fun a : ℝ ↦
            |P.real {ω | (∑ k ∈ Finset.range n, X k ω) ≤ a} - P'.real {ω' | G ω' ≤ a}|) ≤
          C * ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P :=
  ⟨berryEsseenConst, berryEsseenConst_pos,
    fun {_} {_} [_] [_] {_} {_} [_] [_] {_} {_} {_} hXm hXi hX0 hX3 hvar hG ↦
      berryEsseen_explicit hXm hXi hX0 hX3 hvar hG⟩

/-- Cumulative-distribution-function reformulation of `thm: berry-esseen` against
`ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
theorem berryEsseen_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k ∈ Finset.range n, AEMeasurable (X k) P)
    (hX_indep : iIndepFun ((Finset.range n).restrict X) P)
    (hX_mean : ∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0)
    (hX3 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    (hvar : Var[fun ω ↦ ∑ k ∈ Finset.range n, X k ω; P] = 1) :
    sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k ∈ Finset.range n, X k ω) ≤ a} - cdf (gaussianReal 0 1) a|) ≤
      berryEsseenConst * ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
  have hG : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have hc : ∀ a : ℝ, cdf (gaussianReal 0 1) a = (gaussianReal 0 1).real {x : ℝ | id x ≤ a} := by
    intro a
    rw [cdf_eq_real]
    rfl
  simp_rw [hc]
  exact berryEsseen_explicit hX_meas hX_indep hX_mean hX3 hvar hG

/-! ### 4. Uniform `O(n^(-1/2))` Central Limit Rate (`\eqref{eq: introduction BET}`) -/

private lemma scaled_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : iIndepFun Y P) (n : ℕ) :
    iIndepFun ((Finset.range n).restrict fun k ω ↦ Y k ω / √n) P := by
  have h1 : iIndepFun (fun k ω ↦ Y k ω / √n) P :=
    hY.comp (fun _ y ↦ y / √n) (fun _ ↦ measurable_id.div_const (√n))
  exact h1.restrict (Finset.range n)

private lemma variance_inv_sqrt_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ k : ℕ, AEMeasurable (Y k) P)
    (hY_indep : iIndepFun Y P)
    (hY_var : ∀ k : ℕ, Var[Y k; P] = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Var[fun ω ↦ ∑ k ∈ Finset.range n, Y k ω / √n; P] = 1 := by
  have hmem2 : ∀ k ∈ Finset.range n, MemLp (fun ω ↦ Y k ω / √n) 2 P := by
    intro k _
    have hk_mem : MemLp (Y k) 2 P := memLp_two_of_variance_ne_zero (hY_meas k).aestronglyMeasurable
      (by rw [hY_var k]; exact one_ne_zero)
    simpa [div_eq_mul_inv] using hk_mem.mul_const (√n)⁻¹
  have hpair : Set.Pairwise ↑(Finset.range n)
      (fun i j ↦ (fun ω ↦ Y i ω / √n) ⟂ᵢ[P] (fun ω ↦ Y j ω / √n)) := by
    intro i _ j _ hij
    exact (hY_indep.indepFun hij).comp (measurable_id.div_const (√n))
      (measurable_id.div_const (√n))
  have hvar_eq : Var[fun ω ↦ ∑ k ∈ Finset.range n, Y k ω / √n; P] =
      ∑ k ∈ Finset.range n, Var[fun ω ↦ Y k ω / √n; P] := by
    have hfun : (∑ k ∈ Finset.range n, fun ω ↦ Y k ω / √n) =
        fun ω ↦ ∑ k ∈ Finset.range n, Y k ω / √n := by
      ext ω; simp
    simpa only [hfun] using IndepFun.variance_sum hmem2 hpair
  rw [hvar_eq]
  have hterm : ∀ k : ℕ, Var[fun ω ↦ Y k ω / √n; P] = (n : ℝ)⁻¹ := by
    intro k
    have hmul : (fun ω ↦ Y k ω / √n) = fun ω ↦ (√n)⁻¹ * Y k ω := by
      ext ω; ring
    rw [hmul, variance_const_mul, hY_var k, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))]

/-- **Explicit non-asymptotic uniform CLT rate (`\eqref{eq: introduction BET}`)**:
if `Y_0, Y_1, …` are independent mean-zero random variables with unit variances and
`∫ |Y_k|^3 ≤ K` for all `k`, then for every `n ≥ 1`,
`sup_{a ∈ ℝ} |P((∑_{k < n} Y_k) / √n ≤ a) - P'(G ≤ a)| ≤ berryEsseenConst * K / √n`. -/
theorem berryEsseen_clt_rate {Ω : Type*} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : ℕ → Ω → ℝ} {G : Ω' → ℝ} {K : ℝ}
    (hY_meas : ∀ k : ℕ, AEMeasurable (Y k) P)
    (hY_indep : iIndepFun Y P)
    (hY_mean : ∀ k : ℕ, ∫ ω, Y k ω ∂P = 0)
    (hY_var : ∀ k : ℕ, Var[Y k; P] = 1)
    (hY3 : ∀ k : ℕ, Integrable (fun ω ↦ |Y k ω| ^ (3 : ℕ)) P)
    (hY3_bd : ∀ k : ℕ, ∫ ω, |Y k ω| ^ (3 : ℕ) ∂P ≤ K)
    (hG : HasLaw G (gaussianReal 0 1) P')
    {n : ℕ} (hn : 1 ≤ n) :
    sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k ∈ Finset.range n, Y k ω) / √n ≤ a} - P'.real {ω' | G ω' ≤ a}|) ≤
      berryEsseenConst * K / √n := by
  let X : ℕ → Ω → ℝ := fun k ω ↦ Y k ω / √n
  have hX_meas : ∀ k ∈ Finset.range n, AEMeasurable (X k) P := fun k _ ↦
    (hY_meas k).div_const (√n)
  have hX_indep := scaled_iIndepFun hY_indep n
  have hX_mean : ∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0 := fun k _ ↦ by
    dsimp only [X]
    rw [integral_div, hY_mean k, zero_div]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √n := Real.sqrt_pos.mpr hn_pos
  have hX3 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P := by
    intro k _
    have heq : (fun ω ↦ |X k ω| ^ (3 : ℕ)) = fun ω ↦ (√n)⁻¹ ^ 3 * |Y k ω| ^ (3 : ℕ) := by
      ext ω
      dsimp only [X]
      rw [abs_div, abs_of_pos hsqrt_pos, div_eq_mul_inv, mul_pow]
      ring
    rw [heq]
    exact (hY3 k).const_mul ((√n)⁻¹ ^ 3)
  have hvar := variance_inv_sqrt_sum hY_meas hY_indep hY_var hn
  have hbe := berryEsseen_explicit hX_meas hX_indep hX_mean hX3 hvar hG
  have hsum_eq : ∀ ω : Ω, (∑ k ∈ Finset.range n, X k ω) = (∑ k ∈ Finset.range n, Y k ω) / √n :=
    fun ω ↦ by dsimp only [X]; rw [Finset.sum_div]
  simp_rw [hsum_eq] at hbe
  have hrho_le : (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P) ≤ K / √n := by
    have hterm : ∀ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P ≤ (√n)⁻¹ ^ 3 * K := by
      intro k _
      have heq : (fun ω ↦ |X k ω| ^ (3 : ℕ)) = fun ω ↦ (√n)⁻¹ ^ 3 * |Y k ω| ^ (3 : ℕ) := by
        ext ω
        dsimp only [X]
        rw [abs_div, abs_of_pos hsqrt_pos, div_eq_mul_inv, mul_pow]
        ring
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hY3_bd k) (by positivity)
    calc ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P
        ≤ ∑ _ ∈ Finset.range n, (√n)⁻¹ ^ 3 * K := Finset.sum_le_sum hterm
      _ = (n : ℝ) * ((√n)⁻¹ ^ 3 * K) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = K / √n := by
          have hsq : (√n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          field_simp [hsqrt_pos.ne']
          rw [hsq]
  refine hbe.trans ?_
  calc berryEsseenConst * ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P
      ≤ berryEsseenConst * (K / √n) :=
        mul_le_mul_of_nonneg_left hrho_le berryEsseenConst_pos.le
    _ = berryEsseenConst * K / √n := by ring

private lemma bddAbove_kolmogorovDist {Ω : Type*} {Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (S : Ω → ℝ) (G : Ω' → ℝ) :
    BddAbove (Set.range fun a : ℝ ↦ |P.real {ω | S ω ≤ a} - P'.real {ω' | G ω' ≤ a}|) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨a, rfl⟩
  have h1 : P.real {ω | S ω ≤ a} ≤ 1 := measureReal_le_one
  have h2 : P'.real {ω' | G ω' ≤ a} ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ P.real {ω | S ω ≤ a} := measureReal_nonneg
  have h4 : 0 ≤ P'.real {ω' | G ω' ≤ a} := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Big-O formulation of `\eqref{eq: introduction BET}`**:
for independent zero-mean unit-variance random variables `Y_k` with uniformly bounded third
moments (`∃ K, ∀ k, ∫ |Y_k|^3 ≤ K`), the uniform Kolmogorov distance satisfies
`sup_{a ∈ ℝ} |P((∑_{k < n} Y_k) / √n ≤ a) - P'(G ≤ a)| =O[atTop] (fun n ↦ (√n)⁻¹)`. -/
theorem berryEsseen_clt_isBigO {Ω : Type*} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    (hY_meas : ∀ k : ℕ, AEMeasurable (Y k) P)
    (hY_indep : iIndepFun Y P)
    (hY_mean : ∀ k : ℕ, ∫ ω, Y k ω ∂P = 0)
    (hY_var : ∀ k : ℕ, Var[Y k; P] = 1)
    (hY3 : ∀ k : ℕ, Integrable (fun ω ↦ |Y k ω| ^ (3 : ℕ)) P)
    (hY3_bd : ∃ K : ℝ, ∀ k : ℕ, ∫ ω, |Y k ω| ^ (3 : ℕ) ∂P ≤ K)
    (hG : HasLaw G (gaussianReal 0 1) P') :
    (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k ∈ Finset.range n, Y k ω) / √n ≤ a} - P'.real {ω' | G ω' ≤ a}|))
      =O[atTop] (fun n : ℕ ↦ (√n)⁻¹) := by
  obtain ⟨K, hK⟩ := hY3_bd
  rw [Asymptotics.isBigO_iff]
  refine ⟨berryEsseenConst * K, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hrate := berryEsseen_clt_rate hY_meas hY_indep hY_mean hY_var hY3 hK hG hn
  have hs_nn : 0 ≤ sSup (Set.range fun a : ℝ ↦
      |P.real {ω | (∑ k ∈ Finset.range n, Y k ω) / √n ≤ a} - P'.real {ω' | G ω' ≤ a}|) :=
    (abs_nonneg _).trans
      (le_csSup (bddAbove_kolmogorovDist P P' (fun ω ↦ (∑ k ∈ Finset.range n, Y k ω) / √n) G)
        ⟨0, rfl⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg hs_nn, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]
  simpa only [div_eq_mul_inv, mul_assoc] using hrate

/-- Uniform Kolmogorov-distance convergence `(∑_{k < n} Y_k) / √n → G` in `atTop`. -/
theorem berryEsseen_clt_tendsto {Ω : Type*} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    (hY_meas : ∀ k : ℕ, AEMeasurable (Y k) P)
    (hY_indep : iIndepFun Y P)
    (hY_mean : ∀ k : ℕ, ∫ ω, Y k ω ∂P = 0)
    (hY_var : ∀ k : ℕ, Var[Y k; P] = 1)
    (hY3 : ∀ k : ℕ, Integrable (fun ω ↦ |Y k ω| ^ (3 : ℕ)) P)
    (hY3_bd : ∃ K : ℝ, ∀ k : ℕ, ∫ ω, |Y k ω| ^ (3 : ℕ) ∂P ≤ K)
    (hG : HasLaw G (gaussianReal 0 1) P') :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k ∈ Finset.range n, Y k ω) / √n ≤ a} - P'.real {ω' | G ω' ≤ a}|))
      atTop (𝓝 0) := by
  have hbig := berryEsseen_clt_isBigO hY_meas hY_indep hY_mean hY_var hY3 hY3_bd hG
  have htend : Tendsto (fun n : ℕ ↦ (√n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact hbig.trans_tendsto htend

/-- **Classical central limit theorem (convergence in distribution)**:
if `Y_0, Y_1, …` are independent mean-zero random variables with unit variances and uniformly
bounded third moments (`∃ K, ∀ k, ∫ |Y_k|^3 ≤ K`), then `(∑_{k < n} Y_k) / √n` converges in
distribution as `n → ∞` to any standard normal random variable `G ~ N(0, 1)`. -/
theorem berryEsseen_clt_tendstoInDistribution {Ω : Type*} {Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    (hY_meas : ∀ k : ℕ, AEMeasurable (Y k) P)
    (hY_indep : iIndepFun Y P)
    (hY_mean : ∀ k : ℕ, ∫ ω, Y k ω ∂P = 0)
    (hY_var : ∀ k : ℕ, Var[Y k; P] = 1)
    (hY3 : ∀ k : ℕ, Integrable (fun ω ↦ |Y k ω| ^ (3 : ℕ)) P)
    (hY3_bd : ∃ K : ℝ, ∀ k : ℕ, ∫ ω, |Y k ω| ^ (3 : ℕ) ∂P ≤ K)
    (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) ↦ (∑ k ∈ Finset.range n, Y k ω) / √n)
      atTop G (fun _ ↦ P) P' := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ (∑ k ∈ Finset.range n, Y k ω) / √n
  have hS_meas : ∀ n : ℕ, AEMeasurable (S n) P := fun n ↦
    (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ hY_meas k).div_const (√n)
  have : NullSingletonClass (P'.map G) :=
    hG.map_eq ▸ ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  rw [tendstoInDistribution_iff_tendsto_cdf hS_meas hG.aemeasurable]
  intro a
  have htend := berryEsseen_clt_tendsto hY_meas hY_indep hY_mean hY_var hY3 hY3_bd hG
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
  have : IsProbabilityMeasure (P.map (S n)) :=
    (Measure.isProbabilityMeasure_map_iff (hS_meas n)).mpr inferInstance
  have : IsProbabilityMeasure (P'.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hcdf_S : cdf (P.map (S n)) a = P.real {ω | S n ω ≤ a} := by
    rw [cdf_eq_real, measureReal_def,
      Measure.map_apply_of_aemeasurable (hS_meas n) measurableSet_Iic]
    rfl
  have hcdf_G : cdf (P'.map G) a = P'.real {ω' | G ω' ≤ a} := by
    rw [cdf_eq_real, measureReal_def,
      Measure.map_apply_of_aemeasurable hG.aemeasurable measurableSet_Iic]
    rfl
  simp only [Function.comp_apply]
  rw [hcdf_S, hcdf_G]
  exact le_csSup (bddAbove_kolmogorovDist P P' (S n) G) ⟨a, rfl⟩

/-! ### 5. Non-Vacuity Witnesses on Rademacher Product Spaces -/

private lemma rademacher_coord_iIndepFun :
    iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k)
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id

private lemma rademacher_coord_integral (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f TauCeti.Probability.rademacherMeasure) (k : ℕ) :
    ∫ ω : ℕ → ℝ, f (ω k)
      ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) =
      ∫ x : ℝ, f x ∂TauCeti.Probability.rademacherMeasure := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  have hmp : P.map (fun ω : ℕ → ℝ ↦ ω k) = TauCeti.Probability.rademacherMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k
  have hcomp : ∫ ω : ℕ → ℝ, f (ω k) ∂P =
      ∫ x : ℝ, f x ∂(P.map (fun ω : ℕ → ℝ ↦ ω k)) :=
    (integral_map (measurable_pi_apply k).aemeasurable (hmp ▸ hf)).symm
  rwa [hmp] at hcomp

private lemma rademacher_coord_mean (k : ℕ) :
    ∫ ω : ℕ → ℝ, ω k
      ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) = 0 := by
  rw [rademacher_coord_integral (fun x : ℝ ↦ x) aemeasurable_id.aestronglyMeasurable k]
  exact TauCeti.Probability.integral_id_rademacherMeasure

private lemma rademacher_coord_integrable_abs_cube (k : ℕ) :
    Integrable (fun ω : ℕ → ℝ ↦ |ω k| ^ (3 : ℕ))
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  have hmp : P.map (fun ω : ℕ → ℝ ↦ ω k) = TauCeti.Probability.rademacherMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k
  have hint : Integrable (fun x : ℝ ↦ |x| ^ (3 : ℕ)) (P.map (fun ω : ℕ → ℝ ↦ ω k)) := by
    rw [hmp]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  exact hint.comp_aemeasurable (measurable_pi_apply k).aemeasurable

private lemma rademacher_coord_integral_abs_cube (k : ℕ) :
    ∫ ω : ℕ → ℝ, |ω k| ^ (3 : ℕ)
      ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) = 1 := by
  rw [rademacher_coord_integral (fun x ↦ |x| ^ (3 : ℕ))
    (continuous_abs.pow 3).aestronglyMeasurable k, TauCeti.Probability.integral_rademacherMeasure]
  norm_num

private lemma rademacher_coord_variance (k : ℕ) :
    Var[fun ω : ℕ → ℝ ↦ ω k;
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)] = 1 := by
  rw [variance_of_integral_eq_zero (measurable_pi_apply k).aemeasurable (rademacher_coord_mean k),
    rademacher_coord_integral (fun x ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable k]
  exact TauCeti.Probability.integral_pow_rademacherMeasure 2

/-- Concrete non-vacuity witness for `berryEsseen_explicit`: `n ≥ 1` i.i.d. scaled Rademacher
coordinates `X_k(ω) = ω_k / √n` on the infinite Rademacher product space satisfy every hypothesis
of Theorem `thm: berry-esseen`. -/
theorem berryEsseen_rademacher_witness {n : ℕ} (hn : 1 ≤ n) :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k ∈ Finset.range n, ω k / √n) ≤ a} -
          (gaussianReal 0 1).real {x | x ≤ a}|) ≤
      berryEsseenConst / √n := by
  dsimp only
  have hrate := berryEsseen_clt_rate (fun k ↦ (measurable_pi_apply k).aemeasurable)
    rademacher_coord_iIndepFun rademacher_coord_mean rademacher_coord_variance
    rademacher_coord_integrable_abs_cube
    (fun k ↦ (rademacher_coord_integral_abs_cube k).le)
    (HasLaw.id (μ := gaussianReal 0 1)) hn
  have hsum_eq : ∀ ω : ℕ → ℝ, (∑ k ∈ Finset.range n, ω k / √n) =
      (∑ k ∈ Finset.range n, ω k) / √n := fun ω ↦ by rw [Finset.sum_div]
  simp only [hsum_eq, id_eq, mul_one] at hrate ⊢
  exact hrate

/-- Concrete non-vacuity witness for `berryEsseen_clt_isBigO` and `berryEsseen_clt_tendsto` on the
infinite Rademacher product space. -/
theorem berryEsseen_clt_rademacher_witness :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k ∈ Finset.range n, ω k) / √n ≤ a} -
          (gaussianReal 0 1).real {x | x ≤ a}|))
      atTop (𝓝 0) := by
  dsimp only
  simpa only [id_eq] using berryEsseen_clt_tendsto
    (fun k ↦ (measurable_pi_apply k).aemeasurable)
    rademacher_coord_iIndepFun rademacher_coord_mean rademacher_coord_variance
    rademacher_coord_integrable_abs_cube
    ⟨1, fun k ↦ (rademacher_coord_integral_abs_cube k).le⟩
    (HasLaw.id (μ := gaussianReal 0 1))

/-- Concrete non-vacuity witness for `berryEsseen_clt_tendstoInDistribution` on the infinite
Rademacher product space. -/
theorem berryEsseen_clt_tendstoInDistribution_rademacher_witness :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) ↦ (∑ k ∈ Finset.range n, ω k) / √n)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  dsimp only
  exact berryEsseen_clt_tendstoInDistribution
    (fun k ↦ (measurable_pi_apply k).aemeasurable)
    rademacher_coord_iIndepFun rademacher_coord_mean rademacher_coord_variance
    rademacher_coord_integrable_abs_cube
    ⟨1, fun k ↦ (rademacher_coord_integral_abs_cube k).le⟩
    (HasLaw.id (μ := gaussianReal 0 1))

end Papers.arxiv_2602_06234

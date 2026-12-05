module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Qingyue Zhao, Quanquan Gu,
   "High-Probability Regret Bounds for Feel-Good Thompson Sampling", arXiv:2610.19513 (v1),
   https://arxiv.org/abs/2610.19513v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.Filtration

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Auxiliary Analytic and Martingale Lemmas for Feel-Good Thompson Sampling

This module provides reusable analytic, variational, and conditional sub-Gaussian martingale
inequalities supporting the high-probability regret analysis of feel-good Thompson sampling:

* Elementary exponential and quadratic inequalities (`exp_le_one_add_add_half_sq_of_nonpos`,
  `le_two_mul_log_one_add_of_mem_Icc`, `sqrt_mul_le_div_add_mul`, `sub_sq_le_two_mul_sq`,
  `half_lt_log_two`).
* Donsker–Varadhan variational duality and exact conditional-prior KL identity
  (`donsker_varadhan_ennreal`, `donsker_varadhan_le`, `donsker_varadhan_eq_tilted`,
  `donsker_varadhan_eq_iff_tilted`, `klDiv_cond_ne_top_self`, `toReal_klDiv_cond_eq_neg_log`).
* Conditional expectation product integrability, bounded-coefficient conditional sub-Gaussian MGF
  bounds (`condExp_exp_mul_le_of_condExp_exp_bound`), and the conditional sub-Gaussian martingale
  tail inequality (`subgaussian_sum_tail`, `subgaussian_sum_high_prob`).
* Cauchy–Schwarz and conditional Cauchy–Schwarz (`integral_mul_le_sqrt_mul_sqrt`,
  `condExp_mul_le_sqrt_mul_sqrt`) and double-expectation conditional Hoeffding bounds
  (`condExp_integral_exp_mul_le_of_mem_Icc`).

## Main declarations

* `Papers.arxiv_2610_19513.donsker_varadhan_le`
* `Papers.arxiv_2610_19513.donsker_varadhan_eq_tilted`
* `Papers.arxiv_2610_19513.toReal_klDiv_cond_eq_neg_log`
* `Papers.arxiv_2610_19513.integrable_and_integral_mul_le_of_condExp_le`
* `Papers.arxiv_2610_19513.condExp_exp_mul_le_of_condExp_exp_bound`
* `Papers.arxiv_2610_19513.subgaussian_sum_tail`
* `Papers.arxiv_2610_19513.subgaussian_sum_high_prob`
* `Papers.arxiv_2610_19513.integral_mul_le_sqrt_mul_sqrt`
* `Papers.arxiv_2610_19513.condExp_mul_le_sqrt_mul_sqrt`
* `Papers.arxiv_2610_19513.condExp_integral_exp_mul_le_of_mem_Icc`

## Source correspondence

* `main.tex` (`arXiv:2610.19513v1`):
  - `\label{lemma:KL_reg}`: `donsker_varadhan_ennreal`, `donsker_varadhan_le`,
    `donsker_varadhan_eq_tilted`, `donsker_varadhan_eq_iff_tilted`.
  - `\label{lemma:subgaussian}`: `subgaussian_sum_tail`, `subgaussian_sum_high_prob`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_19513

/-! ### Elementary real and exponential inequalities -/

section Elementary

/-- For any `z ≤ 0`, `exp z ≤ 1 + z + z ^ 2 / 2`. -/
theorem exp_le_one_add_add_half_sq_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    Real.exp z ≤ 1 + z + z ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 + t - Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    exact (h1.add h2).sub (Real.hasDerivAt_exp t)
  have hg_anti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hg_deriv t).deriv]
    linarith [Real.add_one_le_exp t]
  have hge := hg_anti hz
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.exp_zero, sub_self] at hge
  linarith

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have h1 := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h2 : (2 : ℝ)⁻¹ < (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith
  have h3 := (inv_lt_comm₀ (by positivity) (inv_pos.mpr (Real.exp_pos _))).mp h2
  rwa [inv_inv] at h3

/-- For `x ∈ [0, 1]`, `x ≤ 2 * Real.log (1 + x)`. -/
theorem le_two_mul_log_one_add_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    x ≤ 2 * Real.log (1 + x) := by
  have hconv : Real.exp (x * (1 / 2 : ℝ)) ≤ 1 + x := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
      (sub_nonneg.mpr hx.2) hx.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at h
    calc Real.exp (x * (1 / 2 : ℝ))
      _ ≤ (1 - x) * 1 + x * Real.exp (1 / 2 : ℝ) := h
      _ = 1 + x * (Real.exp (1 / 2 : ℝ) - 1) := by ring
      _ ≤ 1 + x * 1 := by
        gcongr
        · exact hx.1
        · linarith [exp_half_lt_two]
      _ = 1 + x := by ring
  have hlog : x / 2 ≤ Real.log (1 + x) := by
    rw [← Real.log_exp (x / 2)]
    exact Real.log_le_log (Real.exp_pos _) (by simpa [div_eq_mul_inv] using hconv)
  linarith

/-- Young / AM–GM inequality in decoupling form: for `0 ≤ A`, `0 ≤ B`, and `0 < γ`,
`Real.sqrt (A * B) ≤ A / (4 * γ) + γ * B`. -/
theorem sqrt_mul_le_div_add_mul {A B γ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 < γ) :
    Real.sqrt (A * B) ≤ A / (4 * γ) + γ * B := by
  have hsq : 0 ≤ Real.sqrt (A / (2 * γ)) ^ 2 + Real.sqrt (2 * γ * B) ^ 2 -
      2 * (Real.sqrt (A / (2 * γ)) * Real.sqrt (2 * γ * B)) := by
    nlinarith [sq_nonneg (Real.sqrt (A / (2 * γ)) - Real.sqrt (2 * γ * B))]
  have h1 : Real.sqrt (A / (2 * γ)) ^ 2 = A / (2 * γ) :=
    Real.sq_sqrt (div_nonneg hA (by positivity))
  have h2 : Real.sqrt (2 * γ * B) ^ 2 = 2 * γ * B :=
    Real.sq_sqrt (by positivity)
  have hprod : Real.sqrt (A / (2 * γ)) * Real.sqrt (2 * γ * B) = Real.sqrt (A * B) := by
    rw [← Real.sqrt_mul (div_nonneg hA (by positivity))]
    congr 1
    field_simp [hγ.ne']
  have hdiv : A / (4 * γ) = (A / (2 * γ)) / 2 := by ring
  linarith

/-- Basic quadratic triangle inequality `(u - v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2`. -/
theorem sub_sq_le_two_mul_sq (u v : ℝ) : (u - v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  linarith [sq_nonneg (u + v)]

/-- One-half lower bound `1 / 2 < Real.log 2`. -/
theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hlt := Real.log_lt_log (Real.exp_pos _) exp_half_lt_two
  rwa [Real.log_exp] at hlt

end Elementary

/-! ### Donsker–Varadhan variational duality and conditional-prior KL -/

section DonskerVaradhan

variable {α : Type*} [MeasurableSpace α]

private lemma integrable_and_integrable_exp_neg_of_bound {P₀ : Measure α}
    [IsProbabilityMeasure P₀] {U : α → ℝ} (hU : Measurable U) {M : ℝ} (hM : ∀ x, |U x| ≤ M) :
    Integrable (fun x ↦ -U x) P₀ ∧ Integrable (fun x ↦ Real.exp (-U x)) P₀ := by
  refine ⟨?_, ?_⟩
  · refine Integrable.of_bound hU.neg.aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
    simpa [Real.norm_eq_abs, abs_neg] using hM x
  · refine Integrable.of_bound hU.neg.exp.aestronglyMeasurable (Real.exp M)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [(abs_le.mp (hM x)).1]

private lemma integrable_neg_of_bound {P : Measure α} [IsProbabilityMeasure P] {U : α → ℝ}
    (hU : Measurable U) {M : ℝ} (hM : ∀ x, |U x| ≤ M) :
    Integrable (fun x ↦ -U x) P :=
  (integrable_and_integrable_exp_neg_of_bound hU hM).1

/-- **Donsker–Varadhan variational inequality** (extended nonnegative form, valid for all
probability measures `P` without assuming finite KL divergence). -/
theorem donsker_varadhan_ennreal {P P₀ : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P₀] {U : α → ℝ} (hU : Measurable U) {M : ℝ} (hM : ∀ x, |U x| ≤ M) :
    ENNReal.ofReal (-Real.log (∫ x, Real.exp (-U x) ∂P₀) - ∫ x, U x ∂P) ≤
      InformationTheory.klDiv P P₀ := by
  have h1 : Integrable (fun x ↦ -U x) P := integrable_neg_of_bound hU hM
  have h2 : Integrable (fun x ↦ Real.exp (-U x)) P₀ :=
    (integrable_and_integrable_exp_neg_of_bound hU hM).2
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv h1 h2
  refine (le_of_eq ?_).trans hdv
  congr 1
  rw [integral_neg]
  ring

/-- **Donsker–Varadhan variational inequality** (real form for `klDiv P P₀ ≠ ⊤`). -/
theorem donsker_varadhan_le {P P₀ : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P₀] {U : α → ℝ} (hU : Measurable U) {M : ℝ} (hM : ∀ x, |U x| ≤ M)
    (hkl : InformationTheory.klDiv P P₀ ≠ ⊤) :
    -Real.log (∫ x, Real.exp (-U x) ∂P₀) ≤
      ∫ x, U x ∂P + (InformationTheory.klDiv P P₀).toReal := by
  have h := InformationTheory.neg_log_integral_exp_le_mirror_descent_obj
    (P := P₀) (R := P) hU.aemeasurable (ae_of_all _ hM) hkl 1
  simpa using h

/-- **Donsker–Varadhan variational equality** at the Gibbs / tilted measure
`P₀.tilted (fun x ↦ -U x)`. -/
theorem donsker_varadhan_eq_tilted {P₀ : Measure α} [IsProbabilityMeasure P₀] {U : α → ℝ}
    (hU : Measurable U) {M : ℝ} (hM : ∀ x, |U x| ≤ M) :
    ∫ x, U x ∂(P₀.tilted fun x ↦ -U x) +
        (InformationTheory.klDiv (P₀.tilted fun x ↦ -U x) P₀).toReal =
      -Real.log (∫ x, Real.exp (-U x) ∂P₀) := by
  have h := InformationTheory.mirror_descent_obj_expWeightsUpdate
    (P := P₀) hU.aemeasurable (ae_of_all _ hM) 1
  simpa [InformationTheory.expWeightsUpdate_def] using h

/-- **Donsker–Varadhan variational uniqueness**: among probability measures with finite KL
divergence from `P₀`, equality holds iff `P = P₀.tilted (fun x ↦ -U x)`. -/
theorem donsker_varadhan_eq_iff_tilted {P P₀ : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P₀] {U : α → ℝ} (hU : Measurable U) {M : ℝ} (hM : ∀ x, |U x| ≤ M)
    (hkl : InformationTheory.klDiv P P₀ ≠ ⊤) :
    ∫ x, U x ∂P + (InformationTheory.klDiv P P₀).toReal =
        -Real.log (∫ x, Real.exp (-U x) ∂P₀) ↔
      P = P₀.tilted (fun x ↦ -U x) := by
  have h := InformationTheory.mirror_descent_obj_eq_iff
    (P := P₀) (R := P) hU.aemeasurable (ae_of_all _ hM) hkl 1
  simpa [InformationTheory.expWeightsUpdate_def] using h

/-- Conditioning a probability measure `P₀` on a measurable positive-probability set `s` has
finite KL divergence from `P₀`. -/
theorem klDiv_cond_ne_top_self {P₀ : Measure α} [IsProbabilityMeasure P₀] {s : Set α}
    (hs : MeasurableSet s) (hps : P₀ s ≠ 0) :
    InformationTheory.klDiv (P₀[|s]) P₀ ≠ ⊤ :=
  InformationTheory.klDiv_cond_ne_top hs hps (by simp)

/-- The KL divergence of `P₀[|s]` with respect to `P₀` equals `-Real.log (P₀.real s)`. -/
theorem toReal_klDiv_cond_eq_neg_log {P₀ : Measure α} [IsProbabilityMeasure P₀] {s : Set α}
    (hs : MeasurableSet s) (hps : P₀ s ≠ 0) :
    (InformationTheory.klDiv (P₀[|s]) P₀).toReal = -Real.log (P₀.real s) := by
  have h := InformationTheory.toReal_klDiv_cond (ν := P₀) (μ := P₀) hs hps (by simp)
  have hllr : ∫ x in s, llr P₀ P₀ x ∂P₀ = 0 := by
    have hae : llr P₀ P₀ =ᵐ[P₀] 0 := by
      filter_upwards [P₀.rnDeriv_self] with x hx
      simp [llr_def, hx]
    rw [setIntegral_congr_ae hs (hae.mono fun x hx _ ↦ hx)]
    simp
  rw [h, hllr, mul_zero, add_zero]

end DonskerVaradhan

/-! ### Conditional expectation product integrability and sub-Gaussian MGF bounds -/

section SubGaussianMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- If `X ≥ 0` is `m`-measurable and `μ`-integrable, `Y ≥ 0` is `μ`-integrable, and
`μ[Y | m] ≤ᵐ[μ] const M`, then `X * Y` is `μ`-integrable and `∫ X * Y ∂μ ≤ M * ∫ X ∂μ`. -/
theorem integrable_and_integral_mul_le_of_condExp_le [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} {M : ℝ}
    (hX_nonneg : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X μ)
    (hY_nonneg : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hX_meas : Measurable[m] X)
    (hY_ce : μ[Y | m] ≤ᵐ[μ] fun _ ↦ M) :
    Integrable (fun ω ↦ X ω * Y ω) μ ∧ ∫ ω, X ω * Y ω ∂μ ≤ M * ∫ ω, X ω ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  have : NeZero μ := ⟨hμ0⟩
  have hM_nonneg : 0 ≤ M := by
    have hce_nonneg : (0 : Ω → ℝ) ≤ᵐ[μ] μ[Y | m] :=
      condExp_nonneg (ae_of_all _ hY_nonneg)
    obtain ⟨ω, hω⟩ := (hce_nonneg.and hY_ce).exists
    exact hω.1.trans hω.2
  let Xn : ℕ → Ω → ℝ := fun n ω ↦ min (X ω) (n : ℝ)
  have hXn_meas : ∀ n, Measurable[m] (Xn n) := fun n ↦ hX_meas.min measurable_const
  have hXn_nonneg : ∀ n ω, 0 ≤ Xn n ω := fun n ω ↦ le_min (hX_nonneg ω) (Nat.cast_nonneg n)
  have hXn_le : ∀ n ω, Xn n ω ≤ X ω := fun n ω ↦ min_le_left _ _
  have hXn_bdd : ∀ n ω, ‖Xn n ω‖ ≤ (n : ℝ) := fun n ω ↦ by
    rw [Real.norm_of_nonneg (hXn_nonneg n ω)]
    exact min_le_right _ _
  have hXnY_int : ∀ n, Integrable (fun ω ↦ Xn n ω * Y ω) μ := fun n ↦
    hY_int.bdd_mul ((hXn_meas n).mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ (hXn_bdd n))
  have hXn_int : ∀ n, Integrable (Xn n) μ := fun n ↦
    Integrable.of_bound ((hXn_meas n).mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable
      (n : ℝ) (ae_of_all _ (hXn_bdd n))
  have hXn_mul_le : ∀ n, ∫ ω, Xn n ω * Y ω ∂μ ≤ M * ∫ ω, X ω ∂μ := fun n ↦ by
    have h1 := TauCeti.MeasureTheory.integral_mul_le_of_condExp_le hm
      (hXn_meas n).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ (hXn_nonneg n))
      (hXn_int n) hY_int (hXnY_int n) hY_ce
    have h2 : ∫ ω, Xn n ω ∂μ ≤ ∫ ω, X ω ∂μ :=
      integral_mono (hXn_int n) hX_int (hXn_le n)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM_nonneg)
  let Y' : Ω → ℝ := fun ω ↦ max (hY_int.1.mk Y ω) 0
  have hY'_meas : @Measurable Ω ℝ mΩ _ Y' :=
    (hY_int.1.stronglyMeasurable_mk.measurable).max (@measurable_const ℝ Ω _ mΩ 0)
  have hY'_nonneg : ∀ ω, 0 ≤ Y' ω := fun ω ↦ le_max_right _ _
  have hYY' : Y =ᵐ[μ] Y' := by
    filter_upwards [hY_int.1.ae_eq_mk] with ω hω
    dsimp only [Y']
    have h0 : 0 ≤ hY_int.1.mk Y ω := by
      have hY0 := hY_nonneg ω
      rw [hω] at hY0
      exact hY0
    exact hω.trans (max_eq_left h0).symm
  have hXY_aem : @AEStronglyMeasurable Ω ℝ _ mΩ _ (fun ω ↦ X ω * Y ω) μ :=
    ((hX_meas.mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable).mul hY_int.1
  have hXY_fin : HasFiniteIntegral (fun ω ↦ X ω * Y ω) μ := by
    rw [HasFiniteIntegral]
    have h_ae : (fun ω ↦ ‖X ω * Y ω‖ₑ) =ᵐ[μ] fun ω ↦ ENNReal.ofReal (X ω * Y' ω) := by
      filter_upwards [hYY'] with ω hω
      rw [hω, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hX_nonneg ω) (hY'_nonneg ω))]
    rw [lintegral_congr_ae h_ae]
    have h_sup : (fun ω ↦ ENNReal.ofReal (X ω * Y' ω)) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (Xn n ω * Y' ω) := by
      ext ω
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hXn_le n ω) (hY'_nonneg ω)))
      obtain ⟨n, hn⟩ := exists_nat_ge (X ω)
      have hmin : Xn n ω = X ω := min_eq_left hn
      exact le_iSup_of_le n (by rw [hmin])
    rw [h_sup, lintegral_iSup]
    · refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
        (ENNReal.ofReal_lt_top (r := M * ∫ ω, X ω ∂μ))
      have h_eq : (fun ω ↦ ENNReal.ofReal (Xn n ω * Y' ω)) =ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (Xn n ω * Y ω) := by
        filter_upwards [hYY'] with ω hω
        rw [hω]
      rw [lintegral_congr_ae h_eq, ← ofReal_integral_eq_lintegral_ofReal (hXnY_int n)
        (ae_of_all _ fun ω ↦ mul_nonneg (hXn_nonneg n ω) (hY_nonneg ω))]
      exact ENNReal.ofReal_le_ofReal (hXn_mul_le n)
    · exact fun n ↦ ENNReal.measurable_ofReal.comp
        (((hXn_meas n).mono hm le_rfl).mul hY'_meas)
    · intro n m hnm ω
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min le_rfl (Nat.cast_le.mpr hnm)) (hY'_nonneg ω))
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ := ⟨hXY_aem, hXY_fin⟩
  exact ⟨hXY_int, TauCeti.MeasureTheory.integral_mul_le_of_condExp_le hm
    hX_meas.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ hX_nonneg)
    hX_int hY_int hXY_int hY_ce⟩

/-- Conditional sub-Gaussian MGF bound for a bounded `m`-measurable multiplier `U`:
if `∀ t, Integrable (exp (t * Y)) μ` and `μ[exp (t * Y) | m] ≤ᵐ[μ] exp (t^2 / 8)` and
`|U| ≤ C` a.e. (`C ≥ 0`) with `U` `m`-measurable, then `exp (U * Y)` is `μ`-integrable and
`μ[exp (U * Y) | m] ≤ᵐ[μ] exp (U ^ 2 / 8)`. -/
theorem condExp_exp_mul_le_of_condExp_exp_bound [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y U : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hU_meas : Measurable[m] U) (hU_bdd : ∀ᵐ ω ∂μ, |U ω| ≤ C)
    (hY_int : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ)
    (hY_sg : ∀ t : ℝ, μ[fun ω ↦ Real.exp (t * Y ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (t ^ 2 / 8)) :
    Integrable (fun ω ↦ Real.exp (U ω * Y ω)) μ ∧
      μ[fun ω ↦ Real.exp (U ω * Y ω) | m] ≤ᵐ[μ] fun ω ↦ Real.exp (U ω ^ 2 / 8) := by
  have hY_meas : AEMeasurable Y μ := by
    have hexp := (hY_int 1).aestronglyMeasurable.aemeasurable
    simpa using hexp.log
  let Uc : Ω → ℝ := fun ω ↦ max (-C) (min (U ω) C)
  have hUc_meas : Measurable[m] Uc :=
    measurable_const.max (hU_meas.min measurable_const)
  have hUc_bdd : ∀ ω, |Uc ω| ≤ C := fun ω ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hUUc : U =ᵐ[μ] Uc := by
    filter_upwards [hU_bdd] with ω hω
    have hab := abs_le.mp hω
    simp only [Uc, min_eq_left hab.2, max_eq_right hab.1]
  have hUcY_int : Integrable (fun ω ↦ Real.exp (Uc ω * Y ω)) μ := by
    have hdom_int : Integrable (fun ω ↦ Real.exp (C * Y ω) + Real.exp ((-C) * Y ω)) μ :=
      (hY_int C).add (hY_int (-C))
    refine hdom_int.mono ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (((hUc_meas.mono hm le_rfl).aemeasurable.mul hY_meas).exp).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)).le]
      rcases le_total 0 (Y ω) with hY0 | hY0
      · have h1 : Uc ω * Y ω ≤ C * Y ω := mul_le_mul_of_nonneg_right (abs_le.mp (hUc_bdd ω)).2 hY0
        exact (Real.exp_le_exp.mpr h1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · have h1 : Uc ω * Y ω ≤ (-C) * Y ω :=
          mul_le_mul_of_nonpos_right (abs_le.mp (hUc_bdd ω)).1 hY0
        exact (Real.exp_le_exp.mpr h1).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hUY_int : Integrable (fun ω ↦ Real.exp (U ω * Y ω)) μ := by
    refine hUcY_int.congr ?_
    filter_upwards [hUUc] with ω hω
    rw [hω]
  refine ⟨hUY_int, ?_⟩
  have hU_strong : StronglyMeasurable[m] Uc := hUc_meas.stronglyMeasurable
  let s : ℕ → @SimpleFunc Ω m ℝ := hU_strong.approxBounded C
  have hs_tendsto : ∀ ω, Tendsto (fun n ↦ s n ω) atTop (𝓝 (Uc ω)) := fun ω ↦
    hU_strong.tendsto_approxBounded_of_norm_le (by simpa [Real.norm_eq_abs] using hUc_bdd ω)
  have hs_bdd : ∀ n ω, |s n ω| ≤ C := fun n ω ↦ by
    simpa [Real.norm_eq_abs] using hU_strong.norm_approxBounded_le hC n ω
  have hs_int : ∀ n, Integrable (fun ω ↦ Real.exp (s n ω * Y ω)) μ := fun n ↦ by
    have hdom_int : Integrable (fun ω ↦ Real.exp (C * Y ω) + Real.exp ((-C) * Y ω)) μ :=
      (hY_int C).add (hY_int (-C))
    refine hdom_int.mono ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((((s n).measurable.mono hm le_rfl).aemeasurable.mul hY_meas).exp).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)).le]
      rcases le_total 0 (Y ω) with hY0 | hY0
      · have h1 : s n ω * Y ω ≤ C * Y ω :=
          mul_le_mul_of_nonneg_right (abs_le.mp (hs_bdd n ω)).2 hY0
        exact (Real.exp_le_exp.mpr h1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · have h1 : s n ω * Y ω ≤ (-C) * Y ω :=
          mul_le_mul_of_nonpos_right (abs_le.mp (hs_bdd n ω)).1 hY0
        exact (Real.exp_le_exp.mpr h1).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hs_setIntegral_le : ∀ n (A : Set Ω), MeasurableSet[m] A →
      ∫ ω in A, Real.exp (s n ω * Y ω) ∂μ ≤ ∫ ω in A, Real.exp (s n ω ^ 2 / 8) ∂μ := by
    intro n A hA
    let pieces : (s n).range → Set Ω := fun c ↦ A ∩ (s n ⁻¹' {(c : ℝ)})
    have hpieces_meas : ∀ c : (s n).range, MeasurableSet[m] (pieces c) := fun c ↦
      hA.inter ((s n).measurable (measurableSet_singleton (c : ℝ)))
    have hpieces_disj : Pairwise (Function.onFun Disjoint pieces) := fun c₁ c₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_iff]
      intro ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact hne (Subtype.ext (by simp_all [pieces]))
    have hA_eq : A = ⋃ c : (s n).range, pieces c := by
      ext ω
      simp only [pieces, mem_iUnion, mem_inter_iff, Set.mem_preimage, Subtype.exists]
      constructor
      · intro hωA
        exact ⟨s n ω, (s n).mem_range_self ω, hωA, rfl⟩
      · rintro ⟨_, _, hωA, _⟩
        exact hωA
    have hL : ∫ ω in A, Real.exp (s n ω * Y ω) ∂μ =
        ∑ c : (s n).range, ∫ ω in pieces c, Real.exp ((c : ℝ) * Y ω) ∂μ := by
      conv_lhs => rw [hA_eq]
      rw [integral_iUnion (fun c ↦ hm _ (hpieces_meas c)) hpieces_disj
        (hs_int n).integrableOn, tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      refine setIntegral_congr_fun (hm _ (hpieces_meas c)) fun ω hω ↦ ?_
      rw [hω.2]
    have hR : ∫ ω in A, Real.exp (s n ω ^ 2 / 8) ∂μ =
        ∑ c : (s n).range, ∫ ω in pieces c, Real.exp ((c : ℝ) ^ 2 / 8) ∂μ := by
      have hintR : Integrable (fun ω ↦ Real.exp (s n ω ^ 2 / 8)) μ :=
        Integrable.of_bound (((s n).measurable.mono hm le_rfl).pow_const 2 |>.div_const 8
          |>.exp).aestronglyMeasurable (Real.exp (C ^ 2 / 8)) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
              (sq_le_sq.mpr ((hs_bdd n ω).trans_eq (abs_of_nonneg hC).symm)) (by norm_num)))
      conv_lhs => rw [hA_eq]
      rw [integral_iUnion (fun c ↦ hm _ (hpieces_meas c)) hpieces_disj hintR.integrableOn,
        tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      refine setIntegral_congr_fun (hm _ (hpieces_meas c)) fun ω hω ↦ ?_
      rw [hω.2]
    rw [hL, hR]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [← setIntegral_condExp hm (hY_int (c : ℝ)) (hpieces_meas c)]
    exact setIntegral_mono_ae integrable_condExp.integrableOn integrableOn_const
      ((hY_sg (c : ℝ)).mono fun _ h ↦ h)
  have hUc_setIntegral_le : ∀ (A : Set Ω), MeasurableSet[m] A →
      ∫ ω in A, Real.exp (Uc ω * Y ω) ∂μ ≤ ∫ ω in A, Real.exp (Uc ω ^ 2 / 8) ∂μ := by
    intro A hA
    have h_limL : Tendsto (fun n ↦ ∫ ω in A, Real.exp (s n ω * Y ω) ∂μ) atTop
        (𝓝 (∫ ω in A, Real.exp (Uc ω * Y ω) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ Real.exp (C * Y ω) + Real.exp ((-C) * Y ω))
        (fun n ↦ (hs_int n).1.restrict)
        ((hY_int C).add (hY_int (-C))).integrableOn
        (fun n ↦ ae_of_all _ fun ω ↦ ?_)
        (ae_of_all _ fun ω ↦ ?_)
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        rcases le_total 0 (Y ω) with hY0 | hY0
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (abs_le.mp (hs_bdd n ω)).2 hY0)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
            (abs_le.mp (hs_bdd n ω)).1 hY0)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      · exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).tendsto
          (Uc ω)).comp (hs_tendsto ω)
    have h_limR : Tendsto (fun n ↦ ∫ ω in A, Real.exp (s n ω ^ 2 / 8) ∂μ) atTop
        (𝓝 (∫ ω in A, Real.exp (Uc ω ^ 2 / 8) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ Real.exp (C ^ 2 / 8))
        (fun n ↦ ((((s n).measurable.mono hm le_rfl).pow_const 2 |>.div_const 8
          |>.exp).aestronglyMeasurable.restrict))
        integrableOn_const
        (fun n ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (sq_le_sq.mpr ((hs_bdd n ω).trans_eq (abs_of_nonneg hC).symm)) (by norm_num)))
        (ae_of_all _ fun ω ↦
          ((Real.continuous_exp.comp ((continuous_pow 2).div_const 8)).tendsto
            (Uc ω)).comp (hs_tendsto ω))
    exact le_of_tendsto_of_tendsto h_limL h_limR
      (Eventually.of_forall fun n ↦ hs_setIntegral_le n A hA)
  have hint_ce_Uc : Integrable μ[fun ω ↦ Real.exp (Uc ω * Y ω) | m] (μ.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  have hint_rhs_Uc : Integrable (fun ω ↦ Real.exp (Uc ω ^ 2 / 8)) (μ.trim hm) := by
    refine Integrable.of_bound
      ((hUc_meas.pow_const 2 |>.div_const 8 |>.exp).stronglyMeasurable.aestronglyMeasurable)
      (Real.exp (C ^ 2 / 8)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (sq_le_sq.mpr ((hUc_bdd ω).trans_eq (abs_of_nonneg hC).symm)) (by norm_num))
  have hle_trim : μ[fun ω ↦ Real.exp (Uc ω * Y ω) | m] ≤ᵐ[μ.trim hm]
      fun ω ↦ Real.exp (Uc ω ^ 2 / 8) := by
    refine ae_le_of_forall_setIntegral_le hint_ce_Uc hint_rhs_Uc fun A hA _ ↦ ?_
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hA,
      ← setIntegral_trim hm (hUc_meas.pow_const 2 |>.div_const 8 |>.exp).stronglyMeasurable hA,
      setIntegral_condExp hm hUcY_int hA]
    exact hUc_setIntegral_le A hA
  have hle_Uc : μ[fun ω ↦ Real.exp (Uc ω * Y ω) | m] ≤ᵐ[μ] fun ω ↦ Real.exp (Uc ω ^ 2 / 8) :=
    ae_le_of_ae_le_trim hle_trim
  have hce_eq : μ[fun ω ↦ Real.exp (U ω * Y ω) | m] =ᵐ[μ]
      μ[fun ω ↦ Real.exp (Uc ω * Y ω) | m] :=
    condExp_congr_ae (hUUc.mono fun ω hω ↦ by simp [hω])
  filter_upwards [hce_eq, hle_Uc, hUUc] with ω h1 h2 h3
  rwa [h1, h3]

/-- Product expectation bound under conditional sub-Gaussian noise: if `X ≥ 0` is `m`-measurable
and integrable, `U` is `m`-measurable with `|U| ≤ C` a.e. (`C ≥ 0`), and `Y` has conditional MGF
bound `exp (t^2 / 8)`, then `X * exp (U * Y)` is integrable and
`∫ X * exp (U * Y) ∂μ ≤ ∫ X * exp (U^2 / 8) ∂μ`. -/
theorem integral_mul_exp_mul_le_of_condExp_exp_bound [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X Y U : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hX_meas : Measurable[m] X) (hX_nonneg : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X μ)
    (hU_meas : Measurable[m] U) (hU_bdd : ∀ᵐ ω ∂μ, |U ω| ≤ C)
    (hY_int : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ)
    (hY_sg : ∀ t : ℝ, μ[fun ω ↦ Real.exp (t * Y ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (t ^ 2 / 8)) :
    Integrable (fun ω ↦ X ω * Real.exp (U ω * Y ω)) μ ∧
      ∫ ω, X ω * Real.exp (U ω * Y ω) ∂μ ≤ ∫ ω, X ω * Real.exp (U ω ^ 2 / 8) ∂μ := by
  have hUY := condExp_exp_mul_le_of_condExp_exp_bound hm hC hU_meas hU_bdd hY_int hY_sg
  have hce_const : μ[fun ω ↦ Real.exp (U ω * Y ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (C ^ 2 / 8) := by
    filter_upwards [hUY.2, hU_bdd] with ω h1 h2
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right
      (sq_le_sq.mpr (h2.trans_eq (abs_of_nonneg hC).symm)) (by norm_num)
  have hXY := integrable_and_integral_mul_le_of_condExp_le hX_nonneg hX_int
    (fun _ ↦ (Real.exp_pos _).le) hUY.1 hm hX_meas hce_const
  refine ⟨hXY.1, ?_⟩
  have hpull : μ[fun ω ↦ X ω * Real.exp (U ω * Y ω) | m] =ᵐ[μ]
      fun ω ↦ X ω * μ[fun ω ↦ Real.exp (U ω * Y ω) | m] ω :=
    condExp_mul_of_aestronglyMeasurable_left
      hX_meas.stronglyMeasurable.aestronglyMeasurable hXY.1 hUY.1
  have hrhs_int : Integrable (fun ω ↦ X ω * Real.exp (U ω ^ 2 / 8)) μ := by
    refine (hX_int.const_mul (Real.exp (C ^ 2 / 8))).mono ?_ ?_
    · exact ((hX_meas.mono hm le_rfl).mul ((hU_meas.mono hm le_rfl).pow_const 2 |>.div_const 8
        |>.exp)).stronglyMeasurable.aestronglyMeasurable
    · filter_upwards [hU_bdd] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg (hX_nonneg ω) (Real.exp_pos _).le),
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hX_nonneg ω)),
        mul_comm (Real.exp (C ^ 2 / 8))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hX_nonneg ω)
      exact div_le_div_of_nonneg_right
        (sq_le_sq.mpr (hω.trans_eq (abs_of_nonneg hC).symm)) (by norm_num)
  calc ∫ ω, X ω * Real.exp (U ω * Y ω) ∂μ
      = ∫ ω, μ[fun ω ↦ X ω * Real.exp (U ω * Y ω) | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, X ω * μ[fun ω ↦ Real.exp (U ω * Y ω) | m] ω ∂μ := integral_congr_ae hpull
    _ ≤ ∫ ω, X ω * Real.exp (U ω ^ 2 / 8) ∂μ := by
      refine integral_mono_ae (integrable_condExp.congr hpull) hrhs_int ?_
      filter_upwards [hUY.2] with ω hω
      exact mul_le_mul_of_nonneg_left hω (hX_nonneg ω)

/-- Exponential moment bound for a sum of conditionally sub-Gaussian noise terms weighted by
bounded `𝒢 k`-measurable coefficients. -/
theorem integral_exp_sum_subgaussian_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    (hℱ𝒢 : ∀ k, ℱ k ≤ 𝒢 k) (h𝒢ℱ : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {ε c : ℕ → Ω → ℝ} (hε_meas : ∀ k, Measurable[ℱ (k + 1)] (ε k))
    (hε_int : ∀ k t, Integrable (fun ω ↦ Real.exp (t * ε k ω)) μ)
    (hε_sg : ∀ k t, μ[fun ω ↦ Real.exp (t * ε k ω) | 𝒢 k] ≤ᵐ[μ] fun _ ↦ Real.exp (t ^ 2 / 8))
    (hc_meas : ∀ k, Measurable[𝒢 k] (c k)) {C : ℝ} (hC : 0 ≤ C)
    (hc_bdd : ∀ k, ∀ᵐ ω ∂μ, |c k ω| ≤ C)
    (n : ℕ) {γ : ℝ} :
    Integrable (fun ω ↦ Real.exp (γ * ∑ k ∈ Finset.range n, c k ω * ε k ω)) μ ∧
      ∫ ω, Real.exp (γ * ∑ k ∈ Finset.range n, c k ω * ε k ω) ∂μ ≤
        Real.exp (γ ^ 2 * C ^ 2 * n / 8) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, Nat.cast_zero]
    exact ⟨integrable_const 1, by simp⟩
  | succ n ih =>
    let X : Ω → ℝ := fun ω ↦ Real.exp (γ * ∑ k ∈ Finset.range n, c k ω * ε k ω)
    have hX_meas : Measurable[𝒢 n] X := by
      refine Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun k hk ↦ ?_))
      have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
      have h1 : Measurable[𝒢 n] (c k) :=
        (hc_meas k).mono ((h𝒢ℱ k).trans ((ℱ.mono hkn).trans (hℱ𝒢 n))) le_rfl
      have h2 : Measurable[𝒢 n] (ε k) :=
        (hε_meas k).mono ((ℱ.mono hkn).trans (hℱ𝒢 n)) le_rfl
      exact h1.mul h2
    have hX_nonneg : ∀ ω, 0 ≤ X ω := fun _ ↦ (Real.exp_pos _).le
    let U : Ω → ℝ := fun ω ↦ γ * c n ω
    have hU_meas : Measurable[𝒢 n] U := (hc_meas n).const_mul γ
    have hU_bdd : ∀ᵐ ω ∂μ, |U ω| ≤ |γ| * C := by
      filter_upwards [hc_bdd n] with ω hω
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg γ)
    have hstep := integral_mul_exp_mul_le_of_condExp_exp_bound ((h𝒢ℱ n).trans (ℱ.le (n + 1)))
      (mul_nonneg (abs_nonneg γ) hC) hX_meas hX_nonneg ih.1 hU_meas hU_bdd (hε_int n) (hε_sg n)
    have hrewrite : (fun ω ↦ Real.exp (γ * ∑ k ∈ Finset.range (n + 1), c k ω * ε k ω)) =
        fun ω ↦ X ω * Real.exp (U ω * ε n ω) := by
      ext ω
      simp only [X, U, Finset.sum_range_succ, mul_add, Real.exp_add]
      ring_nf
    rw [hrewrite]
    refine ⟨hstep.1, hstep.2.trans ?_⟩
    have hU_sq_bdd : ∀ ω, |c n ω| ≤ C → U ω ^ 2 ≤ γ ^ 2 * C ^ 2 := fun ω hω ↦ by
      rw [show U ω ^ 2 = γ ^ 2 * c n ω ^ 2 by simp [U]; ring]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hω.trans_eq (abs_of_nonneg hC).symm))
        (sq_nonneg γ)
    have hpt : ∫ ω, X ω * Real.exp (U ω ^ 2 / 8) ∂μ ≤
        Real.exp (γ ^ 2 * C ^ 2 / 8) * ∫ ω, X ω ∂μ := by
      have hrhs_int : Integrable (fun ω ↦ X ω * Real.exp (U ω ^ 2 / 8)) μ := by
        refine (ih.1.mul_const (Real.exp (γ ^ 2 * C ^ 2 / 8))).mono ?_ ?_
        · exact (((hX_meas.mono ((h𝒢ℱ n).trans (ℱ.le (n + 1))) le_rfl).mul
            ((hU_meas.mono ((h𝒢ℱ n).trans (ℱ.le (n + 1))) le_rfl).pow_const 2
              |>.div_const 8 |>.exp))).stronglyMeasurable.aestronglyMeasurable
        · filter_upwards [hc_bdd n] with ω hω
          rw [Real.norm_of_nonneg (mul_nonneg (hX_nonneg ω) (Real.exp_pos _).le),
            Real.norm_of_nonneg (mul_nonneg (hX_nonneg ω) (Real.exp_pos _).le)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hX_nonneg ω)
          exact div_le_div_of_nonneg_right (hU_sq_bdd ω hω) (by norm_num)
      rw [← integral_const_mul]
      refine integral_mono_ae hrhs_int (ih.1.const_mul _) ?_
      filter_upwards [hc_bdd n] with ω hω
      rw [mul_comm (Real.exp (γ ^ 2 * C ^ 2 / 8))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hX_nonneg ω)
      exact div_le_div_of_nonneg_right (hU_sq_bdd ω hω) (by norm_num)
    refine hpt.trans ?_
    calc Real.exp (γ ^ 2 * C ^ 2 / 8) * ∫ ω, X ω ∂μ
      _ ≤ Real.exp (γ ^ 2 * C ^ 2 / 8) * Real.exp (γ ^ 2 * C ^ 2 * n / 8) :=
          mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le
      _ = Real.exp (γ ^ 2 * C ^ 2 * (↑(n + 1) : ℝ) / 8) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- **Conditional sub-Gaussian tail inequality** (`\label{lemma:subgaussian}`, tail bound):
if `ε k` is `ℱ (k + 1)`-measurable with conditional MGF `≤ exp (t^2 / 8)` given `𝒢 k` and
`c k` is `𝒢 k`-measurable with `|c k| ≤ C` a.s. (`0 < C`), then for all `0 ≤ M` and `1 ≤ T`,
`μ.real {ω | M ≤ ∑ k ∈ range T, c k ω * ε k ω} ≤ exp (-2 * M^2 / (C^2 * T))`. -/
theorem subgaussian_sum_tail [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    (hℱ𝒢 : ∀ k, ℱ k ≤ 𝒢 k) (h𝒢ℱ : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {ε c : ℕ → Ω → ℝ} (hε_meas : ∀ k, Measurable[ℱ (k + 1)] (ε k))
    (hε_int : ∀ k t, Integrable (fun ω ↦ Real.exp (t * ε k ω)) μ)
    (hε_sg : ∀ k t, μ[fun ω ↦ Real.exp (t * ε k ω) | 𝒢 k] ≤ᵐ[μ] fun _ ↦ Real.exp (t ^ 2 / 8))
    (hc_meas : ∀ k, Measurable[𝒢 k] (c k)) {C : ℝ} (hC : 0 < C)
    (hc_bdd : ∀ k, ∀ᵐ ω ∂μ, |c k ω| ≤ C)
    {T : ℕ} (hT : 1 ≤ T) {M : ℝ} (hM : 0 ≤ M) :
    μ.real {ω | M ≤ ∑ k ∈ Finset.range T, c k ω * ε k ω} ≤
      Real.exp (-2 * M ^ 2 / (C ^ 2 * T)) := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero]
    exact measureReal_le_one
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let γ : ℝ := 4 * M / (C ^ 2 * T)
  have hγ : 0 < γ := by positivity
  have hexp := integral_exp_sum_subgaussian_le hℱ𝒢 h𝒢ℱ hε_meas hε_int hε_sg hc_meas hC.le hc_bdd
    T (γ := γ)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hexp.1 (Real.exp (γ * M))
  have hsub : {ω | M ≤ ∑ k ∈ Finset.range T, c k ω * ε k ω} ⊆
      {ω | Real.exp (γ * M) ≤ Real.exp (γ * ∑ k ∈ Finset.range T, c k ω * ε k ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hγ.le)
  have hmeas_le : Real.exp (γ * M) * μ.real {ω | M ≤ ∑ k ∈ Finset.range T, c k ω * ε k ω} ≤
      Real.exp (γ ^ 2 * C ^ 2 * T / 8) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hexp.2)
  have hdiv : μ.real {ω | M ≤ ∑ k ∈ Finset.range T, c k ω * ε k ω} ≤
      Real.exp (γ ^ 2 * C ^ 2 * T / 8 - γ * M) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmeas_le
  refine hdiv.trans_eq ?_
  congr 1
  dsimp only [γ]
  field_simp [hC.ne', hT_pos.ne']
  ring

/-- **Conditional sub-Gaussian high-probability bound** (`\label{lemma:subgaussian}`, quantile
form): for any `δ ∈ (0, 1)`, with probability at least `1 - δ`,
`∑ k ∈ range T, c k ω * ε k ω ≤ C * sqrt (T / 2 * log (1 / δ))`. -/
theorem subgaussian_sum_high_prob [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    (hℱ𝒢 : ∀ k, ℱ k ≤ 𝒢 k) (h𝒢ℱ : ∀ k, 𝒢 k ≤ ℱ (k + 1))
    {ε c : ℕ → Ω → ℝ} (hε_meas : ∀ k, Measurable[ℱ (k + 1)] (ε k))
    (hε_int : ∀ k t, Integrable (fun ω ↦ Real.exp (t * ε k ω)) μ)
    (hε_sg : ∀ k t, μ[fun ω ↦ Real.exp (t * ε k ω) | 𝒢 k] ≤ᵐ[μ] fun _ ↦ Real.exp (t ^ 2 / 8))
    (hc_meas : ∀ k, Measurable[𝒢 k] (c k)) {C : ℝ} (hC : 0 < C)
    (hc_bdd : ∀ k, ∀ᵐ ω ∂μ, |c k ω| ≤ C)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | ∑ k ∈ Finset.range T, c k ω * ε k ω ≤
      C * Real.sqrt ((T : ℝ) / 2 * Real.log (1 / δ))} := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  let M : ℝ := C * Real.sqrt ((T : ℝ) / 2 * Real.log (1 / δ))
  have hM : 0 ≤ M := by positivity
  have htail := subgaussian_sum_tail hℱ𝒢 h𝒢ℱ hε_meas hε_int hε_sg hc_meas hC hc_bdd hT hM
  have hexp_eq : Real.exp (-2 * M ^ 2 / (C ^ 2 * T)) = δ := by
    have hsq : M ^ 2 = C ^ 2 * ((T : ℝ) / 2 * Real.log (1 / δ)) := by
      dsimp only [M]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq]
    have harg : -2 * (C ^ 2 * ((T : ℝ) / 2 * Real.log (1 / δ))) / (C ^ 2 * T) =
        -Real.log (1 / δ) := by
      field_simp [hC.ne', hT_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0)]
    simp
  rw [hexp_eq] at htail
  have hmeas_sum : Measurable (fun ω ↦ ∑ k ∈ Finset.range T, c k ω * ε k ω) :=
    Finset.measurable_sum _ fun k _ ↦
      ((hc_meas k).mono ((h𝒢ℱ k).trans (ℱ.le (k + 1))) le_rfl).mul
        ((hε_meas k).mono (ℱ.le (k + 1)) le_rfl)
  have hset_meas : MeasurableSet {ω | ∑ k ∈ Finset.range T, c k ω * ε k ω ≤ M} :=
    hmeas_sum measurableSet_Iic
  have hcompl_sub : {ω | ∑ k ∈ Finset.range T, c k ω * ε k ω ≤ M}ᶜ ⊆
      {ω | M ≤ ∑ k ∈ Finset.range T, c k ω * ε k ω} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hω.le
  have hcompl := measureReal_compl hset_meas (μ := μ)
  simp only [probReal_univ] at hcompl
  linarith [measureReal_mono hcompl_sub (μ := μ)]

end SubGaussianMartingale

/-! ### Cauchy–Schwarz and conditional Hoeffding inequalities -/

section CauchySchwarzAndHoeffding

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Conditional Cauchy–Schwarz inequality for `L²`-integrable random variables:
`μ[U * V | m] ≤ᵐ[μ] fun ω ↦ Real.sqrt (μ[U^2 | m] ω) * Real.sqrt (μ[V^2 | m] ω)`. -/
theorem condExp_mul_le_sqrt_mul_sqrt
    {U V : Ω → ℝ} (hU_nonneg : ∀ ω, 0 ≤ U ω) (hV_nonneg : ∀ ω, 0 ≤ V ω)
    (hU2_int : Integrable (fun ω ↦ U ω ^ 2) μ) (hV2_int : Integrable (fun ω ↦ V ω ^ 2) μ)
    (hUV_meas : AEStronglyMeasurable (fun ω ↦ U ω * V ω) μ)
    {m : MeasurableSpace Ω} :
    Integrable (fun ω ↦ U ω * V ω) μ ∧
      μ[fun ω ↦ U ω * V ω | m] ≤ᵐ[μ]
        fun ω ↦ Real.sqrt (μ[fun ω ↦ U ω ^ 2 | m] ω) *
          Real.sqrt (μ[fun ω ↦ V ω ^ 2 | m] ω) := by
  have hUV_int : Integrable (fun ω ↦ U ω * V ω) μ := by
    refine ((hU2_int.add hV2_int).div_const 2).mono hUV_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hU_nonneg ω) (hV_nonneg ω)),
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        zero_le_two)]
    simp only [Pi.add_apply]
    linarith [sq_nonneg (U ω - V ω)]
  refine ⟨hUV_int, ?_⟩
  have hU2_nonneg : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω ↦ U ω ^ 2 | m] :=
    condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hV2_nonneg : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω ↦ V ω ^ 2 | m] :=
    condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hUV_nonneg : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω ↦ U ω * V ω | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ mul_nonneg (hU_nonneg ω) (hV_nonneg ω))
  have hq_all : ∀ q : {q : ℚ // 0 < q},
      (fun ω ↦ 2 * μ[fun ω ↦ U ω * V ω | m] ω) ≤ᵐ[μ]
        fun ω ↦ (q.1 : ℝ) * μ[fun ω ↦ U ω ^ 2 | m] ω +
          (q.1 : ℝ)⁻¹ * μ[fun ω ↦ V ω ^ 2 | m] ω := by
    rintro ⟨q, hq⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    have hpt : ∀ ω, 2 * (U ω * V ω) ≤ (q : ℝ) * U ω ^ 2 + (q : ℝ)⁻¹ * V ω ^ 2 := fun ω ↦ by
      have hsq : 0 ≤ (q : ℝ)⁻¹ * ((q : ℝ) * U ω - V ω) ^ 2 := by positivity
      have hexp : (q : ℝ)⁻¹ * ((q : ℝ) * U ω - V ω) ^ 2 =
          (q : ℝ) * U ω ^ 2 + (q : ℝ)⁻¹ * V ω ^ 2 - 2 * (U ω * V ω) := by
        field_simp [hq_pos.ne']
        ring
      linarith
    have hmono := condExp_mono (m := m) (hUV_int.const_mul 2)
      ((hU2_int.const_mul (q : ℝ)).add (hV2_int.const_mul (q : ℝ)⁻¹)) (ae_of_all _ hpt)
    have h1 := condExp_smul (m := m) (μ := μ) (2 : ℝ) (fun ω ↦ U ω * V ω)
    have h2 := condExp_add (hU2_int.const_mul (q : ℝ)) (hV2_int.const_mul (q : ℝ)⁻¹) m
    have h3 := condExp_smul (m := m) (μ := μ) (q : ℝ) (fun ω ↦ U ω ^ 2)
    have h4 := condExp_smul (m := m) (μ := μ) (q : ℝ)⁻¹ (fun ω ↦ V ω ^ 2)
    filter_upwards [hmono, h1, h2, h3, h4] with ω hm' h1' h2' h3' h4'
    simp only [Pi.smul_def, Pi.smul_apply, smul_eq_mul] at h1' h3' h4'
    simp only [Pi.add_apply] at h2'
    linarith
  have hae_q : ∀ᵐ ω ∂μ, ∀ q : ℚ, 0 < q →
      2 * μ[fun ω ↦ U ω * V ω | m] ω ≤
        (q : ℝ) * μ[fun ω ↦ U ω ^ 2 | m] ω + (q : ℝ)⁻¹ * μ[fun ω ↦ V ω ^ 2 | m] ω := by
    have h := ae_all_iff.mpr hq_all
    filter_upwards [h] with ω hω q hq
    exact hω ⟨q, hq⟩
  filter_upwards [hU2_nonneg, hV2_nonneg, hUV_nonneg, hae_q] with ω ha hb hc hq
  simp only [Pi.zero_apply] at ha hb hc
  set a : ℝ := μ[fun ω ↦ U ω ^ 2 | m] ω
  set b : ℝ := μ[fun ω ↦ V ω ^ 2 | m] ω
  set c : ℝ := μ[fun ω ↦ U ω * V ω | m] ω
  rw [← Real.sqrt_mul ha]
  suffices h2c : 2 * c ≤ 2 * Real.sqrt (a * b) by linarith
  rcases ha.eq_or_lt with ha0 | ha_pos
  · rw [← ha0, zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (b / (2 * c))
    have hle := hq (n + 1 : ℕ) (by positivity)
    rw [← ha0, mul_zero, zero_add] at hle
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast at hle
    rw [inv_mul_eq_div, le_div_iff₀ hpos_n] at hle
    have hbn : b < (2 * c) * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hlt).mp (hn.trans (by linarith : (n : ℝ) < (n : ℝ) + 1))
      linarith
    linarith
  rcases hb.eq_or_lt with hb0 | hb_pos
  · rw [← hb0, mul_zero, Real.sqrt_zero, mul_zero]
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (a / (2 * c))
    have hle := hq (1 / ((n : ℚ) + 1)) (by positivity)
    rw [← hb0, mul_zero, add_zero] at hle
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast at hle
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos_n] at hle
    have han : a < (2 * c) * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hlt).mp (hn.trans (by linarith : (n : ℝ) < (n : ℝ) + 1))
      linarith
    linarith
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let t₀ : ℝ := Real.sqrt (b / a)
  have ht₀ : 0 < t₀ := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
  have hcont : ContinuousAt (fun t : ℝ ↦ t * a + t⁻¹ * b) t₀ :=
    (continuousAt_id.mul continuousAt_const).add
      ((continuousAt_inv₀ ht₀.ne').mul continuousAt_const)
  have hval : t₀ * a + t₀⁻¹ * b = 2 * Real.sqrt (a * b) := by
    have h1 : t₀ * a = Real.sqrt (a * b) := by
      calc t₀ * a = Real.sqrt (b / a) * (Real.sqrt a * Real.sqrt a) := by
            rw [Real.mul_self_sqrt ha]
        _ = (Real.sqrt (b / a) * Real.sqrt a) * Real.sqrt a := by ring
        _ = Real.sqrt b * Real.sqrt a := by
            rw [← Real.sqrt_mul (div_nonneg hb ha), div_mul_cancel₀ _ ha_pos.ne']
        _ = Real.sqrt (a * b) := by rw [← Real.sqrt_mul hb, mul_comm b a]
    have h2 : t₀⁻¹ * b = Real.sqrt (a * b) := by
      calc t₀⁻¹ * b = (Real.sqrt a / Real.sqrt b) * (Real.sqrt b * Real.sqrt b) := by
            rw [show t₀ = Real.sqrt b / Real.sqrt a from Real.sqrt_div hb a, inv_div,
              Real.mul_self_sqrt hb]
        _ = Real.sqrt a * Real.sqrt b := by
            field_simp [(Real.sqrt_pos.mpr hb_pos).ne']
        _ = Real.sqrt (a * b) := by rw [← Real.sqrt_mul ha]
    linarith
  have hev := hcont.tendsto.eventually
    (gt_mem_nhds (show t₀ * a + t₀⁻¹ * b < 2 * Real.sqrt (a * b) + ε by linarith))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show max (t₀ / 2) (t₀ - δ) < t₀ from
    max_lt (by linarith) (by linarith))
  have hq_pos : (0 : ℚ) < q := by
    have : 0 < (q : ℝ) := lt_trans (half_pos ht₀) ((le_max_left _ _).trans_lt hq_lo)
    exact Rat.cast_pos.mp this
  have hq_dist : dist (q : ℝ) t₀ < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [(le_max_right (t₀ / 2) (t₀ - δ)).trans_lt hq_lo]
  exact (hq q hq_pos).trans_lt (hδ hq_dist)

/-- Unconditional probability-measure Cauchy–Schwarz inequality:
`∫ x, U x * V x ∂P ≤ Real.sqrt (∫ x, U x ^ 2 ∂P) * Real.sqrt (∫ x, V x ^ 2 ∂P)`. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {U V : α → ℝ} (hU_nonneg : ∀ x, 0 ≤ U x) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hU2_int : Integrable (fun x ↦ U x ^ 2) P) (hV2_int : Integrable (fun x ↦ V x ^ 2) P)
    (hUV_meas : AEStronglyMeasurable (fun x ↦ U x * V x) P) :
    Integrable (fun x ↦ U x * V x) P ∧
      ∫ x, U x * V x ∂P ≤ Real.sqrt (∫ x, U x ^ 2 ∂P) * Real.sqrt (∫ x, V x ^ 2 ∂P) := by
  have hce := condExp_mul_le_sqrt_mul_sqrt (μ := P) hU_nonneg hV_nonneg
    hU2_int hV2_int hUV_meas (m := ⊥)
  refine ⟨hce.1, ?_⟩
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  have hbot : ∀ f : α → ℝ, Integrable f P →
      P[f | ⊥] =ᵐ[P] fun _ ↦ (P Set.univ).toReal⁻¹ * ∫ x, f x ∂P :=
    fun f hf ↦ by
      refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le hf (fun _ _ _ ↦ integrableOn_const)
        (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · have hPpos : 0 < (P Set.univ).toReal :=
          ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hP0) (measure_ne_top P _)
        rw [setIntegral_univ, setIntegral_univ, integral_const, smul_eq_mul, Measure.real,
          ← mul_assoc, mul_inv_cancel₀ hPpos.ne', one_mul]
  have h1 := hbot _ hce.1
  have h2 := hbot _ hU2_int
  have h3 := hbot _ hV2_int
  have hP_pos : 0 < (P Set.univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hP0) (measure_ne_top P _)
  have : NeZero P := ⟨hP0⟩
  obtain ⟨x, hx⟩ := (hce.2.and (h1.and (h2.and h3))).exists
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  dsimp only at hx1 hx2 hx3 hx4
  have hle : (P Set.univ).toReal⁻¹ * ∫ z, U z * V z ∂P ≤
      Real.sqrt ((P Set.univ).toReal⁻¹ * ∫ z, U z ^ 2 ∂P) *
        Real.sqrt ((P Set.univ).toReal⁻¹ * ∫ z, V z ^ 2 ∂P) := by
    rw [← hx2, ← hx3, ← hx4]
    exact hx1
  rw [Real.sqrt_mul (inv_nonneg.mpr hP_pos.le), Real.sqrt_mul (inv_nonneg.mpr hP_pos.le),
    show Real.sqrt (P Set.univ).toReal⁻¹ * Real.sqrt (∫ z, U z ^ 2 ∂P) *
        (Real.sqrt (P Set.univ).toReal⁻¹ * Real.sqrt (∫ z, V z ^ 2 ∂P)) =
      (P Set.univ).toReal⁻¹ *
        (Real.sqrt (∫ z, U z ^ 2 ∂P) * Real.sqrt (∫ z, V z ^ 2 ∂P)) by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (inv_nonneg.mpr hP_pos.le)]] at hle
  exact le_of_mul_le_mul_left hle (inv_pos.mpr hP_pos)

/-- Double-expectation conditional Hoeffding lemma:
if `p ω` is a probability measure on `α` for each `ω`, and `G ω a ∈ [a₀, b₀]` (`a₀ < b₀`) with
`ω ↦ ∫ a, exp (r * G ω a) ∂(p ω)` and `ω ↦ ∫ a, G ω a ∂(p ω)` integrable under `μ`, then
`μ[fun ω ↦ ∫ a, exp (r * G ω a) ∂(p ω) | m] ≤ᵐ[μ]` is bounded by
`fun ω ↦ exp (r * μ[fun ω ↦ ∫ a, G ω a ∂(p ω) | m] ω + r ^ 2 * (b₀ - a₀) ^ 2 / 8)`. -/
theorem condExp_integral_exp_mul_le_of_mem_Icc [IsProbabilityMeasure μ] {α : Type*}
    [MeasurableSpace α] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (p : Ω → Measure α)
    (hp : ∀ ω, IsProbabilityMeasure (p ω)) (G : Ω → α → ℝ) {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hG_meas : ∀ ω, Measurable (G ω)) (hG_mem : ∀ ω a, G ω a ∈ Set.Icc a₀ b₀)
    (hint_exp : ∀ r : ℝ, Integrable (fun ω ↦ ∫ a, Real.exp (r * G ω a) ∂(p ω)) μ)
    (hint_G : Integrable (fun ω ↦ ∫ a, G ω a ∂(p ω)) μ) (r : ℝ) :
    μ[fun ω ↦ ∫ a, Real.exp (r * G ω a) ∂(p ω) | m] ≤ᵐ[μ]
      fun ω ↦ Real.exp (r * μ[fun ω ↦ ∫ a, G ω a ∂(p ω) | m] ω +
        r ^ 2 * (b₀ - a₀) ^ 2 / 8) := by
  let c₀ : ℝ := (b₀ * Real.exp (r * a₀) - a₀ * Real.exp (r * b₀)) / (b₀ - a₀)
  let c₁ : ℝ := (Real.exp (r * b₀) - Real.exp (r * a₀)) / (b₀ - a₀)
  let M : Ω → ℝ := fun ω ↦ ∫ a, G ω a ∂(p ω)
  have hM_mem : ∀ ω, M ω ∈ Set.Icc a₀ b₀ := fun ω ↦ by
    have := hp ω
    have hGi : Integrable (G ω) (p ω) :=
      Integrable.of_mem_Icc a₀ b₀ (hG_meas ω).aemeasurable (ae_of_all _ (hG_mem ω))
    constructor
    · exact (integral_mono (integrable_const a₀) hGi fun a ↦ (hG_mem ω a).1).trans_eq'
        (by simp [measureReal_def])
    · exact (integral_mono hGi (integrable_const b₀) fun a ↦ (hG_mem ω a).2).trans_eq
        (by simp [measureReal_def])
  have hpt : ∀ ω, ∫ a, Real.exp (r * G ω a) ∂(p ω) ≤ c₀ + c₁ * M ω := fun ω ↦ by
    have := hp ω
    have hGi : Integrable (G ω) (p ω) :=
      Integrable.of_mem_Icc a₀ b₀ (hG_meas ω).aemeasurable (ae_of_all _ (hG_mem ω))
    have hEi : Integrable (fun a ↦ Real.exp (r * G ω a)) (p ω) :=
      ProbabilityTheory.integrable_exp_mul_of_mem_Icc (hG_meas ω).aemeasurable
        (ae_of_all _ (hG_mem ω))
    have hmono : ∫ a, Real.exp (r * G ω a) ∂(p ω) ≤
        ∫ a, (c₀ + c₁ * G ω a) ∂(p ω) :=
      integral_mono hEi ((integrable_const c₀).add (hGi.const_mul c₁)) fun a ↦
        Real.exp_mul_le_add_mul hab (hG_mem ω a) r
    refine hmono.trans_eq ?_
    rw [integral_add (integrable_const c₀) (hGi.const_mul c₁), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul]
  have h1 := condExp_mono (m := m) (hint_exp r) ((integrable_const c₀).add (hint_G.const_mul c₁))
    (ae_of_all _ hpt)
  have h2 := condExp_add (integrable_const c₀) (hint_G.const_mul c₁) m
  have h3 := condExp_smul (m := m) (μ := μ) c₁ M
  rw [condExp_const hm] at h2
  have hlo : (fun _ ↦ a₀) ≤ᵐ[μ] μ[M | m] := by
    simpa [condExp_const hm] using
      condExp_mono (m := m) (integrable_const a₀) hint_G (ae_of_all _ fun ω ↦ (hM_mem ω).1)
  have hhi : μ[M | m] ≤ᵐ[μ] fun _ ↦ b₀ := by
    simpa [condExp_const hm] using
      condExp_mono (m := m) hint_G (integrable_const b₀) (ae_of_all _ fun ω ↦ (hM_mem ω).2)
  filter_upwards [h1, h2, h3, hlo, hhi] with ω h1' h2' h3' hlo' hhi'
  simp only [Pi.smul_def, Pi.smul_apply, smul_eq_mul] at h3'
  simp only [Pi.add_apply] at h2'
  have hlin : μ[fun ω ↦ ∫ a, Real.exp (r * G ω a) ∂(p ω) | m] ω ≤ c₀ + c₁ * μ[M | m] ω :=
    h1'.trans_eq (by rw [h2', h3'])
  refine hlin.trans ?_
  have hba : 0 < b₀ - a₀ := sub_pos.mpr hab
  set a' : ℝ := a₀ - μ[M | m] ω
  set b' : ℝ := b₀ - μ[M | m] ω
  have ha' : a' ≤ 0 := sub_nonpos.mpr hlo'
  have hb' : 0 ≤ b' := sub_nonneg.mpr hhi'
  have hab' : a' < b' := sub_lt_sub_right hab _
  have hba' : b' - a' = b₀ - a₀ := by dsimp only [a', b']; ring
  let ν : Measure ℝ :=
    ENNReal.ofReal (b' / (b' - a')) • Measure.dirac a' +
      ENNReal.ofReal (-a' / (b' - a')) • Measure.dirac b'
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (div_nonneg hb' (sub_nonneg.mpr hab'.le))
      (div_nonneg (neg_nonneg.mpr ha') (sub_nonneg.mpr hab'.le)),
      ← add_div, ← sub_eq_add_neg b' a', div_self (sub_ne_zero.mpr hab'.ne'), ENNReal.ofReal_one]
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Icc a' b' := by
    rw [ae_iff]
    dsimp only [ν]
    simp [add_apply, smul_apply, Measure.dirac_apply, hab'.le]
  have hν_mean : ∫ x, x ∂ν = 0 := by
    have := hν_prob
    dsimp only [ν]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_dirac,
      integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (div_nonneg hb' (sub_nonneg.mpr hab'.le)),
      ENNReal.toReal_ofReal (div_nonneg (neg_nonneg.mpr ha') (sub_nonneg.mpr hab'.le)),
      smul_eq_mul, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hab'.ne]
    ring
  have hmgf := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    aemeasurable_id hν_ae hν_mean).mgf_le r
  have hmgf_val : mgf id ν r =
      (b' * Real.exp (r * a') - a' * Real.exp (r * b')) / (b' - a') := by
    have := hν_prob
    simp only [mgf, id_eq]
    dsimp only [ν]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_dirac,
      integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (div_nonneg hb' (sub_nonneg.mpr hab'.le)),
      ENNReal.toReal_ofReal (div_nonneg (neg_nonneg.mpr ha') (sub_nonneg.mpr hab'.le)),
      smul_eq_mul, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hab'.ne]
    ring
  rw [hmgf_val, hba'] at hmgf
  push_cast at hmgf
  rw [Real.norm_eq_abs, abs_of_pos hba] at hmgf
  have h1e : Real.exp (r * μ[M | m] ω) * Real.exp (r * a') = Real.exp (r * a₀) := by
    rw [← Real.exp_add]; congr 1; dsimp only [a']; ring
  have h2e : Real.exp (r * μ[M | m] ω) * Real.exp (r * b') = Real.exp (r * b₀) := by
    rw [← Real.exp_add]; congr 1; dsimp only [b']; ring
  have hfac : c₀ + c₁ * μ[M | m] ω = Real.exp (r * μ[M | m] ω) *
      ((b' * Real.exp (r * a') - a' * Real.exp (r * b')) / (b₀ - a₀)) := by
    dsimp only [c₀, c₁, a', b']
    rw [← h1e, ← h2e]
    field_simp [hba.ne']
    ring
  rw [hfac, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (hmgf.trans_eq ?_) (Real.exp_pos _).le
  congr 1
  ring

end CauchySchwarzAndHoeffding

end Papers.arxiv_2610_19513

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Gamma Constant Bound and Power-Exponential Integrals for PPR (`arXiv:2607.03392`)

Proves the two analytic identities powering the first-principles proof of exact PPR sampling and
Liu et al. (2024) Theorem 4.3 (`thm:approximate_ppr_properties`, `main.tex:944, 1049`):

## Main definitions

- `Papers.arxiv_2607_03392.pprGammaConst`: the Gamma-ratio constant
  `Γ(1 + s) Γ(1 - (1 + s) / α) / Γ(1 - 1 / α)^(1 + s)` with `s = min((α - 1) / 2, 1)`.

## Main results

- `one_add_pprGammaConst_le`: uniform bound `1 + pprGammaConst α ≤ 3.56` for all `α > 1`.
- `lintegral_one_sub_expNeg_rpow`: exact evaluation
  `∫⁻ t in Ioi 0, (1 - exp(-c t^(-α))) = c^(1/α) Γ(1 - 1/α)` for `α > 1` and `c ≥ 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_03392

/-! ### Section 1: Uniform Gamma-Ratio Bound (`≤ 3.56`) -/

/-- The Gamma-ratio constant appearing in the `s`-th moment bound for exact PPR (`α > 1`,
`s = min ((α - 1) / 2) 1`). -/
@[expose] def pprGammaConst (α : ℝ) : ℝ :=
  let s := min ((α - 1) / 2) 1
  Real.Gamma (1 + s) * Real.Gamma (1 - (1 + s) / α) /
    Real.Gamma (1 - 1 / α) ^ (1 + s)

/-- Positivity of `pprGammaConst α` for all `α > 1`. -/
theorem pprGammaConst_pos {α : ℝ} (hα : 1 < α) : 0 < pprGammaConst α := by
  unfold pprGammaConst
  dsimp only
  set s : ℝ := min ((α - 1) / 2) 1
  have hs0 : 0 < s := lt_min (by linarith) zero_lt_one
  have hs_half : s ≤ (α - 1) / 2 := min_le_left _ _
  have h1sα : 0 < 1 - (1 + s) / α := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have h1α : 0 < 1 - 1 / α := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hα
  have hG1 : 0 < Real.Gamma (1 + s) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 - (1 + s) / α) := Real.Gamma_pos_of_pos h1sα
  have hG3 : 0 < Real.Gamma (1 - 1 / α) := Real.Gamma_pos_of_pos h1α
  positivity

/-- Multiplicative form of `pprGammaConst α` for `α > 1`. -/
theorem pprGammaConst_mul_gamma_rpow {α : ℝ} (hα : 1 < α) :
    let s := min ((α - 1) / 2) 1
    pprGammaConst α * Real.Gamma (1 - 1 / α) ^ (1 + s) =
      Real.Gamma (1 + s) * Real.Gamma (1 - (1 + s) / α) := by
  intro s
  unfold pprGammaConst
  dsimp only
  have h1α : 0 < 1 - 1 / α := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hα
  have hG3 : 0 < Real.Gamma (1 - 1 / α) := Real.Gamma_pos_of_pos h1α
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hG3 _).ne'

private lemma gamma_le_one_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.Gamma x ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
    (show 0 ≤ 2 - x by linarith) (show 0 ≤ x - 1 by linarith) (by ring)
  have hx : (2 - x) • (1 : ℝ) + (x - 1) • (2 : ℝ) = x := by simp only [smul_eq_mul]; ring
  rw [hx] at hconv
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one] at hconv
  linarith

private lemma gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

private lemma sqrt_pi_ge : (177 : ℝ) / 100 ≤ Real.sqrt Real.pi := by
  have hpi : ((177 : ℝ) / 100) ^ 2 ≤ Real.pi := by
    have h := Real.pi_gt_d2
    norm_num at h ⊢
    linarith
  calc
    (177 : ℝ) / 100 = Real.sqrt (((177 : ℝ) / 100) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt hpi

private lemma gamma_ge_tangent_one {x : ℝ} (hx1 : 1 ≤ x) :
    1 - Real.eulerMascheroniConstant * (x - 1) ≤ Real.Gamma x := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have h1 : Real.Gamma x = ∫ t : ℝ, t ^ (x - 1) ∂expMeasure 1 := by
    have h := TauCeti.Probability.integral_rpow_expMeasure (r := 1) one_pos
      (q := x - 1) (by linarith)
    simpa [add_sub_cancel] using h.symm
  have hint_rpow : Integrable (fun t : ℝ ↦ t ^ (x - 1)) (expMeasure 1) :=
    (TauCeti.Probability.integrable_rpow_expMeasure_iff one_pos (x - 1)).mpr (by linarith)
  have hint_rhs : Integrable (fun t : ℝ ↦ 1 + (x - 1) * Real.log t) (expMeasure 1) :=
    (integrable_const _).add ((TauCeti.Probability.integrable_log_expMeasure one_pos).const_mul _)
  have hmono : ∫ t : ℝ, (1 + (x - 1) * Real.log t) ∂expMeasure 1 ≤
      ∫ t : ℝ, t ^ (x - 1) ∂expMeasure 1 := by
    refine integral_mono_ae hint_rhs hint_rpow ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with t ht
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) (x - 1)]
    linarith [Real.add_one_le_exp ((x - 1) * Real.log t)]
  have hval : ∫ t : ℝ, (1 + (x - 1) * Real.log t) ∂expMeasure 1 =
      1 - Real.eulerMascheroniConstant * (x - 1) := by
    rw [integral_add (integrable_const _)
        ((TauCeti.Probability.integrable_log_expMeasure one_pos).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      TauCeti.Probability.integral_log_expMeasure one_pos, Real.log_one]
    ring
  linarith

private lemma gamma_ge_tangent_two {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    1 - (2 - x) * Real.log 2 ≤ Real.Gamma x := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have h1 : Real.Gamma x = ∫ t : ℝ, t ^ (x - 1) ∂expMeasure 1 := by
    have h := TauCeti.Probability.integral_rpow_expMeasure (r := 1) one_pos
      (q := x - 1) (by linarith)
    simpa [add_sub_cancel] using h.symm
  have hint_rpow : Integrable (fun t : ℝ ↦ t ^ (x - 1)) (expMeasure 1) :=
    (TauCeti.Probability.integrable_rpow_expMeasure_iff one_pos (x - 1)).mpr (by linarith)
  have hint_t : Integrable (fun t : ℝ ↦ t) (expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
  have hint_t2 : Integrable (fun t : ℝ ↦ t ^ 2) (expMeasure 1) :=
    TauCeti.Probability.integrable_pow_expMeasure one_pos 2
  have hint_inner : Integrable (fun t : ℝ ↦ t ^ 2 / 2 - t + Real.log 2 * t) (expMeasure 1) :=
    ((hint_t2.div_const 2).sub hint_t).add (hint_t.const_mul (Real.log 2))
  have hint_rhs : Integrable
      (fun t : ℝ ↦ t + (x - 2) * (t ^ 2 / 2 - t + Real.log 2 * t)) (expMeasure 1) :=
    hint_t.add (hint_inner.const_mul (x - 2))
  have hmono : ∫ t : ℝ, (t + (x - 2) * (t ^ 2 / 2 - t + Real.log 2 * t)) ∂expMeasure 1 ≤
      ∫ t : ℝ, t ^ (x - 1) ∂expMeasure 1 := by
    refine integral_mono_ae hint_rhs hint_rpow ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with t ht
    have hsplit : t ^ (x - 1) = t * Real.exp ((x - 2) * Real.log t) := by
      rw [show x - 1 = 1 + (x - 2) by ring, Real.rpow_add ht, Real.rpow_one,
        Real.rpow_def_of_pos ht, mul_comm (Real.log t) (x - 2)]
    have hexp : 1 + (x - 2) * Real.log t ≤ Real.exp ((x - 2) * Real.log t) := by
      linarith [Real.add_one_le_exp ((x - 2) * Real.log t)]
    have hlog : Real.log t ≤ t / 2 - 1 + Real.log 2 := by
      have hdiv : Real.log (t / 2) ≤ t / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div ht.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hdiv
      linarith
    have hx2' : x - 2 ≤ 0 := by linarith
    have hmul1 : t * (1 + (x - 2) * Real.log t) ≤ t * Real.exp ((x - 2) * Real.log t) :=
      mul_le_mul_of_nonneg_left hexp ht.le
    have hmul2 : (x - 2) * (t / 2 - 1 + Real.log 2) ≤ (x - 2) * Real.log t :=
      mul_le_mul_of_nonpos_left hlog hx2'
    rw [hsplit]
    nlinarith
  have hval : ∫ t : ℝ, (t + (x - 2) * (t ^ 2 / 2 - t + Real.log 2 * t)) ∂expMeasure 1 =
      1 - (2 - x) * Real.log 2 := by
    have h1t : ∫ t : ℝ, t ∂expMeasure 1 = 1 := by
      have h := TauCeti.Probability.integral_id_expMeasure one_pos
      simpa only [inv_one] using h
    have h2t : ∫ t : ℝ, t ^ 2 ∂expMeasure 1 = 2 := by
      have h := TauCeti.Probability.integral_sq_expMeasure one_pos
      simpa only [one_pow, div_one] using h
    have hinner_val : ∫ t : ℝ, (t ^ 2 / 2 - t + Real.log 2 * t) ∂expMeasure 1 = Real.log 2 := by
      rw [integral_add (f := fun t ↦ t ^ 2 / 2 - t) (g := fun t ↦ Real.log 2 * t)
            ((hint_t2.div_const 2).sub hint_t) (hint_t.const_mul (Real.log 2)),
        integral_sub (f := fun t ↦ t ^ 2 / 2) (g := fun t ↦ t) (hint_t2.div_const 2) hint_t,
        integral_div, integral_const_mul, h1t, h2t]
      ring
    rw [integral_add hint_t (hint_inner.const_mul (x - 2)), integral_const_mul, h1t, hinner_val]
    ring
  linarith

private lemma four_fifths_le_gamma_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    (4 : ℝ) / 5 ≤ Real.Gamma x := by
  by_cases h1 : x ≤ 13 / 10
  · have hg := gamma_ge_tangent_one hx1
    have hgam := Real.eulerMascheroniConstant_lt_two_thirds
    nlinarith
  push Not at h1
  by_cases h2 : x ≤ 3 / 2
  · have hconv := Real.convexOn_Gamma.2
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
      (show 0 ≤ (1 / 2 : ℝ) / (2 - x) by positivity)
      (show 0 ≤ (3 / 2 - x) / (2 - x) by exact div_nonneg (by linarith) (by linarith))
      (by field_simp [show 2 - x ≠ 0 by linarith]; ring)
    have hcomb : ((1 / 2 : ℝ) / (2 - x)) • x + ((3 / 2 - x) / (2 - x)) • (2 : ℝ) = 3 / 2 := by
      simp only [smul_eq_mul]
      field_simp [show 2 - x ≠ 0 by linarith]
      ring
    rw [hcomb, gamma_three_halves, Real.Gamma_two] at hconv
    simp only [smul_eq_mul, mul_one] at hconv
    have h2x : 0 < 2 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_left hconv h2x.le
    have hlhs : (2 - x) * (Real.sqrt Real.pi / 2) ≤ (1 / 2) * Real.Gamma x + (3 / 2 - x) := by
      have hrhs : (2 - x) * ((1 / 2) / (2 - x) * Real.Gamma x + (3 / 2 - x) / (2 - x)) =
          (1 / 2) * Real.Gamma x + (3 / 2 - x) := by
        field_simp [h2x.ne']
      linarith
    have hpi := sqrt_pi_ge
    nlinarith
  push Not at h2
  by_cases h3 : x ≤ 172 / 100
  · have hconv := Real.convexOn_Gamma.2
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x))
      (show 0 ≤ (x - 3 / 2) / (x - 1) by exact div_nonneg (by linarith) (by linarith))
      (show 0 ≤ (1 / 2 : ℝ) / (x - 1) by positivity)
      (by field_simp [show x - 1 ≠ 0 by linarith]; ring)
    have hcomb : ((x - 3 / 2) / (x - 1)) • (1 : ℝ) + ((1 / 2 : ℝ) / (x - 1)) • x = 3 / 2 := by
      simp only [smul_eq_mul]
      field_simp [show x - 1 ≠ 0 by linarith]
      ring
    rw [hcomb, gamma_three_halves, Real.Gamma_one] at hconv
    simp only [smul_eq_mul, mul_one] at hconv
    have hx1' : 0 < x - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hconv hx1'.le
    have hlhs : (x - 1) * (Real.sqrt Real.pi / 2) ≤ (x - 3 / 2) + (1 / 2) * Real.Gamma x := by
      have hrhs : (x - 1) * ((x - 3 / 2) / (x - 1) + (1 / 2) / (x - 1) * Real.Gamma x) =
          (x - 3 / 2) + (1 / 2) * Real.Gamma x := by
        field_simp [hx1'.ne']
      linarith
    have hpi := sqrt_pi_ge
    nlinarith
  push Not at h3
  have hg := gamma_ge_tangent_two hx1 hx2
  have hlog2 : Real.log 2 < 7 / 10 := by
    have h := Real.log_two_lt_d9
    linarith
  nlinarith

/-- Uniform Gamma-ratio bound `1 + pprGammaConst α ≤ 3.56` for all `α > 1` (supporting the
`log₂(3.56) / min((α - 1) / 2, 1)` constant in Liu et al. 2024 Theorem 4.3 and
`thm:approximate_ppr_properties`, `main.tex:944, 1049`). -/
theorem one_add_pprGammaConst_le {α : ℝ} (hα : 1 < α) :
    1 + pprGammaConst α ≤ (3.56 : ℝ) := by
  have hα0 : 0 < α := by linarith
  set u : ℝ := 1 - 1 / α
  have hu_pos : 0 < u := by
    simp only [u, sub_pos]
    exact (div_lt_one hα0).mpr hα
  have hu_lt1 : u < 1 := by
    simp only [u]
    linarith [div_pos one_pos hα0]
  have hGu_eq : Real.Gamma u = Real.Gamma (u + 1) / u := by
    have h := Real.Gamma_add_one hu_pos.ne'
    exact eq_div_of_mul_eq hu_pos.ne' (by linarith)
  have hGu1_ge : (4 : ℝ) / 5 ≤ Real.Gamma (u + 1) :=
    four_fifths_le_gamma_of_mem_Icc (by linarith) (by linarith)
  have hGu_pos : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu_pos
  unfold pprGammaConst
  dsimp only
  by_cases hα3 : α ≤ 3
  · have hmin : min ((α - 1) / 2) 1 = (α - 1) / 2 := min_eq_left (by linarith)
    rw [hmin]
    set s : ℝ := (α - 1) / 2 with hs_def
    have hs_pos : 0 < s := by simp only [hs_def]; linarith
    have hs_le1 : s ≤ 1 := by simp only [hs_def]; linarith
    have hu_le : u ≤ 2 / 3 := by
      simp only [u]
      have : 1 / 3 ≤ 1 / α := by
        rw [one_div_le_one_div (by norm_num) hα0]
        exact hα3
      linarith
    have hhalf : 1 - (1 + s) / α = u / 2 := by
      simp only [u, hs_def]
      field_simp [hα0.ne']
      ring
    rw [hhalf]
    have hGu_half : Real.Gamma (u / 2) = 2 * Real.Gamma (u / 2 + 1) / u := by
      have h := Real.Gamma_add_one (show u / 2 ≠ 0 by linarith)
      rw [eq_div_iff hu_pos.ne']
      linarith
    have hGs_le : Real.Gamma (1 + s) ≤ 1 :=
      gamma_le_one_of_mem_Icc (by linarith) (by linarith)
    have hGuh_le : Real.Gamma (u / 2 + 1) ≤ 1 :=
      gamma_le_one_of_mem_Icc (by linarith) (by linarith)
    have hGu_ge1 : 1 ≤ Real.Gamma u := by
      rw [hGu_eq, one_le_div hu_pos]
      linarith
    have hGu_rpow_ge : 1 ≤ Real.Gamma u ^ s :=
      Real.one_le_rpow hGu_ge1 hs_pos.le
    have hpow_split : Real.Gamma u ^ (1 + s) = Real.Gamma u * Real.Gamma u ^ s := by
      rw [Real.rpow_add hGu_pos, Real.rpow_one]
    have hC_eq : Real.Gamma (1 + s) * Real.Gamma (u / 2) / Real.Gamma u ^ (1 + s) =
        2 * Real.Gamma (1 + s) * Real.Gamma (u / 2 + 1) /
          (Real.Gamma (u + 1) * Real.Gamma u ^ s) := by
      rw [hpow_split, hGu_half, hGu_eq]
      have hGu1_pos : 0 < Real.Gamma (u + 1) := by linarith
      have hGus_pos : 0 < Real.Gamma u ^ s := by linarith
      field_simp [hu_pos.ne', hGu1_pos.ne', hGus_pos.ne']
    rw [hC_eq]
    have hnum : 2 * Real.Gamma (1 + s) * Real.Gamma (u / 2 + 1) ≤ 2 := by
      have h1 : 0 < Real.Gamma (1 + s) := Real.Gamma_pos_of_pos (by linarith)
      have h2 : 0 < Real.Gamma (u / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
      nlinarith
    have hden : (4 : ℝ) / 5 ≤ Real.Gamma (u + 1) * Real.Gamma u ^ s := by nlinarith
    have hdiv : 2 * Real.Gamma (1 + s) * Real.Gamma (u / 2 + 1) /
        (Real.Gamma (u + 1) * Real.Gamma u ^ s) ≤ 2 / (4 / 5) :=
      div_le_div₀ (by norm_num) hnum (by norm_num) hden
    linarith
  · push Not at hα3
    have hmin : min ((α - 1) / 2) 1 = 1 := min_eq_right (by linarith)
    rw [hmin]
    have hu_gt : 2 / 3 < u := by
      simp only [u]
      have : 1 / α < 1 / 3 := by
        rw [one_div_lt_one_div hα0 (by norm_num)]
        exact hα3
      linarith
    have h2u : 1 - (1 + 1) / α = 2 * u - 1 := by
      simp only [u]
      field_simp [hα0.ne']
      ring
    rw [h2u, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, one_mul, Real.rpow_two]
    have h2u_pos : 0 < 2 * u - 1 := by linarith
    have hG2u_eq : Real.Gamma (2 * u - 1) = Real.Gamma (2 * u) / (2 * u - 1) := by
      have h := Real.Gamma_add_one h2u_pos.ne'
      rw [show 2 * u - 1 + 1 = 2 * u by ring] at h
      exact eq_div_of_mul_eq h2u_pos.ne' (by linarith)
    have hG2u_le : Real.Gamma (2 * u) ≤ 1 :=
      gamma_le_one_of_mem_Icc (by linarith) (by linarith)
    have hGu1_pos : 0 < Real.Gamma (u + 1) := by linarith
    have hC_eq : Real.Gamma (2 * u - 1) / Real.Gamma u ^ 2 =
        (u ^ 2 / (2 * u - 1)) * (Real.Gamma (2 * u) / Real.Gamma (u + 1) ^ 2) := by
      rw [hG2u_eq, hGu_eq]
      field_simp [hu_pos.ne', h2u_pos.ne', hGu1_pos.ne']
    rw [hC_eq]
    have hrat : u ^ 2 / (2 * u - 1) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ h2u_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    have hgam_rat : Real.Gamma (2 * u) / Real.Gamma (u + 1) ^ 2 ≤ 1 / ((4 / 5) ^ 2) := by
      refine div_le_div₀ (by norm_num) hG2u_le (by norm_num) ?_
      nlinarith
    have hprod : (u ^ 2 / (2 * u - 1)) * (Real.Gamma (2 * u) / Real.Gamma (u + 1) ^ 2) ≤
        (4 / 3) * (1 / ((4 / 5) ^ 2)) := by
      refine mul_le_mul hrat hgam_rat ?_ (by norm_num)
      exact div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (sq_nonneg _)
    linarith

/-! ### Section 2: Power-Exponential Tail Integral (`∫_0^∞ (1 - e^(-c t^(-α))) dt`) -/

private lemma integral_rpow_neg_exp_Ioi {α u : ℝ} (hα : 1 < α) (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), t ^ (-α) * Real.exp (-(u * t ^ (-α))) =
      (1 / α) * Real.Gamma (1 - 1 / α) * u ^ (1 / α - 1) := by
  have hα0 : 0 < α := by linarith
  have hα_ne : α ≠ 0 := hα0.ne'
  have h1α_pos : 0 < 1 / α := div_pos one_pos hα0
  have h1α_lt1 : 1 / α < 1 := (div_lt_one hα0).mpr hα
  let φ : ℝ → ℝ := fun y ↦ y ^ (-1 / α)
  let φ' : ℝ → ℝ := fun y ↦ (-1 / α) * y ^ (-1 / α - 1)
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' y) (Ioi 0) y := fun y hy ↦
    (Real.hasDerivAt_rpow_const (p := -1 / α) (Or.inl (Set.mem_Ioi.mp hy).ne')).hasDerivWithinAt
  have hinj : Set.InjOn φ (Ioi 0) := by
    intro a ha b hb hab
    have h1 : (a ^ (-1 / α)) ^ (-α) = (b ^ (-1 / α)) ^ (-α) := congrArg (fun z ↦ z ^ (-α)) hab
    rw [← Real.rpow_mul (Set.mem_Ioi.mp ha).le, ← Real.rpow_mul (Set.mem_Ioi.mp hb).le,
      show (-1 / α) * (-α) = 1 by field_simp [hα_ne], Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩; exact Real.rpow_pos_of_pos (Set.mem_Ioi.mp hy) _
    · intro ht
      refine ⟨t ^ (-α), Real.rpow_pos_of_pos (Set.mem_Ioi.mp ht) _, ?_⟩
      simp only [φ]
      rw [← Real.rpow_mul (Set.mem_Ioi.mp ht).le,
        show (-α) * (-1 / α) = 1 by field_simp [hα_ne], Real.rpow_one]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun t : ℝ ↦ t ^ (-α) * Real.exp (-(u * t ^ (-α))))
  rw [himg] at hchg
  rw [hchg]
  have hcongr : ∫ y in Ioi (0 : ℝ), |φ' y| • (φ y ^ (-α) * Real.exp (-(u * φ y ^ (-α)))) =
      (1 / (α * u)) * ∫ y in Ioi (0 : ℝ), (u * Real.exp (-(u * y))) * y ^ (-1 / α) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hφpow : φ y ^ (-α) = y := by
      simp only [φ]
      rw [← Real.rpow_mul hy0.le, show (-1 / α) * (-α) = 1 by field_simp [hα_ne], Real.rpow_one]
    have hneg1α : -1 / α ≤ 0 := by rw [neg_div]; linarith
    have habs : |φ' y| = (1 / α) * y ^ (-1 / α - 1) := by
      simp only [φ']
      rw [abs_mul, abs_of_nonpos hneg1α, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
      ring
    have hy_mul : y ^ (-1 / α - 1) * y = y ^ (-1 / α) := by
      conv_rhs => rw [show -1 / α = (-1 / α - 1) + 1 by ring, Real.rpow_add hy0, Real.rpow_one]
    rw [smul_eq_mul, hφpow, habs]
    have hu_ne : u ≠ 0 := hu.ne'
    calc
      (1 / α) * y ^ (-1 / α - 1) * (y * Real.exp (-(u * y)))
        = (1 / α) * (y ^ (-1 / α - 1) * y) * Real.exp (-(u * y)) := by ring
      _ = (1 / α) * y ^ (-1 / α) * Real.exp (-(u * y)) := by rw [hy_mul]
      _ = (1 / (α * u)) * (u * Real.exp (-(u * y)) * y ^ (-1 / α)) := by field_simp [hα_ne, hu_ne]
  rw [hcongr]
  have hneg1α_gt : -1 < -1 / α := by rw [neg_div]; linarith
  have hexp_int : ∫ y in Ioi (0 : ℝ), (u * Real.exp (-(u * y))) * y ^ (-1 / α) =
      Real.Gamma (1 - 1 / α) / u ^ (-1 / α) := by
    have h := TauCeti.Probability.integral_rpow_expMeasure hu (q := -1 / α) hneg1α_gt
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hu] at h
    simpa only [smul_eq_mul, show 1 + -1 / α = 1 - 1 / α by ring] using h
  rw [hexp_int]
  have hu_pow : u ^ (1 / α - 1) = (u * u ^ (-1 / α))⁻¹ := by
    have hsum_ne : 1 + -1 / α ≠ 0 := by rw [neg_div]; linarith
    rw [← Real.rpow_one_add' hu.le hsum_ne, ← Real.rpow_neg hu.le]
    congr 1
    ring
  rw [hu_pow]
  have h1 : u ^ (-1 / α) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  field_simp [hα_ne, hu.ne', h1]

/-- Exact evaluation `∫⁻ t in Ioi 0, (1 - exp(-c * t^(-α))) = c^(1/α) * Γ(1 - 1/α)` for
`α > 1` and `c ≥ 0` (used to evaluate the PPR Poisson intensity integral). -/
theorem lintegral_one_sub_expNeg_rpow {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c) :
    ∫⁻ t in Ioi (0 : ℝ), (1 - (ENNReal.expNeg (ENNReal.ofReal (c * t ^ (-α))) : ℝ≥0∞)) =
      ENNReal.ofReal (c ^ (1 / α) * Real.Gamma (1 - 1 / α)) := by
  have hα0 : 0 < α := by linarith
  have h1α_pos : 0 < 1 / α := div_pos one_pos hα0
  have h1α_lt1 : 1 / α < 1 := (div_lt_one hα0).mpr hα
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp_rw [zero_mul, ENNReal.ofReal_zero, ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self]
    rw [lintegral_zero, Real.zero_rpow h1α_pos.ne', zero_mul, ENNReal.ofReal_zero]
  have hinner (t : ℝ) (ht : 0 < t) :
      (1 : ℝ≥0∞) - (ENNReal.expNeg (ENNReal.ofReal (c * t ^ (-α))) : ℝ≥0∞) =
        ∫⁻ u in Ioo (0 : ℝ) c, ENNReal.ofReal (t ^ (-α) * Real.exp (-(u * t ^ (-α)))) := by
    have hta : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht (-α)
    have hpos : 0 ≤ c * t ^ (-α) := by positivity
    have hlhs : (1 : ℝ≥0∞) - (ENNReal.expNeg (ENNReal.ofReal (c * t ^ (-α))) : ℝ≥0∞) =
        ENNReal.ofReal (1 - Real.exp (-(c * t ^ (-α)))) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hpos, ENNReal.expNeg_coe,
        ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
      congr 1
    rw [hlhs]
    have hcont_u : Continuous (fun u : ℝ ↦ t ^ (-α) * Real.exp (-(u * t ^ (-α)))) := by fun_prop
    have hf : ∫ u in Ioo (0 : ℝ) c, t ^ (-α) * Real.exp (-(u * t ^ (-α))) =
        1 - Real.exp (-(c * t ^ (-α))) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hc_pos.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ -Real.exp (-(u * t ^ (-α))))
        (f' := fun u ↦ t ^ (-α) * Real.exp (-(u * t ^ (-α))))
        (a := 0) (b := c)
        (fun u _ ↦ by
          have h1 : HasDerivAt (fun x ↦ -(x * t ^ (-α))) (-(1 * t ^ (-α))) u :=
            ((hasDerivAt_id u).mul_const (t ^ (-α))).neg
          have h2 : HasDerivAt (fun x ↦ -Real.exp (-(x * t ^ (-α))))
              (-(Real.exp (-(u * t ^ (-α))) * -(1 * t ^ (-α)))) u :=
            ((Real.hasDerivAt_exp _).comp u h1).neg
          convert h2 using 1
          ring)
        (hcont_u.intervalIntegrable _ _)
      rw [hftc]
      simp only [zero_mul, neg_zero, Real.exp_zero, sub_neg_eq_add]
      ring
    rw [← hf, ← ofReal_integral_eq_lintegral_ofReal]
    · exact (hcont_u.intervalIntegrable 0 c).1.mono_set Ioo_subset_Ioc_self
    · exact ae_of_all _ fun u ↦ by positivity
  have hcongr : ∫⁻ t in Ioi (0 : ℝ),
        (1 - (ENNReal.expNeg (ENNReal.ofReal (c * t ^ (-α))) : ℝ≥0∞)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) c,
        ENNReal.ofReal (t ^ (-α) * Real.exp (-(u * t ^ (-α)))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hinner t (Set.mem_Ioi.mp ht)
  rw [hcongr]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 ^ (-α) * Real.exp (-(p.2 * p.1 ^ (-α))))) := by fun_prop
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hswap : ∫⁻ u in Ioo (0 : ℝ) c, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-α) * Real.exp (-(u * t ^ (-α)))) =
      ∫⁻ u in Ioo (0 : ℝ) c,
        ENNReal.ofReal ((1 / α) * Real.Gamma (1 - 1 / α) * u ^ (1 / α - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    rw [← integral_rpow_neg_exp_Ioi hα hu0, ← ofReal_integral_eq_lintegral_ofReal]
    · have hα_ne : α ≠ 0 := hα0.ne'
      let φ : ℝ → ℝ := fun y ↦ y ^ (-1 / α)
      let φ' : ℝ → ℝ := fun y ↦ (-1 / α) * y ^ (-1 / α - 1)
      have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' y) (Ioi 0) y := fun y hy ↦
        (Real.hasDerivAt_rpow_const (p := -1 / α)
          (Or.inl (Set.mem_Ioi.mp hy).ne')).hasDerivWithinAt
      have hinj : Set.InjOn φ (Ioi 0) := by
        intro a ha b hb hab
        have h1 : (a ^ (-1 / α)) ^ (-α) = (b ^ (-1 / α)) ^ (-α) :=
          congrArg (fun z ↦ z ^ (-α)) hab
        rw [← Real.rpow_mul (Set.mem_Ioi.mp ha).le, ← Real.rpow_mul (Set.mem_Ioi.mp hb).le,
          show (-1 / α) * (-α) = 1 by field_simp [hα_ne], Real.rpow_one, Real.rpow_one] at h1
        exact h1
      have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext t
        constructor
        · rintro ⟨y, hy, rfl⟩; exact Real.rpow_pos_of_pos (Set.mem_Ioi.mp hy) _
        · intro ht
          refine ⟨t ^ (-α), Real.rpow_pos_of_pos (Set.mem_Ioi.mp ht) _, ?_⟩
          simp only [φ]
          rw [← Real.rpow_mul (Set.mem_Ioi.mp ht).le,
            show (-α) * (-1 / α) = 1 by field_simp [hα_ne], Real.rpow_one]
      change IntegrableOn (fun t : ℝ ↦ t ^ (-α) * Real.exp (-(u * t ^ (-α)))) (Ioi 0) volume
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
      have hneg1α_gt : -1 < -1 / α := by rw [neg_div]; linarith
      have hexp_int : IntegrableOn (fun y : ℝ ↦ (u * Real.exp (-(u * y))) * y ^ (-1 / α))
          (Ioi 0) := by
        have h := (TauCeti.Probability.integrable_rpow_expMeasure_iff hu0 (-1 / α)).mpr hneg1α_gt
        rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hu0] at h
        simpa only [smul_eq_mul] using h
      refine IntegrableOn.congr_fun (hexp_int.const_mul (1 / (α * u)))
        (fun y hy ↦ ?_) measurableSet_Ioi
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      have hφpow : φ y ^ (-α) = y := by
        simp only [φ]
        rw [← Real.rpow_mul hy0.le, show (-1 / α) * (-α) = 1 by field_simp [hα_ne], Real.rpow_one]
      have hneg1α : -1 / α ≤ 0 := by rw [neg_div]; linarith
      have habs : |φ' y| = (1 / α) * y ^ (-1 / α - 1) := by
        simp only [φ']
        rw [abs_mul, abs_of_nonpos hneg1α, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
        ring
      have hy_mul : y ^ (-1 / α - 1) * y = y ^ (-1 / α) := by
        conv_rhs => rw [show -1 / α = (-1 / α - 1) + 1 by ring, Real.rpow_add hy0, Real.rpow_one]
      rw [smul_eq_mul, hφpow, habs]
      have hu_ne : u ≠ 0 := hu0.ne'
      calc
        (1 / (α * u)) * (u * Real.exp (-(u * y)) * y ^ (-1 / α))
          = (1 / α) * y ^ (-1 / α) * Real.exp (-(u * y)) := by field_simp [hα_ne, hu_ne]
        _ = (1 / α) * (y ^ (-1 / α - 1) * y) * Real.exp (-(u * y)) := by rw [hy_mul]
        _ = (1 / α) * y ^ (-1 / α - 1) * (y * Real.exp (-(u * y))) := by ring
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ by
        exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
  rw [hswap]
  have hint_u : IntegrableOn (fun u : ℝ ↦ (1 / α) * Real.Gamma (1 - 1 / α) * u ^ (1 / α - 1))
      (Ioo 0 c) := by
    have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (1 / α - 1)) (Ioo 0 c) :=
      (intervalIntegral.intervalIntegrable_rpow' (r := 1 / α - 1) (a := 0) (b := c)
        (by linarith)).1.mono_set Ioo_subset_Ioc_self
    exact hpow.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_u]
  · congr 1
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hc_pos.le,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero,
      show 1 / α - 1 + 1 = 1 / α by ring]
    field_simp [h1α_pos.ne']
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun u hu ↦ ?_)
    have hG : 0 < Real.Gamma (1 - 1 / α) := Real.Gamma_pos_of_pos (by linarith)
    exact mul_nonneg (mul_nonneg (by positivity) hG.le) (Real.rpow_nonneg hu.1.le _)

/-! ### Section 3: Exponential Fractional Moments and Poisson Series Identities -/

/-- Identification `(ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x))`
for `0 ≤ x`. -/
theorem expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hx, ENNReal.expNeg_coe,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  congr 1; ext
  simp [Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- Gamma-function evaluation of `∫⁻_{t > 0} t^q exp(-r t) dt = Γ(1 + q) / r^(1 + q)` for
`r > 0` and `q > -1`. -/
theorem lintegral_exp_rpow_Ioi {r q : ℝ} (hr : 0 < r) (hq : -1 < q) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ q * Real.exp (-(r * t))) =
      ENNReal.ofReal (Real.Gamma (1 + q) / r ^ (1 + q)) := by
  have hint_exp := (TauCeti.Probability.integrable_rpow_expMeasure_iff hr q).mpr hq
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr] at hint_exp
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ q * Real.exp (-(r * t))) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hint_exp.const_mul r⁻¹) (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul]
    field_simp [hr.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    have hval := TauCeti.Probability.integral_rpow_expMeasure hr hq
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at hval
    have heq : ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(r * t)) =
        r⁻¹ * ∫ t in Ioi (0 : ℝ), (r * Real.exp (-(r * t))) • t ^ q := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [smul_eq_mul]
      field_simp [hr.ne']
    rw [heq, hval]
    have hpow : r ^ (1 + q) = r * r ^ q := by
      rw [Real.rpow_add hr, Real.rpow_one]
    rw [hpow]
    have hrq : r ^ q ≠ 0 := (Real.rpow_pos_of_pos hr q).ne'
    field_simp [hr.ne', hrq]
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le q) (Real.exp_pos _).le)

/-- `Exp(1)` fractional moment `∫⁻ v, v^q ∂Exp(1) = Γ(1 + q)` for `q > -1`. -/
theorem lintegral_expMeasure_rpow {q : ℝ} (hq : -1 < q) :
    ∫⁻ v : ℝ, ENNReal.ofReal (v ^ q) ∂expMeasure 1 = ENNReal.ofReal (Real.Gamma (1 + q)) := by
  have hint := (TauCeti.Probability.integrable_rpow_expMeasure_iff one_pos q).mpr hq
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [TauCeti.Probability.integral_rpow_expMeasure one_pos hq, Real.one_rpow, div_one]
  · filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with v hv
    exact Real.rpow_nonneg hv.le q

/-- Normalized Poisson weights `(x^k / k!) e^(-x)` sum to `1`. -/
theorem hasSum_poisson_weight {x : ℝ} :
    HasSum (fun k : ℕ ↦ (x ^ k / (Nat.factorial k : ℝ)) * Real.exp (-x)) 1 := by
  have h1 : HasSum (fun k : ℕ ↦ x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  simpa [← Real.exp_add, add_neg_cancel, Real.exp_zero] using h1.mul_right (Real.exp (-x))

/-- `ℝ≥0∞` version of `hasSum_poisson_weight`: `∑' k, (φ^k / k!) expNeg φ = 1` for `φ ≠ ∞`. -/
theorem tsum_poisson_weight_ennreal {φ : ℝ≥0∞} (hφ : φ ≠ ∞) :
    ∑' k : ℕ, (φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg φ : ℝ≥0∞) = 1 := by
  set x : ℝ := φ.toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hφ_eq : φ = ENNReal.ofReal x := (ENNReal.ofReal_toReal hφ).symm
  have hterm (k : ℕ) :
      (φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg φ : ℝ≥0∞) =
        ENNReal.ofReal ((x ^ k / (Nat.factorial k : ℝ)) * Real.exp (-x)) := by
    have hfk : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [hφ_eq, expNeg_ofReal hx, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos hfk,
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hx k) hfk.le)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
    hasSum_poisson_weight.summable, hasSum_poisson_weight.tsum_eq, ENNReal.ofReal_one]

end Papers.arxiv_2607_03392

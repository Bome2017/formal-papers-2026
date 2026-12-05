module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.MartingaleConcentration

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Predictable-Scale Sub-Gaussian Martingale Concentration

This module extends `Papers.«arxiv-2604.06525».MartingaleConcentration` from deterministic scale
sequences `σ : ℕ → ℝ` to adapted predictable scale sequences `σ : ℕ → Ω → ℝ` (`σ k` strongly
measurable with respect to `ℱ (k - 1)`) with a deterministic upper bound `B` on the cumulative
predictable variance `∑ k ∈ Finset.Icc m n, σ k ω ^ 2 ≤ B`.

This extension is required for the high-probability martingale bound in `arXiv:2604.06525`
(`\label{eqn:martingale-diff}`), where the conditional sub-Gaussian scale `γ_k` at step `k`
depends on the random `ℱ_{k-1}`-measurable iterates, stepsizes, and batch sizes.

## Main declarations

* `Papers.«arxiv-2604.06525».condExp_exp_mul_sub_sq_le_one_predictable`
* `Papers.«arxiv-2604.06525».subgaussian_martingale_concentration_predictable`

## Source correspondence

* `main.tex` (`arXiv:2604.06525`),
  `\label{Lem:concentration-martingale}` and `\label{eqn:martingale-diff}`:
  predictable-scale exponential supermartingale generalization of
  `subgaussian_martingale_concentration_of_sq_le`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_06525

/-- Pointwise quadratic bound `t * v - 3 / 4 * t ^ 2 * s ^ 2 ≤ z` when `0 ≤ z` and
`v ^ 2 ≤ s ^ 2 * z`. -/
private lemma mul_sub_three_quarters_sq_le {v z s t : ℝ} (hz : 0 ≤ z)
    (hsq : v ^ 2 ≤ s ^ 2 * z) : t * v - 3 / 4 * t ^ 2 * s ^ 2 ≤ z := by
  by_cases hs : s = 0
  · subst hs
    have hv0 : v = 0 := by nlinarith
    subst hv0
    linarith
  · have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    have hprod : 0 ≤ s ^ 2 * (3 / 4 * t ^ 2 * s ^ 2 + z - t * v) := by
      nlinarith [sq_nonneg (v - t * s ^ 2 / 2), sq_nonneg (t * s ^ 2)]
    have hnn : 0 ≤ 3 / 4 * t ^ 2 * s ^ 2 + z - t * v :=
      (mul_nonneg_iff_of_pos_left hs2).mp hprod
    linarith

/-- Pointwise exponential-quadratic majorant for the normalized increment
`exp (t * v - 3 / 4 * t ^ 2 * s ^ 2) - exp (-3 / 4 * t ^ 2 * s ^ 2) * (t * v)`. -/
private lemma exp_mul_sub_sq_le_maj {v z s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsq : v ^ 2 ≤ s ^ 2 * z) :
    Real.exp (t * v - 3 / 4 * t ^ 2 * s ^ 2) -
      Real.exp (-(3 / 4 * t ^ 2 * s ^ 2)) * (t * v) ≤
      (if t * s ≤ 2 / Real.sqrt 3 then 3 / 4 * t ^ 2 * s ^ 2 else 1) *
        Real.exp (-1) * Real.exp z +
      (if t * s ≤ 2 / Real.sqrt 3 then 1 - 3 / 4 * t ^ 2 * s ^ 2 else 0) := by
  set p : ℝ := 3 / 4 * t ^ 2 * s ^ 2
  have hexp_pos : 0 < Real.exp (-p) := Real.exp_pos (-p)
  have hfactor : Real.exp (t * v - p) - Real.exp (-p) * (t * v) =
      Real.exp (-p) * (Real.exp (t * v) - t * v) := by
    rw [sub_eq_add_neg (t * v) p, Real.exp_add, mul_comm (Real.exp (t * v)), mul_sub]
  rw [hfactor]
  by_cases hsmall : t * s ≤ 2 / Real.sqrt 3
  · simp only [hsmall, ↓reduceIte]
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      have hts_sq : (t * s) ^ 2 ≤ (2 / Real.sqrt 3) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg ht hs) hsmall 2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hts_sq
      dsimp only [p]
      nlinarith
    have h1 : Real.exp (t * v) - t * v ≤ Real.exp (3 / 4 * (t * v) ^ 2) :=
      exp_sub_le_exp_three_quarters_sq (t * v)
    have h2 : 3 / 4 * (t * v) ^ 2 ≤ p * z := by
      dsimp only [p]
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 / 4 * t ^ 2)]
    have hconv := convexOn_exp.2 (mem_univ (z - 1)) (mem_univ (0 : ℝ))
      hp0 (sub_nonneg.mpr hp1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero] at hconv
    have h3 : Real.exp (-p) * Real.exp (p * z) ≤ p * Real.exp (-1) * Real.exp z + (1 - p) := by
      have heq : -p + p * z = p * (z - 1) := by ring
      rw [← Real.exp_add, heq]
      calc
        Real.exp (p * (z - 1)) ≤ p * Real.exp (z - 1) + (1 - p) * 1 := hconv
        _ = p * Real.exp (-1) * Real.exp z + (1 - p) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
    exact (mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.mpr h2)) hexp_pos.le).trans h3
  · simp only [hsmall, ↓reduceIte, one_mul, add_zero]
    push Not at hsmall
    have hts_pos : 0 < t * s :=
      lt_trans (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hsmall
    have hs_pos : 0 < s := pos_of_mul_pos_right hts_pos ht
    have hrewrite : t * v = (t * s) * (v / s) := by field_simp
    have h1 : Real.exp (t * v) - t * v ≤ Real.exp ((v / s) ^ 2 - 1 + 3 / 4 * (t * s) ^ 2) := by
      rw [hrewrite]
      exact exp_mul_sub_le_exp_sq_sub_one_add hsmall.le
    have hdiv_le : (v / s) ^ 2 ≤ z := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs_pos), mul_comm]
      exact hsq
    have h2 : (v / s) ^ 2 - 1 + 3 / 4 * (t * s) ^ 2 ≤ (p - 1) + z := by
      dsimp only [p]
      nlinarith
    have h3 : Real.exp (-p) * Real.exp ((p - 1) + z) = Real.exp (-1) * Real.exp z := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    exact (mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.mpr h2)) hexp_pos.le).trans_eq h3

/-- **One-step predictable-scale conditional exponential supermartingale bound**: if `σ` is
nonnegative and `ℱ`-strongly measurable, `μ[ν | ℱ] =ᵐ[μ] 0`, `μ[exp Z | ℱ] ≤ᵐ[μ] exp 1`, and
`ν ^ 2 ≤ᵐ[μ] σ ^ 2 * Z`, then `exp (t * ν - 3 / 4 * t ^ 2 * σ ^ 2)` is integrable and satisfies
`μ[fun ω ↦ exp (t * ν ω - 3 / 4 * t ^ 2 * σ ω ^ 2) | ℱ] ≤ᵐ[μ] 1`. -/
theorem condExp_exp_mul_sub_sq_le_one_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ)
    {ν Z σ : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hσ_meas : StronglyMeasurable[ℱ] σ) (hσ_nn : ∀ ω, 0 ≤ σ ω)
    (hν_int : Integrable ν μ) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable (fun ω ↦ Real.exp (Z ω)) μ)
    (hmean : μ[ν | ℱ] =ᵐ[μ] 0)
    (hsubg : μ[fun ω ↦ Real.exp (Z ω) | ℱ] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hsq : ∀ᵐ ω ∂μ, ν ω ^ 2 ≤ σ ω ^ 2 * Z ω) :
    Integrable (fun ω ↦ Real.exp (t * ν ω - 3 / 4 * t ^ 2 * σ ω ^ 2)) μ ∧
      μ[fun ω ↦ Real.exp (t * ν ω - 3 / 4 * t ^ 2 * σ ω ^ 2) | ℱ] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  have hσ_mΩ : AEStronglyMeasurable (m := mΩ) σ μ := (hσ_meas.mono hℱ).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (m := mΩ)
      (fun ω ↦ Real.exp (t * ν ω - 3 / 4 * t ^ 2 * σ ω ^ 2)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((hν_int.aestronglyMeasurable.const_mul t).sub
        ((hσ_mΩ.pow 2).const_mul (3 / 4 * t ^ 2)))
  have hg_int : Integrable (fun ω ↦ Real.exp (t * ν ω - 3 / 4 * t ^ 2 * σ ω ^ 2)) μ := by
    refine hZ_int.mono' hg_meas ?_
    filter_upwards [hsq] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_sub_three_quarters_sq_le (hZ_nn ω) hω)
  refine ⟨hg_int, ?_⟩
  let w : Ω → ℝ := fun ω ↦ Real.exp (-(3 / 4 * t ^ 2 * σ ω ^ 2))
  have hw_meas : StronglyMeasurable[ℱ] w :=
    (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow 2)).neg)).comp_stronglyMeasurable hσ_meas
  have hw_bdd : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1 := fun ω ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t * σ ω)])⟩
  have hlin_int : Integrable (fun ω ↦ w ω * (t * ν ω)) μ := by
    have hmeas_lin : AEStronglyMeasurable (m := mΩ) (fun ω ↦ w ω * (t * ν ω)) μ :=
      (hw_meas.mono hℱ).aestronglyMeasurable.mul (hν_int.aestronglyMeasurable.const_mul t)
    refine (hν_int.const_mul t).mono hmeas_lin (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_bdd ω).1, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw_bdd ω).2
  have hlin_ce : μ[fun ω ↦ w ω * (t * ν ω) | ℱ] =ᵐ[μ] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hw_meas hlin_int (hν_int.const_mul t)
    filter_upwards [hpull, condExp_smul t ν ℱ, hmean] with ω h1 h2 h3
    simp only [Pi.mul_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    change μ[w * fun ω' ↦ t * ν ω' | ℱ] ω = 0
    rw [h1]
    have ht_eq : (fun ω' ↦ t * ν ω') = t • ν := by ext ω'; simp [smul_eq_mul]
    rw [ht_eq, h2, h3, mul_zero, mul_zero]
  have hsub_ce : μ[fun ω ↦ Real.exp (t * ν ω - 3 / 4 * t ^ 2 * σ ω ^ 2) | ℱ] =ᵐ[μ]
      μ[(fun ω ↦ Real.exp (t * ν ω - 3 / 4 * t ^ 2 * σ ω ^ 2)) -
        (fun ω ↦ w ω * (t * ν ω)) | ℱ] := by
    filter_upwards [condExp_sub hg_int hlin_int ℱ, hlin_ce] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, sub_zero]
  let a : Ω → ℝ := fun ω ↦
    if t * σ ω ≤ 2 / Real.sqrt 3 then 3 / 4 * t ^ 2 * σ ω ^ 2 else 1
  have ha_meas : StronglyMeasurable[ℱ] a := by
    have hset : MeasurableSet[ℱ] {ω | t * σ ω ≤ 2 / Real.sqrt 3} :=
      measurableSet_le (hσ_meas.measurable.const_mul t) measurable_const
    exact StronglyMeasurable.ite hset
      ((hσ_meas.pow 2).const_mul (3 / 4 * t ^ 2)) stronglyMeasurable_const
  have ha_bdd : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1 := fun ω ↦ by
    dsimp only [a]
    split_ifs with hsm
    · refine ⟨by positivity, ?_⟩
      have hts_sq : (t * σ ω) ^ 2 ≤ (2 / Real.sqrt 3) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg ht (hσ_nn ω)) hsm 2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hts_sq
      nlinarith
    · exact ⟨zero_le_one, le_rfl⟩
  let b : Ω → ℝ := fun ω ↦ 1 - a ω
  have hb_meas : StronglyMeasurable[ℱ] b := stronglyMeasurable_const.sub ha_meas
  have hb_eq : ∀ ω, b ω =
      if t * σ ω ≤ 2 / Real.sqrt 3 then 1 - 3 / 4 * t ^ 2 * σ ω ^ 2 else 0 := fun ω ↦ by
    dsimp only [b, a]
    split_ifs <;> ring
  let maj1 : Ω → ℝ := fun ω ↦ (a ω * Real.exp (-1)) * Real.exp (Z ω)
  have hmaj1_int : Integrable maj1 μ := by
    have hmeas1 : AEStronglyMeasurable (m := mΩ) maj1 μ :=
      ((ha_meas.mono hℱ).aestronglyMeasurable.mul aestronglyMeasurable_const).mul
        hZ_int.aestronglyMeasurable
    refine (hZ_int.const_mul (Real.exp (-1))).mono' hmeas1 (ae_of_all μ fun ω ↦ ?_)
    dsimp only [maj1]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (ha_bdd ω).1 (Real.exp_pos _).le) (Real.exp_pos _).le)]
    have hle : a ω * Real.exp (-1) ≤ Real.exp (-1) :=
      mul_le_of_le_one_left (Real.exp_pos _).le (ha_bdd ω).2
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hb_int : Integrable b μ := by
    refine (integrable_const (1 : ℝ)).mono' (hb_meas.mono hℱ).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(ha_bdd ω).2])]
    linarith [(ha_bdd ω).1]
  have hpt : ((fun ω ↦ Real.exp (t * ν ω - 3 / 4 * t ^ 2 * σ ω ^ 2)) -
      (fun ω ↦ w ω * (t * ν ω))) ≤ᵐ[μ] (maj1 + b) := by
    filter_upwards [hsq] with ω hω
    simp only [Pi.sub_apply, Pi.add_apply, maj1, w]
    rw [hb_eq ω]
    exact exp_mul_sub_sq_le_maj (hσ_nn ω) ht hω
  have hmono := condExp_mono (m := ℱ) (hg_int.sub hlin_int) (hmaj1_int.add hb_int) hpt
  have hmaj1_pull := condExp_mul_of_stronglyMeasurable_left
    (f := fun ω ↦ a ω * Real.exp (-1)) (g := fun ω ↦ Real.exp (Z ω))
    (ha_meas.mul stronglyMeasurable_const) hmaj1_int hZ_int
  have hb_ce : μ[b | ℱ] =ᵐ[μ] b :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable hℱ hb_meas hb_int)
  have hmaj_ce : μ[maj1 + b | ℱ] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [condExp_add hmaj1_int hb_int ℱ, hmaj1_pull, hb_ce, hsubg] with
      ω h_add h_pull h_b h_sg
    simp only [Pi.add_apply] at h_add ⊢
    rw [h_add, h_b]
    have hpull' : μ[maj1 | ℱ] ω = (a ω * Real.exp (-1)) * μ[fun ω' ↦ Real.exp (Z ω') | ℱ] ω := by
      change μ[(fun ω' ↦ a ω' * Real.exp (-1)) * fun ω' ↦ Real.exp (Z ω') | ℱ] ω = _
      simpa [Pi.mul_apply] using h_pull
    rw [hpull']
    have hle1 : (a ω * Real.exp (-1)) * μ[fun ω' ↦ Real.exp (Z ω') | ℱ] ω ≤ a ω := by
      calc
        (a ω * Real.exp (-1)) * μ[fun ω' ↦ Real.exp (Z ω') | ℱ] ω
          ≤ (a ω * Real.exp (-1)) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left h_sg (mul_nonneg (ha_bdd ω).1 (Real.exp_pos _).le)
        _ = a ω := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    dsimp only [b]
    linarith
  exact hsub_ce.trans_le (hmono.trans hmaj_ce)

/-- Monotone truncation step for predictable conditional expectation bound `μ[g | ℱ] ≤ᵐ[μ] 1`. -/
private lemma integrable_and_integral_mul_le_of_condExp_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ)
    {f g : Ω → ℝ} (hf_meas : StronglyMeasurable[ℱ] f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f μ) (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g μ)
    (hg_ce : μ[g | ℱ] ≤ᵐ[μ] fun _ ↦ (1 : ℝ)) :
    Integrable (fun ω ↦ f ω * g ω) μ ∧ ∫ ω, f ω * g ω ∂μ ≤ ∫ ω, f ω ∂μ := by
  let f_trunc : ℕ → Ω → ℝ := fun M ω ↦ min (f ω) (M : ℝ)
  have hf_trunc_meas : ∀ M, StronglyMeasurable[ℱ] (f_trunc M) :=
    fun M ↦ (continuous_id'.min continuous_const).comp_stronglyMeasurable hf_meas
  have hf_trunc_nn : ∀ M ω, 0 ≤ f_trunc M ω :=
    fun M ω ↦ le_min (hf_nn ω) (Nat.cast_nonneg M)
  have hf_trunc_int : ∀ M, Integrable (f_trunc M * g) μ := fun M ↦ by
    have hmeas_prod : AEStronglyMeasurable (m := mΩ) (f_trunc M * g) μ :=
      ((hf_trunc_meas M).mono hℱ).aestronglyMeasurable.mul hg_int.aestronglyMeasurable
    refine (hg_int.const_mul (M : ℝ)).mono' hmeas_prod (ae_of_all μ fun ω ↦ ?_)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_trunc_nn M ω) (hg_nn ω))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hg_nn ω)
  have htrunc_bound : ∀ M, ∫ ω, f_trunc M ω * g ω ∂μ ≤ ∫ ω, f ω ∂μ := fun M ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hf_trunc_meas M) (hf_trunc_int M) hg_int
    have hce_le : μ[f_trunc M * g | ℱ] ≤ᵐ[μ] f := by
      filter_upwards [hpull, hg_ce] with ω h1 h2
      rw [h1, Pi.mul_apply]
      calc
        f_trunc M ω * μ[g | ℱ] ω ≤ f_trunc M ω * 1 :=
          mul_le_mul_of_nonneg_left h2 (hf_trunc_nn M ω)
        _ = f_trunc M ω := mul_one _
        _ ≤ f ω := min_le_left _ _
    calc
      ∫ ω, f_trunc M ω * g ω ∂μ = ∫ ω, (f_trunc M * g) ω ∂μ := by simp only [Pi.mul_apply]
      _ = ∫ ω, μ[f_trunc M * g | ℱ] ω ∂μ := (integral_condExp hℱ).symm
      _ ≤ ∫ ω, f ω ∂μ := integral_mono_ae integrable_condExp hf_int hce_le
  let F : ℕ → Ω → ℝ≥0∞ := fun M ω ↦ ENNReal.ofReal ((f_trunc M * g) ω)
  have hF_meas : ∀ M, AEMeasurable (F M) μ :=
    fun M ↦ (hf_trunc_int M).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hF_mono : ∀ᵐ ω ∂μ, Monotone (fun M ↦ F M ω) :=
    ae_of_all μ fun ω M₁ M₂ hle ↦ by
      simp only [F, Pi.mul_apply]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_min_left (f ω) (Nat.cast_le.mpr hle)) (hg_nn ω))
  have hF_sup : ∀ ω, (⨆ M : ℕ, F M ω) = ENNReal.ofReal (f ω * g ω) := fun ω ↦ by
    apply le_antisymm
    · refine iSup_le fun M ↦ ?_
      simp only [F, Pi.mul_apply]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg_nn ω))
    · refine le_iSup_of_le ⌈f ω⌉₊ (le_of_eq ?_)
      simp [F, f_trunc, min_eq_left (Nat.le_ceil (f ω))]
  have hlintegral_le : ∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂μ ≤ ENNReal.ofReal (∫ ω, f ω ∂μ) := by
    have hsup_eq : (fun ω ↦ ENNReal.ofReal (f ω * g ω)) = fun ω ↦ ⨆ M : ℕ, F M ω := by
      ext ω; exact (hF_sup ω).symm
    rw [hsup_eq, lintegral_iSup' hF_meas hF_mono]
    refine iSup_le fun M ↦ ?_
    have heq := ofReal_integral_eq_lintegral_ofReal (hf_trunc_int M)
      (ae_of_all μ fun ω ↦ mul_nonneg (hf_trunc_nn M ω) (hg_nn ω))
    rw [← heq]
    exact ENNReal.ofReal_le_ofReal (htrunc_bound M)
  have hprod_meas : AEStronglyMeasurable (m := mΩ) (fun ω ↦ f ω * g ω) μ := by
    have hfn : (fun ω ↦ f ω * g ω) = f * g := by ext ω; rfl
    rw [hfn]
    exact (hf_meas.mono hℱ).aestronglyMeasurable.mul hg_int.aestronglyMeasurable
  have hprod_nn : 0 ≤ᵐ[μ] fun ω ↦ f ω * g ω := ae_of_all μ fun ω ↦ mul_nonneg (hf_nn ω) (hg_nn ω)
  have hprod_int : Integrable (fun ω ↦ f ω * g ω) μ :=
    ⟨hprod_meas, (hasFiniteIntegral_iff_ofReal hprod_nn).mpr
      (lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top)⟩
  refine ⟨hprod_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn] at hlintegral_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf_nn)).mp hlintegral_le

/-- Multi-step exponential supermartingale bound with predictable scales `σ k`. -/
private lemma integrable_and_integral_exp_supermartingale_le_one {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {ν Z σ : ℕ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hσ_meas : ∀ k ∈ Finset.Icc m n, StronglyMeasurable[ℱ (k - 1)] (σ k))
    (hσ_nn : ∀ k ∈ Finset.Icc m n, ∀ ω, 0 ≤ σ k ω)
    (hν_adapt : ∀ k ∈ Finset.Icc m n, StronglyMeasurable[ℱ k] (ν k))
    (hν_int : ∀ k ∈ Finset.Icc m n, Integrable (ν k) μ)
    (hZ_nn : ∀ k ∈ Finset.Icc m n, ∀ ω, 0 ≤ Z k ω)
    (hZ_int : ∀ k ∈ Finset.Icc m n, Integrable (fun ω ↦ Real.exp (Z k ω)) μ)
    (hmean : ∀ k ∈ Finset.Icc m n, μ[ν k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hsubg : ∀ k ∈ Finset.Icc m n,
      μ[fun ω ↦ Real.exp (Z k ω) | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hsq : ∀ k ∈ Finset.Icc m n, ∀ᵐ ω ∂μ, ν k ω ^ 2 ≤ σ k ω ^ 2 * Z k ω) :
    Integrable (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω -
      3 / 4 * t ^ 2 * ∑ k ∈ Finset.Icc m n, σ k ω ^ 2)) μ ∧
      ∫ ω, Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω -
        3 / 4 * t ^ 2 * ∑ k ∈ Finset.Icc m n, σ k ω ^ 2) ∂μ ≤ 1 := by
  induction n with
  | zero =>
    have hempty : Finset.Icc m 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hempty]
  | succ k ih =>
    by_cases hmk : m ≤ k + 1
    · have hsub : Finset.Icc m k ⊆ Finset.Icc m (k + 1) :=
        Finset.Icc_subset_Icc_right (Nat.le_succ k)
      rcases ih (fun j hj ↦ hσ_meas j (hsub hj)) (fun j hj ↦ hσ_nn j (hsub hj))
          (fun j hj ↦ hν_adapt j (hsub hj)) (fun j hj ↦ hν_int j (hsub hj))
          (fun j hj ↦ hZ_nn j (hsub hj)) (fun j hj ↦ hZ_int j (hsub hj))
          (fun j hj ↦ hmean j (hsub hj)) (fun j hj ↦ hsubg j (hsub hj))
          (fun j hj ↦ hsq j (hsub hj)) with ⟨hf_int, hf_le⟩
      have hlast : k + 1 ∈ Finset.Icc m (k + 1) := Finset.mem_Icc.mpr ⟨hmk, le_rfl⟩
      rcases condExp_exp_mul_sub_sq_le_one_predictable (ℱ.le k) ht
          (by simpa using hσ_meas (k + 1) hlast) (hσ_nn (k + 1) hlast)
          (hν_int (k + 1) hlast) (hZ_nn (k + 1) hlast) (hZ_int (k + 1) hlast)
          (by simpa using hmean (k + 1) hlast) (by simpa using hsubg (k + 1) hlast)
          (hsq (k + 1) hlast) with ⟨hg_int, hg_ce⟩
      have hsum_ν_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ Finset.Icc m k, ν j ω) :=
        Finset.stronglyMeasurable_fun_sum (m := ℱ k) (Finset.Icc m k) fun j hj ↦
          (hν_adapt j (hsub hj)).mono (ℱ.mono (Finset.mem_Icc.mp hj).2)
      have hsum_σ_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ Finset.Icc m k, σ j ω ^ 2) :=
        Finset.stronglyMeasurable_fun_sum (m := ℱ k) (Finset.Icc m k) fun j hj ↦
          ((hσ_meas j (hsub hj)).pow 2).mono (ℱ.mono (by have := (Finset.mem_Icc.mp hj).2; omega))
      have hf_meas : StronglyMeasurable[ℱ k] (fun ω ↦
          Real.exp (t * ∑ j ∈ Finset.Icc m k, ν j ω -
            3 / 4 * t ^ 2 * ∑ j ∈ Finset.Icc m k, σ j ω ^ 2)) :=
        Real.continuous_exp.comp_stronglyMeasurable
          ((hsum_ν_meas.const_mul t).sub (hsum_σ_meas.const_mul (3 / 4 * t ^ 2)))
      rcases integrable_and_integral_mul_le_of_condExp_le_one (ℱ.le k) hf_meas
          (fun _ ↦ (Real.exp_pos _).le) hf_int (fun _ ↦ (Real.exp_pos _).le) hg_int hg_ce
          with ⟨hprod_int, hprod_le⟩
      have hsplit : (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.Icc m (k + 1), ν j ω -
          3 / 4 * t ^ 2 * ∑ j ∈ Finset.Icc m (k + 1), σ j ω ^ 2)) =
          fun ω ↦ Real.exp (t * ∑ j ∈ Finset.Icc m k, ν j ω -
            3 / 4 * t ^ 2 * ∑ j ∈ Finset.Icc m k, σ j ω ^ 2) *
            Real.exp (t * ν (k + 1) ω - 3 / 4 * t ^ 2 * σ (k + 1) ω ^ 2) := by
        ext ω
        rw [← Real.exp_add, Finset.sum_Icc_succ_top hmk, Finset.sum_Icc_succ_top hmk]
        congr 1
        ring
      rw [hsplit]
      exact ⟨hprod_int, hprod_le.trans hf_le⟩
    · have hempty : Finset.Icc m (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hempty]

/-- **Predictable-scale sub-Gaussian martingale concentration**: for an adapted martingale
difference sequence `ν` on `Finset.Icc m n` (`1 ≤ m`) with nonnegative predictable scales `σ k`
(`StronglyMeasurable[ℱ (k - 1)] (σ k)`) satisfying `μ[ν k | ℱ (k - 1)] =ᵐ[μ] 0`,
`μ[exp (Z k) | ℱ (k - 1)] ≤ᵐ[μ] exp 1`, `ν k ^ 2 ≤ᵐ[μ] σ k ^ 2 * Z k`, and an almost-sure
deterministic total variance bound `∑ k ∈ Finset.Icc m n, σ k ω ^ 2 ≤ B` (`0 ≤ B`), every `Λ ≥ 0`
satisfies `μ.real {ω | Λ * √B < ∑ k ∈ Finset.Icc m n, ν k ω} ≤ exp (-Λ ^ 2 / 3)`. -/
theorem subgaussian_martingale_concentration_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {ν Z σ : ℕ → Ω → ℝ} {m n : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B)
    (hσ_meas : ∀ k ∈ Finset.Icc m n, StronglyMeasurable[ℱ (k - 1)] (σ k))
    (hσ_nn : ∀ k ∈ Finset.Icc m n, ∀ ω, 0 ≤ σ k ω)
    (hν_adapt : ∀ k ∈ Finset.Icc m n, StronglyMeasurable[ℱ k] (ν k))
    (hν_int : ∀ k ∈ Finset.Icc m n, Integrable (ν k) μ)
    (hZ_nn : ∀ k ∈ Finset.Icc m n, ∀ ω, 0 ≤ Z k ω)
    (hZ_int : ∀ k ∈ Finset.Icc m n, Integrable (fun ω ↦ Real.exp (Z k ω)) μ)
    (hmean : ∀ k ∈ Finset.Icc m n, μ[ν k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hsubg : ∀ k ∈ Finset.Icc m n,
      μ[fun ω ↦ Real.exp (Z k ω) | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ Real.exp 1)
    (hsq : ∀ k ∈ Finset.Icc m n, ∀ᵐ ω ∂μ, ν k ω ^ 2 ≤ σ k ω ^ 2 * Z k ω)
    (hvar_le : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.Icc m n, σ k ω ^ 2 ≤ B)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    μ.real {ω | Λ * Real.sqrt B < ∑ k ∈ Finset.Icc m n, ν k ω} ≤ Real.exp (-Λ ^ 2 / 3) := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hν_zero : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc m n, ν k ω = 0 := by
      have hall_sq : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc m n, ν k ω ^ 2 ≤ σ k ω ^ 2 * Z k ω := by
        rw [eventually_all_finset]; exact hsq
      filter_upwards [hvar_le, hall_sq] with ω hω_sum hω_sq k hk
      have hσ0 : σ k ω ^ 2 = 0 := by
        have hsum_eq : ∑ j ∈ Finset.Icc m n, σ j ω ^ 2 = 0 :=
          le_antisymm hω_sum (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (σ j ω))).mp hsum_eq k hk
      have hle := hω_sq k hk
      rw [hσ0, zero_mul] at hle
      nlinarith
    have hnull : μ {ω | Λ * Real.sqrt 0 < ∑ k ∈ Finset.Icc m n, ν k ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hν_zero] with ω hω
      rw [Real.sqrt_zero, mul_zero, Finset.sum_eq_zero hω]
      exact lt_irrefl 0
    have hreal0 : μ.real {ω | Λ * Real.sqrt 0 < ∑ k ∈ Finset.Icc m n, ν k ω} = 0 := by
      rw [Measure.real, hnull]; simp
    rw [hreal0]
    exact (Real.exp_pos _).le
  · rcases hΛ.eq_or_lt with rfl | hΛ_pos
    · simp
    · let V : ℝ := Real.sqrt B
      have hV_pos : 0 < V := Real.sqrt_pos.mpr hB_pos
      have hV_sq : V ^ 2 = B := Real.sq_sqrt hB_pos.le
      let t : ℝ := 2 * Λ / (3 * V)
      have ht_pos : 0 < t := div_pos (by positivity) (by positivity)
      rcases integrable_and_integral_exp_supermartingale_le_one hm n ht_pos.le hσ_meas hσ_nn
          hν_adapt hν_int hZ_nn hZ_int hmean hsubg hsq with ⟨hM_int, hM_le⟩
      let M : Ω → ℝ := fun ω ↦ Real.exp (t * ∑ k ∈ Finset.Icc m n, ν k ω -
        3 / 4 * t ^ 2 * ∑ k ∈ Finset.Icc m n, σ k ω ^ 2)
      let c_thresh : ℝ := Real.exp (t * (Λ * V) - 3 / 4 * t ^ 2 * B)
      have hc_pos : 0 < c_thresh := Real.exp_pos _
      have hae_sub : μ {ω | Λ * V < ∑ k ∈ Finset.Icc m n, ν k ω} ≤
          μ {ω | c_thresh ≤ M ω} := by
        refine measure_mono_ae ?_
        filter_upwards [hvar_le] with ω hω hlt
        refine Real.exp_le_exp.mpr ?_
        have h1 : t * (Λ * V) ≤ t * ∑ k ∈ Finset.Icc m n, ν k ω :=
          mul_le_mul_of_nonneg_left hlt.le ht_pos.le
        have h2 : 3 / 4 * t ^ 2 * ∑ k ∈ Finset.Icc m n, σ k ω ^ 2 ≤ 3 / 4 * t ^ 2 * B :=
          mul_le_mul_of_nonneg_left hω (by positivity)
        linarith
      have hmono : μ.real {ω | Λ * V < ∑ k ∈ Finset.Icc m n, ν k ω} ≤
          μ.real {ω | c_thresh ≤ M ω} := by
        simp only [Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top μ _) hae_sub
      have hmarkov : c_thresh * μ.real {ω | c_thresh ≤ M ω} ≤ ∫ ω, M ω ∂μ :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦ (Real.exp_pos _).le) hM_int _
      have hmul_le : c_thresh * μ.real {ω | Λ * V < ∑ k ∈ Finset.Icc m n, ν k ω} ≤ 1 :=
        (mul_le_mul_of_nonneg_left hmono hc_pos.le).trans (hmarkov.trans hM_le)
      rw [← le_div_iff₀' hc_pos] at hmul_le
      refine hmul_le.trans_eq ?_
      dsimp only [c_thresh]
      rw [one_div, ← Real.exp_neg]
      congr 1
      rw [← hV_sq]
      dsimp only [t]
      field_simp [hV_pos.ne']
      ring

end Papers.arxiv_2604_06525

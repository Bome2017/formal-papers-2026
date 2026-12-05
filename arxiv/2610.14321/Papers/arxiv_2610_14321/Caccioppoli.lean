module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_14321.FirstVariation
public import Papers.arxiv_2610_14321.Integrand
public import Papers.arxiv_2610_14321.MeasureHelpers

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrated Hessian Bilinear Forms and Global Caccioppoli Decay on `ℝ²`

This module defines the segment-averaged Hessian bilinear and quadratic forms
`hessianAvgBilin` and `hessianAvgForm` associated to an admissible integrand `f`, establishes
their nonnegativity, strict positivity, Cauchy–Schwarz / Young inequalities, and fundamental
theorem of calculus representations, and proves the general global Caccioppoli decay theorem on
concentric planar balls used in both the Liouville theorem (Theorem 1.2) and the uniqueness
theorem (Theorem 2.1 / Remark 2.2).

## Main declarations

* `Papers.«arxiv-2610.14321».hessianAvgBilin`, `Papers.«arxiv-2610.14321».hessianAvgForm`:
  averaged second-derivative bilinear and quadratic forms along `[0, 1]`.
* `Papers.«arxiv-2610.14321».hessianAvgForm_nonneg`, `Papers.«arxiv-2610.14321».hessianAvgForm_pos`,
  `Papers.«arxiv-2610.14321».two_mul_abs_hessianAvgBilin_le_of_pos`: positivity and Young-type
  bounds.
* `Papers.«arxiv-2610.14321».ae_eq_zero_of_caccioppoli_ball`: global Caccioppoli decay implying
  `P =ᵐ[volume] 0` and vanishing of nonnegative singular remainders on every ball.

## Source correspondence

Read against `main.tex`: Equations `(2.3)`–`(2.6)` and `(2.12)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

section HessianForms

/-- Segment-averaged Hessian bilinear form
`∫_{0}^{1} D²f(A + t P)(Q₁, Q₂) dt` for an integrand `f : ℝ^{2 × N} → ℝ`. -/
def hessianAvgBilin {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (A P Q₁ Q₂ : Matrix (Fin 2) (Fin N) ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂

/-- Segment-averaged Hessian quadratic form `hessianAvgBilin f A P Q Q`. -/
def hessianAvgForm {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (A P Q : Matrix (Fin 2) (Fin N) ℝ) : ℝ :=
  hessianAvgBilin f A P Q Q

/-- Definitional equality expanding `hessianAvgBilin`. -/
theorem hessianAvgBilin_def {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (A P Q₁ Q₂ : Matrix (Fin 2) (Fin N) ℝ) :
    hessianAvgBilin f A P Q₁ Q₂ =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂ := by
  unfold hessianAvgBilin
  rfl

/-- Definitional equality expanding `hessianAvgForm`. -/
theorem hessianAvgForm_def {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (A P Q : Matrix (Fin 2) (Fin N) ℝ) :
    hessianAvgForm f A P Q =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q Q := by
  unfold hessianAvgForm hessianAvgBilin
  rfl

/-- Left scaling of `hessianAvgBilin`. -/
theorem hessianAvgBilin_smul_left {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    (A P Q₁ Q₂ : Matrix (Fin 2) (Fin N) ℝ) (r : ℝ) :
    hessianAvgBilin f A P (r • Q₁) Q₂ = r * hessianAvgBilin f A P Q₁ Q₂ := by
  simp [hessianAvgBilin_def, intervalIntegral.integral_const_mul]

/-- Quadratic scaling of `hessianAvgForm`. -/
theorem hessianAvgForm_smul {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    (A P Q : Matrix (Fin 2) (Fin N) ℝ) (r : ℝ) :
    hessianAvgForm f A P (r • Q) = r ^ 2 * hessianAvgForm f A P Q := by
  simp only [hessianAvgForm_def, map_smul, smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  ring

private lemma continuous_hessian_line {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (A P Q₁ Q₂ : Matrix (Fin 2) (Fin N) ℝ) :
    Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂) := by
  have hcd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.contDiff.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact ((hcd2.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
    continuous_const).clm_apply continuous_const

/-- Fundamental theorem of calculus representation `Df(A + P)(Q) - Df(A)(Q) = hessianAvgBilin`. -/
theorem fderiv_sub_eq_hessianAvgBilin {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (A P Q : Matrix (Fin 2) (Fin N) ℝ) :
    fderiv ℝ f (A + P) Q - fderiv ℝ f A Q = hessianAvgBilin f A P P Q := by
  rw [hessianAvgBilin_def]
  simpa only [add_sub_cancel_left] using hf.fderiv_sub_eq_integral_hessian A (A + P) Q

/-- Fundamental theorem of calculus representation `Df(P)(P) = hessianAvgForm f 0 P P`. -/
theorem fderiv_self_eq_hessianAvgForm {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (P : Matrix (Fin 2) (Fin N) ℝ) :
    fderiv ℝ f P P = hessianAvgForm f 0 P P := by
  simpa only [hessianAvgForm_def, zero_add] using hf.fderiv_self_eq_integral_hessian P P

/-- Nonnegativity of `hessianAvgForm f A P Q`. -/
theorem hessianAvgForm_nonneg {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (A P Q : Matrix (Fin 2) (Fin N) ℝ) :
    0 ≤ hessianAvgForm f A P Q := by
  rw [hessianAvgForm_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hf.hessian_nonneg (A + t • P) Q

/-- Strict positivity of `hessianAvgForm f A P Q` whenever `P ≠ 0` and `Q ≠ 0`. -/
theorem hessianAvgForm_pos {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] {A P Q : Matrix (Fin 2) (Fin N) ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    0 < hessianAvgForm f A P Q := by
  have hs : ∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ A + s • P ≠ 0 := by
    by_cases h1 : A + (1 / 2 : ℝ) • P = 0
    · refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, fun h2 ↦ hP ?_⟩
      have hsub : (A + (1 / 2 : ℝ) • P) - (A + (1 / 3 : ℝ) • P) = (1 / 6 : ℝ) • P := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        norm_num
      rw [h1, h2, sub_zero] at hsub
      exact (smul_eq_zero.1 hsub.symm).resolve_left (by norm_num)
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, h1⟩
  obtain ⟨s, hs, hAs⟩ := hs
  rw [hessianAvgForm_def, intervalIntegral.integral_of_le zero_le_one]
  refine (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t ↦ hf.hessian_nonneg (A + t • P) Q)
    (continuous_hessian_line A P Q Q).integrableOn_Ioc).2 ?_
  have hpos_s : 0 < fderiv ℝ (fderiv ℝ f) (A + s • P) Q Q := hf.hessian_pos (A + s • P) Q hAs hQ
  have hopen : IsOpen {t : ℝ | 0 < fderiv ℝ (fderiv ℝ f) (A + t • P) Q Q} :=
    isOpen_lt continuous_const (continuous_hessian_line A P Q Q)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1 hopen s hpos_s
  let a : ℝ := max 0 (s - δ / 2)
  let b : ℝ := min 1 (s + δ / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    refine ⟨⟨zero_lt_one, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
  have hsub_Ioc : Ioc a b ⊆ Ioc (0 : ℝ) 1 := fun t ht ↦
    ⟨lt_of_le_of_lt (le_max_left 0 _) ht.1, ht.2.trans (min_le_left 1 _)⟩
  have hsub_supp : Ioc a b ⊆ Function.support (fun t ↦ fderiv ℝ (fderiv ℝ f) (A + t • P) Q Q) := by
    intro t ht
    have hdist : dist t s < δ := by
      rw [Real.dist_eq, abs_lt]
      have ha1 : s - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      have hb1 : t ≤ s + δ / 2 := ht.2.trans (min_le_right _ _)
      constructor <;> linarith
    exact ne_of_gt (hδ_ball hdist)
  have hpos_meas : (0 : ℝ≥0∞) < volume.restrict (Ioc (0 : ℝ) 1) (Ioc a b) := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.2 hsub_Ioc, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  exact lt_of_lt_of_le hpos_meas (measure_mono hsub_supp)

/-- Upper quadratic bound `hessianAvgForm f A P Q ≤ M * ‖Q‖ ^ 2` from `‖D²f‖ ≤ M`. -/
theorem hessianAvgForm_le_mul_norm_sq {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] {M : ℝ} (hM : ∀ p, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M)
    (A P Q : Matrix (Fin 2) (Fin N) ℝ) :
    hessianAvgForm f A P Q ≤ M * ‖Q‖ ^ 2 := by
  rw [hessianAvgForm_def]
  have hle : ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q Q ≤
      ∫ _ in (0 : ℝ)..1, M * ‖Q‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_hessian_line A P Q Q).intervalIntegrable 0 1)
      intervalIntegrable_const fun t _ ↦ ?_
    calc fderiv ℝ (fderiv ℝ f) (A + t • P) Q Q
        ≤ |fderiv ℝ (fderiv ℝ f) (A + t • P) Q Q| := le_abs_self _
      _ = ‖fderiv ℝ (fderiv ℝ f) (A + t • P) Q Q‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (A + t • P)‖ * ‖Q‖ * ‖Q‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ M * ‖Q‖ * ‖Q‖ := by
          gcongr
          exact hM _
      _ = M * ‖Q‖ ^ 2 := by ring
  simpa using hle

/-- Pointwise Young-type inequality `2 * |hessianAvgBilin f A P Q₁ Q₂| ≤
hessianAvgForm f A P Q₁ + hessianAvgForm f A P Q₂`. -/
theorem two_mul_abs_hessianAvgBilin_le {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (A P Q₁ Q₂ : Matrix (Fin 2) (Fin N) ℝ) :
    2 * |hessianAvgBilin f A P Q₁ Q₂| ≤
      hessianAvgForm f A P Q₁ + hessianAvgForm f A P Q₂ := by
  rw [hessianAvgBilin_def, hessianAvgForm_def, hessianAvgForm_def]
  have hpt : ∀ t : ℝ,
      2 * |fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂| ≤
        fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₁ +
          fderiv ℝ (fderiv ℝ f) (A + t • P) Q₂ Q₂ := fun t ↦ by
    have hcs := hf.hessian_cauchy_schwarz (A + t • P) Q₁ Q₂
    have ha := hf.hessian_nonneg (A + t • P) Q₁
    have hb := hf.hessian_nonneg (A + t • P) Q₂
    have hsq : (2 * |fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂|) ^ 2 ≤
        (fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₁ +
          fderiv ℝ (fderiv ℝ f) (A + t • P) Q₂ Q₂) ^ 2 := by
      nlinarith [sq_nonneg (fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₁ -
        fderiv ℝ (fderiv ℝ f) (A + t • P) Q₂ Q₂)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hint_abs :
      |∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂| ≤
        ∫ t in (0 : ℝ)..1, |fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hint_sum :
      (∫ t in (0 : ℝ)..1, |fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂|) ≤
        ∫ t in (0 : ℝ)..1,
          (fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₁ +
            fderiv ℝ (fderiv ℝ f) (A + t • P) Q₂ Q₂) / 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_hessian_line A P Q₁ Q₂).abs.intervalIntegrable 0 1)
      (((continuous_hessian_line A P Q₁ Q₁).add
        (continuous_hessian_line A P Q₂ Q₂)).div_const 2 |>.intervalIntegrable 0 1)
      fun t _ ↦ by linarith [hpt t]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((continuous_hessian_line A P Q₁ Q₁).intervalIntegrable 0 1)
      ((continuous_hessian_line A P Q₂ Q₂).intervalIntegrable 0 1)] at hint_sum
  linarith

/-- Scaled Young-type inequality `2 * |hessianAvgBilin f A P Q₁ Q₂| ≤
δ⁻¹ * hessianAvgForm f A P Q₁ + δ * hessianAvgForm f A P Q₂` for every `δ > 0`. -/
theorem two_mul_abs_hessianAvgBilin_le_of_pos {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] {δ : ℝ} (hδ : 0 < δ)
    (A P Q₁ Q₂ : Matrix (Fin 2) (Fin N) ℝ) :
    2 * |hessianAvgBilin f A P Q₁ Q₂| ≤
      δ⁻¹ * hessianAvgForm f A P Q₁ + δ * hessianAvgForm f A P Q₂ := by
  let s : ℝ := Real.sqrt δ
  have hs_pos : 0 < s := Real.sqrt_pos.2 hδ
  have hs_sq : s ^ 2 = δ := Real.sq_sqrt hδ.le
  have h0 := two_mul_abs_hessianAvgBilin_le (f := f) A P (s⁻¹ • Q₁) (s • Q₂)
  have hbil : hessianAvgBilin f A P (s⁻¹ • Q₁) (s • Q₂) = hessianAvgBilin f A P Q₁ Q₂ := by
    simp only [hessianAvgBilin_def, map_smul, smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    have h1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
    calc s * (s⁻¹ * ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂)
        = (s * s⁻¹) * ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂ := by ring
      _ = ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₂ := by rw [h1, one_mul]
  have hq₁ : hessianAvgForm f A P (s⁻¹ • Q₁) = δ⁻¹ * hessianAvgForm f A P Q₁ := by
    simp only [hessianAvgForm_def, map_smul, smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    calc s⁻¹ * (s⁻¹ * ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₁)
        = (s⁻¹ * s⁻¹) * ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₁ := by ring
      _ = (s ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₁ := by
            rw [← mul_inv, ← sq]
      _ = δ⁻¹ * ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₁ Q₁ := by rw [hs_sq]
  have hq₂ : hessianAvgForm f A P (s • Q₂) = δ * hessianAvgForm f A P Q₂ := by
    simp only [hessianAvgForm_def, map_smul, smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    calc s * (s * ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₂ Q₂)
        = s ^ 2 * ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₂ Q₂ := by ring
      _ = δ * ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (A + t • P) Q₂ Q₂ := by rw [hs_sq]
  rwa [hbil, hq₁, hq₂] at h0

/-- Measurability of `(A, P, Q₁, Q₂) ↦ hessianAvgBilin f A P Q₁ Q₂`. -/
theorem measurable_hessianAvgBilin {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] :
    Measurable (fun x :
        (Matrix (Fin 2) (Fin N) ℝ × Matrix (Fin 2) (Fin N) ℝ) ×
        (Matrix (Fin 2) (Fin N) ℝ × Matrix (Fin 2) (Fin N) ℝ) ↦
      hessianAvgBilin f x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hcd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.contDiff.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hjoint : Continuous (fun p :
      ℝ × ((Matrix (Fin 2) (Fin N) ℝ × Matrix (Fin 2) (Fin N) ℝ) ×
        (Matrix (Fin 2) (Fin N) ℝ × Matrix (Fin 2) (Fin N) ℝ)) ↦
      fderiv ℝ (fderiv ℝ f) (p.2.1.1 + p.1 • p.2.1.2) p.2.2.1 p.2.2.2) := by
    have h1 : Continuous (fun p :
        ℝ × ((Matrix (Fin 2) (Fin N) ℝ × Matrix (Fin 2) (Fin N) ℝ) ×
          (Matrix (Fin 2) (Fin N) ℝ × Matrix (Fin 2) (Fin N) ℝ)) ↦
        p.2.1.1 + p.1 • p.2.1.2) :=
      (continuous_fst.comp (continuous_fst.comp continuous_snd)).add
        (continuous_fst.smul (continuous_snd.comp (continuous_fst.comp continuous_snd)))
    exact ((hcd2.comp h1).clm_apply
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).clm_apply
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  simp_rw [hessianAvgBilin_def, intervalIntegral.integral_of_le zero_le_one]
  exact hjoint.stronglyMeasurable.integral_prod_left.measurable

private lemma caccioppoli_ball_step_gen {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {A B P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin N) ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B) (hP_meas : Measurable P)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hw_meas : AEStronglyMeasurable w volume)
    {Mw : ℝ} (hw_bdd : ∀ᵐ x ∂volume, ‖w x‖ ≤ Mw)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ p, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M)
    {C_grad C_energy : ℝ}
    (hcut : ∀ R : ℝ, 0 < R →
      ContDiff ℝ ∞ (radialCutoff R) ∧
        HasCompactSupport (radialCutoff R) ∧
        tsupport (radialCutoff R) ⊆ Metric.ball 0 (2 * R) ∧
        (∀ x, 0 ≤ radialCutoff R x ∧ radialCutoff R x ≤ 1) ∧
        (∀ x ∈ Metric.ball 0 R, radialCutoff R x = 1) ∧
        (∀ x ∈ Metric.ball 0 R, fderiv ℝ (radialCutoff R) x = 0) ∧
        (∀ x, ‖fderiv ℝ (radialCutoff R) x‖ ≤ C_grad / R) ∧
        ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R,
          ‖fderiv ℝ (radialCutoff R) x‖ ^ 2 ≤ C_energy)
    (S : ℝ → ℝ)
    (hcacc : ∀ R : ℝ, 0 < R →
      let η := radialCutoff R
      let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
        ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
      IntegrableOn (fun x ↦ hessianAvgForm f (A x) (B x) (P x)) Ω volume ∧
      (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f (A x) (B x) (P x)) + S R ≤
        -2 * ∫ x in Ω, η x *
          hessianAvgBilin f (A x) (B x) (P x) (outerProd (scalarGrad η x) (w x)))
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ hessianAvgForm f (A x) (B x) (P x)
    let K : ℝ := 4 * M * Mw ^ 2 * C_energy
    IntegrableOn q (Metric.ball 0 (2 * R)) volume ∧
    (∫ x in Metric.ball 0 R, q x) +
      (1 - δ⁻¹) * (∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R,
        (radialCutoff R x) ^ 2 * q x) + S R ≤ δ * K := by
  let w' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := hw_meas.mk w
  have hw'_meas : Measurable w' := hw_meas.stronglyMeasurable_mk.measurable
  have hww' : w =ᵐ[volume] w' := hw_meas.ae_eq_mk
  have hw'_bdd : ∀ᵐ x ∂volume, ‖w' x‖ ≤ Mw := by
    filter_upwards [hw_bdd, hww'] with x hx hxeq
    rwa [← hxeq]
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ hessianAvgForm f (A x) (B x) (P x)
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦ hessianAvgForm_nonneg (A x) (B x) (P x)
  have hq_meas : Measurable q :=
    measurable_hessianAvgBilin.comp ((hA_meas.prodMk hB_meas).prodMk (hP_meas.prodMk hP_meas))
  let K : ℝ := 4 * M * Mw ^ 2 * C_energy
  obtain ⟨hη_cd, _, _, hη_01, hη_one, hη_fd0, _, hη_en⟩ := hcut R hR
  obtain ⟨hq_int2, hmain⟩ := hcacc R hR
  let B₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
  let B₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)
  let Ann := B₂ \ B₁
  let η := radialCutoff R
  let Q : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin N) ℝ :=
    fun x ↦ outerProd (scalarGrad η x) (w' x)
  have hB₁_sub : B₁ ⊆ B₂ := Metric.ball_subset_ball (by linarith)
  have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB₂_meas : MeasurableSet B₂ := Metric.isOpen_ball.measurableSet
  have hAnn_meas : MeasurableSet Ann := hB₂_meas.diff hB₁_meas
  have hη_cont : Continuous η := hη_cd.continuous
  have hfd_cont : Continuous (fderiv ℝ η) :=
    hη_cd.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hQ_meas : Measurable Q := by
    refine measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦ ?_
    have h1 : Measurable (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j (1 : ℝ))) := by
      have heq : (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j (1 : ℝ))) =
          fun x ↦ fderiv ℝ η x (EuclideanSpace.single j (1 : ℝ)) :=
        funext fun x ↦ (hη_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
      rw [heq]
      exact (hfd_cont.clm_apply continuous_const).measurable
    have h2 : Measurable (fun x ↦ w' x k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).measurable.comp hw'_meas
    exact h1.mul h2
  have hQ_zero_B₁ : ∀ x ∈ B₁, Q x = 0 := fun x hx ↦ by
    have hfd0 := hη_fd0 x hx
    have hsg0 : scalarGrad η x = 0 := by
      ext j
      rw [scalarGrad_apply, (hη_cd.differentiable (by simp) x).lineDeriv_eq_fderiv, hfd0]
      simp
    simp [Q, hsg0]
  have hQ_norm_sq : ∀ᵐ x ∂volume, ‖Q x‖ ^ 2 ≤ 4 * Mw ^ 2 * ‖fderiv ℝ η x‖ ^ 2 := by
    filter_upwards [hw'_bdd] with x hx
    have hd : DifferentiableAt ℝ η x := (hη_cd.differentiable (by simp)) x
    have h1 : ‖Q x‖ ≤ 2 * Mw * ‖fderiv ℝ η x‖ := by
      calc ‖Q x‖
          ≤ Real.sqrt 2 * ‖scalarGrad η x‖ * ‖w' x‖ := norm_outerProd_le _ _
        _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ η x‖) * Mw := by
            gcongr
            exact norm_scalarGrad_le hd
        _ = (Real.sqrt 2 * Real.sqrt 2) * Mw * ‖fderiv ℝ η x‖ := by ring
        _ = 2 * Mw * ‖fderiv ℝ η x‖ := by rw [Real.mul_self_sqrt (by norm_num)]
    have hsq := pow_le_pow_left₀ (norm_nonneg (Q x)) h1 2
    calc ‖Q x‖ ^ 2 ≤ (2 * Mw * ‖fderiv ℝ η x‖) ^ 2 := hsq
      _ = 4 * Mw ^ 2 * ‖fderiv ℝ η x‖ ^ 2 := by ring
  let err : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ hessianAvgForm f (A x) (B x) (Q x)
  have herr_meas : Measurable err :=
    measurable_hessianAvgBilin.comp ((hA_meas.prodMk hB_meas).prodMk (hQ_meas.prodMk hQ_meas))
  have herr_nonneg : ∀ x, 0 ≤ err x := fun x ↦ hessianAvgForm_nonneg (A x) (B x) (Q x)
  have herr_bound_ae : ∀ᵐ x ∂volume, err x ≤ 4 * M * Mw ^ 2 * ‖fderiv ℝ η x‖ ^ 2 := by
    filter_upwards [hQ_norm_sq] with x hx
    calc err x ≤ M * ‖Q x‖ ^ 2 := hessianAvgForm_le_mul_norm_sq hM (A x) (B x) (Q x)
      _ ≤ M * (4 * Mw ^ 2 * ‖fderiv ℝ η x‖ ^ 2) := mul_le_mul_of_nonneg_left hx hM_nn
      _ = 4 * M * Mw ^ 2 * ‖fderiv ℝ η x‖ ^ 2 := by ring
  have hfd_sq_int : IntegrableOn (fun x ↦ ‖fderiv ℝ η x‖ ^ 2) B₂ volume := by
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ η x‖ ^ 2) := hfd_cont.norm.pow 2
    exact hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R))
      |>.mono_set Metric.ball_subset_closedBall
  have herr_int2 : IntegrableOn err B₂ volume := by
    refine (hfd_sq_int.const_mul (4 * M * Mw ^ 2)).mono' herr_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae herr_bound_ae] with x hx
    rw [Real.norm_of_nonneg (herr_nonneg x)]
    exact hx
  have herr_Ann_le : ∫ x in Ann, err x ≤ K := by
    have hmono : ∫ x in Ann, err x ≤ ∫ x in Ann, 4 * M * Mw ^ 2 * ‖fderiv ℝ η x‖ ^ 2 :=
      setIntegral_mono_ae_restrict (herr_int2.mono_set Set.sdiff_subset)
        ((hfd_sq_int.mono_set Set.sdiff_subset).const_mul (4 * M * Mw ^ 2))
        (ae_restrict_of_ae herr_bound_ae)
    rw [integral_const_mul] at hmono
    calc ∫ x in Ann, err x
        ≤ (4 * M * Mw ^ 2) * ∫ x in Ann, ‖fderiv ℝ η x‖ ^ 2 := hmono
      _ ≤ (4 * M * Mw ^ 2) * C_energy :=
          mul_le_mul_of_nonneg_left hη_en (by positivity)
      _ = K := rfl
  let cross : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ η x * hessianAvgBilin f (A x) (B x) (P x) (Q x)
  have hcross_meas : Measurable cross :=
    hη_cont.measurable.mul
      (measurable_hessianAvgBilin.comp ((hA_meas.prodMk hB_meas).prodMk (hP_meas.prodMk hQ_meas)))
  have hcross_pt : ∀ x, 2 * |cross x| ≤ δ⁻¹ * ((η x) ^ 2 * q x) + δ * err x := fun x ↦ by
    have h0 := two_mul_abs_hessianAvgBilin_le_of_pos (f := f) hδ (A x) (B x) (η x • P x) (Q x)
    have hbil : hessianAvgBilin f (A x) (B x) (η x • P x) (Q x) = cross x := by
      simp only [cross, hessianAvgBilin_def, map_smul, smul_apply, smul_eq_mul,
        intervalIntegral.integral_const_mul]
    have hform : hessianAvgForm f (A x) (B x) (η x • P x) = (η x) ^ 2 * q x := by
      simp only [q, hessianAvgForm_def, map_smul, smul_apply, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    rwa [hbil, hform] at h0
  have hlhs_int2 : IntegrableOn (fun x ↦ (η x) ^ 2 * q x) B₂ volume := by
    refine hq_int2.mono' ((hη_cont.pow 2).measurable.mul hq_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq_nonneg x))]
    have hsq_le : (η x) ^ 2 ≤ 1 := by
      have h01 := hη_01 x
      nlinarith
    exact mul_le_of_le_one_left (hq_nonneg x) hsq_le
  have hcross_int2 : IntegrableOn cross B₂ volume := by
    refine (((hlhs_int2.const_mul δ⁻¹).add (herr_int2.const_mul δ)).div_const 2).mono'
      hcross_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    linarith [hcross_pt x]
  have hcross_B₁ : ∀ x ∈ B₁, cross x = 0 := fun x hx ↦ by
    simp [cross, hessianAvgBilin_def, hQ_zero_B₁ x hx]
  have hcross_split :
      (∫ x in B₂, cross x) = ∫ x in Ann, cross x := by
    have h1 := integral_inter_add_sdiff hB₁_meas hcross_int2
    rw [Set.inter_eq_right.2 hB₁_sub] at h1
    have h0 : ∫ x in B₁, cross x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hcross_B₁
    linarith
  have hcross_bound : -2 * ∫ x in Ann, cross x ≤
      δ⁻¹ * (∫ x in Ann, (η x) ^ 2 * q x) + δ * ∫ x in Ann, err x := by
    have hrhs_int : IntegrableOn (fun x ↦ δ⁻¹ * ((η x) ^ 2 * q x) + δ * err x) Ann volume :=
      ((hlhs_int2.mono_set Set.sdiff_subset).const_mul δ⁻¹).add
        ((herr_int2.mono_set Set.sdiff_subset).const_mul δ)
    have habs : |-2 * ∫ x in Ann, cross x| ≤
        δ⁻¹ * (∫ x in Ann, (η x) ^ 2 * q x) + δ * ∫ x in Ann, err x := by
      calc |-2 * ∫ x in Ann, cross x|
          = 2 * |∫ x in Ann, cross x| := by rw [abs_mul]; norm_num
        _ ≤ 2 * ∫ x in Ann, |cross x| :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
        _ = ∫ x in Ann, 2 * |cross x| := (integral_const_mul 2 _).symm
        _ ≤ ∫ x in Ann, (δ⁻¹ * ((η x) ^ 2 * q x) + δ * err x) :=
            setIntegral_mono_on ((hcross_int2.mono_set Set.sdiff_subset).abs.const_mul 2)
              hrhs_int hAnn_meas fun x _ ↦ hcross_pt x
        _ = δ⁻¹ * (∫ x in Ann, (η x) ^ 2 * q x) + δ * ∫ x in Ann, err x := by
            rw [integral_add ((hlhs_int2.mono_set Set.sdiff_subset).const_mul δ⁻¹)
              ((herr_int2.mono_set Set.sdiff_subset).const_mul δ),
              integral_const_mul, integral_const_mul]
    exact (le_abs_self _).trans habs
  have hlhs_split :
      (∫ x in B₂, (η x) ^ 2 * q x) =
        (∫ x in B₁, q x) + ∫ x in Ann, (η x) ^ 2 * q x := by
    have h1 := integral_inter_add_sdiff hB₁_meas hlhs_int2
    rw [Set.inter_eq_right.2 hB₁_sub] at h1
    have hB₁_eq : (∫ x in B₁, (η x) ^ 2 * q x) = ∫ x in B₁, q x := by
      refine setIntegral_congr_fun hB₁_meas fun x hx ↦ ?_
      dsimp only [η]
      rw [hη_one x hx]
      ring
    linarith
  have hcross_w :
      (∫ x in B₂, η x * hessianAvgBilin f (A x) (B x) (P x) (outerProd (scalarGrad η x) (w x))) =
        ∫ x in B₂, cross x := by
    refine setIntegral_congr_ae hB₂_meas ?_
    filter_upwards [hww'] with x hx _
    simp only [cross, Q, hx]
  have hmain' : (∫ x in B₂, (η x) ^ 2 * q x) + S R ≤ -2 * ∫ x in B₂, cross x := by
    rw [← hcross_w]
    exact hmain
  refine ⟨hq_int2, ?_⟩
  rw [hcross_split, hlhs_split] at hmain'
  have hδK : δ * ∫ x in Ann, err x ≤ δ * K :=
    mul_le_mul_of_nonneg_left herr_Ann_le hδ.le
  linarith

/-- **Global Caccioppoli decay with distinct base segment**: if `A, B, P` are measurable matrix
fields with `P x ≠ 0 → B x ≠ 0`, `w` is essentially bounded on `ℝ²`, and `S : ℝ → ℝ` is nonnegative
and satisfies the Caccioppoli inequality against `radialCutoff R` on `Metric.ball 0 (2 * R)` for
every `R > 0`, then `P =ᵐ[volume] 0` and `S R = 0` for every `R > 0`. -/
theorem ae_eq_zero_of_caccioppoli_ball_with_base {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {A B P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin N) ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B) (hP_meas : Measurable P)
    (hBP : ∀ x, P x ≠ 0 → B x ≠ 0)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hw_meas : AEStronglyMeasurable w volume)
    {Mw : ℝ} (hw_bdd : ∀ᵐ x ∂volume, ‖w x‖ ≤ Mw)
    (S : ℝ → ℝ) (hS_nonneg : ∀ R : ℝ, 0 < R → 0 ≤ S R)
    (hcacc : ∀ R : ℝ, 0 < R →
      let η := radialCutoff R
      let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
        ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
      IntegrableOn (fun x ↦ hessianAvgForm f (A x) (B x) (P x)) Ω volume ∧
      (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f (A x) (B x) (P x)) + S R ≤
        -2 * ∫ x in Ω, η x *
          hessianAvgBilin f (A x) (B x) (P x) (outerProd (scalarGrad η x) (w x))) :
    (P =ᵐ[volume] 0) ∧ ∀ R : ℝ, 0 < R → S R = 0 := by
  obtain ⟨M, hM_nn, hM⟩ := IsAdmissibleIntegrand.hessian_bound f
  obtain ⟨C_grad, hCg_nn, C_energy, hCe_nn, hcut⟩ := exists_radialCutoff_bounds
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ hessianAvgForm f (A x) (B x) (P x)
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦ hessianAvgForm_nonneg (A x) (B x) (P x)
  have hq_meas : Measurable q :=
    measurable_hessianAvgBilin.comp ((hA_meas.prodMk hB_meas).prodMk (hP_meas.prodMk hP_meas))
  let K : ℝ := 4 * M * Mw ^ 2 * C_energy
  have hK_nn : 0 ≤ K := by positivity
  have hstep : ∀ (R δ : ℝ), 0 < R → 0 < δ →
      IntegrableOn q (Metric.ball 0 (2 * R)) volume ∧
      (∫ x in Metric.ball 0 R, q x) +
        (1 - δ⁻¹) * (∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R,
          (radialCutoff R x) ^ 2 * q x) + S R ≤ δ * K :=
    fun R δ hR hδ ↦ caccioppoli_ball_step_gen hA_meas hB_meas hP_meas hw_meas hw_bdd
      hM_nn hM hcut S hcacc hR hδ
  have hI_bound : ∀ R : ℝ, 0 < R → ∫ x in Metric.ball 0 R, q x ≤ K := fun R hR ↦ by
    obtain ⟨_, hle⟩ := hstep R 1 hR zero_lt_one
    simp only [inv_one, sub_self, zero_mul, add_zero, one_mul] at hle
    linarith [hS_nonneg R hR]
  have hI_int : ∀ R : ℝ, 0 < R → IntegrableOn q (Metric.ball 0 R) volume := fun R hR ↦
    (hstep R 1 hR zero_lt_one).1.mono_set (Metric.ball_subset_ball (by linarith))
  let g : ℝ → ℝ := fun R ↦ if 0 < R then ∫ x in Metric.ball 0 R, q x else 0
  have hg_mono : Monotone g := by
    intro R₁ R₂ hR12
    by_cases h1 : 0 < R₁
    · have h2 : 0 < R₂ := lt_of_lt_of_le h1 hR12
      simp only [g, h1, h2, ↓reduceIte]
      exact setIntegral_mono_set (hI_int R₂ h2) (ae_of_all _ hq_nonneg)
        (Eventually.of_forall (Metric.ball_subset_ball hR12))
    · by_cases h2 : 0 < R₂
      · simp only [g, h1, h2, ↓reduceIte]
        exact setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦ hq_nonneg x
      · simp only [g, h1, h2, ↓reduceIte, le_rfl]
  have hg_bdd : BddAbove (Set.range g) := by
    refine ⟨max K 0, ?_⟩
    rintro _ ⟨R, rfl⟩
    by_cases hR : 0 < R
    · simp only [g, hR, ↓reduceIte]
      exact (hI_bound R hR).trans (le_max_left K 0)
    · simp only [g, hR, ↓reduceIte, le_max_right]
  let L : ℝ := ⨆ R, g R
  have hL : Tendsto (fun R : ℝ ↦ ∫ x in Metric.ball 0 R, q x) atTop (𝓝 L) :=
    (tendsto_atTop_ciSup hg_mono hg_bdd).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by simp [g, hR])
  have hL2 : Tendsto (fun R : ℝ ↦ ∫ x in Metric.ball 0 (2 * R), q x) atTop (𝓝 L) :=
    hL.comp (tendsto_id.const_mul_atTop (by norm_num))
  have hann_tendsto :
      Tendsto (fun R : ℝ ↦ ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, q x)
        atTop (𝓝 0) := by
    have hsub := hL2.sub hL
    rw [sub_self] at hsub
    refine hsub.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
    have h1 := integral_inter_add_sdiff
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R))
      (t := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
      Metric.isOpen_ball.measurableSet (hI_int (2 * R) (by positivity))
    rw [Set.inter_eq_right.2 (Metric.ball_subset_ball (by linarith : R ≤ 2 * R))] at h1
    linarith
  have hL_le : ∀ δ : ℝ, 0 < δ → L ≤ δ * K := by
    intro δ hδ
    have hlim : Tendsto
        (fun R : ℝ ↦ δ⁻¹ * ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, q x)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hann_tendsto.const_mul δ⁻¹
    have hlim_rhs : Tendsto
        (fun R : ℝ ↦ (δ⁻¹ * ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, q x) + δ * K)
        atTop (𝓝 (δ * K)) := by
      have h0 := hlim.add (tendsto_const_nhds (x := δ * K))
      rwa [zero_add] at h0
    refine le_of_tendsto_of_tendsto hL hlim_rhs
      (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
    obtain ⟨_, hle⟩ := hstep R δ hR hδ
    obtain ⟨_, _, _, hη_01, _, _, _, _⟩ := hcut R hR
    let Ann := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
    have hAnn_meas : MeasurableSet Ann :=
      Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hη_le_q : (∫ x in Ann, (radialCutoff R x) ^ 2 * q x) ≤ ∫ x in Ann, q x := by
      refine setIntegral_mono_on
        ((hI_int (2 * R) (by positivity)).mono_set Set.sdiff_subset |>.mono'
          (((hcut R hR).1.continuous.pow 2).measurable.mul hq_meas).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_))
        ((hI_int (2 * R) (by positivity)).mono_set Set.sdiff_subset)
        hAnn_meas fun x _ ↦ ?_
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq_nonneg x))]
        have h01 := hη_01 x
        exact mul_le_of_le_one_left (hq_nonneg x) (by nlinarith)
      · have h01 := hη_01 x
        exact mul_le_of_le_one_left (hq_nonneg x) (by nlinarith)
    have hη_nonneg : 0 ≤ ∫ x in Ann, (radialCutoff R x) ^ 2 * q x :=
      setIntegral_nonneg hAnn_meas fun x _ ↦ mul_nonneg (sq_nonneg _) (hq_nonneg x)
    have hS0 := hS_nonneg R hR
    have hδ_pos : 0 ≤ δ⁻¹ := inv_nonneg.2 hδ.le
    have h_expand :
        (1 - δ⁻¹) * (∫ x in Ann, (radialCutoff R x) ^ 2 * q x) =
          (∫ x in Ann, (radialCutoff R x) ^ 2 * q x) -
            δ⁻¹ * (∫ x in Ann, (radialCutoff R x) ^ 2 * q x) := by ring
    rw [h_expand] at hle
    have hmul := mul_le_mul_of_nonneg_left hη_le_q hδ_pos
    linarith
  have hL_zero : L = 0 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt; push Not at hgt
      let δ : ℝ := L / (2 * (K + 1))
      have hδ : 0 < δ := by positivity
      have h1 := hL_le δ hδ
      have h2 : δ * K < L := by
        calc δ * K = L * (K / (2 * (K + 1))) := by simp only [δ]; ring
          _ < L * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one (by positivity)]; linarith) hgt
          _ = L := mul_one L
      linarith
    · exact ge_of_tendsto hL (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦
        setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ hq_nonneg _)
  have hI_zero : ∀ R : ℝ, 0 < R → ∫ x in Metric.ball 0 R, q x = 0 := fun R hR ↦ by
    refine le_antisymm ?_
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ hq_nonneg _)
    have hle_L : g R ≤ L := le_ciSup hg_bdd R
    simpa only [g, hR, ↓reduceIte, hL_zero] using hle_L
  refine ⟨?_, fun R hR ↦ ?_⟩
  · have hball_ae : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
        (n + 1 : ℝ)), P x = 0 := fun n ↦ by
      have hR : (0 : ℝ) < n + 1 := by positivity
      have hq0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae (ae_of_all _ hq_nonneg)) (hI_int (n + 1 : ℝ) hR)).1 (hI_zero _ hR)
      filter_upwards [hq0] with x hx
      by_contra hP0
      exact (hessianAvgForm_pos (A := A x) (hBP x hP0) hP0).ne' hx
    change ∀ᵐ x ∂volume, P x = 0
    rw [ae_iff]
    have huniv : {x : EuclideanSpace ℝ (Fin 2) | P x ≠ 0} =
        ⋃ n : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ) ∩
          {x | P x ≠ 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Metric.mem_ball, dist_zero_right]
      refine ⟨fun hx ↦ ⟨⌊‖x‖⌋₊, Nat.lt_floor_add_one ‖x‖, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    rw [huniv]
    refine measure_iUnion_null fun n ↦ ?_
    have h1 := hball_ae n
    rw [ae_iff, Measure.restrict_apply' Metric.isOpen_ball.measurableSet, Set.inter_comm] at h1
    exact h1
  · refine le_antisymm ?_ (hS_nonneg R hR)
    have hδ_le : ∀ δ : ℝ, 0 < δ → S R ≤ δ * K := fun δ hδ ↦ by
      obtain ⟨_, hle⟩ := hstep R δ hR hδ
      obtain ⟨_, _, _, hη_01, _, _, _, _⟩ := hcut R hR
      let Ann := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
      have hAnn_meas : MeasurableSet Ann :=
        Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
      have hAnn0 : ∫ x in Ann, q x = 0 := by
        have h1 := integral_inter_add_sdiff
          (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R))
          (t := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
          Metric.isOpen_ball.measurableSet (hI_int (2 * R) (by positivity))
        rw [Set.inter_eq_right.2 (Metric.ball_subset_ball (by linarith : R ≤ 2 * R)),
          hI_zero R hR, hI_zero (2 * R) (by positivity)] at h1
        linarith
      have hη_zero : ∫ x in Ann, (radialCutoff R x) ^ 2 * q x = 0 := by
        refine le_antisymm ?_
          (setIntegral_nonneg hAnn_meas fun x _ ↦ mul_nonneg (sq_nonneg _) (hq_nonneg x))
        rw [← hAnn0]
        refine setIntegral_mono_on
          ((hI_int (2 * R) (by positivity)).mono_set Set.sdiff_subset |>.mono'
            (((hcut R hR).1.continuous.pow 2).measurable.mul hq_meas).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_))
          ((hI_int (2 * R) (by positivity)).mono_set Set.sdiff_subset)
          hAnn_meas fun x _ ↦ ?_
        · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq_nonneg x))]
          have h01 := hη_01 x
          exact mul_le_of_le_one_left (hq_nonneg x) (by nlinarith)
        · have h01 := hη_01 x
          exact mul_le_of_le_one_left (hq_nonneg x) (by nlinarith)
      rw [hI_zero R hR, hη_zero] at hle
      linarith
    by_contra hgt; push Not at hgt
    let δ : ℝ := S R / (2 * (K + 1))
    have hδ : 0 < δ := by positivity
    have h1 := hδ_le δ hδ
    have h2 : δ * K < S R := by
      calc δ * K = S R * (K / (2 * (K + 1))) := by simp only [δ]; ring
        _ < S R * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one (by positivity)]; linarith) hgt
        _ = S R := mul_one _
    linarith

/-- **Global Caccioppoli decay on concentric planar balls**: if `A, P` are measurable matrix fields,
`w` is essentially bounded on `ℝ²`, and `S : ℝ → ℝ` is nonnegative and satisfies the Caccioppoli
inequality against `radialCutoff R` on `Metric.ball 0 (2 * R)` for every `R > 0`, then
`P =ᵐ[volume] 0` and `S R = 0` for every `R > 0`. -/
theorem ae_eq_zero_of_caccioppoli_ball {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {A P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin N) ℝ}
    (hA_meas : Measurable A) (hP_meas : Measurable P)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hw_meas : AEStronglyMeasurable w volume)
    {Mw : ℝ} (hw_bdd : ∀ᵐ x ∂volume, ‖w x‖ ≤ Mw)
    (S : ℝ → ℝ) (hS_nonneg : ∀ R : ℝ, 0 < R → 0 ≤ S R)
    (hcacc : ∀ R : ℝ, 0 < R →
      let η := radialCutoff R
      let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
        ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
      IntegrableOn (fun x ↦ hessianAvgForm f (A x) (P x) (P x)) Ω volume ∧
      (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f (A x) (P x) (P x)) + S R ≤
        -2 * ∫ x in Ω, η x *
          hessianAvgBilin f (A x) (P x) (P x) (outerProd (scalarGrad η x) (w x))) :
    (P =ᵐ[volume] 0) ∧ ∀ R : ℝ, 0 < R → S R = 0 :=
  ae_eq_zero_of_caccioppoli_ball_with_base hA_meas hP_meas hP_meas (fun _ h ↦ h)
    hw_meas hw_bdd S hS_nonneg hcacc

end HessianForms

end Papers.arxiv_2610_14321

end

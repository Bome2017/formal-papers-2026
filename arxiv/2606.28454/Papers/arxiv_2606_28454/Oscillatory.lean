module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_28454.Model

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Auxiliary Oscillatory-Integral Estimates and the Confocal Decay Law

Formalization of Lemma S1 (`lem:osc`, `supplementary.tex`) and Lemma 1(i) (`lem:delta`,
`main.tex`) of `arXiv:2606.28454v1` ("From Focusing to Con-Focusing: Optimal Power Transfer in
Line-of-Sight Near-Field MIMO", Marouan Mizmizi and Sanzhar Yergaliev) under standard Lean axioms.

- **Lemma S1(i)–(ii)**: 1D quadratic Van der Corput, off-origin stationary-phase, improper Fresnel
  limit, and symmetric truncation error bounds (`norm_integral_exp_quadratic_*`,
  `tendsto_integral_exp_quadratic_symm`).
- **Lemma S1(iii)**: 2D symmetric quadratic oscillatory integral `quadOscIntegral`, gain
  `quadOscGain`, quantitative unit-square bound `exists_const_norm_quadOscIntegral_unit_sub_le`,
  and full-plane convergence `tendsto_quadOscIntegral_atTop`.
- **Lemma 1(i)**: confocal decay law for `quadOscGain` and `continuousGain`
  (`exists_threshold_abs_*`, `exists_bounds_*`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2606_28454

/-! ### Part 1: 1D Quadratic Van der Corput Estimates -/

/-- Second-derivative Van der Corput bound on any subinterval `[a, u]` for a nondegenerate
real quadratic phase `s ↦ b * s ^ 2 + β * s` with `b ≠ 0`. -/
theorem norm_integral_exp_quadratic_subinterval_le
    {b β a u : ℝ} (hb : b ≠ 0) (hau : a ≤ u) :
    ‖∫ s in a..u, Complex.exp (Complex.I * ((b * s ^ 2 + β * s : ℝ) : ℂ))‖ ≤
      4 / Real.sqrt |b| := by
  have hF : ∀ x ∈ Set.Icc a u, HasDerivAt (fun s : ℝ ↦ b * s ^ 2 + β * s) (2 * b * x + β) x :=
    fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul b).congr_deriv (by ring)).add
      (by simpa using (hasDerivAt_id x).const_mul β)
  have hF' : ∀ x ∈ Set.Icc a u, HasDerivAt (fun s : ℝ ↦ 2 * b * s + β) (2 * b) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul (2 * b)).add_const β
  have hcurv : (∀ x ∈ Set.Icc a u, 2 * |b| ≤ 2 * b) ∨ (∀ x ∈ Set.Icc a u, 2 * b ≤ -(2 * |b|)) :=
    (lt_or_gt_of_ne hb).elim (fun h ↦ Or.inr fun _ _ ↦ by simp [abs_of_neg h])
      fun h ↦ Or.inl fun _ _ ↦ by simp [abs_of_pos h]
  refine (MeasureTheory.norm_integral_exp_I_le_of_deriv2_ge hau
    (mul_pos two_pos (abs_pos.mpr hb)) hF hF' hcurv).trans_eq ?_
  rw [Real.sqrt_mul zero_le_two |b|]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Specialization of the quadratic Van der Corput estimate to the normalized unit aperture
`[-1 / 2, 1 / 2]`. -/
theorem norm_integral_exp_quadratic_unit_le {b β : ℝ} (hb : b ≠ 0) :
    ‖∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (Complex.I * ((b * s ^ 2 + β * s : ℝ) : ℂ))‖ ≤
      4 / Real.sqrt |b| :=
  norm_integral_exp_quadratic_subinterval_le hb (by norm_num)

/-! ### Part 2: Off-Origin Bounds, Fresnel Plane Limit, and Truncation Error -/

/-- Off-origin stationary-phase bound for `∫ s in a..b, exp (I * μ * s ^ 2)` when
`0 < a ≤ b` and `μ ≠ 0`. -/
theorem norm_integral_exp_quadratic_off_zero_le
    {μ a b : ℝ} (hμ : μ ≠ 0) (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ s in a..b, Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))‖ ≤ 1 / (|μ| * a) := by
  have hg : ∀ x ∈ Set.Icc a b, HasDerivAt (fun s : ℝ ↦ μ * s ^ 2) (2 * μ * x) x :=
    fun x _ ↦ ((hasDerivAt_pow 2 x).const_mul μ).congr_deriv (by ring)
  have hg'_mono : MonotoneOn (fun s : ℝ ↦ 2 * μ * s) (Set.Icc a b) ∨
      AntitoneOn (fun s : ℝ ↦ 2 * μ * s) (Set.Icc a b) :=
    (lt_or_gt_of_ne hμ).elim (fun _ ↦ Or.inr fun _ _ _ _ _ ↦ by nlinarith)
      fun _ ↦ Or.inl fun _ _ _ _ _ ↦ by nlinarith
  have hbd := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hab hg (by fun_prop)
    hg'_mono fun x hx ↦ mul_ne_zero (mul_ne_zero two_ne_zero hμ) (lt_of_lt_of_le ha hx.1).ne'
  have hbpos : 0 < b := lt_of_lt_of_le ha hab; have hμpos : 0 < |μ| := abs_pos.mpr hμ
  have hmax : max |2 * μ * a|⁻¹ |2 * μ * b|⁻¹ = (2 * |μ| * a)⁻¹ := by
    simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos ha, abs_of_pos hbpos]
    exact max_eq_left (inv_anti₀ (by positivity) (by nlinarith))
  refine hbd.trans_eq ?_; rw [hmax]; field_simp [hμpos.ne', ha.ne']

/-- Symmetric off-origin stationary-phase bound for `∫ s in a..b, exp (I * μ * s ^ 2)`
when `a ≤ b < 0` and `μ ≠ 0`. -/
theorem norm_integral_exp_quadratic_off_zero_neg_le
    {μ a b : ℝ} (hμ : μ ≠ 0) (hab : a ≤ b) (hb : b < 0) :
    ‖∫ s in a..b, Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))‖ ≤ 1 / (|μ| * (-b)) := by
  have h := intervalIntegral.integral_comp_neg
    (f := fun s : ℝ ↦ Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))) (a := a) (b := b)
  simp_rw [neg_sq] at h
  rw [h]; exact norm_integral_exp_quadratic_off_zero_le hμ (neg_pos.mpr hb) (neg_le_neg hab)

private lemma sqrt_pi_div_two_mul_one_add_I :
    (Real.sqrt (Real.pi / 2) : ℂ) * (1 + Complex.I) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  have hre : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi * (Real.sqrt 2 / 2) := by
    rw [Real.sqrt_div Real.pi_pos.le]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [Real.sq_sqrt zero_le_two]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
  apply Complex.ext <;> simp [Real.cos_pi_div_four, Real.sin_pi_div_four, hre]

private lemma tendsto_integral_exp_sq_symm :
    Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2)) atTop
      (𝓝 ((Real.sqrt Real.pi : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
  have hsymm : ∀ R : ℝ, (∫ y in (-R)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2)) =
      2 * ∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2) := fun R ↦ by
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2)) := by fun_prop
    have hleft : (∫ y in (-R)..0, Complex.exp (Complex.I * (y : ℂ) ^ 2)) =
        ∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2) := by
      have h := (intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2)) (a := 0) (b := R)).symm
      simp_rw [neg_zero, Complex.ofReal_neg, neg_sq] at h; exact h
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R), hleft, two_mul]
  have hlim : (2 : ℂ) * ((Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero, ← sqrt_pi_div_two_mul_one_add_I]
    push_cast; ring
  exact (hlim ▸ (Real.tendsto_intervalIntegral_exp_I_sq_atTop 0).const_mul (2 : ℂ)).congr
    fun R ↦ (hsymm R).symm

/-- Improper symmetric Fresnel integral convergence for any nonzero real quadratic parameter
`μ ≠ 0`. -/
theorem tendsto_integral_exp_quadratic_symm {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ s in (-R)..R, Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))) atTop
      (𝓝 ((Real.sqrt (Real.pi / |μ|) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 4 * (if 0 < μ then 1 else -1) : ℝ) : ℂ)))) := by
  have hpos_case : ∀ {ν : ℝ}, 0 < ν →
      Tendsto (fun R : ℝ ↦ ∫ s in (-R)..R, Complex.exp (Complex.I * ((ν * s ^ 2 : ℝ) : ℂ))) atTop
        (𝓝 ((Real.sqrt (Real.pi / ν) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) :=
    fun {ν} hν ↦ by
      let c : ℝ := Real.sqrt ν; have hc_pos : 0 < c := Real.sqrt_pos.mpr hν
      have hscale : ∀ R : ℝ, (∫ s in (-R)..R, Complex.exp (Complex.I * ((ν * s ^ 2 : ℝ) : ℂ))) =
          (c⁻¹ : ℂ) * ∫ y in (-(c * R))..(c * R), Complex.exp (Complex.I * (y : ℂ) ^ 2) := by
        intro R
        simp_rw [show ∀ s : ℝ, Complex.exp (Complex.I * ((ν * s ^ 2 : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((c * s : ℝ) : ℂ) ^ 2) from fun s ↦ by
          congr 2; rw [← Real.sq_sqrt hν.le]; push_cast; ring]
        rw [intervalIntegral.integral_comp_mul_left
          (f := fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2)) (a := -R) (b := R) hc_pos.ne',
          Complex.real_smul, Complex.ofReal_inv, mul_neg]
      have hlim_eq : (c⁻¹ : ℂ) *
          ((Real.sqrt Real.pi : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
          (Real.sqrt (Real.pi / ν) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
        rw [← mul_assoc]; congr 1; exact_mod_cast (by
          rw [Real.sqrt_div Real.pi_pos.le ν]; dsimp only [c]; ring : c⁻¹ * _ = _)
      exact (hlim_eq ▸ (tendsto_integral_exp_sq_symm.comp
        (tendsto_id.const_mul_atTop hc_pos)).const_mul (c⁻¹ : ℂ)).congr fun R ↦ (hscale R).symm
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · rw [ite_eq_right (not_lt.mpr hneg.le)]
    have hconj_lim : starRingEnd ℂ ((Real.sqrt (Real.pi / |μ|) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
        (Real.sqrt (Real.pi / |μ|) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 4 * (-1 : ℝ) : ℝ) : ℂ)) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]; push_cast; ring_nf
    refine (hconj_lim ▸ (Complex.continuous_conj.tendsto _).comp
      (hpos_case (abs_pos.mpr hμ))).congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
    have hle : -R ≤ R := by linarith
    dsimp only [Function.comp_apply]
    rw [intervalIntegral.integral_of_le hle, ← integral_conj, ← intervalIntegral.integral_of_le hle]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, abs_of_neg hneg]
      push_cast; ring_nf
  · rw [ite_eq_left hpos, abs_of_pos hpos]; simpa only [mul_one] using hpos_case hpos

/-- Symmetric truncation error bound for the 1D quadratic Fresnel integral: for `μ ≠ 0` and
`0 < r`, truncating the full-line integral to `[-r, r]` incurs error at most `2 / (|μ| * r)`. -/
theorem norm_integral_exp_quadratic_symm_sub_le {μ r : ℝ} (hμ : μ ≠ 0) (hr : 0 < r) :
    ‖(∫ s in (-r)..r, Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))) -
        (Real.sqrt (Real.pi / |μ|) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 4 * (if 0 < μ then 1 else -1) : ℝ) : ℂ))‖ ≤
      2 / (|μ| * r) := by
  refine le_of_tendsto (tendsto_const_nhds.sub (tendsto_integral_exp_quadratic_symm hμ)).norm
    (eventually_ge_atTop r |>.mono fun R hRr ↦ ?_)
  have hc : Continuous (fun s : ℝ ↦ Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))) := by fun_prop
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-R) (-r)) (hc.intervalIntegrable (μ := volume) (-r) r)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-R) r) (hc.intervalIntegrable (μ := volume) r R)
  have hdiff : (∫ s in (-r)..r, Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))) -
      (∫ s in (-R)..R, Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))) =
      -((∫ s in (-R)..(-r), Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))) +
        ∫ s in r..R, Complex.exp (Complex.I * ((μ * s ^ 2 : ℝ) : ℂ))) := by
    linear_combination h1 + h2
  rw [hdiff, norm_neg]
  have hneg := norm_integral_exp_quadratic_off_zero_neg_le hμ (neg_le_neg hRr) (neg_lt_zero.mpr hr)
  rw [neg_neg] at hneg
  exact ((norm_add_le _ _).trans
    (add_le_add hneg (norm_integral_exp_quadratic_off_zero_le hμ hr hRr))).trans_eq (by ring)

/-! ### Part 3: 2D Symmetric Quadratic Oscillatory Integral (Lemma S1(iii)) -/

/-- Two-dimensional quadratic oscillatory integral over the centered square `[-R, R]^2` for a
real `2 × 2` matrix `Ω`. -/
def quadOscIntegral (Ω : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ) : ℂ :=
  ∫ u in (-R)..R, ∫ v in (-R)..R,
    Complex.exp (Complex.I * ((![u, v] ⬝ᵥ Ω *ᵥ ![u, v] : ℝ) : ℂ))

theorem quadOscIntegral_def (Ω : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ) :
    quadOscIntegral Ω R = ∫ u in (-R)..R, ∫ v in (-R)..R,
      Complex.exp (Complex.I * ((![u, v] ⬝ᵥ Ω *ᵥ ![u, v] : ℝ) : ℂ)) := rfl

/-- Connection between `quadOscIntegral` over the unit square `[-1/2, 1/2]^2` for `omegaMatrix`
and the zero-offset continuous field integral `fieldIntegral`. -/
theorem quadOscIntegral_omegaMatrix_half (NF A B : ℝ) :
    quadOscIntegral (omegaMatrix NF A B) (1 / 2) = fieldIntegral NF A B 0 0 := by
  rw [quadOscIntegral_def, fieldIntegral_def, show -(1 / 2 : ℝ) = -1 / 2 by ring]
  refine intervalIntegral.integral_congr fun u _ ↦ intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [quadForm_omegaMatrix_eq, residualPhaseWithOffset_zero]

/-- Normalized oscillatory power gain `|I(Ω)|^2` associated with a real `2 × 2` matrix `Ω` over
the unit square `[-1/2, 1/2]^2`. -/
def quadOscGain (Ω : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ‖quadOscIntegral Ω (1 / 2)‖ ^ 2

theorem quadOscGain_def (Ω : Matrix (Fin 2) (Fin 2) ℝ) :
    quadOscGain Ω = ‖quadOscIntegral Ω (1 / 2)‖ ^ 2 := rfl

theorem quadOscGain_nonneg (Ω : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ quadOscGain Ω := sq_nonneg _

/-- Connection between `quadOscGain (omegaMatrix NF A B)` and `continuousGain NF A B 0 0`. -/
theorem quadOscGain_omegaMatrix (NF A B : ℝ) :
    quadOscGain (omegaMatrix NF A B) = continuousGain NF A B 0 0 := by
  rw [quadOscGain_def, continuousGain_def, quadOscIntegral_omegaMatrix_half]

private lemma quadForm_fin_two (Ω : Matrix (Fin 2) (Fin 2) ℝ) (hΩ : Ω.IsSymm) (u v : ℝ) :
    ![u, v] ⬝ᵥ Ω *ᵥ ![u, v] = Ω 0 0 * u ^ 2 + 2 * Ω 0 1 * u * v + Ω 1 1 * v ^ 2 := by
  have h10 : Ω 1 0 = Ω 0 1 := congr_fun (congr_fun hΩ 0) 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, h10]; ring

private lemma exists_ortho_diag_symm_two {Ω : Matrix (Fin 2) (Fin 2) ℝ} {μ₁ μ₂ : ℝ}
    (hΩ : Ω.IsSymm) (htr : Ω.trace = μ₁ + μ₂) (hdet : Ω.det = μ₁ * μ₂) :
    ∃ c s σ : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c ^ 2 + s ^ 2 = 1 ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ x y : ℝ, ![c * x - s * y, σ * (s * x + c * y)] ⬝ᵥ
          Ω *ᵥ ![c * x - s * y, σ * (s * x + c * y)] = μ₁ * x ^ 2 + μ₂ * y ^ 2 := by
  set a : ℝ := Ω 0 0; set b : ℝ := Ω 0 1; set d : ℝ := Ω 1 1
  have h10 : Ω 1 0 = b := congr_fun (congr_fun hΩ 0) 1
  have htr' : a + d = μ₁ + μ₂ := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two, a, d] using htr
  have hdet' : a * d - b ^ 2 = μ₁ * μ₂ := by rw [Matrix.det_fin_two, h10] at hdet; linarith [hdet]
  have hvec : ∃ c₁ s₁ : ℝ, c₁ ^ 2 + s₁ ^ 2 = 1 ∧
      a * c₁ + b * s₁ = μ₁ * c₁ ∧ b * c₁ + d * s₁ = μ₁ * s₁ := by
    by_cases hμ : μ₁ = μ₂
    · have : (a - d) ^ 2 + 4 * b ^ 2 = 0 := by
        linear_combination (a + d + μ₁ + μ₂) * htr' - 4 * hdet' + (μ₁ - μ₂) * hμ
      exact ⟨1, 0, by norm_num, by nlinarith, by nlinarith⟩
    · have hne : d - μ₁ ≠ 0 ∨ a - μ₁ ≠ 0 := by
        by_contra h; push Not at h; exact hμ (by linarith [htr', h.1, h.2])
      rcases hne with hdne | hane
      · set ρ := Real.sqrt ((d - μ₁) ^ 2 + b ^ 2); have hρ : 0 < ρ := by positivity
        have hρ2 : ρ ^ 2 = (d - μ₁) ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
        refine ⟨(d - μ₁) / ρ, -b / ρ, by field_simp [hρ.ne']; linarith [hρ2],
          by field_simp [hρ.ne']; linear_combination hdet' - μ₁ * htr',
          by field_simp [hρ.ne']; ring⟩
      · set ρ := Real.sqrt (b ^ 2 + (a - μ₁) ^ 2); have hρ : 0 < ρ := by positivity
        have hρ2 : ρ ^ 2 = b ^ 2 + (a - μ₁) ^ 2 := Real.sq_sqrt (by positivity)
        refine ⟨-b / ρ, (a - μ₁) / ρ, by field_simp [hρ.ne']; linarith [hρ2],
          by field_simp [hρ.ne']; ring,
          by field_simp [hρ.ne']; linear_combination hdet' - μ₁ * htr'⟩
  obtain ⟨c₁, s₁, hcs₁, he1, he2⟩ := hvec
  obtain ⟨c, s₂, hc, hcs₂, he1', he2'⟩ : ∃ c₂ s₂ : ℝ, 0 ≤ c₂ ∧ c₂ ^ 2 + s₂ ^ 2 = 1 ∧
      a * c₂ + b * s₂ = μ₁ * c₂ ∧ b * c₂ + d * s₂ = μ₁ * s₂ :=
    (le_or_gt 0 c₁).elim (fun hc₁ ↦ ⟨c₁, s₁, hc₁, hcs₁, he1, he2⟩)
      fun hc₁ ↦ ⟨-c₁, -s₁, by linarith, by nlinarith, by linarith, by linarith⟩
  let σ : ℝ := if 0 ≤ s₂ then 1 else -1; let s : ℝ := σ * s₂
  have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
  have hs : 0 ≤ s := by dsimp only [s, σ]; split_ifs <;> linarith
  have hs₂ : s₂ = σ * s := by dsimp only [s]; linear_combination -s₂ * hσ2
  have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp only [s]; linear_combination hcs₂ + s₂ ^ 2 * hσ2
  refine ⟨c, s, σ, hc, hs, hcs, hσ, fun x y ↦ ?_⟩
  rw [quadForm_fin_two Ω hΩ]
  change a * (c * x - s * y) ^ 2 + 2 * b * (c * x - s * y) * (σ * (s * x + c * y)) +
      d * (σ * (s * x + c * y)) ^ 2 = μ₁ * x ^ 2 + μ₂ * y ^ 2
  rw [show c * x - s * y = c * x - s₂ * (σ * y) by rw [hs₂]; linear_combination s * y * hσ2,
    show σ * (s * x + c * y) = s₂ * x + c * (σ * y) by rw [hs₂]; ring]
  linear_combination ((x ^ 2 - (σ * y) ^ 2) * c - 2 * x * (σ * y) * s₂) * he1' +
    ((x ^ 2 - (σ * y) ^ 2) * s₂ + 2 * x * (σ * y) * c) * he2' +
    (σ * y) ^ 2 * htr' + (μ₁ * x ^ 2 + (a + d - μ₁) * (σ * y) ^ 2) * hcs₂ + μ₂ * y ^ 2 * hσ2

private lemma setIntegral_comp_linear2 (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (hdet : |a₁₁ * a₂₂ - a₁₂ * a₂₁| = 1) (S : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℂ) :
    ∫ q in S, g q =
      ∫ p in (fun p : ℝ × ℝ ↦ (a₁₁ * p.1 + a₁₂ * p.2, a₂₁ * p.1 + a₂₂ * p.2)) ⁻¹' S,
        g (a₁₁ * p.1 + a₁₂ * p.2, a₂₁ * p.1 + a₂₂ * p.2) := by
  let d : ℝ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  have hd2 : d ^ 2 = 1 := by have := sq_abs d; rw [show |d| = 1 from hdet] at this; linarith
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (a₁₁ * p.1 + a₁₂ * p.2, a₂₁ * p.1 + a₂₂ * p.2)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring
      invFun := fun q ↦ (d * (a₂₂ * q.1 - a₁₂ * q.2), d * (-a₂₁ * q.1 + a₁₁ * q.2))
      left_inv := fun p ↦ Prod.ext (by dsimp only [d]; linear_combination p.1 * hd2)
        (by dsimp only [d]; linear_combination p.2 * hd2)
      right_inv := fun q ↦ Prod.ext (by dsimp only [d]; linear_combination q.1 * hd2)
        (by dsimp only [d]; linear_combination q.2 * hd2) }
  have hdet_symm : |LinearMap.det (L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| = 1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, Matrix.cons_val_zero,
      Matrix.cons_val_one, L, LinearEquiv.coe_symm_mk]
    rw [show d * (a₂₂ * 1 - a₁₂ * 0) * (d * (-a₂₁ * 0 + a₁₁ * 1)) -
        d * (a₂₂ * 0 - a₁₂ * 1) * (d * (-a₂₁ * 1 + a₁₁ * 0)) = d by
      dsimp only [d]; linear_combination (a₁₁ * a₂₂ - a₁₂ * a₂₁) * hd2]; exact hdet
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := L.toContinuousLinearEquiv
  have hmp : MeasurePreserving e volume volume :=
    ⟨e.continuous.measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply e.continuous.measurable hs,
        Measure.addHaar_preimage_continuousLinearEquiv]
      change ENNReal.ofReal |LinearMap.det (L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| * volume s = volume s
      rw [hdet_symm, ENNReal.ofReal_one, one_mul]⟩
  exact (hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding g S).symm

private lemma quadOscIntegral_eq_setIntegral (Ω : Matrix (Fin 2) (Fin 2) ℝ) {R : ℝ} (hR : 0 ≤ R) :
    quadOscIntegral Ω R =
      ∫ q in Set.Icc (-R) R ×ˢ Set.Icc (-R) R,
        Complex.exp (Complex.I * ((![q.1, q.2] ⬝ᵥ Ω *ᵥ ![q.1, q.2] : ℝ) : ℂ)) := by
  let f : ℝ × ℝ → ℂ := fun q ↦
    Complex.exp (Complex.I * ((![q.1, q.2] ⬝ᵥ Ω *ᵥ ![q.1, q.2] : ℝ) : ℂ))
  have hle : -R ≤ R := by linarith
  have hquad : Continuous fun q : ℝ × ℝ ↦ ![q.1, q.2] ⬝ᵥ Ω *ᵥ ![q.1, q.2] := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; fun_prop
  have hint_Ioc : IntegrableOn f (Set.Ioc (-R) R ×ˢ Set.Ioc (-R) R) volume :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hquad))).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hres : (volume : Measure (ℝ × ℝ)).restrict (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Ioc (-R) R ×ˢ Set.Ioc (-R) R) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [quadOscIntegral_def, intervalIntegral.integral_of_le hle,
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ intervalIntegral.integral_of_le hle,
    ← MeasureTheory.setIntegral_prod f hint_Ioc]
  exact congrArg (fun μ ↦ ∫ q, f q ∂μ) hres.symm

private abbrev qexp1 (μ x : ℝ) : ℂ := Complex.exp (Complex.I * ((μ * x ^ 2 : ℝ) : ℂ))

private abbrev qexp2 (ω₁ ω₂ x y : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ω₁ * x ^ 2 + ω₂ * y ^ 2 : ℝ) : ℂ))

private abbrev fresnelLim2 (μ₁ μ₂ : ℝ) : ℂ :=
  ((Real.pi / Real.sqrt |μ₁ * μ₂| : ℝ) : ℂ) * Complex.exp (Complex.I *
    ((Real.pi / 4 * ((if 0 < μ₁ then 1 else -1) + (if 0 < μ₂ then 1 else -1)) : ℝ) : ℂ))

private lemma qexp2_eq_mul (ω₁ ω₂ x y : ℝ) : qexp2 ω₁ ω₂ x y = qexp1 ω₁ x * qexp1 ω₂ y := by
  dsimp only [qexp1, qexp2]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma integral_exp_quadratic_ibp {μ a b : ℝ} (hμ : μ ≠ 0) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, qexp1 μ x = (2 * Complex.I * (μ : ℂ))⁻¹ *
      (qexp1 μ b / (b : ℂ) - qexp1 μ a / (a : ℂ) +
        ∫ x in a..b, qexp1 μ x / ((x ^ 2 : ℝ) : ℂ)) := by
  let c : ℂ := 2 * Complex.I * (μ : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hμ)
  let F : ℝ → ℂ := fun x ↦ c⁻¹ * (qexp1 μ x / (x : ℂ))
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F (qexp1 μ x - c⁻¹ * (qexp1 μ x / ((x ^ 2 : ℝ) : ℂ))) x := by
    rw [Set.uIcc_of_le hab]; intro x hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le ha hx.1).ne'
    have hphase : HasDerivAt (fun t : ℝ ↦ Complex.I * ((μ * t ^ 2 : ℝ) : ℂ)) (c * (x : ℂ)) x :=
      (((hasDerivAt_pow 2 x).const_mul μ).ofReal_comp.const_mul Complex.I).congr_deriv
        (by dsimp only [c]; push_cast; ring)
    refine ((hphase.cexp.div (hasDerivAt_id x).ofReal_comp hx_ne).const_mul c⁻¹).congr_deriv ?_
    simp only [id_eq]; dsimp only [qexp1]; push_cast; field_simp [hc, hx_ne]
  have he_int : IntervalIntegrable (qexp1 μ) volume a b :=
    (show ContinuousOn (qexp1 μ) (Set.Icc a b) by fun_prop).intervalIntegrable_of_Icc hab
  have htail_int : IntervalIntegrable (fun x : ℝ ↦ qexp1 μ x / ((x ^ 2 : ℝ) : ℂ)) volume a b :=
    ((show ContinuousOn (qexp1 μ) (Set.Icc a b) by fun_prop).div
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)) fun x hx ↦
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (lt_of_lt_of_le ha hx.1).ne'))
      |>.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (he_int.sub (htail_int.const_mul c⁻¹))
  rw [intervalIntegral.integral_sub he_int (htail_int.const_mul c⁻¹),
    intervalIntegral.integral_const_mul] at hftc
  dsimp only [F, c] at hftc; linear_combination hftc

private lemma norm_integral_boundary_line_le
    {A B α β y₁ y₂ : ℝ} (hA : 1 ≤ |A|) (hβ : β ^ 2 = (1 + α ^ 2) / 4)
    (hy₁₂ : y₁ ≤ y₂) (hy_lo : -Real.sqrt (3 / 8) ≤ y₁) (hy_hi : y₂ ≤ Real.sqrt (3 / 8))
    (hline : ∀ t ∈ Set.Icc y₁ y₂, 1 / (2 * Real.sqrt 2) ≤ α * t + β) :
    ‖∫ t in y₁..y₂, qexp2 A B t (α * t + β) / ((α * t + β : ℝ) : ℂ)‖ ≤
      8 * (2 * Real.sqrt 2) / Real.sqrt |A| := by
  let q : ℝ := A + B * α ^ 2; let p : ℝ := 2 * B * α * β
  have hrewrite : (∫ t in y₁..y₂, qexp2 A B t (α * t + β) / ((α * t + β : ℝ) : ℂ)) =
      qexp1 B β * ∫ t in y₁..y₂, (((α * t + β)⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((q * t ^ 2 + p * t : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show qexp2 A B t (α * t + β) = qexp1 B β *
        Complex.exp (Complex.I * ((q * t ^ 2 + p * t : ℝ) : ℂ)) by
      dsimp only [qexp1, qexp2, q, p]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
      Complex.ofReal_inv, div_eq_mul_inv]; ring
  rw [hrewrite, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hsub_bd : ∀ {u v : ℝ}, y₁ ≤ u → u ≤ v → v ≤ y₂ →
      ‖∫ t in u..v, Complex.exp (Complex.I * ((q * t ^ 2 + p * t : ℝ) : ℂ))‖ ≤
        8 / Real.sqrt |A| := fun {u v} hyu huv hvy ↦ by
    have hA_pos : 0 < |A| := lt_of_lt_of_le zero_lt_one hA
    rcases le_or_gt (|A| / 4) |q| with hq_big | hq_small
    · refine (norm_integral_exp_quadratic_subinterval_le
        (abs_pos.mp (lt_of_lt_of_le (by positivity) hq_big)) huv).trans ?_
      have hsq : Real.sqrt |A| / 2 ≤ Real.sqrt |q| := by
        simpa [Real.sqrt_div (abs_nonneg A), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two] using Real.sqrt_le_sqrt hq_big
      exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq).trans_eq (by ring)
    · have hBα : 3 / 4 * |A| < |B| * α ^ 2 := by
        have htri := abs_sub q (B * α ^ 2)
        rw [show q - B * α ^ 2 = A by dsimp only [q]; ring,
          abs_mul, abs_of_nonneg (sq_nonneg α)] at htri; linarith
      have hp_ge : |B| * α ^ 2 ≤ |p| := by
        have hp2 : (|B| * α ^ 2) ^ 2 ≤ |p| ^ 2 := by
          rw [sq_abs, show p ^ 2 = B ^ 2 * α ^ 2 * (1 + α ^ 2) by
              dsimp only [p]; linear_combination 4 * B ^ 2 * α ^ 2 * hβ,
            show (|B| * α ^ 2) ^ 2 = B ^ 2 * α ^ 4 by rw [mul_pow, sq_abs]; ring]
          nlinarith [sq_nonneg (B * α)]
        nlinarith [abs_nonneg p, mul_nonneg (abs_nonneg B) (sq_nonneg α)]
      have hsq38 : Real.sqrt (3 / 8) ≤ 2 / 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hg'_lower : ∀ x ∈ Set.Icc u v, 5 / 12 * |A| ≤ |2 * q * x + p| := fun x hx ↦ by
        have hx_abs : |x| ≤ 2 / 3 :=
          (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hsq38
        have h2qx : |2 * q * x| ≤ 1 / 3 * |A| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]; nlinarith [abs_nonneg q, abs_nonneg x]
        have hrev := abs_add_le (2 * q * x + p) (-(2 * q * x))
        simp only [add_neg_cancel_comm, abs_neg] at hrev; linarith
      have hg : ∀ x ∈ Set.Icc u v, HasDerivAt (fun t : ℝ ↦ q * t ^ 2 + p * t) (2 * q * x + p) x :=
        fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul q).congr_deriv (by ring)).add
          (by simpa using (hasDerivAt_id x).const_mul p)
      have hg'_mono : MonotoneOn (fun t : ℝ ↦ 2 * q * t + p) (Set.Icc u v) ∨
          AntitoneOn (fun t : ℝ ↦ 2 * q * t + p) (Set.Icc u v) :=
        (le_or_gt 0 q).elim (fun _ ↦ Or.inl fun _ _ _ _ _ ↦ by nlinarith)
          fun _ ↦ Or.inr fun _ _ _ _ _ ↦ by nlinarith
      have hbd := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp
        huv hg (by fun_prop) hg'_mono
        fun x hx ↦ abs_pos.mp (lt_of_lt_of_le (by positivity) (hg'_lower x hx))
      have hmax : max |2 * q * u + p|⁻¹ |2 * q * v + p|⁻¹ ≤ (5 / 12 * |A|)⁻¹ :=
        max_le (inv_anti₀ (by positivity) (hg'_lower u ⟨le_rfl, huv⟩))
          (inv_anti₀ (by positivity) (hg'_lower v ⟨huv, le_rfl⟩))
      have hsqrt_le : Real.sqrt |A| ≤ |A| := by rw [Real.sqrt_le_left (abs_nonneg A)]; nlinarith
      refine (hbd.trans (mul_le_mul_of_nonneg_left hmax zero_le_two)).trans ?_
      refine ((show 2 * (5 / 12 * |A|)⁻¹ = 24 / 5 / |A| by field_simp [hA_pos.ne']; ring).trans_le
        (div_le_div_of_nonneg_right (by norm_num) (abs_nonneg A))).trans
        (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hA_pos) hsqrt_le)
  have hmono : MonotoneOn (fun t : ℝ ↦ (α * t + β)⁻¹) (Set.Icc y₁ y₂) ∨
      AntitoneOn (fun t : ℝ ↦ (α * t + β)⁻¹) (Set.Icc y₁ y₂) :=
    (le_or_gt 0 α).elim (fun _ ↦ Or.inr fun x hx _ _ _ ↦
        inv_anti₀ (lt_of_lt_of_le (by positivity) (hline x hx)) (by nlinarith))
      fun _ ↦ Or.inl fun _ _ y hy _ ↦
        inv_anti₀ (lt_of_lt_of_le (by positivity) (hline y hy)) (by nlinarith)
  simpa [div_mul_eq_mul_div] using MeasureTheory.norm_integral_mul_exp_I_le_of_bound_monotoneOn
    (F := fun t ↦ q * t ^ 2 + p * t) (G := fun t ↦ (α * t + β)⁻¹)
    (B := 8 / Real.sqrt |A|) (M := 2 * Real.sqrt 2) hy₁₂ (by positivity) (by positivity)
    (by fun_prop) (fun _ hx ↦ hsub_bd le_rfl hx.1 hx.2) (fun _ hx ↦ hsub_bd hx.1 hx.2 le_rfl)
    (fun x hx ↦ inv_nonneg.mpr (le_trans (by positivity) (hline x hx)))
    (fun x hx ↦ by
      simpa [one_div, inv_inv] using
        inv_anti₀ (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt 2)) (hline x hx)) hmono

private def rotSquare (c s : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |c * p.1 - s * p.2| ≤ 1 / 2 ∧ |s * p.1 + c * p.2| ≤ 1 / 2}

private lemma isClosed_rotSquare (c s : ℝ) : IsClosed (rotSquare c s) :=
  (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |c * p.1 - s * p.2|)
    continuous_const).inter
    (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |s * p.1 + c * p.2|) continuous_const)

private lemma rotSquare_sq_add_sq_le {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {p : ℝ × ℝ} (hp : p ∈ rotSquare c s) : p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 2 := by
  have h1 := sq_le_sq.mpr (show |c * p.1 - s * p.2| ≤ |1 / 2| by simpa using hp.1)
  have h2 := sq_le_sq.mpr (show |s * p.1 + c * p.2| ≤ |1 / 2| by simpa using hp.2)
  have hid : (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    linear_combination (p.1 ^ 2 + p.2 ^ 2) * hcs
  linarith

private def slabSet (c s Y₁ Y₂ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ rotSquare c s ∧ 1 / (2 * Real.sqrt 2) ≤ p.1 ∧ Y₁ ≤ p.2 ∧ p.2 ≤ Y₂}

private lemma isClosed_slabSet (c s Y₁ Y₂ : ℝ) : IsClosed (slabSet c s Y₁ Y₂) :=
  (isClosed_rotSquare c s).inter ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)))

private lemma slabSet_subset {c s Y₁ Y₂ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    slabSet c s Y₁ Y₂ ⊆ Set.Icc (1 / (2 * Real.sqrt 2)) (1 / Real.sqrt 2) ×ˢ Set.Icc Y₁ Y₂ :=
  fun p hp ↦ by
    have h1 : p.1 ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      nlinarith [rotSquare_sq_add_sq_le hcs hp.1, sq_nonneg p.2]
    exact ⟨⟨hp.2.1, (abs_le.mp (abs_le_of_sq_le_sq h1 (by positivity))).2⟩, hp.2.2⟩

private lemma isCompact_slabSet {c s Y₁ Y₂ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    IsCompact (slabSet c s Y₁ Y₂) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_slabSet c s Y₁ Y₂) (slabSet_subset hcs)

private lemma abs_mul_sub_le_iff {p q u : ℝ} (hp : 0 < p) :
    |p * u - q| ≤ 1 / 2 ↔ (q - 1 / 2) / p ≤ u ∧ u ≤ (q + 1 / 2) / p := by
  rw [abs_le, div_le_iff₀ hp, le_div_iff₀ hp, mul_comm u p]
  constructor <;> intro h <;> constructor <;> linarith

private lemma clamp_bounds {u v t : ℝ} (huv : u ≤ v) :
    u ≤ max u (min v t) ∧ max u (min v t) ≤ v ∧
      (u < max u (min v t) → max u (min v t) ≤ t) ∧
      (max u (min v t) < v → t ≤ max u (min v t)) :=
  ⟨le_max_left _ _, max_le huv (min_le_left _ _),
    fun h ↦ (max_choice u (min v t)).elim (fun h' ↦ by linarith)
      fun h' ↦ by rw [h']; exact min_le_right _ _,
    fun h ↦ (min_choice v t).elim (fun h' ↦ by rw [h', max_eq_right huv] at h; linarith)
      fun h' ↦ by rw [h']; exact le_max_right u t⟩

private lemma mul_sqrt_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * Real.sqrt y ≤ y * Real.sqrt x := by
  calc x * Real.sqrt y = Real.sqrt x * Real.sqrt y * Real.sqrt x := by
        rw [mul_right_comm, Real.mul_self_sqrt hx]
    _ ≤ Real.sqrt x * Real.sqrt y * Real.sqrt y := by gcongr
    _ = y * Real.sqrt x := by rw [mul_assoc, Real.mul_self_sqrt (hx.trans hxy), mul_comm]

private lemma sq_inv_two_eq {u v : ℝ} (hu : u ≠ 0) (h : u ^ 2 + v ^ 2 = 1) :
    (1 / (2 * u)) ^ 2 = (1 + (v / u) ^ 2) / 4 := by field_simp [hu]; linarith

private lemma continuousOn_phase_div {ω₁ ω₂ y₁ y₂ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hpos : ∀ y ∈ Set.Icc y₁ y₂, 0 < φ y) :
    ContinuousOn (fun y : ℝ ↦ qexp2 ω₂ ω₁ y (φ y) / (φ y : ℂ)) (Set.Icc y₁ y₂) :=
  (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))).continuousOn.div
    (Complex.continuous_ofReal.comp hφ).continuousOn fun y hy ↦
      Complex.ofReal_ne_zero.mpr (hpos y hy).ne'

private lemma integral_indicator_eq_interval_of_iff {E : Set (ℝ × ℝ)} {a b : ℝ}
    {φ : ℝ → ℝ × ℝ} {h : ℝ × ℝ → ℂ} (hab : a ≤ b)
    (hiff : ∀ t : ℝ, φ t ∈ E ↔ a ≤ t ∧ t ≤ b) :
    ∫ t : ℝ, E.indicator h (φ t) = ∫ t in a..b, h (φ t) := by
  have heq : (fun t : ℝ ↦ E.indicator h (φ t)) = (Set.Icc a b).indicator (fun t ↦ h (φ t)) := by
    funext t; by_cases ht : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((hiff t).mpr ht)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun hm ↦ ht ((hiff t).mp hm))]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]

private lemma norm_integral_piece_le
    {A B α β y₁ y₂ : ℝ} {φ : ℝ → ℝ} (hA : 1 ≤ |A|) (hβ : β ^ 2 = (1 + α ^ 2) / 4)
    (hy₁₂ : y₁ ≤ y₂) (hy_lo : -Real.sqrt (3 / 8) ≤ y₁) (hy_hi : y₂ ≤ Real.sqrt (3 / 8))
    (heq : y₁ < y₂ → ∀ t ∈ Set.Icc y₁ y₂, φ t = α * t + β ∧ 1 / (2 * Real.sqrt 2) ≤ α * t + β) :
    ‖∫ t in y₁..y₂, qexp2 A B t (φ t) / (φ t : ℂ)‖ ≤ 8 * (2 * Real.sqrt 2) / Real.sqrt |A| := by
  rcases hy₁₂.eq_or_lt with rfl | hlt
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  · rw [intervalIntegral.integral_congr
      (f := fun t ↦ qexp2 A B t (φ t) / (φ t : ℂ))
      (g := fun t ↦ qexp2 A B t (α * t + β) / ((α * t + β : ℝ) : ℂ)) fun t ht ↦ by
        rw [Set.uIcc_of_le hy₁₂] at ht; dsimp only; rw [(heq hlt t ht).1]]
    exact norm_integral_boundary_line_le hA hβ hy₁₂ hy_lo hy_hi fun t ht ↦ (heq hlt t ht).2

private lemma slab_upper_bd {c s ω₁ ω₂ y₁ y₂ : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hω₂ : 1 ≤ |ω₂|) (hy₁₂ : y₁ ≤ y₂) (hy_lo : -Real.sqrt (3 / 8) ≤ y₁)
    (hy_hi : y₂ ≤ Real.sqrt (3 / 8))
    (hb_ge : ∀ y ∈ Set.Icc y₁ y₂,
      1 / (2 * Real.sqrt 2) ≤ min ((s * y + 1 / 2) / c) ((-c * y + 1 / 2) / s)) :
    let b : ℝ → ℝ := fun y ↦ min ((s * y + 1 / 2) / c) ((-c * y + 1 / 2) / s)
    ‖∫ y in y₁..y₂, qexp2 ω₂ ω₁ y (b y) / (b y : ℂ)‖ ≤ 16 * (2 * Real.sqrt 2) / Real.sqrt |ω₂| := by
  intro b
  have hb_cont := continuousOn_phase_div (ω₁ := ω₁) (ω₂ := ω₂) (φ := b)
    (by dsimp only [b]; fun_prop) fun y hy ↦ lt_of_lt_of_le (by positivity) (hb_ge y hy)
  set yb : ℝ := (c - s) / 2; set mb : ℝ := max y₁ (min y₂ yb)
  obtain ⟨hmb1, hmb2, hmb_lt, hmb_gt⟩ := clamp_bounds (t := yb) hy₁₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hb_cont.mono (Set.Icc_subset_Icc_right hmb2)).intervalIntegrable_of_Icc hmb1)
    ((hb_cont.mono (Set.Icc_subset_Icc_left hmb1)).intervalIntegrable_of_Icc hmb2)]
  have hdiff : ∀ y : ℝ, (s * y + 1 / 2) / c - (-c * y + 1 / 2) / s = (y - yb) / (c * s) :=
    fun y ↦ by
      rw [div_sub_div _ _ hc.ne' hs.ne']; congr 1; dsimp only [yb]; linear_combination y * hcs
  have h1 := norm_integral_piece_le (A := ω₂) (B := ω₁) (α := s / c) (β := 1 / (2 * c)) (φ := b)
    hω₂ (sq_inv_two_eq hc.ne' hcs) hmb1 hy_lo (hmb2.trans hy_hi) fun hlt t ht ↦ by
      have hle : (s * t + 1 / 2) / c ≤ (-c * t + 1 / 2) / s := by
        linarith [hdiff t, div_nonpos_of_nonpos_of_nonneg (show t - yb ≤ 0 by
          linarith [ht.2, hmb_lt hlt]) (by positivity : 0 ≤ c * s)]
      have hbt : b t = s / c * t + 1 / (2 * c) := by dsimp only [b]; rw [min_eq_left hle]; ring
      exact ⟨hbt, hbt ▸ hb_ge t ⟨ht.1, ht.2.trans hmb2⟩⟩
  have h2 := norm_integral_piece_le (A := ω₂) (B := ω₁) (α := -(c / s)) (β := 1 / (2 * s)) (φ := b)
    hω₂ (by rw [neg_sq]; exact sq_inv_two_eq hs.ne' (by linarith)) hmb2 (hy_lo.trans hmb1) hy_hi
    fun hlt t ht ↦ by
      have hle : (-c * t + 1 / 2) / s ≤ (s * t + 1 / 2) / c := by
        linarith [hdiff t, div_nonneg (show 0 ≤ t - yb by
          linarith [ht.1, hmb_gt hlt]) (by positivity : 0 ≤ c * s)]
      have hbt : b t = -(c / s) * t + 1 / (2 * s) := by dsimp only [b]; rw [min_eq_right hle]; ring
      exact ⟨hbt, hbt ▸ hb_ge t ⟨hmb1.trans ht.1, ht.2⟩⟩
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma slab_lower_bd {c s ω₁ ω₂ y₁ y₂ : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hω₂ : 1 ≤ |ω₂|) (hy₁₂ : y₁ ≤ y₂) (hy_lo : -Real.sqrt (3 / 8) ≤ y₁)
    (hy_hi : y₂ ≤ Real.sqrt (3 / 8)) :
    let a : ℝ → ℝ := fun y ↦
      max (1 / (2 * Real.sqrt 2)) (max ((s * y - 1 / 2) / c) ((-c * y - 1 / 2) / s))
    ‖∫ y in y₁..y₂, qexp2 ω₂ ω₁ y (a y) / (a y : ℂ)‖ ≤ 20 * (2 * Real.sqrt 2) / Real.sqrt |ω₂| := by
  intro a
  set r : ℝ := 1 / (2 * Real.sqrt 2); have hr_pos : 0 < r := by positivity
  have hω₂_ne : ω₂ ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hω₂)
  have ha_cont := continuousOn_phase_div (ω₁ := ω₁) (ω₂ := ω₂) (y₁ := y₁) (y₂ := y₂) (φ := a)
    (by dsimp only [a]; fun_prop) fun _ _ ↦ lt_of_lt_of_le hr_pos (le_max_left _ _)
  set p₂ : ℝ := (-s * r - 1 / 2) / c; set p₁ : ℝ := (c * r + 1 / 2) / s
  have hp21 : p₂ ≤ p₁ :=
    ((div_neg_of_neg_of_pos (by nlinarith) hc).trans (div_pos (by nlinarith) hs)).le
  set q₂ : ℝ := max y₁ (min y₂ p₂); set q₁ : ℝ := max y₁ (min y₂ p₁)
  obtain ⟨hq0, hq2m, hq2_lt, hq2_gt⟩ := clamp_bounds (t := p₂) hy₁₂
  obtain ⟨hq10, hq1m, hq1_lt, hq1_gt⟩ := clamp_bounds (t := p₁) hy₁₂
  have hq21 : q₂ ≤ q₁ := max_le_max_left y₁ (min_le_min_left y₂ hp21)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((ha_cont.mono (Set.Icc_subset_Icc_right hq1m)).intervalIntegrable_of_Icc (hq0.trans hq21))
      ((ha_cont.mono (Set.Icc_subset_Icc_left (hq0.trans hq21))).intervalIntegrable_of_Icc hq1m),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((ha_cont.mono (Set.Icc_subset_Icc_right hq2m)).intervalIntegrable_of_Icc hq0)
      ((ha_cont.mono (Set.Icc_subset_Icc hq0 hq1m)).intervalIntegrable_of_Icc hq21)]
  have ha1_sub : ∀ y : ℝ, (s * y - 1 / 2) / c - r = (s / c) * (y - p₁) := fun y ↦ by
    dsimp only [p₁]; field_simp [hc.ne', hs.ne']; ring
  have ha2_sub : ∀ y : ℝ, (-c * y - 1 / 2) / s - r = -(c / s) * (y - p₂) := fun y ↦ by
    dsimp only [p₂]; field_simp [hc.ne', hs.ne']; ring
  have h1 := norm_integral_piece_le (A := ω₂) (B := ω₁) (α := -(c / s)) (β := -(1 / (2 * s)))
    (φ := a) hω₂ (by rw [neg_sq, neg_sq]; exact sq_inv_two_eq hs.ne' (by linarith))
    hq0 hy_lo (hq2m.trans hy_hi) fun hlt t ht ↦ by
      have ht2 : t ≤ p₂ := ht.2.trans (hq2_lt hlt)
      have hr_a2 : r ≤ (-c * t - 1 / 2) / s := by nlinarith [ha2_sub t, div_pos hc hs]
      have ha1_r : (s * t - 1 / 2) / c ≤ r := by nlinarith [ha1_sub t, div_pos hs hc, hp21]
      have hat : a t = -(c / s) * t + -(1 / (2 * s)) := by
        dsimp only [a]; rw [max_eq_right (ha1_r.trans hr_a2), max_eq_right hr_a2]; ring
      exact ⟨hat, hat ▸ le_max_left r _⟩
  have h2 : ‖∫ y in q₂..q₁, qexp2 ω₂ ω₁ y (a y) / (a y : ℂ)‖ ≤
      4 * (2 * Real.sqrt 2) / Real.sqrt |ω₂| := by
    rcases hq21.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same, norm_zero]; positivity
    · have hconst : (∫ y in q₂..q₁, qexp2 ω₂ ω₁ y (a y) / (a y : ℂ)) =
          (qexp1 ω₁ r / (r : ℂ)) *
            ∫ y in q₂..q₁, Complex.exp (Complex.I * ((ω₂ * y ^ 2 + 0 * y : ℝ) : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hq21] at hy
        have hay : a y = r := max_eq_left (max_le
          (by nlinarith [ha1_sub y, div_pos hs hc, hy.2, hq1_lt (lt_of_le_of_lt hq0 hlt)])
          (by nlinarith [ha2_sub y, div_pos hc hs, hy.1, hq2_gt (lt_of_lt_of_le hlt hq1m)]))
        rw [hay, qexp2_eq_mul]; simp only [zero_mul, add_zero]; ring
      rw [hconst, norm_mul, norm_div, Complex.norm_exp_I_mul_ofReal, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr_pos, show 1 / r = 2 * Real.sqrt 2 by dsimp only [r]; simp]
      exact (mul_le_mul_of_nonneg_left
        (norm_integral_exp_quadratic_subinterval_le (β := 0) hω₂_ne hq21) (by positivity)).trans_eq
        (by ring)
  have h3 := norm_integral_piece_le (A := ω₂) (B := ω₁) (α := s / c) (β := -(1 / (2 * c))) (φ := a)
    hω₂ (by rw [neg_sq]; exact sq_inv_two_eq hc.ne' hcs) hq1m (hy_lo.trans hq10) hy_hi
    fun hlt t ht ↦ by
      have ht1 : p₁ ≤ t := (hq1_gt hlt).trans ht.1
      have hr_a1 : r ≤ (s * t - 1 / 2) / c := by nlinarith [ha1_sub t, div_pos hs hc]
      have ha2_r : (-c * t - 1 / 2) / s ≤ r := by nlinarith [ha2_sub t, div_pos hc hs, hp21]
      have hat : a t = s / c * t + -(1 / (2 * c)) := by
        dsimp only [a]; rw [max_eq_left (ha2_r.trans hr_a1), max_eq_right hr_a1]; ring
      exact ⟨hat, hat ▸ le_max_left r _⟩
  exact (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add h1 h2) h3)).trans_eq (by ring)

private lemma integrable_slab_bulk {c s ω₁ ω₂ Y₁ Y₂ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    Integrable ((slabSet c s Y₁ Y₂).indicator
      (fun p : ℝ × ℝ ↦ qexp2 ω₁ ω₂ p.1 p.2 / ((p.1 ^ 2 : ℝ) : ℂ))) volume :=
  (integrable_indicator_iff (isClosed_slabSet c s Y₁ Y₂).measurableSet).mpr
    (((show Continuous fun p : ℝ × ℝ ↦ qexp2 ω₁ ω₂ p.1 p.2 by fun_prop).continuousOn.div
      (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
      fun p (hp : p ∈ slabSet c s Y₁ Y₂) ↦ Complex.ofReal_ne_zero.mpr
        (pow_ne_zero 2 (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt 2))
          hp.2.1).ne')) |>.integrableOn_compact (isCompact_slabSet hcs))

private lemma slab_bulk_bd {c s ω₁ ω₂ Y₁ Y₂ : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hω₂ : ω₂ ≠ 0) :
    ‖∫ p in slabSet c s Y₁ Y₂, qexp2 ω₁ ω₂ p.1 p.2 / ((p.1 ^ 2 : ℝ) : ℂ)‖ ≤
      4 * (2 * Real.sqrt 2) / Real.sqrt |ω₂| := by
  set r : ℝ := 1 / (2 * Real.sqrt 2); have hr_pos : 0 < r := by positivity
  set E : Set (ℝ × ℝ) := slabSet c s Y₁ Y₂
  let g : ℝ × ℝ → ℂ := fun p ↦ qexp2 ω₁ ω₂ p.1 p.2 / ((p.1 ^ 2 : ℝ) : ℂ)
  have hg_int : Integrable (E.indicator g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_slab_bulk hcs
  rw [← MeasureTheory.integral_indicator (isClosed_slabSet c s Y₁ Y₂).measurableSet,
    Measure.volume_eq_prod, MeasureTheory.integral_prod _ hg_int]
  have houter : (fun x : ℝ ↦ ∫ y : ℝ, E.indicator g (x, y)) =
      (Set.Icc r (1 / Real.sqrt 2)).indicator (fun x : ℝ ↦ ∫ y : ℝ, E.indicator g (x, y)) := by
    funext x; by_cases hx : x ∈ Set.Icc r (1 / Real.sqrt 2)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, show (fun y : ℝ ↦ E.indicator g (x, y)) = 0 from
        funext fun y ↦ Set.indicator_of_notMem (fun hm ↦ hx (slabSet_subset hcs hm).1) _,
        Pi.zero_def, integral_zero]
  rw [houter, MeasureTheory.integral_indicator measurableSet_Icc]
  have hpt : ∀ x ∈ Set.Icc r (1 / Real.sqrt 2),
      ‖∫ y : ℝ, E.indicator g (x, y)‖ ≤ (4 / Real.sqrt |ω₂|) * (1 / x ^ 2) := fun x hx ↦ by
    let αx : ℝ := max Y₁ (max ((c * x - 1 / 2) / s) ((-s * x - 1 / 2) / c))
    let βx : ℝ := min Y₂ (min ((c * x + 1 / 2) / s) ((-s * x + 1 / 2) / c))
    have hslice_x : ∀ y : ℝ, (x, y) ∈ E ↔ αx ≤ y ∧ y ≤ βx := fun y ↦ by
      have h1 : |c * x - s * y| ≤ 1 / 2 ↔ (c * x - 1 / 2) / s ≤ y ∧ y ≤ (c * x + 1 / 2) / s := by
        rw [← abs_neg, neg_sub]; exact abs_mul_sub_le_iff hs
      have h2 : |s * x + c * y| ≤ 1 / 2 ↔ (-s * x - 1 / 2) / c ≤ y ∧ y ≤ (-s * x + 1 / 2) / c := by
        rw [show s * x + c * y = c * y - (-s * x) by ring]; exact abs_mul_sub_le_iff hc
      simp only [E, slabSet, rotSquare, Set.mem_ofPred_eq, show 1 / (2 * Real.sqrt 2) ≤ x from hx.1,
        true_and, h1, h2, αx, βx, max_le_iff, le_min_iff]; tauto
    rcases lt_or_ge βx αx with hαβ | hαβ
    · rw [show (fun y : ℝ ↦ E.indicator g (x, y)) = 0 from funext fun y ↦
        Set.indicator_of_notMem (fun hm ↦ by have := (hslice_x y).mp hm; linarith) _,
        Pi.zero_def, integral_zero, norm_zero]; positivity
    · rw [integral_indicator_eq_interval_of_iff (φ := fun y ↦ (x, y)) hαβ hslice_x]
      simp_rw [show ∀ y : ℝ, g (x, y) = (qexp1 ω₁ x / ((x ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((ω₂ * y ^ 2 + 0 * y : ℝ) : ℂ)) from fun y ↦ by
          dsimp only [g]; rw [qexp2_eq_mul]; simp only [zero_mul, add_zero]; ring,
        intervalIntegral.integral_const_mul]
      rw [norm_mul, norm_div, Complex.norm_exp_I_mul_ofReal, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_integral_exp_quadratic_subinterval_le (β := 0) hω₂ hαβ) (by positivity)
  have hr_le : r ≤ 1 / Real.sqrt 2 := div_le_div_of_nonneg_left zero_le_one
    (Real.sqrt_pos.mpr zero_lt_two) (by linarith [Real.sqrt_pos.mpr zero_lt_two])
  have hinv_cont : ContinuousOn (fun x : ℝ ↦ (1 / x ^ 2 : ℝ)) (Set.Icc r (1 / Real.sqrt 2)) :=
    continuousOn_const.div (by fun_prop) fun x hx ↦ pow_ne_zero 2 (lt_of_lt_of_le hr_pos hx.1).ne'
  have hinv_int : ∫ x in r..(1 / Real.sqrt 2), (1 / x ^ 2 : ℝ) ≤ 2 * Real.sqrt 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -(t⁻¹)) (by
      rw [Set.uIcc_of_le hr_le]; intro x hx; have hx_pos : 0 < x := lt_of_lt_of_le hr_pos hx.1
      exact (hasDerivAt_inv hx_pos.ne').neg.congr_deriv (by field_simp [hx_pos.ne']))
      (hinv_cont.intervalIntegrable_of_Icc hr_le)]
    linarith [show r⁻¹ = 2 * Real.sqrt 2 by dsimp only [r]; simp,
      show 0 ≤ (1 / Real.sqrt 2)⁻¹ by positivity]
  calc _ ≤ ∫ x in Set.Icc r (1 / Real.sqrt 2), (4 / Real.sqrt |ω₂|) * (1 / x ^ 2) :=
        (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          hg_int.integral_prod_left.norm.integrableOn
          (continuousOn_const.mul hinv_cont).integrableOn_Icc measurableSet_Icc hpt)
    _ = (4 / Real.sqrt |ω₂|) * ∫ x in r..(1 / Real.sqrt 2), (1 / x ^ 2 : ℝ) := by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le hr_le, intervalIntegral.integral_const_mul]
    _ ≤ 4 * (2 * Real.sqrt 2) / Real.sqrt |ω₂| :=
        (mul_le_mul_of_nonneg_left hinv_int (by positivity)).trans_eq (by ring)

private lemma norm_setIntegral_slab_le
    {c s ω₁ ω₂ Y₁ Y₂ : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hω₁ : 1 ≤ |ω₁|) (hω₂ : 1 ≤ |ω₂|)
    (hY₁ : -Real.sqrt (3 / 8) ≤ Y₁) (hY₂ : Y₂ ≤ Real.sqrt (3 / 8)) :
    ‖∫ p in slabSet c s Y₁ Y₂, qexp2 ω₁ ω₂ p.1 p.2‖ ≤
      20 * (2 * Real.sqrt 2) / (|ω₁| * Real.sqrt |ω₂|) := by
  set r : ℝ := 1 / (2 * Real.sqrt 2); have hr_pos : 0 < r := by positivity
  have hω₁_ne : ω₁ ≠ 0 := abs_pos.mp (by linarith); have hω₂_ne : ω₂ ≠ 0 := abs_pos.mp (by linarith)
  set E : Set (ℝ × ℝ) := slabSet c s Y₁ Y₂
  have hEm : MeasurableSet E := (isClosed_slabSet c s Y₁ Y₂).measurableSet
  let a : ℝ → ℝ := fun y ↦ max r (max ((s * y - 1 / 2) / c) ((-c * y - 1 / 2) / s))
  let b : ℝ → ℝ := fun y ↦ min ((s * y + 1 / 2) / c) ((-c * y + 1 / 2) / s)
  set y_min : ℝ := max Y₁ (max ((c * r - 1 / 2) / s) (-(c + s) / 2))
  set y_max : ℝ := min Y₂ (min ((1 / 2 - s * r) / c) ((c + s) / 2))
  have hmem_E : ∀ x y : ℝ, (x, y) ∈ E ↔ Y₁ ≤ y ∧ y ≤ Y₂ ∧ a y ≤ x ∧ x ≤ b y := fun x y ↦ by
    have h1 := abs_mul_sub_le_iff (q := s * y) (u := x) hc
    have h2 : |s * x + c * y| ≤ 1 / 2 ↔ (-c * y - 1 / 2) / s ≤ x ∧ x ≤ (-c * y + 1 / 2) / s := by
      rw [show s * x + c * y = s * x - (-c * y) by ring]; exact abs_mul_sub_le_iff hs
    simp only [E, slabSet, rotSquare, Set.mem_ofPred_eq, h1, h2, a, b, max_le_iff, le_min_iff]
    tauto
  have hy_range : ∀ y : ℝ, (Y₁ ≤ y ∧ y ≤ Y₂ ∧ a y ≤ b y) ↔ y_min ≤ y ∧ y ≤ y_max := fun y ↦ by
    have hrb1 : r ≤ (s * y + 1 / 2) / c ↔ (c * r - 1 / 2) / s ≤ y := by
      rw [le_div_iff₀ hc, div_le_iff₀ hs]; constructor <;> intro h <;> linarith
    have hrb2 : r ≤ (-c * y + 1 / 2) / s ↔ y ≤ (1 / 2 - s * r) / c := by
      rw [le_div_iff₀ hs, le_div_iff₀ hc]; constructor <;> intro h <;> linarith
    have ha1b2 : (s * y - 1 / 2) / c ≤ (-c * y + 1 / 2) / s ↔ y ≤ (c + s) / 2 := by
      rw [div_le_div_iff₀ hc hs]
      have : (s * y - 1 / 2) * s - (-c * y + 1 / 2) * c = y - (c + s) / 2 := by
        linear_combination y * hcs
      constructor <;> intro h <;> linarith
    have ha2b1 : (-c * y - 1 / 2) / s ≤ (s * y + 1 / 2) / c ↔ -(c + s) / 2 ≤ y := by
      rw [div_le_div_iff₀ hs hc]
      have : (-c * y - 1 / 2) * c - (s * y + 1 / 2) * s = -(c + s) / 2 - y := by
        linear_combination -y * hcs
      constructor <;> intro h <;> linarith
    simp only [a, b, y_min, y_max, max_le_iff, le_min_iff, hrb1, hrb2, ha1b2, ha2b1,
      div_le_div_of_nonneg_right (by linarith : s * y - 1 / 2 ≤ s * y + 1 / 2) hc.le,
      div_le_div_of_nonneg_right (by linarith : -c * y - 1 / 2 ≤ -c * y + 1 / 2) hs.le,
      true_and, and_true]; tauto
  rcases lt_or_ge y_max y_min with hy_empty | hy_le
  · have hE_empty : E = ∅ := by
      ext ⟨x, y⟩; simp only [Set.mem_empty_iff_false, iff_false]; intro hm
      obtain ⟨h1, h2, hax, hxb⟩ := (hmem_E x y).mp hm
      linarith [(hy_range y).mp ⟨h1, h2, hax.trans hxb⟩]
    rw [hE_empty, setIntegral_empty, norm_zero]; positivity
  let f : ℝ × ℝ → ℂ := fun p ↦ qexp2 ω₁ ω₂ p.1 p.2
  let g : ℝ × ℝ → ℂ := fun p ↦ f p / ((p.1 ^ 2 : ℝ) : ℂ)
  have hf_int : Integrable (E.indicator f) volume :=
    (integrable_indicator_iff hEm).mpr
      ((show Continuous f by fun_prop).continuousOn.integrableOn_compact (isCompact_slabSet hcs))
  have hg_int : Integrable (E.indicator g) volume := integrable_slab_bulk hcs
  have hslice_y : ∀ (h : ℝ × ℝ → ℂ) {y : ℝ}, y ∈ Set.Icc y_min y_max →
      (∫ x : ℝ, E.indicator h (x, y)) = ∫ x in a y..b y, h (x, y) := fun h y hy ↦ by
    obtain ⟨hY1y, hY2y, hab_y⟩ := (hy_range y).mpr hy
    exact integral_indicator_eq_interval_of_iff (φ := fun x ↦ (x, y)) hab_y fun x ↦ by
      rw [hmem_E]; tauto
  have hFubini_y : ∀ {h : ℝ × ℝ → ℂ}, Integrable (E.indicator h) volume →
      ∫ p in E, h p = ∫ y in y_min..y_max, ∫ x in a y..b y, h (x, y) := fun {h} hh ↦ by
    rw [← MeasureTheory.integral_indicator hEm, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_symm _ hh]
    have houter : (fun y : ℝ ↦ ∫ x : ℝ, E.indicator h (x, y)) =
        (Set.Icc y_min y_max).indicator (fun y : ℝ ↦ ∫ x in a y..b y, h (x, y)) := by
      funext y; by_cases hy : y ∈ Set.Icc y_min y_max
      · rw [Set.indicator_of_mem hy, hslice_y h hy]
      · rw [Set.indicator_of_notMem hy, show (fun x : ℝ ↦ E.indicator h (x, y)) = 0 from
          funext fun x ↦ Set.indicator_of_notMem (fun hm ↦ hy (by
            obtain ⟨h1, h2, hax, hxb⟩ := (hmem_E x y).mp hm
            exact (hy_range y).mp ⟨h1, h2, hax.trans hxb⟩)) _, Pi.zero_def, integral_zero]
    rw [houter, MeasureTheory.integral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hy_le]
  let c₁ : ℂ := 2 * Complex.I * (ω₁ : ℂ)
  let hT1 : ℝ → ℂ := fun y ↦ qexp2 ω₂ ω₁ y (b y) / (b y : ℂ)
  let hT2 : ℝ → ℂ := fun y ↦ qexp2 ω₂ ω₁ y (a y) / (a y : ℂ)
  let hT3 : ℝ → ℂ := fun y ↦ ∫ x in a y..b y, g (x, y)
  have hab_on : ∀ y ∈ Set.Icc y_min y_max, r ≤ a y ∧ a y ≤ b y := fun y hy ↦
    ⟨le_max_left _ _, ((hy_range y).mpr hy).2.2⟩
  have hT1_int : IntervalIntegrable hT1 volume y_min y_max :=
    (continuousOn_phase_div (by dsimp only [b]; fun_prop) fun y hy ↦
      lt_of_lt_of_le hr_pos ((hab_on y hy).1.trans (hab_on y hy).2)).intervalIntegrable_of_Icc hy_le
  have hT2_int : IntervalIntegrable hT2 volume y_min y_max :=
    (continuousOn_phase_div (by dsimp only [a]; fun_prop) fun y hy ↦
      lt_of_lt_of_le hr_pos (hab_on y hy).1).intervalIntegrable_of_Icc hy_le
  have hT3_int : IntervalIntegrable hT3 volume y_min y_max :=
    ((by simpa [Measure.volume_eq_prod] using hg_int :
      Integrable (E.indicator g) (volume.prod volume)).integral_prod_right.intervalIntegrable
        (a := y_min) (b := y_max)).congr fun y hy ↦ by
      rw [Set.uIoc_of_le hy_le] at hy; exact hslice_y g (Set.Ioc_subset_Icc_self hy)
  have hsplit_eq : ∫ p in E, f p = c₁⁻¹ * ((∫ y in y_min..y_max, hT1 y) -
      (∫ y in y_min..y_max, hT2 y) + (∫ y in y_min..y_max, hT3 y)) := by
    rw [hFubini_y hf_int]
    have hinner : ∀ y ∈ Set.uIcc y_min y_max,
        (∫ x in a y..b y, f (x, y)) = c₁⁻¹ * (hT1 y - hT2 y + hT3 y) := by
      rw [Set.uIcc_of_le hy_le]; intro y hy
      have hfac : ∀ x : ℝ, f (x, y) = qexp1 ω₂ y * qexp1 ω₁ x := fun x ↦ by
        dsimp only [f]; rw [qexp2_eq_mul, mul_comm]
      simp_rw [hfac, intervalIntegral.integral_const_mul]
      rw [integral_exp_quadratic_ibp hω₁_ne (lt_of_lt_of_le hr_pos (hab_on y hy).1) (hab_on y hy).2,
        show hT3 y = qexp1 ω₂ y * ∫ x in a y..b y, qexp1 ω₁ x / ((x ^ 2 : ℝ) : ℂ) by
          dsimp only [hT3, g]; simp_rw [hfac, mul_div_assoc, intervalIntegral.integral_const_mul]]
      dsimp only [hT1, hT2, c₁]; simp_rw [qexp2_eq_mul]; ring
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hT1_int.sub hT2_int) hT3_int,
      intervalIntegral.integral_sub hT1_int hT2_int]
  have hy_lo : -Real.sqrt (3 / 8) ≤ y_min := hY₁.trans (le_max_left _ _)
  have hy_hi : y_max ≤ Real.sqrt (3 / 8) := (min_le_left _ _).trans hY₂
  have hT1_bd := slab_upper_bd (ω₁ := ω₁) hc hs hcs hω₂ hy_le hy_lo hy_hi fun y hy ↦
    (hab_on y hy).1.trans (hab_on y hy).2
  have hT2_bd := slab_lower_bd (ω₁ := ω₁) hc hs hcs hω₂ hy_le hy_lo hy_hi
  have hT3_bd : ‖∫ y in y_min..y_max, hT3 y‖ ≤ 4 * (2 * Real.sqrt 2) / Real.sqrt |ω₂| := by
    rw [← hFubini_y hg_int]; exact slab_bulk_bd hc hs hcs hω₂_ne
  rw [hsplit_eq, norm_mul, norm_inv, show ‖c₁‖ = 2 * |ω₁| by
    dsimp only [c₁]; simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]]
  exact (mul_le_mul_of_nonneg_left (((norm_add_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hT1_bd hT2_bd) hT3_bd)) (by positivity)).trans_eq
    (by field_simp [(abs_pos.mpr hω₁_ne).ne']; ring)

private lemma norm_prod_fresnel_sub_le
    {μ₁ μ₂ r : ℝ} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hle : |μ₁| ≤ |μ₂|) (hr : 0 < r) :
    ‖(∫ p in Set.Icc (-r) r ×ˢ Set.Icc (-r) r, qexp2 μ₁ μ₂ p.1 p.2) - fresnelLim2 μ₁ μ₂‖ ≤
      (2 * Real.sqrt Real.pi + 8) / (r * |μ₁| * Real.sqrt |μ₂|) := by
  let I₁ : ℂ := ∫ x in (-r)..r, qexp1 μ₁ x; let I₂ : ℂ := ∫ y in (-r)..r, qexp1 μ₂ y
  let L₁ : ℂ := (Real.sqrt (Real.pi / |μ₁|) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi / 4 * (if 0 < μ₁ then 1 else -1) : ℝ) : ℂ))
  let L₂ : ℂ := (Real.sqrt (Real.pi / |μ₂|) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi / 4 * (if 0 < μ₂ then 1 else -1) : ℝ) : ℂ))
  have hprod_int : (∫ p in Set.Icc (-r) r ×ˢ Set.Icc (-r) r, qexp2 μ₁ μ₂ p.1 p.2) = I₁ * I₂ := by
    have hint : IntegrableOn (fun p : ℝ × ℝ ↦ qexp2 μ₁ μ₂ p.1 p.2)
        (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) (volume.prod volume) :=
      (show Continuous _ by fun_prop).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
    simp_rw [show ∀ x : ℝ, (∫ y in Set.Icc (-r) r, qexp2 μ₁ μ₂ x y) = qexp1 μ₁ x * I₂ from
      fun x ↦ by
        simp_rw [qexp2_eq_mul, integral_const_mul]
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)], integral_mul_const]
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have hprod_lim : L₁ * L₂ = fresnelLim2 μ₁ μ₂ := by
    have hsq : Real.sqrt (Real.pi / |μ₁|) * Real.sqrt (Real.pi / |μ₂|) =
        Real.pi / Real.sqrt |μ₁ * μ₂| := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, ← sq, ← abs_mul,
        Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
    dsimp only [L₁, L₂, fresnelLim2]
    rw [show ((Real.sqrt (Real.pi / |μ₁|) : ℂ) * _) * ((Real.sqrt (Real.pi / |μ₂|) : ℂ) * _) =
        ((Real.sqrt (Real.pi / |μ₁|) * Real.sqrt (Real.pi / |μ₂|) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((Real.pi / 4 * (if 0 < μ₁ then 1 else -1) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.pi / 4 * (if 0 < μ₂ then 1 else -1) : ℝ) : ℂ))) by
        push_cast; ring, hsq, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hprod_int, ← hprod_lim, show I₁ * I₂ - L₁ * L₂ = (I₁ - L₁) * L₂ + I₁ * (I₂ - L₂) by ring]
  have hL2 : ‖L₂‖ = Real.sqrt Real.pi / Real.sqrt |μ₂| := by
    dsimp only [L₂]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_I_mul_ofReal, mul_one,
      Real.sqrt_div Real.pi_pos.le]
  have hI1 : ‖I₁‖ ≤ 4 / Real.sqrt |μ₁| := by
    simpa [I₁, qexp1] using norm_integral_exp_quadratic_subinterval_le (β := 0) hμ₁ (by linarith)
  have hterm2 : (4 / Real.sqrt |μ₁|) * (2 / (|μ₂| * r)) ≤ 8 / (r * |μ₁| * Real.sqrt |μ₂|) := by
    rw [show (4 / Real.sqrt |μ₁|) * (2 / (|μ₂| * r)) = 8 / (r * (Real.sqrt |μ₁| * |μ₂|)) by ring]
    have hμ₁_pos : 0 < |μ₁| := abs_pos.mpr hμ₁; have hμ₂_pos : 0 < |μ₂| := abs_pos.mpr hμ₂
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by have := mul_le_mul_of_nonneg_left (mul_sqrt_le_of_le hμ₁_pos.le hle) hr.le; linarith)
  calc _ ≤ ‖I₁ - L₁‖ * ‖L₂‖ + ‖I₁‖ * ‖I₂ - L₂‖ := by
        simpa only [norm_mul] using norm_add_le ((I₁ - L₁) * L₂) (I₁ * (I₂ - L₂))
    _ ≤ (2 / (|μ₁| * r)) * (Real.sqrt Real.pi / Real.sqrt |μ₂|) +
          (4 / Real.sqrt |μ₁|) * (2 / (|μ₂| * r)) := by
        rw [hL2]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (norm_integral_exp_quadratic_symm_sub_le hμ₁ hr)
            (by positivity))
          (mul_le_mul hI1 (norm_integral_exp_quadratic_symm_sub_le hμ₂ hr) (norm_nonneg _)
            (by positivity))
    _ ≤ (2 * Real.sqrt Real.pi + 8) / (r * |μ₁| * Real.sqrt |μ₂|) :=
        (add_le_add le_rfl hterm2).trans_eq (by ring)

private lemma volume_prod_fst_eq (x₀ : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = x₀} = 0 := by
  rw [show {p : ℝ × ℝ | p.1 = x₀} = ({x₀} : Set ℝ) ×ˢ Set.univ by ext p; simp,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma norm_integral_rotSquare_sub_le
    {c s ν₁ ν₂ : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hν₁ : 1 ≤ |ν₁|) (hle : |ν₁| ≤ |ν₂|) :
    ‖(∫ p in rotSquare c s, qexp2 ν₁ ν₂ p.1 p.2) - fresnelLim2 ν₁ ν₂‖ ≤
      ((2 * Real.sqrt Real.pi + 88) * (2 * Real.sqrt 2)) / (|ν₁| * Real.sqrt |ν₂|) := by
  have hν₂ : 1 ≤ |ν₂| := hν₁.trans hle
  have hν₁_ne : ν₁ ≠ 0 := abs_pos.mp (by linarith); have hν₂_ne : ν₂ ≠ 0 := abs_pos.mp (by linarith)
  set r : ℝ := 1 / (2 * Real.sqrt 2); have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 = 1 / 8 := by
    dsimp only [r]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  let f : ℝ × ℝ → ℂ := fun p ↦ qexp2 ν₁ ν₂ p.1 p.2; let Q : Set (ℝ × ℝ) := rotSquare c s
  let Sm : Set (ℝ × ℝ) := Q ∩ {p : ℝ × ℝ | -r ≤ p.1 ∧ p.1 ≤ r}
  let Sr : Set (ℝ × ℝ) := Set.Icc (-r) r ×ˢ Set.Icc (-r) r
  let Rr' : Set (ℝ × ℝ) := Q ∩ {p | r < p.1}; let Rl' : Set (ℝ × ℝ) := Q ∩ {p | p.1 < -r}
  let Rt' : Set (ℝ × ℝ) := Sm ∩ {p | r < p.2}; let Rb' : Set (ℝ × ℝ) := Sm ∩ {p | p.2 < -r}
  have hSr_sub : Sr ⊆ Q := fun p hp ↦ by
    have hsq : ∀ {u : ℝ}, u ∈ Set.Icc (-r) r → u ^ 2 ≤ 1 / 8 := fun {u} hu ↦ by
      linarith [sq_le_sq.mpr (show |u| ≤ |r| by rw [abs_of_pos hr_pos, abs_le]; exact hu), hr_sq]
    have hx2 := hsq hp.1; have hy2 := hsq hp.2
    have hsum : (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      linear_combination (p.1 ^ 2 + p.2 ^ 2) * hcs
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (s * p.1 + c * p.2)]) (by norm_num),
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c * p.1 - s * p.2)]) (by norm_num)⟩
  have hQ_part : Q = (Sm ∪ Rr') ∪ Rl' := by
    ext p; refine ⟨fun hp ↦ (lt_or_ge r p.1).elim (fun h1 ↦ Or.inl (Or.inr ⟨hp, h1⟩)) fun h1 ↦
      (lt_or_ge p.1 (-r)).elim (fun h2 ↦ Or.inr ⟨hp, h2⟩) fun h2 ↦ Or.inl (Or.inl ⟨hp, h2, h1⟩),
      fun h ↦ by rcases h with (h | h) | h <;> exact h.1⟩
  have hSm_part : Sm = (Sr ∪ Rt') ∪ Rb' := by
    ext p; refine ⟨fun hp ↦ (lt_or_ge r p.2).elim (fun h1 ↦ Or.inl (Or.inr ⟨hp, h1⟩)) fun h1 ↦
      (lt_or_ge p.2 (-r)).elim (fun h2 ↦ Or.inr ⟨hp, h2⟩) fun h2 ↦ Or.inl (Or.inl ⟨hp.2, h2, h1⟩),
      fun h ↦ by rcases h with (h | h) | h; exacts [⟨hSr_sub h, h.1⟩, h.1, h.1]⟩
  have hf_Q : IntegrableOn f Q volume :=
    (show Continuous f by fun_prop).continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_rotSquare c s) fun p hp ↦ by
        have hsq := rotSquare_sq_add_sq_le hcs hp
        exact ⟨abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one),
          abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) zero_le_one)⟩)
  have hQ_m := (isClosed_rotSquare c s).measurableSet
  have hRr_m : MeasurableSet Rr' := hQ_m.inter (measurableSet_lt measurable_const measurable_fst)
  have hRl_m : MeasurableSet Rl' := hQ_m.inter (measurableSet_lt measurable_fst measurable_const)
  have hSm_m : MeasurableSet Sm :=
    hQ_m.inter ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
  have hRt_m : MeasurableSet Rt' := hSm_m.inter (measurableSet_lt measurable_const measurable_snd)
  have hRb_m : MeasurableSet Rb' := hSm_m.inter (measurableSet_lt measurable_snd measurable_const)
  have hsplit : ∫ p in Q, f p = (∫ p in Sr, f p) + (∫ p in Rr', f p) + (∫ p in Rl', f p) +
      (∫ p in Rt', f p) + (∫ p in Rb', f p) := by
    have hf_Sm : IntegrableOn f Sm volume := hf_Q.mono_set fun _ h ↦ h.1
    have h1 : ∫ p in Sm ∪ Rr', f p = (∫ p in Sm, f p) + ∫ p in Rr', f p :=
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Sm, Rr', Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2; linarith [h1.2.2, h2.2])
        hRr_m hf_Sm (hf_Q.mono_set fun _ h ↦ h.1)
    have h2 : ∫ p in Q, f p = (∫ p in Sm ∪ Rr', f p) + ∫ p in Rl', f p := by
      rw [hQ_part]; exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Sm, Rr', Rl', Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
        exact h1.elim (fun h ↦ by linarith [h.2.1, h2.2]) fun h ↦ by linarith [h.2, h2.2, hr_pos])
        hRl_m (hf_Q.mono_set fun _ h ↦ hQ_part ▸ Or.inl h) (hf_Q.mono_set fun _ h ↦ h.1)
    have h3 : ∫ p in Sr ∪ Rt', f p = (∫ p in Sr, f p) + ∫ p in Rt', f p :=
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Sr, Rt', Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
          Set.mem_Icc] at h1 h2; linarith [h1.2.2, h2.2])
        hRt_m (hf_Q.mono_set hSr_sub) (hf_Sm.mono_set fun _ h ↦ h.1)
    have h4 : ∫ p in Sm, f p = (∫ p in Sr ∪ Rt', f p) + ∫ p in Rb', f p := by
      rw [hSm_part]; exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Sr, Rt', Rb', Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
          Set.mem_Icc] at h1 h2
        exact h1.elim (fun h ↦ by linarith [h.2.1, h2.2]) fun h ↦ by linarith [h.2, h2.2, hr_pos])
        hRb_m (hf_Sm.mono_set fun _ h ↦ hSm_part ▸ Or.inl h) (hf_Sm.mono_set fun _ h ↦ h.1)
    rw [h2, h1, h4, h3]; ring
  have hneg_symm : ∀ {A B : Set (ℝ × ℝ)}, MeasurableSet B →
      (fun p : ℝ × ℝ ↦ (-1 * p.1 + 0 * p.2, 0 * p.1 + -1 * p.2)) ⁻¹' A = B →
      ∫ p in A, f p = ∫ p in B, f p := fun {A B} hBm hpre ↦ by
    rw [setIntegral_comp_linear2 (-1) 0 0 (-1) (by norm_num), hpre]
    exact setIntegral_congr_fun hBm fun p _ ↦ by dsimp only [f, qexp2]; congr 3; ring
  have hrot_neg : ∀ x y : ℝ, (-1 * x + 0 * y, 0 * x + -1 * y) ∈ Q ↔ (x, y) ∈ Q := fun x y ↦ by
    simp only [Q, rotSquare, Set.mem_ofPred_eq,
      show c * (-1 * x + 0 * y) - s * (0 * x + -1 * y) = -(c * x - s * y) by ring,
      show s * (-1 * x + 0 * y) + c * (0 * x + -1 * y) = -(s * x + c * y) by ring, abs_neg]
  have hRl_eq : ∫ p in Rl', f p = ∫ p in Rr', f p := hneg_symm hRr_m <| by
    ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, Rl', Rr', Set.mem_ofPred_eq,
      hrot_neg]; exact ⟨fun h ↦ ⟨h.1, by linarith [h.2]⟩, fun h ↦ ⟨h.1, by linarith [h.2]⟩⟩
  have hRb_eq : ∫ p in Rb', f p = ∫ p in Rt', f p := hneg_symm hRt_m <| by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Rb', Rt', Sm, Set.mem_ofPred_eq, hrot_neg]
    exact ⟨fun h ↦ ⟨⟨h.1.1, by linarith [h.1.2.2], by linarith [h.1.2.1]⟩, by linarith [h.2]⟩,
      fun h ↦ ⟨⟨h.1.1, by linarith [h.1.2.2], by linarith [h.1.2.1]⟩, by linarith [h.2]⟩⟩
  have hRr_bd : ‖∫ p in Rr', f p‖ ≤ 20 * (2 * Real.sqrt 2) / (|ν₁| * Real.sqrt |ν₂|) := by
    have hRr_ae : Rr' =ᵐ[volume] slabSet c s (-Real.sqrt (3 / 8)) (Real.sqrt (3 / 8)) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun p hp ↦ ?_) (volume_prod_fst_eq r),
        measure_mono_null (fun p hp ↦ ?_) (volume_prod_fst_eq r)⟩
      · exfalso; have hsq := rotSquare_sq_add_sq_le hcs hp.1.1; have hrp : r < p.1 := hp.1.2
        have hy2 : p.2 ^ 2 ≤ (Real.sqrt (3 / 8)) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; nlinarith [hr_sq, hr_pos, hrp, hsq]
        exact hp.2 ⟨hp.1.1, hrp.le, abs_le.mp (abs_le_of_sq_le_sq hy2 (Real.sqrt_nonneg _))⟩
      · simp only [Set.mem_sdiff, slabSet, Rr', Set.mem_inter_iff, Set.mem_ofPred_eq, not_and,
          not_lt] at hp ⊢
        exact le_antisymm (hp.2 hp.1.1) hp.1.2.1
    rw [setIntegral_congr_set hRr_ae]
    exact norm_setIntegral_slab_le hc hs hcs hν₁ hν₂ le_rfl le_rfl
  have hRt_bd : ‖∫ p in Rt', f p‖ ≤ 20 * (2 * Real.sqrt 2) / (|ν₁| * Real.sqrt |ν₂|) := by
    rw [setIntegral_comp_linear2 0 (-1) 1 0 (by norm_num)]
    have hpre : (fun p : ℝ × ℝ ↦ (0 * p.1 + -1 * p.2, 1 * p.1 + 0 * p.2)) ⁻¹' Rt' =
        {p ∈ Q | r < p.1 ∧ -r ≤ p.2 ∧ p.2 ≤ r} := by
      ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, Rt', Sm, Q, rotSquare,
        Set.mem_ofPred_eq, abs_neg,
        show c * (0 * x + -1 * y) - s * (1 * x + 0 * y) = -(s * x + c * y) by ring,
        show s * (0 * x + -1 * y) + c * (1 * x + 0 * y) = c * x - s * y by ring]
      exact ⟨fun h ↦ ⟨⟨h.1.1.2, h.1.1.1⟩, by linarith [h.2], by linarith [h.1.2.2],
          by linarith [h.1.2.1]⟩, fun h ↦ ⟨⟨⟨h.1.2, h.1.1⟩, by linarith [h.2.2.2],
          by linarith [h.2.2.1]⟩, by linarith [h.2.1]⟩⟩
    have hae_t : {p ∈ Q | r < p.1 ∧ -r ≤ p.2 ∧ p.2 ≤ r} =ᵐ[volume] slabSet c s (-r) r := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun p hp ↦ (hp.2 ⟨hp.1.1, hp.1.2.1.le, hp.1.2.2⟩).elim)
          (volume_prod_fst_eq r), measure_mono_null (fun p hp ↦ ?_) (volume_prod_fst_eq r)⟩
      simp only [Set.mem_sdiff, slabSet, Set.mem_ofPred_eq, not_and] at hp ⊢
      by_contra hne
      exact hp.2 hp.1.1 (lt_of_le_of_ne hp.1.2.1 (Ne.symm hne)) hp.1.2.2.1 hp.1.2.2.2
    rw [hpre, setIntegral_congr_set hae_t,
      setIntegral_congr_fun (isClosed_slabSet c s (-r) r).measurableSet
        (fun p _ ↦ show f (0 * p.1 + -1 * p.2, 1 * p.1 + 0 * p.2) = qexp2 ν₂ ν₁ p.1 p.2 by
          dsimp only [f, qexp2]; congr 3; ring)]
    have hr_le38 : r ≤ Real.sqrt (3 / 8) := by
      rw [Real.le_sqrt hr_pos.le (by norm_num), hr_sq]; norm_num
    exact (norm_setIntegral_slab_le hc hs hcs hν₂ hν₁ (neg_le_neg hr_le38) hr_le38).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_sqrt_le_of_le (abs_nonneg ν₁) hle))
  have hSr_bd : ‖(∫ p in Sr, f p) - fresnelLim2 ν₁ ν₂‖ ≤
      (2 * Real.sqrt Real.pi + 8) * (2 * Real.sqrt 2) / (|ν₁| * Real.sqrt |ν₂|) :=
    (norm_prod_fresnel_sub_le hν₁_ne hν₂_ne hle hr_pos).trans_eq
      (by dsimp only [r]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne'])
  let s₀ := (∫ p in Sr, f p) - fresnelLim2 ν₁ ν₂
  let s₁ := ∫ p in Rr', f p; let s₂ := ∫ p in Rt', f p
  rw [hsplit, hRl_eq, hRb_eq, show (∫ p in Sr, f p) + s₁ + s₁ + s₂ + s₂ - fresnelLim2 ν₁ ν₂ =
      s₀ + 2 * s₁ + 2 * s₂ by dsimp only [s₀]; ring]
  have htri : ‖s₀ + 2 * s₁ + 2 * s₂‖ ≤ ‖s₀‖ + 2 * ‖s₁‖ + 2 * ‖s₂‖ := by
    have h := (norm_add_le (s₀ + 2 * s₁) (2 * s₂)).trans
      (add_le_add (norm_add_le s₀ (2 * s₁)) le_rfl)
    simpa only [norm_mul, Complex.norm_ofNat] using h
  exact htri.trans ((add_le_add (add_le_add hSr_bd (mul_le_mul_of_nonneg_left hRr_bd zero_le_two))
    (mul_le_mul_of_nonneg_left hRt_bd zero_le_two)).trans_eq (by ring))

/-- Quantitative 2D quadratic oscillatory integral truncation bound on the unit square
`[-1/2, 1/2]^2` (Lemma S1(iii), `lem:osc`): there is an absolute constant `C > 0` such that
whenever a real symmetric `2 × 2` matrix `Ω` has real eigenvalues `μ₁, μ₂` with
`1 ≤ min |μ₁| |μ₂|`, the unit-square integral differs from the full-plane Gaussian-Fresnel value
`(π / √|det Ω|) exp(i π σ / 4)` by at most `C / (√|det Ω| * √(min |μ₁| |μ₂|))`. -/
theorem exists_const_norm_quadOscIntegral_unit_sub_le :
    ∃ C > (0 : ℝ), ∀ (Ω : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : ℝ),
      Ω.IsSymm → Ω.trace = μ₁ + μ₂ → Ω.det = μ₁ * μ₂ → 1 ≤ min |μ₁| |μ₂| →
      ‖quadOscIntegral Ω (1 / 2) -
          ((Real.pi / Real.sqrt |Ω.det| : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi / 4 * ((if 0 < μ₁ then 1 else -1) +
              (if 0 < μ₂ then 1 else -1)) : ℝ) : ℂ))‖ ≤
        C / (Real.sqrt |Ω.det| * Real.sqrt (min |μ₁| |μ₂|)) := by
  refine ⟨300, by norm_num, fun Ω μ₁ μ₂ hΩ htr hdet hmin ↦ ?_⟩
  have hmain : ∀ (ν₁ ν₂ : ℝ), Ω.trace = ν₁ + ν₂ → Ω.det = ν₁ * ν₂ → 1 ≤ |ν₁| → |ν₁| ≤ |ν₂| →
      ‖quadOscIntegral Ω (1 / 2) - fresnelLim2 ν₁ ν₂‖ ≤
        300 / (Real.sqrt |ν₁ * ν₂| * Real.sqrt |ν₁|) := fun ν₁ ν₂ htr' hdet' hν₁ hle ↦ by
    have hν₁_ne : ν₁ ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hν₁)
    have hν₂_ne : ν₂ ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one (hν₁.trans hle))
    obtain ⟨c, s, σ, hc, hs, hcs, hσ, hdiag⟩ := exists_ortho_diag_symm_two hΩ htr' hdet'
    have hσ_abs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have hdet_T : |c * (σ * c) - (-s) * (σ * s)| = 1 := by
      rw [show c * (σ * c) - (-s) * (σ * s) = σ * (c ^ 2 + s ^ 2) by ring, hcs, mul_one, hσ_abs]
    have hquad_eq : quadOscIntegral Ω (1 / 2) = ∫ p in rotSquare c s, qexp2 ν₁ ν₂ p.1 p.2 := by
      rw [quadOscIntegral_eq_setIntegral Ω (by norm_num),
        setIntegral_comp_linear2 c (-s) (σ * s) (σ * c) hdet_T,
        show (fun p : ℝ × ℝ ↦ (c * p.1 + -s * p.2, σ * s * p.1 + σ * c * p.2)) ⁻¹'
            (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) =
            rotSquare c s by
          ext ⟨x, y⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, rotSquare, Set.mem_ofPred_eq]
          rw [show c * x + -s * y = c * x - s * y by ring,
            show σ * s * x + σ * c * y = σ * (s * x + c * y) by ring, ← abs_le, ← abs_le,
            abs_mul, hσ_abs, one_mul]]
      exact setIntegral_congr_fun (isClosed_rotSquare c s).measurableSet fun p _ ↦ by
        rw [show c * p.1 + -s * p.2 = c * p.1 - s * p.2 by ring,
          show σ * s * p.1 + σ * c * p.2 = σ * (s * p.1 + c * p.2) by ring, hdiag p.1 p.2]
    have hden_eq : |ν₁| * Real.sqrt |ν₂| = Real.sqrt |ν₁ * ν₂| * Real.sqrt |ν₁| := by
      rw [abs_mul, Real.sqrt_mul (abs_nonneg ν₁)]
      linear_combination -Real.sqrt |ν₂| * Real.mul_self_sqrt (abs_nonneg ν₁)
    have hsqrt_pi : Real.sqrt Real.pi ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    have hsqrt_two : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [hquad_eq]
    by_cases hcs0 : c = 0 ∨ s = 0
    · rw [show rotSquare c s = Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) by
        ext ⟨x, y⟩; simp only [rotSquare, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, ← abs_le]
        rcases hcs0 with rfl | rfl
        · simp [show s = 1 by nlinarith, and_comm]
        · simp [show c = 1 by nlinarith]]
      refine (norm_prod_fresnel_sub_le hν₁_ne hν₂_ne hle (by norm_num : (0 : ℝ) < 1 / 2)).trans ?_
      rw [mul_assoc, hden_eq]
      exact (show _ = (2 * (2 * Real.sqrt Real.pi + 8)) /
          (Real.sqrt |ν₁ * ν₂| * Real.sqrt |ν₁|) by ring).trans_le
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
    · push Not at hcs0
      refine (norm_integral_rotSquare_sub_le (lt_of_le_of_ne hc (Ne.symm hcs0.1))
        (lt_of_le_of_ne hs (Ne.symm hcs0.2)) hcs hν₁ hle).trans ?_
      rw [hden_eq]
      exact div_le_div_of_nonneg_right
        (by nlinarith [hsqrt_pi, hsqrt_two, Real.sqrt_nonneg Real.pi, Real.sqrt_nonneg 2])
        (by positivity)
  rw [hdet]
  rcases le_total |μ₁| |μ₂| with hle | hle
  · rw [min_eq_left hle] at hmin ⊢; exact hmain μ₁ μ₂ htr hdet hmin hle
  · rw [min_eq_right hle] at hmin ⊢
    simpa [add_comm, mul_comm] using hmain μ₂ μ₁ (by linarith) (by linarith) hmin hle

private lemma quadOscIntegral_eq_scale (Ω : Matrix (Fin 2) (Fin 2) ℝ) {R : ℝ} (hR : 0 < R) :
    quadOscIntegral Ω R =
      (((2 * R) ^ 2 : ℝ) : ℂ) * quadOscIntegral (((2 * R) ^ 2) • Ω) (1 / 2) := by
  set a : ℝ := 2 * R; have ha_ne : a ≠ 0 := (by positivity : 0 < a).ne'
  rw [quadOscIntegral_def, quadOscIntegral_def]
  have h1d : ∀ f : ℝ → ℂ, ∫ x in (-R)..R, f x =
      (a : ℂ) * ∫ t in (-(1 / 2 : ℝ))..(1 / 2), f (a * t) := fun f ↦ by
    have h := intervalIntegral.integral_comp_mul_left f (a := -(1 / 2 : ℝ)) (b := 1 / 2) ha_ne
    rw [show a * (-(1 / 2 : ℝ)) = -R by dsimp only [a]; ring,
      show a * (1 / 2 : ℝ) = R by dsimp only [a]; ring, Complex.real_smul] at h
    rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha_ne, Complex.ofReal_one, one_mul]
  rw [h1d]
  have hinner : ∀ u : ℝ,
      (∫ v in (-R)..R, Complex.exp (Complex.I * ((![a * u, v] ⬝ᵥ Ω *ᵥ ![a * u, v] : ℝ) : ℂ))) =
        (a : ℂ) * ∫ v in (-(1 / 2 : ℝ))..(1 / 2),
          Complex.exp (Complex.I * ((![u, v] ⬝ᵥ (a ^ 2 • Ω) *ᵥ ![u, v] : ℝ) : ℂ)) := fun u ↦ by
    rw [h1d]; congr 1; refine intervalIntegral.integral_congr fun v _ ↦ ?_; congr 3
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]; rw [← mul_assoc]; congr 1; push_cast; ring

/-- Full-plane improper quadratic Gaussian-Fresnel integral over centered squares `[-R, R]^2`
as `R → +∞` (Lemma S1(iii), Equation `eq:planeval`). -/
theorem tendsto_quadOscIntegral_atTop {Ω : Matrix (Fin 2) (Fin 2) ℝ} {μ₁ μ₂ : ℝ}
    (hΩ : Ω.IsSymm) (htr : Ω.trace = μ₁ + μ₂) (hdet : Ω.det = μ₁ * μ₂)
    (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) :
    Tendsto (fun R : ℝ ↦ quadOscIntegral Ω R) atTop
      (𝓝 (((Real.pi / Real.sqrt |Ω.det| : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 4 * ((if 0 < μ₁ then 1 else -1) +
          (if 0 < μ₂ then 1 else -1)) : ℝ) : ℂ)))) := by
  obtain ⟨C, _, hC⟩ := exists_const_norm_quadOscIntegral_unit_sub_le
  set m : ℝ := min |μ₁| |μ₂|; have hm_pos : 0 < m := lt_min (abs_pos.mpr hμ₁) (abs_pos.mpr hμ₂)
  have hdet_pos : 0 < |Ω.det| := by
    rw [hdet, abs_mul]; exact mul_pos (abs_pos.mpr hμ₁) (abs_pos.mpr hμ₂)
  let K : ℝ := C / (2 * Real.sqrt |Ω.det| * Real.sqrt m)
  rw [hdet, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (K / ·) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (max 1 (1 / (2 * Real.sqrt m)))] with R hR
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  set a : ℝ := 2 * R; have ha_pos : 0 < a := by positivity
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  have ha_min : 1 ≤ min |a ^ 2 * μ₁| |a ^ 2 * μ₂| := by
    rw [abs_mul, abs_mul, abs_of_pos ha2_pos, ← mul_min_of_nonneg _ _ ha2_pos.le]
    have h1 : 1 ≤ a * Real.sqrt m := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt m)).mp
        ((le_max_right _ _).trans hR)
      dsimp only [a]; linarith
    nlinarith [Real.sq_sqrt hm_pos.le]
  have hbd := hC (a ^ 2 • Ω) (a ^ 2 * μ₁) (a ^ 2 * μ₂)
    (by ext i j; simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
        exact congrArg (a ^ 2 * ·) (congr_fun (congr_fun hΩ i) j))
    (by simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
          at htr ⊢; linear_combination a ^ 2 * htr)
    (by rw [Matrix.det_smul, Fintype.card_fin, hdet]; ring) ha_min
  simp only [mul_pos_iff_of_pos_left ha2_pos] at hbd
  rw [show Real.sqrt |(a ^ 2 • Ω).det| = a ^ 2 * Real.sqrt |Ω.det| by
      rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos ha2_pos 2),
        Real.sqrt_mul (pow_nonneg ha2_pos.le 2), Real.sqrt_sq ha2_pos.le],
    show Real.sqrt (min |a ^ 2 * μ₁| |a ^ 2 * μ₂|) = a * Real.sqrt m by
      rw [abs_mul, abs_mul, abs_of_pos ha2_pos, ← mul_min_of_nonneg _ _ ha2_pos.le,
        Real.sqrt_mul ha2_pos.le, Real.sqrt_sq ha_pos.le]] at hbd
  have hL_scale : fresnelLim2 μ₁ μ₂ = ((a ^ 2 : ℝ) : ℂ) *
      (((Real.pi / (a ^ 2 * Real.sqrt |Ω.det|) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 4 * ((if 0 < μ₁ then 1 else -1) +
          (if 0 < μ₂ then 1 else -1)) : ℝ) : ℂ))) := by
    dsimp only [fresnelLim2]; rw [← hdet, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; field_simp [ha2_pos.ne']
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  change ‖quadOscIntegral Ω R - fresnelLim2 μ₁ μ₂‖ ≤ K / R
  rw [quadOscIntegral_eq_scale Ω hR_pos, hL_scale, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha2_pos]
  exact (mul_le_mul_of_nonneg_left hbd ha2_pos.le).trans_eq (by
    dsimp only [K, a]
    field_simp [hR_pos.ne', (Real.sqrt_pos.mpr hdet_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne'])

/-! ### Part 4: Confocal Decay Law (Lemma 1(i), `lem:delta`) -/

private lemma abs_det_pos_of_min_eig_ge_one {Ω : Matrix (Fin 2) (Fin 2) ℝ} {μ₁ μ₂ : ℝ}
    (hdet : Ω.det = μ₁ * μ₂) (hm1 : 1 ≤ min |μ₁| |μ₂|) : 0 < |Ω.det| := by
  rw [hdet, abs_mul]
  exact mul_pos (lt_of_lt_of_le zero_lt_one (hm1.trans (min_le_left _ _)))
    (lt_of_lt_of_le zero_lt_one (hm1.trans (min_le_right _ _)))

/-- Limiting constant `π²` for the scaled symmetric oscillatory gain `|det Ω| * quadOscGain Ω`
as `min |μ₁| |μ₂| → ∞` (Lemma 1(i), `lem:delta`). -/
theorem exists_threshold_abs_det_mul_quadOscGain_sub_pi_sq_lt :
    ∀ ε > (0 : ℝ), ∃ M ≥ (1 : ℝ),
      ∀ (Ω : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : ℝ),
        Ω.IsSymm → Ω.trace = μ₁ + μ₂ → Ω.det = μ₁ * μ₂ → M ≤ min |μ₁| |μ₂| →
        |(|Ω.det| * quadOscGain Ω - Real.pi ^ 2)| < ε := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_norm_quadOscIntegral_unit_sub_le
  intro ε hε
  refine ⟨max 1 ((C * (2 * Real.pi + C) / ε + 1) ^ 2), le_max_left _ _,
    fun Ω μ₁ μ₂ hΩ htr hdet hM ↦ ?_⟩
  have hm1 : 1 ≤ min |μ₁| |μ₂| := (le_max_left _ _).trans hM
  have hsq_pos : 0 < Real.sqrt |Ω.det| := Real.sqrt_pos.mpr (abs_det_pos_of_min_eig_ge_one hdet hm1)
  set I : ℂ := quadOscIntegral Ω (1 / 2)
  have hL_norm : ‖fresnelLim2 μ₁ μ₂‖ = Real.pi / Real.sqrt |Ω.det| := by
    dsimp only [fresnelLim2]; rw [← hdet, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hdiff_norm : |‖I‖ - Real.pi / Real.sqrt (|Ω.det|)| ≤
      C / (Real.sqrt |Ω.det| * Real.sqrt (min |μ₁| |μ₂|)) :=
    hL_norm ▸ (abs_norm_sub_norm_le I (fresnelLim2 μ₁ μ₂)).trans
      (by dsimp only [I, fresnelLim2]; rw [← hdet]; exact hC Ω μ₁ μ₂ hΩ htr hdet hm1)
  set x : ℝ := Real.sqrt |Ω.det| * ‖I‖
  have hx_sub : |x - Real.pi| ≤ C / Real.sqrt (min |μ₁| |μ₂|) := by
    rw [show |x - Real.pi| = Real.sqrt |Ω.det| * |‖I‖ - Real.pi / Real.sqrt (|Ω.det|)| by
      nth_rw 1 [← abs_of_pos hsq_pos]; rw [← abs_mul, mul_sub]; congr 1; dsimp only [x]
      field_simp [hsq_pos.ne']]
    exact (mul_le_mul_of_nonneg_left hdiff_norm hsq_pos.le).trans_eq (by field_simp [hsq_pos.ne'])
  have hsqrt_m_ge1 : 1 ≤ Real.sqrt (min |μ₁| |μ₂|) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hm1
  have hx_add : |x + Real.pi| ≤ 2 * Real.pi + C := by
    rw [abs_of_nonneg (by positivity)]
    linarith [(le_abs_self _).trans (hx_sub.trans (div_le_self hC_pos.le hsqrt_m_ge1))]
  have hlt : C * (2 * Real.pi + C) / Real.sqrt (min |μ₁| |μ₂|) < ε := by
    have hsq := Real.sqrt_le_sqrt ((le_max_right _ _).trans hM)
    rw [Real.sqrt_sq (by positivity)] at hsq
    rw [div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hsqrt_m_ge1)]
    linarith [(div_lt_iff₀ hε).mp (show C * (2 * Real.pi + C) / ε <
      Real.sqrt (min |μ₁| |μ₂|) by linarith)]
  rw [show |Ω.det| * quadOscGain Ω = x ^ 2 by
      dsimp only [x, I]; rw [quadOscGain_def, mul_pow, Real.sq_sqrt (abs_nonneg _)],
    show x ^ 2 - Real.pi ^ 2 = (x - Real.pi) * (x + Real.pi) by ring, abs_mul]
  exact ((mul_le_mul hx_sub hx_add (abs_nonneg _) (by positivity)).trans_eq (by ring)).trans_lt hlt

/-- Two-sided `Θ(|det Ω|⁻¹)` decay and logarithmic scaling for `quadOscGain Ω` in the
large-eigenvalue regime `min |μ₁| |μ₂| ≥ M₀` (Lemma 1(i), `lem:delta`, Equation `eq:deltalaw`). -/
theorem exists_bounds_quadOscGain_of_min_eig_ge :
    ∃ M₀ ≥ (1 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ Clog > (0 : ℝ),
      ∀ (Ω : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : ℝ),
        Ω.IsSymm → Ω.trace = μ₁ + μ₂ → Ω.det = μ₁ * μ₂ → M₀ ≤ min |μ₁| |μ₂| →
        c₁ / |Ω.det| ≤ quadOscGain Ω ∧ quadOscGain Ω ≤ c₂ / |Ω.det| ∧
          |Real.log (quadOscGain Ω) + Real.log (|Ω.det|)| ≤ Clog := by
  obtain ⟨M₀, hM₀, hbound⟩ :=
    exists_threshold_abs_det_mul_quadOscGain_sub_pi_sq_lt (Real.pi ^ 2 / 2) (by positivity)
  have hpi2_gt : (1 : ℝ) < Real.pi ^ 2 / 2 := by nlinarith [Real.pi_gt_three]
  refine ⟨M₀, hM₀, Real.pi ^ 2 / 2, by positivity, 3 * Real.pi ^ 2 / 2, by positivity,
    Real.log (3 * Real.pi ^ 2 / 2), Real.log_pos (by linarith), fun Ω μ₁ μ₂ hΩ htr hdet hM ↦ ?_⟩
  have hdet_pos := abs_det_pos_of_min_eig_ge_one hdet (hM₀.trans hM)
  have hlt := abs_lt.mp (hbound Ω μ₁ μ₂ hΩ htr hdet hM)
  have hG_lo : Real.pi ^ 2 / 2 / |Ω.det| ≤ quadOscGain Ω :=
    (div_le_iff₀ hdet_pos).mpr (by linarith [hlt.1])
  have hG_pos : 0 < quadOscGain Ω := lt_of_lt_of_le (by positivity) hG_lo
  refine ⟨hG_lo, (le_div_iff₀ hdet_pos).mpr (by linarith [hlt.2]), ?_⟩
  rw [show Real.log (quadOscGain Ω) + Real.log |Ω.det| = Real.log (|Ω.det| * quadOscGain Ω) by
      rw [mul_comm, Real.log_mul hG_pos.ne' hdet_pos.ne'],
    abs_of_nonneg (Real.log_nonneg (by linarith [hlt.1]))]
  exact (Real.log_le_log_iff (mul_pos hdet_pos hG_pos) (by positivity)).mpr (by linarith [hlt.2])

/-- Limiting constant `π²` for `|omegaDet NF A B| * continuousGain NF A B 0 0` as
`min |μ₁| |μ₂| → ∞` (Lemma 1(i), `lem:delta`, specialized to `continuousGain`). -/
theorem exists_threshold_abs_omegaDet_mul_continuousGain_sub_pi_sq_lt :
    ∀ ε > (0 : ℝ), ∃ M ≥ (1 : ℝ),
      ∀ (NF A B μ₁ μ₂ : ℝ),
        A + B = μ₁ + μ₂ → omegaDet NF A B = μ₁ * μ₂ → M ≤ min |μ₁| |μ₂| →
        |(|omegaDet NF A B| * continuousGain NF A B 0 0 - Real.pi ^ 2)| < ε := by
  intro ε hε
  obtain ⟨M, hM, hbound⟩ := exists_threshold_abs_det_mul_quadOscGain_sub_pi_sq_lt ε hε
  refine ⟨M, hM, fun NF A B μ₁ μ₂ htr hdet hmin ↦ ?_⟩
  simpa only [det_omegaMatrix_eq, quadOscGain_omegaMatrix] using
    hbound (omegaMatrix NF A B) μ₁ μ₂ (isSymm_omegaMatrix NF A B)
      (by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr)
      (by rw [det_omegaMatrix_eq, hdet]) hmin

/-- Two-sided `Θ(|Δ|⁻¹)` decay and logarithmic scaling for `continuousGain NF A B 0 0` in the
large-eigenvalue regime `min |μ₁| |μ₂| ≥ M₀` (Lemma 1(i), `lem:delta`, Equation `eq:deltalaw`). -/
theorem exists_bounds_continuousGain_of_min_eig_ge :
    ∃ M₀ ≥ (1 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ Clog > (0 : ℝ),
      ∀ (NF A B μ₁ μ₂ : ℝ),
        A + B = μ₁ + μ₂ → omegaDet NF A B = μ₁ * μ₂ → M₀ ≤ min |μ₁| |μ₂| →
        c₁ / |omegaDet NF A B| ≤ continuousGain NF A B 0 0 ∧
          continuousGain NF A B 0 0 ≤ c₂ / |omegaDet NF A B| ∧
          |Real.log (continuousGain NF A B 0 0) + Real.log (|omegaDet NF A B|)| ≤ Clog := by
  obtain ⟨M₀, hM₀, c₁, hc₁, c₂, hc₂, Clog, hClog, hbound⟩ := exists_bounds_quadOscGain_of_min_eig_ge
  refine ⟨M₀, hM₀, c₁, hc₁, c₂, hc₂, Clog, hClog, fun NF A B μ₁ μ₂ htr hdet hmin ↦ ?_⟩
  simpa only [det_omegaMatrix_eq, quadOscGain_omegaMatrix] using
    hbound (omegaMatrix NF A B) μ₁ μ₂ (isSymm_omegaMatrix NF A B)
      (by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr)
      (by rw [det_omegaMatrix_eq, hdet]) hmin

end Papers.arxiv_2606_28454

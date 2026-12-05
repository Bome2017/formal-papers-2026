module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coppini, Barbara Prinari, "Novel
   periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik
   systems on a nonzero background", arXiv:2606.05123 (v1), https://arxiv.org/abs/2606.05123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2606_05123.Defs

/-!
# Inverse Scattering Transform and Hirota Dark Solitons on Small Background

This module formalizes the inverse scattering transform (IST) spectral parameterization and single
discrete dark soliton on a small background `0 < ρ < 1`, the Hirota bilinear construction of
rational and hyperbolic-tangent dark solitons for `|δ| < 1`, the parameter correspondence between
IST and Hirota variables, concrete parameter verification, and associated statement discrepancies
for `arXiv:2606.05123v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.istR`, `istXi`, `istBranchPointPos`, `istXiReal`, `istLambda`,
  `istMu`, `istNormingC`: IST spectral radius, Joukowsky variable, unit-circle branch points,
  eigenvalue root in `(0, 1)`, dispersion relation, and norming-constant evolution.
* `Papers.arxiv_2606_05123.istZetaOuter`, `istZetaBar`, `istZetaBarOfPsi`, `istPhi`,
  `istDarkDenom`, `istDarkSoliton`: uniformization map, unit-disk conjugate-inverse point, angular
  identities, positive soliton denominator, and IST dark soliton solving `IsStandardAL 1`.
* `Papers.arxiv_2606_05123.hirotaExpF1`, `hirotaExpG1`, `hirotaDelta`, `darkTheta`,
  `darkSigmaPos`, `darkSigmaNeg`, `darkAlphaPos`, `darkAlphaNeg`, `hirotaDarkSolitonRatPos`,
  `hirotaDarkSolitonRatNeg`, `hirotaDarkSolitonTanhPos`, `hirotaDarkSolitonTanhNeg`: exponential
  ansatz, series termination, and rational/`tanh` dark solitons solving `IsDefocusingAL`.

## Source correspondence

* `paper.tex:297-347`: `istR`,
  `istXi`, `istBranchPointPos`, `norm_istBranchPointPos`, `istXi_sq_sub_one_branchPoints`,
  `abs_tan_lt_iff_istR_lt_abs_re`, `istLambda`, `istLambda_pos_and_lt_one`, `istMu_eq_imag`,
  `norm_istNormingC`, `norm_istNormingC_arc`.
* `paper.tex:348-409`:
  `ist_uniformization_identities`, `istZetaOuter`, `istZetaBar`, `norm_istZetaBar`,
  `norm_istR_mul_istZetaBar_sub_one`, `istZetaBarOfPsi`, `norm_istZetaBarOfPsi_lt_one`,
  `tan_istPhi`, `istDarkDenom_pos`, `istDarkSoliton`, `isStandardAL_istDarkSoliton`.
* `paper.tex:496-565`: `hirotaExpF1`, `hirotaExpG1`, `hirotaDelta`, `darkTheta`,
  `darkAlpha_darkSigma_eq_delta`, `scalarLinearL1_darkPos`, `scalarSecondForcing1_hirotaExp`,
  `isDefocusingAL_hirotaDarkSolitonRatPos`, `hirotaDarkSolitonRatPos_eq_tanhPos`,
  `isDefocusingAL_hirotaDarkSolitonTanhPos`, `fig1_darkSoliton_params`,
  `ist_hirota_correspondence`, `cosh_half_lt_inv_sqrt_iff_abs_sinh`, `istR_mul_cosh_bounds`.

## Formalization Notes

* `paper.tex:354`: printing `d = |C̄₁(t)| (|ζ̄₁| - |ζ̄₁|⁻¹)` gives `d < 0` since `|ζ̄₁| = λ < 1`,
  causing `1 + |ζ̄₁| d λ^{2n}` to vanish in finite time whenever `Im(z₁) ≠ 0`, whereas the
  regular branch uses `λ⁻¹ - λ > 0` (`istRegWeight`, `istDarkDenomPrinted_eq_zero_of_im_ne_zero`).
* `paper.tex:385-392`: using `λ(\bar{z}_1) < 1` rather than `λ(\bar{z}_1)⁻¹ > 1` in `ζ₁ = λ / z`
  gives `‖1 / ζ₁*‖ > 1` instead of `‖ζ̄₁‖ < 1` (`one_lt_norm_inv_conj_istZetaPrinted`).
* `paper.tex:541`: the shift parameter relating the rational and `tanh` solitons is `ξ₀ = -log ε`
  rather than `-(1/2) log ε` (`norm_hirotaDarkSolitonRatPos_ne_printedShift`).
* `paper.tex:563`: `cos α₁ = √(1 - ρ²) cosh(k / 2)` satisfies `cos α₁ > √(1 - ρ²)` rather than
  `cos α₁ > √(1 + ρ²)` (`not_cos_gt_sqrt_one_add_sq`).
-/

public section

namespace Papers.arxiv_2606_05123

open Complex

-- Euler expansion and unit modulus of `exp (I * x)` for real `x`.
private lemma cexp_I_mul_ofReal (x : ℝ) :
    Complex.exp (I * (x : ℂ)) = (Real.cos x : ℂ) + I * (Real.sin x : ℂ) := by
  rw [mul_comm I (x : ℂ), Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]; ring

private lemma norm_cexp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (I * (x : ℂ))‖ = 1 := by
  rw [mul_comm I (x : ℂ), Complex.norm_exp_ofReal_mul_I]

private lemma unit_circle_inv_and_sq {z : ℂ} (hz : ‖z‖ = 1) :
    z⁻¹ = starRingEnd ℂ z ∧ z.re ^ 2 + z.im ^ 2 = 1 := by
  have hns := Complex.normSq_eq_norm_sq z; rw [hz, one_pow] at hns
  have hmul : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj, hns, Complex.ofReal_one]
  rw [Complex.normSq_apply] at hns; exact ⟨inv_eq_of_mul_eq_one_right hmul, by nlinarith⟩

/-! ### Section 1: IST spectral variables, uniformization, and single dark soliton -/

/-- Spectral radius parameter `r = √(1 - ρ²)` for the small-background regime `0 < ρ < 1`. -/
noncomputable def istR (ρ : ℝ) : ℝ := √(1 - ρ ^ 2)

@[simp] theorem istR_apply (ρ : ℝ) : istR ρ = √(1 - ρ ^ 2) := by rfl

/-- On `0 < ρ < 1`, `0 < istR ρ < 1` and `istR ρ ^ 2 = 1 - ρ ^ 2`. -/
theorem istR_bounds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < istR ρ ∧ istR ρ < 1 ∧ istR ρ ^ 2 = 1 - ρ ^ 2 := by
  have hsub : 0 < 1 - ρ ^ 2 := by nlinarith
  exact ⟨Real.sqrt_pos.mpr hsub, Real.sqrt_one ▸ Real.sqrt_lt_sqrt hsub.le (by nlinarith),
    Real.sq_sqrt hsub.le⟩

/-- Joukowsky spectral variable `ξ(z) = (z + z⁻¹) / (2 r)`. -/
noncomputable def istXi (ρ : ℝ) (z : ℂ) : ℂ := (z + z⁻¹) / (2 * (istR ρ : ℂ))

@[simp] theorem istXi_apply (ρ : ℝ) (z : ℂ) :
    istXi ρ z = (z + z⁻¹) / (2 * (istR ρ : ℂ)) := by rfl

/-- Principal unit-circle branch point `z_o = r + i ρ` of `λ(z)`. -/
noncomputable def istBranchPointPos (ρ : ℝ) : ℂ := (istR ρ : ℂ) + I * (ρ : ℂ)

@[simp] theorem istBranchPointPos_apply (ρ : ℝ) :
    istBranchPointPos ρ = (istR ρ : ℂ) + I * (ρ : ℂ) := by rfl

/-- All four branch points `±(istR ρ ± i ρ)` lie on the unit circle when `0 < ρ < 1`. -/
theorem norm_istBranchPointPos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ‖istBranchPointPos ρ‖ = 1 ∧ ‖starRingEnd ℂ (istBranchPointPos ρ)‖ = 1 ∧
      ‖-istBranchPointPos ρ‖ = 1 ∧ ‖-starRingEnd ℂ (istBranchPointPos ρ)‖ = 1 := by
  have hr2 := (istR_bounds hρ0 hρ1).2.2
  have hns : Complex.normSq (istBranchPointPos ρ) = 1 := by
    simp only [istBranchPointPos_apply, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re, I_im]; nlinarith
  have hn : ‖istBranchPointPos ρ‖ = 1 := by rw [Complex.norm_def, hns, Real.sqrt_one]
  exact ⟨hn, by rw [RCLike.norm_conj, hn], by rw [norm_neg, hn],
    by rw [norm_neg, RCLike.norm_conj, hn]⟩

/-- The four branch points `±(istR ρ ± i ρ)` map to `±1` under `istXi ρ`, solving
`istXi ρ z ^ 2 - 1 = 0`. -/
theorem istXi_sq_sub_one_branchPoints {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    istXi ρ (istBranchPointPos ρ) = 1 ∧ istXi ρ (starRingEnd ℂ (istBranchPointPos ρ)) = 1 ∧
      istXi ρ (-istBranchPointPos ρ) = -1 ∧ istXi ρ (-starRingEnd ℂ (istBranchPointPos ρ)) = -1 ∧
      (∀ z ∈ ({istBranchPointPos ρ, starRingEnd ℂ (istBranchPointPos ρ),
          -istBranchPointPos ρ, -starRingEnd ℂ (istBranchPointPos ρ)} : Set ℂ),
        istXi ρ z ^ 2 - 1 = 0) := by
  have hrC : (istR ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (istR_bounds hρ0 hρ1).1.ne'
  rcases norm_istBranchPointPos hρ0 hρ1 with ⟨hn1, hn2, _, _⟩
  have h1 : istXi ρ (istBranchPointPos ρ) = 1 := by
    rw [istXi_apply, (unit_circle_inv_and_sq hn1).1, istBranchPointPos_apply]
    simp only [map_add, conj_ofReal, map_mul, conj_I]; field_simp [hrC]; ring
  have h2 : istXi ρ (starRingEnd ℂ (istBranchPointPos ρ)) = 1 := by
    rw [istXi_apply, (unit_circle_inv_and_sq hn2).1, RingHomCompTriple.comp_apply,
      RingHom.id_apply, istBranchPointPos_apply]
    simp only [map_add, conj_ofReal, map_mul, conj_I]; field_simp [hrC]; ring
  have h3 : istXi ρ (-istBranchPointPos ρ) = -1 := by
    rw [istXi_apply, inv_neg, ← neg_add, neg_div, ← istXi_apply, h1]
  have h4 : istXi ρ (-starRingEnd ℂ (istBranchPointPos ρ)) = -1 := by
    rw [istXi_apply, inv_neg, ← neg_add, neg_div, ← istXi_apply, h2]
  refine ⟨h1, h2, h3, h4, ?_⟩
  rintro z (rfl | rfl | rfl | rfl) <;> [rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> norm_num

/-- Real Joukowsky coordinate `ξ = Re(z) / r` for unit-modulus discrete eigenvalues. -/
noncomputable def istXiReal (ρ : ℝ) (z : ℂ) : ℝ := z.re / istR ρ

@[simp] theorem istXiReal_apply (ρ : ℝ) (z : ℂ) : istXiReal ρ z = z.re / istR ρ := by rfl

/-- On `‖z‖ = 1`, `istXi ρ z` is real and equals `istXiReal ρ z`. -/
theorem istXi_eq_ofReal_istXiReal (ρ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    istXi ρ z = (istXiReal ρ z : ℂ) := by
  by_cases hr : istR ρ = 0
  · rw [istXi_apply, istXiReal_apply, hr]; simp
  · rw [istXi_apply, (unit_circle_inv_and_sq hz).1, Complex.add_conj, istXiReal_apply]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr]

/-- For `z = exp(i α)` with `cos α ≠ 0` and `0 < ρ < 1`, `|tan α| < ρ / istR ρ` is equivalent to
`|(exp(i α)).re| > istR ρ`. -/
theorem abs_tan_lt_iff_istR_lt_abs_re {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcos : Real.cos α ≠ 0) :
    |Real.tan α| < ρ / istR ρ ↔ istR ρ < |(Complex.exp (I * (α : ℂ))).re| := by
  rcases istR_bounds hρ0 hρ1 with ⟨hr0, _, hr2⟩
  have hre : (Complex.exp (I * (α : ℂ))).re = Real.cos α := by
    rw [cexp_I_mul_ofReal]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hc2 : 0 < Real.cos α ^ 2 := sq_pos_of_ne_zero hcos
  have hr2_pos : 0 < istR ρ ^ 2 := sq_pos_of_pos hr0
  have htan : 1 + Real.tan α ^ 2 = 1 / Real.cos α ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos]; linarith [Real.sin_sq_add_cos_sq α]
  have hrhs : 1 + ρ ^ 2 / istR ρ ^ 2 = 1 / istR ρ ^ 2 := by field_simp [hr0.ne']; linarith
  rw [hre, show |Real.tan α| < ρ / istR ρ ↔ Real.tan α ^ 2 < (ρ / istR ρ) ^ 2 by
      conv_lhs => rw [← abs_of_pos (div_pos hρ0 hr0), ← sq_lt_sq],
    show istR ρ < |Real.cos α| ↔ istR ρ ^ 2 < Real.cos α ^ 2 by
      conv_lhs => rw [← abs_of_pos hr0, ← sq_lt_sq], div_pow]
  exact ⟨fun h ↦ (one_div_lt_one_div hc2 hr2_pos).mp (by linarith),
    fun h ↦ by linarith [(one_div_lt_one_div hc2 hr2_pos).mpr h]⟩

/-- Inner-sheet spectral root `λ(z) = (Re(z) - √(Re(z)² - r²)) / r`. -/
noncomputable def istLambda (ρ : ℝ) (z : ℂ) : ℝ := (z.re - √(z.re ^ 2 - istR ρ ^ 2)) / istR ρ

@[simp] theorem istLambda_apply (ρ : ℝ) (z : ℂ) :
    istLambda ρ z = (z.re - √(z.re ^ 2 - istR ρ ^ 2)) / istR ρ := by rfl

private lemma istLambda_mul_conj_root {ρ : ℝ} {z : ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hre : istR ρ ^ 2 ≤ z.re ^ 2) :
    istLambda ρ z * ((z.re + √(z.re ^ 2 - istR ρ ^ 2)) / istR ρ) = 1 := by
  have hr0 := (istR_bounds hρ0 hρ1).1
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hre)
  rw [istLambda_apply]; field_simp [hr0.ne']; nlinarith

/-- On the right discrete-eigenvalue arc `z.re > istR ρ` (`0 < ρ < 1`), `istXiReal ρ z > 1`,
`0 < istLambda ρ z < 1`, `(istLambda ρ z)⁻¹ = (z.re + √(z.re² - r²)) / r`, and `istLambda`
satisfies the Joukowsky sum and difference relations. -/
theorem istLambda_pos_and_lt_one {ρ : ℝ} {z : ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hz : ‖z‖ = 1) (hre : istR ρ < z.re) :
    1 < istXiReal ρ z ∧ 0 < istLambda ρ z ∧ istLambda ρ z < 1 ∧
      (istLambda ρ z)⁻¹ = (z.re + √(z.re ^ 2 - istR ρ ^ 2)) / istR ρ ∧
      ((istLambda ρ z : ℂ) + (istLambda ρ z : ℂ)⁻¹ = 2 * istXi ρ z) ∧
      istLambda ρ z - (istLambda ρ z)⁻¹ = -2 * √(istXiReal ρ z ^ 2 - 1) := by
  have hr0 := (istR_bounds hρ0 hρ1).1
  have hre_sq : istR ρ ^ 2 < z.re ^ 2 := by nlinarith
  have hsqrt_pos : 0 < √(z.re ^ 2 - istR ρ ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hmul1 := istLambda_mul_conj_root hρ0 hρ1 hre_sq.le
  have hinv := inv_eq_of_mul_eq_one_right hmul1
  have hpos_conj : 0 < (z.re + √(z.re ^ 2 - istR ρ ^ 2)) / istR ρ := by
    have : 0 < z.re := lt_trans hr0 hre; positivity
  have hlam_pos : 0 < istLambda ρ z := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hpos_conj.le]
  have hlam_lt : istLambda ρ z < 1 := by
    have hlt : istLambda ρ z < (istLambda ρ z)⁻¹ := by
      rw [hinv, istLambda_apply]; exact div_lt_div_of_pos_right (by linarith) hr0
    nlinarith [mul_lt_mul_of_pos_left hlt hlam_pos, mul_inv_cancel₀ hlam_pos.ne']
  refine ⟨(one_lt_div hr0).mpr hre, hlam_pos, hlam_lt, hinv, ?_, ?_⟩
  · rw [istXi_eq_ofReal_istXiReal ρ hz, ← Complex.ofReal_inv, hinv, istLambda_apply,
      istXiReal_apply]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']; ring
  · rw [hinv, istLambda_apply, istXiReal_apply,
      show (z.re / istR ρ) ^ 2 - 1 = (z.re ^ 2 - istR ρ ^ 2) / istR ρ ^ 2 by field_simp [hr0.ne'],
      Real.sqrt_div (by linarith), Real.sqrt_sq hr0.le]; ring

/-- IST dispersion relation `μ(z) = r (z - z⁻¹) (λ(z) - λ(z)⁻¹)`. -/
noncomputable def istMu (ρ : ℝ) (z : ℂ) : ℂ :=
  (istR ρ : ℂ) * (z - z⁻¹) * ((istLambda ρ z : ℂ) - (istLambda ρ z : ℂ)⁻¹)

@[simp] theorem istMu_apply (ρ : ℝ) (z : ℂ) :
    istMu ρ z = (istR ρ : ℂ) * (z - z⁻¹) * ((istLambda ρ z : ℂ) - (istLambda ρ z : ℂ)⁻¹) := by rfl

/-- Time-dependent norming constant `C̄(t) = c₀ exp(-2 i ρ² t - i μ(z) t)`. -/
noncomputable def istNormingC (c₀ : ℂ) (ρ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  c₀ * Complex.exp (-2 * I * (ρ : ℂ) ^ 2 * (t : ℂ) - I * istMu ρ z * (t : ℂ))

@[simp] theorem istNormingC_apply (c₀ : ℂ) (ρ : ℝ) (z : ℂ) (t : ℝ) :
    istNormingC c₀ ρ z t =
      c₀ * Complex.exp (-2 * I * (ρ : ℂ) ^ 2 * (t : ℂ) - I * istMu ρ z * (t : ℂ)) := by rfl

/-- On the discrete-eigenvalue arcs `‖z‖ = 1`, `|z.re| ≥ istR ρ` (`0 < ρ < 1`),
`istMu ρ z = -4 i Im(z) √(Re(z)² - r²)` is purely imaginary. -/
theorem istMu_eq_imag {ρ : ℝ} {z : ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hz : ‖z‖ = 1) (hre : istR ρ ≤ |z.re|) :
    istMu ρ z = -4 * I * (z.im : ℂ) * (√(z.re ^ 2 - istR ρ ^ 2) : ℂ) ∧
      (istMu ρ z).re = 0 ∧ (istMu ρ z).im = -4 * z.im * √(z.re ^ 2 - istR ρ ^ 2) := by
  have hr0 := (istR_bounds hρ0 hρ1).1
  have hinv := inv_eq_of_mul_eq_one_right
    (istLambda_mul_conj_root hρ0 hρ1 (sq_le_sq.mpr (by rwa [abs_of_pos hr0])))
  have hdiff : (istLambda ρ z : ℂ) - (istLambda ρ z : ℂ)⁻¹ =
      ((-2 * √(z.re ^ 2 - istR ρ ^ 2) / istR ρ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, hinv, istLambda_apply]; push_cast; ring
  have hzdiff : z - z⁻¹ = 2 * I * (z.im : ℂ) := by
    rw [(unit_circle_inv_and_sq hz).1, Complex.sub_conj]; push_cast; ring
  have hmu : istMu ρ z = -4 * I * (z.im : ℂ) * (√(z.re ^ 2 - istR ρ ^ 2) : ℂ) := by
    have hrC : (istR ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    rw [istMu_apply, hzdiff, hdiff]; push_cast; field_simp [hrC]; ring
  exact ⟨hmu, by rw [hmu]; simp, by rw [hmu]; simp⟩

/-- General modulus evolution `‖istNormingC c₀ ρ z t‖ = ‖c₀‖ exp(Im(μ(z)) t)`. -/
theorem norm_istNormingC (c₀ : ℂ) (ρ : ℝ) (z : ℂ) (t : ℝ) :
    ‖istNormingC c₀ ρ z t‖ = ‖c₀‖ * Real.exp ((istMu ρ z).im * t) := by
  rw [istNormingC_apply, norm_mul, Complex.norm_exp, ← Complex.ofReal_pow]; congr 2
  simp only [sub_re, mul_re, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, re_ofNat,
    im_ofNat]; ring

/-- Modulus evolution `‖istNormingC c₀ ρ z t‖ = ‖c₀‖ exp(-4 t Im(z) √(Re(z)² - r²))` on the
discrete-eigenvalue arcs `‖z‖ = 1`, `|z.re| ≥ istR ρ`. -/
theorem norm_istNormingC_arc (c₀ : ℂ) {ρ : ℝ} {z : ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hz : ‖z‖ = 1) (hre : istR ρ ≤ |z.re|) (t : ℝ) :
    ‖istNormingC c₀ ρ z t‖ = ‖c₀‖ * Real.exp (-4 * t * z.im * √(z.re ^ 2 - istR ρ ^ 2)) := by
  rw [norm_istNormingC, (istMu_eq_imag hρ0 hρ1 hz hre).2.2]; ring_nf

/-- Algebraic uniformization identities relating `ζ = λ / z`, `z²`, `λ²`, `z λ`, and the Joukowsky
relation `(λ + λ⁻¹) / 2 = (z + z⁻¹) / (2 r)`. -/
theorem ist_uniformization_identities {r z ζ lam : ℂ} (hr : r ≠ 0) (hz : z ≠ 0) (hζ : ζ ≠ 0)
    (hrζ : r * ζ - 1 ≠ 0) (hlam : lam = ζ * z)
    (hz2 : z ^ 2 = (ζ - r) / (ζ * (r * ζ - 1))) :
    lam ^ 2 = ζ * (ζ - r) / (r * ζ - 1) ∧ z * lam = (ζ - r) / (r * ζ - 1) ∧
      (lam + lam⁻¹) / 2 = (z + z⁻¹) / (2 * r) := by
  have hpoly : z ^ 2 * (ζ * (r * ζ - 1)) = ζ - r :=
    ((div_eq_iff (mul_ne_zero hζ hrζ)).mp hz2.symm).symm
  refine ⟨by rw [hlam, mul_pow, hz2]; field_simp [hζ, hrζ],
    by rw [hlam, show z * (ζ * z) = ζ * z ^ 2 by ring, hz2]; field_simp [hζ, hrζ], ?_⟩
  rw [hlam]; field_simp [hr, hz, hζ, mul_ne_zero hζ hz]; linear_combination hpoly

/-- Outer-sheet discrete eigenvalue `ζ₁ = ((Re(z) + √(Re(z)² - r²)) / r) / z`. -/
noncomputable def istZetaOuter (ρ : ℝ) (z : ℂ) : ℂ :=
  (((z.re + √(z.re ^ 2 - istR ρ ^ 2)) / istR ρ : ℝ) : ℂ) / z

@[simp] theorem istZetaOuter_apply (ρ : ℝ) (z : ℂ) :
    istZetaOuter ρ z = (((z.re + √(z.re ^ 2 - istR ρ ^ 2)) / istR ρ : ℝ) : ℂ) / z := by rfl

/-- Symmetric unit-disk uniformization point `ζ̄₁ = 1 / conj(ζ₁)` associated with `istZetaOuter`. -/
noncomputable def istZetaBar (ρ : ℝ) (z : ℂ) : ℂ := (starRingEnd ℂ (istZetaOuter ρ z))⁻¹

@[simp] theorem istZetaBar_apply (ρ : ℝ) (z : ℂ) :
    istZetaBar ρ z = (starRingEnd ℂ (istZetaOuter ρ z))⁻¹ := by rfl

/-- On `0 < ρ < 1`, `‖z‖ = 1`, `z.re > istR ρ`, `istZetaBar ρ z = istLambda ρ z * conj(z)`,
`‖istZetaBar ρ z‖ = istLambda ρ z < 1`, and `‖istZetaOuter ρ z‖ > 1`. -/
theorem norm_istZetaBar {ρ : ℝ} {z : ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hz : ‖z‖ = 1) (hre : istR ρ < z.re) :
    istZetaBar ρ z = (istLambda ρ z : ℂ) * starRingEnd ℂ z ∧
      ‖istZetaBar ρ z‖ = istLambda ρ z ∧ ‖istZetaBar ρ z‖ < 1 ∧ 1 < ‖istZetaOuter ρ z‖ := by
  rcases istLambda_pos_and_lt_one hρ0 hρ1 hz hre with ⟨_, hlam_pos, hlam_lt, hinv, _, _⟩
  have hzb : istZetaBar ρ z = (istLambda ρ z : ℂ) * starRingEnd ℂ z := by
    rw [istZetaBar_apply, istZetaOuter_apply, ← hinv, map_div₀, conj_ofReal, Complex.ofReal_inv]
    have hzc : starRingEnd ℂ z ≠ 0 := by
      rw [← norm_ne_zero_iff, RCLike.norm_conj, hz]; exact one_ne_zero
    field_simp [Complex.ofReal_ne_zero.mpr hlam_pos.ne', hzc]
  have hnorm : ‖istZetaBar ρ z‖ = istLambda ρ z := by
    rw [hzb, norm_mul, RCLike.norm_conj, hz, mul_one, Complex.norm_of_nonneg hlam_pos.le]
  have hout : ‖istZetaOuter ρ z‖ = (istLambda ρ z)⁻¹ := by
    rw [istZetaOuter_apply, ← hinv, norm_div, hz, div_one, Complex.ofReal_inv, norm_inv,
      Complex.norm_of_nonneg hlam_pos.le]
  exact ⟨hzb, hnorm, hnorm ▸ hlam_lt, hout ▸ (one_lt_inv₀ hlam_pos).mpr hlam_lt⟩

/-- On the right discrete-eigenvalue arc, `‖r ζ̄₁ - 1‖ = ρ`, `‖ζ₁ - r⁻¹‖ = ρ / r`, and
`istZetaBar ρ z - r = -λ(z) (√(Re(z)² - r²) + i Im(z))` has norm `λ(z) ρ`. -/
theorem norm_istR_mul_istZetaBar_sub_one {ρ : ℝ} {z : ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hz : ‖z‖ = 1) (hre : istR ρ < z.re) :
    ‖(istR ρ : ℂ) * istZetaBar ρ z - 1‖ = ρ ∧
      ‖istZetaOuter ρ z - (istR ρ : ℂ)⁻¹‖ = ρ / istR ρ ∧
      istZetaBar ρ z - (istR ρ : ℂ) =
        (istLambda ρ z : ℂ) * (-(√(z.re ^ 2 - istR ρ ^ 2) : ℂ) - I * (z.im : ℂ)) ∧
      ‖istZetaBar ρ z - (istR ρ : ℂ)‖ = istLambda ρ z * ρ := by
  rcases istR_bounds hρ0 hρ1 with ⟨hr0, _, hr2⟩
  rcases istLambda_pos_and_lt_one hρ0 hρ1 hz hre with ⟨_, hlam_pos, _, hinv, _, _⟩
  rcases norm_istZetaBar hρ0 hρ1 hz hre with ⟨hzb, hzb_norm, _, _⟩
  rcases unit_circle_inv_and_sq hz with ⟨hz_inv, hz_sq⟩
  set s := √(z.re ^ 2 - istR ρ ^ 2)
  have hs_sq : s ^ 2 = z.re ^ 2 - istR ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hrlam : istR ρ * istLambda ρ z = z.re - s := by
    rw [istLambda_apply]; dsimp only [s]; field_simp [hr0.ne']
  have hlam_sum : istLambda ρ z * (z.re + s) = istR ρ := by
    have hmul := mul_inv_cancel₀ hlam_pos.ne'
    rw [hinv] at hmul; field_simp [hr0.ne'] at hmul; linarith
  have hvec : (istR ρ : ℂ) * (istLambda ρ z : ℂ) - z = -(s : ℂ) - I * (z.im : ℂ) := by
    apply Complex.ext <;>
      simp only [sub_re, sub_im, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im]
      <;> linarith
  have hnorm_vec : ‖-(s : ℂ) - I * (z.im : ℂ)‖ = ρ := by
    have hns : Complex.normSq (-(s : ℂ) - I * (z.im : ℂ)) = ρ ^ 2 := by
      simp only [Complex.normSq_apply, sub_re, sub_im, neg_re, neg_im, mul_re, mul_im, ofReal_re,
        ofReal_im, I_re, I_im]; nlinarith
    rw [Complex.norm_def, hns, Real.sqrt_sq hρ0.le]
  have hshift : istZetaBar ρ z - (istR ρ : ℂ) =
      (istLambda ρ z : ℂ) * (-(s : ℂ) - I * (z.im : ℂ)) := by
    rw [hzb]; apply Complex.ext <;>
      simp only [sub_re, sub_im, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im,
        conj_re, conj_im] <;> linarith
  have hcirc : (istR ρ : ℂ) * istZetaBar ρ z - 1 =
      (-(s : ℂ) - I * (z.im : ℂ)) * starRingEnd ℂ z := by
    have hzz : z * starRingEnd ℂ z = 1 := by
      rw [← hz_inv, mul_inv_cancel₀ (by rw [← norm_ne_zero_iff, hz]; exact one_ne_zero)]
    rw [hzb, ← hvec]; linear_combination hzz
  have hshift_norm : ‖istZetaBar ρ z - (istR ρ : ℂ)‖ = istLambda ρ z * ρ := by
    rw [hshift, norm_mul, Complex.norm_of_nonneg hlam_pos.le, hnorm_vec]
  have hout_circ : ‖istZetaOuter ρ z - (istR ρ : ℂ)⁻¹‖ = ρ / istR ρ := by
    have hzb_ne : istZetaBar ρ z ≠ 0 := by rw [← norm_ne_zero_iff, hzb_norm]; exact hlam_pos.ne'
    have hrC : (istR ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hcj : starRingEnd ℂ (istZetaOuter ρ z - (istR ρ : ℂ)⁻¹) =
        -(istZetaBar ρ z - (istR ρ : ℂ)) / (istZetaBar ρ z * (istR ρ : ℂ)) := by
      rw [map_sub, map_inv₀, conj_ofReal, ← inv_inv (starRingEnd ℂ (istZetaOuter ρ z)),
        ← istZetaBar_apply]; field_simp [hzb_ne, hrC]; ring
    rw [← RCLike.norm_conj, hcj, norm_div, norm_neg, norm_mul, hshift_norm, hzb_norm,
      Complex.norm_of_nonneg hr0.le, mul_div_mul_left _ _ hlam_pos.ne']
  exact ⟨by rw [hcirc, norm_mul, RCLike.norm_conj, hz, mul_one, hnorm_vec], hout_circ, hshift,
    hshift_norm⟩

/-- Literal inner-sheet uniformization expression `ζ₁_printed = istLambda ρ z / z`. -/
noncomputable def istZetaPrinted (ρ : ℝ) (z : ℂ) : ℂ := (istLambda ρ z : ℂ) / z

/-- Counterexample on `0 < ρ < 1`, `‖z‖ = 1`, `z.re > istR ρ`: `istZetaPrinted` gives
`‖(conj ζ₁_printed)⁻¹‖ = (istLambda ρ z)⁻¹ > 1`, violating `‖ζ̄₁‖ < 1`. -/
theorem one_lt_norm_inv_conj_istZetaPrinted {ρ : ℝ} {z : ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hz : ‖z‖ = 1) (hre : istR ρ < z.re) :
    ‖(starRingEnd ℂ (istZetaPrinted ρ z))⁻¹‖ = (istLambda ρ z)⁻¹ ∧
      1 < ‖(starRingEnd ℂ (istZetaPrinted ρ z))⁻¹‖ := by
  rcases istLambda_pos_and_lt_one hρ0 hρ1 hz hre with ⟨_, hlam_pos, hlam_lt, _, _, _⟩
  have hnorm : ‖(starRingEnd ℂ (istZetaPrinted ρ z))⁻¹‖ = (istLambda ρ z)⁻¹ := by
    rw [norm_inv, RCLike.norm_conj, istZetaPrinted, norm_div, hz, div_one,
      Complex.norm_of_nonneg hlam_pos.le]
  exact ⟨hnorm, hnorm ▸ (one_lt_inv₀ hlam_pos).mpr hlam_lt⟩

/-- Angular parameterization `ζ̄(ψ) = (1 + ρ e^{i ψ}) / r` of the symmetric discrete spectrum. -/
noncomputable def istZetaBarOfPsi (ρ ψ : ℝ) : ℂ :=
  (1 + (ρ : ℂ) * Complex.exp (I * (ψ : ℂ))) / (istR ρ : ℂ)

@[simp] theorem istZetaBarOfPsi_apply (ρ ψ : ℝ) :
    istZetaBarOfPsi ρ ψ = (1 + (ρ : ℂ) * Complex.exp (I * (ψ : ℂ))) / (istR ρ : ℂ) := by rfl

/-- Phase angle `φ₁ = arg(ζ̄(ψ) - r)` associated with `istZetaBarOfPsi ρ ψ`. -/
noncomputable def istPhi (ρ ψ : ℝ) : ℝ := Complex.arg (istZetaBarOfPsi ρ ψ - (istR ρ : ℂ))

@[simp] theorem istPhi_apply (ρ ψ : ℝ) :
    istPhi ρ ψ = Complex.arg (istZetaBarOfPsi ρ ψ - (istR ρ : ℂ)) := by rfl

/-- On the admissible angular arc `|π - ψ| < arctan(istR ρ / ρ)` (`0 < ρ < 1`),
`ρ + cos ψ < 0` and `‖istZetaBarOfPsi ρ ψ‖ < 1`. -/
theorem norm_istZetaBarOfPsi_lt_one {ρ ψ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hψ : |Real.pi - ψ| < Real.arctan (istR ρ / ρ)) :
    ρ + Real.cos ψ < 0 ∧ ‖istZetaBarOfPsi ρ ψ‖ < 1 := by
  rcases istR_bounds hρ0 hρ1 with ⟨hr0, _, hr2⟩
  set a := Real.arctan (istR ρ / ρ)
  have ha_pos : 0 < a := Real.arctan_pos.mpr (div_pos hr0 hρ0)
  have ha_lt : a < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hcos_a : Real.cos a = ρ := by
    rw [Real.cos_arctan, show 1 + (istR ρ / ρ) ^ 2 = 1 / ρ ^ 2 by
        rw [div_pow]; field_simp [hρ0.ne']; linarith,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hρ0.le, one_div_one_div]
  have hcos_abs := Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨ha_pos.le, by linarith⟩ hψ
  rw [Real.cos_abs, hcos_a, Real.cos_pi_sub] at hcos_abs
  refine ⟨by linarith, ?_⟩
  rw [istZetaBarOfPsi_apply, norm_div, Complex.norm_of_nonneg hr0.le, div_lt_one hr0]
  have hns : Complex.normSq (1 + (ρ : ℂ) * Complex.exp (I * (ψ : ℂ))) < istR ρ ^ 2 := by
    rw [cexp_I_mul_ofReal]
    simp only [Complex.normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re,
      ofReal_im, I_re, I_im]; nlinarith [Real.sin_sq_add_cos_sq ψ]
  exact Real.sqrt_sq hr0.le ▸ Complex.norm_def _ ▸
    Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) hns

/-- Tangent relation `tan φ₁ = sin ψ₁ / (ρ + cos ψ₁)` for `istPhi ρ ψ`. -/
theorem tan_istPhi {ρ ψ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.tan (istPhi ρ ψ) = Real.sin ψ / (ρ + Real.cos ψ) ∧
      (istZetaBarOfPsi ρ ψ - (istR ρ : ℂ)).im / (istZetaBarOfPsi ρ ψ - (istR ρ : ℂ)).re =
        Real.sin ψ / (ρ + Real.cos ψ) := by
  rcases istR_bounds hρ0 hρ1 with ⟨hr0, _, hr2⟩
  have hdiff : istZetaBarOfPsi ρ ψ - (istR ρ : ℂ) =
      (((ρ / istR ρ) * (ρ + Real.cos ψ) : ℝ) : ℂ) +
        I * (((ρ / istR ρ) * Real.sin ψ : ℝ) : ℂ) := by
    have hrC : (istR ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have h1mr2 : (1 : ℂ) - (istR ρ : ℂ) ^ 2 = (ρ : ℂ) ^ 2 := by
      have hc := congrArg Complex.ofReal hr2; push_cast at hc; linear_combination -hc
    rw [istZetaBarOfPsi_apply, cexp_I_mul_ofReal]
    push_cast; field_simp [hrC]; linear_combination h1mr2
  have hquot : (istZetaBarOfPsi ρ ψ - (istR ρ : ℂ)).im /
      (istZetaBarOfPsi ρ ψ - (istR ρ : ℂ)).re = Real.sin ψ / (ρ + Real.cos ψ) := by
    rw [hdiff]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, one_mul, zero_add, add_zero]
    exact mul_div_mul_left _ _ (div_pos hρ0 hr0).ne'
  exact ⟨by rw [istPhi_apply, Complex.tan_arg, hquot], hquot⟩

/-- Positive regular norming weight `d(t) = c₀ exp(-4 t Im(z) √(Re(z)² - r²)) (λ(z)⁻¹ - λ(z))`. -/
noncomputable def istRegWeight (ρ c₀ : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  c₀ * Real.exp (-4 * t * z.im * √(z.re ^ 2 - istR ρ ^ 2)) * ((istLambda ρ z)⁻¹ - istLambda ρ z)

@[simp] theorem istRegWeight_apply (ρ c₀ : ℝ) (z : ℂ) (t : ℝ) :
    istRegWeight ρ c₀ z t = c₀ * Real.exp (-4 * t * z.im * √(z.re ^ 2 - istR ρ ^ 2)) *
      ((istLambda ρ z)⁻¹ - istLambda ρ z) := by rfl

/-- Denominator `1 + ‖ζ̄₁‖ d(t) λ(z)^{2 n}` of the single IST dark soliton. -/
noncomputable def istDarkDenom (ρ c₀ : ℝ) (z : ℂ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + ‖istZetaBar ρ z‖ * istRegWeight ρ c₀ z t * istLambda ρ z ^ (2 * n)

@[simp] theorem istDarkDenom_apply (ρ c₀ : ℝ) (z : ℂ) (n : ℤ) (t : ℝ) :
    istDarkDenom ρ c₀ z n t =
      1 + ‖istZetaBar ρ z‖ * istRegWeight ρ c₀ z t * istLambda ρ z ^ (2 * n) := by rfl

/-- Single discrete dark soliton `Q_n(t) = conj(Q_n^*(t))` constructed via the IST. -/
noncomputable def istDarkSoliton (ρ θ_plus c₀ : ℝ) (z : ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  starRingEnd ℂ ((ρ : ℂ) * Complex.exp (-I * (θ_plus : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
    (1 + ((istR ρ * ρ⁻¹ * (1 - ‖istZetaBar ρ z‖ ^ 2) * istRegWeight ρ c₀ z t *
        istLambda ρ z ^ (2 * n) : ℝ) : ℂ) *
      ((istZetaBar ρ z - (istR ρ : ℂ)) / (‖istZetaBar ρ z - (istR ρ : ℂ)‖ : ℂ)) /
      (istDarkDenom ρ c₀ z n t : ℂ)))

@[simp] theorem istDarkSoliton_apply (ρ θ_plus c₀ : ℝ) (z : ℂ) (n : ℤ) (t : ℝ) :
    istDarkSoliton ρ θ_plus c₀ z n t =
      starRingEnd ℂ ((ρ : ℂ) * Complex.exp (-I * (θ_plus : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
        (1 + ((istR ρ * ρ⁻¹ * (1 - ‖istZetaBar ρ z‖ ^ 2) * istRegWeight ρ c₀ z t *
            istLambda ρ z ^ (2 * n) : ℝ) : ℂ) *
          ((istZetaBar ρ z - (istR ρ : ℂ)) / (‖istZetaBar ρ z - (istR ρ : ℂ)‖ : ℂ)) /
          (istDarkDenom ρ c₀ z n t : ℂ))) := by rfl

/-- Strict global positivity of `istDarkDenom ρ c₀ z n t` for `0 < ρ < 1`, `0 < c₀`, `‖z‖ = 1`,
and `z.re > istR ρ`. -/
theorem istDarkDenom_pos {ρ c₀ : ℝ} {z : ℂ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc₀ : 0 < c₀)
    (hz : ‖z‖ = 1) (hre : istR ρ < z.re) (n : ℤ) (t : ℝ) :
    0 < istDarkDenom ρ c₀ z n t := by
  rcases istLambda_pos_and_lt_one hρ0 hρ1 hz hre with ⟨_, hlam_pos, hlam_lt, _, _, _⟩
  have hdiff : 0 < (istLambda ρ z)⁻¹ - istLambda ρ z :=
    sub_pos.mpr (lt_trans hlam_lt ((one_lt_inv₀ hlam_pos).mpr hlam_lt))
  have hw : 0 < istRegWeight ρ c₀ z t := by rw [istRegWeight_apply]; positivity
  have hzpow : 0 < istLambda ρ z ^ (2 * n) := zpow_pos hlam_pos (2 * n)
  rw [istDarkDenom_apply, (norm_istZetaBar hρ0 hρ1 hz hre).2.1]; positivity

/-- Literal printed norming weight `d_printed(t) = c₀ exp(...) (‖ζ̄₁‖ - ‖ζ̄₁‖⁻¹)` (`paper.tex:354`),
which is negative whenever `c₀ > 0`, `0 < ρ < 1`, `‖z‖ = 1`, and `z.re > istR ρ`. -/
noncomputable def istRegWeightPrinted (ρ c₀ : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  c₀ * Real.exp (-4 * t * z.im * √(z.re ^ 2 - istR ρ ^ 2)) *
    (‖istZetaBar ρ z‖ - ‖istZetaBar ρ z‖⁻¹)

/-- Literal printed denominator `1 + ‖ζ̄₁‖ d_printed(t) λ(z)^{2 n}` (`paper.tex:350, 354`). -/
noncomputable def istDarkDenomPrinted (ρ c₀ : ℝ) (z : ℂ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + ‖istZetaBar ρ z‖ * istRegWeightPrinted ρ c₀ z t * istLambda ρ z ^ (2 * n)

/-- Counterexample on `0 < ρ < 1`, `c₀ > 0`, `‖z‖ = 1`, `z.re > istR ρ`, `z.im ≠ 0`:
`istRegWeightPrinted ρ c₀ z t < 0` and for every `n : ℤ` there exists `t : ℝ` at which
`istDarkDenomPrinted ρ c₀ z n t = 0`. -/
theorem istDarkDenomPrinted_eq_zero_of_im_ne_zero {ρ c₀ : ℝ} {z : ℂ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc₀ : 0 < c₀) (hz : ‖z‖ = 1) (hre : istR ρ < z.re)
    (him : z.im ≠ 0) (n : ℤ) :
    (∀ t : ℝ, istRegWeightPrinted ρ c₀ z t < 0) ∧
      ∃ t : ℝ, istDarkDenomPrinted ρ c₀ z n t = 0 := by
  have hr0 := (istR_bounds hρ0 hρ1).1
  rcases istLambda_pos_and_lt_one hρ0 hρ1 hz hre with ⟨_, hlam_pos, hlam_lt, _, _, _⟩
  have hzb := (norm_istZetaBar hρ0 hρ1 hz hre).2.1
  have hsqrt_pos : 0 < √(z.re ^ 2 - istR ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hneg : ‖istZetaBar ρ z‖ - ‖istZetaBar ρ z‖⁻¹ < 0 := by
    rw [hzb]; exact sub_neg.mpr (lt_trans hlam_lt ((one_lt_inv₀ hlam_pos).mpr hlam_lt))
  refine ⟨fun t ↦ by rw [istRegWeightPrinted]; exact mul_neg_of_pos_of_neg (by positivity) hneg, ?_⟩
  set C : ℝ := c₀ * istLambda ρ z * ((istLambda ρ z)⁻¹ - istLambda ρ z) * istLambda ρ z ^ (2 * n)
  have hC_pos : 0 < C := by
    have hdiff : 0 < (istLambda ρ z)⁻¹ - istLambda ρ z :=
      sub_pos.mpr (lt_trans hlam_lt ((one_lt_inv₀ hlam_pos).mpr hlam_lt))
    have hzpow : 0 < istLambda ρ z ^ (2 * n) := zpow_pos hlam_pos (2 * n)
    positivity
  refine ⟨Real.log (1 / C) / (-4 * z.im * √(z.re ^ 2 - istR ρ ^ 2)), ?_⟩
  rw [istDarkDenomPrinted, istRegWeightPrinted, hzb]
  have harg : -4 * (Real.log (1 / C) / (-4 * z.im * √(z.re ^ 2 - istR ρ ^ 2))) * z.im *
      √(z.re ^ 2 - istR ρ ^ 2) = Real.log (1 / C) := by
    field_simp [him, hsqrt_pos.ne']
  rw [harg, Real.exp_log (one_div_pos.mpr hC_pos)]
  have heq : istLambda ρ z * (c₀ * (1 / C) * (istLambda ρ z - (istLambda ρ z)⁻¹)) *
      istLambda ρ z ^ (2 * n) = -(C * (1 / C)) := by
    dsimp only [C]; ring
  rw [heq, mul_one_div_cancel hC_pos.ne', add_neg_cancel]

/-! ### Section 2: Hirota exponential ansatz and dark solitons (`|δ| < 1`) -/

/-- Real exponential first-order Hirota denominator perturbation `f_n^{(1)}(t) = e^{k n - σ t}`. -/
noncomputable def hirotaExpF1 (k σ : ℝ) (n : ℤ) (t : ℝ) : ℝ := Real.exp (k * (n : ℝ) - σ * t)

@[simp] theorem hirotaExpF1_apply (k σ : ℝ) (n : ℤ) (t : ℝ) :
    hirotaExpF1 k σ n t = Real.exp (k * (n : ℝ) - σ * t) := by rfl

/-- Complex exponential first-order Hirota numerator perturbation `g_n^{(1)} = α e^{k n - σ t}`. -/
noncomputable def hirotaExpG1 (α : ℂ) (k σ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  α * (hirotaExpF1 k σ n t : ℂ)

@[simp] theorem hirotaExpG1_apply (α : ℂ) (k σ : ℝ) (n : ℤ) (t : ℝ) :
    hirotaExpG1 α k σ n t = α * (hirotaExpF1 k σ n t : ℂ) := by rfl

private lemma hasDerivAt_hirotaExp (α : ℂ) (k σ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (hirotaExpF1 k σ n) (-σ * hirotaExpF1 k σ n t) t ∧
      HasDerivAt (hirotaExpG1 α k σ n) (-α * (σ : ℂ) * (hirotaExpF1 k σ n t : ℂ)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ k * (n : ℝ) - σ * s) (-σ) t := by
    simpa [sub_eq_add_neg, mul_one] using ((hasDerivAt_id t).const_mul (-σ)).const_add (k * (n : ℝ))
  have hf : HasDerivAt (hirotaExpF1 k σ n) (-σ * hirotaExpF1 k σ n t) t :=
    hlin.exp.congr_deriv (by rw [hirotaExpF1_apply]; ring)
  exact ⟨hf, ((HasDerivAt.ofReal_comp hf).const_mul α).congr_deriv (by push_cast; ring)⟩

private lemma hirotaExpF1_shifts_and_sinh (k σ : ℝ) (n : ℤ) (t : ℝ) :
    hirotaExpF1 k σ (n + 1) t = Real.exp k * hirotaExpF1 k σ n t ∧
      hirotaExpF1 k σ (n - 1) t = Real.exp (-k) * hirotaExpF1 k σ n t ∧
      Real.exp k + Real.exp (-k) - 2 = 4 * Real.sinh (k / 2) ^ 2 := by
  refine ⟨by
      simp only [hirotaExpF1_apply, Int.cast_add, Int.cast_one]; rw [← Real.exp_add]; ring_nf,
    by simp only [hirotaExpF1_apply, Int.cast_sub, Int.cast_one]; rw [← Real.exp_add]; ring_nf, ?_⟩
  have h1 : Real.exp (k / 2) ^ 2 = Real.exp k := by rw [sq, ← Real.exp_add, add_halves]
  have h2 : Real.exp (-(k / 2)) ^ 2 = Real.exp (-k) := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (k / 2) * Real.exp (-(k / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.sinh_eq]; linear_combination -h1 - h2 + 2 * h3

private lemma exp_I_mul_exp_combo (k₀ k : ℝ) :
    Complex.exp (I * (k₀ : ℂ)) * (Real.exp k : ℂ) +
        Complex.exp (-I * (k₀ : ℂ)) * (Real.exp (-k) : ℂ) - 2 * (Real.cos k₀ : ℂ) =
      ((4 * Real.sinh (k / 2) ^ 2 * Real.cos k₀ : ℝ) : ℂ) +
        I * ((2 * Real.sinh k * Real.sin k₀ : ℝ) : ℂ) := by
  rw [cexp_I_mul_ofReal k₀, show -I * (k₀ : ℂ) = I * ((-k₀ : ℝ) : ℂ) by push_cast; ring,
    cexp_I_mul_ofReal (-k₀), Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;>
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      ofReal_neg, neg_re, neg_im, mul_zero, zero_mul, sub_zero, add_zero, one_mul, re_ofNat,
      im_ofNat]
  · linear_combination Real.cos k₀ * (hirotaExpF1_shifts_and_sinh k 0 0 0).2.2
  · rw [Real.sinh_eq]; ring

private lemma scalarLinear_hirotaExp (ρ k₀ : ℝ) (α : ℂ) (k σ : ℝ) (n : ℤ) (t : ℝ) :
    scalarLinearL1 ρ k₀ (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t =
      (hirotaExpF1 k σ n t : ℂ) *
        (α * (((4 * (1 - ρ ^ 2) * Real.sinh (k / 2) ^ 2 * Real.cos k₀ : ℝ) : ℂ) -
            I * (((σ - 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀) : ℝ) : ℂ)) +
          (((4 * (1 - ρ ^ 2) * Real.sinh (k / 2) ^ 2 * Real.cos k₀ : ℝ) : ℂ) +
            I * (((σ - 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀) : ℝ) : ℂ))) ∧
      scalarLinearL2 ρ (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t =
        hirotaExpF1 k σ n t * (2 * ρ ^ 2 * (1 - α.re) -
          4 * (1 - ρ ^ 2) * Real.sinh (k / 2) ^ 2) := by
  rcases hirotaExpF1_shifts_and_sinh k σ n t with ⟨hfp, hfm, hsh2⟩
  rcases hasDerivAt_hirotaExp α k σ n t with ⟨hdf, hdg⟩
  refine ⟨?_, ?_⟩
  · have hc1 := exp_I_mul_exp_combo k₀ k
    have hc2 := exp_I_mul_exp_combo k₀ (-k)
    rw [neg_neg, show -k / 2 = -(k / 2) by ring, Real.sinh_neg, even_two.neg_pow, Real.sinh_neg,
      show (2 * -Real.sinh k * Real.sin k₀ : ℝ) = -(2 * Real.sinh k * Real.sin k₀) by ring,
      Complex.ofReal_neg] at hc2
    have hm1 : ((4 * (1 - ρ ^ 2) * Real.sinh (k / 2) ^ 2 * Real.cos k₀ : ℝ) : ℂ) =
        (1 - (ρ : ℂ) ^ 2) * (4 * (Real.sinh (k / 2) : ℂ) ^ 2 * (Real.cos k₀ : ℂ)) := by
      push_cast; ring
    have hm2 : (((σ - 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀) : ℝ) : ℂ) =
        (σ : ℂ) - (1 - (ρ : ℂ) ^ 2) * (2 * (Real.sinh k : ℂ) * (Real.sin k₀ : ℂ)) := by
      push_cast; ring
    rw [scalarLinearL1_apply, hdg.deriv, hdf.deriv, hm1, hm2]
    simp only [hirotaExpG1_apply, hfp, hfm, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_neg]
    have hc1' : Complex.exp (I * (k₀ : ℂ)) * (Real.exp k : ℂ) +
        Complex.exp (-I * (k₀ : ℂ)) * (Real.exp (-k) : ℂ) - 2 * (Real.cos k₀ : ℂ) =
        4 * (Real.sinh (k / 2) : ℂ) ^ 2 * (Real.cos k₀ : ℂ) +
          I * (2 * (Real.sinh k : ℂ) * (Real.sin k₀ : ℂ)) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
        using hc1
    have hc2' : Complex.exp (I * (k₀ : ℂ)) * (Real.exp (-k) : ℂ) +
        Complex.exp (-I * (k₀ : ℂ)) * (Real.exp k : ℂ) - 2 * (Real.cos k₀ : ℂ) =
        4 * (Real.sinh (k / 2) : ℂ) ^ 2 * (Real.cos k₀ : ℂ) -
          I * (2 * (Real.sinh k : ℂ) * (Real.sin k₀ : ℂ)) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using hc2
    linear_combination ((1 - (ρ : ℂ) ^ 2) * α * (hirotaExpF1 k σ n t : ℂ)) * hc1' +
      ((1 - (ρ : ℂ) ^ 2) * (hirotaExpF1 k σ n t : ℂ)) * hc2'
  · rw [scalarLinearL2_apply, hfp, hfm]
    simp only [hirotaExpG1_apply, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    linear_combination -(1 - ρ ^ 2) * hirotaExpF1 k σ n t * hsh2

/-- Exact vanishing of `scalarSecondForcing1` on `(hirotaExpG1 α k σ, hirotaExpF1 k σ)`. -/
theorem scalarSecondForcing1_hirotaExp (ρ k₀ : ℝ) (α : ℂ) (k σ : ℝ) (n : ℤ) (t : ℝ) :
    scalarSecondForcing1 ρ k₀ (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t = 0 := by
  rcases hirotaExpF1_shifts_and_sinh k σ n t with ⟨hfp, hfm, _⟩
  rcases hasDerivAt_hirotaExp α k σ n t with ⟨hdf, hdg⟩
  have hexp : (Real.exp k : ℂ) * (Real.exp (-k) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hcos : Complex.exp (I * (k₀ : ℂ)) + Complex.exp (-I * (k₀ : ℂ)) = 2 * (Real.cos k₀ : ℂ) := by
    rw [cexp_I_mul_ofReal k₀, show -I * (k₀ : ℂ) = I * ((-k₀ : ℝ) : ℂ) by push_cast; ring,
      cexp_I_mul_ofReal (-k₀), Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [scalarSecondForcing1_apply, hdg.deriv, hdf.deriv]
  simp only [hirotaExpG1_apply, hfp, hfm, Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination
    -(((1 - ρ ^ 2 : ℝ) : ℂ) * α * (hirotaExpF1 k σ n t : ℂ) ^ 2 *
      (Complex.exp (I * (k₀ : ℂ)) + Complex.exp (-I * (k₀ : ℂ)))) * hexp -
    (((1 - ρ ^ 2 : ℝ) : ℂ) * α * (hirotaExpF1 k σ n t : ℂ) ^ 2) * hcos

private lemma scalarSecondForcing2_hirotaExp (ρ : ℝ) (α : ℂ) (k σ : ℝ) (n : ℤ) (t : ℝ) :
    scalarSecondForcing2 ρ (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t =
      ρ ^ 2 * (‖α‖ ^ 2 - 1) * hirotaExpF1 k σ n t ^ 2 := by
  rcases hirotaExpF1_shifts_and_sinh k σ n t with ⟨hfp, hfm, _⟩
  have hexp : Real.exp k * Real.exp (-k) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [scalarSecondForcing2_apply, hfp, hfm, hirotaExpG1_apply, norm_mul,
    Complex.norm_of_nonneg (by rw [hirotaExpF1_apply]; positivity), mul_pow]
  linear_combination (1 - ρ ^ 2) * hirotaExpF1 k σ n t ^ 2 * hexp

private lemma isDefocusingAL_one_exp {ρ k₀ k σ ε : ℝ} {α : ℂ} (hε : 0 < ε) (hnorm : ‖α‖ = 1)
    (hL1 : ∀ n t, scalarLinearL1 ρ k₀ (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t = 0)
    (hL2 : ∀ n t, scalarLinearL2 ρ (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t = 0) :
    let g : ℤ → ℝ → ℂ := fun n t ↦ 1 + (ε : ℂ) * hirotaExpG1 α k σ n t
    let f : ℤ → ℝ → ℝ := fun n t ↦ 1 + ε * hirotaExpF1 k σ n t
    (∀ n t, 0 < f n t) ∧ (∀ n t, scalarHirotaH1 ρ k₀ g f n t = 0) ∧
      (∀ n t, scalarHirotaH2 ρ g f n t = 0) ∧ IsDefocusingAL (scalarHirotaAnsatz ρ k₀ g f) := by
  intro g f
  have hf_pos : ∀ n t, 0 < f n t := fun n t ↦ by simp only [f, hirotaExpF1_apply]; positivity
  have hH1 : ∀ n t, scalarHirotaH1 ρ k₀ g f n t = 0 := fun n t ↦ by
    rcases hasDerivAt_hirotaExp α k σ n t with ⟨hdf, hdg⟩
    have hp := scalarHirotaH1_perturb2 ρ k₀ ε (hirotaExpG1 α k σ) (fun _ _ ↦ 0)
      (hirotaExpF1 k σ) (fun _ _ ↦ 0) hdg.differentiableAt (differentiableAt_const 0)
      hdf.differentiableAt (differentiableAt_const 0)
    simp only [mul_zero, add_zero] at hp
    rw [hp, hL1 n t, scalarSecondForcing1_hirotaExp]
    simp [scalarLinearL1_apply, scalarHirotaH1_apply]
  have hH2 : ∀ n t, scalarHirotaH2 ρ g f n t = 0 := fun n t ↦ by
    have hp := scalarHirotaH2_perturb2 ρ ε (hirotaExpG1 α k σ) (fun _ _ ↦ 0)
      (hirotaExpF1 k σ) (fun _ _ ↦ 0) n t
    simp only [mul_zero, add_zero, zero_re, zero_im, sub_zero] at hp
    rw [hp, hL2 n t, scalarSecondForcing2_hirotaExp, hnorm, one_pow, sub_self]
    simp [scalarLinearL2_apply, scalarHirotaH2_apply]
  exact ⟨hf_pos, hH1, hH2, isDefocusingAL_scalarHirotaAnsatz
    (fun n t ↦ ((hasDerivAt_hirotaExp α k σ n t).2.differentiableAt.const_mul (ε : ℂ)).const_add 1)
    (fun n t ↦ ((hasDerivAt_hirotaExp α k σ n t).1.differentiableAt.const_mul ε).const_add 1)
    (fun n t ↦ (hf_pos n t).ne') hH1 hH2⟩

/-- Dimensionless Hirota existence parameter `δ = (√(1 - ρ²) / ρ) sinh(k / 2)`. -/
noncomputable def hirotaDelta (ρ k : ℝ) : ℝ := √(1 - ρ ^ 2) / ρ * Real.sinh (k / 2)

@[simp] theorem hirotaDelta_apply (ρ k : ℝ) :
    hirotaDelta ρ k = √(1 - ρ ^ 2) / ρ * Real.sinh (k / 2) := by rfl

/-- Dark-soliton internal phase angle `θ = arccos(hirotaDelta ρ k)`. -/
noncomputable def darkTheta (ρ k : ℝ) : ℝ := Real.arccos (hirotaDelta ρ k)

@[simp] theorem darkTheta_apply (ρ k : ℝ) : darkTheta ρ k = Real.arccos (hirotaDelta ρ k) := by rfl

/-- Positive-branch Hirota speed `σ_+ = 2 ρ² sin(2 θ) cos k₀ + 2(1 - ρ²) sinh k sin k₀`. -/
noncomputable def darkSigmaPos (ρ k₀ k : ℝ) : ℝ :=
  2 * ρ ^ 2 * Real.sin (2 * darkTheta ρ k) * Real.cos k₀ +
    2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀

@[simp] theorem darkSigmaPos_apply (ρ k₀ k : ℝ) :
    darkSigmaPos ρ k₀ k = 2 * ρ ^ 2 * Real.sin (2 * darkTheta ρ k) * Real.cos k₀ +
      2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀ := by rfl

/-- Negative-branch Hirota speed `σ_- = -2 ρ² sin(2 θ) cos k₀ + 2(1 - ρ²) sinh k sin k₀`. -/
noncomputable def darkSigmaNeg (ρ k₀ k : ℝ) : ℝ :=
  -2 * ρ ^ 2 * Real.sin (2 * darkTheta ρ k) * Real.cos k₀ +
    2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀

@[simp] theorem darkSigmaNeg_apply (ρ k₀ k : ℝ) :
    darkSigmaNeg ρ k₀ k = -2 * ρ ^ 2 * Real.sin (2 * darkTheta ρ k) * Real.cos k₀ +
      2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀ := by rfl

/-- Positive-branch Hirota phase factor `α_+ = -exp(2 i θ)`. -/
noncomputable def darkAlphaPos (ρ k : ℝ) : ℂ := -Complex.exp (2 * I * (darkTheta ρ k : ℂ))

@[simp] theorem darkAlphaPos_apply (ρ k : ℝ) :
    darkAlphaPos ρ k = -Complex.exp (2 * I * (darkTheta ρ k : ℂ)) := by rfl

/-- Negative-branch Hirota phase factor `α_- = -exp(-2 i θ)`. -/
noncomputable def darkAlphaNeg (ρ k : ℝ) : ℂ := -Complex.exp (-2 * I * (darkTheta ρ k : ℂ))

@[simp] theorem darkAlphaNeg_apply (ρ k : ℝ) :
    darkAlphaNeg ρ k = -Complex.exp (-2 * I * (darkTheta ρ k : ℂ)) := by rfl

private lemma darkTheta_trig {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : |hirotaDelta ρ k| ≤ 1) :
    Real.cos (darkTheta ρ k) = hirotaDelta ρ k ∧
      Real.sin (darkTheta ρ k) = √(1 - hirotaDelta ρ k ^ 2) ∧
      (1 - ρ ^ 2) * Real.sinh (k / 2) ^ 2 = ρ ^ 2 * Real.cos (darkTheta ρ k) ^ 2 := by
  rcases abs_le.mp hδ with ⟨h1, h2⟩
  have hc : Real.cos (darkTheta ρ k) = hirotaDelta ρ k := Real.cos_arccos h1 h2
  refine ⟨hc, Real.sin_arccos _, ?_⟩
  rw [hc, hirotaDelta_apply]; field_simp [hρ0.ne']; rw [Real.sq_sqrt (by nlinarith)]; ring

/-- Algebraic representations of `darkAlphaPos`, `darkAlphaNeg`, `darkSigmaPos`, and `darkSigmaNeg`
in terms of `δ = hirotaDelta ρ k` when `0 < ρ < 1` and `|δ| ≤ 1`. -/
theorem darkAlpha_darkSigma_eq_delta {ρ k₀ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : |hirotaDelta ρ k| ≤ 1) :
    let δ := hirotaDelta ρ k
    darkAlphaPos ρ k = ((1 - 2 * δ ^ 2 : ℝ) : ℂ) - 2 * I * (δ : ℂ) * (√(1 - δ ^ 2) : ℂ) ∧
      darkAlphaNeg ρ k = ((1 - 2 * δ ^ 2 : ℝ) : ℂ) + 2 * I * (δ : ℂ) * (√(1 - δ ^ 2) : ℂ) ∧
      darkSigmaPos ρ k₀ k =
        4 * ρ ^ 2 * δ * √(1 - δ ^ 2) * Real.cos k₀ + 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀ ∧
      darkSigmaNeg ρ k₀ k =
        -4 * ρ ^ 2 * δ * √(1 - δ ^ 2) * Real.cos k₀ + 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀ :=
  by
  rcases darkTheta_trig hρ0 hρ1 hδ with ⟨hc, hs, _⟩
  rcases abs_le.mp hδ with ⟨hδ1, hδ2⟩
  have h1mδ2 : 0 ≤ 1 - hirotaDelta ρ k ^ 2 := by nlinarith
  have h2p : 2 * I * (darkTheta ρ k : ℂ) = I * ((2 * darkTheta ρ k : ℝ) : ℂ) := by push_cast; ring
  have h2n : -2 * I * (darkTheta ρ k : ℂ) = I * ((-2 * darkTheta ρ k : ℝ) : ℂ) := by
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [darkAlphaPos_apply, h2p, cexp_I_mul_ofReal, Real.cos_two_mul', Real.sin_two_mul, hc, hs]
    apply Complex.ext <;>
      simp only [neg_re, neg_im, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re,
        ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
    · linarith [Real.sq_sqrt h1mδ2]
    · ring
  · rw [darkAlphaNeg_apply, h2n, cexp_I_mul_ofReal,
      show -2 * darkTheta ρ k = -(2 * darkTheta ρ k) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_two_mul', Real.sin_two_mul, hc, hs]
    apply Complex.ext <;>
      simp only [neg_re, neg_im, add_re, add_im, mul_re, mul_im, ofReal_re,
        ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
    · linarith [Real.sq_sqrt h1mδ2]
    · ring
  · rw [darkSigmaPos_apply, Real.sin_two_mul, hc, hs]; ring
  · rw [darkSigmaNeg_apply, Real.sin_two_mul, hc, hs]; ring

private lemma theta_linear_zero {ρ k₀ k θ : ℝ}
    (hsh : (1 - ρ ^ 2) * Real.sinh (k / 2) ^ 2 = ρ ^ 2 * Real.cos θ ^ 2) :
    let α : ℂ := -Complex.exp (2 * I * (θ : ℂ))
    let σ : ℝ := 2 * ρ ^ 2 * Real.sin (2 * θ) * Real.cos k₀ +
      2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀
    ‖α‖ = 1 ∧ (∀ n t, scalarLinearL1 ρ k₀ (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t = 0) ∧
      (∀ n t, scalarLinearL2 ρ (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t = 0) := by
  intro α σ
  have h2θ : 2 * I * (θ : ℂ) = I * ((2 * θ : ℝ) : ℂ) := by push_cast; ring
  have hap : α = -((Real.cos (2 * θ) : ℂ) + I * (Real.sin (2 * θ) : ℂ)) := by
    simp only [α, h2θ, cexp_I_mul_ofReal]
  have hap_re : α.re = 1 - 2 * Real.cos θ ^ 2 := by
    simp only [hap, neg_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, Real.cos_two_mul]
    ring
  have hap_im : α.im = -2 * Real.sin θ * Real.cos θ := by
    simp only [hap, neg_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, Real.sin_two_mul]
    ring
  have hσ_sub : σ - 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀ =
      4 * ρ ^ 2 * Real.sin θ * Real.cos θ * Real.cos k₀ := by
    simp only [σ, Real.sin_two_mul]; ring
  refine ⟨by simp only [α, norm_neg, h2θ, norm_cexp_I_mul_ofReal], fun n t ↦ ?_, fun n t ↦ ?_⟩
  · rw [(scalarLinear_hirotaExp ρ k₀ α k σ n t).1,
      show 4 * (1 - ρ ^ 2) * Real.sinh (k / 2) ^ 2 * Real.cos k₀ =
        4 * ρ ^ 2 * Real.cos θ ^ 2 * Real.cos k₀ by linear_combination 4 * Real.cos k₀ * hsh,
      hσ_sub]
    apply Complex.ext
    · simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
        hap_re, hap_im, zero_re]
      linear_combination
        -8 * hirotaExpF1 k σ n t * ρ ^ 2 * Real.cos θ ^ 2 * Real.cos k₀ * Real.sin_sq_add_cos_sq θ
    · simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
        hap_re, hap_im, zero_im]; ring
  · rw [(scalarLinear_hirotaExp ρ k₀ α k σ n t).2, hap_re]
    linear_combination -4 * hirotaExpF1 k σ n t * hsh

private lemma darkNeg_eq_neg_theta (ρ k₀ k : ℝ) :
    -Complex.exp (2 * I * ((-darkTheta ρ k : ℝ) : ℂ)) = darkAlphaNeg ρ k ∧
      2 * ρ ^ 2 * Real.sin (2 * -darkTheta ρ k) * Real.cos k₀ +
        2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀ = darkSigmaNeg ρ k₀ k :=
  ⟨by rw [darkAlphaNeg_apply]; congr 2; push_cast; ring,
    by rw [darkSigmaNeg_apply, mul_neg, Real.sin_neg]; ring⟩

/-- Vanishing of `scalarLinearL1`, `scalarLinearL2`, and `scalarSecondForcing2` on both `+θ` and
`-θ` dark-soliton exponential ansätze when `0 < ρ < 1` and `|hirotaDelta ρ k| < 1`. -/
theorem scalarLinearL1_darkPos {ρ k₀ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : |hirotaDelta ρ k| < 1) (n : ℤ) (t : ℝ) :
    scalarLinearL1 ρ k₀ (hirotaExpG1 (darkAlphaPos ρ k) k (darkSigmaPos ρ k₀ k))
        (hirotaExpF1 k (darkSigmaPos ρ k₀ k)) n t = 0 ∧
      scalarLinearL2 ρ (hirotaExpG1 (darkAlphaPos ρ k) k (darkSigmaPos ρ k₀ k))
        (hirotaExpF1 k (darkSigmaPos ρ k₀ k)) n t = 0 ∧
      scalarSecondForcing2 ρ (hirotaExpG1 (darkAlphaPos ρ k) k (darkSigmaPos ρ k₀ k))
        (hirotaExpF1 k (darkSigmaPos ρ k₀ k)) n t = 0 ∧
      scalarLinearL1 ρ k₀ (hirotaExpG1 (darkAlphaNeg ρ k) k (darkSigmaNeg ρ k₀ k))
        (hirotaExpF1 k (darkSigmaNeg ρ k₀ k)) n t = 0 ∧
      scalarLinearL2 ρ (hirotaExpG1 (darkAlphaNeg ρ k) k (darkSigmaNeg ρ k₀ k))
        (hirotaExpF1 k (darkSigmaNeg ρ k₀ k)) n t = 0 ∧
      scalarSecondForcing2 ρ (hirotaExpG1 (darkAlphaNeg ρ k) k (darkSigmaNeg ρ k₀ k))
        (hirotaExpF1 k (darkSigmaNeg ρ k₀ k)) n t = 0 := by
  have hsh := (darkTheta_trig hρ0 hρ1 hδ.le).2.2
  rcases theta_linear_zero (k₀ := k₀) hsh with ⟨hnp, h1p, h2p⟩
  rw [← darkAlphaPos_apply] at hnp h1p h2p; rw [← darkSigmaPos_apply] at h1p h2p
  rcases theta_linear_zero (k₀ := k₀) (θ := -darkTheta ρ k) (by rwa [Real.cos_neg]) with
    ⟨hnn, h1n, h2n⟩
  rcases darkNeg_eq_neg_theta ρ k₀ k with ⟨ha_neg, hs_neg⟩
  rw [ha_neg] at hnn h1n h2n; rw [hs_neg] at h1n h2n
  exact ⟨h1p n t, h2p n t, by rw [scalarSecondForcing2_hirotaExp, hnp]; ring,
    h1n n t, h2n n t, by rw [scalarSecondForcing2_hirotaExp, hnn]; ring⟩

/-- Rational `+θ` Hirota dark soliton `q_n^+(t)`. -/
noncomputable def hirotaDarkSolitonRatPos (ρ k₀ k ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀
    (fun m s ↦ 1 + (ε : ℂ) * hirotaExpG1 (darkAlphaPos ρ k) k (darkSigmaPos ρ k₀ k) m s)
    (fun m s ↦ 1 + ε * hirotaExpF1 k (darkSigmaPos ρ k₀ k) m s) n t

@[simp] theorem hirotaDarkSolitonRatPos_apply (ρ k₀ k ε : ℝ) (n : ℤ) (t : ℝ) :
    hirotaDarkSolitonRatPos ρ k₀ k ε n t = scalarHirotaAnsatz ρ k₀
      (fun m s ↦ 1 + (ε : ℂ) * hirotaExpG1 (darkAlphaPos ρ k) k (darkSigmaPos ρ k₀ k) m s)
      (fun m s ↦ 1 + ε * hirotaExpF1 k (darkSigmaPos ρ k₀ k) m s) n t := by rfl

/-- Rational `-θ` Hirota dark soliton `q_n^-(t)`. -/
noncomputable def hirotaDarkSolitonRatNeg (ρ k₀ k ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀
    (fun m s ↦ 1 + (ε : ℂ) * hirotaExpG1 (darkAlphaNeg ρ k) k (darkSigmaNeg ρ k₀ k) m s)
    (fun m s ↦ 1 + ε * hirotaExpF1 k (darkSigmaNeg ρ k₀ k) m s) n t

@[simp] theorem hirotaDarkSolitonRatNeg_apply (ρ k₀ k ε : ℝ) (n : ℤ) (t : ℝ) :
    hirotaDarkSolitonRatNeg ρ k₀ k ε n t = scalarHirotaAnsatz ρ k₀
      (fun m s ↦ 1 + (ε : ℂ) * hirotaExpG1 (darkAlphaNeg ρ k) k (darkSigmaNeg ρ k₀ k) m s)
      (fun m s ↦ 1 + ε * hirotaExpF1 k (darkSigmaNeg ρ k₀ k) m s) n t := by rfl

/-- For `0 < ρ < 1`, `|hirotaDelta ρ k| < 1`, and `0 < ε`, `hirotaDarkSolitonRatPos` has positive
denominator, annihilates `scalarHirotaH1` and `scalarHirotaH2`, and solves `IsDefocusingAL`. -/
theorem isDefocusingAL_hirotaDarkSolitonRatPos {ρ k₀ k ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : |hirotaDelta ρ k| < 1) (hε : 0 < ε) :
    (∀ n : ℤ, ∀ t : ℝ, 0 < 1 + ε * Real.exp (k * (n : ℝ) - darkSigmaPos ρ k₀ k * t)) ∧
      (∀ n t, scalarHirotaH1 ρ k₀
        (fun m s ↦ 1 + (ε : ℂ) * hirotaExpG1 (darkAlphaPos ρ k) k (darkSigmaPos ρ k₀ k) m s)
        (fun m s ↦ 1 + ε * hirotaExpF1 k (darkSigmaPos ρ k₀ k) m s) n t = 0) ∧
      (∀ n t, scalarHirotaH2 ρ
        (fun m s ↦ 1 + (ε : ℂ) * hirotaExpG1 (darkAlphaPos ρ k) k (darkSigmaPos ρ k₀ k) m s)
        (fun m s ↦ 1 + ε * hirotaExpF1 k (darkSigmaPos ρ k₀ k) m s) n t = 0) ∧
      IsDefocusingAL (hirotaDarkSolitonRatPos ρ k₀ k ε) := by
  rcases theta_linear_zero (k₀ := k₀) (darkTheta_trig hρ0 hρ1 hδ.le).2.2 with ⟨hn, h1, h2⟩
  exact isDefocusingAL_one_exp hε hn h1 h2

/-- For `0 < ρ < 1`, `|hirotaDelta ρ k| < 1`, and `0 < ε`, `hirotaDarkSolitonRatNeg` has positive
denominator, annihilates `scalarHirotaH1` and `scalarHirotaH2`, and solves `IsDefocusingAL`. -/
theorem isDefocusingAL_hirotaDarkSolitonRatNeg {ρ k₀ k ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : |hirotaDelta ρ k| < 1) (hε : 0 < ε) :
    (∀ n : ℤ, ∀ t : ℝ, 0 < 1 + ε * Real.exp (k * (n : ℝ) - darkSigmaNeg ρ k₀ k * t)) ∧
      (∀ n t, scalarHirotaH1 ρ k₀
        (fun m s ↦ 1 + (ε : ℂ) * hirotaExpG1 (darkAlphaNeg ρ k) k (darkSigmaNeg ρ k₀ k) m s)
        (fun m s ↦ 1 + ε * hirotaExpF1 k (darkSigmaNeg ρ k₀ k) m s) n t = 0) ∧
      (∀ n t, scalarHirotaH2 ρ
        (fun m s ↦ 1 + (ε : ℂ) * hirotaExpG1 (darkAlphaNeg ρ k) k (darkSigmaNeg ρ k₀ k) m s)
        (fun m s ↦ 1 + ε * hirotaExpF1 k (darkSigmaNeg ρ k₀ k) m s) n t = 0) ∧
      IsDefocusingAL (hirotaDarkSolitonRatNeg ρ k₀ k ε) := by
  rcases theta_linear_zero (k₀ := k₀) (θ := -darkTheta ρ k)
    (by rw [Real.cos_neg]; exact (darkTheta_trig hρ0 hρ1 hδ.le).2.2) with ⟨hn, h1, h2⟩
  rcases darkNeg_eq_neg_theta ρ k₀ k with ⟨ha, hs⟩
  rw [ha] at hn h1 h2; rw [hs] at h1 h2
  exact isDefocusingAL_one_exp hε hn h1 h2

/-- Hyperbolic-tangent `+θ` dark soliton
`q_n^+(t) = ρ e^{i(k₀ n + ω₀ t)} (i sin θ + cos θ tanh((k n - σ_+ t - ξ₀) / 2))`. -/
noncomputable def hirotaDarkSolitonTanhPos (ρ k₀ k ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  planeWaveAL ρ k₀ n t * (I * (Real.sin (darkTheta ρ k) : ℂ) +
    (Real.cos (darkTheta ρ k) : ℂ) *
      (Real.tanh ((k * (n : ℝ) - darkSigmaPos ρ k₀ k * t - ξ₀) / 2) : ℂ))

@[simp] theorem hirotaDarkSolitonTanhPos_apply (ρ k₀ k ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    hirotaDarkSolitonTanhPos ρ k₀ k ξ₀ n t = planeWaveAL ρ k₀ n t *
      (I * (Real.sin (darkTheta ρ k) : ℂ) + (Real.cos (darkTheta ρ k) : ℂ) *
        (Real.tanh ((k * (n : ℝ) - darkSigmaPos ρ k₀ k * t - ξ₀) / 2) : ℂ)) := by rfl

/-- Hyperbolic-tangent `-θ` dark soliton
`q_n^-(t) = ρ e^{i(k₀ n + ω₀ t)} (-i sin θ + cos θ tanh((k n - σ_- t - ξ₀) / 2))`. -/
noncomputable def hirotaDarkSolitonTanhNeg (ρ k₀ k ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  planeWaveAL ρ k₀ n t * (-I * (Real.sin (darkTheta ρ k) : ℂ) +
    (Real.cos (darkTheta ρ k) : ℂ) *
      (Real.tanh ((k * (n : ℝ) - darkSigmaNeg ρ k₀ k * t - ξ₀) / 2) : ℂ))

@[simp] theorem hirotaDarkSolitonTanhNeg_apply (ρ k₀ k ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    hirotaDarkSolitonTanhNeg ρ k₀ k ξ₀ n t = planeWaveAL ρ k₀ n t *
      (-I * (Real.sin (darkTheta ρ k) : ℂ) + (Real.cos (darkTheta ρ k) : ℂ) *
        (Real.tanh ((k * (n : ℝ) - darkSigmaNeg ρ k₀ k * t - ξ₀) / 2) : ℂ)) := by rfl

private lemma tanh_eq_exp_two_mul (u : ℝ) :
    Real.tanh u = (Real.exp (2 * u) - 1) / (1 + Real.exp (2 * u)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    show Real.exp (2 * u) = Real.exp u ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
  have hp : 0 < Real.exp u := Real.exp_pos u
  field_simp [hp.ne', (show 0 < 1 + Real.exp u ^ 2 by positivity).ne']; ring

private lemma rat_eq_tanh_branch (ρ k₀ k σ θ : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℤ) (t : ℝ) :
    scalarHirotaAnsatz ρ k₀
        (fun m s ↦ 1 + (ε : ℂ) * hirotaExpG1 (-Complex.exp (2 * I * (θ : ℂ))) k σ m s)
        (fun m s ↦ 1 + ε * hirotaExpF1 k σ m s) n t =
      -Complex.exp (I * (θ : ℂ)) * (planeWaveAL ρ k₀ n t *
        (I * (Real.sin θ : ℂ) + (Real.cos θ : ℂ) *
          (Real.tanh ((k * (n : ℝ) - σ * t - (-Real.log ε)) / 2) : ℂ))) := by
  set u := (k * (n : ℝ) - σ * t - (-Real.log ε)) / 2
  have heps : ε * hirotaExpF1 k σ n t = Real.exp (2 * u) := by
    rw [hirotaExpF1_apply, ← Real.exp_log hε, ← Real.exp_add]; congr 1; simp only [u]; ring
  have hnum : 1 + (ε : ℂ) * hirotaExpG1 (-Complex.exp (2 * I * (θ : ℂ))) k σ n t =
      1 - Complex.exp (2 * I * (θ : ℂ)) * (Real.exp (2 * u) : ℂ) := by
    rw [hirotaExpG1_apply, ← heps]; push_cast; ring
  have hdenR : 1 + Real.exp (2 * u) ≠ 0 := by positivity
  have hcore : (1 - Complex.exp (2 * I * (θ : ℂ)) * (Real.exp (2 * u) : ℂ)) /
      ((1 + Real.exp (2 * u) : ℝ) : ℂ) =
      -Complex.exp (I * (θ : ℂ)) * (I * (Real.sin θ : ℂ) + (Real.cos θ : ℂ) * (Real.tanh u : ℂ)) :=
    by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hdenR),
      show 2 * I * (θ : ℂ) = I * ((2 * θ : ℝ) : ℂ) by push_cast; ring,
      cexp_I_mul_ofReal (2 * θ), cexp_I_mul_ofReal θ, tanh_eq_exp_two_mul u, Real.cos_two_mul',
      Real.sin_two_mul]
    apply Complex.ext
    · simp only [sub_re, one_re, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, neg_re,
        neg_im, mul_im, add_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero]
      field_simp [hdenR]; linarith [Real.sin_sq_add_cos_sq θ]
    · simp only [sub_im, one_im, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, neg_re,
        neg_im, mul_re, add_re, zero_mul, mul_zero, one_mul, sub_zero, add_zero]
      field_simp [hdenR]; ring
  rw [scalarHirotaAnsatz_apply, hnum, heps, hcore]; ring

/-- Phase-shift equivalence between `hirotaDarkSolitonRatPos` and `hirotaDarkSolitonTanhPos`
with `ξ₀ = -log ε` (`ε > 0`). -/
theorem hirotaDarkSolitonRatPos_eq_tanhPos (ρ k₀ k : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℤ) (t : ℝ) :
    hirotaDarkSolitonRatPos ρ k₀ k ε n t =
      -Complex.exp (I * (darkTheta ρ k : ℂ)) *
        hirotaDarkSolitonTanhPos ρ k₀ k (-Real.log ε) n t :=
  rat_eq_tanh_branch ρ k₀ k (darkSigmaPos ρ k₀ k) (darkTheta ρ k) hε n t

/-- Phase-shift equivalence between `hirotaDarkSolitonRatNeg` and `hirotaDarkSolitonTanhNeg`
with `ξ₀ = -log ε` (`ε > 0`). -/
theorem hirotaDarkSolitonRatNeg_eq_tanhNeg (ρ k₀ k : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℤ) (t : ℝ) :
    hirotaDarkSolitonRatNeg ρ k₀ k ε n t =
      -Complex.exp (-I * (darkTheta ρ k : ℂ)) *
        hirotaDarkSolitonTanhNeg ρ k₀ k (-Real.log ε) n t := by
  have h := rat_eq_tanh_branch ρ k₀ k (darkSigmaNeg ρ k₀ k) (-darkTheta ρ k) hε n t
  rw [(darkNeg_eq_neg_theta ρ k₀ k).1, Real.sin_neg, Real.cos_neg,
    show I * ((-darkTheta ρ k : ℝ) : ℂ) = -I * (darkTheta ρ k : ℂ) by push_cast; ring,
    Complex.ofReal_neg] at h
  rw [hirotaDarkSolitonRatNeg_apply, h, hirotaDarkSolitonTanhNeg_apply]; ring

private lemma isDefocusingAL_of_phase_shift {qTanh : ℝ → ℤ → ℝ → ℂ} {qRat : ℝ → ℤ → ℝ → ℂ}
    {θ : ℝ} (hRat : ∀ {ε : ℝ}, 0 < ε → IsDefocusingAL (qRat ε))
    (heq : ∀ {ε : ℝ}, 0 < ε → ∀ n t,
      qRat ε n t = -Complex.exp (I * (θ : ℂ)) * qTanh (-Real.log ε) n t) (ξ₀ : ℝ) :
    IsDefocusingAL (qTanh ξ₀) := by
  have hc : ‖-Complex.exp (I * ((-θ : ℝ) : ℂ))‖ = 1 := by rw [norm_neg, norm_cexp_I_mul_ofReal]
  have hfn : (fun n t ↦ -Complex.exp (I * ((-θ : ℝ) : ℂ)) * qRat (Real.exp (-ξ₀)) n t) = qTanh ξ₀ :=
    by
    ext n t; rw [heq (Real.exp_pos (-ξ₀)) n t, Real.log_exp, neg_neg]
    have hmul : -Complex.exp (I * ((-θ : ℝ) : ℂ)) * (-Complex.exp (I * (θ : ℂ))) = 1 := by
      rw [neg_mul_neg, ← Complex.exp_add,
        show I * ((-θ : ℝ) : ℂ) + I * (θ : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
    linear_combination qTanh ξ₀ n t * hmul
  exact hfn ▸ isDefocusingAL_const_mul hc (hRat (Real.exp_pos (-ξ₀)))

/-- Global satisfaction of `IsDefocusingAL` by `hirotaDarkSolitonTanhPos` for all `ξ₀ ∈ ℝ` when
`0 < ρ < 1` and `|hirotaDelta ρ k| < 1`. -/
theorem isDefocusingAL_hirotaDarkSolitonTanhPos {ρ k₀ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : |hirotaDelta ρ k| < 1) (ξ₀ : ℝ) :
    IsDefocusingAL (hirotaDarkSolitonTanhPos ρ k₀ k ξ₀) :=
  isDefocusingAL_of_phase_shift
    (fun hε ↦ (isDefocusingAL_hirotaDarkSolitonRatPos hρ0 hρ1 hδ hε).2.2.2)
    (fun hε ↦ hirotaDarkSolitonRatPos_eq_tanhPos ρ k₀ k hε) ξ₀

/-- Global satisfaction of `IsDefocusingAL` by `hirotaDarkSolitonTanhNeg` for all `ξ₀ ∈ ℝ` when
`0 < ρ < 1` and `|hirotaDelta ρ k| < 1`. -/
theorem isDefocusingAL_hirotaDarkSolitonTanhNeg {ρ k₀ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : |hirotaDelta ρ k| < 1) (ξ₀ : ℝ) :
    IsDefocusingAL (hirotaDarkSolitonTanhNeg ρ k₀ k ξ₀) :=
  isDefocusingAL_of_phase_shift (θ := -darkTheta ρ k)
    (fun hε ↦ (isDefocusingAL_hirotaDarkSolitonRatNeg hρ0 hρ1 hδ hε).2.2.2)
    (fun hε n t ↦ by
      rw [hirotaDarkSolitonRatNeg_eq_tanhNeg ρ k₀ k hε n t]
      congr 2; push_cast; ring_nf) ξ₀

/-- Concrete non-vacuity check for the plotted dark-soliton parameters `ρ = 3/5`, `k = 4/5`:
`0 < 3/5 < 1` and `0 < hirotaDelta (3/5) (4/5) < 1`. -/
theorem fig1_darkSoliton_params :
    (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 ∧
      0 < hirotaDelta (3 / 5) (4 / 5) ∧ |hirotaDelta (3 / 5) (4 / 5)| < 1 := by
  have hsqrt : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsh_pos : 0 < Real.sinh (2 / 5 : ℝ) := by
    rw [Real.sinh_eq]; exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) two_pos
  have hem : (3 / 5 : ℝ) ≤ Real.exp (-2 / 5 : ℝ) := by linarith [Real.add_one_le_exp (-2 / 5 : ℝ)]
  have hep : Real.exp (2 / 5 : ℝ) ≤ 5 / 3 := by
    have hp : Real.exp (2 / 5 : ℝ) * Real.exp (-2 / 5 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (2 / 5 : ℝ)]
  have hsh_ub : Real.sinh (2 / 5 : ℝ) ≤ 8 / 15 := by
    rw [Real.sinh_eq, show -(2 / 5 : ℝ) = (-2 / 5 : ℝ) by norm_num]; linarith
  have hδ_eq : hirotaDelta (3 / 5) (4 / 5) = 4 / 3 * Real.sinh (2 / 5 : ℝ) := by
    rw [hirotaDelta_apply, hsqrt]; ring_nf
  have hδ_pos : 0 < hirotaDelta (3 / 5) (4 / 5) := by linarith
  exact ⟨by norm_num, by norm_num, hδ_pos, by rw [abs_of_pos hδ_pos]; linarith⟩

/-- Counterexample for `ξ₀_printed = -(1/2) log ε`: at `ρ = 3/5`, `k₀ = 0`, `k = 4/5`, `ε = exp 2`,
and `(n, t) = (0, 0)`, `‖hirotaDarkSolitonRatPos‖` differs from `‖hirotaDarkSolitonTanhPos‖`
evaluated at `-(1/2) log (exp 2) = -1`. -/
theorem norm_hirotaDarkSolitonRatPos_ne_printedShift :
    ‖hirotaDarkSolitonRatPos (3 / 5) 0 (4 / 5) (Real.exp 2) 0 0‖ ≠
      ‖hirotaDarkSolitonTanhPos (3 / 5) 0 (4 / 5) (-(1 / 2) * Real.log (Real.exp 2)) 0 0‖ := by
  rcases fig1_darkSoliton_params with ⟨_, _, hδ0, hδ1⟩
  rw [hirotaDarkSolitonRatPos_eq_tanhPos (3 / 5) 0 (4 / 5) (Real.exp_pos 2) 0 0, Real.log_exp,
    norm_mul, norm_neg, norm_cexp_I_mul_ofReal, one_mul, show -(1 / 2 : ℝ) * 2 = -1 by norm_num]
  have hcos := (darkTheta_trig (by norm_num) (by norm_num) hδ1.le).1
  have ht_pos : 0 < Real.tanh (1 / 2 : ℝ) := by
    rw [tanh_eq_exp_two_mul]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))) (by positivity)
  have ht_lt : Real.tanh (1 / 2 : ℝ) < Real.tanh 1 := by
    have hf : ∀ x : ℝ, Real.tanh x = 1 - 2 / (1 + Real.exp (2 * x)) := fun x ↦ by
      rw [tanh_eq_exp_two_mul]
      field_simp [(show 0 < 1 + Real.exp (2 * x) by positivity).ne']; ring
    rw [hf (1 / 2), hf 1]
    have he : Real.exp (2 * (1 / 2 : ℝ)) < Real.exp (2 * 1) := Real.exp_lt_exp.mpr (by norm_num)
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2)
      (by positivity : 0 < 1 + Real.exp (2 * (1 / 2 : ℝ)))
      (by linarith : 1 + Real.exp (2 * (1 / 2 : ℝ)) < 1 + Real.exp (2 * 1))]
  have hmul_lt := mul_lt_mul_of_pos_left (show Real.tanh (1 / 2 : ℝ) ^ 2 < Real.tanh 1 ^ 2 by
    nlinarith) (sq_pos_of_pos hδ0)
  have hval : ∀ ξ : ℝ, ‖hirotaDarkSolitonTanhPos (3 / 5) 0 (4 / 5) ξ 0 0‖ ^ 2 =
      (3 / 5 : ℝ) ^ 2 * (Real.sin (darkTheta (3 / 5) (4 / 5)) ^ 2 +
        hirotaDelta (3 / 5) (4 / 5) ^ 2 * Real.tanh (-ξ / 2) ^ 2) := fun ξ ↦ by
    rw [hirotaDarkSolitonTanhPos_apply, norm_mul, norm_planeWaveAL, mul_pow, sq_abs,
      ← Complex.normSq_eq_norm_sq]
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_sub, Complex.normSq_apply, add_re, mul_re,
      I_re, zero_mul, ofReal_re, I_im, one_mul, ofReal_im, sub_self, zero_add, add_im, mul_im,
      add_zero, hcos]; ring
  intro heq; have hsq := congrArg (· ^ 2) heq
  rw [hval (-2), hval (-1), show -(-2 : ℝ) / 2 = 1 by norm_num,
    show -(-1 : ℝ) / 2 = 1 / 2 by norm_num] at hsq
  linarith

/-! ### Section 3: IST–Hirota parameter correspondence and `IsStandardAL 1` verification -/

/-- Parameter correspondence between `z₁ = exp(i α₁)` with `cos α₁ = √(1 - ρ²) cosh(k / 2)` and
the Hirota wavenumber `k`: `(e^{k/2} + e^{-k/2}) / 2 = cosh(k / 2)`, `(z₁ + z₁⁻¹) / 2 = cos α₁`,
`istXiReal ρ z₁ = cosh(k / 2)`, and `istLambda ρ z₁ = exp(-|k| / 2)`. -/
theorem ist_hirota_correspondence {ρ k α₁ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcos : Real.cos α₁ = √(1 - ρ ^ 2) * Real.cosh (k / 2)) :
    let z : ℂ := Complex.exp (I * (α₁ : ℂ))
    (Real.exp (k / 2) + (Real.exp (k / 2))⁻¹) / 2 = Real.cosh (k / 2) ∧
      (z + z⁻¹) / 2 = (Real.cos α₁ : ℂ) ∧ istXiReal ρ z = Real.cosh (k / 2) ∧
      istLambda ρ z = Real.exp (-|k| / 2) := by
  intro z
  have hr0 := (istR_bounds hρ0 hρ1).1
  have hz : ‖z‖ = 1 := norm_cexp_I_mul_ofReal α₁
  have hzre : z.re = istR ρ * Real.cosh (k / 2) := by
    simp only [z, cexp_I_mul_ofReal, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      zero_mul, sub_zero, add_zero, hcos, istR_apply]
  have hsq : z.re ^ 2 - istR ρ ^ 2 = (istR ρ * |Real.sinh (k / 2)|) ^ 2 := by
    rw [hzre, mul_pow, mul_pow, sq_abs]
    linear_combination istR ρ ^ 2 * Real.cosh_sq_sub_sinh_sq (k / 2)
  refine ⟨by rw [Real.cosh_eq, Real.exp_neg], ?_, ?_, ?_⟩
  · rw [(unit_circle_inv_and_sq hz).1, Complex.add_conj, hzre, istR_apply, ← hcos]
    push_cast; ring
  · rw [istXiReal_apply, hzre, mul_div_cancel_left₀ _ hr0.ne']
  · rw [istLambda_apply, hsq, Real.sqrt_sq (by positivity), hzre,
      show (istR ρ * Real.cosh (k / 2) - istR ρ * |Real.sinh (k / 2)|) / istR ρ =
        Real.cosh (k / 2) - |Real.sinh (k / 2)| by field_simp [hr0.ne']]
    rcases le_or_gt 0 k with hk | hk
    · have hsh0 : 0 ≤ Real.sinh (k / 2) := by
        rw [Real.sinh_eq]; exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
          zero_le_two
      rw [abs_of_nonneg hk, abs_of_nonneg hsh0, Real.cosh_eq, Real.sinh_eq, neg_div]
      ring
    · have hsh0 : Real.sinh (k / 2) ≤ 0 := by
        rw [Real.sinh_eq]; exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))) zero_le_two
      rw [abs_of_neg hk, abs_of_nonpos hsh0, Real.cosh_eq, Real.sinh_eq, neg_neg]; ring_nf

/-- For `0 < ρ < 1`, `cosh(k / 2) < 1 / √(1 - ρ²) ↔ |sinh(k / 2)| < ρ / √(1 - ρ²)`. -/
theorem cosh_half_lt_inv_sqrt_iff_abs_sinh {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.cosh (k / 2) < 1 / √(1 - ρ ^ 2) ↔ |Real.sinh (k / 2)| < ρ / √(1 - ρ ^ 2) := by
  rcases istR_bounds hρ0 hρ1 with ⟨hr0, _, hr2⟩
  rw [← istR_apply,
    show Real.cosh (k / 2) < 1 / istR ρ ↔ Real.cosh (k / 2) ^ 2 < (1 / istR ρ) ^ 2 by
      conv_lhs => rw [← abs_of_pos (Real.cosh_pos _), ← abs_of_pos (one_div_pos.mpr hr0),
        ← sq_lt_sq],
    show |Real.sinh (k / 2)| < ρ / istR ρ ↔ Real.sinh (k / 2) ^ 2 < (ρ / istR ρ) ^ 2 by
      conv_lhs => rw [← abs_of_pos (div_pos hρ0 hr0), ← sq_lt_sq],
    div_pow, div_pow, one_pow,
    show Real.cosh (k / 2) ^ 2 = 1 + Real.sinh (k / 2) ^ 2 by
      linear_combination Real.cosh_sq_sub_sinh_sq (k / 2),
    show 1 / istR ρ ^ 2 = 1 + ρ ^ 2 / istR ρ ^ 2 by field_simp [hr0.ne']; linarith]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between `cosh(k / 2) < 1 / √(1 - ρ²)` and `|hirotaDelta ρ k| < 1` (`0 < ρ < 1`). -/
theorem cosh_half_lt_inv_sqrt_iff_abs_hirotaDelta {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.cosh (k / 2) < 1 / √(1 - ρ ^ 2) ↔ |hirotaDelta ρ k| < 1 := by
  have hr0 := (istR_bounds hρ0 hρ1).1
  rw [cosh_half_lt_inv_sqrt_iff_abs_sinh hρ0 hρ1, hirotaDelta_apply, ← istR_apply, abs_mul,
    abs_of_pos (div_pos hr0 hρ0), div_mul_eq_mul_div, div_lt_one hρ0, lt_div_iff₀ hr0, mul_comm]

/-- For `0 < ρ < 1`, `k ≠ 0`, and `cosh(k / 2) < 1 / √(1 - ρ²)`,
`√(1 - ρ²) < √(1 - ρ²) cosh(k / 2) < 1`. -/
theorem istR_mul_cosh_bounds {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk : k ≠ 0)
    (hcosh : Real.cosh (k / 2) < 1 / √(1 - ρ ^ 2)) :
    √(1 - ρ ^ 2) < √(1 - ρ ^ 2) * Real.cosh (k / 2) ∧
      √(1 - ρ ^ 2) * Real.cosh (k / 2) < 1 := by
  have hr0 := (istR_bounds hρ0 hρ1).1
  rw [← istR_apply] at hcosh ⊢
  have hsh_ne : Real.sinh (k / 2) ≠ 0 := by
    rw [Real.sinh_eq, div_ne_zero_iff, sub_ne_zero]
    exact ⟨fun h ↦ div_ne_zero hk two_ne_zero (by linarith [Real.exp_injective h]), two_ne_zero⟩
  have hc_sq : 1 < Real.cosh (k / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (k / 2), sq_pos_of_ne_zero hsh_ne]
  exact ⟨lt_mul_of_one_lt_right hr0 (by nlinarith [Real.cosh_pos (k / 2)]),
    by linarith [(lt_div_iff₀ hr0).mp hcosh]⟩

/-- Counterexample for `cos α₁ > √(1 + ρ²)`: for all `ρ > 0` and `α₁ : ℝ`,
`cos α₁ ≤ 1 < √(1 + ρ²)`. -/
theorem not_cos_gt_sqrt_one_add_sq {ρ : ℝ} (hρ : 0 < ρ) (α₁ : ℝ) :
    ¬ (Real.cos α₁ > √(1 + ρ ^ 2)) := by
  linarith [Real.cos_le_one α₁, Real.sqrt_one ▸
    Real.sqrt_lt_sqrt zero_le_one (show (1 : ℝ) < 1 + ρ ^ 2 by linarith [sq_pos_of_pos hρ])]

/-- The IST single dark soliton `istDarkSoliton ρ θ_plus c₀ z` is an exact global solution of
`IsStandardAL 1` for all `0 < ρ < 1`, `θ_plus ∈ ℝ`, `c₀ > 0`, `‖z‖ = 1`, and `z.re > istR ρ`. -/
theorem isStandardAL_istDarkSoliton {ρ : ℝ} (θ_plus : ℝ) {c₀ : ℝ} {z : ℂ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc₀ : 0 < c₀) (hz : ‖z‖ = 1) (hre : istR ρ < z.re) :
    IsStandardAL 1 (istDarkSoliton ρ θ_plus c₀ z) := by
  rcases istR_bounds hρ0 hρ1 with ⟨hr0, _, hr2⟩
  rcases istLambda_pos_and_lt_one hρ0 hρ1 hz hre with ⟨_, hlam_pos, _, hinv, _, _⟩
  rcases norm_istR_mul_istZetaBar_sub_one hρ0 hρ1 hz hre with ⟨_, _, hshift, hnorm_shift⟩
  have hzb_norm := (norm_istZetaBar hρ0 hρ1 hz hre).2.1
  have hz_sq := (unit_circle_inv_and_sq hz).2
  set lam := istLambda ρ z
  set s := √(z.re ^ 2 - istR ρ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = z.re ^ 2 - istR ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsy_sq : s ^ 2 + z.im ^ 2 = ρ ^ 2 := by linarith
  have hdiff_lam : lam⁻¹ - lam = 2 * s / istR ρ := by rw [hinv]; change _ - (z.re - s) / _ = _; ring
  set k := 2 * Real.log lam
  set σ := 4 * z.im * s
  set ε₀ := lam * c₀ * (lam⁻¹ - lam)
  set α : ℂ := (((z.im ^ 2 - s ^ 2) / ρ ^ 2 : ℝ) : ℂ) - I * ((2 * s * z.im / ρ ^ 2 : ℝ) : ℂ)
  have hd_pos : 0 < lam⁻¹ - lam := by rw [hdiff_lam]; positivity
  have hε₀ : 0 < ε₀ := by positivity
  have hnorm_α : ‖α‖ = 1 := by
    have hns : Complex.normSq α = 1 := by
      simp only [α, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im]; field_simp [hρ0.ne']; nlinarith
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have hsinh_half : Real.sinh (k / 2) = -s / istR ρ := by
    rw [show k / 2 = Real.log lam by simp [k], Real.sinh_eq, Real.exp_log hlam_pos,
      Real.exp_neg, Real.exp_log hlam_pos]; linear_combination -hdiff_lam / 2
  have hL1 : ∀ n t, scalarLinearL1 ρ 0 (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t = 0 := fun n t ↦ by
    rw [(scalarLinear_hirotaExp ρ 0 α k σ n t).1, Real.cos_zero, Real.sin_zero, hsinh_half,
      show 4 * (1 - ρ ^ 2) * (-s / istR ρ) ^ 2 * 1 = 4 * s ^ 2 by rw [← hr2]; field_simp [hr0.ne']]
    apply Complex.ext
    · simp only [α, σ, mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im,
        I_re, I_im, zero_re]
      field_simp [hρ0.ne']
      linear_combination -4 * hirotaExpF1 k (4 * z.im * s) n t * s ^ 2 * hsy_sq
    · simp only [α, σ, mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im,
        I_re, I_im, zero_im]
      field_simp [hρ0.ne']
      linear_combination -4 * hirotaExpF1 k (4 * z.im * s) n t * s * z.im * hsy_sq
  have hL2 : ∀ n t, scalarLinearL2 ρ (hirotaExpG1 α k σ) (hirotaExpF1 k σ) n t = 0 := fun n t ↦ by
    rw [(scalarLinear_hirotaExp ρ 0 α k σ n t).2, hsinh_half, ← hr2]
    simp only [α, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    field_simp [hρ0.ne', hr0.ne']; linear_combination -2 * hirotaExpF1 k σ n t * hsy_sq
  have hc_phase : ‖Complex.exp (-I * (θ_plus : ℂ))‖ = 1 := by
    rw [show -I * (θ_plus : ℂ) = I * ((-θ_plus : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_I_mul_ofReal]
  set qConj : ℤ → ℝ → ℂ := fun n t ↦ starRingEnd ℂ (istDarkSoliton ρ θ_plus c₀ z n t)
  have hp_eq : (fun n t ↦ Complex.exp (-I * (θ_plus : ℂ)) *
      scalarHirotaAnsatz ρ 0 (fun m τ ↦ 1 + (ε₀ : ℂ) * hirotaExpG1 α k σ m τ)
        (fun m τ ↦ 1 + ε₀ * hirotaExpF1 k σ m τ) n t) =
      fun n t ↦ qConj n t * Complex.exp (2 * I * (t : ℂ)) := by
    ext n t
    have hzpow : lam ^ (2 * n) = Real.exp (k * (n : ℝ)) := by
      rw [← Real.exp_log (zpow_pos hlam_pos _), Real.log_zpow]
      congr 1; push_cast; simp only [k]; ring
    have hE : ‖istZetaBar ρ z‖ * istRegWeight ρ c₀ z t * lam ^ (2 * n) =
        ε₀ * hirotaExpF1 k σ n t := by
      rw [hzb_norm, istRegWeight_apply]; change lam * (c₀ * Real.exp (-4 * t * z.im * s) *
        (lam⁻¹ - lam)) * lam ^ (2 * n) = ε₀ * hirotaExpF1 k σ n t
      rw [hzpow, hirotaExpF1_apply, show lam * (c₀ * Real.exp (-4 * t * z.im * s) *
        (lam⁻¹ - lam)) * Real.exp (k * (n : ℝ)) =
        ε₀ * (Real.exp (-4 * t * z.im * s) * Real.exp (k * (n : ℝ))) by simp only [ε₀]; ring,
        ← Real.exp_add]; congr 2; simp only [σ]; ring
    have hphi : (istZetaBar ρ z - (istR ρ : ℂ)) / (‖istZetaBar ρ z - (istR ρ : ℂ)‖ : ℂ) =
        ((-s / ρ : ℝ) : ℂ) - I * ((z.im / ρ : ℝ) : ℂ) := by
      rw [hnorm_shift, hshift]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hlam_pos.ne', Complex.ofReal_ne_zero.mpr hρ0.ne']
    have hcoeff : ((istR ρ * ρ⁻¹ * (1 - ‖istZetaBar ρ z‖ ^ 2) * istRegWeight ρ c₀ z t *
          lam ^ (2 * n) : ℝ) : ℂ) *
        ((istZetaBar ρ z - (istR ρ : ℂ)) / (‖istZetaBar ρ z - (istR ρ : ℂ)‖ : ℂ)) =
        (ε₀ : ℂ) * (α - 1) * (hirotaExpF1 k σ n t : ℂ) := by
      have hreal : istR ρ * ρ⁻¹ * (1 - ‖istZetaBar ρ z‖ ^ 2) * istRegWeight ρ c₀ z t *
          lam ^ (2 * n) = (2 * s / ρ) * (ε₀ * hirotaExpF1 k σ n t) := by
        rw [← hE, hzb_norm, show 1 - lam ^ 2 = lam * (lam⁻¹ - lam) by field_simp [hlam_pos.ne'],
          show istR ρ * ρ⁻¹ * (lam * (lam⁻¹ - lam)) * istRegWeight ρ c₀ z t * lam ^ (2 * n) =
            (istR ρ * ρ⁻¹ * (lam⁻¹ - lam)) * (lam * istRegWeight ρ c₀ z t * lam ^ (2 * n)) by ring,
          hdiff_lam]; field_simp [hr0.ne', hρ0.ne']
      rw [hreal, hphi]
      apply Complex.ext <;>
        simp only [α, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, one_re,
          one_im]
      · field_simp [hρ0.ne']; linear_combination -ε₀ * hirotaExpF1 k σ n t * hsy_sq
      · field_simp [hρ0.ne']; ring
    have hden_eq : (istDarkDenom ρ c₀ z n t : ℂ) = ((1 + ε₀ * hirotaExpF1 k σ n t : ℝ) : ℂ) := by
      rw [istDarkDenom_apply, hE]
    have hden_ne : ((1 + ε₀ * hirotaExpF1 k σ n t : ℝ) : ℂ) ≠ 0 :=
      hden_eq ▸ Complex.ofReal_ne_zero.mpr (istDarkDenom_pos hρ0 hρ1 hc₀ hz hre n t).ne'
    have hrat : 1 + ((istR ρ * ρ⁻¹ * (1 - ‖istZetaBar ρ z‖ ^ 2) * istRegWeight ρ c₀ z t *
          lam ^ (2 * n) : ℝ) : ℂ) *
        ((istZetaBar ρ z - (istR ρ : ℂ)) / (‖istZetaBar ρ z - (istR ρ : ℂ)‖ : ℂ)) /
        (istDarkDenom ρ c₀ z n t : ℂ) =
        (1 + (ε₀ : ℂ) * hirotaExpG1 α k σ n t) / ((1 + ε₀ * hirotaExpF1 k σ n t : ℝ) : ℂ) := by
      rw [hcoeff, hden_eq, hirotaExpG1_apply]; field_simp [hden_ne]; push_cast; ring
    have hpw : Complex.exp (-I * (θ_plus : ℂ)) * planeWaveAL ρ 0 n t =
        (ρ : ℂ) * Complex.exp (-I * (θ_plus : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
          Complex.exp (2 * I * (t : ℂ)) := by
      rw [planeWaveAL_apply, planeWaveDispersion_apply, Real.cos_zero, mul_left_comm,
        ← Complex.exp_add, mul_assoc (ρ : ℂ), ← Complex.exp_add]; congr 2; push_cast; ring
    have hqc : qConj n t = (ρ : ℂ) * Complex.exp (-I * (θ_plus : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))
        * (1 + ((istR ρ * ρ⁻¹ * (1 - ‖istZetaBar ρ z‖ ^ 2) * istRegWeight ρ c₀ z t *
            lam ^ (2 * n) : ℝ) : ℂ) *
          ((istZetaBar ρ z - (istR ρ : ℂ)) / (‖istZetaBar ρ z - (istR ρ : ℂ)‖ : ℂ)) /
          (istDarkDenom ρ c₀ z n t : ℂ)) := by
      simp only [qConj, istDarkSoliton_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, lam]
    rw [scalarHirotaAnsatz_apply, hqc, hrat, ← mul_assoc, hpw]; ring
  have hp_def := hp_eq ▸ isDefocusingAL_const_mul hc_phase
    (isDefocusingAL_one_exp hε₀ hnorm_α hL1 hL2).2.2.2
  have hstd := (isStandardAL_one_gauge_iff _).mpr ((isPrintedSignAL_conj_iff _).mpr hp_def)
  have hcancel : (fun n t ↦ starRingEnd ℂ (qConj n t * Complex.exp (2 * I * (t : ℂ))) *
      Complex.exp (2 * I * (t : ℂ))) = istDarkSoliton ρ θ_plus c₀ z := by
    ext n t; simp only [qConj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have h1 :
        starRingEnd ℂ (Complex.exp (2 * I * (t : ℂ))) * Complex.exp (2 * I * (t : ℂ)) = 1 := by
      rw [← Complex.exp_conj]; simp only [map_mul, map_ofNat, conj_I, conj_ofReal]
      rw [← Complex.exp_add, show 2 * -I * (t : ℂ) + 2 * I * (t : ℂ) = 0 by ring, Complex.exp_zero]
    rw [mul_assoc, h1, mul_one]
  exact hcancel ▸ hstd

end Papers.arxiv_2606_05123

end

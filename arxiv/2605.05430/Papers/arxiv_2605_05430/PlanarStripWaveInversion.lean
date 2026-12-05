module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarStripDirichletInversion

/-!
# Strip Exit Density `w`-Integral Representations (`\label{inegrep}`, `L578–600`)

Establishes the improper `b → 1⁻` `w`-integral representations (`\label{inegrep}`, `L578–600`) for
`u₁`, `u₃*`, `u₀`, and `u₂` (both on `z ≠ x` and at the jump midpoint `z = x` for `j = 0, 2`) from
the Dirichlet improper Fourier inversion limits in `PlanarStripDirichletInversion`, together with
the combined `u₃` singular-atom plus continuous `w`-integral formula (`L580–584`).

## Main declarations

* `stripWaveIntegrand0`, `stripWaveIntegrand2`, `stripWaveInv_pullback_stripFourierU0`,
  `stripWaveInv_pullback_stripFourierU2`.
* `tendsto_stripLowerDensity1_w_integral_nhdsLT_one`,
  `tendsto_stripLowerDensity3Cont_w_integral_nhdsLT_one`,
  `tendsto_stripFourierU0_w_integral_nhdsLT_one`,
  `tendsto_stripFourierU0_w_integral_nhdsLT_one_at_jump`,
  `tendsto_stripFourierU2_w_integral_nhdsLT_one`,
  `tendsto_stripFourierU2_w_integral_nhdsLT_one_at_jump`.
* `one_sub_exp_mul_stripLowerDensity3Cont_eq_w_integral`,
  `planarStripLowerExitMeasure_three_real_apply_eq_w_integral`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_w_integral_three`.

## Source correspondence

Formalizes Section 4 (`\label{inegrep}`, `L578–600`) of `arXiv:2605.05430`:
* `u₁` (`L578`): `tendsto_stripLowerDensity1_w_integral_nhdsLT_one`.
* `u₃` and `u₃*` (`L580–590`): `tendsto_stripLowerDensity3Cont_w_integral_nhdsLT_one`,
  `one_sub_exp_mul_stripLowerDensity3Cont_eq_w_integral`,
  `planarStripLowerExitMeasure_three_real_apply_eq_w_integral`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_w_integral_three`.
* `u₀` (`L593–595`) and `u₂` (`L598–600`): `stripWaveIntegrand0`, `stripWaveIntegrand2`,
  `tendsto_stripFourierU0_w_integral_nhdsLT_one`,
  `tendsto_stripFourierU0_w_integral_nhdsLT_one_at_jump`,
  `tendsto_stripFourierU2_w_integral_nhdsLT_one`,
  `tendsto_stripFourierU2_w_integral_nhdsLT_one_at_jump`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section StripWaveInversion

/-- Explicit `w`-integral integrand for `u₀(x, y; z)` (`L593–595`), before the `1 / π` factor. -/
@[expose] def stripWaveIntegrand0 (L c lam x y z w : ℝ) : ℝ :=
  (lam / c) *
    ((Real.sqrt (1 - w ^ 2) *
        Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) +
      w * Real.sin ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2)))) / (1 - w ^ 2)) *
    (((1 + w) * Real.exp (lam * (L - y) / c * w) -
        (1 - w) * Real.exp (-(lam * (L - y) / c * w))) /
      ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))))

theorem stripWaveIntegrand0_def (L c lam x y z w : ℝ) :
    stripWaveIntegrand0 L c lam x y z w =
      (lam / c) *
        ((Real.sqrt (1 - w ^ 2) *
            Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) +
          w * Real.sin ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2)))) / (1 - w ^ 2)) *
        (((1 + w) * Real.exp (lam * (L - y) / c * w) -
            (1 - w) * Real.exp (-(lam * (L - y) / c * w))) /
          ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
            (1 - w) ^ 2 * Real.exp (-(lam * L / c * w)))) := rfl

/-- Explicit `w`-integral integrand for `u₂(x, y; z)` (`L598–600`), before the `1 / π` factor. -/
@[expose] def stripWaveIntegrand2 (L c lam x y z w : ℝ) : ℝ :=
  (lam / c) *
    ((Real.sqrt (1 - w ^ 2) *
        Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) -
      w * Real.sin ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2)))) / (1 - w ^ 2)) *
    (((1 + w) * Real.exp (lam * (L - y) / c * w) -
        (1 - w) * Real.exp (-(lam * (L - y) / c * w))) /
      ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))))

theorem stripWaveIntegrand2_def (L c lam x y z w : ℝ) :
    stripWaveIntegrand2 L c lam x y z w =
      (lam / c) *
        ((Real.sqrt (1 - w ^ 2) *
            Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) -
          w * Real.sin ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2)))) / (1 - w ^ 2)) *
        (((1 + w) * Real.exp (lam * (L - y) / c * w) -
            (1 - w) * Real.exp (-(lam * (L - y) / c * w))) /
          ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
            (1 - w) ^ 2 * Real.exp (-(lam * L / c * w)))) := rfl

private lemma stripFourierU1_add_U3_wave {L c lam y z w : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    stripFourierU1 L c lam (stripWaveInv c lam w) y z +
        stripFourierU3 L c lam (stripWaveInv c lam w) y z =
      Complex.exp (Complex.I * stripWaveInv c lam w * z) *
        ((2 * ((1 + w) * Real.exp (lam * (L - y) / c * w) -
            (1 - w) * Real.exp (-(lam * (L - y) / c * w))) /
          ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
            (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) : ℝ) : ℂ) := by
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  let α := stripWaveInv c lam w
  have hα_ne : α ≠ 0 := (div_pos (mul_pos hlam hw.1) (mul_pos hc hsq)).ne'
  obtain ⟨_, hθ_eq, hAPlus_eq, hAMinus_eq, hD_eq, _⟩ :=
    stripWaveInv_params (L := L) (x := 0) (z := z) hc hlam hw
  rw [stripFourierU1_of_ne_zero hα_ne, stripFourierU3_of_ne_zero hα_ne]
  have h2sinh : 2 * Real.sinh (stripFourierRate c lam α * (L - y)) =
      Real.exp (lam * (L - y) / c * w) - Real.exp (-(lam * (L - y) / c * w)) := by
    rw [hθ_eq, show lam / c * w * (L - y) = lam * (L - y) / c * w by ring, Real.sinh_eq]; ring
  have hsum_real : 2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) /
        stripFourierDenom L c lam α +
      (stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
        stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) /
        stripFourierDenom L c lam α =
      2 * ((1 + w) * Real.exp (lam * (L - y) / c * w) -
          (1 - w) * Real.exp (-(lam * (L - y) / c * w))) /
        ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
          (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) := by
    rw [← add_div, show 2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) =
        lam ^ 2 * (2 * Real.sinh (stripFourierRate c lam α * (L - y))) by ring,
      h2sinh, hθ_eq, hAPlus_eq, hAMinus_eq, hD_eq,
      show lam / c * w * (L - y) = lam * (L - y) / c * w by ring,
      show -(lam / c * w) * (L - y) = -(lam * (L - y) / c * w) by ring]
    have hfac : lam ^ 2 / (1 - w ^ 2) ≠ 0 := by positivity
    rw [show lam ^ 2 * (Real.exp (lam * (L - y) / c * w) - Real.exp (-(lam * (L - y) / c * w))) +
        (lam ^ 2 / (1 - w ^ 2) * (1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
          lam ^ 2 / (1 - w ^ 2) * (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) =
        (lam ^ 2 / (1 - w ^ 2)) *
          (2 * ((1 + w) * Real.exp (lam * (L - y) / c * w) -
            (1 - w) * Real.exp (-(lam * (L - y) / c * w)))) by
      field_simp [h1w.ne']; ring]
    exact mul_div_mul_left _ _ hfac
  calc ((2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) /
          stripFourierDenom L c lam α : ℝ) : ℂ) * Complex.exp (Complex.I * α * z) +
        Complex.exp (Complex.I * α * z) *
          (((stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
            stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) /
            stripFourierDenom L c lam α : ℝ) : ℂ)
      = Complex.exp (Complex.I * α * z) *
          (((2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) /
            stripFourierDenom L c lam α +
            (stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
              stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) /
              stripFourierDenom L c lam α : ℝ) : ℂ)) := by
          push_cast; ring
    _ = _ := by rw [hsum_real]

private lemma expFactor_conj_wave {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    ((Real.sqrt (1 - w ^ 2) : ℂ) - Complex.I * w) *
        ((Real.sqrt (1 - w ^ 2) : ℂ) + Complex.I * w) = 1 := by
  have h1w : 0 ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq_c : ((Real.sqrt (1 - w ^ 2) : ℝ) : ℂ) ^ 2 = ((1 - w ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt h1w
  calc ((Real.sqrt (1 - w ^ 2) : ℂ) - Complex.I * w) *
        ((Real.sqrt (1 - w ^ 2) : ℂ) + Complex.I * w)
      = (Real.sqrt (1 - w ^ 2) : ℂ) ^ 2 - Complex.I ^ 2 * (w : ℂ) ^ 2 := by ring
    _ = ((1 - w ^ 2 : ℝ) : ℂ) - (-1) * (w : ℂ) ^ 2 := by rw [hsq_c, Complex.I_sq]
    _ = 1 := by push_cast; ring

private lemma expFactor_plus_wave {c lam w : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * stripWaveInv c lam w)) =
      ((Real.sqrt (1 - w ^ 2) / 2 : ℝ) : ℂ) *
        ((Real.sqrt (1 - w ^ 2) : ℂ) - Complex.I * w) := by
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  have hs_ne : (Real.sqrt (1 - w ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hne : (2 * ((lam : ℂ) + Complex.I * c * stripWaveInv c lam w)) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  rw [div_eq_iff hne, stripWaveInv_def]
  calc (lam : ℂ)
      = (lam : ℂ) * (((Real.sqrt (1 - w ^ 2) : ℂ) - Complex.I * w) *
          ((Real.sqrt (1 - w ^ 2) : ℂ) + Complex.I * w)) := by
          rw [expFactor_conj_wave hw, mul_one]
    _ = ((Real.sqrt (1 - w ^ 2) / 2 : ℝ) : ℂ) *
          ((Real.sqrt (1 - w ^ 2) : ℂ) - Complex.I * w) *
          (2 * ((lam : ℂ) + Complex.I * c *
            ((lam * w / (c * Real.sqrt (1 - w ^ 2)) : ℝ) : ℂ))) := by
          push_cast; field_simp [hc_ne, hs_ne]

private lemma expFactor_minus_wave {c lam w : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * stripWaveInv c lam w)) =
      ((Real.sqrt (1 - w ^ 2) / 2 : ℝ) : ℂ) *
        ((Real.sqrt (1 - w ^ 2) : ℂ) + Complex.I * w) := by
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  have hs_ne : (Real.sqrt (1 - w ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hne : (2 * ((lam : ℂ) - Complex.I * c * stripWaveInv c lam w)) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  rw [div_eq_iff hne, stripWaveInv_def]
  calc (lam : ℂ)
      = (lam : ℂ) * (((Real.sqrt (1 - w ^ 2) : ℂ) - Complex.I * w) *
          ((Real.sqrt (1 - w ^ 2) : ℂ) + Complex.I * w)) := by
          rw [expFactor_conj_wave hw, mul_one]
    _ = ((Real.sqrt (1 - w ^ 2) / 2 : ℝ) : ℂ) *
          ((Real.sqrt (1 - w ^ 2) : ℂ) + Complex.I * w) *
          (2 * ((lam : ℂ) - Complex.I * c *
            ((lam * w / (c * Real.sqrt (1 - w ^ 2)) : ℝ) : ℂ))) := by
          push_cast; field_simp [hc_ne, hs_ne]

private lemma re_sqrt_signed_I_mul_cexp {L c lam x z w s fac : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (Complex.exp (-Complex.I * stripWaveInv c lam w * x) *
        ((((Real.sqrt (1 - w ^ 2) / 2 : ℝ) : ℂ) *
            ((Real.sqrt (1 - w ^ 2) : ℂ) + (s : ℂ) * Complex.I * w)) *
          (Complex.exp (Complex.I * stripWaveInv c lam w * z) * (fac : ℂ)))).re =
      (Real.sqrt (1 - w ^ 2) / 2) *
        (Real.sqrt (1 - w ^ 2) *
            Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) -
          s * w * Real.sin ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2)))) * fac := by
  let α := stripWaveInv c lam w
  obtain ⟨_, _, _, _, _, hexp_eq⟩ := stripWaveInv_params (L := L) (x := x) (z := z) hc hlam hw
  rw [show Complex.exp (-Complex.I * α * x) *
      ((((Real.sqrt (1 - w ^ 2) / 2 : ℝ) : ℂ) *
          ((Real.sqrt (1 - w ^ 2) : ℂ) + (s : ℂ) * Complex.I * w)) *
        (Complex.exp (Complex.I * α * z) * (fac : ℂ))) =
      (((Real.sqrt (1 - w ^ 2) / 2 : ℝ) * fac : ℝ) : ℂ) *
        (((Real.sqrt (1 - w ^ 2) : ℂ) + (s : ℂ) * Complex.I * w) *
          (Complex.exp (-Complex.I * α * x) * Complex.exp (Complex.I * α * z))) by
      push_cast; ring,
    hexp_eq, Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Pointwise change-of-variables pullback for `ũ₀` (`L593–595`). -/
theorem stripWaveInv_pullback_stripFourierU0 {L c lam x y z w : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (lam / (c * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) *
        (Complex.exp (-Complex.I * stripWaveInv c lam w * x) *
          stripFourierU0 L c lam (stripWaveInv c lam w) y z).re =
      stripWaveIntegrand0 L c lam x y z w := by
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  rw [stripFourierU0_def, stripFourierU1_add_U3_wave hc hlam hw, expFactor_plus_wave hc hlam hw]
  have hre := re_sqrt_signed_I_mul_cexp (L := L) (x := x) (z := z) (s := -1)
    (fac := 2 * ((1 + w) * Real.exp (lam * (L - y) / c * w) -
        (1 - w) * Real.exp (-(lam * (L - y) / c * w))) /
      ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * L / c * w)))) hc hlam hw
  rw [show ((Real.sqrt (1 - w ^ 2) : ℂ) + (-1 : ℝ) * Complex.I * w) =
      (Real.sqrt (1 - w ^ 2) : ℂ) - Complex.I * w by push_cast; ring] at hre
  rw [hre, stripWaveIntegrand0_def]
  field_simp [hc.ne', h1w.ne', hsq.ne']; ring

/-- Pointwise change-of-variables pullback for `ũ₂` (`L598–600`). -/
theorem stripWaveInv_pullback_stripFourierU2 {L c lam x y z w : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (lam / (c * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) *
        (Complex.exp (-Complex.I * stripWaveInv c lam w * x) *
          stripFourierU2 L c lam (stripWaveInv c lam w) y z).re =
      stripWaveIntegrand2 L c lam x y z w := by
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  rw [stripFourierU2_def, stripFourierU1_add_U3_wave hc hlam hw, expFactor_minus_wave hc hlam hw]
  have hre := re_sqrt_signed_I_mul_cexp (L := L) (x := x) (z := z) (s := 1)
    (fac := 2 * ((1 + w) * Real.exp (lam * (L - y) / c * w) -
        (1 - w) * Real.exp (-(lam * (L - y) / c * w))) /
      ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * L / c * w)))) hc hlam hw
  rw [show ((Real.sqrt (1 - w ^ 2) : ℂ) + (1 : ℝ) * Complex.I * w) =
      (Real.sqrt (1 - w ^ 2) : ℂ) + Complex.I * w by push_cast; ring] at hre
  rw [hre, stripWaveIntegrand2_def]
  field_simp [hc.ne', h1w.ne', hsq.ne']

private lemma stripWaveInv_pullback_stripFourierU1 {L c lam x y z w : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (lam / (c * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) *
        (Complex.exp (-Complex.I * stripWaveInv c lam w * x) *
          stripFourierU1 L c lam (stripWaveInv c lam w) y z).re =
      (2 * lam / c) *
        (Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
          Real.sinh (lam * (L - y) / c * w) /
          ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
            (1 - w) ^ 2 * Real.exp (-(lam * L / c * w)))) /
        Real.sqrt (1 - w ^ 2) := by
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  obtain ⟨_, hθ_eq, _, _, hD_eq, hexp_eq⟩ := stripWaveInv_params (L := L) (x := x) (z := z)
    hc hlam hw
  let α := stripWaveInv c lam w
  have hα_ne : α ≠ 0 := (div_pos (mul_pos hlam hw.1) (mul_pos hc hsq)).ne'
  have hprod : Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z =
      ((2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) /
          stripFourierDenom L c lam α : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * α * x) * Complex.exp (Complex.I * α * z)) := by
    rw [stripFourierU1_of_ne_zero hα_ne]; ring
  have hre : (Complex.exp (-Complex.I * α * x) * stripFourierU1 L c lam α y z).re =
      (2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y)) /
        stripFourierDenom L c lam α) *
        Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) := by
    rw [hprod, hexp_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im]; ring
  rw [hre, hθ_eq, hD_eq, show lam / c * w * (L - y) = lam * (L - y) / c * w by ring]
  field_simp [hc.ne', hlam.ne', h1w.ne', hsq.ne']

private lemma stripWaveInv_pullback_stripFourierU3Cont {L c lam x y z w : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (lam / (c * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) *
        (Complex.exp (-Complex.I * stripWaveInv c lam w * x) *
          stripFourierU3Cont L c lam (stripWaveInv c lam w) y z).re =
      (lam / (c * (1 - Real.exp (-(lam * y / c))))) *
        Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
        (((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
            (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
          ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
            (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) -
          Real.exp (-(lam * y / c))) /
        ((1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) := by
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w
  obtain ⟨_, hθ_eq, hAPlus_eq, hAMinus_eq, hD_eq, hexp_eq⟩ :=
    stripWaveInv_params (L := L) (x := x) (z := z) hc hlam hw
  let α := stripWaveInv c lam w
  have hα_ne : α ≠ 0 := (div_pos (mul_pos hlam hw.1) (mul_pos hc hsq)).ne'
  have hprod : Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z =
      (Complex.exp (-Complex.I * α * x) * Complex.exp (Complex.I * α * z)) *
        ((((stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
            stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) /
          stripFourierDenom L c lam α - Real.exp (-(lam * y / c))) /
          (1 - Real.exp (-(lam * y / c))) : ℝ) : ℂ) := by
    rw [stripFourierU3Cont_def, stripFourierU3_of_ne_zero hα_ne,
      show -(lam * y) / c = -(lam * y / c) by ring]
    push_cast; ring
  have hre : (Complex.exp (-Complex.I * α * x) * stripFourierU3Cont L c lam α y z).re =
      Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
        (((stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * (L - y)) -
            stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * (L - y))) /
          stripFourierDenom L c lam α - Real.exp (-(lam * y / c))) /
          (1 - Real.exp (-(lam * y / c)))) := by
    rw [hprod, hexp_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im]; ring
  rw [hre, hθ_eq, hAPlus_eq, hAMinus_eq, hD_eq,
    show lam / c * w * (L - y) = lam * (L - y) / c * w by ring,
    show -(lam / c * w) * (L - y) = -(lam * (L - y) / c * w) by ring]
  have hfac : lam ^ 2 / (1 - w ^ 2) ≠ 0 := by positivity
  have hfrac : (lam ^ 2 / (1 - w ^ 2) * (1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
      lam ^ 2 / (1 - w ^ 2) * (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
      (lam ^ 2 / (1 - w ^ 2) * ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * L / c * w)))) =
      ((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
      ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
        (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) := by
    rw [show lam ^ 2 / (1 - w ^ 2) * (1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
        lam ^ 2 / (1 - w ^ 2) * (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w)) =
        lam ^ 2 / (1 - w ^ 2) * ((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
          (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) by ring]
    exact mul_div_mul_left _ _ hfac
  rw [hfrac]; field_simp [hc.ne', h1w.ne', hsq.ne']

private lemma tendsto_w_integral_of_Ioo_inversion {c lam d : ℝ} {F G : ℝ → ℝ}
    (hc : 0 < c) (hlam : 0 < lam)
    (hinv : Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * ∫ α in Set.Ioo (0 : ℝ) R, F α) atTop (𝓝 d))
    (hpull : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      (lam / (c * (1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) * F (stripWaveInv c lam w) = G w) :
    Tendsto (fun b : ℝ ↦ Real.pi⁻¹ * ∫ w in Set.Ioo (0 : ℝ) b, G w) (𝓝[<] 1) (𝓝 d) := by
  have hlim := hinv.comp (tendsto_stripWaveInv_nhdsLT_one hc hlam)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb
  dsimp only [Function.comp_def]
  rw [integral_Ioo_stripWaveInv_subst hc hlam hb]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ hpull w ⟨hw.1, hw.2.trans hb.2⟩

/-- Truncated improper `w`-integral convergence for `u₁(x, y; z)` (`\label{inegrep}`, `L578`) as
`b → 1⁻`. -/
theorem tendsto_stripLowerDensity1_w_integral_nhdsLT_one {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) (z : ℝ) :
    Tendsto (fun b : ℝ ↦ Real.pi⁻¹ * ∫ w in Set.Ioo (0 : ℝ) b,
        (2 * lam / c) *
          (Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
            Real.sinh (lam * (L - y) / c * w) /
            ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * L / c * w)))) /
          Real.sqrt (1 - w ^ 2))
      (𝓝[<] 1) (𝓝 (stripLowerDensity1 L c lam x y z)) :=
  tendsto_w_integral_of_Ioo_inversion hc hlam
    (tendsto_stripFourierU1_inversion_Ioo_atTop hL hc hlam x (Set.Ioo_subset_Icc_self hy) z)
    (fun _ hw ↦ stripWaveInv_pullback_stripFourierU1 hc hlam hw)

/-- Truncated improper `w`-integral convergence for `u₃*(x, y; z)` (`\label{inegrep}`, `L586–590`)
as `b → 1⁻`. -/
theorem tendsto_stripLowerDensity3Cont_w_integral_nhdsLT_one {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) (z : ℝ) :
    Tendsto (fun b : ℝ ↦ Real.pi⁻¹ * ∫ w in Set.Ioo (0 : ℝ) b,
        (lam / (c * (1 - Real.exp (-(lam * y / c))))) *
          Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
          (((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
            ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) -
            Real.exp (-(lam * y / c))) /
          ((1 - w ^ 2) * Real.sqrt (1 - w ^ 2)))
      (𝓝[<] 1) (𝓝 (stripLowerDensity3Cont L c lam x y z)) :=
  tendsto_w_integral_of_Ioo_inversion hc hlam
    (tendsto_stripFourierU3Cont_inversion_Ioo_atTop hc hlam x hy.1 hy.2.le z)
    (fun _ hw ↦ stripWaveInv_pullback_stripFourierU3Cont hc hlam hw)

/-- Improper `w`-integral representation for `u₀(x, y; z)` (`L593–595`) away from the jump
`z ≠ x`: `π⁻¹ ∫_0^b stripWaveIntegrand0 dw → stripLowerDensity0` as `b → 1⁻`. -/
theorem tendsto_stripFourierU0_w_integral_nhdsLT_one {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) {z : ℝ} (hz : z ≠ x) :
    Tendsto (fun b : ℝ ↦ Real.pi⁻¹ * ∫ w in Set.Ioo (0 : ℝ) b,
        stripWaveIntegrand0 L c lam x y z w)
      (𝓝[<] 1) (𝓝 (stripLowerDensity0 L c lam x y z)) :=
  tendsto_w_integral_of_Ioo_inversion hc hlam
    (tendsto_stripFourierU0_inversion_Ioo_atTop hL hc hlam x hy hz)
    (fun _ hw ↦ stripWaveInv_pullback_stripFourierU0 hc hlam hw)

/-- Improper `w`-integral convergence for `u₀` at the jump discontinuity `z = x` (`L593–595`). -/
theorem tendsto_stripFourierU0_w_integral_nhdsLT_one_at_jump {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    Tendsto (fun b : ℝ ↦ Real.pi⁻¹ * ∫ w in Set.Ioo (0 : ℝ) b,
        stripWaveIntegrand0 L c lam x y x w)
      (𝓝[<] 1)
      (𝓝 (stripLowerSmoothDensity0 L c lam x y x +
        (lam / (4 * c)) * Real.exp (-(lam * y) / c))) :=
  tendsto_w_integral_of_Ioo_inversion hc hlam
    (tendsto_stripFourierU0_inversion_Ioo_at_jump hL hc hlam x hy)
    (fun _ hw ↦ stripWaveInv_pullback_stripFourierU0 hc hlam hw)

/-- Improper `w`-integral representation for `u₂(x, y; z)` (`L598–600`) away from the jump
`z ≠ x`: `π⁻¹ ∫_0^b stripWaveIntegrand2 dw → stripLowerDensity2` as `b → 1⁻`. -/
theorem tendsto_stripFourierU2_w_integral_nhdsLT_one {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) {z : ℝ} (hz : z ≠ x) :
    Tendsto (fun b : ℝ ↦ Real.pi⁻¹ * ∫ w in Set.Ioo (0 : ℝ) b,
        stripWaveIntegrand2 L c lam x y z w)
      (𝓝[<] 1) (𝓝 (stripLowerDensity2 L c lam x y z)) :=
  tendsto_w_integral_of_Ioo_inversion hc hlam
    (tendsto_stripFourierU2_inversion_Ioo_atTop hL hc hlam x hy hz)
    (fun _ hw ↦ stripWaveInv_pullback_stripFourierU2 hc hlam hw)

/-- Improper `w`-integral convergence for `u₂` at the jump discontinuity `z = x` (`L598–600`). -/
theorem tendsto_stripFourierU2_w_integral_nhdsLT_one_at_jump {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    Tendsto (fun b : ℝ ↦ Real.pi⁻¹ * ∫ w in Set.Ioo (0 : ℝ) b,
        stripWaveIntegrand2 L c lam x y x w)
      (𝓝[<] 1)
      (𝓝 (stripLowerSmoothDensity2 L c lam x y x +
        (lam / (4 * c)) * Real.exp (-(lam * y) / c))) :=
  tendsto_w_integral_of_Ioo_inversion hc hlam
    (tendsto_stripFourierU2_inversion_Ioo_at_jump hL hc hlam x hy)
    (fun _ hw ↦ stripWaveInv_pullback_stripFourierU2 hc hlam hw)

/-- Combined continuous-part `w`-integral formula for `u₃(x, y; z)` (`L580–584`):
`(1 - exp(-λy/c)) u₃*(x, y; z)` matches `L582–584`. -/
theorem one_sub_exp_mul_stripLowerDensity3Cont_eq_w_integral {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) (z : ℝ) :
    (1 - Real.exp (-(lam * y) / c)) * stripLowerDensity3Cont L c lam x y z =
      (lam / (c * Real.pi)) * ∫ w in Set.Ioo (0 : ℝ) 1,
        Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
          (((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
            ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) -
            Real.exp (-(lam * y / c))) /
          ((1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) := by
  have hqy_ne : 1 - Real.exp (-(lam * y / c)) ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, Real.exp_eq_one_iff]
    exact neg_ne_zero.mpr (div_pos (mul_pos hlam hy.1) hc).ne'
  rw [stripLowerDensity3Cont_eq_w_integral hc hlam hy, show -(lam * y) / c = -(lam * y / c) by ring]
  have hfactor : ∀ w : ℝ,
      (lam / (c * (1 - Real.exp (-(lam * y / c))))) *
          Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
          (((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
            ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
              (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) -
            Real.exp (-(lam * y / c))) /
          ((1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) =
        (lam / (c * (1 - Real.exp (-(lam * y / c))))) *
          (Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
            (((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
                (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
              ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
                (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) -
              Real.exp (-(lam * y / c))) /
            ((1 - w ^ 2) * Real.sqrt (1 - w ^ 2))) := by
    intro w; ring
  simp_rw [hfactor, integral_const_mul]
  have hscal : (1 - Real.exp (-(lam * y / c))) * Real.pi⁻¹ *
      (lam / (c * (1 - Real.exp (-(lam * y / c))))) = lam / (c * Real.pi) := by
    field_simp [hqy_ne, hc.ne', Real.pi_ne_zero]
  rw [← mul_assoc, ← mul_assoc, hscal]

/-- Explicit measure evaluation matching `L580–584`:
`u₃(x, y; B) = 1_{x ∈ B} exp(-λy/c) + ∫_{z ∈ B} (L582–584 w-integral) dz`. -/
theorem planarStripLowerExitMeasure_three_real_apply_eq_w_integral {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) {B : Set ℝ} (hB : MeasurableSet B) :
    (planarStripLowerExitMeasure L c lam x y 3).real B =
      B.indicator (fun _ ↦ Real.exp (-(lam * y) / c)) x +
        ∫ z in B, (lam / (c * Real.pi)) * ∫ w in Set.Ioo (0 : ℝ) 1,
          Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
            (((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
                (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
              ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
                (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) -
              Real.exp (-(lam * y / c))) /
            ((1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) := by
  rw [planarStripLowerExitMeasure_three_real_apply_eq_integral hc hlam x hy.1 hy.2.le hB,
    ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun hB fun z _ ↦ ?_
  exact one_sub_exp_mul_stripLowerDensity3Cont_eq_w_integral hc hlam x hy z

/-- Transferred lower-boundary exit-point `w`-integral law (`L580–584`) for any
`IsPlanarOrthogonalProcess` starting at `(x, y)` in downward direction `d₃`. -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq_w_integral_three
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ} {x y c lam L : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y 3 c lam)
    (hy : y ∈ Set.Ioo 0 L) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω |
      X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω ∈ B ∧
      Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω = 0} =
      B.indicator (fun _ ↦ Real.exp (-(lam * y) / c)) x +
        ∫ z in B, (lam / (c * Real.pi)) * ∫ w in Set.Ioo (0 : ℝ) 1,
          Real.cos ((z - x) * lam * w / (c * Real.sqrt (1 - w ^ 2))) *
            (((1 + w) ^ 2 * Real.exp (lam * (L - y) / c * w) -
                (1 - w) ^ 2 * Real.exp (-(lam * (L - y) / c * w))) /
              ((1 + w) ^ 2 * Real.exp (lam * L / c * w) -
                (1 - w) ^ 2 * Real.exp (-(lam * L / c * w))) -
              Real.exp (-(lam * y / c))) /
            ((1 - w ^ 2) * Real.sqrt (1 - w ^ 2)) :=
  (h.probReal_strip_lower_exit_mem_eq L hB).trans
    (planarStripLowerExitMeasure_three_real_apply_eq_w_integral h.2.1 h.2.2.1 x hy hB)

end StripWaveInversion

end Papers.arxiv_2605_05430

end

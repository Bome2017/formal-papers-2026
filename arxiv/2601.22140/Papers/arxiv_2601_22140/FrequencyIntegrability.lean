module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Papers.arxiv_2601_22140.Defs

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-Loop Frequency Integrands, Exponential Decay, and Integrability

Defines the one-loop frequency integrands `freqIntegrandD`, `freqIntegrandCoth`, and
`freqIntegrandPaper`, the closed-form Digamma evaluation `freqIntegralPaper`, and establishes
non-integrability of the as-printed integrand (`eq (1704–1705)`) alongside exponential decay,
symmetry, and horizontal-edge bounds for `freqIntegrandD`.

## Main declarations

* `freqIntegrandD`, `freqIntegrandCoth`, `freqIntegrandPaper`, `freqIntegralPaper`: frequency
  integrands and closed-form Digamma expression (`eq (1696–1761)`).
* `freqIntegrandD_eq_freqIntegrandCoth`: equivalence away from removable singularities.
* `tendsto_freqIntegrandPaper_atTop`, `not_integrable_freqIntegrandPaper`: non-integrability of
  the as-printed minus-sign integrand in `main.tex:1705`.
* `integrable_freqIntegrandD`, `freqIntegral_symm`: exponential decay, Lebesgue integrability, and
  `a₁ ↔ a₂` symmetry of the frequency integral.

## Source correspondence

* `main.tex` (`\label{sec:one-loop}`, lines 1695–1761).

## Formalization notes

* `main.tex:1705` prints `- \coth(\frac{\hbar\beta}{2}\omega')` instead of `+ \coth(...)`,
  making `freqIntegrandPaper` tend to `i ħ β ≠ 0` at `+∞` (`not_integrable_freqIntegrandPaper`).
-/

namespace Papers.arxiv_2601_22140

open Complex Filter MeasureTheory Set
open scoped Real Topology

public section

/-- One-loop frequency integrand expressed in terms of `freqD` (`main.tex:1697–1698`). -/
@[expose] noncomputable def freqIntegrandD (a₁ a₂ hb ω ω' : ℂ) : ℂ :=
  (Complex.I * ω' * freqD hb (ω - ω') + Complex.I * (ω - ω') * freqD hb ω') /
    ((a₁ - Complex.I * ω') * (a₂ - Complex.I * (ω - ω')))

/-- Definitional unfolding of `freqIntegrandD`. -/
theorem freqIntegrandD_def (a₁ a₂ hb ω ω' : ℂ) :
    freqIntegrandD a₁ a₂ hb ω ω' =
      (Complex.I * ω' * freqD hb (ω - ω') + Complex.I * (ω - ω') * freqD hb ω') /
        ((a₁ - Complex.I * ω') * (a₂ - Complex.I * (ω - ω'))) := rfl

/-- Repaired hyperbolic-cotangent form of the one-loop frequency integrand (`+ coth`). -/
@[expose] noncomputable def freqIntegrandCoth (a₁ a₂ hb ω ω' : ℂ) : ℂ :=
  (hb / 2) * (Complex.I * ω' * (ω - ω')) /
      ((a₁ - Complex.I * ω') * (a₂ - Complex.I * ω + Complex.I * ω')) *
    (Complex.coth (hb * (ω - ω') / 2) + Complex.coth (hb * ω' / 2))

/-- Definitional unfolding of `freqIntegrandCoth`. -/
theorem freqIntegrandCoth_def (a₁ a₂ hb ω ω' : ℂ) :
    freqIntegrandCoth a₁ a₂ hb ω ω' =
      (hb / 2) * (Complex.I * ω' * (ω - ω')) /
          ((a₁ - Complex.I * ω') * (a₂ - Complex.I * ω + Complex.I * ω')) *
        (Complex.coth (hb * (ω - ω') / 2) + Complex.coth (hb * ω' / 2)) := rfl

/-- As-printed hyperbolic-cotangent integrand from `eq (1704–1705)` (erroneous minus sign). -/
@[expose] noncomputable def freqIntegrandPaper (a₁ a₂ hb ω ω' : ℂ) : ℂ :=
  (hb / 2) * (Complex.I * ω' * (ω - ω')) /
      ((a₁ - Complex.I * ω') * (a₂ - Complex.I * ω + Complex.I * ω')) *
    (Complex.coth (hb * (ω - ω') / 2) - Complex.coth (hb * ω' / 2))

/-- Definitional unfolding of `freqIntegrandPaper`. -/
theorem freqIntegrandPaper_def (a₁ a₂ hb ω ω' : ℂ) :
    freqIntegrandPaper a₁ a₂ hb ω ω' =
      (hb / 2) * (Complex.I * ω' * (ω - ω')) /
          ((a₁ - Complex.I * ω') * (a₂ - Complex.I * ω + Complex.I * ω')) *
        (Complex.coth (hb * (ω - ω') / 2) - Complex.coth (hb * ω' / 2)) := rfl

/-- Paper's closed-form Digamma expression `eq (1749–1761)` for the frequency integral. -/
@[expose] noncomputable def freqIntegralPaper (a₁ a₂ hb ω : ℂ) : ℂ :=
  hb / (2 * Real.pi) *
    (a₁ * (a₁ - Complex.I * ω) / (a₁ + a₂ - Complex.I * ω) *
        (Complex.digamma (hb / (2 * Real.pi) * a₁) -
          Complex.digamma (hb / (2 * Real.pi) * (a₁ - Complex.I * ω))) +
      a₂ * (a₂ - Complex.I * ω) / (a₁ + a₂ - Complex.I * ω) *
        (Complex.digamma (hb / (2 * Real.pi) * a₂) -
          Complex.digamma (hb / (2 * Real.pi) * (a₂ - Complex.I * ω)))) -
    Complex.I * ω / (a₁ + a₂ - Complex.I * ω)

/-- Definitional unfolding of `freqIntegralPaper`. -/
theorem freqIntegralPaper_def (a₁ a₂ hb ω : ℂ) :
    freqIntegralPaper a₁ a₂ hb ω =
      hb / (2 * Real.pi) *
        (a₁ * (a₁ - Complex.I * ω) / (a₁ + a₂ - Complex.I * ω) *
            (Complex.digamma (hb / (2 * Real.pi) * a₁) -
              Complex.digamma (hb / (2 * Real.pi) * (a₁ - Complex.I * ω))) +
          a₂ * (a₂ - Complex.I * ω) / (a₁ + a₂ - Complex.I * ω) *
            (Complex.digamma (hb / (2 * Real.pi) * a₂) -
              Complex.digamma (hb / (2 * Real.pi) * (a₂ - Complex.I * ω)))) -
        Complex.I * ω / (a₁ + a₂ - Complex.I * ω) := rfl

/-! ### Algebraic identities and printed minus sign (`eq (1704–1705)`) -/

/-- `freqIntegrandD` equals `freqIntegrandCoth` away from `ω' = 0`, `ω' = ω`, denominators, and
`sinh` poles. -/
theorem freqIntegrandD_eq_freqIntegrandCoth {a₁ a₂ hb ω ω' : ℂ}
    (hhb : hb ≠ 0) (hω' : ω' ≠ 0) (hω'' : ω - ω' ≠ 0)
    (ha₁ : a₁ - Complex.I * ω' ≠ 0) (ha₂ : a₂ - Complex.I * (ω - ω') ≠ 0)
    (hsh₁ : Complex.sinh (hb * ω' / 2) ≠ 0) (hsh₂ : Complex.sinh (hb * (ω - ω') / 2) ≠ 0) :
    freqIntegrandD a₁ a₂ hb ω ω' = freqIntegrandCoth a₁ a₂ hb ω ω' := by
  have hden : (a₁ - Complex.I * ω') * (a₂ - Complex.I * (ω - ω')) ≠ 0 := mul_ne_zero ha₁ ha₂
  have hnum : Complex.I * ω' * freqD hb (ω - ω') + Complex.I * (ω - ω') * freqD hb ω' =
      (hb / 2) * (Complex.I * ω' * (ω - ω')) *
        (Complex.coth (hb * (ω - ω') / 2) + Complex.coth (hb * ω' / 2)) := by
    have hc1 : Complex.coth (hb * ω' / 2) * Complex.sinh (hb * ω' / 2) =
        Complex.cosh (hb * ω' / 2) := by
      rw [Complex.coth_def, div_mul_cancel₀ _ hsh₁]
    have hc2 : Complex.coth (hb * (ω - ω') / 2) * Complex.sinh (hb * (ω - ω') / 2) =
        Complex.cosh (hb * (ω - ω') / 2) := by
      rw [Complex.coth_def, div_mul_cancel₀ _ hsh₂]
    rw [freqD_def, freqD_def,
      Complex.mulCoth_of_ne_zero (div_ne_zero (mul_ne_zero hhb hω'') two_ne_zero),
      Complex.mulCoth_of_ne_zero (div_ne_zero (mul_ne_zero hhb hω') two_ne_zero)]
    apply mul_right_cancel₀ hsh₁
    apply mul_right_cancel₀ hsh₂
    have h1 : Complex.I * ω' * (hb * (ω - ω') / 2 * Complex.coth (hb * (ω - ω') / 2)) *
          Complex.sinh (hb * (ω - ω') / 2) =
        Complex.I * ω' * (hb * (ω - ω') / 2 * Complex.cosh (hb * (ω - ω') / 2)) := by
      rw [mul_assoc, mul_assoc (hb * (ω - ω') / 2), hc2]
    have h2 : Complex.I * (ω - ω') * (hb * ω' / 2 * Complex.coth (hb * ω' / 2)) *
          Complex.sinh (hb * ω' / 2) =
        Complex.I * (ω - ω') * (hb * ω' / 2 * Complex.cosh (hb * ω' / 2)) := by
      rw [mul_assoc, mul_assoc (hb * ω' / 2), hc1]
    rw [add_mul, add_mul,
      mul_right_comm _ (Complex.sinh (hb * ω' / 2)) (Complex.sinh (hb * (ω - ω') / 2)), h1,
      h2, mul_add, add_mul, add_mul,
      mul_right_comm (_ * Complex.coth (hb * (ω - ω') / 2))
        (Complex.sinh (hb * ω' / 2)) (Complex.sinh (hb * (ω - ω') / 2)),
      mul_assoc (_ * (Complex.I * ω' * (ω - ω'))) (Complex.coth (hb * (ω - ω') / 2)), hc2,
      mul_assoc (_ * (Complex.I * ω' * (ω - ω'))) (Complex.coth (hb * ω' / 2)), hc1]
    ring
  apply mul_right_cancel₀ hden
  rw [freqIntegrandD_def, div_mul_cancel₀ _ hden, hnum, freqIntegrandCoth_def,
    show a₂ - Complex.I * ω + Complex.I * ω' = a₂ - Complex.I * (ω - ω') by ring,
    mul_right_comm (hb / 2 * (Complex.I * ω' * (ω - ω')) /
      ((a₁ - Complex.I * ω') * (a₂ - Complex.I * (ω - ω'))))
      (Complex.coth (hb * (ω - ω') / 2) + Complex.coth (hb * ω' / 2))
      ((a₁ - Complex.I * ω') * (a₂ - Complex.I * (ω - ω'))),
    div_mul_cancel₀ _ hden]

/-- `freqIntegrandD` vanishes identically when $\omega = 0$ away from denominator and nonzero
Matsubara poles. -/
theorem freqIntegrandD_zero (a₁ a₂ hb ω' : ℂ)
    (ha₁ : a₁ - Complex.I * ω' ≠ 0) (ha₂ : a₂ + Complex.I * ω' ≠ 0)
    (hsh : hb * ω' ≠ 0 → Complex.sinh (hb * ω' / 2) ≠ 0) :
    freqIntegrandD a₁ a₂ hb 0 ω' = 0 := by
  have hden : (a₁ - Complex.I * ω') * (a₂ - Complex.I * (0 - ω')) ≠ 0 :=
    mul_ne_zero ha₁ (by rwa [zero_sub, mul_neg, sub_neg_eq_add])
  apply mul_right_cancel₀ hden
  rw [freqIntegrandD_def, div_mul_cancel₀ _ hden, zero_mul, zero_sub, freqD_neg, freqD_def]
  by_cases h0 : hb * ω' = 0
  · rw [show hb * ω' / 2 = 0 by rw [h0, zero_div], Complex.mulCoth_zero]; ring
  · have hc : Complex.coth (hb * ω' / 2) * Complex.sinh (hb * ω' / 2) =
        Complex.cosh (hb * ω' / 2) := by
      rw [Complex.coth_def, div_mul_cancel₀ _ (hsh h0)]
    rw [Complex.mulCoth_of_ne_zero (div_ne_zero h0 two_ne_zero)]
    apply mul_right_cancel₀ (hsh h0)
    rw [zero_mul, add_mul, mul_assoc (Complex.I * ω'), mul_assoc (hb * ω' / 2), hc,
      mul_assoc (Complex.I * -ω'), mul_assoc (hb * ω' / 2), hc]
    ring

/-- `freqIntegralPaper` vanishes when $\omega = 0$ away from $a_1 + a_2 = 0$ and digamma
poles. -/
theorem freqIntegralPaper_zero (a₁ a₂ hb : ℂ)
    (hsum : a₁ + a₂ ≠ 0)
    (hp₁ : ∀ k : ℕ, hb / (2 * Real.pi) * a₁ + (k : ℂ) ≠ 0)
    (hp₂ : ∀ k : ℕ, hb / (2 * Real.pi) * a₂ + (k : ℂ) ≠ 0) :
    freqIntegralPaper a₁ a₂ hb 0 = 0 := by
  have hu : ∀ m : ℕ, hb / (2 * Real.pi) * a₁ ≠ -(m : ℂ) :=
    fun m hm ↦ hp₁ m (add_eq_zero_iff_eq_neg.mpr hm)
  have hv : ∀ m : ℕ, hb / (2 * Real.pi) * a₂ ≠ -(m : ℂ) :=
    fun m hm ↦ hp₂ m (add_eq_zero_iff_eq_neg.mpr hm)
  have h1 : Complex.digamma (hb / (2 * Real.pi) * a₁) =
      Complex.digamma (hb / (2 * Real.pi) * a₁ + 1) - (hb / (2 * Real.pi) * a₁)⁻¹ :=
    eq_sub_of_add_eq (Complex.digamma_apply_add_one _ hu).symm
  have h2 : Complex.digamma (hb / (2 * Real.pi) * a₂) =
      Complex.digamma (hb / (2 * Real.pi) * a₂ + 1) - (hb / (2 * Real.pi) * a₂)⁻¹ :=
    eq_sub_of_add_eq (Complex.digamma_apply_add_one _ hv).symm
  apply mul_right_cancel₀ hsum
  rw [freqIntegralPaper_def]
  simp only [mul_zero, sub_zero]
  rw [h1, h2, sub_self, sub_self]
  simp

/-- `freqIntegralPaper` is symmetric under swapping $a_1 \leftrightarrow a_2$. -/
theorem freqIntegralPaper_symm (a₁ a₂ hb ω : ℂ) :
    freqIntegralPaper a₁ a₂ hb ω = freqIntegralPaper a₂ a₁ hb ω := by
  rw [freqIntegralPaper_def, freqIntegralPaper_def,
    show a₁ + a₂ - Complex.I * ω = a₂ + a₁ - Complex.I * ω by ring]
  ring

/-- Both factors of the integrand denominator are nonzero when $\mathrm{Re}(a_i) > 0$. -/
theorem denom_re_pos {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω ω' : ℝ) :
    (a₁ - Complex.I * (ω' : ℂ) ≠ 0) ∧
      (a₂ - Complex.I * (ω : ℂ) + Complex.I * (ω' : ℂ) ≠ 0) :=
  ⟨fun h ↦ ha₁.ne' (by simpa using congrArg Complex.re h),
    fun h ↦ ha₂.ne' (by simpa using congrArg Complex.re h)⟩

/-- As $\omega' \to +\infty$, `freqIntegrandPaper` tends to $i\hbar\beta$. -/
theorem tendsto_freqIntegrandPaper_atTop {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω : ℝ) :
    Tendsto (fun ω' : ℝ ↦ freqIntegrandPaper a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) atTop
      (𝓝 (Complex.I * (hb : ℂ))) := by
  have hinv : Tendsto (fun ω' : ℝ ↦ (ω' : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa [norm_inv, Complex.norm_real, Real.norm_eq_abs, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop
  have h1 : Tendsto (fun ω' : ℝ ↦ ((hb : ℂ) / 2) * (Complex.I * ((ω : ℂ) * (ω' : ℂ)⁻¹ - 1)) /
      ((a₁ * (ω' : ℂ)⁻¹ - Complex.I) *
        ((a₂ - Complex.I * (ω : ℂ)) * (ω' : ℂ)⁻¹ + Complex.I)))
      atTop (𝓝 (-Complex.I * ((hb : ℂ) / 2))) := by
    have hq := ((((hinv.const_mul (ω : ℂ)).sub_const 1).const_mul Complex.I).const_mul
      ((hb : ℂ) / 2)).div (((hinv.const_mul a₁).sub_const Complex.I).mul
        ((hinv.const_mul (a₂ - Complex.I * (ω : ℂ))).add_const Complex.I)) (by simp)
    refine hq.trans (le_of_eq (congrArg 𝓝 ?_))
    simp only [mul_zero, zero_sub, zero_add]
    rw [show Complex.I * (-1 : ℂ) = -Complex.I by ring,
      show (-Complex.I) * Complex.I = (1 : ℂ) by simp, div_one]
    ring
  have hc1 : Tendsto (fun ω' : ℝ ↦ Complex.coth ((hb : ℂ) * (ω' : ℂ) / 2)) atTop (𝓝 1) :=
    ((Complex.continuous_ofReal.tendsto 1).comp (Real.tendsto_coth_atTop.comp
      ((tendsto_id.const_mul_atTop hhb).atTop_div_const two_pos))).congr
      fun ω' ↦ by dsimp; rw [← Complex.coth_ofReal]; push_cast; rfl
  have hc2 : Tendsto (fun ω' : ℝ ↦ Complex.coth ((hb : ℂ) * ((ω : ℂ) - (ω' : ℂ)) / 2))
      atTop (𝓝 (-1)) := by
    refine (show Tendsto (fun ω' : ℝ ↦ -((Real.coth (hb / 2 * id ω' + -(hb * ω / 2)) : ℝ) : ℂ))
        atTop (𝓝 (-1)) by
      simpa using (((Complex.continuous_ofReal.tendsto 1).comp (Real.tendsto_coth_atTop.comp
        (tendsto_atTop_add_const_right atTop (-(hb * ω / 2))
          (tendsto_id.const_mul_atTop (half_pos hhb))))).neg)).congr fun ω' ↦ ?_
    dsimp; rw [← Complex.coth_ofReal, ← Complex.coth_neg, ← Complex.ofReal_neg]; congr 1
    push_cast; ring
  have h2 : Tendsto (fun ω' : ℝ ↦ Complex.coth ((hb : ℂ) * ((ω : ℂ) - (ω' : ℂ)) / 2) -
      Complex.coth ((hb : ℂ) * (ω' : ℂ) / 2)) atTop (𝓝 (-2 : ℂ)) := by
    simpa [show (-1 : ℂ) - 1 = -2 by norm_num] using hc2.sub hc1
  refine ((h1.mul h2).congr' ?_).trans
    (by rw [show (-Complex.I * ((hb : ℂ) / 2)) * (-2) = Complex.I * (hb : ℂ) by ring])
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω' hω'
  have hne : (ω' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω'.ne'
  obtain ⟨hd1, hd2⟩ := denom_re_pos ha₁ ha₂ ω ω'
  rw [freqIntegrandPaper_def,
    show (ω : ℂ) * (ω' : ℂ)⁻¹ - 1 = ((ω : ℂ) - (ω' : ℂ)) / (ω' : ℂ) by field_simp [hne],
    show a₁ * (ω' : ℂ)⁻¹ - Complex.I = (a₁ - Complex.I * (ω' : ℂ)) / (ω' : ℂ) by field_simp [hne],
    show (a₂ - Complex.I * (ω : ℂ)) * (ω' : ℂ)⁻¹ + Complex.I =
      (a₂ - Complex.I * (ω : ℂ) + Complex.I * (ω' : ℂ)) / (ω' : ℂ) by field_simp [hne]]
  congr 1; field_simp [hne, hd1, hd2]

/-- Because `freqIntegrandPaper` tends to $i\hbar\beta \neq 0$ at $+\infty$, the as-printed
integrand in `main.tex:1705` is not Lebesgue integrable on `ℝ`. -/
theorem not_integrable_freqIntegrandPaper {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω : ℝ) :
    ¬ Integrable (fun ω' : ℝ ↦ freqIntegrandPaper a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) := by
  intro hint
  have hnorm : Tendsto (fun ω' : ℝ ↦ ‖freqIntegrandPaper a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)‖)
      atTop (𝓝 hb) := by
    simpa [Complex.norm_real, abs_of_pos hhb] using
      (tendsto_freqIntegrandPaper_atTop hhb ha₁ ha₂ ω).norm
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hnorm.eventually (Ioi_mem_nhds (half_lt_self hhb)))
  have hioi : IntegrableOn (fun _ : ℝ ↦ (hb / 2 : ℝ)) (Ici M) :=
    hint.norm.integrableOn.mono' aestronglyMeasurable_const <| by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with ω' (hω' : M ≤ ω')
      rw [Real.norm_of_nonneg (half_pos hhb).le]; exact (hM ω' hω').le
  rw [integrableOn_const_iff, eNorm_eq_zero] at hioi
  rcases hioi with h0 | hfin
  · linarith
  · exact (Real.volume_Ici (a := M)).not_lt hfin

/-! ### Exponential decay, integrability, and contour-edge bounds -/

private lemma abs_sinh_re_le_norm_sinh (z : ℂ) : |Real.sinh z.re| ≤ ‖Complex.sinh z‖ := by
  have hz : Complex.sinh z = ((Real.sinh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.cosh z.re * Real.sin z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    push_cast [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos]
    ring
  have hsq : Real.sinh z.re ^ 2 ≤ ‖Complex.sinh z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hz, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add]
    nlinarith [Real.cosh_sq_sub_sinh_sq z.re, Real.cos_sq_add_sin_sq z.im,
      sq_nonneg (Real.sin z.im)]
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

private lemma sinh_abs_ge {x : ℝ} (hx : 1 ≤ |x|) : Real.exp |x| / 4 ≤ |Real.sinh x| := by
  have hexp2 : 2 ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  have hinv : Real.exp (-|x|) ≤ Real.exp |x| / 4 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ zero_lt_two hexp2).trans (by linarith)
  have habs : |Real.sinh x| = (Real.exp |x| - Real.exp (-|x|)) / 2 := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx0), abs_of_nonneg hx0, Real.sinh_eq]
    · rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx0), abs_of_nonpos hx0, ← Real.sinh_neg,
        Real.sinh_eq]
  rw [habs]; linarith [Real.exp_pos |x|]

private lemma exp_bound_quad {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x * Real.exp (-c * x) ≤ (2 / c) * Real.exp (-(c / 2) * x) ∧
      x ^ 2 * Real.exp (-c * x) ≤ (16 / c ^ 2) * Real.exp (-(c / 2) * x) := by
  have h1 : (c / 2) * x ≤ Real.exp ((c / 2) * x) := by linarith [Real.add_one_le_exp ((c / 2) * x)]
  have hle : c / 4 * x ≤ Real.exp (c / 4 * x) := by linarith [Real.add_one_le_exp (c / 4 * x)]
  have h2sq : ((c / 4) * x) ^ 2 ≤ Real.exp ((c / 2) * x) :=
    (pow_le_pow_left₀ (by positivity) hle 2).trans_eq <| by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he : Real.exp ((c / 2) * x) * Real.exp (-c * x) = Real.exp (-(c / 2) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle1 : x ≤ (2 / c) * Real.exp ((c / 2) * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hle2 : x ^ 2 ≤ (16 / c ^ 2) * Real.exp ((c / 2) * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [show ((c / 4) * x) ^ 2 = c ^ 2 * x ^ 2 / 16 by ring]
  exact ⟨(mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, he]),
    (mul_le_mul_of_nonneg_right hle2 (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, he])⟩

/-- Bilateral exponential decay $x \mapsto \exp(-c|x|)$ is Lebesgue integrable for $c > 0$. -/
theorem integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨(integrableOn_exp_mul_Iic hc 0).congr_fun (fun x hx ↦ by
      dsimp only; congr 1; rw [abs_of_nonpos hx]; ring) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun x hx ↦ by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi⟩

private lemma continuous_freqD_real (hb : ℝ) : Continuous (fun u : ℝ ↦ freqD (hb : ℂ) (u : ℂ)) := by
  have hmul : Continuous (fun u : ℝ ↦ Complex.mulCoth (u : ℂ)) := by
    simp_rw [Complex.mulCoth_ofReal]; exact Complex.continuous_ofReal.comp Real.continuous_mulCoth
  exact (hmul.comp (by fun_prop : Continuous fun u : ℝ ↦ hb * u / 2)).congr fun u ↦ by
    dsimp; rw [freqD_def]; push_cast; rfl

/-- `freqIntegrandD` is continuous on $\mathbb{R}$ when $\mathrm{Re}(a_1), \mathrm{Re}(a_2) > 0$. -/
theorem continuous_freqIntegrandD {a₁ a₂ : ℂ} {hb : ℝ} (ha₁ : 0 < a₁.re)
    (ha₂ : 0 < a₂.re) (ω : ℝ) :
    Continuous (fun ω' : ℝ ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) := by
  have h1 := continuous_freqD_real hb
  have h2 : Continuous (fun ω' : ℝ ↦ freqD (hb : ℂ) ((ω : ℂ) - (ω' : ℂ))) :=
    (h1.comp (continuous_const.sub continuous_id : Continuous fun ω' : ℝ ↦ ω - ω')).congr
      fun ω' ↦ by dsimp; push_cast; rfl
  refine Continuous.div ((Continuous.mul (by fun_prop) h2).add (Continuous.mul (by fun_prop) h1))
    (by fun_prop) fun ω' ↦ ?_
  obtain ⟨hd1, hd2⟩ := denom_re_pos ha₁ ha₂ ω ω'
  exact mul_ne_zero hd1 (by rwa [show a₂ - Complex.I * ((ω : ℂ) - (ω' : ℂ)) =
    a₂ - Complex.I * (ω : ℂ) + Complex.I * (ω' : ℂ) by ring])

private lemma mulCoth_sub_abs_le (x : ℝ) :
    Real.mulCoth x - |x| ≤ (1 + 2 * |x|) * Real.exp (-2 * |x|) := by
  wlog hx : 0 ≤ x generalizing x
  · simpa [Real.mulCoth_neg, abs_neg] using this (-x) (by linarith)
  rw [abs_of_nonneg hx, Real.mulCoth_sub_self_eq_two_mul_exp_div_expChordTwo,
    div_le_iff₀ (Real.expChordTwo_pos x)]
  have hch : 2 / (1 + 2 * x) ≤ Real.expChordTwo x := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · norm_num
    · have hinv : Real.exp (-2 * x) ≤ (1 + 2 * x)⁻¹ := by
        rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * x)])
      have h1sub : 2 * x / (1 + 2 * x) ≤ 1 - Real.exp (-2 * x) := by
        linarith [show 1 - (1 + 2 * x)⁻¹ = 2 * x / (1 + 2 * x) by
          field_simp [show (1 + 2 * x : ℝ) ≠ 0 by positivity]; ring]
      rwa [Real.expChordTwo_of_ne_zero hx_pos.ne', le_div_iff₀ hx_pos, div_mul_eq_mul_div]
  exact (show 2 * Real.exp (-2 * x) =
    (1 + 2 * x) * Real.exp (-2 * x) * (2 / (1 + 2 * x)) by
      field_simp [show (1 + 2 * x : ℝ) ≠ 0 by positivity]).symm ▸ by gcongr

/-- Uniform exponential bound for `freqIntegrandD` on half-planes $\mathrm{Re}(a_i) \ge r_i > 0$. -/
theorem norm_freqIntegrandD_le {hb r₁ r₂ : ℝ} (hhb : 0 < hb) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (ω : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a₁ a₂ : ℂ}, r₁ ≤ a₁.re → r₂ ≤ a₂.re → ∀ ω' : ℝ,
      ‖freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)‖ ≤ K * Real.exp (-(hb / 2) * |ω'|) := by
  let c : ℝ := hb / 2; have hc : 0 < c := half_pos hhb
  let C₂ : ℝ := 2 * Real.exp (hb * |ω|) * (hb * (16 / hb ^ 2) +
    (1 + 2 * hb * |ω|) * (2 / hb) + |ω| * (1 + hb * |ω|)) + 2 * hb * |ω| ^ 2 * Real.exp (c * |ω|)
  refine ⟨(r₁ * r₂)⁻¹ * C₂, by positivity, fun {a₁ a₂} ha₁ ha₂ ω' ↦ ?_⟩
  have hden : (‖(a₁ - Complex.I * (ω' : ℂ)) * (a₂ - Complex.I * ((ω : ℂ) - (ω' : ℂ)))‖)⁻¹ ≤
      (r₁ * r₂)⁻¹ := by
    rw [norm_mul]; exact inv_anti₀ (mul_pos hr₁ hr₂) (mul_le_mul
      ((by simp [ha₁] : r₁ ≤ (a₁ - Complex.I * (ω' : ℂ)).re).trans (Complex.re_le_norm _))
      ((by simp [ha₂] : r₂ ≤ (a₂ - Complex.I * ((ω : ℂ) - (ω' : ℂ))).re).trans
        (Complex.re_le_norm _)) hr₂.le (norm_nonneg _))
  let u : ℝ := c * ω'; let v : ℝ := c * (ω - ω')
  let rᵤ : ℝ := Real.mulCoth u - |u|; let rᵥ : ℝ := Real.mulCoth v - |v|
  have hrᵤ0 : 0 ≤ rᵤ := (Real.mulCoth_sub_abs_pos u).le
  have hrᵥ0 : 0 ≤ rᵥ := (Real.mulCoth_sub_abs_pos v).le
  have hbd := exp_bound_quad hhb (abs_nonneg ω')
  have hsub_abs : |ω - ω'| ≤ |ω'| + |ω| := by simpa [add_comm] using abs_sub ω ω'
  have hr_bd (t : ℝ) (ht : |t| ≤ c * (|ω'| + |ω|)) (ht2 : c * (|ω'| - |ω|) ≤ |t|) :
      Real.mulCoth t - |t| ≤ (1 + hb * (|ω'| + |ω|)) * Real.exp (hb * |ω|) *
        Real.exp (-hb * |ω'|) := by
    have hexp : Real.exp (-(2 * |t|)) ≤ Real.exp (hb * |ω|) * Real.exp (-hb * |ω'|) := by
      rw [← Real.exp_add, Real.exp_le_exp]; dsimp [c] at ht2; nlinarith
    have hlin : 1 + 2 * |t| ≤ 1 + hb * (|ω'| + |ω|) := by dsimp [c] at ht; linarith
    exact ((mulCoth_sub_abs_le t).trans_eq (by rw [neg_mul])).trans <|
      (mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hrᵤ_bd : rᵤ ≤ (1 + hb * (|ω'| + |ω|)) * Real.exp (hb * |ω|) * Real.exp (-hb * |ω'|) :=
    hr_bd u (by dsimp [u]; rw [abs_mul, abs_of_pos hc]; nlinarith [abs_nonneg ω])
      (by dsimp [u]; rw [abs_mul, abs_of_pos hc]; nlinarith [abs_nonneg ω])
  have hrᵥ_bd : rᵥ ≤ (1 + hb * (|ω'| + |ω|)) * Real.exp (hb * |ω|) * Real.exp (-hb * |ω'|) :=
    hr_bd v (by dsimp [v]; rw [abs_mul, abs_of_pos hc]; gcongr) (by
      dsimp [v]; rw [abs_mul, abs_of_pos hc]
      have : |ω'| - |ω| ≤ |ω - ω'| := by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub ω' ω
      gcongr)
  have h12 : |ω' * rᵥ| + |(ω - ω') * rᵤ| ≤ 2 * Real.exp (hb * |ω|) *
      (hb * (16 / hb ^ 2) + (1 + 2 * hb * |ω|) * (2 / hb) + |ω| * (1 + hb * |ω|)) *
      Real.exp (-c * |ω'|) := by
    rw [abs_mul, abs_of_nonneg hrᵥ0, abs_mul, abs_of_nonneg hrᵤ0]
    have hω'_abs : |ω'| ≤ |ω'| + |ω| := le_add_of_nonneg_right (abs_nonneg ω)
    have hsum_r := (add_le_add (mul_le_mul hω'_abs hrᵥ_bd hrᵥ0 (by positivity))
      (mul_le_mul hsub_abs hrᵤ_bd hrᵤ0 (by positivity))).trans_eq (by ring :
        (|ω'| + |ω|) * ((1 + hb * (|ω'| + |ω|)) * Real.exp (hb * |ω|) * Real.exp (-hb * |ω'|)) +
          (|ω'| + |ω|) * ((1 + hb * (|ω'| + |ω|)) * Real.exp (hb * |ω|) * Real.exp (-hb * |ω'|)) =
        2 * Real.exp (hb * |ω|) * (hb * (|ω'| ^ 2 * Real.exp (-hb * |ω'|)) +
          (1 + 2 * hb * |ω|) * (|ω'| * Real.exp (-hb * |ω'|)) +
          |ω| * (1 + hb * |ω|) * Real.exp (-hb * |ω'|)))
    have h1 := hbd.1; have h2 := hbd.2
    have h0_le : Real.exp (-hb * |ω'|) ≤ Real.exp (-c * |ω'|) :=
      Real.exp_le_exp.mpr (by dsimp [c]; nlinarith [abs_nonneg ω'])
    exact hsum_r.trans <| (by dsimp [c] at *; gcongr :
      2 * Real.exp (hb * |ω|) * (hb * (|ω'| ^ 2 * Real.exp (-hb * |ω'|)) +
        (1 + 2 * hb * |ω|) * (|ω'| * Real.exp (-hb * |ω'|)) +
        |ω| * (1 + hb * |ω|) * Real.exp (-hb * |ω'|)) ≤
      2 * Real.exp (hb * |ω|) * (hb * ((16 / hb ^ 2) * Real.exp (-c * |ω'|)) +
        (1 + 2 * hb * |ω|) * ((2 / hb) * Real.exp (-c * |ω'|)) +
        |ω| * (1 + hb * |ω|) * Real.exp (-c * |ω'|))).trans_eq (by ring)
  have h3 : abs (ω' * |v| + (ω - ω') * |u|) ≤
      2 * hb * |ω| ^ 2 * Real.exp (c * |ω|) * Real.exp (-c * |ω'|) := by
    by_cases hloc : |ω'| ≤ |ω|
    · have hexp1 : 1 ≤ Real.exp (c * |ω|) * Real.exp (-c * |ω'|) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
      have hv_bd : |v| ≤ c * (2 * |ω|) := by
        dsimp [v]; rw [abs_mul, abs_of_pos hc]; gcongr; linarith
      have hu_bd : |u| ≤ c * |ω| := by dsimp [u]; rw [abs_mul, abs_of_pos hc]; gcongr
      have htri3 : abs (ω' * |v| + (ω - ω') * |u|) ≤ |ω'| * |v| + |ω - ω'| * |u| := by
        simpa [abs_mul, abs_abs] using abs_add_le (ω' * |v|) ((ω - ω') * |u|)
      have hsub_bd : |ω - ω'| ≤ 2 * |ω| := hsub_abs.trans (by linarith)
      have hbd3 : abs (ω' * |v| + (ω - ω') * |u|) ≤ 2 * hb * |ω| ^ 2 :=
        (htri3.trans (add_le_add (mul_le_mul hloc hv_bd (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul hsub_bd hu_bd (abs_nonneg _) (by positivity)))).trans_eq
          (by dsimp [c]; ring)
      exact (hbd3.trans (le_mul_of_one_le_right (by positivity) hexp1)).trans_eq (by ring)
    · have h0 : ω' * |v| + (ω - ω') * |u| = 0 := by
        rcases lt_or_gt_of_ne (abs_pos.mp (lt_of_le_of_lt (abs_nonneg ω) (lt_of_not_ge hloc))) with
            hneg | hpos
        · dsimp [u, v]
          rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hneg.le),
            abs_of_nonneg (mul_nonneg hc.le (by linarith [neg_abs_le ω, abs_of_neg hneg]))]
          ring
        · dsimp [u, v]
          rw [abs_of_nonneg (mul_nonneg hc.le hpos.le), abs_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith [le_abs_self ω, abs_of_pos hpos]))]
          ring
      rw [h0, abs_zero]; positivity
  have hnum_eq : Complex.I * (ω' : ℂ) * freqD (hb : ℂ) ((ω : ℂ) - (ω' : ℂ)) +
      Complex.I * ((ω : ℂ) - (ω' : ℂ)) * freqD (hb : ℂ) (ω' : ℂ) =
      Complex.I * (((ω' * |v| + (ω - ω') * |u|) + ω' * rᵥ + (ω - ω') * rᵤ : ℝ) : ℂ) := by
    rw [freqD_def, freqD_def,
      show (hb : ℂ) * ((ω : ℂ) - (ω' : ℂ)) / 2 = (v : ℂ) by dsimp [v, c]; push_cast; ring,
      show (hb : ℂ) * (ω' : ℂ) / 2 = (u : ℂ) by dsimp [u, c]; push_cast; ring,
      Complex.mulCoth_ofReal, Complex.mulCoth_ofReal]; dsimp [rᵤ, rᵥ]; push_cast; ring
  rw [freqIntegrandD_def, norm_div, div_eq_mul_inv, hnum_eq, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have htri : abs (ω' * |v| + (ω - ω') * |u| + ω' * rᵥ + (ω - ω') * rᵤ) ≤
      C₂ * Real.exp (-c * |ω'|) := by
    have h_a := abs_add_le (ω' * |v| + (ω - ω') * |u|) (ω' * rᵥ + (ω - ω') * rᵤ)
    have h_b := abs_add_le (ω' * rᵥ) ((ω - ω') * rᵤ)
    rw [show ω' * |v| + (ω - ω') * |u| + ω' * rᵥ + (ω - ω') * rᵤ =
      (ω' * |v| + (ω - ω') * |u|) + (ω' * rᵥ + (ω - ω') * rᵤ) by ring]; dsimp [C₂]; linarith
  exact (mul_le_mul htri hden (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).trans_eq
    (by dsimp [c]; ring)

/-- For $\hbar\beta > 0$ and $\mathrm{Re}(a_1), \mathrm{Re}(a_2) > 0$, `freqIntegrandD` is
Lebesgue integrable over $\mathbb{R}$. -/
theorem integrable_freqIntegrandD {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω : ℝ) :
    Integrable (fun ω' : ℝ ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) := by
  obtain ⟨K, _, hK⟩ := norm_freqIntegrandD_le hhb ha₁ ha₂ ω
  exact ((integrable_exp_neg_abs (half_pos hhb)).const_mul K).mono'
    (continuous_freqIntegrandD ha₁ ha₂ ω).aestronglyMeasurable
    (ae_of_all _ fun ω' ↦ hK le_rfl le_rfl ω')

/-- The one-loop frequency integral is symmetric under swapping $a_1 \leftrightarrow a_2$. -/
theorem freqIntegral_symm (a₁ a₂ hb : ℂ) (ω : ℝ) :
    (∫ ω' : ℝ, freqIntegrandD a₁ a₂ hb (ω : ℂ) (ω' : ℂ)) / (2 * Real.pi) =
      (∫ ω' : ℝ, freqIntegrandD a₂ a₁ hb (ω : ℂ) (ω' : ℂ)) / (2 * Real.pi) := by
  congr 1
  rw [← integral_sub_left_eq_self (fun ω' : ℝ ↦ freqIntegrandD a₁ a₂ hb (ω : ℂ) (ω' : ℂ)) volume ω]
  congr 1; ext ω'; rw [freqIntegrandD_def, freqIntegrandD_def]; push_cast
  rw [show (ω : ℂ) - ((ω : ℂ) - (ω' : ℂ)) = (ω' : ℂ) by ring]; ring

private lemma norm_sq_eq_re_sq_add_im_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma bottom_rat_norm_le {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) {ω R : ℝ}
    (hR : 2 * (a₁.re + |a₁.im| + |a₂.im| + 1) ≤ R) (x : ℝ) :
    let z : ℂ := (x : ℂ) - (R : ℂ) * Complex.I
    ‖Complex.I * z * ((ω : ℂ) - z) /
      ((a₁ - Complex.I * z) * (a₂ - Complex.I * ((ω : ℂ) - z)))‖ ≤ 6 := by
  intro z
  have hR_pos : 0 < R := by linarith [abs_nonneg a₁.im, abs_nonneg a₂.im]
  have hz_sq : ‖z‖ ^ 2 = x ^ 2 + R ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq, (by simp [z] : z.re = x), (by simp [z] : z.im = -R)]; ring
  have hd1_re : (a₁ - Complex.I * z).re = a₁.re - R := by simp [z]
  have hd1_sq : ‖a₁ - Complex.I * z‖ ^ 2 = (a₁.re - R) ^ 2 + (a₁.im - x) ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq, hd1_re, (by simp [z] : (a₁ - Complex.I * z).im = a₁.im - x)]
  have hw_sq : ‖(ω : ℂ) - z‖ ^ 2 = (ω - x) ^ 2 + R ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq, (by simp [z] : ((ω : ℂ) - z).re = ω - x),
      (by simp [z] : ((ω : ℂ) - z).im = R)]
  have hd2_re : (a₂ - Complex.I * ((ω : ℂ) - z)).re = a₂.re + R := by simp [z]
  have hd2_sq : ‖a₂ - Complex.I * ((ω : ℂ) - z)‖ ^ 2 =
      (a₂.re + R) ^ 2 + (a₂.im - (ω - x)) ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq, hd2_re,
      (by simp [z] : (a₂ - Complex.I * ((ω : ℂ) - z)).im = a₂.im - (ω - x))]
  have hd1_pos : 0 < ‖a₁ - Complex.I * z‖ :=
    norm_pos_iff.mpr fun h ↦ by
      have hr := congrArg Complex.re h; rw [hd1_re, Complex.zero_re] at hr
      linarith [abs_nonneg a₁.im, abs_nonneg a₂.im]
  have hd2_pos : 0 < ‖a₂ - Complex.I * ((ω : ℂ) - z)‖ :=
    norm_pos_iff.mpr fun h ↦ by
      have hr := congrArg Complex.re h; rw [hd2_re, Complex.zero_re] at hr; linarith
  have h1_le : ‖z‖ ≤ 3 * ‖a₁ - Complex.I * z‖ := by
    have h1sq : ‖z‖ ^ 2 ≤ (3 * ‖a₁ - Complex.I * z‖) ^ 2 := by
      rw [hz_sq, mul_pow, hd1_sq]
      have h_re : R ^ 2 ≤ 4 * (a₁.re - R) ^ 2 := by
        nlinarith [mul_nonneg (by linarith [abs_nonneg a₁.im, abs_nonneg a₂.im] :
          0 ≤ 3 * R - 2 * a₁.re) (by linarith [abs_nonneg a₁.im, abs_nonneg a₂.im] :
          0 ≤ R - 2 * a₁.re)]
      have h_im1 : 4 * a₁.im ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_abs a₁.im, mul_nonneg (by linarith [abs_nonneg a₂.im] : 0 ≤ R - 2 * |a₁.im|)
          (by linarith [abs_nonneg a₁.im, abs_nonneg a₂.im] : 0 ≤ R + 2 * |a₁.im|)]
      nlinarith [sq_nonneg (8 * x - 9 * a₁.im)]
    nlinarith [norm_nonneg z]
  have h2_le : ‖(ω : ℂ) - z‖ ≤ 2 * ‖a₂ - Complex.I * ((ω : ℂ) - z)‖ := by
    have h2sq : ‖(ω : ℂ) - z‖ ^ 2 ≤ (2 * ‖a₂ - Complex.I * ((ω : ℂ) - z)‖) ^ 2 := by
      rw [hw_sq, mul_pow, hd2_sq]
      have h_im2 : 4 * a₂.im ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_abs a₂.im, mul_nonneg (by linarith [abs_nonneg a₁.im] : 0 ≤ R - 2 * |a₂.im|)
          (by linarith [abs_nonneg a₁.im, abs_nonneg a₂.im] : 0 ≤ R + 2 * |a₂.im|)]
      nlinarith [sq_nonneg (3 * (ω - x) - 4 * a₂.im), mul_nonneg ha₂.le hR_pos.le, sq_nonneg a₂.re]
    nlinarith [norm_nonneg ((ω : ℂ) - z)]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul,
    div_le_iff₀ (mul_pos hd1_pos hd2_pos)]
  calc ‖z‖ * ‖(ω : ℂ) - z‖
      ≤ (3 * ‖a₁ - Complex.I * z‖) * (2 * ‖a₂ - Complex.I * ((ω : ℂ) - z)‖) :=
        mul_le_mul h1_le h2_le (norm_nonneg _) (by positivity)
    _ = 6 * (‖a₁ - Complex.I * z‖ * ‖a₂ - Complex.I * ((ω : ℂ) - z)‖) := by ring

private lemma sinh_add_pi_half_eq (u : ℝ) (N : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Complex.sinh ((u : ℂ) + ((s * (Real.pi * ((N : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I) =
      Complex.I * (Real.cosh u : ℂ) *
        (Real.sin (s * (Real.pi * ((N : ℝ) + 1 / 2))) : ℂ) ∧
      Real.cos (s * (Real.pi * ((N : ℝ) + 1 / 2))) = 0 ∧
      Real.sin (s * (Real.pi * ((N : ℝ) + 1 / 2))) ≠ 0 := by
  have hcos : Real.cos (s * (Real.pi * ((N : ℝ) + 1 / 2))) = 0 := by
    have h1 : Real.cos (Real.pi * ((N : ℝ) + 1 / 2)) = 0 := by
      rw [mul_add, mul_one_div, Real.cos_add, mul_comm Real.pi (N : ℝ),
        Real.sin_nat_mul_pi, Real.cos_pi_div_two, zero_mul, mul_zero, sub_self]
    rcases hs with rfl | rfl <;> [simpa using h1; simpa [Real.cos_neg] using h1]
  have hsin : Real.sin (s * (Real.pi * ((N : ℝ) + 1 / 2))) ≠ 0 := fun h ↦ by
    have h1 := Real.sin_sq_add_cos_sq (s * (Real.pi * ((N : ℝ) + 1 / 2)))
    rw [h, hcos] at h1; norm_num at h1
  have hsh : Complex.sinh
      ((u : ℂ) + ((s * (Real.pi * ((N : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I) =
      Complex.I * (Real.cosh u : ℂ) *
        (Real.sin (s * (Real.pi * ((N : ℝ) + 1 / 2))) : ℂ) := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, hcos]
    simp only [Complex.ofReal_zero, mul_zero, zero_add]
    ring
  exact ⟨hsh, hcos, hsin⟩

private lemma coth_add_pi_half_eq_tanh (u : ℝ) (N : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Complex.coth ((u : ℂ) + ((s * (Real.pi * ((N : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I) =
      (Real.tanh u : ℂ) := by
  obtain ⟨hsh, hcos, hsin⟩ := sinh_add_pi_half_eq u N hs
  have hch : Complex.cosh
      ((u : ℂ) + ((s * (Real.pi * ((N : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I) =
      Complex.I * (Real.sinh u : ℂ) *
        (Real.sin (s * (Real.pi * ((N : ℝ) + 1 / 2))) : ℂ) := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, hcos]
    simp only [Complex.ofReal_zero, mul_zero, zero_add]
    ring
  set S : ℂ := (Real.sin (s * (Real.pi * ((N : ℝ) + 1 / 2))) : ℂ)
  have hsinC : S ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hcoshC : (Real.cosh u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
  rw [Complex.coth_def, hch, hsh, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div,
    Complex.ofReal_sinh, Complex.ofReal_cosh]
  field_simp [Complex.I_ne_zero, hsinC, hcoshC]

/-- Factorizes `freqIntegrandD` on the horizontal line `Im z = -2π(N + 1/2)/ħβ`. -/
theorem bottom_edge_eq (a₁ a₂ : ℂ) {hb : ℝ} (hhb : 0 < hb) (ω : ℝ) (N : ℕ) (x : ℝ) :
    let R : ℝ := 2 * Real.pi * ((N : ℝ) + 1 / 2) / hb
    let z : ℂ := (x : ℂ) - (R : ℂ) * Complex.I
    freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) z =
      (Complex.I * z * ((ω : ℂ) - z) /
          ((a₁ - Complex.I * z) * (a₂ - Complex.I * ((ω : ℂ) - z)))) *
        (((hb / 2 : ℝ) * (Real.tanh (hb * (ω - x) / 2) + Real.tanh (hb * x / 2)) : ℝ) : ℂ) := by
  intro R z
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hz0 : z ≠ 0 := fun h ↦ hR_pos.ne' (by simpa [z] using congrArg Complex.im h)
  have hzw : (ω : ℂ) - z ≠ 0 := fun h ↦ hR_pos.ne' (by simpa [z] using congrArg Complex.im h)
  have hbz : (hb : ℂ) * z / 2 = ((hb * x / 2 : ℝ) : ℂ) +
      (((-1 : ℝ) * (Real.pi * ((N : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I := by
    dsimp [z, R]; push_cast; field_simp [hhb.ne']; ring
  have hbzw : (hb : ℂ) * ((ω : ℂ) - z) / 2 = ((hb * (ω - x) / 2 : ℝ) : ℂ) +
      (((1 : ℝ) * (Real.pi * ((N : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I := by
    dsimp [z, R]; push_cast; field_simp [hhb.ne']; ring
  have hc1 : Complex.coth ((hb : ℂ) * z / 2) = (Real.tanh (hb * x / 2) : ℂ) := by
    rw [hbz]; exact coth_add_pi_half_eq_tanh _ N (Or.inr rfl)
  have hc2 : Complex.coth ((hb : ℂ) * ((ω : ℂ) - z) / 2) =
      (Real.tanh (hb * (ω - x) / 2) : ℂ) := by
    rw [hbzw]; exact coth_add_pi_half_eq_tanh _ N (Or.inl rfl)
  rw [freqIntegrandD_def, freqD_def, freqD_def,
    Complex.mulCoth_of_ne_zero
      (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hhb.ne') hzw) two_ne_zero),
    Complex.mulCoth_of_ne_zero
      (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hhb.ne') hz0) two_ne_zero),
    hc1, hc2]
  push_cast; ring

/-- Exponential decay bound for the hyperbolic-tangent factor along the bottom contour edge. -/
theorem tanh_add_tanh_bound {hb : ℝ} (hhb : 0 < hb) (ω x : ℝ) :
    |(hb / 2) * (Real.tanh (hb * (ω - x) / 2) + Real.tanh (hb * x / 2))| ≤
      2 * hb * |Real.sinh (hb * ω / 2)| * Real.exp (hb * |ω| / 2) * Real.exp (-hb * |x|) := by
  have hcosh_lb (t : ℝ) : Real.exp |t| / 2 ≤ Real.cosh t := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    · rw [abs_of_nonpos ht, Real.cosh_eq]; linarith [Real.exp_pos t]
  have h1 : Real.tanh (hb * (ω - x) / 2) + Real.tanh (hb * x / 2) =
      Real.sinh (hb * ω / 2) / (Real.cosh (hb * (ω - x) / 2) * Real.cosh (hb * x / 2)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_add_div _ _ (Real.cosh_pos _).ne' (Real.cosh_pos _).ne',
      show hb * ω / 2 = hb * (ω - x) / 2 + hb * x / 2 by ring, Real.sinh_add]
  rw [h1, abs_mul, abs_of_pos (half_pos hhb), abs_div,
    abs_of_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))]
  have hden : Real.exp (hb * |x| - hb * |ω| / 2) / 4 ≤
      Real.cosh (hb * (ω - x) / 2) * Real.cosh (hb * x / 2) := by
    have hprod := mul_le_mul (hcosh_lb (hb * (ω - x) / 2)) (hcosh_lb (hb * x / 2))
      (by positivity) (Real.cosh_pos _).le
    have harg : hb * |x| - hb * |ω| / 2 ≤ |hb * (ω - x) / 2| + |hb * x / 2| := by
      simp only [abs_div, abs_mul, abs_of_pos hhb, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have : |x| - |ω| ≤ |ω - x| := by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub x ω
      nlinarith
    have hexp : Real.exp (hb * |x| - hb * |ω| / 2) / 4 ≤
        Real.exp |hb * (ω - x) / 2| / 2 * (Real.exp |hb * x / 2| / 2) := by
      rw [div_mul_div_comm, ← Real.exp_add]; norm_num; gcongr
    exact hexp.trans hprod
  have hinv := (inv_anti₀ (by positivity : 0 < Real.exp (hb * |x| - hb * |ω| / 2) / 4)
    hden).trans_eq (by
      rw [inv_div, div_eq_mul_inv, ← Real.exp_neg,
        show -(hb * |x| - hb * |ω| / 2) = hb * |ω| / 2 + (-hb * |x|) by ring, Real.exp_add])
  rw [div_eq_mul_inv (|Real.sinh (hb * ω / 2)|)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (abs_nonneg _))
    (by positivity)).trans_eq (by ring)

/-- Continuity and dominated exponential bound for `freqIntegrandD` on the bottom contour edge. -/
theorem bottom_edge_cont_and_bound {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω : ℝ) {N : ℕ}
    (hRN : 2 * (a₁.re + |a₁.im| + |a₂.im| + 1) ≤ 2 * Real.pi * ((N : ℝ) + 1 / 2) / hb) :
    let R : ℝ := 2 * Real.pi * ((N : ℝ) + 1 / 2) / hb
    Continuous (fun x : ℝ ↦
        freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) ((x : ℂ) - (R : ℂ) * Complex.I)) ∧
      ∀ x : ℝ, ‖freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) ((x : ℂ) - (R : ℂ) * Complex.I)‖ ≤
        (12 * hb * |Real.sinh (hb * ω / 2)| * Real.exp (hb * |ω| / 2)) * Real.exp (-hb * |x|) := by
  intro R
  refine ⟨continuous_iff_continuousAt.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [funext (bottom_edge_eq a₁ a₂ hhb ω N)]
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero
      (fun h ↦ by linarith [abs_nonneg a₁.im, abs_nonneg a₂.im,
        (by simpa [R] using congrArg Complex.re h : a₁.re - R = 0)])
      (fun h ↦ by linarith [abs_nonneg a₁.im, abs_nonneg a₂.im,
        (by simpa [R] using congrArg Complex.re h : a₂.re + R = 0)]))) (by fun_prop)
  · rw [bottom_edge_eq a₁ a₂ hhb ω N x, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (bottom_rat_norm_le ha₁ ha₂ hRN x) (tanh_add_tanh_bound hhb ω x)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Lower bound $\exp(|\mathrm{Re}(w)|)/4 \le \|\sinh w\|$ for $|\mathrm{Re}(w)| \ge 1$. -/
theorem norm_sinh_ge_of_re {w : ℂ} (hw : 1 ≤ |w.re|) :
    Real.exp |w.re| / 4 ≤ ‖Complex.sinh w‖ :=
  (sinh_abs_ge hw).trans (abs_sinh_re_le_norm_sinh w)

end

end Papers.arxiv_2601_22140

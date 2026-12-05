module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Gargyants, Anna Konovalova, Olga
   Rozanova, "Internal free boundary problem for cold plasma equations", arXiv:2602.03463 (v1),
   https://arxiv.org/abs/2602.03463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03463.ColdPlasmaCharacteristics
public import Papers.arxiv_2602_03463.RarefactionWaves
public import Papers.arxiv_2602_03463.RiemannShockODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conjugation of Singular Shock Waves Across Compression and Rarefaction Regions

This module formalizes the wave conjugation, commensurate periodicity, interior switching
smoothness, and turning-point degeneracy analysis of Lidia Gargyants, Anna Konovalova, and Olga
Rozanova, *Internal free boundary problem for cold plasma equations* (`arXiv:2602.03463v1`), under
standard Lean axioms.

## Main declarations

* `densitySqrtRatio`, `conjugationWeight`, `conjugationWeight_eq_div`: frequency ratio
  `r = \sqrt{n_-}/\sqrt{n_+}` and conjugation weight `C = 1 / (1 - (B_+/B_-) r)`.
* `rarefactionDenom_div_tendsto`, `mul_rarefactionC_tendsto`, `mul_rarefactionA_tendsto`,
  `rarefactionB_tendsto`, `rarefactionD_tendsto`, `conjugationWeight_tendsto`,
  `conjugationWeight_tendsto_at_Tstar`, `conjugationWeight_tendsto_shifted`: endpoint and shifted
  asymptotics of centered affine rarefaction coefficients and conjugation weights.
* `twoSidedConjugation_exactQuotient_tendsto`, `twoSidedConjugation_boundaryVelocity_tendsto`,
  `printed_phidot_limit_discrepancy`, `rightUnperturbedConjugation_tendsto`,
  `leftUnperturbedConjugation_tendsto`: conjugation slope limits at `t = 0` for two-sided and
  one-sided rarefaction regions.
* `shockEnd_amplitude_eq_initial`, `commensurate_char_periodic`,
  `commensurate_shockAmplitude_periodic`, `commensurate_conjugation_velocity_periodic`:
  conservation of the singular mass amplitude `e(T_+) = e(0)` at characteristic intersections and
  periodic invariance of characteristics, shock amplitudes, and conjugation velocities for
  commensurate background frequencies.
* `conjugation_entropyAdmissible_iff_weight_mem_Icc`,
  `conjugation_entropyAdmissible_iff_paramRatio_nonpos`,
  `conjugation_entropyAdmissible_iff_tan_ratio_nonpos`,
  `exists_delta_not_smooth_conjugation_near`: geometric entropy admissibility criterion and loss of
  `C^1`-smoothness at the shock-to-rarefaction conjugation point as `n_- \to n_+`.
* `interiorSwitch_right_deriv_eq_iff`, `interiorSwitch_right_energy_sub`,
  `interiorSwitch_right_energy_eq_iff`, `interiorSwitch_right_rh_eq_iff`,
  `interiorSwitch_left_deriv_eq_iff`, `interiorSwitch_left_energy_sub`,
  `interiorSwitch_left_energy_eq_iff`, `interiorSwitch_left_rh_eq_iff`: mass and energy smoothness
  matching `\Phi'(t_*) = V_\pm(t_*)` at interior switching points along `x_\pm(t_*)`.
* `riemannShock_secondOrderODE_degenerate_of_deriv_eq_zero`,
  `twoSidedRarefaction_energyODE_degenerate_of_deriv_eq_zero`: turning-point degeneracy at points
  where `\Phi'(t) = 0` for both compression-zone shocks and two-sided rarefaction waves.

## Source correspondence

* `Riemann_Lida31_12.tex` (`arXiv:2602.03463v1`):
  * Conjugation slopes and weight limits `\eqref{Phidot}` (Section 5, lines 528–552, 563–566, 588):
    `densitySqrtRatio`, `conjugationWeight`, `conjugationWeight_eq_div`,
    `conjugationWeight_tendsto`, `conjugationWeight_tendsto_at_Tstar`,
    `conjugationWeight_tendsto_shifted`, `twoSidedConjugation_exactQuotient_tendsto`,
    `twoSidedConjugation_boundaryVelocity_tendsto`, `rightUnperturbedConjugation_tendsto`,
    `leftUnperturbedConjugation_tendsto`.
  * End-of-shock amplitude conservation and commensurate periodicity (Section 5, lines 554–566;
    Section 7, line 725): `shockEnd_amplitude_eq_initial`, `commensurate_char_periodic`,
    `commensurate_shockAmplitude_periodic`, `commensurate_conjugation_velocity_periodic`.
  * Geometric entropy obstruction `\eqref{Phin}` and loss of smoothness near `n_- = n_+`
    (Section 5, lines 571–578): `conjugation_entropyAdmissible_iff_weight_mem_Icc`,
    `conjugation_entropyAdmissible_iff_paramRatio_nonpos`,
    `conjugation_entropyAdmissible_iff_tan_ratio_nonpos`,
    `exists_delta_not_smooth_conjugation_near`.
  * Interior switching smoothness `\Phi'(t_*) = V_\pm(t_*)` (Section 5, lines 580–585):
    `interiorSwitch_right_deriv_eq_iff`, `interiorSwitch_right_energy_sub`,
    `interiorSwitch_right_energy_eq_iff`, `interiorSwitch_right_rh_eq_iff`,
    `interiorSwitch_left_deriv_eq_iff`, `interiorSwitch_left_energy_sub`,
    `interiorSwitch_left_energy_eq_iff`, `interiorSwitch_left_rh_eq_iff`.
  * Turning-point degeneracy at `\Phi'(t) = 0` in `\eqref{Phidd}` and `\eqref{eR}`–`\eqref{PhiR}`
    (Section 5, lines 590–591): `riemannShock_secondOrderODE_degenerate_of_deriv_eq_zero`,
    `twoSidedRarefaction_energyODE_degenerate_of_deriv_eq_zero`.

## Formalization Notes

* In `\eqref{Phidot}` (Section 5, lines 537–538 of `arXiv:2602.03463v1`), equating `\eqref{esw}`
  and `\eqref{eR}` cancels `[n]\Phi'(t)` algebraically to yield the quotient
  `\frac{[n V(t)] - [(n - c(t))(a(t)\Phi(t) + b(t))]}{[c(t)]}`. Because `t \cdot a_\pm(t) \to 1`
  and `b_\pm(t) \to 0` as `t \to 0`, along any curve `\Phi` differentiable at `0` with
  `\Phi(0) = 0` the affine velocities `a_\pm(t)\Phi(t) + b_\pm(t)` converge to `\Phi'(0)` rather
  than `V_\pm^0`, so the literal quotient converges identically to `\Phi'(0)`
  (`twoSidedConjugation_exactQuotient_tendsto`) and disagrees with `V_-^0 + C [V]^0` on genuine
  blow-up-free rarefaction systems (`printed_phidot_limit_discrepancy`, with `n_- = 1`, `n_+ = 9`,
  `V_-^0 = 1`, `E_-^0 = -2`, `V_+^0 = 0`, `E_+^0 = -9`, `T_- = -\pi / 2`, where `\Phi'(0) = 1 / 2`
  while `V_-^0 + C [V]^0 = 1 / 4`). Replacing `a_\pm(t)\Phi(t) + b_\pm(t)` by the characteristic
  boundary velocities `V_\pm^0` produces `V_-^0 + C [V]^0`
  (`twoSidedConjugation_boundaryVelocity_tendsto`).
-/

@[expose] public section

namespace Papers.arxiv_2602_03463

open Filter Set Topology
open scoped ContDiff

/-! ### Frequency Ratio and Conjugation Weight -/

/-- Frequency ratio `r = \sqrt{n_-} / \sqrt{n_+}` between the left and right background plasma
oscillation frequencies. -/
noncomputable def densitySqrtRatio (nₘ nₚ : ℝ) : ℝ :=
  Real.sqrt nₘ / Real.sqrt nₚ

/-- Conjugation weight `C = \frac{1}{1 - \frac{B_+}{B_-} r}` governing the boundary-velocity
slope `V_-^0 + C [V]^0` at a two-sided rarefaction conjugation point. -/
noncomputable def conjugationWeight (nₘ nₚ Bₘ Bₚ : ℝ) : ℝ :=
  1 / (1 - (Bₚ / Bₘ) * densitySqrtRatio nₘ nₚ)

theorem densitySqrtRatio_def (nₘ nₚ : ℝ) :
    densitySqrtRatio nₘ nₚ = Real.sqrt nₘ / Real.sqrt nₚ := rfl

theorem conjugationWeight_def (nₘ nₚ Bₘ Bₚ : ℝ) :
    conjugationWeight nₘ nₚ Bₘ Bₚ = 1 / (1 - (Bₚ / Bₘ) * densitySqrtRatio nₘ nₚ) := rfl

/-- Symmetric rational form `C = \frac{B_- \sqrt{n_+}}{B_- \sqrt{n_+} - B_+ \sqrt{n_-}}` of
the conjugation weight when `B_- \ne 0`, `\sqrt{n_+} \ne 0`, and
`B_- \sqrt{n_+} - B_+ \sqrt{n_-} \ne 0`. -/
theorem conjugationWeight_eq_div {nₘ nₚ Bₘ Bₚ : ℝ}
    (hBₘ : Bₘ ≠ 0) (hωₚ : Real.sqrt nₚ ≠ 0)
    (hdenom : Bₘ * Real.sqrt nₚ - Bₚ * Real.sqrt nₘ ≠ 0) :
    conjugationWeight nₘ nₚ Bₘ Bₚ =
      (Bₘ * Real.sqrt nₚ) / (Bₘ * Real.sqrt nₚ - Bₚ * Real.sqrt nₘ) := by
  rw [conjugationWeight_def, densitySqrtRatio_def]
  field_simp [hBₘ, hωₚ, hdenom]

/-! ### Endpoint Asymptotics of Rarefaction Coefficients -/

private lemma sin_sqrt_mul_div_tendsto (n : ℝ) :
    Tendsto (fun t ↦ Real.sin (Real.sqrt n * t) / t) (𝓝[≠] 0) (𝓝 (Real.sqrt n)) := by
  have hd : HasDerivAt (fun s ↦ Real.sin (Real.sqrt n * s)) (Real.sqrt n) 0 := by
    have h := (Real.hasDerivAt_sin (Real.sqrt n * 0)).comp 0
      ((hasDerivAt_id 0).const_mul (Real.sqrt n))
    simpa [Function.comp_def] using h
  simpa [div_eq_inv_mul] using hd.tendsto_slope_zero

private lemma cos_sqrt_mul_sub_one_div_tendsto (n : ℝ) :
    Tendsto (fun t ↦ (Real.cos (Real.sqrt n * t) - 1) / t) (𝓝[≠] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun s ↦ Real.cos (Real.sqrt n * s) - 1) 0 0 := by
    have h := ((Real.hasDerivAt_cos (Real.sqrt n * 0)).comp 0
      ((hasDerivAt_id 0).const_mul (Real.sqrt n))).sub_const 1
    simpa [Function.comp_def] using h
  simpa [div_eq_inv_mul] using hd.tendsto_slope_zero

/-- As `t \to 0` (`t \ne 0`), `rarefactionDenom n B t / t → B * √n`. -/
theorem rarefactionDenom_div_tendsto (n B : ℝ) :
    Tendsto (fun t ↦ rarefactionDenom n B t / t) (𝓝[≠] 0) (𝓝 (B * Real.sqrt n)) := by
  have hd : HasDerivAt (rarefactionDenom n B) (B * Real.sqrt n) 0 := by
    simpa [mul_comm] using rarefactionDenom_hasDerivAt n B 0
  simpa [rarefactionDenom_zero_left, div_eq_inv_mul] using hd.tendsto_slope_zero

/-- As `t \to 0` (`t \ne 0`), `t * rarefactionC n B t → √n / B` for `n > 0` and `B \ne 0`. -/
theorem mul_rarefactionC_tendsto {n B : ℝ} (hn : 0 < n) (hB : B ≠ 0) :
    Tendsto (fun t ↦ t * rarefactionC n B t) (𝓝[≠] 0) (𝓝 (Real.sqrt n / B)) := by
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hden0 : B * Real.sqrt n ≠ 0 := mul_ne_zero hB hω
  have hnum : Tendsto (fun t ↦ n * (B * Real.sin (Real.sqrt n * t) + Real.cos (Real.sqrt n * t)))
      (𝓝[≠] 0) (𝓝 n) := by
    have hc : Continuous
        (fun t ↦ n * (B * Real.sin (Real.sqrt n * t) + Real.cos (Real.sqrt n * t))) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdiv := hnum.div (rarefactionDenom_div_tendsto n B) hden0
  have hlim : n / (B * Real.sqrt n) = Real.sqrt n / B := by
    calc
      n / (B * Real.sqrt n) = Real.sqrt n ^ 2 / (B * Real.sqrt n) := by rw [Real.sq_sqrt hn.le]
      _ = Real.sqrt n / B := by field_simp [hB, hω]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Pi.div_apply, rarefactionC_def]
  field_simp [ht]

/-- As `t \to 0` (`t \ne 0`), `t * rarefactionA n B t → 1` for `n > 0` and `B \ne 0`. -/
theorem mul_rarefactionA_tendsto {n B : ℝ} (hn : 0 < n) (hB : B ≠ 0) :
    Tendsto (fun t ↦ t * rarefactionA n B t) (𝓝[≠] 0) (𝓝 1) := by
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hden0 : B * Real.sqrt n ≠ 0 := mul_ne_zero hB hω
  have hnum : Tendsto
      (fun t ↦ Real.sqrt n * (B * Real.cos (Real.sqrt n * t) - Real.sin (Real.sqrt n * t)))
      (𝓝[≠] 0) (𝓝 (Real.sqrt n * B)) := by
    have hc : Continuous
        (fun t ↦ Real.sqrt n * (B * Real.cos (Real.sqrt n * t) - Real.sin (Real.sqrt n * t))) :=
      by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdiv := hnum.div (rarefactionDenom_div_tendsto n B) hden0
  rw [mul_comm (Real.sqrt n) B, div_self hden0] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Pi.div_apply, rarefactionA_def]
  field_simp [ht]

/-- As `t \to 0` (`t \ne 0`), `rarefactionB n B V₀ E₀ t → 0` for `n > 0` and `B \ne 0`. -/
theorem rarefactionB_tendsto {n B : ℝ} (hn : 0 < n) (hB : B ≠ 0) (V₀ E₀ : ℝ) :
    Tendsto (rarefactionB n B V₀ E₀) (𝓝[≠] 0) (𝓝 0) := by
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hden0 : B * Real.sqrt n ≠ 0 := mul_ne_zero hB hω
  have hnum : Tendsto
      (fun t ↦ ((B * E₀ - Real.sqrt n * V₀) / Real.sqrt n) *
        ((Real.cos (Real.sqrt n * t) - 1) / t))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using (cos_sqrt_mul_sub_one_div_tendsto n).const_mul
      ((B * E₀ - Real.sqrt n * V₀) / Real.sqrt n)
  have hdiv := hnum.div (rarefactionDenom_div_tendsto n B) hden0
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Pi.div_apply, rarefactionB_def]
  field_simp [ht, hω]

/-- As `t \to 0` (`t \ne 0`), `rarefactionD n B V₀ E₀ t → E₀ - (√n / B) * V₀` for `n > 0` and
`B \ne 0`. -/
theorem rarefactionD_tendsto {n B : ℝ} (hn : 0 < n) (hB : B ≠ 0) (V₀ E₀ : ℝ) :
    Tendsto (rarefactionD n B V₀ E₀) (𝓝[≠] 0) (𝓝 (E₀ - (Real.sqrt n / B) * V₀)) := by
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hden0 : B * Real.sqrt n ≠ 0 := mul_ne_zero hB hω
  have hnum : Tendsto
      (fun t ↦ (B * E₀ - Real.sqrt n * V₀) * (Real.sin (Real.sqrt n * t) / t))
      (𝓝[≠] 0) (𝓝 ((B * E₀ - Real.sqrt n * V₀) * Real.sqrt n)) :=
    (sin_sqrt_mul_div_tendsto n).const_mul (B * E₀ - Real.sqrt n * V₀)
  have hdiv := hnum.div (rarefactionDenom_div_tendsto n B) hden0
  have hlim :
      ((B * E₀ - Real.sqrt n * V₀) * Real.sqrt n) / (B * Real.sqrt n) =
        E₀ - (Real.sqrt n / B) * V₀ := by
    field_simp [hB, hω]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Pi.div_apply, rarefactionD_def]
  field_simp [ht]

/-- Small-time limit of the electric-slope ratio:
`\lim_{t \to 0} \frac{c_+(t)}{c_+(t) - c_-(t)} = \frac{1}{1 - (B_+/B_-) r} = C` with
`r = \sqrt{n_-} / \sqrt{n_+}`. -/
theorem conjugationWeight_tendsto {nₘ nₚ Bₘ Bₚ : ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ) (hBₘ : Bₘ ≠ 0) (hBₚ : Bₚ ≠ 0)
    (hdenom : Bₘ * Real.sqrt nₚ - Bₚ * Real.sqrt nₘ ≠ 0) :
    Tendsto (fun t ↦ rarefactionC nₚ Bₚ t / (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t))
      (𝓝[≠] 0) (𝓝 (conjugationWeight nₘ nₚ Bₘ Bₚ)) := by
  have hωₚ : Real.sqrt nₚ ≠ 0 := (Real.sqrt_pos.mpr hnₚ).ne'
  have hlim_den : Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ ≠ 0 := by
    rw [div_sub_div _ _ hBₚ hBₘ]
    refine div_ne_zero (fun h ↦ hdenom ?_) (mul_ne_zero hBₚ hBₘ)
    linear_combination h
  have hdiv := (mul_rarefactionC_tendsto hnₚ hBₚ).div
    ((mul_rarefactionC_tendsto hnₚ hBₚ).sub (mul_rarefactionC_tendsto hnₘ hBₘ)) hlim_den
  have hlim :
      (Real.sqrt nₚ / Bₚ) / (Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ) =
        conjugationWeight nₘ nₚ Bₘ Bₚ := by
    rw [conjugationWeight_eq_div hBₘ hωₚ hdenom]
    field_simp [hBₘ, hBₚ, hωₚ, hdenom]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Pi.div_apply]
  calc
    t * rarefactionC nₚ Bₚ t / (t * rarefactionC nₚ Bₚ t - t * rarefactionC nₘ Bₘ t)
      = (t * rarefactionC nₚ Bₚ t) / (t * (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t)) := by
        ring
    _ = rarefactionC nₚ Bₚ t / (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t) :=
        mul_div_mul_left _ _ ht

private lemma tendsto_sub_nhdsWithin_ne (T₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ t - T₀) (𝓝[≠] T₀) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ ↦ t - T₀) := by fun_prop
    simpa [sub_self] using (hc.tendsto T₀).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_ne_zero.mpr ht

private lemma paramB_ne_zero_of_sin_ne_zero {n T_star : ℝ}
    (hsin : Real.sin (Real.sqrt n * T_star) ≠ 0) :
    rarefactionParamB n T_star ≠ 0 := by
  simp only [rarefactionParamB_def, hsin, ↓reduceIte]
  refine div_ne_zero (fun h1 ↦ hsin ?_) hsin
  have hcos : Real.cos (Real.sqrt n * T_star) = 1 := by linarith
  have hsq := Real.sin_sq_add_cos_sq (Real.sqrt n * T_star)
  rw [hcos] at hsq
  exact sq_eq_zero_iff.mp (by linarith)

private lemma rarefactionDenom_div_sub_tendsto_at_Tstar {n T_star : ℝ}
    (hsin : Real.sin (Real.sqrt n * T_star) ≠ 0) :
    Tendsto
      (fun t ↦ rarefactionDenom n (rarefactionParamB n T_star) t / (t - T_star))
      (𝓝[≠] T_star)
      (𝓝 (-rarefactionParamB n T_star * Real.sqrt n)) := by
  set B := rarefactionParamB n T_star
  have hB_val : B = (1 - Real.cos (Real.sqrt n * T_star)) / Real.sin (Real.sqrt n * T_star) := by
    simp only [B, rarefactionParamB_def, hsin, ↓reduceIte]
  have htrig : B * Real.cos (Real.sqrt n * T_star) - Real.sin (Real.sqrt n * T_star) = -B := by
    rw [hB_val]
    field_simp [hsin]
    linear_combination -Real.sin_sq_add_cos_sq (Real.sqrt n * T_star)
  have hd : HasDerivAt (rarefactionDenom n B) (-B * Real.sqrt n) T_star := by
    refine (rarefactionDenom_hasDerivAt n B T_star).congr_deriv ?_
    rw [htrig]
    ring
  have hd0 : HasDerivAt (fun s ↦ rarefactionDenom n B (s + T_star)) (-B * Real.sqrt n) 0 := by
    have hd' : HasDerivAt (rarefactionDenom n B) (-B * Real.sqrt n) ((0 : ℝ) + T_star) := by
      rwa [zero_add]
    simpa only [Function.comp_def, id_eq, mul_one] using
      hd'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const T_star)
  have hzero : rarefactionDenom n B T_star = 0 :=
    rarefactionDenom_zero_right rfl (Or.inl hsin)
  have hslope0 : Tendsto (fun s ↦ rarefactionDenom n B (s + T_star) / s)
      (𝓝[≠] 0) (𝓝 (-B * Real.sqrt n)) := by
    simpa [zero_add, hzero, div_eq_inv_mul] using hd0.tendsto_slope_zero
  have hcomp := hslope0.comp (tendsto_sub_nhdsWithin_ne T_star)
  refine hcomp.congr (fun t ↦ ?_)
  simp [sub_add_cancel]

private lemma sub_mul_rarefactionC_tendsto_at_Tstar {n T_star : ℝ}
    (hn : 0 < n) (hsin : Real.sin (Real.sqrt n * T_star) ≠ 0) :
    Tendsto (fun t ↦ (t - T_star) * rarefactionC n (rarefactionParamB n T_star) t)
      (𝓝[≠] T_star) (𝓝 (-(Real.sqrt n / rarefactionParamB n T_star))) := by
  set B := rarefactionParamB n T_star
  have hB : B ≠ 0 := paramB_ne_zero_of_sin_ne_zero hsin
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hden0 : -B * Real.sqrt n ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hB) hω
  have hB_val : B = (1 - Real.cos (Real.sqrt n * T_star)) / Real.sin (Real.sqrt n * T_star) := by
    simp only [B, rarefactionParamB_def, hsin, ↓reduceIte]
  have hnum_val :
      n * (B * Real.sin (Real.sqrt n * T_star) + Real.cos (Real.sqrt n * T_star)) = n := by
    rw [hB_val]
    field_simp [hsin]
    ring
  have hnum : Tendsto
      (fun t ↦ n * (B * Real.sin (Real.sqrt n * t) + Real.cos (Real.sqrt n * t)))
      (𝓝[≠] T_star) (𝓝 n) := by
    have hc : Continuous
        (fun t ↦ n * (B * Real.sin (Real.sqrt n * t) + Real.cos (Real.sqrt n * t))) := by
      fun_prop
    simpa [hnum_val] using (hc.tendsto T_star).mono_left nhdsWithin_le_nhds
  have hdiv := hnum.div (rarefactionDenom_div_sub_tendsto_at_Tstar hsin) hden0
  have hlim : n / (-B * Real.sqrt n) = -(Real.sqrt n / B) := by
    calc
      n / (-B * Real.sqrt n) = Real.sqrt n ^ 2 / (-B * Real.sqrt n) := by rw [Real.sq_sqrt hn.le]
      _ = -(Real.sqrt n / B) := by field_simp [hB, hω]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ T_star)
  have hsub : t - T_star ≠ 0 := sub_ne_zero.mpr ht
  simp only [Pi.div_apply, rarefactionC_def, B]
  field_simp [hsub]

/-- Terminal-endpoint limit of the electric-slope ratio as `t \to T_*`: when
`\sin(\sqrt{n_\pm} T_*) \ne 0` and `B_- \sqrt{n_+} - B_+ \sqrt{n_-} \ne 0` for
`B_\pm = rarefactionParamB n_\pm T_*`, the ratio `c_+(t) / (c_+(t) - c_-(t))` converges to the same
conjugation weight `conjugationWeight nₘ nₚ Bₘ Bₚ` as at `t = 0`. -/
theorem conjugationWeight_tendsto_at_Tstar {nₘ nₚ T_star : ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ)
    (hsinₘ : Real.sin (Real.sqrt nₘ * T_star) ≠ 0)
    (hsinₚ : Real.sin (Real.sqrt nₚ * T_star) ≠ 0)
    (hdenom :
      rarefactionParamB nₘ T_star * Real.sqrt nₚ -
        rarefactionParamB nₚ T_star * Real.sqrt nₘ ≠ 0) :
    Tendsto
      (fun t ↦
        rarefactionC nₚ (rarefactionParamB nₚ T_star) t /
          (rarefactionC nₚ (rarefactionParamB nₚ T_star) t -
            rarefactionC nₘ (rarefactionParamB nₘ T_star) t))
      (𝓝[≠] T_star)
      (𝓝 (conjugationWeight nₘ nₚ
        (rarefactionParamB nₘ T_star) (rarefactionParamB nₚ T_star))) := by
  set Bₘ := rarefactionParamB nₘ T_star
  set Bₚ := rarefactionParamB nₚ T_star
  have hBₘ : Bₘ ≠ 0 := paramB_ne_zero_of_sin_ne_zero hsinₘ
  have hBₚ : Bₚ ≠ 0 := paramB_ne_zero_of_sin_ne_zero hsinₚ
  have hωₚ : Real.sqrt nₚ ≠ 0 := (Real.sqrt_pos.mpr hnₚ).ne'
  have hlim_den : -(Real.sqrt nₚ / Bₚ) - -(Real.sqrt nₘ / Bₘ) ≠ 0 := by
    have h1 : -(Real.sqrt nₚ / Bₚ) - -(Real.sqrt nₘ / Bₘ) =
        -(Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ) := by ring
    rw [h1, neg_ne_zero, div_sub_div _ _ hBₚ hBₘ]
    refine div_ne_zero (fun h ↦ hdenom ?_) (mul_ne_zero hBₚ hBₘ)
    linear_combination h
  have hdiv := (sub_mul_rarefactionC_tendsto_at_Tstar hnₚ hsinₚ).div
    ((sub_mul_rarefactionC_tendsto_at_Tstar hnₚ hsinₚ).sub
      (sub_mul_rarefactionC_tendsto_at_Tstar hnₘ hsinₘ)) hlim_den
  have hlim :
      (-(Real.sqrt nₚ / Bₚ)) / (-(Real.sqrt nₚ / Bₚ) - -(Real.sqrt nₘ / Bₘ)) =
        conjugationWeight nₘ nₚ Bₘ Bₚ := by
    have hcancel :
        (-(Real.sqrt nₚ / Bₚ)) / (-(Real.sqrt nₚ / Bₚ) - -(Real.sqrt nₘ / Bₘ)) =
          (Real.sqrt nₚ / Bₚ) / (Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ) := by
      have h1 : -(Real.sqrt nₚ / Bₚ) = (-1) * (Real.sqrt nₚ / Bₚ) := by ring
      have h2 : -(Real.sqrt nₚ / Bₚ) - -(Real.sqrt nₘ / Bₘ) =
          (-1) * (Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ) := by ring
      rw [h2, h1, mul_div_mul_left _ _ (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [hcancel, conjugationWeight_eq_div hBₘ hωₚ hdenom]
    field_simp [hBₘ, hBₚ, hωₚ, hdenom]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ T_star)
  have hsub : t - T_star ≠ 0 := sub_ne_zero.mpr ht
  simp only [Pi.div_apply]
  calc
    (t - T_star) * rarefactionC nₚ Bₚ t /
        ((t - T_star) * rarefactionC nₚ Bₚ t - (t - T_star) * rarefactionC nₘ Bₘ t)
      = ((t - T_star) * rarefactionC nₚ Bₚ t) /
          ((t - T_star) * (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t)) := by ring
    _ = rarefactionC nₚ Bₚ t / (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t) :=
        mul_div_mul_left _ _ hsub

/-- Shifted conjugation-weight limit at an arbitrary rarefaction origin `T_0`: as `t \to T_0`
(`t \ne T_0`), `c_+(t - T_0) / (c_+(t - T_0) - c_-(t - T_0))` converges to
`conjugationWeight nₘ nₚ Bₘ Bₚ`. -/
theorem conjugationWeight_tendsto_shifted {nₘ nₚ Bₘ Bₚ : ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ) (hBₘ : Bₘ ≠ 0) (hBₚ : Bₚ ≠ 0)
    (hdenom : Bₘ * Real.sqrt nₚ - Bₚ * Real.sqrt nₘ ≠ 0) (T₀ : ℝ) :
    Tendsto
      (fun t ↦
        rarefactionC nₚ Bₚ (t - T₀) /
          (rarefactionC nₚ Bₚ (t - T₀) - rarefactionC nₘ Bₘ (t - T₀)))
      (𝓝[≠] T₀) (𝓝 (conjugationWeight nₘ nₚ Bₘ Bₚ)) :=
  (conjugationWeight_tendsto hnₘ hnₚ hBₘ hBₚ hdenom).comp (tendsto_sub_nhdsWithin_ne T₀)

/-! ### Conjugation Slope Equations at `t = 0` -/

/-- Exact `t \to 0` limit of the literal conjugation quotient: for any curve `\Phi` differentiable
at `0` with `\Phi(0) = 0`, the rarefaction velocity `a_\pm(t)\Phi(t) + b_\pm(t)` converges to
`\Phi'(0)` and the quotient
`\frac{[n V(t)] - [(n - c(t))(a(t)\Phi(t) + b(t))]}{[c(t)]}` converges identically to `\Phi'(0)`. -/
theorem twoSidedConjugation_exactQuotient_tendsto {nₘ nₚ Bₘ Bₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ' : ℝ}
    {Φ : ℝ → ℝ} (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ) (hBₘ : Bₘ ≠ 0) (hBₚ : Bₚ ≠ 0)
    (hdenom : Bₘ * Real.sqrt nₚ - Bₚ * Real.sqrt nₘ ≠ 0)
    (hΦ0 : Φ 0 = 0) (hΦ : HasDerivAt Φ Φ' 0) :
    Tendsto
      (fun t ↦
        ((nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t) -
          ((nₚ - rarefactionC nₚ Bₚ t) *
              (rarefactionA nₚ Bₚ t * Φ t + rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t) -
            (nₘ - rarefactionC nₘ Bₘ t) *
              (rarefactionA nₘ Bₘ t * Φ t + rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t))) /
        (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t))
      (𝓝[≠] 0) (𝓝 Φ') := by
  have hslope : Tendsto (fun t ↦ Φ t / t) (𝓝[≠] 0) (𝓝 Φ') := by
    simpa [hΦ0, div_eq_inv_mul] using hΦ.tendsto_slope_zero
  have hvel : ∀ {n B V₀ E₀ : ℝ}, 0 < n → B ≠ 0 →
      Tendsto (fun t ↦ rarefactionA n B t * Φ t + rarefactionB n B V₀ E₀ t) (𝓝[≠] 0) (𝓝 Φ') := by
    intro n B V₀ E₀ hn hB
    have hprod : Tendsto (fun t ↦ (t * rarefactionA n B t) * (Φ t / t)) (𝓝[≠] 0) (𝓝 (1 * Φ')) :=
      (mul_rarefactionA_tendsto hn hB).mul hslope
    have hsum := hprod.add (rarefactionB_tendsto hn hB V₀ E₀)
    rw [one_mul, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hmul : (t * rarefactionA n B t) * (Φ t / t) = rarefactionA n B t * Φ t := by
      field_simp [ht]
    rw [hmul]
  have hterm : ∀ {n B V₀ E₀ : ℝ}, 0 < n → B ≠ 0 →
      Tendsto
        (fun t ↦ t * ((n - rarefactionC n B t) *
          (rarefactionA n B t * Φ t + rarefactionB n B V₀ E₀ t)))
        (𝓝[≠] 0) (𝓝 (-(Real.sqrt n / B) * Φ')) := by
    intro n B V₀ E₀ hn hB
    have htc : Tendsto (fun t ↦ t * (n - rarefactionC n B t)) (𝓝[≠] 0)
        (𝓝 (0 * n - Real.sqrt n / B)) := by
      have hsub := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const n).sub
        (mul_rarefactionC_tendsto hn hB)
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [id_eq]
      ring
    rw [zero_mul, zero_sub] at htc
    simpa [mul_assoc] using htc.mul (hvel hn hB)
  have hflux_lim :
      Tendsto (fun t ↦ t * (nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t))
        (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous
        (fun t ↦ t * (nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t)) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnum_lim :
      Tendsto
        (fun t ↦ t * ((nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t) -
          ((nₚ - rarefactionC nₚ Bₚ t) *
              (rarefactionA nₚ Bₚ t * Φ t + rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t) -
            (nₘ - rarefactionC nₘ Bₘ t) *
              (rarefactionA nₘ Bₘ t * Φ t + rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t))))
        (𝓝[≠] 0) (𝓝 ((Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ) * Φ')) := by
    have h := hflux_lim.sub ((hterm (V₀ := Vₚ₀) (E₀ := Eₚ₀) hnₚ hBₚ).sub
      (hterm (V₀ := Vₘ₀) (E₀ := Eₘ₀) hnₘ hBₘ))
    have hlim :
        0 - (-(Real.sqrt nₚ / Bₚ) * Φ' - -(Real.sqrt nₘ / Bₘ) * Φ') =
          (Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ) * Φ' := by ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    ring
  have hden_lim :
      Tendsto (fun t ↦ t * (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t))
        (𝓝[≠] 0) (𝓝 (Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ)) := by
    have h := (mul_rarefactionC_tendsto hnₚ hBₚ).sub (mul_rarefactionC_tendsto hnₘ hBₘ)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    ring
  have hlim_den : Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ ≠ 0 := by
    rw [div_sub_div _ _ hBₚ hBₘ]
    refine div_ne_zero (fun h ↦ hdenom ?_) (mul_ne_zero hBₚ hBₘ)
    linear_combination h
  have hquot := hnum_lim.div hden_lim hlim_den
  rw [mul_div_cancel_left₀ _ hlim_den] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Pi.div_apply]
  exact mul_div_mul_left _ _ ht

/-- Boundary-velocity conjugation limit: replacing the rarefaction edge velocities `a_\pm \Phi +
b_\pm` in the singular conjugation balance `[c(t)] \Phi'(0) = c_+(t) V_+^0 - c_-(t) V_-^0` yields
`\lim_{t \to 0} \frac{c_+(t) V_+^0 - c_-(t) V_-^0}{c_+(t) - c_-(t)} = V_-^0 + C (V_+^0 - V_-^0)`.
-/
theorem twoSidedConjugation_boundaryVelocity_tendsto {nₘ nₚ Bₘ Bₚ : ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ) (hBₘ : Bₘ ≠ 0) (hBₚ : Bₚ ≠ 0)
    (hdenom : Bₘ * Real.sqrt nₚ - Bₚ * Real.sqrt nₘ ≠ 0) (Vₘ₀ Vₚ₀ : ℝ) :
    Tendsto
      (fun t ↦ (rarefactionC nₚ Bₚ t * Vₚ₀ - rarefactionC nₘ Bₘ t * Vₘ₀) /
        (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t))
      (𝓝[≠] 0) (𝓝 (Vₘ₀ + conjugationWeight nₘ nₚ Bₘ Bₚ * (Vₚ₀ - Vₘ₀))) := by
  have hlim_den : Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ ≠ 0 := by
    rw [div_sub_div _ _ hBₚ hBₘ]
    refine div_ne_zero (fun h ↦ hdenom ?_) (mul_ne_zero hBₚ hBₘ)
    linear_combination h
  have h := ((conjugationWeight_tendsto hnₘ hnₚ hBₘ hBₚ hdenom).mul_const (Vₚ₀ - Vₘ₀)).const_add Vₘ₀
  refine h.congr' ?_
  have hne_ev : ∀ᶠ t in 𝓝[≠] 0, rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t ≠ 0 := by
    have hden_lim :
        Tendsto (fun t ↦ t * (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t))
          (𝓝[≠] 0) (𝓝 (Real.sqrt nₚ / Bₚ - Real.sqrt nₘ / Bₘ)) := by
      have hsub := (mul_rarefactionC_tendsto hnₚ hBₚ).sub (mul_rarefactionC_tendsto hnₘ hBₘ)
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      ring
    filter_upwards [hden_lim.eventually_ne hlim_den, self_mem_nhdsWithin] with t ht _
    exact right_ne_zero_of_mul ht
  filter_upwards [hne_ev] with t ht
  field_simp [ht]
  ring

private lemma sqrt_nine_wc : Real.sqrt 9 = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma cos_three_mul_wc (x : ℝ) :
    Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := by
  have h : 3 * x = 2 * x + x := by ring
  rw [h, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination -3 * Real.cos x * Real.sin_sq_add_cos_sq x

private lemma sin_neg_pi_div_two : Real.sin (-Real.pi / 2) = -1 := by
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]

private lemma cos_neg_pi_div_two : Real.cos (-Real.pi / 2) = 0 := by
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]

private lemma sin_neg_three_pi_div_two : Real.sin (3 * (-Real.pi / 2)) = 1 := by
  rw [show 3 * (-Real.pi / 2) = -(Real.pi / 2 + Real.pi) by ring,
    Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_two, neg_neg]

private lemma cos_neg_three_pi_div_two : Real.cos (3 * (-Real.pi / 2)) = 0 := by
  rw [show 3 * (-Real.pi / 2) = -(Real.pi / 2 + Real.pi) by ring,
    Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

private lemma phidot_witness_char_lt {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) 0) :
    charPosition 1 1 (-2) 0 t < charPosition 9 0 (-9) 0 t := by
  set s := -t
  have hs : s ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ht_eq : t = -s := by ring
  have hsin_pos : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [Real.pi_pos, hs.2])
  have hsin_le : Real.sin s ≤ 1 := Real.sin_le_one s
  set c := Real.cos s
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
  have hsc := Real.sin_sq_add_cos_sq s
  have hc_lt : c < 1 := by nlinarith
  have hdiff : charPosition 9 0 (-9) 0 t - charPosition 1 1 (-2) 0 t =
      Real.sin s - (1 - c) * (1 - 4 * c - 4 * c ^ 2) := by
    rw [ht_eq]
    simp only [charPosition_def, sqrt_nine_wc, Real.sqrt_one, one_mul, mul_neg,
      Real.sin_neg, Real.cos_neg, cos_three_mul_wc]
    dsimp only [c]
    ring
  have h1 : (1 - c) * (1 - 4 * c - 4 * c ^ 2) < (1 - c) ^ 2 := by
    have : 0 < (1 - c) * (3 * c + 4 * c ^ 2) := mul_pos (by linarith) (by positivity)
    nlinarith
  have h2 : (1 - c) ^ 2 < 1 - c ^ 2 := by nlinarith
  have h3 : Real.sin s ^ 2 ≤ Real.sin s := by nlinarith
  have hpos : 0 < charPosition 9 0 (-9) 0 t - charPosition 1 1 (-2) 0 t := by
    rw [hdiff]
    linarith
  exact sub_pos.mp hpos

private lemma phidot_witness_denom_ne {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) 0) :
    rarefactionDenom 1 (-1) t ≠ 0 ∧ rarefactionDenom 9 1 t ≠ 0 := by
  set s := -t
  have hs : s ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ht_eq : t = -s := by ring
  refine ⟨?_, ?_⟩
  · have heq : rarefactionDenom 1 (-1) t = Real.sin s + Real.cos s - 1 := by
      rw [ht_eq]
      simp only [rarefactionDenom_def, Real.sqrt_one, one_mul, Real.sin_neg, Real.cos_neg]
      ring
    have hsin : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [Real.pi_pos, hs.2])
    have hcos : 0 < Real.cos s :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
    have hpos : 0 < Real.sin s + Real.cos s - 1 := by
      nlinarith [Real.sin_sq_add_cos_sq s, mul_pos hsin hcos]
    rw [heq]
    exact hpos.ne'
  · set u := 3 * s / 2
    have hu_pos : 0 < u := by dsimp only [u]; linarith [hs.1]
    have hu_lt : u < 3 * Real.pi / 4 := by dsimp only [u]; linarith [hs.2]
    have heq : rarefactionDenom 9 1 t = -2 * Real.sin u * (Real.sin u + Real.cos u) := by
      have h3s : 3 * s = 2 * u := by ring
      rw [ht_eq]
      simp only [rarefactionDenom_def, sqrt_nine_wc, mul_neg, Real.sin_neg, Real.cos_neg]
      rw [h3s, Real.sin_two_mul, Real.cos_two_mul']
      linear_combination Real.sin_sq_add_cos_sq u
    have hsin_u : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
    have hsum_pos : 0 < Real.sin u + Real.cos u := by
      by_cases hle : u ≤ Real.pi / 2
      · have hcos_u : 0 ≤ Real.cos u :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
        linarith
      · push Not at hle
        set v := u - Real.pi / 2
        have hu_eq : u = v + Real.pi / 2 := by ring
        rw [hu_eq, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
        have hv_pos : 0 < v := by dsimp only [v]; linarith
        have hv_lt : v < Real.pi / 4 := by dsimp only [v]; linarith
        have hcos_v : 0 < Real.cos v :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hsin_v : 0 < Real.sin v :=
          Real.sin_pos_of_pos_of_lt_pi hv_pos (by linarith [Real.pi_pos])
        have hcos_2v : 0 < Real.cos (2 * v) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
        rw [Real.cos_two_mul'] at hcos_2v
        nlinarith
    have hneg : rarefactionDenom 9 1 t < 0 := by
      rw [heq]
      nlinarith
    exact hneg.ne

/-- Counterexample on a blow-up-free rarefaction system (`n_- = 1`, `n_+ = 9`, `V_-^0 = 1`,
`E_-^0 = -2`, `V_+^0 = 0`, `E_+^0 = -9`, rarefaction endpoint `T_- = -\pi / 2 < 0` with
`B_- = rarefactionParamB 1 T_- = -1`, `B_+ = rarefactionParamB 9 T_- = 1`,
`x_-(T_-) = x_+(T_-) = 1`, `x_-(t) < x_+(t)` and `rarefactionDenom \ne 0` throughout `(T_-, 0)`,
and entropy-admissible smooth trajectory `\Phi(t) = t / 2`) showing that the literal quotient limit
as `t \to 0` equals `\Phi'(0) = 1 / 2`, whereas the boundary-velocity formula
`V_-^0 + C (V_+^0 - V_-^0)` equals `1 / 4`. -/
theorem printed_phidot_limit_discrepancy :
    ∃ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ T_m Φ' : ℝ) (Φ : ℝ → ℝ),
      let Bₘ := rarefactionParamB nₘ T_m
      let Bₚ := rarefactionParamB nₚ T_m
      0 < nₘ ∧ 0 < nₚ ∧ T_m < 0 ∧ Vₚ₀ < Vₘ₀ ∧ Eₚ₀ < Eₘ₀ ∧
      Bₘ ≠ 0 ∧ Bₚ ≠ 0 ∧ Bₘ * Real.sqrt nₚ - Bₚ * Real.sqrt nₘ ≠ 0 ∧
      charPosition nₘ Vₘ₀ Eₘ₀ 0 T_m = charPosition nₚ Vₚ₀ Eₚ₀ 0 T_m ∧
      (∀ t ∈ Set.Ioo T_m 0,
        charPosition nₘ Vₘ₀ Eₘ₀ 0 t < charPosition nₚ Vₚ₀ Eₚ₀ 0 t) ∧
      (∀ t ∈ Set.Ioo T_m 0,
        rarefactionDenom nₘ Bₘ t ≠ 0 ∧ rarefactionDenom nₚ Bₚ t ≠ 0) ∧
      Φ 0 = 0 ∧ HasDerivAt Φ Φ' 0 ∧
      IsGeometricEntropyAdmissible Vₘ₀ Vₚ₀ Φ' ∧
      IsGeometricEntropyAdmissible Vₘ₀ Vₚ₀
        (Vₘ₀ + conjugationWeight nₘ nₚ Bₘ Bₚ * (Vₚ₀ - Vₘ₀)) ∧
      Tendsto
        (fun t ↦
          ((nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t) -
            ((nₚ - rarefactionC nₚ Bₚ t) *
                (rarefactionA nₚ Bₚ t * Φ t + rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t) -
              (nₘ - rarefactionC nₘ Bₘ t) *
                (rarefactionA nₘ Bₘ t * Φ t + rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t))) /
          (rarefactionC nₚ Bₚ t - rarefactionC nₘ Bₘ t))
        (𝓝[≠] 0) (𝓝 Φ') ∧
      Φ' ≠ Vₘ₀ + conjugationWeight nₘ nₚ Bₘ Bₚ * (Vₚ₀ - Vₘ₀) := by
  have hBm : rarefactionParamB 1 (-Real.pi / 2) = -1 := by
    simp only [rarefactionParamB_def, Real.sqrt_one, one_mul, sin_neg_pi_div_two,
      cos_neg_pi_div_two]
    norm_num
  have hBp : rarefactionParamB 9 (-Real.pi / 2) = 1 := by
    simp only [rarefactionParamB_def, sqrt_nine_wc, sin_neg_three_pi_div_two,
      cos_neg_three_pi_div_two]
    norm_num
  have hden : rarefactionParamB 1 (-Real.pi / 2) * Real.sqrt 9 -
      rarefactionParamB 9 (-Real.pi / 2) * Real.sqrt 1 ≠ 0 := by
    rw [hBm, hBp, sqrt_nine_wc, Real.sqrt_one]
    norm_num
  have hdΦ : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
  refine ⟨1, 9, 1, -2, 0, -9, -Real.pi / 2, 1 / 2, fun t ↦ t / 2, ?_⟩
  dsimp only
  refine ⟨by norm_num, by norm_num, by linarith [Real.pi_pos], by norm_num, by norm_num,
    by rw [hBm]; norm_num, by rw [hBp]; norm_num, hden, ?_,
    fun t ht ↦ phidot_witness_char_lt ht, ?_,
    by norm_num, hdΦ, ?_, ?_, ?_, ?_⟩
  · simp only [charPosition_def, Real.sqrt_one, sqrt_nine_wc, one_mul,
      sin_neg_pi_div_two, cos_neg_pi_div_two, sin_neg_three_pi_div_two, cos_neg_three_pi_div_two]
    norm_num
  · intro t ht
    rw [hBm, hBp]
    exact phidot_witness_denom_ne ht
  · rw [isGeometricEntropyAdmissible_of_gt (by norm_num)]
    norm_num
  · rw [isGeometricEntropyAdmissible_of_gt (by norm_num), conjugationWeight_def,
      densitySqrtRatio_def, hBm, hBp, Real.sqrt_one, sqrt_nine_wc]
    norm_num
  · exact twoSidedConjugation_exactQuotient_tendsto
      (by norm_num) (by norm_num) (by rw [hBm]; norm_num) (by rw [hBp]; norm_num)
      hden (by norm_num) hdΦ
  · rw [conjugationWeight_def, densitySqrtRatio_def, hBm, hBp, Real.sqrt_one, sqrt_nine_wc]
    norm_num

/-- One-sided rarefaction conjugation limit when the right region is unperturbed: matching the
shock mass rate with the unperturbed right state gives `\Phi'(0) = V_-^0`. -/
theorem rightUnperturbedConjugation_tendsto {nₘ Bₘ : ℝ} (hnₘ : 0 < nₘ) (hBₘ : Bₘ ≠ 0)
    (Vₘ₀ Eₘ₀ : ℝ) :
    Tendsto
      (fun t ↦ Vₘ₀ + nₘ * (charVelocity nₘ Vₘ₀ Eₘ₀ t - Vₘ₀) / rarefactionC nₘ Bₘ t)
      (𝓝[≠] 0) (𝓝 Vₘ₀) := by
  have hωₘ : Real.sqrt nₘ ≠ 0 := (Real.sqrt_pos.mpr hnₘ).ne'
  have hlim_c : Real.sqrt nₘ / Bₘ ≠ 0 := div_ne_zero hωₘ hBₘ
  have hnum : Tendsto (fun t ↦ t * (nₘ * (charVelocity nₘ Vₘ₀ Eₘ₀ t - Vₘ₀))) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t ↦ t * (nₘ * (charVelocity nₘ Vₘ₀ Eₘ₀ t - Vₘ₀))) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hquot := hnum.div (mul_rarefactionC_tendsto hnₘ hBₘ) hlim_c
  rw [zero_div] at hquot
  have htot := hquot.const_add Vₘ₀
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ ht]

/-- One-sided rarefaction conjugation limit when the left region is unperturbed: matching the shock
mass rate with the unperturbed left state gives `\Phi'(0) = V_+^0`. -/
theorem leftUnperturbedConjugation_tendsto {nₚ Bₚ : ℝ} (hnₚ : 0 < nₚ) (hBₚ : Bₚ ≠ 0)
    (Vₚ₀ Eₚ₀ : ℝ) :
    Tendsto
      (fun t ↦ Vₚ₀ + nₚ * (charVelocity nₚ Vₚ₀ Eₚ₀ t - Vₚ₀) / rarefactionC nₚ Bₚ t)
      (𝓝[≠] 0) (𝓝 Vₚ₀) :=
  rightUnperturbedConjugation_tendsto hnₚ hBₚ Vₚ₀ Eₚ₀

/-! ### End-of-Shock Amplitude Conservation & Commensurate Periodicity -/

/-- End-of-shock amplitude conservation: if a singular shock starts at `\Phi(0) = 0` and
terminates at time `T_+` on the intersection of the bounding characteristics
`\Phi(T_+) = x_-(T_+) = x_+(T_+)`, then
`e(T_+) = -(E_+(T_+) - E_-(T_+)) + (n_+ - n_-)\Phi(T_+) = -(E_+^0 - E_-^0) = e(0)`. -/
theorem shockEnd_amplitude_eq_initial {nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Tₚ : ℝ} {Φ : ℝ → ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ) (hΦ0 : Φ 0 = 0)
    (hΦT_m : Φ Tₚ = charPosition nₘ Vₘ₀ Eₘ₀ 0 Tₚ)
    (hΦT_p : Φ Tₚ = charPosition nₚ Vₚ₀ Eₚ₀ 0 Tₚ) :
    riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 (Φ Tₚ) Tₚ =
      riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 (Φ 0) 0 := by
  have hlin_m := charField_sub_mul_charPosition hnₘ Vₘ₀ Eₘ₀ 0 Tₚ
  have hlin_p := charField_sub_mul_charPosition hnₚ Vₚ₀ Eₚ₀ 0 Tₚ
  simp only [sub_zero] at hlin_m hlin_p
  rw [riemannShockAmplitude_def, riemannShockAmplitude_def, hΦ0, sub_zero, sub_zero]
  simp only [charField_zero, mul_zero, add_zero]
  linear_combination -hlin_p + hlin_m + nₚ * hΦT_p - nₘ * hΦT_m

private lemma single_char_periodic {n L : ℝ} {k : ℤ}
    (hk : Real.sqrt n * L = 2 * Real.pi * (k : ℝ)) (V₀ E₀ x₀ t : ℝ) :
    charVelocity n V₀ E₀ (t + L) = charVelocity n V₀ E₀ t ∧
      charField n V₀ E₀ (t + L) = charField n V₀ E₀ t ∧
      charPosition n V₀ E₀ x₀ (t + L) = charPosition n V₀ E₀ x₀ t ∧
      rarefactionParamB n (t + L) = rarefactionParamB n t := by
  have harg : Real.sqrt n * (t + L) = Real.sqrt n * t + (k : ℝ) * (2 * Real.pi) := by
    linear_combination hk
  have hsin : Real.sin (Real.sqrt n * (t + L)) = Real.sin (Real.sqrt n * t) := by
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hcos : Real.cos (Real.sqrt n * (t + L)) = Real.cos (Real.sqrt n * t) := by
    rw [harg, Real.cos_add_int_mul_two_pi]
  simp only [charVelocity_def, charField_def, charPosition_def, rarefactionParamB_def, hsin, hcos]
  exact ⟨ trivial, trivial, trivial, trivial ⟩

/-- Commensurate-frequency periodicity: when `\sqrt{n_-} L = 2 \pi k_-` and
`\sqrt{n_+} L = 2 \pi k_+` for integers `k_-, k_+ \in \mathbb{Z}`, all Lagrangian characteristic
velocities, electric fields, trajectory positions, and rarefaction parameters `B_\pm` on both sides
have common period `L`. -/
theorem commensurate_char_periodic {nₘ nₚ L : ℝ} {kₘ kₚ : ℤ}
    (hkₘ : Real.sqrt nₘ * L = 2 * Real.pi * (kₘ : ℝ))
    (hkₚ : Real.sqrt nₚ * L = 2 * Real.pi * (kₚ : ℝ))
    (Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ x₀ t : ℝ) :
    charVelocity nₘ Vₘ₀ Eₘ₀ (t + L) = charVelocity nₘ Vₘ₀ Eₘ₀ t ∧
      charField nₘ Vₘ₀ Eₘ₀ (t + L) = charField nₘ Vₘ₀ Eₘ₀ t ∧
      charPosition nₘ Vₘ₀ Eₘ₀ x₀ (t + L) = charPosition nₘ Vₘ₀ Eₘ₀ x₀ t ∧
      rarefactionParamB nₘ (t + L) = rarefactionParamB nₘ t ∧
      charVelocity nₚ Vₚ₀ Eₚ₀ (t + L) = charVelocity nₚ Vₚ₀ Eₚ₀ t ∧
      charField nₚ Vₚ₀ Eₚ₀ (t + L) = charField nₚ Vₚ₀ Eₚ₀ t ∧
      charPosition nₚ Vₚ₀ Eₚ₀ x₀ (t + L) = charPosition nₚ Vₚ₀ Eₚ₀ x₀ t ∧
      rarefactionParamB nₚ (t + L) = rarefactionParamB nₚ t := by
  obtain ⟨hVm, hEm, hxm, hBm⟩ := single_char_periodic hkₘ Vₘ₀ Eₘ₀ x₀ t
  obtain ⟨hVp, hEp, hxp, hBp⟩ := single_char_periodic hkₚ Vₚ₀ Eₚ₀ x₀ t
  exact ⟨hVm, hEm, hxm, hBm, hVp, hEp, hxp, hBp⟩

/-- Periodic shock-amplitude matching for commensurate frequencies: if
`\sqrt{n_\pm} L = 2 \pi k_\pm`, `T_+ = T_- + L`, and `\Phi(T_+) = \Phi(T_-)`, then
`e(T_+) = e(T_-)`. -/
theorem commensurate_shockAmplitude_periodic {nₘ nₚ L Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ Tₘ Tₚ : ℝ}
    {kₘ kₚ : ℤ} {Φ : ℝ → ℝ}
    (hkₘ : Real.sqrt nₘ * L = 2 * Real.pi * (kₘ : ℝ))
    (hkₚ : Real.sqrt nₚ * L = 2 * Real.pi * (kₚ : ℝ))
    (hT : Tₚ = Tₘ + L) (hΦ : Φ Tₚ = Φ Tₘ) :
    riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ Tₚ) Tₚ =
      riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ Tₘ) Tₘ := by
  obtain ⟨_, hEm, _, _, _, hEp, _, _⟩ :=
    commensurate_char_periodic hkₘ hkₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 Tₘ
  rw [riemannShockAmplitude_def, riemannShockAmplitude_def, hΦ, hT, hEm, hEp]

/-- Periodic boundary-velocity conjugation slope matching for commensurate frequencies: if
`\sqrt{n_\pm} L = 2 \pi k_\pm` and `T_+ = T_- + L`, then the boundary-velocity conjugation slope
`V_-(T) + C(T) [V(T)]` takes identical values at `T_+` and `T_-`. -/
theorem commensurate_conjugation_velocity_periodic {nₘ nₚ L Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Tₘ Tₚ : ℝ}
    {kₘ kₚ : ℤ}
    (hkₘ : Real.sqrt nₘ * L = 2 * Real.pi * (kₘ : ℝ))
    (hkₚ : Real.sqrt nₚ * L = 2 * Real.pi * (kₚ : ℝ))
    (hT : Tₚ = Tₘ + L) :
    charVelocity nₘ Vₘ₀ Eₘ₀ Tₚ +
        conjugationWeight nₘ nₚ (rarefactionParamB nₘ Tₚ) (rarefactionParamB nₚ Tₚ) *
          jump (charVelocity nₘ Vₘ₀ Eₘ₀ Tₚ) (charVelocity nₚ Vₚ₀ Eₚ₀ Tₚ) =
      charVelocity nₘ Vₘ₀ Eₘ₀ Tₘ +
        conjugationWeight nₘ nₚ (rarefactionParamB nₘ Tₘ) (rarefactionParamB nₚ Tₘ) *
          jump (charVelocity nₘ Vₘ₀ Eₘ₀ Tₘ) (charVelocity nₚ Vₚ₀ Eₚ₀ Tₘ) := by
  obtain ⟨hVm, _, _, hBm, hVp, _, _, hBp⟩ :=
    commensurate_char_periodic hkₘ hkₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 Tₘ
  rw [hT, hVm, hVp, hBm, hBp]

/-! ### Non-Smoothness Obstruction at the Conjugation Point -/

/-- For a shock wave starting from `(0, 0)` into the right half-plane with `V_+^0 < V_-^0`, the
slope `V_-^0 + C [V]^0` satisfies the geometric entropy condition `V_+^0 ≤ Φ'(0) ≤ V_-^0` if and
only if `0 \le C \le 1`. -/
theorem conjugation_entropyAdmissible_iff_weight_mem_Icc {Vₘ₀ Vₚ₀ C : ℝ} (hV : Vₚ₀ < Vₘ₀) :
    IsGeometricEntropyAdmissible Vₘ₀ Vₚ₀ (Vₘ₀ + C * (Vₚ₀ - Vₘ₀)) ↔ 0 ≤ C ∧ C ≤ 1 := by
  rw [isGeometricEntropyAdmissible_of_gt hV]
  have hneg : Vₚ₀ - Vₘ₀ < 0 := sub_neg.mpr hV
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have : 0 < C * (Vₚ₀ - Vₘ₀) := mul_pos_of_neg_of_neg hlt hneg
      linarith
    · by_contra hgt
      push Not at hgt
      have : C * (Vₚ₀ - Vₘ₀) < 1 * (Vₚ₀ - Vₘ₀) := mul_lt_mul_of_neg_right hgt hneg
      linarith
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · have : 1 * (Vₚ₀ - Vₘ₀) ≤ C * (Vₚ₀ - Vₘ₀) := mul_le_mul_of_nonpos_right h1 hneg.le
      linarith
    · have : C * (Vₚ₀ - Vₘ₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hneg.le
      linarith

/-- For positive densities `n_-, n_+ > 0`, `B_- \ne 0`, and non-singular denominator
`B_- \sqrt{n_+} - B_+ \sqrt{n_-} \ne 0`, the conjugation weight
`C = \frac{1}{1 - (B_+/B_-) r}` satisfies `0 \le C \le 1` if and only if `B_+ / B_- \le 0`. -/
theorem conjugation_entropyAdmissible_iff_paramRatio_nonpos {nₘ nₚ Bₘ Bₚ Vₘ₀ Vₚ₀ : ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ) (hBₘ : Bₘ ≠ 0)
    (hdenom : Bₘ * Real.sqrt nₚ - Bₚ * Real.sqrt nₘ ≠ 0) (hV : Vₚ₀ < Vₘ₀) :
    IsGeometricEntropyAdmissible Vₘ₀ Vₚ₀
        (Vₘ₀ + conjugationWeight nₘ nₚ Bₘ Bₚ * (Vₚ₀ - Vₘ₀)) ↔
      Bₚ / Bₘ ≤ 0 := by
  rw [conjugation_entropyAdmissible_iff_weight_mem_Icc hV, conjugationWeight_def]
  have hωₚ : Real.sqrt nₚ ≠ 0 := (Real.sqrt_pos.mpr hnₚ).ne'
  have hr : 0 < densitySqrtRatio nₘ nₚ :=
    div_pos (Real.sqrt_pos.mpr hnₘ) (Real.sqrt_pos.mpr hnₚ)
  set q := (Bₚ / Bₘ) * densitySqrtRatio nₘ nₚ
  have hq_ne1 : 1 - q ≠ 0 := by
    intro heq
    apply hdenom
    have hmul : Bₚ * Real.sqrt nₘ = Bₘ * Real.sqrt nₚ := by
      dsimp [q, densitySqrtRatio] at heq
      field_simp [hBₘ, hωₚ] at heq
      linarith
    linarith
  constructor
  · rintro ⟨h0, h1⟩
    have hpos : 0 < 1 - q := by
      by_contra hle
      push Not at hle
      have hlt : 1 - q < 0 := lt_of_le_of_ne hle hq_ne1
      have : 1 / (1 - q) < 0 := div_neg_of_pos_of_neg zero_lt_one hlt
      linarith
    have hge1 : 1 ≤ 1 - q := by
      rw [div_le_one hpos] at h1
      exact h1
    have hq_nonpos : q ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_left hq_nonpos hr
  · intro hratio
    have hq_nonpos : q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hratio hr.le
    have hge1 : 1 ≤ 1 - q := by linarith
    have hpos : 0 < 1 - q := by linarith
    exact ⟨div_nonneg zero_le_one hpos.le, (div_le_one hpos).mpr hge1⟩

/-- Expressing `B_\pm = \tan(\sqrt{n_\pm} T_* / 2)`, smooth entropy-admissible conjugation at the
switching point requires `\frac{\tan(\sqrt{n_+} T_* / 2)}{\tan(\sqrt{n_-} T_* / 2)} \le 0`. -/
theorem conjugation_entropyAdmissible_iff_tan_ratio_nonpos {nₘ nₚ T_star Vₘ₀ Vₚ₀ : ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ) (hV : Vₚ₀ < Vₘ₀)
    (hsinₘ : Real.sin (Real.sqrt nₘ * T_star / 2) ≠ 0)
    (hcosₘ : Real.cos (Real.sqrt nₘ * T_star / 2) ≠ 0)
    (hcosₚ : Real.cos (Real.sqrt nₚ * T_star / 2) ≠ 0)
    (hdenom :
      rarefactionParamB nₘ T_star * Real.sqrt nₚ -
        rarefactionParamB nₚ T_star * Real.sqrt nₘ ≠ 0) :
    IsGeometricEntropyAdmissible Vₘ₀ Vₚ₀
        (Vₘ₀ + conjugationWeight nₘ nₚ
          (rarefactionParamB nₘ T_star) (rarefactionParamB nₚ T_star) * (Vₚ₀ - Vₘ₀)) ↔
      Real.tan (Real.sqrt nₚ * T_star / 2) / Real.tan (Real.sqrt nₘ * T_star / 2) ≤ 0 := by
  have hBm : rarefactionParamB nₘ T_star = Real.tan (Real.sqrt nₘ * T_star / 2) :=
    rarefactionParamB_eq_tan_half hcosₘ
  have hBp : rarefactionParamB nₚ T_star = Real.tan (Real.sqrt nₚ * T_star / 2) :=
    rarefactionParamB_eq_tan_half hcosₚ
  have hBm_ne : rarefactionParamB nₘ T_star ≠ 0 := by
    rw [hBm, Real.tan_eq_sin_div_cos]
    exact div_ne_zero hsinₘ hcosₘ
  rw [conjugation_entropyAdmissible_iff_paramRatio_nonpos hnₘ hnₚ hBm_ne hdenom hV, hBm, hBp]

/-- Non-smoothness near equal background densities: for any fixed `n_+ > 0` and `T_* \in \mathbb{R}`
with `\sin(\sqrt{n_+} T_* / 2) \ne 0` and `\cos(\sqrt{n_+} T_* / 2) \ne 0`, there exists
`\delta > 0` such that for all `n_- > 0` with `|n_- - n_+| < \delta`,
`\frac{\tan(\sqrt{n_+} T_* / 2)}{\tan(\sqrt{n_-} T_* / 2)} > 0`, violating the non-positivity
requirement for smooth entropy-admissible conjugation. -/
theorem exists_delta_not_smooth_conjugation_near {nₚ T_star : ℝ}
    (hsinₚ : Real.sin (Real.sqrt nₚ * T_star / 2) ≠ 0)
    (hcosₚ : Real.cos (Real.sqrt nₚ * T_star / 2) ≠ 0) :
    ∃ δ > 0, ∀ nₘ : ℝ, 0 < nₘ → |nₘ - nₚ| < δ →
      0 < Real.tan (Real.sqrt nₚ * T_star / 2) / Real.tan (Real.sqrt nₘ * T_star / 2) := by
  let g : ℝ → ℝ := fun n ↦
    Real.tan (Real.sqrt nₚ * T_star / 2) / Real.tan (Real.sqrt n * T_star / 2)
  have htanₚ : Real.tan (Real.sqrt nₚ * T_star / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hsinₚ hcosₚ
  have harg_cont : Continuous (fun n : ℝ ↦ Real.sqrt n * T_star / 2) := by
    fun_prop
  have htan_cont : ContinuousAt (fun n ↦ Real.tan (Real.sqrt n * T_star / 2)) nₚ := by
    have heq : (fun n ↦ Real.tan (Real.sqrt n * T_star / 2)) =
        fun n ↦ Real.sin (Real.sqrt n * T_star / 2) / Real.cos (Real.sqrt n * T_star / 2) := by
      ext n; exact Real.tan_eq_sin_div_cos _
    rw [heq]
    exact (Real.continuous_sin.continuousAt.comp (harg_cont.continuousAt)).div
      (Real.continuous_cos.continuousAt.comp (harg_cont.continuousAt)) hcosₚ
  have hg_cont : ContinuousAt g nₚ := continuousAt_const.div htan_cont htanₚ
  have hg_val : g nₚ = 1 := div_self htanₚ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont (1 / 2) (by norm_num)
  refine ⟨δ, hδ_pos, fun nₘ _ hdist ↦ ?_⟩
  have hball := hδ (by simpa [Real.dist_eq] using hdist)
  rw [Real.dist_eq, hg_val, abs_sub_lt_iff] at hball
  dsimp [g] at hball
  linarith

/-! ### Interior Rarefaction Switching Smoothness & Turning-Point Degeneracy -/

/-- Interior switching mass-rate smoothness on `x_+(t_*)`: when transitioning between a two-sided
rarefaction region and a right-unperturbed rarefaction region along the right characteristic
`\Phi(t_*) = x_+(t_*)` with `c_+(t_*) \ne 0`, equality of the mass Rankine–Hugoniot derivatives
(`twoSidedRarefactionMassRHS = rightUnperturbedRarefactionMassRHS`) holds if and only if
`\Phi'(t_*) = V_+(t_*)`. -/
theorem interiorSwitch_right_deriv_eq_iff {nₘ nₚ Bₚ Vₚ₀ Eₚ₀ t_star aₘ bₘ cₘ Φ dΦ : ℝ}
    (hnₚ : 0 < nₚ) (hDp : rarefactionDenom nₚ Bₚ t_star ≠ 0)
    (hcp : rarefactionC nₚ Bₚ t_star ≠ 0)
    (hΦ : Φ = charPosition nₚ Vₚ₀ Eₚ₀ 0 t_star) :
    twoSidedRarefactionMassRHS nₘ aₘ bₘ cₘ
        nₚ (rarefactionA nₚ Bₚ t_star) (rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t_star)
        (rarefactionC nₚ Bₚ t_star) Φ dΦ =
      rightUnperturbedRarefactionMassRHS nₘ aₘ bₘ cₘ nₚ (charVelocity nₚ Vₚ₀ Eₚ₀ t_star)
        Φ dΦ ↔
      dΦ = charVelocity nₚ Vₚ₀ Eₚ₀ t_star := by
  have hmatch :
      rarefactionA nₚ Bₚ t_star * Φ + rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t_star =
        charVelocity nₚ Vₚ₀ Eₚ₀ t_star := by
    rw [hΦ, rarefactionB_eq_sub hnₚ hDp]
    ring
  have hdiff :
      twoSidedRarefactionMassRHS nₘ aₘ bₘ cₘ
          nₚ (rarefactionA nₚ Bₚ t_star) (rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t_star)
          (rarefactionC nₚ Bₚ t_star) Φ dΦ -
        rightUnperturbedRarefactionMassRHS nₘ aₘ bₘ cₘ nₚ (charVelocity nₚ Vₚ₀ Eₚ₀ t_star)
          Φ dΦ =
      rarefactionC nₚ Bₚ t_star * (charVelocity nₚ Vₚ₀ Eₚ₀ t_star - dΦ) := by
    simp only [twoSidedRarefactionMassRHS_def, rightUnperturbedRarefactionMassRHS_def]
    linear_combination -(nₚ - rarefactionC nₚ Bₚ t_star) * hmatch
  rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hcp, sub_eq_zero, eq_comm]

/-- Exact difference between the two-sided and right-unperturbed energy Rankine–Hugoniot right-hand
sides along the right bounding characteristic `\Phi = x_+(t_*)`:
`twoSidedRarefactionEnergyRHS - rightUnperturbedRarefactionEnergyRHS =
c_+(t_*) V_+(t_*)^2 (V_+(t_*) - d\Phi)`. -/
theorem interiorSwitch_right_energy_sub {nₘ nₚ Bₚ Vₚ₀ Eₚ₀ t_star aₘ bₘ cₘ dₘ Φ dΦ : ℝ}
    (hnₚ : 0 < nₚ) (hDp : rarefactionDenom nₚ Bₚ t_star ≠ 0)
    (hΦ : Φ = charPosition nₚ Vₚ₀ Eₚ₀ 0 t_star) :
    twoSidedRarefactionEnergyRHS nₘ aₘ bₘ cₘ dₘ
        nₚ (rarefactionA nₚ Bₚ t_star) (rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t_star)
        (rarefactionC nₚ Bₚ t_star) (rarefactionD nₚ Bₚ Vₚ₀ Eₚ₀ t_star) Φ dΦ -
      rightUnperturbedRarefactionEnergyRHS nₘ aₘ bₘ cₘ dₘ
        nₚ (charVelocity nₚ Vₚ₀ Eₚ₀ t_star) (charField nₚ Vₚ₀ Eₚ₀ t_star) Φ dΦ =
    rarefactionC nₚ Bₚ t_star * charVelocity nₚ Vₚ₀ Eₚ₀ t_star ^ 2 *
      (charVelocity nₚ Vₚ₀ Eₚ₀ t_star - dΦ) := by
  rw [hΦ, rarefactionB_eq_sub hnₚ hDp, rarefactionD_eq_sub hnₚ hDp,
    twoSidedRarefactionEnergyRHS_def, rightUnperturbedRarefactionEnergyRHS_def]
  ring

/-- Interior switching energy-rate smoothness on `x_+(t_*)`: when `\Phi = x_+(t_*)`,
`c_+(t_*) \ne 0`, and `V_+(t_*) \ne 0`, equality of the energy Rankine–Hugoniot right-hand sides
holds if and only if `d\Phi = V_+(t_*)`. -/
theorem interiorSwitch_right_energy_eq_iff {nₘ nₚ Bₚ Vₚ₀ Eₚ₀ t_star aₘ bₘ cₘ dₘ Φ dΦ : ℝ}
    (hnₚ : 0 < nₚ) (hDp : rarefactionDenom nₚ Bₚ t_star ≠ 0)
    (hcp : rarefactionC nₚ Bₚ t_star ≠ 0)
    (hVp : charVelocity nₚ Vₚ₀ Eₚ₀ t_star ≠ 0)
    (hΦ : Φ = charPosition nₚ Vₚ₀ Eₚ₀ 0 t_star) :
    twoSidedRarefactionEnergyRHS nₘ aₘ bₘ cₘ dₘ
        nₚ (rarefactionA nₚ Bₚ t_star) (rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t_star)
        (rarefactionC nₚ Bₚ t_star) (rarefactionD nₚ Bₚ Vₚ₀ Eₚ₀ t_star) Φ dΦ =
      rightUnperturbedRarefactionEnergyRHS nₘ aₘ bₘ cₘ dₘ
        nₚ (charVelocity nₚ Vₚ₀ Eₚ₀ t_star) (charField nₚ Vₚ₀ Eₚ₀ t_star) Φ dΦ ↔
      dΦ = charVelocity nₚ Vₚ₀ Eₚ₀ t_star := by
  have hprod : rarefactionC nₚ Bₚ t_star * charVelocity nₚ Vₚ₀ Eₚ₀ t_star ^ 2 ≠ 0 :=
    mul_ne_zero hcp (pow_ne_zero 2 hVp)
  rw [← sub_eq_zero, interiorSwitch_right_energy_sub hnₚ hDp hΦ, mul_eq_zero,
    or_iff_right hprod, sub_eq_zero, eq_comm]

/-- Combined mass and energy Rankine–Hugoniot matching along `x_+(t_*)` under `c_+(t_*) \ne 0`
alone: both right-hand sides agree simultaneously if and only if `d\Phi = V_+(t_*)`. -/
theorem interiorSwitch_right_rh_eq_iff {nₘ nₚ Bₚ Vₚ₀ Eₚ₀ t_star aₘ bₘ cₘ dₘ Φ dΦ : ℝ}
    (hnₚ : 0 < nₚ) (hDp : rarefactionDenom nₚ Bₚ t_star ≠ 0)
    (hcp : rarefactionC nₚ Bₚ t_star ≠ 0)
    (hΦ : Φ = charPosition nₚ Vₚ₀ Eₚ₀ 0 t_star) :
    (twoSidedRarefactionMassRHS nₘ aₘ bₘ cₘ
        nₚ (rarefactionA nₚ Bₚ t_star) (rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t_star)
        (rarefactionC nₚ Bₚ t_star) Φ dΦ =
      rightUnperturbedRarefactionMassRHS nₘ aₘ bₘ cₘ nₚ (charVelocity nₚ Vₚ₀ Eₚ₀ t_star) Φ dΦ ∧
      twoSidedRarefactionEnergyRHS nₘ aₘ bₘ cₘ dₘ
        nₚ (rarefactionA nₚ Bₚ t_star) (rarefactionB nₚ Bₚ Vₚ₀ Eₚ₀ t_star)
        (rarefactionC nₚ Bₚ t_star) (rarefactionD nₚ Bₚ Vₚ₀ Eₚ₀ t_star) Φ dΦ =
      rightUnperturbedRarefactionEnergyRHS nₘ aₘ bₘ cₘ dₘ
        nₚ (charVelocity nₚ Vₚ₀ Eₚ₀ t_star) (charField nₚ Vₚ₀ Eₚ₀ t_star) Φ dΦ) ↔
      dΦ = charVelocity nₚ Vₚ₀ Eₚ₀ t_star := by
  rw [interiorSwitch_right_deriv_eq_iff hnₚ hDp hcp hΦ,
    ← sub_eq_zero (a := twoSidedRarefactionEnergyRHS _ _ _ _ _ _ _ _ _ _ _ _),
    interiorSwitch_right_energy_sub hnₚ hDp hΦ]
  constructor
  · exact And.left
  · intro hd
    exact ⟨hd, by rw [hd, sub_self, mul_zero]⟩

/-- Interior switching mass-rate smoothness on `x_-(t_*)`: when transitioning between a two-sided
rarefaction region and a left-unperturbed rarefaction region along the left characteristic
`\Phi(t_*) = x_-(t_*)` with `c_-(t_*) \ne 0`, equality of the mass Rankine–Hugoniot derivatives
(`twoSidedRarefactionMassRHS = leftUnperturbedRarefactionMassRHS`) holds if and only if
`\Phi'(t_*) = V_-(t_*)`. -/
theorem interiorSwitch_left_deriv_eq_iff {nₘ nₚ Bₘ Vₘ₀ Eₘ₀ t_star aₚ bₚ cₚ Φ dΦ : ℝ}
    (hnₘ : 0 < nₘ) (hDm : rarefactionDenom nₘ Bₘ t_star ≠ 0)
    (hcm : rarefactionC nₘ Bₘ t_star ≠ 0)
    (hΦ : Φ = charPosition nₘ Vₘ₀ Eₘ₀ 0 t_star) :
    twoSidedRarefactionMassRHS nₘ (rarefactionA nₘ Bₘ t_star) (rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t_star)
        (rarefactionC nₘ Bₘ t_star) nₚ aₚ bₚ cₚ Φ dΦ =
      leftUnperturbedRarefactionMassRHS nₘ (charVelocity nₘ Vₘ₀ Eₘ₀ t_star)
        nₚ aₚ bₚ cₚ Φ dΦ ↔
      dΦ = charVelocity nₘ Vₘ₀ Eₘ₀ t_star := by
  have hmatch :
      rarefactionA nₘ Bₘ t_star * Φ + rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t_star =
        charVelocity nₘ Vₘ₀ Eₘ₀ t_star := by
    rw [hΦ, rarefactionB_eq_sub hnₘ hDm]
    ring
  have hdiff :
      twoSidedRarefactionMassRHS nₘ (rarefactionA nₘ Bₘ t_star) (rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t_star)
          (rarefactionC nₘ Bₘ t_star) nₚ aₚ bₚ cₚ Φ dΦ -
        leftUnperturbedRarefactionMassRHS nₘ (charVelocity nₘ Vₘ₀ Eₘ₀ t_star)
          nₚ aₚ bₚ cₚ Φ dΦ =
      rarefactionC nₘ Bₘ t_star * (dΦ - charVelocity nₘ Vₘ₀ Eₘ₀ t_star) := by
    simp only [twoSidedRarefactionMassRHS_def, leftUnperturbedRarefactionMassRHS_def]
    linear_combination (nₘ - rarefactionC nₘ Bₘ t_star) * hmatch
  rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hcm, sub_eq_zero]

/-- Exact difference between the two-sided and left-unperturbed energy Rankine–Hugoniot right-hand
sides along the left bounding characteristic `\Phi = x_-(t_*)`:
`twoSidedRarefactionEnergyRHS - leftUnperturbedRarefactionEnergyRHS =
c_-(t_*) V_-(t_*)^2 (d\Phi - V_-(t_*))`. -/
theorem interiorSwitch_left_energy_sub {nₘ nₚ Bₘ Vₘ₀ Eₘ₀ t_star aₚ bₚ cₚ dₚ Φ dΦ : ℝ}
    (hnₘ : 0 < nₘ) (hDm : rarefactionDenom nₘ Bₘ t_star ≠ 0)
    (hΦ : Φ = charPosition nₘ Vₘ₀ Eₘ₀ 0 t_star) :
    twoSidedRarefactionEnergyRHS
        nₘ (rarefactionA nₘ Bₘ t_star) (rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t_star)
        (rarefactionC nₘ Bₘ t_star) (rarefactionD nₘ Bₘ Vₘ₀ Eₘ₀ t_star)
        nₚ aₚ bₚ cₚ dₚ Φ dΦ -
      leftUnperturbedRarefactionEnergyRHS
        nₘ (charVelocity nₘ Vₘ₀ Eₘ₀ t_star) (charField nₘ Vₘ₀ Eₘ₀ t_star)
        nₚ aₚ bₚ cₚ dₚ Φ dΦ =
    rarefactionC nₘ Bₘ t_star * charVelocity nₘ Vₘ₀ Eₘ₀ t_star ^ 2 *
      (dΦ - charVelocity nₘ Vₘ₀ Eₘ₀ t_star) := by
  rw [hΦ, rarefactionB_eq_sub hnₘ hDm, rarefactionD_eq_sub hnₘ hDm,
    twoSidedRarefactionEnergyRHS_def, leftUnperturbedRarefactionEnergyRHS_def]
  ring

/-- Interior switching energy-rate smoothness on `x_-(t_*)`: when `\Phi = x_-(t_*)`,
`c_-(t_*) \ne 0`, and `V_-(t_*) \ne 0`, equality of the energy Rankine–Hugoniot right-hand sides
holds if and only if `d\Phi = V_-(t_*)`. -/
theorem interiorSwitch_left_energy_eq_iff {nₘ nₚ Bₘ Vₘ₀ Eₘ₀ t_star aₚ bₚ cₚ dₚ Φ dΦ : ℝ}
    (hnₘ : 0 < nₘ) (hDm : rarefactionDenom nₘ Bₘ t_star ≠ 0)
    (hcm : rarefactionC nₘ Bₘ t_star ≠ 0)
    (hVm : charVelocity nₘ Vₘ₀ Eₘ₀ t_star ≠ 0)
    (hΦ : Φ = charPosition nₘ Vₘ₀ Eₘ₀ 0 t_star) :
    twoSidedRarefactionEnergyRHS
        nₘ (rarefactionA nₘ Bₘ t_star) (rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t_star)
        (rarefactionC nₘ Bₘ t_star) (rarefactionD nₘ Bₘ Vₘ₀ Eₘ₀ t_star)
        nₚ aₚ bₚ cₚ dₚ Φ dΦ =
      leftUnperturbedRarefactionEnergyRHS
        nₘ (charVelocity nₘ Vₘ₀ Eₘ₀ t_star) (charField nₘ Vₘ₀ Eₘ₀ t_star)
        nₚ aₚ bₚ cₚ dₚ Φ dΦ ↔
      dΦ = charVelocity nₘ Vₘ₀ Eₘ₀ t_star := by
  have hprod : rarefactionC nₘ Bₘ t_star * charVelocity nₘ Vₘ₀ Eₘ₀ t_star ^ 2 ≠ 0 :=
    mul_ne_zero hcm (pow_ne_zero 2 hVm)
  rw [← sub_eq_zero, interiorSwitch_left_energy_sub hnₘ hDm hΦ, mul_eq_zero,
    or_iff_right hprod, sub_eq_zero]

/-- Combined mass and energy Rankine–Hugoniot matching along `x_-(t_*)` under `c_-(t_*) \ne 0`
alone: both right-hand sides agree simultaneously if and only if `d\Phi = V_-(t_*)`. -/
theorem interiorSwitch_left_rh_eq_iff {nₘ nₚ Bₘ Vₘ₀ Eₘ₀ t_star aₚ bₚ cₚ dₚ Φ dΦ : ℝ}
    (hnₘ : 0 < nₘ) (hDm : rarefactionDenom nₘ Bₘ t_star ≠ 0)
    (hcm : rarefactionC nₘ Bₘ t_star ≠ 0)
    (hΦ : Φ = charPosition nₘ Vₘ₀ Eₘ₀ 0 t_star) :
    (twoSidedRarefactionMassRHS nₘ (rarefactionA nₘ Bₘ t_star) (rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t_star)
        (rarefactionC nₘ Bₘ t_star) nₚ aₚ bₚ cₚ Φ dΦ =
      leftUnperturbedRarefactionMassRHS nₘ (charVelocity nₘ Vₘ₀ Eₘ₀ t_star)
        nₚ aₚ bₚ cₚ Φ dΦ ∧
      twoSidedRarefactionEnergyRHS
        nₘ (rarefactionA nₘ Bₘ t_star) (rarefactionB nₘ Bₘ Vₘ₀ Eₘ₀ t_star)
        (rarefactionC nₘ Bₘ t_star) (rarefactionD nₘ Bₘ Vₘ₀ Eₘ₀ t_star)
        nₚ aₚ bₚ cₚ dₚ Φ dΦ =
      leftUnperturbedRarefactionEnergyRHS
        nₘ (charVelocity nₘ Vₘ₀ Eₘ₀ t_star) (charField nₘ Vₘ₀ Eₘ₀ t_star)
        nₚ aₚ bₚ cₚ dₚ Φ dΦ) ↔
      dΦ = charVelocity nₘ Vₘ₀ Eₘ₀ t_star := by
  rw [interiorSwitch_left_deriv_eq_iff hnₘ hDm hcm hΦ,
    ← sub_eq_zero (a := twoSidedRarefactionEnergyRHS _ _ _ _ _ _ _ _ _ _ _ _),
    interiorSwitch_left_energy_sub hnₘ hDm hΦ]
  constructor
  · exact And.left
  · intro hd
    exact ⟨hd, by rw [hd, sub_self, mul_zero]⟩

/-- Compression-zone turning-point degeneracy: for any generalized strongly singular Riemann
shock solution with `0 < n_-`, `0 < n_+`, `\Phi \in C^2`, and `e \in C^1`, at any positive turning
point `t > 0` where `\Phi'(t) = 0`, the second-order free-boundary ordinary differential equation
degenerates and forces `n_+ V_+(t)^3 - n_- V_-(t)^3 = 0`. -/
theorem riemannShock_secondOrderODE_degenerate_of_deriv_eq_zero
    {nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ t : ℝ} {Φ e : ℝ → ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ)
    (hΦ : ContDiff ℝ 2 Φ) (he : ContDiff ℝ 1 e)
    (hsol : IsGeneralizedSingularSol
      (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e))
    (ht : 0 < t) (hderiv0 : deriv Φ t = 0) :
    nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t ^ 3 - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t ^ 3 = 0 := by
  have hode := (riemannShock_of_isGeneralizedSingularSol hnₘ hnₚ hΦ he hsol).2.2 t ht
  dsimp only at hode
  rw [hderiv0, zero_mul] at hode
  linarith

/-- Two-sided rarefaction turning-point degeneracy: if `\Phi \in C^2`, `e \in C^1`, and
`s \mapsto e(s) (\Phi'(s))^2` satisfies the doubled two-sided rarefaction energy equation at a
point `t` where `\Phi'(t) = 0`, then the `\Phi''(t)` coefficient `2 e(t) \Phi'(t)` vanishes,
`twoSidedRarefactionEnergyRHS` vanishes, and `(n_+ - c_+)(a_+ \Phi(t) + b_+)^3 =
(n_- - c_-)(a_- \Phi(t) + b_-)^3`. -/
theorem twoSidedRarefaction_energyODE_degenerate_of_deriv_eq_zero
    {nₘ aₘ bₘ cₘ dₘ nₚ aₚ bₚ cₚ dₚ t : ℝ} {Φ e : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (he : ContDiff ℝ 1 e)
    (hePhi : HasDerivAt (fun s ↦ e s * deriv Φ s ^ 2)
      (twoSidedRarefactionEnergyRHS nₘ aₘ bₘ cₘ dₘ nₚ aₚ bₚ cₚ dₚ (Φ t) (deriv Φ t)) t)
    (hderiv0 : deriv Φ t = 0) :
    2 * e t * deriv Φ t = 0 ∧
      twoSidedRarefactionEnergyRHS nₘ aₘ bₘ cₘ dₘ nₚ aₚ bₚ cₚ dₚ (Φ t) (deriv Φ t) = 0 ∧
      (nₚ - cₚ) * (aₚ * Φ t + bₚ) ^ 3 = (nₘ - cₘ) * (aₘ * Φ t + bₘ) ^ 3 := by
  have hde : HasDerivAt e (deriv e t) t :=
    (he.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hΦ_deriv : ContDiff ℝ 1 (deriv Φ) := ContDiff.deriv' (n := 1) hΦ
  have hddΦ : HasDerivAt (deriv Φ) (deriv (deriv Φ) t) t :=
    (hΦ_deriv.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hdΦsq : HasDerivAt (fun s ↦ deriv Φ s ^ 2) (2 * deriv Φ t * deriv (deriv Φ) t) t :=
    (hddΦ.pow 2).congr_deriv (by ring)
  have hprod : HasDerivAt (fun s ↦ e s * deriv Φ s ^ 2)
      (deriv e t * deriv Φ t ^ 2 + e t * (2 * deriv Φ t * deriv (deriv Φ) t)) t :=
    hde.mul hdΦsq
  have hrhs0 :
      twoSidedRarefactionEnergyRHS nₘ aₘ bₘ cₘ dₘ nₚ aₚ bₚ cₚ dₚ (Φ t) (deriv Φ t) = 0 := by
    have huniq := (hePhi.unique hprod)
    rw [hderiv0] at huniq ⊢
    linear_combination huniq
  have hcorr := twoSidedRarefaction_rh_energy_corrected
    nₘ aₘ bₘ cₘ dₘ nₚ aₚ bₚ cₚ dₚ (Φ t) (deriv Φ t)
  refine ⟨by rw [hderiv0, mul_zero], hrhs0, ?_⟩
  rw [hrhs0, hderiv0, mul_zero, add_zero] at hcorr
  linarith

end Papers.arxiv_2602_03463

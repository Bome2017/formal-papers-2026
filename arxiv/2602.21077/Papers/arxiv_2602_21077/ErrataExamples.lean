module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Constantin, Nicolas Gindrier, Otmar
   Scherzer, "Pressure beneath a periodic travelling water-wave in constant-vorticity flow over
   a flat bed", arXiv:2602.21077 (v3), https://arxiv.org/abs/2602.21077. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21077.Defs
public import Papers.arxiv_2602_21077.DynamicPressureIrrotAndNoReversal

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2602_21077.GoverningAndDispersion
import Papers.arxiv_2602_21077.HyperbolicHelpers

/-!
# Concrete Counterexamples and Verification for Source-Text Discrepancies

Compiling mathematical verifications and concrete real-carrier witnesses for `arXiv:2602.21077v3`
(`cgs-revised.tex`), together with retained verifications for two equations corrected between `v1`
and `v3`:

1. **Appendix 2 threshold inequality direction (`\eqref{bol}` vs. `\eqref{clp4}`, present in v3)**:
   when `\eqref{bol}` (`bedSurfaceVorticitySq δ ≤ ω ^ 2`) holds for `ω > 0` on the slow branch
   `ĉ = ĉ_-`, the bed-to-surface corner ratio satisfies `bedToSurfaceRatio δ ω ĉ_- < -1`, refuting
   the inverted concluding sentence *"We thus verified (clp4) if (bol) holds"* in Appendix 2.
2. **Section 3.3 negative-vorticity case split (`\eqref{bol}` vacuity, present in v3)**: for
   `ω < 0` on the `+` branch with `0 ≤ ĉ_+`, `ω ^ 2 ≤ stationaryVorticitySq δ <
   bedSurfaceVorticitySq δ`,
   so `\eqref{bol}` cannot hold and `-1 < bedToSurfaceRatio δ ω ĉ_+ < 1` holds unconditionally.
3. **Retained verifications for v1 typos already corrected in v3**:
   - `\eqref{vort0}` already reads `0 = U_Y - V_X` in `cgs-revised.tex` (v3);
     `totalVorticity_eq_omega_iff_perturbation_irrotational` verifies this equivalence and
     `errata_vort0_counterexample` is retained as a historical witness against the v1 wording
     `Ω = U_Y - V_X`.
   - The first `\eqref{derpx}` display in Section 3.3 already reads `p̂_x(x, -1) ≥ 0` in
     `cgs-revised.tex` (v3); `errata_negVorticity_surface_px_counterexample` is retained as a
     verification of `∂_x p̂(0, 0) > 0` (against the v1 typo `p̂_x(x, 0) < 0`).

## Main declarations

- `errata_bol_direction_counterexample`: concrete parameter point `(δ, ω) = (1 / (2π), 4)`
  satisfying `bedSurfaceVorticitySq δ ≤ ω ^ 2` while `bedToSurfaceRatio δ ω ĉ_- < -1`.
- `negVorticity_nonnegSpeed_lt_bedSurfaceVorticitySq`: proof that `ω < 0` and
  `0 ≤ nondimSpeedPlus δ ω` force `ω ^ 2 < bedSurfaceVorticitySq δ` and
  `-1 < bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) < 1`.
- `totalVorticity_eq_omega_iff_perturbation_irrotational`, `errata_vort0_counterexample`:
  equivalence verifying `\eqref{vort0}` in v3 and retained v1 zero-perturbation witness.
- `errata_negVorticity_surface_px_counterexample`: concrete verification of `∂_x p̂(0, 0) > 0`
  at `(δ, ω, γ₁) = (1 / (2π), -1, -1)` (retained from v1).

## Source correspondence

- `\label{clp3}`, `\label{bol}`, `\label{clp4}`, `\label{sshear}` (Appendix 2):
  `errata_bol_direction_counterexample`.
- `\label{sec:cas3dyn}`, `\label{bol}`, `\label{clp3}` (Section 3.3):
  `negVorticity_nonnegSpeed_lt_bedSurfaceVorticitySq`.
- `\label{vort0}`, `\label{ifnd}` (Section 2.1, corrected in v3):
  `totalVorticity_eq_omega_iff_perturbation_irrotational`, `errata_vort0_counterexample`.
- `\label{derpx}` (Section 3.3, corrected in v3):
  `errata_negVorticity_surface_px_counterexample`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_21077

/-! ### 1. Constant vorticity equation for wave-current perturbation -/

/-- For a velocity field `(U(X, Y, T) + Ω(Y + d), V(X, Y, T))` decomposed into a linear shear
current `Ω(Y + d)` and a wave perturbation `(U, V)`, the total vorticity equals `Ω` if and only if
the perturbation `(U, V)` is irrotational (`U_Y - V_X = 0`). -/
theorem totalVorticity_eq_omega_iff_perturbation_irrotational
    (U V : ℝ → ℝ → ℝ → ℝ) (Ω d X Y T : ℝ)
    (hU : Differentiable ℝ (fun Y' ↦ U X Y' T)) :
    curriedPartialY (fun X' Y' ↦ U X' Y' T + Ω * (Y' + d)) X Y -
        curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y = Ω ↔
      curriedPartialY (fun X' Y' ↦ U X' Y' T) X Y -
        curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y = 0 := by
  have hshear : HasDerivAt (fun Y' : ℝ ↦ Ω * (Y' + d)) Ω Y := by
    simpa using ((hasDerivAt_id Y).add_const d).const_mul Ω
  have hsum : deriv (fun Y' ↦ U X Y' T + Ω * (Y' + d)) Y =
      deriv (fun Y' ↦ U X Y' T) Y + Ω :=
    (hU.differentiableAt.hasDerivAt.add hshear).deriv
  rw [curriedPartialY_apply, curriedPartialY_apply, hsum]
  constructor <;> intro h <;> linarith

/-- Verification of `\eqref{vort0}` (and retained counterexample to the v1 wording `Ω = U_Y - V_X`,
already corrected to `0 = U_Y - V_X` in `cgs-revised.tex` v3): for `Ω = 1`, `d = 1`, and vanishing
perturbation `U = 0`, `V = 0`, the total flow `(U + Ω(Y + d), V)` has constant vorticity `Ω = 1`
everywhere, whereas `U_Y - V_X = 0 ≠ 1`. -/
theorem errata_vort0_counterexample :
    let Ω : ℝ := 1
    let d : ℝ := 1
    let U : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let V : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    (∀ X Y T : ℝ,
      curriedPartialY (fun X' Y' ↦ U X' Y' T + Ω * (Y' + d)) X Y -
        curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y = Ω) ∧
    (∀ X Y T : ℝ,
      curriedPartialY (fun X' Y' ↦ U X' Y' T) X Y -
        curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y = 0 ∧
      curriedPartialY (fun X' Y' ↦ U X' Y' T) X Y -
        curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y ≠ Ω) := by
  intro Ω d U V
  refine ⟨fun X Y T ↦ ?_, fun X Y T ↦ ?_⟩
  · have hiff := totalVorticity_eq_omega_iff_perturbation_irrotational U V Ω d X Y T
      (differentiable_const (0 : ℝ))
    rw [hiff, curriedPartialY_const, curriedPartialX_const, sub_self]
  · rw [curriedPartialY_const, curriedPartialX_const, sub_self]
    exact ⟨rfl, by norm_num [Ω]⟩

/-! ### 2. Inequality direction in `\eqref{bol}` / `\eqref{clp4}` -/

private lemma two_pi_mul_inv_two_pi :
    2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  field_simp [hpi]

private lemma inv_two_pi_pos : (0 : ℝ) < 1 / (2 * Real.pi) :=
  one_div_pos.mpr (mul_pos (by norm_num) Real.pi_pos)

private lemma exp_one_bounds :
    (2.71 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2.72 ∧
      (0.36 : ℝ) < (Real.exp 1)⁻¹ ∧ (Real.exp 1)⁻¹ < 0.37 := by
  have hgt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr hpos
  have hmul : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  refine ⟨hgt, hlt, ?_, ?_⟩ <;> nlinarith

private lemma cosh_sinh_one_bounds :
    (1.53 : ℝ) < Real.cosh 1 ∧ Real.cosh 1 < 1.55 ∧
      (1.17 : ℝ) < Real.sinh 1 ∧ Real.sinh 1 < 1.18 := by
  obtain ⟨he1, he2, hi1, hi2⟩ := exp_one_bounds
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma bedSurfaceVorticitySq_inv_two_pi_lt_sixteen :
    bedSurfaceVorticitySq (1 / (2 * Real.pi)) < 4 ^ 2 := by
  rw [bedSurfaceVorticitySq_def, two_pi_mul_inv_two_pi, div_one, Real.tanh_eq_sinh_div_cosh]
  set C := Real.cosh 1
  set S := Real.sinh 1
  obtain ⟨hC1, hC2, hS1, hS2⟩ := cosh_sinh_one_bounds
  have hC0 : 0 < C := by linarith
  have hden1 : 0 < 1 + (C - 1) * (S / C) - C * (S / C) ^ 2 := by
    have heq : 1 + (C - 1) * (S / C) - C * (S / C) ^ 2 =
        (C + (C - 1) * S - S ^ 2) / C := by
      field_simp [hC0.ne']
    rw [heq]
    exact div_pos (by nlinarith) hC0
  rw [div_lt_iff₀ hden1]
  have hclear : ((C + 1) ^ 2 * (S / C)) * C <
      4 ^ 2 * (1 + (C - 1) * (S / C) - C * (S / C) ^ 2) * C := by
    have hlhs : ((C + 1) ^ 2 * (S / C)) * C = (C + 1) ^ 2 * S := by field_simp [hC0.ne']
    have hrhs : 4 ^ 2 * (1 + (C - 1) * (S / C) - C * (S / C) ^ 2) * C =
        16 * (C + (C - 1) * S - S ^ 2) := by field_simp [hC0.ne']; ring
    rw [hlhs, hrhs]
    nlinarith
  exact lt_of_mul_lt_mul_right hclear (le_of_lt hC0)

/-- Counterexample to the inequality direction in the `\eqref{bol}` / `\eqref{clp4}` conclusion:
for `δ = 1 / (2π)` (`0 < δ`) and `ω = 4` (`0 < ω`), the threshold condition
`bedSurfaceVorticitySq δ ≤ ω ^ 2` holds, yet the slow-branch corner ratio satisfies
`bedToSurfaceRatio δ ω (nondimSpeedMinus δ ω) < -1`, violating `-1 < bedToSurfaceRatio < 1`. -/
theorem errata_bol_direction_counterexample :
    let δ : ℝ := 1 / (2 * Real.pi)
    let ω : ℝ := 4
    0 < δ ∧ 0 < ω ∧
      bedSurfaceVorticitySq δ ≤ ω ^ 2 ∧
      bedToSurfaceRatio δ ω (nondimSpeedMinus δ ω) < -1 := by
  intro δ ω
  have hδ : 0 < δ := inv_two_pi_pos
  have hω : 0 < ω := by norm_num [ω]
  have hlt : bedSurfaceVorticitySq δ < ω ^ 2 := by
    simpa [δ, ω] using bedSurfaceVorticitySq_inv_two_pi_lt_sixteen
  refine ⟨hδ, hω, le_of_lt hlt, ?_⟩
  exact (bedToSurfaceRatio_pos_minus_lt_neg_one_iff hδ hω).mpr hlt

/-! ### 3. Negative vorticity (`ω < 0`, `0 ≤ ĉ_+`): vacuity of `\eqref{bol}` and sign of
`p̂_x(0, 0)` -/

/-- In Section 3.3 (negative vorticity `ω < 0`, `+` branch with `0 ≤ ĉ_+`), the blocking bound
`ω ^ 2 ≤ stationaryVorticitySq δ` strictly implies `ω ^ 2 < bedSurfaceVorticitySq δ`, so the
threshold condition `\eqref{bol}` cannot hold and `-1 < bedToSurfaceRatio < 1` (`\eqref{clp3}`)
holds unconditionally. -/
theorem negVorticity_nonnegSpeed_lt_bedSurfaceVorticitySq {δ ω : ℝ}
    (hδ : 0 < δ) (hω : ω < 0) (hc : 0 ≤ nondimSpeedPlus δ ω) :
    ω ^ 2 < bedSurfaceVorticitySq δ ∧
      -1 < bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) ∧
      bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) < 1 := by
  have hle : ω ^ 2 ≤ stationaryVorticitySq δ := by
    rcases eq_or_lt_of_le hc with h0 | hpos
    · exact le_of_eq ((nondimSpeedPlus_eq_zero_iff hδ ω).mp h0.symm).2
    · exact le_of_lt ((nondimSpeedPlus_pos_iff_of_neg hδ hω).mp hpos)
  have hlt : ω ^ 2 < bedSurfaceVorticitySq δ :=
    lt_of_le_of_lt hle (stationaryVorticitySq_lt_bedSurfaceVorticitySq hδ)
  exact ⟨hlt, (neg_one_lt_bedToSurfaceRatio_neg_plus_iff hδ hω).mpr hlt⟩

private lemma half_lt_tanh_one : (1 / 2 : ℝ) < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  obtain ⟨hC1, hC2, hS1, hS2⟩ := cosh_sinh_one_bounds
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- Concrete verification of `∂_x p̂(0, 0) > 0` for negative vorticity (retained witness against
the v1 first-occurrence typo `p̂_x(x, 0) < 0` in `\eqref{derpx}`, already corrected to
`p̂_x(x, -1) ≥ 0` in `cgs-revised.tex` v3): for `δ = 1 / (2π)`, `ω = -1`, `ĉ = ĉ_+`, and
`γ₁ = -1`, we have `A > 0`, `ĉ > 0`, `ω ^ 2 < bedSurfaceVorticitySq δ`, and `∂_x p̂(0, 0) > 0`. -/
theorem errata_negVorticity_surface_px_counterexample :
    let δ : ℝ := 1 / (2 * Real.pi)
    let ω : ℝ := -1
    let cHat : ℝ := nondimSpeedPlus δ ω
    let γ₁ : ℝ := -1
    0 < principalAmplitude δ ω cHat γ₁ ∧
      0 < cHat ∧
      ω ^ 2 < bedSurfaceVorticitySq δ ∧
      (0 : ℝ) ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) ∧
      0 < curriedPartialX (principalDynPressure δ ω cHat γ₁) 0 0 := by
  intro δ ω cHat γ₁
  have hδ : 0 < δ := inv_two_pi_pos
  have hω : ω < 0 := by norm_num [ω]
  have ht_half : (1 / 2 : ℝ) < Real.tanh 1 := half_lt_tanh_one
  have ht_one : Real.tanh 1 < 1 := tanh_lt_one 1
  have hc : 0 < cHat := by
    simp only [cHat, nondimSpeedPlus_def, dispersionBranchPlus_def, δ, ω,
      two_pi_mul_inv_two_pi, div_one]
    have hrad_nonneg : 0 ≤ (-1 * Real.tanh 1) ^ 2 / 4 + Real.tanh 1 := by nlinarith
    have hsqrt_gt : 1 - Real.tanh 1 / 2 <
        Real.sqrt ((-1 * Real.tanh 1) ^ 2 / 4 + Real.tanh 1) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - Real.tanh 1 / 2)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith
  have hA : 0 < principalAmplitude δ ω cHat γ₁ := by
    rw [principalAmplitude_def]
    have hs : 2 * Real.pi * δ = 1 := two_pi_mul_inv_two_pi
    rw [hs, div_one]
    have hC0 : 0 < Real.cosh 1 := cosh_pos 1
    have hS_eq : Real.sinh 1 = Real.tanh 1 * Real.cosh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hC0.ne']
    have hcombo : 0 < (cHat - ω) * Real.cosh 1 + ω * Real.sinh 1 := by
      rw [hS_eq]
      have hfac : (cHat - ω) * Real.cosh 1 + ω * (Real.tanh 1 * Real.cosh 1) =
          (cHat + (1 - Real.tanh 1)) * Real.cosh 1 := by simp only [ω]; ring
      rw [hfac]
      exact mul_pos (by linarith) hC0
    have hpref : 0 < -γ₁ * δ := by simp only [γ₁]; linarith
    exact mul_pos hpref hcombo
  have hbol : ω ^ 2 < bedSurfaceVorticitySq δ := by
    have hstat : stationaryVorticitySq δ < bedSurfaceVorticitySq δ :=
      stationaryVorticitySq_lt_bedSurfaceVorticitySq hδ
    have hstat_gt : ω ^ 2 < stationaryVorticitySq δ := by
      rw [stationaryVorticitySq_def, two_pi_mul_inv_two_pi, lt_div_iff₀ (by linarith)]
      have hω2 : ω ^ 2 = 1 := by norm_num [ω]
      linarith
    exact lt_trans hstat_gt hstat
  have hpx : 0 < curriedPartialX (principalDynPressure δ ω cHat γ₁) 0 0 :=
    (negVorticity_partialX_signs_of_pos hδ hω hc hA).1 (0, 0)
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩
  exact ⟨hA, hc, hbol, ⟨by norm_num, by norm_num⟩, hpx⟩

end Papers.arxiv_2602_21077

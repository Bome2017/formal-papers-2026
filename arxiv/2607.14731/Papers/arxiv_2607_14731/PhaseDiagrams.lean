module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_14731.Defs

/-!
# Phase Diagrams Comparing Lower and Upper Convergence Rates (Appendices G and H)

This module formalizes the regime analyses of the new upper and lower bounds in Appendix G and
of the prior upper bound of Koloskova et al. (2020) versus the prior
lower bound of Patel et al. (2025) in Appendix H from
`arXiv:2607.14731v1`, proved under standard Lean axioms. It also formalizes the Case 1 erratum for
the Case 5 combined lower-bound formula (`neurips_2026.tex:3674, 3684`) together with its sharp
repair matching Figure 3 (`Figures/lower_upper_bound.png`).

## Main declarations

* `Papers.arxiv_2607_14731.diagR1`, `Papers.arxiv_2607_14731.diagR2`,
  `Papers.arxiv_2607_14731.diagR3`, `Papers.arxiv_2607_14731.diagU`,
  `Papers.arxiv_2607_14731.diagL`, `Papers.arxiv_2607_14731.diagUPiecewise`,
  `Papers.arxiv_2607_14731.diagLPiecewise`, `Papers.arxiv_2607_14731.diagUOrig`,
  `Papers.arxiv_2607_14731.diagLOrig`: Appendix G normalized and original-parameter upper/lower
  rate expressions.
* `Papers.arxiv_2607_14731.diagU_case1`–`diagU_case5`,
  `Papers.arxiv_2607_14731.diagL_case1`–`diagL_case5`,
  `Papers.arxiv_2607_14731.diagU_sim_diagL_cases1_to_4`: exact factor-`3` regime equivalences
  and matching guarantees across Cases 1–4.
* `Papers.arxiv_2607_14731.diagL_combined_case5_norm`,
  `Papers.arxiv_2607_14731.diagL_combined_case5_orig`,
  `Papers.arxiv_2607_14731.exists_counterexample_appendixG_case5_norm`,
  `Papers.arxiv_2607_14731.not_diagL_le_const_mul_case5_norm_misprint`,
  `Papers.arxiv_2607_14731.exists_counterexample_appendixG_case5_orig`,
  `Papers.arxiv_2607_14731.not_case5_orig_misprint_le_const_mul_diagL`: sharp repaired Case 5
  lower-bound identities and counterexamples refuting the misprints at
  `neurips_2026.tex:3674, 3684`.
* `Papers.arxiv_2607_14731.diagUK`, `Papers.arxiv_2607_14731.diagLP`,
  `Papers.arxiv_2607_14731.diagUK_case1`–`diagUK_case2`,
  `Papers.arxiv_2607_14731.diagLP_case1`–`diagLP_case3`,
  `Papers.arxiv_2607_14731.diagLP_le_two_mul_diagUK`,
  `Papers.arxiv_2607_14731.not_diagUK_le_const_mul_diagLP`: Appendix H phase diagrams for prior
  bounds and their unbounded asymptotic gap.

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):

* Appendix G (`\label{app:phase}`, lines 3486–3703): `diagR1`–`diagLOrig`, `diagU_case1`–`5`,
  `diagL_case1`–`5`, `diagU_sim_diagL_cases1_to_4`, `diagL_combined_case5_norm`,
  `diagL_combined_case5_orig`.
* Appendix H (`\label{app:phase_diagrams_prior_works}`,
  lines 3706–3793): `diagUK`, `diagLP`, `diagUK_case1`–`2`, `diagLP_case1`–`3`,
  `diagLP_le_two_mul_diagUK`, `not_diagUK_le_const_mul_diagLP`.

## Formalization Notes

In Appendix G (`neurips_2026.tex`, lines 3674 and 3684), the combined phase diagram Case 5
(`\tau B \le \zeta_\star`, `\frac{HB}{K\sqrt{R}} \le \zeta_\star \le \frac{HB}{\sqrt{R}}`)
misprints the lower-bound entry as `\max\{\alpha/K, \alpha y_0^2, \alpha x_0^2\}` (normalized)
and `\max\{HB^2/(KR), (H\zeta_\star^2 B^4)^{1/3}/R^{2/3}, (H\tau^2)^{1/3} B^2/R^{2/3}\}`
(original parameters). The actual lower bound `diagL` in Case 5 equals
`\max\{\alpha/K, \alpha x_0, \alpha y_0^2\} = \max\{HB^2/(KR), \tau B^2/\sqrt{R},
\zeta_\star^2/H\}` up to a factor of `3`, matching `Figures/lower_upper_bound.png`. See
`diagL_combined_case5_norm`, `diagL_combined_case5_orig`,
`exists_counterexample_appendixG_case5_norm`, and `exists_counterexample_appendixG_case5_orig`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14731

/-! ### 1. Elementary Real-Power Comparison Helpers -/

section RpowHelpers

private lemma rpow_two_thirds_le_sq {u : ℝ} (hu : 1 ≤ u) : u ^ (2 / 3 : ℝ) ≤ u ^ 2 := by
  rw [← Real.rpow_natCast u 2]; exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)

private lemma sq_le_rpow_two_thirds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 ≤ u ^ (2 / 3 : ℝ) := by
  rcases hu0.eq_or_lt with rfl | hpos
  · norm_num
  · rw [← Real.rpow_natCast u 2]; exact Real.rpow_le_rpow_of_exponent_ge hpos hu1 (by norm_num)

private lemma le_rpow_two_thirds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ≤ u ^ (2 / 3 : ℝ) := by
  rcases hu0.eq_or_lt with rfl | hpos
  · norm_num
  · conv_lhs => rw [← Real.rpow_one u]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hu1 (by norm_num)

private lemma rpow_two_thirds_le_self {u : ℝ} (hu : 1 ≤ u) : u ^ (2 / 3 : ℝ) ≤ u := by
  conv_rhs => rw [← Real.rpow_one u]
  exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)

private lemma rpow_two_thirds_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hu0 hu1 (by norm_num)

private lemma one_le_rpow_two_thirds {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ u ^ (2 / 3 : ℝ) := Real.one_le_rpow hu (by norm_num)

private lemma self_le_rpow_one_third_mul_rpow_two_thirds {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    x ≤ x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) := by
  calc x = x ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := by norm_num
    _ = x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) := Real.rpow_add' hx0 (by norm_num)
    _ ≤ x ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hxy (by norm_num)) (Real.rpow_nonneg hx0 _)

private lemma rpow_one_third_sq_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b ^ 2) ^ (1 / 3 : ℝ) = a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
  rw [Real.mul_rpow ha (sq_nonneg b), ← Real.rpow_natCast b 2, ← Real.rpow_mul hb]; norm_num

private lemma norm_hx {H B R τ : ℝ} (hH : H ≠ 0) (hR : 0 < R) :
    (H * B ^ 2 / R) * (τ * Real.sqrt R / H) = τ * B ^ 2 / Real.sqrt R := by
  have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR.le
  have hsr : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  nth_rw 1 [← hsq]; field_simp [hH, hsr]

private lemma norm_hy {H B R ζStar : ℝ} (hH : H ≠ 0) (hB : B ≠ 0) (hR : 0 < R) :
    (H * B ^ 2 / R) * (ζStar * Real.sqrt R / (H * B)) = ζStar * B / Real.sqrt R := by
  have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR.le
  have hsr : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  nth_rw 1 [← hsq]; field_simp [hH, hB, hsr]

private lemma norm_hy2 {H B R ζStar : ℝ} (hH : H ≠ 0) (hB : B ≠ 0) (hR : 0 < R) :
    (H * B ^ 2 / R) * (ζStar * Real.sqrt R / (H * B)) ^ 2 = ζStar ^ 2 / H := by
  rw [div_pow, mul_pow, Real.sq_sqrt hR.le]; field_simp [hH, hB, hR.ne']

private lemma norm_hx23 {H B R τ : ℝ} (hH : 0 < H) (hR : 0 < R) (hτ : 0 ≤ τ) :
    (H * B ^ 2 / R) * (τ * Real.sqrt R / H) ^ (2 / 3 : ℝ) =
      (H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / R ^ (2 / 3 : ℝ) := by
  rw [Real.div_rpow (by positivity) hH.le, Real.mul_rpow hτ (Real.sqrt_nonneg R),
    rpow_one_third_sq_mul hH.le hτ, Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le,
    show (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 by norm_num]
  have hH1 : H ^ (1 / 3 : ℝ) * H ^ (2 / 3 : ℝ) = H := by rw [← Real.rpow_add hH]; norm_num
  have hR1 : R ^ (1 / 3 : ℝ) * R ^ (2 / 3 : ℝ) = R := by rw [← Real.rpow_add hR]; norm_num
  have hH23 : H ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hH _).ne'
  have hR13 : R ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hR23 : R ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  nth_rw 1 [← hH1]; nth_rw 1 [← hR1]; field_simp [hH23, hR13, hR23]

private lemma norm_hy23 {H B R ζStar : ℝ} (hH : 0 < H) (hB : 0 < B) (hR : 0 < R)
    (hζ : 0 ≤ ζStar) :
    (H * B ^ 2 / R) * (ζStar * Real.sqrt R / (H * B)) ^ (2 / 3 : ℝ) =
      (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ) := by
  have hrew : H * ζStar ^ 2 * B ^ 4 = H * (ζStar * B ^ 2) ^ 2 := by ring
  have hB43 : (B ^ 2) ^ (2 / 3 : ℝ) = B ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB.le]; norm_num
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hζ (Real.sqrt_nonneg R),
    Real.mul_rpow hH.le hB.le, hrew, rpow_one_third_sq_mul hH.le (by positivity),
    Real.mul_rpow hζ (sq_nonneg B), Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le, hB43,
    show (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 by norm_num]
  have hH1 : H ^ (1 / 3 : ℝ) * H ^ (2 / 3 : ℝ) = H := by rw [← Real.rpow_add hH]; norm_num
  have hR1 : R ^ (1 / 3 : ℝ) * R ^ (2 / 3 : ℝ) = R := by rw [← Real.rpow_add hR]; norm_num
  have hB1 : B ^ (4 / 3 : ℝ) * B ^ (2 / 3 : ℝ) = B ^ 2 := by
    rw [← Real.rpow_add hB, show (4 / 3 : ℝ) + 2 / 3 = 2 by norm_num, Real.rpow_two]
  have hH23 : H ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hH _).ne'
  have hB23 : B ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hR13 : R ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hR23 : R ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  nth_rw 1 [← hH1]; nth_rw 1 [← hB1]; nth_rw 1 [← hR1]; field_simp [hH23, hB23, hR13, hR23]

end RpowHelpers

/-! ### 2. Appendix G Normalized and Original-Parameter Rate Functions -/

section AppendixGDefs

/-- Normalized upper-bound branch `R_1(x_0, y_0) = \alpha / K + \alpha x_0 + \alpha y_0`. -/
def diagR1 (α K x₀ y₀ : ℝ) : ℝ := α / K + α * x₀ + α * y₀

/-- Definitional formula for `diagR1`. -/
theorem diagR1_def (α K x₀ y₀ : ℝ) : diagR1 α K x₀ y₀ = α / K + α * x₀ + α * y₀ := by rfl

/-- Normalized upper-bound branch
`R_2(x_0, y_0) = \alpha / K + \alpha x_0^{2/3} + \alpha y_0^{2/3}`. -/
def diagR2 (α K x₀ y₀ : ℝ) : ℝ :=
  α / K + α * x₀ ^ (2 / 3 : ℝ) + α * y₀ ^ (2 / 3 : ℝ)

/-- Definitional formula for `diagR2`. -/
theorem diagR2_def (α K x₀ y₀ : ℝ) :
    diagR2 α K x₀ y₀ = α / K + α * x₀ ^ (2 / 3 : ℝ) + α * y₀ ^ (2 / 3 : ℝ) := by rfl

/-- Normalized upper-bound branch `R_3(x_0, y_0) = \alpha + \alpha y_0^{2/3}`. -/
def diagR3 (α y₀ : ℝ) : ℝ := α + α * y₀ ^ (2 / 3 : ℝ)

/-- Definitional formula for `diagR3`. -/
theorem diagR3_def (α y₀ : ℝ) : diagR3 α y₀ = α + α * y₀ ^ (2 / 3 : ℝ) := by rfl

/-- Normalized Appendix G upper bound `U(x_0, y_0) = \min\{R_1, R_2, R_3\}`. -/
def diagU (α K x₀ y₀ : ℝ) : ℝ :=
  min (diagR1 α K x₀ y₀) (min (diagR2 α K x₀ y₀) (diagR3 α y₀))

/-- Definitional formula for `diagU`. -/
theorem diagU_def (α K x₀ y₀ : ℝ) :
    diagU α K x₀ y₀ = min (diagR1 α K x₀ y₀) (min (diagR2 α K x₀ y₀) (diagR3 α y₀)) := by rfl

/-- Normalized Appendix G lower bound
`L(x_0, y_0) = \alpha / K + \min\{\alpha, \alpha x_0\} + \min\{\alpha R, \alpha y_0^2,
\alpha y_0^{2/3}\}`. -/
def diagL (α R K x₀ y₀ : ℝ) : ℝ :=
  α / K + min α (α * x₀) + min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ)))

/-- Definitional formula for `diagL`. -/
theorem diagL_def (α R K x₀ y₀ : ℝ) :
    diagL α R K x₀ y₀ =
      α / K + min α (α * x₀) + min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) := by
  rfl

/-- Piecewise dominant term of the Appendix G upper bound `U(x_0, y_0)`. -/
def diagUPiecewise (α K x₀ y₀ : ℝ) : ℝ :=
  if x₀ ≤ 1 / K ∧ y₀ ≤ 1 / K then α / K
  else if x₀ ≤ 1 ∧ y₀ ≤ x₀ then α * x₀
  else if y₀ ≤ 1 ∧ x₀ ≤ y₀ then α * y₀
  else if y₀ ≤ 1 then α
  else α * y₀ ^ (2 / 3 : ℝ)

/-- Definitional formula for `diagUPiecewise`. -/
theorem diagUPiecewise_def (α K x₀ y₀ : ℝ) :
    diagUPiecewise α K x₀ y₀ =
      if x₀ ≤ 1 / K ∧ y₀ ≤ 1 / K then α / K
      else if x₀ ≤ 1 ∧ y₀ ≤ x₀ then α * x₀
      else if y₀ ≤ 1 ∧ x₀ ≤ y₀ then α * y₀
      else if y₀ ≤ 1 then α
      else α * y₀ ^ (2 / 3 : ℝ) := by rfl

/-- Piecewise dominant term of the Appendix G lower bound `L(x_0, y_0)`. -/
def diagLPiecewise (α K x₀ y₀ : ℝ) : ℝ :=
  if x₀ ≤ 1 / K ∧ y₀ ≤ 1 / Real.sqrt K then α / K
  else if x₀ ≤ 1 ∧ y₀ ≤ Real.sqrt x₀ then α * x₀
  else if y₀ ≤ 1 ∧ x₀ ≤ y₀ ^ 2 then α * y₀ ^ 2
  else if y₀ ≤ 1 then α
  else α * y₀ ^ (2 / 3 : ℝ)

/-- Definitional formula for `diagLPiecewise`. -/
theorem diagLPiecewise_def (α K x₀ y₀ : ℝ) :
    diagLPiecewise α K x₀ y₀ =
      if x₀ ≤ 1 / K ∧ y₀ ≤ 1 / Real.sqrt K then α / K
      else if x₀ ≤ 1 ∧ y₀ ≤ Real.sqrt x₀ then α * x₀
      else if y₀ ≤ 1 ∧ x₀ ≤ y₀ ^ 2 then α * y₀ ^ 2
      else if y₀ ≤ 1 then α
      else α * y₀ ^ (2 / 3 : ℝ) := by rfl

/-- Original-parameter Appendix G upper bound `U(\tau, \zeta_\star)`. -/
def diagUOrig (H B K R τ ζStar : ℝ) : ℝ :=
  min (H * B ^ 2 / (K * R) + τ * B ^ 2 / Real.sqrt R + ζStar * B / Real.sqrt R)
    (min (H * B ^ 2 / (K * R) + (H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / R ^ (2 / 3 : ℝ) +
        (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ))
      (H * B ^ 2 / R + (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ)))

/-- Definitional formula for `diagUOrig`. -/
theorem diagUOrig_def (H B K R τ ζStar : ℝ) :
    diagUOrig H B K R τ ζStar =
      min (H * B ^ 2 / (K * R) + τ * B ^ 2 / Real.sqrt R + ζStar * B / Real.sqrt R)
        (min (H * B ^ 2 / (K * R) + (H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / R ^ (2 / 3 : ℝ) +
            (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ))
          (H * B ^ 2 / R + (H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ))) := by rfl

/-- Original-parameter Appendix G lower bound `L(\tau, \zeta_\star)`. -/
def diagLOrig (H B K R τ ζStar : ℝ) : ℝ :=
  H * B ^ 2 / (K * R) + min (H * B ^ 2 / R) (τ * B ^ 2 / Real.sqrt R) +
    min (H * B ^ 2) (min (ζStar ^ 2 / H)
      ((H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ)))

/-- Definitional formula for `diagLOrig`. -/
theorem diagLOrig_def (H B K R τ ζStar : ℝ) :
    diagLOrig H B K R τ ζStar =
      H * B ^ 2 / (K * R) + min (H * B ^ 2 / R) (τ * B ^ 2 / Real.sqrt R) +
        min (H * B ^ 2) (min (ζStar ^ 2 / H)
          ((H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ))) := by rfl

/-- Exact normalization identity `diagUOrig H B K R τ ζStar = diagU α K x₀ y₀`. -/
theorem diagUOrig_eq_diagU {H B K R τ ζStar : ℝ} (hH : 0 < H) (hB : 0 < B) (hR : 0 < R)
    (hτ : 0 ≤ τ) (hζ : 0 ≤ ζStar) :
    diagUOrig H B K R τ ζStar =
      diagU (H * B ^ 2 / R) K (τ * Real.sqrt R / H) (ζStar * Real.sqrt R / (H * B)) := by
  have hk : (H * B ^ 2 / R) / K = H * B ^ 2 / (K * R) := by ring
  rw [diagUOrig_def, diagU_def, diagR1_def, diagR2_def, diagR3_def, hk,
    norm_hx hH.ne' hR, norm_hy hH.ne' hB.ne' hR, norm_hx23 hH hR hτ, norm_hy23 hH hB hR hζ]

/-- Exact normalization identity `diagLOrig H B K R τ ζStar = diagL α R K x₀ y₀`. -/
theorem diagLOrig_eq_diagL {H B K R τ ζStar : ℝ} (hH : 0 < H) (hB : 0 < B) (hR : 0 < R)
    (hζ : 0 ≤ ζStar) :
    diagLOrig H B K R τ ζStar =
      diagL (H * B ^ 2 / R) R K (τ * Real.sqrt R / H) (ζStar * Real.sqrt R / (H * B)) := by
  have hk : (H * B ^ 2 / R) / K = H * B ^ 2 / (K * R) := by ring
  have hR' : (H * B ^ 2 / R) * R = H * B ^ 2 := by field_simp [hR.ne']
  rw [diagLOrig_def, diagL_def, hk, norm_hx hH.ne' hR, hR', norm_hy2 hH.ne' hB.ne' hR,
    norm_hy23 hH hB hR hζ]

end AppendixGDefs

/-! ### 3. Appendix G Regime Equivalence Proofs and Case 5 Erratum -/

section AppendixGRegimes

/-- Appendix G upper-bound Case 1 (`0 ≤ x_0 ≤ 1/K`, `0 ≤ y_0 ≤ 1/K`): `U \sim \alpha / K`. -/
theorem diagU_case1 {α K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (hx0 : 0 ≤ x₀) (hxK : x₀ ≤ 1 / K) (hy0 : 0 ≤ y₀) (hyK : y₀ ≤ 1 / K) :
    α / K ≤ diagU α K x₀ y₀ ∧ diagU α K x₀ y₀ ≤ 3 * (α / K) := by
  rw [diagU_def, diagR1_def, diagR2_def, diagR3_def]
  refine ⟨le_min (by linarith [mul_nonneg hα hx0, mul_nonneg hα hy0]) (le_min
    (by linarith [mul_nonneg hα (Real.rpow_nonneg hx0 (2 / 3 : ℝ)),
      mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))])
    (by linarith [div_le_self hα hK, mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))])),
    (min_le_left _ _).trans ?_⟩
  have hax : α * x₀ ≤ α / K := (mul_le_mul_of_nonneg_left hxK hα).trans_eq (mul_one_div α K)
  have hay : α * y₀ ≤ α / K := (mul_le_mul_of_nonneg_left hyK hα).trans_eq (mul_one_div α K)
  linarith

/-- Appendix G upper-bound Case 2 (`1/K ≤ x_0 ≤ 1`, `0 ≤ y_0 ≤ x_0`): `U \sim \alpha x_0`. -/
theorem diagU_case2 {α K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (hxK : 1 / K ≤ x₀) (hx1 : x₀ ≤ 1) (hy0 : 0 ≤ y₀) (hyx : y₀ ≤ x₀) :
    α * x₀ ≤ diagU α K x₀ y₀ ∧ diagU α K x₀ y₀ ≤ 3 * (α * x₀) := by
  have hx0 : 0 ≤ x₀ := (div_nonneg zero_le_one (by linarith)).trans hxK
  have hK0 : 0 ≤ α / K := div_nonneg hα (by linarith)
  rw [diagU_def, diagR1_def, diagR2_def, diagR3_def]
  refine ⟨le_min (by linarith [mul_nonneg hα hy0]) (le_min
    (by linarith [mul_le_mul_of_nonneg_left (le_rpow_two_thirds hx0 hx1) hα,
      mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))])
    (by linarith [mul_le_mul_of_nonneg_left hx1 hα,
      mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))])), (min_le_left _ _).trans ?_⟩
  have haK : α / K ≤ α * x₀ := (mul_one_div α K) ▸ mul_le_mul_of_nonneg_left hxK hα
  linarith [mul_le_mul_of_nonneg_left hyx hα]

/-- Appendix G upper-bound Case 3 (`1/K ≤ y_0 ≤ 1`, `0 ≤ x_0 ≤ y_0`): `U \sim \alpha y_0`. -/
theorem diagU_case3 {α K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (hyK : 1 / K ≤ y₀) (hy1 : y₀ ≤ 1) (hx0 : 0 ≤ x₀) (hxy : x₀ ≤ y₀) :
    α * y₀ ≤ diagU α K x₀ y₀ ∧ diagU α K x₀ y₀ ≤ 3 * (α * y₀) := by
  have hy0 : 0 ≤ y₀ := (div_nonneg zero_le_one (by linarith)).trans hyK
  have hK0 : 0 ≤ α / K := div_nonneg hα (by linarith)
  rw [diagU_def, diagR1_def, diagR2_def, diagR3_def]
  refine ⟨le_min (by linarith [mul_nonneg hα hx0]) (le_min
    (by linarith [mul_le_mul_of_nonneg_left (le_rpow_two_thirds hy0 hy1) hα,
      mul_nonneg hα (Real.rpow_nonneg hx0 (2 / 3 : ℝ))])
    (by linarith [mul_le_mul_of_nonneg_left hy1 hα,
      mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))])), (min_le_left _ _).trans ?_⟩
  have haK : α / K ≤ α * y₀ := (mul_one_div α K) ▸ mul_le_mul_of_nonneg_left hyK hα
  linarith [mul_le_mul_of_nonneg_left hxy hα]

/-- Appendix G upper-bound Case 4 (`1 ≤ x_0`, `0 ≤ y_0 ≤ 1`): `U \sim \alpha`. -/
theorem diagU_case4 {α K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (hx1 : 1 ≤ x₀) (hy0 : 0 ≤ y₀) (hy1 : y₀ ≤ 1) :
    α ≤ diagU α K x₀ y₀ ∧ diagU α K x₀ y₀ ≤ 2 * α := by
  have hK0 : 0 ≤ α / K := div_nonneg hα (by linarith)
  rw [diagU_def, diagR1_def, diagR2_def, diagR3_def]
  refine ⟨le_min (by linarith [le_mul_of_one_le_right hα hx1, mul_nonneg hα hy0]) (le_min
    (by linarith [le_mul_of_one_le_right hα (one_le_rpow_two_thirds hx1),
      mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))])
    (by linarith [mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))])),
    (min_le_right _ _).trans ((min_le_right _ _).trans ?_)⟩
  linarith [mul_le_of_le_one_right hα (rpow_two_thirds_le_one hy0 hy1)]

/-- Appendix G upper-bound Case 5 (`1 ≤ y_0`, `0 ≤ x_0`): `U \sim \alpha y_0^{2/3}`. -/
theorem diagU_case5 {α K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (hx0 : 0 ≤ x₀) (hy1 : 1 ≤ y₀) :
    α * y₀ ^ (2 / 3 : ℝ) ≤ diagU α K x₀ y₀ ∧
      diagU α K x₀ y₀ ≤ 2 * (α * y₀ ^ (2 / 3 : ℝ)) := by
  have hK0 : 0 ≤ α / K := div_nonneg hα (by linarith)
  rw [diagU_def, diagR1_def, diagR2_def, diagR3_def]
  refine ⟨le_min (by linarith [mul_nonneg hα hx0,
      mul_le_mul_of_nonneg_left (rpow_two_thirds_le_self hy1) hα])
    (le_min (by linarith [mul_nonneg hα (Real.rpow_nonneg hx0 (2 / 3 : ℝ))])
      (by linarith)), (min_le_right _ _).trans ((min_le_right _ _).trans ?_)⟩
  linarith [le_mul_of_one_le_right hα (one_le_rpow_two_thirds hy1)]

/-- Appendix G lower-bound Case 1 (`0 ≤ x_0 ≤ 1/K`, `0 ≤ y_0 ≤ 1/\sqrt{K}`):
`L \sim \alpha / K`. -/
theorem diagL_case1 {α R K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (hx0 : 0 ≤ x₀) (hxK : x₀ ≤ 1 / K) (hy0 : 0 ≤ y₀) (hyK : y₀ ≤ 1 / Real.sqrt K) :
    α / K ≤ diagL α R K x₀ y₀ ∧ diagL α R K x₀ y₀ ≤ 3 * (α / K) := by
  have hK_pos : 0 < K := by linarith
  have hy2 : y₀ ^ 2 ≤ 1 / K := by
    have h := pow_le_pow_left₀ hy0 hyK 2; rwa [div_pow, one_pow, Real.sq_sqrt hK_pos.le] at h
  have h1 : 0 ≤ min α (α * x₀) := le_min hα (mul_nonneg hα hx0)
  have h2 : 0 ≤ min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) :=
    le_min (mul_nonneg hα (by linarith)) (le_min (mul_nonneg hα (sq_nonneg y₀))
      (mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))))
  have h1' : min α (α * x₀) ≤ α / K :=
    (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hxK hα).trans_eq (mul_one_div α K))
  have h2' : min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) ≤ α / K :=
    (min_le_right _ _).trans ((min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left hy2 hα).trans_eq (mul_one_div α K)))
  rw [diagL_def]; exact ⟨by linarith, by linarith⟩

/-- Appendix G lower-bound Case 2 (`1/K ≤ x_0 ≤ 1`, `0 ≤ y_0 ≤ \sqrt{x_0}`):
`L \sim \alpha x_0`. -/
theorem diagL_case2 {α R K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (hxK : 1 / K ≤ x₀) (hx1 : x₀ ≤ 1) (hy0 : 0 ≤ y₀) (hyx : y₀ ≤ Real.sqrt x₀) :
    α * x₀ ≤ diagL α R K x₀ y₀ ∧ diagL α R K x₀ y₀ ≤ 3 * (α * x₀) := by
  have hx0 : 0 ≤ x₀ := (div_nonneg zero_le_one (by linarith)).trans hxK
  have hy2 : y₀ ^ 2 ≤ x₀ := by have h := pow_le_pow_left₀ hy0 hyx 2; rwa [Real.sq_sqrt hx0] at h
  have hmin1_eq : min α (α * x₀) = α * x₀ := min_eq_right (mul_le_of_le_one_right hα hx1)
  have hmin2_nn : 0 ≤ min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) :=
    le_min (mul_nonneg hα (by linarith)) (le_min (mul_nonneg hα (sq_nonneg y₀))
      (mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))))
  have hK_le : α / K ≤ α * x₀ := (mul_one_div α K) ▸ mul_le_mul_of_nonneg_left hxK hα
  have hmin2_le : min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) ≤ α * x₀ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy2 hα))
  rw [diagL_def, hmin1_eq]; exact ⟨by linarith [div_nonneg hα (by linarith : 0 ≤ K)], by linarith⟩

/-- Appendix G lower-bound Case 3 (`1/\sqrt{K} ≤ y_0 ≤ 1`, `0 ≤ x_0 ≤ y_0^2`):
`L \sim \alpha y_0^2`. -/
theorem diagL_case3 {α R K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (hyK : 1 / Real.sqrt K ≤ y₀) (hy1 : y₀ ≤ 1) (hx0 : 0 ≤ x₀) (hxy : x₀ ≤ y₀ ^ 2) :
    α * y₀ ^ 2 ≤ diagL α R K x₀ y₀ ∧ diagL α R K x₀ y₀ ≤ 3 * (α * y₀ ^ 2) := by
  have hK_pos : 0 < K := by linarith
  have hy0 : 0 ≤ y₀ := (div_nonneg zero_le_one (Real.sqrt_nonneg K)).trans hyK
  have h1K_le : 1 / K ≤ y₀ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hyK 2
    rwa [div_pow, one_pow, Real.sq_sqrt hK_pos.le] at h
  have hmin2_eq : min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) = α * y₀ ^ 2 := by
    rw [min_eq_left (mul_le_mul_of_nonneg_left (sq_le_rpow_two_thirds hy0 hy1) hα),
      min_eq_right (mul_le_mul_of_nonneg_left ((pow_le_one₀ hy0 hy1).trans hR) hα)]
  have hK_le : α / K ≤ α * y₀ ^ 2 := (mul_one_div α K) ▸ mul_le_mul_of_nonneg_left h1K_le hα
  have hmin1_nn := le_min hα (mul_nonneg hα hx0)
  have hmin1_le : min α (α * x₀) ≤ α * y₀ ^ 2 :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hxy hα)
  rw [diagL_def, hmin2_eq]; exact ⟨by linarith [div_nonneg hα hK_pos.le], by linarith⟩

/-- Appendix G lower-bound Case 4 (`1 ≤ x_0`, `0 ≤ y_0 ≤ 1`): `L \sim \alpha`. -/
theorem diagL_case4 {α R K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (hx1 : 1 ≤ x₀) (hy0 : 0 ≤ y₀) (hy1 : y₀ ≤ 1) :
    α ≤ diagL α R K x₀ y₀ ∧ diagL α R K x₀ y₀ ≤ 3 * α := by
  have hmin1_eq : min α (α * x₀) = α := min_eq_left (le_mul_of_one_le_right hα hx1)
  have hmin2_nn : 0 ≤ min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) :=
    le_min (mul_nonneg hα (by linarith)) (le_min (mul_nonneg hα (sq_nonneg y₀))
      (mul_nonneg hα (Real.rpow_nonneg hy0 (2 / 3 : ℝ))))
  have hmin2_le : min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) ≤ α :=
    (min_le_right _ _).trans ((min_le_left _ _).trans
      (mul_le_of_le_one_right hα (pow_le_one₀ hy0 hy1)))
  rw [diagL_def, hmin1_eq]
  exact ⟨by linarith [div_nonneg hα (by linarith : 0 ≤ K)], by linarith [div_le_self hα hK]⟩

/-- Appendix G lower-bound Case 5 (`1 ≤ y_0 ≤ \sqrt{R}`, `0 ≤ x_0`):
`\alpha y_0^{2/3} ≤ L ≤ 3 \alpha y_0^{2/3}`. -/
theorem diagL_case5 {α R K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (hx0 : 0 ≤ x₀) (hy1 : 1 ≤ y₀) (hyR : y₀ ≤ Real.sqrt R) :
    α * y₀ ^ (2 / 3 : ℝ) ≤ diagL α R K x₀ y₀ ∧
      diagL α R K x₀ y₀ ≤ 3 * (α * y₀ ^ (2 / 3 : ℝ)) := by
  have ha_le : α ≤ α * y₀ ^ (2 / 3 : ℝ) := le_mul_of_one_le_right hα (one_le_rpow_two_thirds hy1)
  have hsqrtR_le : Real.sqrt R ≤ R :=
    (Real.sqrt_le_sqrt (le_self_pow₀ hR (by norm_num))).trans_eq (Real.sqrt_sq (by linarith))
  have hy23_le_R : y₀ ^ (2 / 3 : ℝ) ≤ R := (rpow_two_thirds_le_self hy1).trans (hyR.trans hsqrtR_le)
  have hmin2_eq : min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) = α * y₀ ^ (2 / 3 : ℝ) := by
    rw [min_eq_right (mul_le_mul_of_nonneg_left (rpow_two_thirds_le_sq hy1) hα),
      min_eq_right (mul_le_mul_of_nonneg_left hy23_le_R hα)]
  have hmin1_nn := le_min hα (mul_nonneg hα hx0)
  have hmin1_le : min α (α * x₀) ≤ α * y₀ ^ (2 / 3 : ℝ) := (min_le_left _ _).trans ha_le
  rw [diagL_def, hmin2_eq]
  exact ⟨by linarith [div_nonneg hα (by linarith : 0 ≤ K)],
    by linarith [(div_le_self hα hK).trans ha_le]⟩

/-- Across Cases 1–4 of the combined phase diagram, `diagU` and `diagL` agree within a factor of
`3`: `(1 / 3) * diagU ≤ diagL ≤ 3 * diagU`. -/
theorem diagU_sim_diagL_cases1_to_4 {α R K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (hx0 : 0 ≤ x₀) (hy0 : 0 ≤ y₀)
    (hreg : (x₀ ≤ 1 / K ∧ y₀ ≤ 1 / K) ∨ (1 / K ≤ x₀ ∧ x₀ ≤ 1 ∧ y₀ ≤ x₀) ∨
      (1 ≤ x₀ ∧ y₀ ≤ 1) ∨ (1 ≤ y₀ ∧ y₀ ≤ Real.sqrt R)) :
    diagU α K x₀ y₀ ≤ 3 * diagL α R K x₀ y₀ ∧
      diagL α R K x₀ y₀ ≤ 3 * diagU α K x₀ y₀ := by
  have hK_pos : 0 < K := by linarith
  rcases hreg with ⟨hxK, hyK⟩ | ⟨hxK, hx1, hyx⟩ | ⟨hx1, hy1⟩ | ⟨hy1, hyR⟩
  · have h1K : 1 / K ≤ 1 / Real.sqrt K := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hK_pos)
      (le_of_sq_le_sq (by rw [Real.sq_sqrt hK_pos.le]; exact le_self_pow₀ hK (by norm_num))
        (by linarith))
    have hU := diagU_case1 hα hK hx0 hxK hy0 hyK
    have hL := diagL_case1 hα hR hK hx0 hxK hy0 (hyK.trans h1K)
    exact ⟨by linarith, by linarith⟩
  · have hxx : x₀ ≤ Real.sqrt x₀ := le_of_sq_le_sq
      (by rw [Real.sq_sqrt hx0]; exact (sq x₀).trans_le (mul_le_of_le_one_left hx0 hx1))
      (Real.sqrt_nonneg x₀)
    have hU := diagU_case2 hα hK hxK hx1 hy0 hyx
    have hL := diagL_case2 hα hR hK hxK hx1 hy0 (hyx.trans hxx)
    exact ⟨by linarith, by linarith⟩
  · have hU := diagU_case4 hα hK hx1 hy0 hy1
    have hL := diagL_case4 hα hR hK hx1 hy0 hy1
    exact ⟨by linarith, by linarith⟩
  · have hU := diagU_case5 hα hK hx0 hy1
    have hL := diagL_case5 hα hR hK hx0 hy1 hyR
    exact ⟨by linarith, by linarith⟩

/-- **Sharp repair for Appendix G Combined Case 5 (normalized)** (`Figures/lower_upper_bound.png`):
when `0 ≤ x_0 ≤ y_0` and `1/K ≤ y_0 ≤ 1`, `diagL` equals `\max\{\alpha/K, \alpha x_0,
\alpha y_0^2\}` up to a factor of `3`. -/
theorem diagL_combined_case5_norm {α R K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R) (hK : 1 ≤ K)
    (hx0 : 0 ≤ x₀) (hxy : x₀ ≤ y₀) (hy1 : y₀ ≤ 1) :
    max (α / K) (max (α * x₀) (α * y₀ ^ 2)) ≤ diagL α R K x₀ y₀ ∧
      diagL α R K x₀ y₀ ≤ 3 * max (α / K) (max (α * x₀) (α * y₀ ^ 2)) := by
  have hy0 : 0 ≤ y₀ := hx0.trans hxy
  have hx1 : x₀ ≤ 1 := hxy.trans hy1
  have hy2_le_R : y₀ ^ 2 ≤ R := (pow_le_one₀ hy0 hy1).trans hR
  have hmin1_eq : min α (α * x₀) = α * x₀ := min_eq_right (mul_le_of_le_one_right hα hx1)
  have hmin2_eq : min (α * R) (min (α * y₀ ^ 2) (α * y₀ ^ (2 / 3 : ℝ))) = α * y₀ ^ 2 := by
    rw [min_eq_left (mul_le_mul_of_nonneg_left (sq_le_rpow_two_thirds hy0 hy1) hα),
      min_eq_right (mul_le_mul_of_nonneg_left hy2_le_R hα)]
  rw [diagL_def, hmin1_eq, hmin2_eq]
  have h01 : 0 ≤ α / K := div_nonneg hα (by linarith)
  have h02 : 0 ≤ α * x₀ := mul_nonneg hα hx0
  have h03 : 0 ≤ α * y₀ ^ 2 := mul_nonneg hα (sq_nonneg y₀)
  refine ⟨max_le (by linarith) (max_le (by linarith) (by linarith)), ?_⟩
  have ha := le_max_left (α / K) (max (α * x₀) (α * y₀ ^ 2))
  have hb := (le_max_left (α * x₀) (α * y₀ ^ 2)).trans (le_max_right (α / K) _)
  have hc := (le_max_right (α * x₀) (α * y₀ ^ 2)).trans (le_max_right (α / K) _)
  linarith

/-- **Sharp repair for Appendix G Combined Case 5 (original parameters)**
(`Figures/lower_upper_bound.png`): when `\tau B ≤ \zeta_\star` and `H B / (K\sqrt{R}) ≤
\zeta_\star ≤ H B / \sqrt{R}`, `diagLOrig` equals `\max\{HB^2/(KR), \tau B^2/\sqrt{R},
\zeta_\star^2/H\}` up to a factor of `3`. -/
theorem diagL_combined_case5_orig {H B K R τ ζStar : ℝ} (hH : 0 < H) (hB : 0 < B)
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hτ : 0 ≤ τ) (hτζ : τ * B ≤ ζStar)
    (hζ_upper : ζStar ≤ H * B / Real.sqrt R) :
    let target := max (H * B ^ 2 / (K * R)) (max (τ * B ^ 2 / Real.sqrt R) (ζStar ^ 2 / H))
    target ≤ diagLOrig H B K R τ ζStar ∧ diagLOrig H B K R τ ζStar ≤ 3 * target := by
  have hR_pos : 0 < R := by linarith
  have hζ0 : 0 ≤ ζStar := (mul_nonneg hτ hB.le).trans hτζ
  rw [diagLOrig_eq_diagL hH hB hR_pos hζ0]
  have hx0 : 0 ≤ τ * Real.sqrt R / H := by positivity
  have hxy : τ * Real.sqrt R / H ≤ ζStar * Real.sqrt R / (H * B) := by
    rw [div_le_div_iff₀ hH (by positivity)]
    calc τ * Real.sqrt R * (H * B) = H * Real.sqrt R * (τ * B) := by ring
      _ ≤ H * Real.sqrt R * ζStar := mul_le_mul_of_nonneg_left hτζ (by positivity)
      _ = ζStar * Real.sqrt R * H := by ring
  have hy1 : ζStar * Real.sqrt R / (H * B) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_right hζ_upper (Real.sqrt_nonneg R)).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr hR_pos).ne'])
  have hnorm := diagL_combined_case5_norm (α := H * B ^ 2 / R) (R := R) (K := K)
    (by positivity) hR hK hx0 hxy hy1
  have hk : (H * B ^ 2 / R) / K = H * B ^ 2 / (K * R) := by ring
  simpa only [hk, norm_hx hH.ne' hR_pos, norm_hy2 hH.ne' hB.ne' hR_pos] using hnorm

/-- **Case 1 counterexample refuting the normalized Case 5 misprint** (`neurips_2026.tex:3674`):
at `K = 16, R = 1, \alpha = 1, x_0 = 1/4, y_0 = 1/4` (inside Case 5), `diagL = 3/8 > 3/16 = 3 *
\max\{\alpha/K, \alpha y_0^2, \alpha x_0^2\}`. -/
theorem exists_counterexample_appendixG_case5_norm :
    ∃ α R K x₀ y₀ : ℝ, 0 < α ∧ 1 ≤ R ∧ 2 ≤ K ∧ 0 ≤ x₀ ∧ x₀ ≤ y₀ ∧ 1 / K ≤ y₀ ∧ y₀ ≤ 1 ∧
      3 * max (α / K) (max (α * y₀ ^ 2) (α * x₀ ^ 2)) < diagL α R K x₀ y₀ := by
  refine ⟨1, 1, 16, 1 / 4, 1 / 4, by norm_num, le_rfl, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, ?_⟩
  have h14 : (1 / 4 : ℝ) ^ (2 / 3 : ℝ) ≥ 1 / 16 :=
    (sq_le_rpow_two_thirds (by norm_num) (by norm_num)).trans_eq' (by norm_num)
  rw [diagL_def, show min (1 : ℝ) (1 * (1 / 4)) = 1 / 4 by norm_num,
    show min ((1 : ℝ) * 1) (min (1 * (1 / 4) ^ 2) (1 * (1 / 4) ^ (2 / 3 : ℝ))) = 1 / 16 by
      rw [show min ((1 : ℝ) * (1 / 4) ^ 2) ((1 : ℝ) * (1 / 4) ^ (2 / 3 : ℝ)) = 1 / 16 by
        rw [show (1 : ℝ) * (1 / 4) ^ 2 = 1 / 16 by norm_num, one_mul]; exact min_eq_left h14,
        one_mul, min_eq_right (by norm_num)]]
  norm_num

/-- **Unbounded failure of the normalized Case 5 misprint** (`neurips_2026.tex:3674`): no
universal constant `C` bounds `diagL` by `C * \max\{\alpha/K, \alpha y_0^2, \alpha x_0^2\}`
across Case 5. -/
theorem not_diagL_le_const_mul_case5_norm_misprint (C : ℝ) :
    ∃ α R K x₀ y₀ : ℝ, 0 < α ∧ 1 ≤ R ∧ 2 ≤ K ∧ 0 ≤ x₀ ∧ x₀ ≤ y₀ ∧ 1 / K ≤ y₀ ∧ y₀ ≤ 1 ∧
      C * max (α / K) (max (α * y₀ ^ 2) (α * x₀ ^ 2)) < diagL α R K x₀ y₀ := by
  set n : ℕ := Nat.ceil (max C 0) + 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  let x : ℝ := 1 / (n : ℝ)
  let K : ℝ := (n : ℝ) ^ 2
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hK2 : 2 ≤ K := (by norm_num : (2 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hn2 2)
  have hKx : 1 / K ≤ x := one_div_le_one_div_of_le (by positivity)
    (by dsimp only [K]; exact le_self_pow₀ (by linarith) (by norm_num))
  refine ⟨1, 1, K, x, x, one_pos, le_rfl, hK2, hx0.le, le_rfl, hKx, hx1, ?_⟩
  have hL : x ≤ diagL 1 1 K x x := by
    have hnorm := diagL_combined_case5_norm (α := 1) (R := 1) (K := K) zero_le_one le_rfl
      (by linarith) hx0.le le_rfl hx1
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (by simpa using hnorm.1)
  have hmis : max (1 / K) (max (1 * x ^ 2) (1 * x ^ 2)) = 1 / (n : ℝ) ^ 2 := by
    rw [show 1 * x ^ 2 = 1 / (n : ℝ) ^ 2 by dsimp only [x]; ring, max_self,
      show 1 / K = 1 / (n : ℝ) ^ 2 by rfl, max_self]
  rw [hmis]
  by_cases hC0 : C ≤ 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)]
  · push Not at hC0
    have hn_gt : C + 1 < (n : ℝ) := by
      have hceil : max C 0 ≤ Nat.ceil (max C 0) := Nat.le_ceil _
      have hcast : (n : ℝ) = (Nat.ceil (max C 0) : ℝ) + 2 := by push_cast [n]; rfl
      linarith [le_max_left C 0]
    have hlt : C * (1 / (n : ℝ) ^ 2) < x := by
      dsimp only [x]; rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      calc C * (n : ℝ) < (n : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = 1 * (n : ℝ) ^ 2 := by ring
    linarith

/-- **Case 1 counterexample refuting the original-parameter Case 5 misprint**
(`neurips_2026.tex:3684`): at `H = 1, B = 1, K = 256, R = 4096, \tau = 0, \zeta_\star = 1/4096`
(inside Case 5), the misprinted formula exceeds `3 * diagLOrig` (ratio `≥ 8`). -/
theorem exists_counterexample_appendixG_case5_orig :
    ∃ H B K R τ ζStar : ℝ, 0 < H ∧ 0 < B ∧ 2 ≤ K ∧ 1 ≤ R ∧ 0 ≤ τ ∧ τ * B ≤ ζStar ∧
      H * B / (K * Real.sqrt R) ≤ ζStar ∧ ζStar ≤ H * B / Real.sqrt R ∧
      3 * diagLOrig H B K R τ ζStar <
        max (H * B ^ 2 / (K * R)) (max ((H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ))
          ((H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / R ^ (2 / 3 : ℝ))) := by
  refine ⟨1, 1, 256, 4096, 0, 1 / 4096, one_pos, one_pos, by norm_num, by norm_num, le_rfl,
    by norm_num, ?_, ?_, ?_⟩
  · rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · have hR23 : (4096 : ℝ) ^ (2 / 3 : ℝ) = 256 := by
      rw [show (4096 : ℝ) = (16 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast 16 3,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hZ13 : ((1 : ℝ) * (1 / 4096 : ℝ) ^ 2 * 1 ^ 4) ^ (1 / 3 : ℝ) = 1 / 256 := by
      rw [show (1 : ℝ) * (1 / 4096 : ℝ) ^ 2 * 1 ^ 4 = (1 / 256 : ℝ) ^ 3 by norm_num,
        ← Real.rpow_natCast (1 / 256 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have hL : diagLOrig 1 1 256 4096 0 (1 / 4096) ≤ 2 / 4 ^ 10 := by
      rw [diagLOrig_def, show min ((1 : ℝ) * 1 ^ 2 / 4096) (0 * 1 ^ 2 / Real.sqrt 4096) = 0 by
        rw [zero_mul, zero_div, min_eq_right (by positivity)]]
      have hm2 : min ((1 : ℝ) * 1 ^ 2) (min ((1 / 4096 : ℝ) ^ 2 / 1)
          (((1 : ℝ) * (1 / 4096 : ℝ) ^ 2 * 1 ^ 4) ^ (1 / 3 : ℝ) / 4096 ^ (2 / 3 : ℝ))) ≤
          (1 / 4096 : ℝ) ^ 2 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
      norm_num at hm2 ⊢
    have hmis : (1 / 65536 : ℝ) ≤
        max (1 * 1 ^ 2 / (256 * 4096))
          (max (((1 : ℝ) * (1 / 4096 : ℝ) ^ 2 * 1 ^ 4) ^ (1 / 3 : ℝ) / 4096 ^ (2 / 3 : ℝ))
            (((1 : ℝ) * 0 ^ 2) ^ (1 / 3 : ℝ) * 1 ^ 2 / 4096 ^ (2 / 3 : ℝ))) :=
      (by rw [hZ13, hR23]; norm_num : (1 / 65536 : ℝ) ≤ _).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    linarith [show (3 : ℝ) * (2 / 4 ^ 10) < 1 / 65536 by norm_num]

/-- **Unbounded failure of the original-parameter Case 5 misprint** (`neurips_2026.tex:3684`): no
universal constant `C` bounds the misprinted Case 5 expression by `C * diagLOrig`. -/
theorem not_case5_orig_misprint_le_const_mul_diagL (C : ℝ) :
    ∃ H B K R τ ζStar : ℝ, 0 < H ∧ 0 < B ∧ 2 ≤ K ∧ 1 ≤ R ∧ 0 ≤ τ ∧ τ * B ≤ ζStar ∧
      H * B / (K * Real.sqrt R) ≤ ζStar ∧ ζStar ≤ H * B / Real.sqrt R ∧
      C * diagLOrig H B K R τ ζStar <
        max (H * B ^ 2 / (K * R)) (max ((H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ))
          ((H * τ ^ 2) ^ (1 / 3 : ℝ) * B ^ 2 / R ^ (2 / 3 : ℝ))) := by
  set m : ℕ := Nat.ceil (max C 0) + 2
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hm_pos : (0 : ℝ) < m := by linarith
  let K : ℝ := (m : ℝ) ^ 4; let R : ℝ := (m : ℝ) ^ 6; let ζ : ℝ := 1 / (m : ℝ) ^ 6
  have hsqrtR : Real.sqrt R = (m : ℝ) ^ 3 := by
    rw [show R = ((m : ℝ) ^ 3) ^ 2 by dsimp only [R]; ring, Real.sqrt_sq (by positivity)]
  have hK2 : 2 ≤ K := (by norm_num : (2 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hm2 4)
  have hR1 : 1 ≤ R := by dsimp only [R]; exact one_le_pow₀ (by linarith)
  have hlo : 1 * 1 / (K * Real.sqrt R) ≤ ζ := by
    rw [hsqrtR]; dsimp only [K, ζ]; rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1 : ℝ) * (m : ℝ) ^ 6 = (m : ℝ) ^ 6 := one_mul _
      _ ≤ (m : ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = 1 * ((m : ℝ) ^ 4 * (m : ℝ) ^ 3) := by ring
  have hhi : ζ ≤ 1 * 1 / Real.sqrt R := by
    rw [hsqrtR, one_mul]; dsimp only [ζ]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  refine ⟨1, 1, K, R, 0, ζ, one_pos, one_pos, hK2, hR1, le_rfl,
    by rw [zero_mul]; dsimp only [ζ]; positivity, hlo, hhi, ?_⟩
  have hR23 : R ^ (2 / 3 : ℝ) = (m : ℝ) ^ 4 := by
    rw [show R = ((m : ℝ) ^ 2) ^ 3 by dsimp only [R]; ring,
      ← Real.rpow_natCast ((m : ℝ) ^ 2) 3, ← Real.rpow_mul (by positivity)]
    norm_num; ring
  have hZ13 : ((1 : ℝ) * ζ ^ 2 * 1 ^ 4) ^ (1 / 3 : ℝ) = 1 / (m : ℝ) ^ 4 := by
    rw [show (1 : ℝ) * ζ ^ 2 * 1 ^ 4 = (1 / (m : ℝ) ^ 4) ^ 3 by dsimp only [ζ]; ring,
      ← Real.rpow_natCast (1 / (m : ℝ) ^ 4) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hL_le : diagLOrig 1 1 K R 0 ζ ≤ 2 / (m : ℝ) ^ 10 := by
    rw [diagLOrig_def, show min ((1 : ℝ) * 1 ^ 2 / R) (0 * 1 ^ 2 / Real.sqrt R) = 0 by
      rw [zero_mul, zero_div, min_eq_right (by positivity)]]
    have hm2' : min ((1 : ℝ) * 1 ^ 2) (min (ζ ^ 2 / 1)
        (((1 : ℝ) * ζ ^ 2 * 1 ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ))) ≤ 1 / (m : ℝ) ^ 10 := by
      refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      dsimp only [ζ]; rw [div_one, div_pow, one_pow, one_div, one_div, ← pow_mul,
        inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [add_zero, show (1 : ℝ) * 1 ^ 2 / (K * R) = 1 / (m : ℝ) ^ 10 by dsimp only [K, R]; ring]
    linarith [show (2 : ℝ) / (m : ℝ) ^ 10 = 1 / (m : ℝ) ^ 10 + 1 / (m : ℝ) ^ 10 by ring]
  have hL_nn : 0 ≤ diagLOrig 1 1 K R 0 ζ := by
    rw [diagLOrig_def]
    have hζ0 : 0 ≤ ζ := by dsimp only [ζ]; positivity
    exact add_nonneg (add_nonneg (by positivity) (le_min (by positivity) (by positivity)))
      (le_min (by positivity) (le_min (by positivity)
        (div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))))
  have hmis_ge : 1 / (m : ℝ) ^ 8 ≤
      max (1 * 1 ^ 2 / (K * R))
        (max (((1 : ℝ) * ζ ^ 2 * 1 ^ 4) ^ (1 / 3 : ℝ) / R ^ (2 / 3 : ℝ))
          (((1 : ℝ) * 0 ^ 2) ^ (1 / 3 : ℝ) * 1 ^ 2 / R ^ (2 / 3 : ℝ))) :=
    (le_trans (by rw [hZ13, hR23, show 1 / (m : ℝ) ^ 4 / (m : ℝ) ^ 4 = 1 / (m : ℝ) ^ 8 by ring])
      (le_max_left _ _)).trans (le_max_right _ _)
  by_cases hC0 : C ≤ 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hC0 hL_nn, one_div_pos.mpr (pow_pos hm_pos 8)]
  · push Not at hC0
    have hm_gt : C + 1 < (m : ℝ) := by
      have hceil : max C 0 ≤ Nat.ceil (max C 0) := Nat.le_ceil _
      have hcast : (m : ℝ) = (Nat.ceil (max C 0) : ℝ) + 2 := by push_cast [m]; rfl
      linarith [le_max_left C 0]
    have h2m : 2 * C < (m : ℝ) ^ 2 :=
      calc 2 * C < 2 * (m : ℝ) := by linarith
        _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hm2 hm_pos.le
        _ = (m : ℝ) ^ 2 := (sq (m : ℝ)).symm
    have hlt : C * (2 / (m : ℝ) ^ 10) < 1 / (m : ℝ) ^ 8 := by
      rw [show C * (2 / (m : ℝ) ^ 10) = (2 * C) / (m : ℝ) ^ 10 by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      calc 2 * C * (m : ℝ) ^ 8 < (m : ℝ) ^ 2 * (m : ℝ) ^ 8 :=
            mul_lt_mul_of_pos_right h2m (pow_pos hm_pos 8)
        _ = 1 * (m : ℝ) ^ 10 := by ring
    linarith [mul_le_mul_of_nonneg_left hL_le hC0.le]

end AppendixGRegimes

/-! ### 4. Appendix H: Prior Upper and Lower Bounds and Strict Asymptotic Gap -/

section AppendixH

/-- Normalized upper bound of Koloskova et al. (2020): `U_K = \alpha (1 + y_0^{2/3})`. -/
def diagUK (α y₀ : ℝ) : ℝ := α * (1 + y₀ ^ (2 / 3 : ℝ))

/-- Definitional formula for `diagUK`. -/
theorem diagUK_def (α y₀ : ℝ) : diagUK α y₀ = α * (1 + y₀ ^ (2 / 3 : ℝ)) := by rfl

/-- Normalized lower bound of Patel et al. (2025):
`L_P = \alpha (1/K + x_0 + x_0^{1/3} y_0^{2/3})`. -/
def diagLP (α K x₀ y₀ : ℝ) : ℝ :=
  α * (1 / K + x₀ + x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ))

/-- Definitional formula for `diagLP`. -/
theorem diagLP_def (α K x₀ y₀ : ℝ) :
    diagLP α K x₀ y₀ = α * (1 / K + x₀ + x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ)) := by rfl

/-- Piecewise dominant term of `U_K`. -/
def diagUKPiecewise (α y₀ : ℝ) : ℝ := if y₀ ≤ 1 then α else α * y₀ ^ (2 / 3 : ℝ)

/-- Definitional formula for `diagUKPiecewise`. -/
theorem diagUKPiecewise_def (α y₀ : ℝ) :
    diagUKPiecewise α y₀ = if y₀ ≤ 1 then α else α * y₀ ^ (2 / 3 : ℝ) := by rfl

/-- Piecewise dominant term of `L_P`. -/
def diagLPPiecewise (α K x₀ y₀ : ℝ) : ℝ :=
  if x₀ ≤ 1 / K ∧ x₀ * y₀ ^ 2 ≤ 1 / K ^ 3 then α / K
  else if y₀ ≤ x₀ then α * x₀
  else α * x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ)

/-- Definitional formula for `diagLPPiecewise`. -/
theorem diagLPPiecewise_def (α K x₀ y₀ : ℝ) :
    diagLPPiecewise α K x₀ y₀ =
      if x₀ ≤ 1 / K ∧ x₀ * y₀ ^ 2 ≤ 1 / K ^ 3 then α / K
      else if y₀ ≤ x₀ then α * x₀
      else α * x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ) := by rfl

/-- Appendix H Koloskova upper-bound Case 1 (`0 ≤ y_0 ≤ 1`): `U_K \sim \alpha`. -/
theorem diagUK_case1 {α y₀ : ℝ} (hα : 0 ≤ α) (hy0 : 0 ≤ y₀) (hy1 : y₀ ≤ 1) :
    α ≤ diagUK α y₀ ∧ diagUK α y₀ ≤ 2 * α := by
  rw [diagUK_def]
  have hle : α * (1 + y₀ ^ (2 / 3 : ℝ)) ≤ α * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [rpow_two_thirds_le_one hy0 hy1]) hα
  exact ⟨le_mul_of_one_le_right hα (by linarith [Real.rpow_nonneg hy0 (2 / 3 : ℝ)]), by linarith⟩

/-- Appendix H Koloskova upper-bound Case 2 (`1 ≤ y_0`): `U_K \sim \alpha y_0^{2/3}`. -/
theorem diagUK_case2 {α y₀ : ℝ} (hα : 0 ≤ α) (hy1 : 1 ≤ y₀) :
    α * y₀ ^ (2 / 3 : ℝ) ≤ diagUK α y₀ ∧ diagUK α y₀ ≤ 2 * (α * y₀ ^ (2 / 3 : ℝ)) := by
  have h1 : 1 ≤ y₀ ^ (2 / 3 : ℝ) := one_le_rpow_two_thirds hy1
  rw [diagUK_def]
  have hle : α * (1 + y₀ ^ (2 / 3 : ℝ)) ≤ α * (2 * y₀ ^ (2 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hα
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hα, by linarith⟩

/-- Appendix H Patel lower-bound Case 1 (`0 ≤ x_0 ≤ 1/K`, `x_0 y_0^2 ≤ 1/K^3`):
`L_P \sim \alpha / K`. -/
theorem diagLP_case1 {α K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (hx0 : 0 ≤ x₀) (hxK : x₀ ≤ 1 / K) (hy0 : 0 ≤ y₀) (hxy : x₀ * y₀ ^ 2 ≤ 1 / K ^ 3) :
    α / K ≤ diagLP α K x₀ y₀ ∧ diagLP α K x₀ y₀ ≤ 3 * (α / K) := by
  have hK_pos : 0 < K := by linarith
  have hprod : x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ) ≤ 1 / K := by
    rw [← rpow_one_third_sq_mul hx0 hy0]
    exact (Real.rpow_le_rpow (by positivity) hxy (by norm_num)).trans_eq (by
      rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
        ← Real.rpow_natCast K 3, ← Real.rpow_mul hK_pos.le]; norm_num)
  have hp0 : 0 ≤ x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hy0 _)
  rw [diagLP_def, show α / K = α * (1 / K) by ring,
    show 3 * (α * (1 / K)) = α * (3 * (1 / K)) by ring]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hα, mul_le_mul_of_nonneg_left (by linarith) hα⟩

/-- Appendix H Patel lower-bound Case 2 (`1/K ≤ x_0`, `0 ≤ y_0 ≤ x_0`): `L_P \sim \alpha x_0`. -/
theorem diagLP_case2 {α K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (hxK : 1 / K ≤ x₀) (hy0 : 0 ≤ y₀) (hyx : y₀ ≤ x₀) :
    α * x₀ ≤ diagLP α K x₀ y₀ ∧ diagLP α K x₀ y₀ ≤ 3 * (α * x₀) := by
  have hx0 : 0 ≤ x₀ := (div_nonneg zero_le_one (by linarith)).trans hxK
  have hprod : x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ) ≤ x₀ :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 hyx (by norm_num))
      (Real.rpow_nonneg hx0 _)).trans_eq ((Real.rpow_add' hx0 (by norm_num)).symm.trans
        (by norm_num))
  have hp0 : 0 ≤ x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hy0 _)
  have hK0 : 0 ≤ 1 / K := by positivity
  rw [diagLP_def, show 3 * (α * x₀) = α * (3 * x₀) by ring]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hα, mul_le_mul_of_nonneg_left (by linarith) hα⟩

/-- Appendix H Patel lower-bound Case 3 (`0 ≤ x_0 ≤ y_0`, `1/K^3 ≤ x_0 y_0^2`):
`L_P \sim \alpha x_0^{1/3} y_0^{2/3}`. -/
theorem diagLP_case3 {α K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (hx0 : 0 ≤ x₀) (hxy : x₀ ≤ y₀) (hKxy : 1 / K ^ 3 ≤ x₀ * y₀ ^ 2) :
    α * x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ) ≤ diagLP α K x₀ y₀ ∧
      diagLP α K x₀ y₀ ≤ 3 * (α * x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ)) := by
  have hK_pos : 0 < K := by linarith
  have hy0 : 0 ≤ y₀ := hx0.trans hxy
  have h1K : 1 / K ≤ x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ) := by
    rw [← rpow_one_third_sq_mul hx0 hy0]
    exact (by rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
      ← Real.rpow_natCast K 3, ← Real.rpow_mul hK_pos.le]; norm_num :
      (1 / K ^ 3) ^ (1 / 3 : ℝ) = 1 / K) ▸ Real.rpow_le_rpow (by positivity) hKxy (by norm_num)
  have hx_le := self_le_rpow_one_third_mul_rpow_two_thirds hx0 hxy
  have hK0 : 0 ≤ 1 / K := by positivity
  rw [diagLP_def, mul_assoc α, show 3 * (α * (x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ))) =
    α * (3 * (x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ))) by ring]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hα, mul_le_mul_of_nonneg_left (by linarith) hα⟩

/-- On the practical domain `x_0 = \tau / H ≤ 1`, Patel's lower bound never exceeds
`2 * U_K`. -/
theorem diagLP_le_two_mul_diagUK {α K x₀ y₀ : ℝ} (hα : 0 ≤ α) (hK : 1 ≤ K)
    (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1) (hy0 : 0 ≤ y₀) :
    diagLP α K x₀ y₀ ≤ 2 * diagUK α y₀ := by
  have h1K : 1 / K ≤ 1 := div_le_one_of_le₀ hK (by linarith)
  have hy23 : x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ) ≤ 2 * y₀ ^ (2 / 3 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (Real.rpow_le_one hx0 hx1 (by norm_num : (0 : ℝ) ≤ 1 / 3))
      (Real.rpow_nonneg hy0 (2 / 3 : ℝ))
    linarith [Real.rpow_nonneg hy0 (2 / 3 : ℝ)]
  rw [diagLP_def, diagUK_def]
  have hle : α * (1 / K + x₀ + x₀ ^ (1 / 3 : ℝ) * y₀ ^ (2 / 3 : ℝ)) ≤
      α * (2 * (1 + y₀ ^ (2 / 3 : ℝ))) :=
    mul_le_mul_of_nonneg_left (by linarith) hα
  linarith

/-- **Strict asymptotic gap in Appendix H**: no universal constant `C` satisfies `U_K ≤ C * L_P`
across the `(\tau, \zeta_\star)` diagram (`0 ≤ x_0 ≤ 1`, `0 ≤ y_0 ≤ 1`). -/
theorem not_diagUK_le_const_mul_diagLP (C : ℝ) :
    ∃ α K x₀ y₀ : ℝ, 0 < α ∧ 2 ≤ K ∧ 0 < x₀ ∧ x₀ ≤ 1 ∧ 0 < y₀ ∧ y₀ ≤ 1 ∧
      C * diagLP α K x₀ y₀ < diagUK α y₀ := by
  set n : ℕ := Nat.ceil (max C 0) + 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  let K : ℝ := 3 * (n : ℝ)
  let x : ℝ := 1 / K ^ 2
  have hK2 : 2 ≤ K := by dsimp only [K]; linarith
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  refine ⟨1, K, x, x, one_pos, hK2, hx0, hx1, hx0, hx1, ?_⟩
  have hLP : diagLP 1 K x x ≤ 3 / K := by
    rw [diagLP_def, one_mul]
    have hx_le : x ≤ 1 / K := by
      dsimp only [x]
      exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by linarith) (by norm_num))
    have hxx : x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) = x := by rw [← Real.rpow_add hx0]; norm_num
    rw [hxx]; linarith [show (3 : ℝ) / K = 1 / K + 1 / K + 1 / K by ring]
  have hUK : 1 ≤ diagUK 1 x := (diagUK_case1 zero_le_one hx0.le hx1).1
  have hLP_nn : 0 ≤ diagLP 1 K x x := by
    rw [diagLP_def, one_mul]
    exact add_nonneg (add_nonneg (by positivity) hx0.le)
      (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _))
  by_cases hC0 : C ≤ 0
  · have : C * diagLP 1 K x x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hLP_nn
    linarith
  · push Not at hC0
    have hn_gt : C < (n : ℝ) := by
      have hceil : max C 0 ≤ Nat.ceil (max C 0) := Nat.le_ceil _
      have hcast : (n : ℝ) = (Nat.ceil (max C 0) : ℝ) + 2 := by push_cast [n]; rfl
      linarith [le_max_left C 0]
    have hlt : C * (3 / K) < 1 := by
      dsimp only [K]
      rw [show C * (3 / (3 * (n : ℝ))) = C / (n : ℝ) by field_simp [(by linarith : (n : ℝ) ≠ 0)],
        div_lt_one (by linarith)]
      exact hn_gt
    have hmul : C * diagLP 1 K x x ≤ C * (3 / K) := mul_le_mul_of_nonneg_left hLP hC0.le
    linarith

end AppendixH

end Papers.arxiv_2607_14731

end

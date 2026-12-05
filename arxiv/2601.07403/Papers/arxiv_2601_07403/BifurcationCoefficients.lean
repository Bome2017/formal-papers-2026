module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_07403.BifurcationVectors

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Center-Manifold Bifurcation Coefficients $a, b$ and Section 3.5 Counterexamples
(`arXiv:2601.07403`, Section 3.5)

This module formalizes the exact second-order and parameter-derivative Taylor / center-manifold
bifurcation coefficients `exactBifA` and `exactBifB` at $(E_0, \alpha^*)$ from Section 3.5 of
`arXiv:2601.07403`, compares them with the printed expressions `printedBifA` (Eqs. (25), (26), (29))
and `printedBifB` (Eqs. (27)–(28), lines 735, 739), and provides compiling counterexamples for all
three Section 3.5 discrepancies documented in `README.md#formalization-notes` Item 3.

## Main declarations

- `Papers.arxiv_2601_07403.bifA1`, `Papers.arxiv_2601_07403.bifA2`,
  `Papers.arxiv_2601_07403.exactBifA`, `Papers.arxiv_2601_07403.printedBifA`,
  `Papers.arxiv_2601_07403.exactBifB`, `Papers.arxiv_2601_07403.printedBifB`,
  `Papers.arxiv_2601_07403.exactAlphaC`, `Papers.arxiv_2601_07403.printedAlphaC`.
- `Papers.arxiv_2601_07403.inner_bifLeftVec_vectorField_withAlpha`,
  `Papers.arxiv_2601_07403.inner_bifLeftVec_vectorField_bifParams`,
  `Papers.arxiv_2601_07403.hasDerivAt_inner_bifLeftVec_vectorField_bifParams`,
  `Papers.arxiv_2601_07403.second_deriv_inner_bifLeftVec_vectorField_bifParams`,
  `Papers.arxiv_2601_07403.inner_bifLeftVec_genericJacobianCLM_dfe_bifRightVec`,
  `Papers.arxiv_2601_07403.hasDerivAt_exactBifB`,
  `Papers.arxiv_2601_07403.inner_bifRightVec_genericJacobianCLM_dfe_bifRightVec`.
- `Papers.arxiv_2601_07403.exactBifA_symm_pos_iff`,
  `Papers.arxiv_2601_07403.printedBifA_ne_exactBifA`,
  `Papers.arxiv_2601_07403.printedBifA_sign_counterexample`,
  `Papers.arxiv_2601_07403.printedBifB_ne_exactBifB`,
  `Papers.arxiv_2601_07403.asymmBifCounterexampleParams`,
  `Papers.arxiv_2601_07403.line745_threshold_counterexample`.

## Source correspondence

Corresponds to `twostrainbg.tex`, Section 3.5 (lines 702–745, Eqs. (23)–(29)).

## Formalization notes

1. `printedBifA` (Eqs. (25), (26), (29)) includes an extraneous
   $-\frac{2\bar{\gamma}\beta}{\kappa S^*}(v_2 + v_3)\omega_2 \omega_3$ cross-term, reversing its
   sign at Table 1 ADE parameter values (`printedBifA_sign_counterexample`).
2. `printedBifB` (Eqs. (27)–(28), lines 735, 739) replaces $v_k$ with $\omega_k$
   (`printedBifB_ne_exactBifB`).
3. Line 745 writes `($a<0$)` instead of `$a>0$` and asserts an unconditional bound $\alpha \le
   A_2 / A_1$ (`line745_threshold_counterexample`).
-/

public section

namespace Papers.arxiv_2601_07403

open Filter Set Topology

/-- Auxiliary coefficient $A_1 = \frac{2 \bar{\gamma}}{S^*} \left(\frac{\beta}{\kappa} +
\frac{\bar{\gamma}}{\mu}\right)$ (`twostrainbg.tex`, line 728). -/
noncomputable def bifA1 (p : ModelParams) : ℝ :=
  (2 * p.γbar / p.dfeS) * (p.β / p.κ + p.γbar / p.μ)

/-- Definitional unfolding of `bifA1`. -/
lemma bifA1_def (p : ModelParams) :
    bifA1 p = (2 * p.γbar / p.dfeS) * (p.β / p.κ + p.γbar / p.μ) := by rfl

/-- Auxiliary coefficient $A_2 = \frac{2 \sigma \gamma \nu \bar{\gamma}^2}{\bar{\nu} \bar{\delta}
\mu S^*}$ (`twostrainbg.tex`, line 728). -/
noncomputable def bifA2 (p : ModelParams) : ℝ :=
  (2 * p.σ * p.γ * p.ν * p.γbar ^ 2) / (p.νbar * p.δbar * p.μ * p.dfeS)

/-- Definitional unfolding of `bifA2`. -/
lemma bifA2_def (p : ModelParams) :
    bifA2 p = (2 * p.σ * p.γ * p.ν * p.γbar ^ 2) / (p.νbar * p.δbar * p.μ * p.dfeS) := by rfl

/-- Strict positivity of `bifA1 p`. -/
lemma bifA1_pos (p : ModelParams) : 0 < bifA1 p := by
  rw [bifA1_def]
  have h1 := p.γbar_pos; have h2 := p.dfeS_pos; have h3 := p.β_pos
  have h4 := p.κ_pos; have h5 := p.μ_pos
  positivity

/-- Strict positivity of `bifA2 p`. -/
lemma bifA2_pos (p : ModelParams) : 0 < bifA2 p := by
  rw [bifA2_def]
  have h1 := p.σ_pos; have h2 := p.γ_pos; have h3 := p.ν_pos; have h4 := p.γbar_pos
  have h5 := p.νbar_pos; have h6 := p.δbar_pos; have h7 := p.μ_pos; have h8 := p.dfeS_pos
  positivity

/-- Exact second-order bifurcation coefficient
$$a_{\mathrm{exact}} = -\frac{2 \bar{\gamma}}{S^*} \left[\left(\frac{\beta}{\kappa} +
  \frac{\bar{\gamma}}{\mu}\right)(v_2 \omega_2^2 + v_3 \omega_3^2) +
  \frac{\bar{\gamma}}{\mu}(v_2 + v_3)\omega_2 \omega_3\right] +
  \frac{A_2}{\alpha^*}(v_2 + v_3)\omega_2 \omega_3$$
equal to $\left.\frac{d^2}{dt^2}\right|_{t=0} \langle \mathbf{v}, F(\alpha^*, E_0 + t \mathbf{w})
\rangle$. -/
noncomputable def exactBifA (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) : ℝ :=
  -(2 * p.γbar / p.dfeS) *
      ((p.β / p.κ + p.γbar / p.μ) * (v₂ * ω₂ ^ 2 + v₃ * ω₃ ^ 2) +
        (p.γbar / p.μ) * (v₂ + v₃) * ω₂ * ω₃) +
    (bifA2 p / alphaStar p) * (v₂ + v₃) * ω₂ * ω₃

/-- Definitional unfolding of `exactBifA`. -/
lemma exactBifA_def (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    exactBifA p ω₂ ω₃ v₂ v₃ =
      -(2 * p.γbar / p.dfeS) *
          ((p.β / p.κ + p.γbar / p.μ) * (v₂ * ω₂ ^ 2 + v₃ * ω₃ ^ 2) +
            (p.γbar / p.μ) * (v₂ + v₃) * ω₂ * ω₃) +
        (bifA2 p / alphaStar p) * (v₂ + v₃) * ω₂ * ω₃ := by rfl

/-- Printed bifurcation coefficient $a|_{\mathrm{printed}} = -A_1 (v_2 \omega_2 + v_3 \omega_3)
(\omega_2 + \omega_3) + \frac{A_2}{\alpha^*} (v_2 + v_3) \omega_2 \omega_3$ from
Eqs. (25) and (29) (`twostrainbg.tex`, lines 726, 743). -/
noncomputable def printedBifA (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) : ℝ :=
  -bifA1 p * (v₂ * ω₂ + v₃ * ω₃) * (ω₂ + ω₃) + (bifA2 p / alphaStar p) * (v₂ + v₃) * ω₂ * ω₃

/-- Definitional unfolding of `printedBifA`. -/
lemma printedBifA_def (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    printedBifA p ω₂ ω₃ v₂ v₃ =
      -bifA1 p * (v₂ * ω₂ + v₃ * ω₃) * (ω₂ + ω₃) +
        (bifA2 p / alphaStar p) * (v₂ + v₃) * ω₂ * ω₃ := by rfl

/-- Equivalent expanded form (Eq. (29)) of `printedBifA`. -/
lemma printedBifA_eq_alt (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    printedBifA p ω₂ ω₃ v₂ v₃ =
      -bifA1 p * (v₂ * ω₂ ^ 2 + v₃ * ω₃ ^ 2) +
        (bifA2 p / alphaStar p - bifA1 p) * (v₂ + v₃) * ω₂ * ω₃ := by
  rw [printedBifA_def]
  ring

/-- Difference between the true bifurcation coefficient `exactBifA` and the printed expression
`printedBifA` (Eqs. (25) and (29)): the printed expression contains an extraneous
$-\frac{2 \bar{\gamma} \beta}{\kappa S^*} (v_2 + v_3) \omega_2 \omega_3$ cross-term. -/
lemma exactBifA_sub_printedBifA (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    exactBifA p ω₂ ω₃ v₂ v₃ - printedBifA p ω₂ ω₃ v₂ v₃ =
      (2 * p.γbar * p.β / (p.κ * p.dfeS)) * (v₂ + v₃) * ω₂ * ω₃ := by
  have hκ := p.κ_pos.ne'; have hμ := p.μ_pos.ne'; have hS := p.dfeS_pos.ne'
  rw [exactBifA_def, printedBifA_def, bifA1_def]
  field_simp [hκ, hμ, hS]
  ring

/-- Exact parameter-derivative bifurcation coefficient
$b_{\mathrm{exact}} = \sum_{k,i} v_k \omega_i \frac{\partial^2 F_k}{\partial x_i \partial \alpha}
(E_0, \alpha^*) = \frac{\bar{\gamma}}{\alpha^*} (v_2 \omega_2 + v_3 \omega_3)$. -/
noncomputable def exactBifB (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) : ℝ :=
  (p.γbar / alphaStar p) * (v₂ * ω₂ + v₃ * ω₃)

/-- Definitional unfolding of `exactBifB`. -/
lemma exactBifB_def (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    exactBifB p ω₂ ω₃ v₂ v₃ = (p.γbar / alphaStar p) * (v₂ * ω₂ + v₃ * ω₃) := by rfl

/-- Printed parameter-derivative expression
$b|_{\mathrm{printed}} = \frac{\bar{\gamma}^2}{\alpha^* \mu} (\omega_2 + \omega_3)^2 +
\frac{\bar{\gamma}}{\alpha^*} (\omega_2^2 + \omega_3^2)$ (Eq. (28), `twostrainbg.tex`, line 739),
obtained by substituting $\omega_k$ for $v_k$ on line 735 (Eq. (27)). -/
noncomputable def printedBifB (p : ModelParams) (ω₂ ω₃ : ℝ) : ℝ :=
  (p.γbar ^ 2 / (alphaStar p * p.μ)) * (ω₂ + ω₃) ^ 2 +
    (p.γbar / alphaStar p) * (ω₂ ^ 2 + ω₃ ^ 2)

/-- Definitional unfolding of `printedBifB`. -/
lemma printedBifB_def (p : ModelParams) (ω₂ ω₃ : ℝ) :
    printedBifB p ω₂ ω₃ =
      (p.γbar ^ 2 / (alphaStar p * p.μ)) * (ω₂ + ω₃) ^ 2 +
        (p.γbar / alphaStar p) * (ω₂ ^ 2 + ω₃ ^ 2) := by rfl

/-- Positivity of `exactBifB` when $\omega_2, \omega_3, v_2, v_3 > 0$. -/
lemma exactBifB_pos (p : ModelParams) {ω₂ ω₃ v₂ v₃ : ℝ}
    (hω₂ : 0 < ω₂) (hω₃ : 0 < ω₃) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    0 < exactBifB p ω₂ ω₃ v₂ v₃ := by
  rw [exactBifB_def]
  have h1 := p.γbar_pos; have h2 := alphaStar_pos p
  positivity

/-- Exact threshold $\alpha_{c,\mathrm{exact}}$ for `0 < exactBifA p ω₂ ω₃ v₂ v₃`. -/
noncomputable def exactAlphaC (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) : ℝ :=
  (bifA2 p * (v₂ + v₃) * ω₂ * ω₃) /
    ((2 * p.γbar / p.dfeS) * ((p.β / p.κ + p.γbar / p.μ) * (v₂ * ω₂ ^ 2 + v₃ * ω₃ ^ 2) +
      (p.γbar / p.μ) * (v₂ + v₃) * ω₂ * ω₃))

/-- Definitional unfolding of `exactAlphaC`. -/
lemma exactAlphaC_def (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    exactAlphaC p ω₂ ω₃ v₂ v₃ =
      (bifA2 p * (v₂ + v₃) * ω₂ * ω₃) /
        ((2 * p.γbar / p.dfeS) * ((p.β / p.κ + p.γbar / p.μ) * (v₂ * ω₂ ^ 2 + v₃ * ω₃ ^ 2) +
          (p.γbar / p.μ) * (v₂ + v₃) * ω₂ * ω₃)) := by rfl

/-- Printed threshold $\alpha_c = \frac{A_2 (v_2 + v_3) \omega_2 \omega_3}{A_1 (v_2 \omega_2 +
v_3 \omega_3) (\omega_2 + \omega_3)}$ (Eq. (26), line 731). -/
noncomputable def printedAlphaC (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) : ℝ :=
  (bifA2 p * (v₂ + v₃) * ω₂ * ω₃) / (bifA1 p * (v₂ * ω₂ + v₃ * ω₃) * (ω₂ + ω₃))

/-- Definitional unfolding of `printedAlphaC`. -/
lemma printedAlphaC_def (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    printedAlphaC p ω₂ ω₃ v₂ v₃ =
      (bifA2 p * (v₂ + v₃) * ω₂ * ω₃) / (bifA1 p * (v₂ * ω₂ + v₃ * ω₃) * (ω₂ + ω₃)) := by rfl

/-- Threshold characterization `0 < exactBifA ↔ alphaStar p < exactAlphaC`. -/
lemma exactBifA_pos_iff_lt_exactAlphaC (p : ModelParams) {ω₂ ω₃ v₂ v₃ : ℝ}
    (hω₂ : 0 < ω₂) (hω₃ : 0 < ω₃) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    0 < exactBifA p ω₂ ω₃ v₂ v₃ ↔ alphaStar p < exactAlphaC p ω₂ ω₃ v₂ v₃ := by
  have ha := alphaStar_pos p
  let den : ℝ := (2 * p.γbar / p.dfeS) *
      ((p.β / p.κ + p.γbar / p.μ) * (v₂ * ω₂ ^ 2 + v₃ * ω₃ ^ 2) +
        (p.γbar / p.μ) * (v₂ + v₃) * ω₂ * ω₃)
  have hden : 0 < den := by
    have h1 := p.γbar_pos; have h2 := p.dfeS_pos; have h3 := p.β_pos
    have h4 := p.κ_pos; have h5 := p.μ_pos
    exact mul_pos (div_pos (mul_pos zero_lt_two h1) h2)
      (add_pos
        (mul_pos (add_pos (div_pos h3 h4) (div_pos h1 h5))
          (add_pos (mul_pos hv₂ (sq_pos_of_pos hω₂)) (mul_pos hv₃ (sq_pos_of_pos hω₃))))
        (mul_pos (mul_pos (mul_pos (div_pos h1 h5) (add_pos hv₂ hv₃)) hω₂) hω₃))
  have hrew : exactBifA p ω₂ ω₃ v₂ v₃ =
      (bifA2 p * (v₂ + v₃) * ω₂ * ω₃ - alphaStar p * den) / alphaStar p := by
    rw [exactBifA_def]; dsimp [den]; field_simp [ha.ne']; ring
  have hal : exactAlphaC p ω₂ ω₃ v₂ v₃ = (bifA2 p * (v₂ + v₃) * ω₂ * ω₃) / den := by
    rw [exactAlphaC_def]
  rw [hrew, div_pos_iff_of_pos_right ha, sub_pos, hal, lt_div_iff₀ hden]

/-- Threshold characterization `0 < printedBifA ↔ alphaStar p < printedAlphaC`. -/
lemma printedBifA_pos_iff_lt_printedAlphaC (p : ModelParams) {ω₂ ω₃ v₂ v₃ : ℝ}
    (hω₂ : 0 < ω₂) (hω₃ : 0 < ω₃) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    0 < printedBifA p ω₂ ω₃ v₂ v₃ ↔ alphaStar p < printedAlphaC p ω₂ ω₃ v₂ v₃ := by
  have ha := alphaStar_pos p
  let den : ℝ := bifA1 p * (v₂ * ω₂ + v₃ * ω₃) * (ω₂ + ω₃)
  have hden : 0 < den := by have := bifA1_pos p; dsimp [den]; positivity
  have hrew : printedBifA p ω₂ ω₃ v₂ v₃ =
      (bifA2 p * (v₂ + v₃) * ω₂ * ω₃ - alphaStar p * den) / alphaStar p := by
    rw [printedBifA_def]; dsimp [den]; field_simp [ha.ne']; ring
  have hal : printedAlphaC p ω₂ ω₃ v₂ v₃ = (bifA2 p * (v₂ + v₃) * ω₂ * ω₃) / den := by
    rw [printedAlphaC_def]
  rw [hrew, div_pos_iff_of_pos_right ha, sub_pos, hal, lt_div_iff₀ hden]

@[simp]
lemma humanPop_dfe_add_smul_bifRightVec (p : ModelParams) (ω₂ ω₃ t : ℝ) :
    humanPop (p.dfe + t • bifRightVec p ω₂ ω₃) = p.dfeS := by
  have hw := humanPop_bifRightVec p ω₂ ω₃
  rw [humanPop_def] at hw ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ModelParams.dfe_0, ModelParams.dfe_1,
    ModelParams.dfe_2, ModelParams.dfe_3, ModelParams.dfe_4, ModelParams.dfe_5,
    ModelParams.dfe_6, ModelParams.dfe_7, ModelParams.dfe_8, ModelParams.dfe_9]
  have hmul : t * (bifRightVec p ω₂ ω₃ 0 + bifRightVec p ω₂ ω₃ 1 + bifRightVec p ω₂ ω₃ 2 +
      bifRightVec p ω₂ ω₃ 3 + bifRightVec p ω₂ ω₃ 4 + bifRightVec p ω₂ ω₃ 5 +
      bifRightVec p ω₂ ω₃ 6 + bifRightVec p ω₂ ω₃ 7 + bifRightVec p ω₂ ω₃ 8 +
      bifRightVec p ω₂ ω₃ 9) = 0 := by
    rw [hw, mul_zero]
  linarith [hmul]

@[simp]
lemma vectorPop_dfe_add_smul_bifRightVec (p : ModelParams) (ω₂ ω₃ t : ℝ) :
    vectorPop (p.dfe + t • bifRightVec p ω₂ ω₃) = p.dfeU := by
  have hw := vectorPop_bifRightVec p ω₂ ω₃
  rw [vectorPop_def] at hw ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ModelParams.dfe_10, ModelParams.dfe_11,
    ModelParams.dfe_12, ModelParams.dfe_13]
  have hmul : t * (bifRightVec p ω₂ ω₃ 10 + bifRightVec p ω₂ ω₃ 11 +
      bifRightVec p ω₂ ω₃ 12 + bifRightVec p ω₂ ω₃ 13) = 0 := by
    rw [hw, mul_zero]
  linarith [hmul]

/-- Exact quadratic identity along $t \mapsto E_0 + t \mathbf{w}$ for $\alpha > 0$:
$$\langle \mathbf{v}, F(\alpha, E_0 + t \mathbf{w}) \rangle
  = (\alpha - \alpha^*) b_{\mathrm{exact}}\,t
  + \frac{1}{2} \left(a_{\mathrm{exact}} - 2 (\alpha - \alpha^*)
    \frac{\bar{\gamma}^2}{\alpha^* \mu S^*} (v_2 \omega_2 + v_3 \omega_3)(\omega_2 + \omega_3)
  \right) t^2.$$ -/
theorem inner_bifLeftVec_vectorField_withAlpha (p : ModelParams) {α : ℝ} (hα : 0 < α)
    (ω₂ ω₃ v₂ v₃ t : ℝ) :
    inner ℝ (bifLeftVec p v₂ v₃)
        (vectorField (p.withAlpha α hα) (p.dfe + t • bifRightVec p ω₂ ω₃)) =
      (α - alphaStar p) * exactBifB p ω₂ ω₃ v₂ v₃ * t +
        (1 / 2) * (exactBifA p ω₂ ω₃ v₂ v₃ -
          2 * (α - alphaStar p) * (p.γbar ^ 2 / (alphaStar p * p.μ * p.dfeS)) *
            (v₂ * ω₂ + v₃ * ω₃) * (ω₂ + ω₃)) * t ^ 2 := by
  have hκ := p.κ_pos.ne'
  have hβ := p.β_pos.ne'
  have hμ := p.μ_pos.ne'
  have hγb := p.γbar_pos.ne'
  have hνb := p.νbar_pos.ne'
  have hδb := p.δbar_pos.ne'
  have hS := p.dfeS_pos.ne'
  have hU := p.dfeU_pos.ne'
  have ha := (alphaStar_pos p).ne'
  have hN : humanPop (p.dfe + t • bifRightVec p ω₂ ω₃) = p.dfeS :=
    humanPop_dfe_add_smul_bifRightVec p ω₂ ω₃ t
  have hM : vectorPop (p.dfe + t • bifRightVec p ω₂ ω₃) = p.dfeU :=
    vectorPop_dfe_add_smul_bifRightVec p ω₂ ω₃ t
  rw [inner_dengueState, sum_fin_fourteen]
  simp only [bifLeftVec_0, bifLeftVec_1, bifLeftVec_2, bifLeftVec_3, bifLeftVec_4,
    bifLeftVec_5, bifLeftVec_6, bifLeftVec_7, bifLeftVec_8, bifLeftVec_9,
    bifLeftVec_10, bifLeftVec_11, bifLeftVec_12, bifLeftVec_13, zero_mul, zero_add, add_zero]
  simp only [vectorField_1, vectorField_2, vectorField_7, vectorField_8,
    vectorField_11, vectorField_12, vectorField_13, hN, hM]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ModelParams.dfe_0, ModelParams.dfe_1, ModelParams.dfe_2, ModelParams.dfe_5, ModelParams.dfe_6,
    ModelParams.dfe_7, ModelParams.dfe_8, ModelParams.dfe_10, ModelParams.dfe_11,
    ModelParams.dfe_12, ModelParams.dfe_13,
    bifRightVec_0, bifRightVec_1, bifRightVec_2, bifRightVec_5, bifRightVec_6,
    bifRightVec_7, bifRightVec_8, bifRightVec_10, bifRightVec_11, bifRightVec_12, bifRightVec_13,
    ModelParams.withAlpha_α, ModelParams.withAlpha_σ, ModelParams.withAlpha_β,
    ModelParams.withAlpha_κ, ModelParams.withAlpha_γbar, ModelParams.withAlpha_δbar]
  rw [exactBifA_def, exactBifB_def, bifA2_def, alphaStar_def]
  field_simp [hκ, hβ, hμ, hγb, hνb, hδb, hS, hU, ha]
  ring

/-- At $\alpha = \alpha^*$, $\langle \mathbf{v}, F(\alpha^*, E_0 + t \mathbf{w}) \rangle =
\frac{1}{2} a_{\mathrm{exact}}\,t^2$ identically for all $t \in \mathbb{R}$. -/
theorem inner_bifLeftVec_vectorField_bifParams (p : ModelParams) (ω₂ ω₃ v₂ v₃ t : ℝ) :
    inner ℝ (bifLeftVec p v₂ v₃)
        (vectorField (bifParams p) (p.dfe + t • bifRightVec p ω₂ ω₃)) =
      (1 / 2) * exactBifA p ω₂ ω₃ v₂ v₃ * t ^ 2 := by
  have h := inner_bifLeftVec_vectorField_withAlpha p (alphaStar_pos p) ω₂ ω₃ v₂ v₃ t
  simpa [bifParams_def, sub_self] using h

/-- First derivative along $t \mapsto \langle \mathbf{v}, F(\alpha^*, E_0 + t \mathbf{w}) \rangle$
equals `exactBifA p ω₂ ω₃ v₂ v₃ * t`. -/
theorem hasDerivAt_inner_bifLeftVec_vectorField_bifParams (p : ModelParams) (ω₂ ω₃ v₂ v₃ t : ℝ) :
    HasDerivAt (fun s ↦ inner ℝ (bifLeftVec p v₂ v₃)
        (vectorField (bifParams p) (p.dfe + s • bifRightVec p ω₂ ω₃)))
      (exactBifA p ω₂ ω₃ v₂ v₃ * t) t := by
  have hfun : (fun s ↦ inner ℝ (bifLeftVec p v₂ v₃)
      (vectorField (bifParams p) (p.dfe + s • bifRightVec p ω₂ ω₃))) =
      fun s ↦ (1 / 2) * exactBifA p ω₂ ω₃ v₂ v₃ * s ^ 2 :=
    funext (inner_bifLeftVec_vectorField_bifParams p ω₂ ω₃ v₂ v₃)
  rw [hfun]
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℝ) * t) t := by
    simpa using hasDerivAt_pow (𝕜 := ℝ) 2 t
  have hd : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * exactBifA p ω₂ ω₃ v₂ v₃) * s ^ 2)
      (((1 / 2 : ℝ) * exactBifA p ω₂ ω₃ v₂ v₃) * ((2 : ℝ) * t)) t :=
    hp.const_mul ((1 / 2 : ℝ) * exactBifA p ω₂ ω₃ v₂ v₃)
  convert hd using 1
  ring

/-- The second directional derivative along $\mathbf{w}$ at $E_0$ paired with $\mathbf{v}$,
$\left.\frac{d^2}{dt^2}\right|_{t=0} \langle \mathbf{v}, F(\alpha^*, E_0 + t \mathbf{w}) \rangle$,
equals `exactBifA p ω₂ ω₃ v₂ v₃` (Eq. (23)). -/
theorem second_deriv_inner_bifLeftVec_vectorField_bifParams (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ inner ℝ (bifLeftVec p v₂ v₃)
      (vectorField (bifParams p) (p.dfe + s • bifRightVec p ω₂ ω₃))) t) (0 : ℝ) =
      exactBifA p ω₂ ω₃ v₂ v₃ := by
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ inner ℝ (bifLeftVec p v₂ v₃)
      (vectorField (bifParams p) (p.dfe + s • bifRightVec p ω₂ ω₃))) t =
      exactBifA p ω₂ ω₃ v₂ v₃ * t := fun t ↦
    (hasDerivAt_inner_bifLeftVec_vectorField_bifParams p ω₂ ω₃ v₂ v₃ t).deriv
  simp_rw [hderiv]
  have hid : HasDerivAt (fun t : ℝ ↦ exactBifA p ω₂ ω₃ v₂ v₃ * t)
      (exactBifA p ω₂ ω₃ v₂ v₃ * 1) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).const_mul (exactBifA p ω₂ ω₃ v₂ v₃)
  exact hid.deriv.trans (mul_one _)

/-- Bilinear pairing $\langle \mathbf{v}, \mathcal{J}_\alpha|_{E_0} \mathbf{w} \rangle =
(\alpha - \alpha^*) b_{\mathrm{exact}}$ for all $\alpha > 0$. -/
theorem inner_bifLeftVec_genericJacobianCLM_dfe_bifRightVec (p : ModelParams) {α : ℝ}
    (hα : 0 < α) (ω₂ ω₃ v₂ v₃ : ℝ) :
    inner ℝ (bifLeftVec p v₂ v₃)
        (genericJacobianCLM (p.withAlpha α hα) p.dfe (bifRightVec p ω₂ ω₃)) =
      (α - alphaStar p) * exactBifB p ω₂ ω₃ v₂ v₃ := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ inner ℝ (bifLeftVec p v₂ v₃)
      (vectorField (p.withAlpha α hα) (p.dfe + t • bifRightVec p ω₂ ω₃)))
      ((α - alphaStar p) * exactBifB p ω₂ ω₃ v₂ v₃) (0 : ℝ) := by
    have hfun : (fun t : ℝ ↦ inner ℝ (bifLeftVec p v₂ v₃)
        (vectorField (p.withAlpha α hα) (p.dfe + t • bifRightVec p ω₂ ω₃))) =
        fun t : ℝ ↦ (α - alphaStar p) * exactBifB p ω₂ ω₃ v₂ v₃ * t +
          (1 / 2) * (exactBifA p ω₂ ω₃ v₂ v₃ -
            2 * (α - alphaStar p) * (p.γbar ^ 2 / (alphaStar p * p.μ * p.dfeS)) *
              (v₂ * ω₂ + v₃ * ω₃) * (ω₂ + ω₃)) * t ^ 2 :=
      funext (inner_bifLeftVec_vectorField_withAlpha p hα ω₂ ω₃ v₂ v₃)
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ (α - alphaStar p) * exactBifB p ω₂ ω₃ v₂ v₃ * t)
        ((α - alphaStar p) * exactBifB p ω₂ ω₃ v₂ v₃ * 1) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_mul ((α - alphaStar p) * exactBifB p ω₂ ω₃ v₂ v₃)
    have h2 : HasDerivAt (fun t : ℝ ↦
        ((1 / 2 : ℝ) * (exactBifA p ω₂ ω₃ v₂ v₃ -
          2 * (α - alphaStar p) * (p.γbar ^ 2 / (alphaStar p * p.μ * p.dfeS)) *
            (v₂ * ω₂ + v₃ * ω₃) * (ω₂ + ω₃))) * t ^ 2)
        (((1 / 2 : ℝ) * (exactBifA p ω₂ ω₃ v₂ v₃ -
          2 * (α - alphaStar p) * (p.γbar ^ 2 / (alphaStar p * p.μ * p.dfeS)) *
            (v₂ * ω₂ + v₃ * ω₃) * (ω₂ + ω₃))) * ((2 : ℝ) * 0)) (0 : ℝ) := by
      simpa using (hasDerivAt_pow (𝕜 := ℝ) 2 (0 : ℝ)).const_mul _
    convert h1.fun_add h2 using 1
    ring
  have hchain : HasDerivAt (fun t : ℝ ↦ inner ℝ (bifLeftVec p v₂ v₃)
      (vectorField (p.withAlpha α hα) (p.dfe + t • bifRightVec p ω₂ ω₃)))
      (inner ℝ (bifLeftVec p v₂ v₃)
        (genericJacobianCLM (p.withAlpha α hα) p.dfe (bifRightVec p ω₂ ω₃))) (0 : ℝ) := by
    have hray : HasDerivAt (fun t : ℝ ↦ p.dfe + t • bifRightVec p ω₂ ω₃)
        (bifRightVec p ω₂ ω₃) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (bifRightVec p ω₂ ω₃)).const_add p.dfe
    have hvf : HasFDerivAt (vectorField (p.withAlpha α hα))
        (genericJacobianCLM (p.withAlpha α hα) p.dfe) p.dfe :=
      hasFDerivAt_vectorField_eq_genericJacobian (p.withAlpha α hα)
        (by rw [ModelParams.humanPop_dfe]; exact p.dfeS_pos.ne')
        (by rw [ModelParams.vectorPop_dfe]; exact p.dfeU_pos.ne')
    have hvf0 : HasFDerivAt (vectorField (p.withAlpha α hα))
        (genericJacobianCLM (p.withAlpha α hα) p.dfe)
        ((fun t : ℝ ↦ p.dfe + t • bifRightVec p ω₂ ω₃) 0) := by
      simpa only [zero_smul, add_zero] using hvf
    have hcomp := hvf0.comp_hasDerivAt (0 : ℝ) hray
    have hinner := (innerSL ℝ (bifLeftVec p v₂ v₃)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    simp only [Function.comp_def] at hinner
    convert hinner <;> rfl
  exact HasDerivAt.unique hchain hd0

/-- Derivative of $\alpha \mapsto \langle \mathbf{v}, \mathcal{J}_\alpha|_{E_0} \mathbf{w}
\rangle$ at $\alpha = \alpha^*$ equals `exactBifB p ω₂ ω₃ v₂ v₃`. -/
theorem hasDerivAt_exactBifB (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    HasDerivAt (fun α : ℝ ↦
        if h : 0 < α then
          inner ℝ (bifLeftVec p v₂ v₃)
            (genericJacobianCLM (p.withAlpha α h) p.dfe (bifRightVec p ω₂ ω₃))
        else 0)
      (exactBifB p ω₂ ω₃ v₂ v₃) (alphaStar p) := by
  have ha := alphaStar_pos p
  have hev : ∀ᶠ α in 𝓝 (alphaStar p),
      (if h : 0 < α then
        inner ℝ (bifLeftVec p v₂ v₃)
          (genericJacobianCLM (p.withAlpha α h) p.dfe (bifRightVec p ω₂ ω₃))
      else 0) = (α - alphaStar p) * exactBifB p ω₂ ω₃ v₂ v₃ := by
    filter_upwards [Ioi_mem_nhds ha] with α hα
    have hα_pos : 0 < α := hα
    simp only [hα_pos, ↓reduceDIte]
    exact inner_bifLeftVec_genericJacobianCLM_dfe_bifRightVec p hα_pos ω₂ ω₃ v₂ v₃
  have hlin : HasDerivAt (fun α : ℝ ↦ (α - alphaStar p) * exactBifB p ω₂ ω₃ v₂ v₃)
      (exactBifB p ω₂ ω₃ v₂ v₃) (alphaStar p) := by
    simpa using ((hasDerivAt_id (alphaStar p)).sub_const (alphaStar p)).mul_const
      (exactBifB p ω₂ ω₃ v₂ v₃)
  exact hlin.congr_of_eventuallyEq hev

/-- Pairing with $\mathbf{w}$ on the left instead of $\mathbf{v}$, i.e. $\langle \mathbf{w},
\mathcal{J}_\alpha|_{E_0} \mathbf{w} \rangle$, yields `printedBifB p ω₂ ω₃`
(Eqs. (27)–(28), lines 735, 739). -/
theorem inner_bifRightVec_genericJacobianCLM_dfe_bifRightVec (p : ModelParams) {α : ℝ}
    (hα : 0 < α) (ω₂ ω₃ : ℝ) :
    inner ℝ (bifRightVec p ω₂ ω₃)
        (genericJacobianCLM (p.withAlpha α hα) p.dfe (bifRightVec p ω₂ ω₃)) =
      (α - alphaStar p) * printedBifB p ω₂ ω₃ := by
  have hμ := p.μ_pos.ne'
  have hJ : genericJacobian (p.withAlpha α hα) p.dfe = dfeJacobian (p.withAlpha α hα) := by
    simpa only [ModelParams.withAlpha_dfe] using genericJacobian_dfe (p.withAlpha α hα)
  have hvec : genericJacobianCLM (p.withAlpha α hα) p.dfe (bifRightVec p ω₂ ω₃) =
      stateVec (-(α - alphaStar p) * (p.γbar / alphaStar p) * (ω₂ + ω₃))
        ((α - alphaStar p) * (p.γbar / alphaStar p) * ω₂)
        ((α - alphaStar p) * (p.γbar / alphaStar p) * ω₃)
        0 0 0 0 0 0 0 0 0 0 0 := by
    ext i
    rw [genericJacobianCLM_def, matrixToCLM_apply_coord, hJ]
    simpa [Matrix.mulVec, dotProduct] using
      congrFun (dfeJacobian_withAlpha_mulVec_bifRightVec p hα ω₂ ω₃) i
  rw [inner_dengueState, sum_fin_fourteen, hvec]
  simp only [stateVec_0, stateVec_1, stateVec_2, stateVec_3, stateVec_4, stateVec_5, stateVec_6,
    stateVec_7, stateVec_8, stateVec_9, stateVec_10, stateVec_11, stateVec_12, stateVec_13,
    bifRightVec_0, bifRightVec_1, bifRightVec_2, printedBifB_def]
  field_simp [hμ, (alphaStar_pos p).ne']
  ring

/-- Exact criterion for backward-bifurcation sign `0 < exactBifA p 1 1 1 1` on symmetric
eigenvectors $\omega_2 = \omega_3 = v_2 = v_3 = 1$. -/
lemma exactBifA_symm_pos_iff (p : ModelParams) :
    0 < exactBifA p 1 1 1 1 ↔
      p.νbar * p.δbar * (p.β * p.μ + 2 * p.κ * p.γbar) < p.σ * p.β * p.γ * p.ν := by
  have hκ := p.κ_pos; have hμ := p.μ_pos; have hγb := p.γbar_pos
  have hνb := p.νbar_pos; have hδb := p.δbar_pos; have hS := p.dfeS_pos
  have heq : exactBifA p 1 1 1 1 =
      (4 * p.γbar / (p.κ * p.μ * p.νbar * p.δbar * p.dfeS)) *
        (p.σ * p.β * p.γ * p.ν - p.νbar * p.δbar * (p.β * p.μ + 2 * p.κ * p.γbar)) := by
    rw [exactBifA_def, bifA2_def, alphaStar_def]
    field_simp [hκ.ne', hμ.ne', hγb.ne', hνb.ne', hδb.ne', hS.ne']
    ring
  have hpref : 0 < 4 * p.γbar / (p.κ * p.μ * p.νbar * p.δbar * p.dfeS) := by positivity
  rw [heq, mul_pos_iff_of_pos_left hpref, sub_pos]

/-- Generic disproof of Eqs. (25) and (29): whenever `v₂ + v₃ ≠ 0` and
`ω₂, ω₃ ≠ 0`, `printedBifA` disagrees with `exactBifA`. -/
theorem printedBifA_ne_exactBifA (p : ModelParams) {ω₂ ω₃ v₂ v₃ : ℝ}
    (hv : v₂ + v₃ ≠ 0) (hω₂ : ω₂ ≠ 0) (hω₃ : ω₃ ≠ 0) :
    printedBifA p ω₂ ω₃ v₂ v₃ ≠ exactBifA p ω₂ ω₃ v₂ v₃ := by
  intro heq
  have hdiff := exactBifA_sub_printedBifA p ω₂ ω₃ v₂ v₃
  rw [heq, sub_self] at hdiff
  have hpref : (2 * p.γbar * p.β / (p.κ * p.dfeS)) ≠ 0 :=
    (div_pos (mul_pos (mul_pos (by norm_num) p.γbar_pos) p.β_pos)
      (mul_pos p.κ_pos p.dfeS_pos)).ne'
  have hzero : ((2 * p.γbar * p.β / (p.κ * p.dfeS)) * (v₂ + v₃) * ω₂ * ω₃) = 0 := hdiff.symm
  have hprod : (2 * p.γbar * p.β / (p.κ * p.dfeS)) * ((v₂ + v₃) * (ω₂ * ω₃)) = 0 := by
    linarith
  rcases mul_eq_zero.1 hprod with h1 | h2
  · exact hpref h1
  · rcases mul_eq_zero.1 h2 with h3 | h4
    · exact hv h3
    · rcases mul_eq_zero.1 h4 with h5 | h6
      · exact hω₂ h5
      · exact hω₃ h6

/-- **Sign-flip counterexample to Eqs. (25), (26), and (29)**:
for Table 1 parameters `baselineParamsWithMort.withSigma 0.68` (inside the ADE window
$\sigma \in [0.1, 0.8]$), the exact coefficient satisfies `0 < exactBifA p 1 1 1 1` (yielding
backward bifurcation), whereas `printedBifA p 1 1 1 1 < 0` and
`printedAlphaC p 1 1 1 1 < alphaStar p`. -/
theorem printedBifA_sign_counterexample :
    let p := baselineParamsWithMort.withSigma 0.68 (by norm_num)
    0 < exactBifA p 1 1 1 1 ∧
    alphaStar p < exactAlphaC p 1 1 1 1 ∧
    printedBifA p 1 1 1 1 < 0 ∧
    printedAlphaC p 1 1 1 1 < alphaStar p := by
  dsimp only
  let p := baselineParamsWithMort.withSigma 0.68 (by norm_num)
  have hp_eq : p.ΛN = 12.8 ∧ p.μ = 0.00128 ∧ p.κ = 1 ∧ p.σ = 0.68 ∧
      p.γ = 2.0 ∧ p.ν = 0.111 ∧ p.δ = 0.01 ∧ p.β = 6 := by
    rcases baselineParamsWithMort_eq with ⟨hLN, _, hμ, hκ, _, _, hγ, hν, hδ, hβ⟩
    exact ⟨hLN, hμ, hκ, rfl, hγ, hν, hδ, hβ⟩
  rcases hp_eq with ⟨pLN, pμ, pκ, pσ, pγ, pν, pδ, pβ⟩
  have hpos : 0 < exactBifA p 1 1 1 1 := by
    rw [exactBifA_symm_pos_iff, ModelParams.νbar_def, ModelParams.δbar_def, ModelParams.γbar_def,
      pμ, pκ, pσ, pγ, pν, pδ, pβ]
    norm_num
  have hα_lt : alphaStar p < exactAlphaC p 1 1 1 1 :=
    (exactBifA_pos_iff_lt_exactAlphaC p zero_lt_one zero_lt_one zero_lt_one zero_lt_one).1 hpos
  have hpr_neg : printedBifA p 1 1 1 1 < 0 := by
    rw [printedBifA_def, bifA1_def, bifA2_def, alphaStar_def, ModelParams.dfeS_def,
      ModelParams.γbar_def, ModelParams.νbar_def, ModelParams.δbar_def,
      pLN, pμ, pκ, pσ, pγ, pν, pδ, pβ]
    norm_num
  have hpr_lt : printedAlphaC p 1 1 1 1 < alphaStar p := by
    rw [printedAlphaC_def, bifA1_def, bifA2_def, alphaStar_def, ModelParams.dfeS_def,
      ModelParams.γbar_def, ModelParams.νbar_def, ModelParams.δbar_def,
      pLN, pμ, pκ, pσ, pγ, pν, pδ, pβ]
    norm_num
  exact ⟨hpos, hα_lt, hpr_neg, hpr_lt⟩

/-- **Disproof of Eq. (28) / line 739 (`printedBifB`)**: `printedBifB p 1 1` strictly exceeds
`exactBifB p 1 1 1 1` for every `p : ModelParams`. -/
theorem printedBifB_ne_exactBifB (p : ModelParams) :
    exactBifB p 1 1 1 1 < printedBifB p 1 1 := by
  have h1 := p.γbar_pos; have h2 := p.μ_pos; have h3 := alphaStar_pos p
  have hdiff : printedBifB p 1 1 - exactBifB p 1 1 1 1 =
      4 * p.γbar ^ 2 / (alphaStar p * p.μ) := by
    rw [exactBifB_def, printedBifB_def]; ring
  have hpos : 0 < 4 * p.γbar ^ 2 / (alphaStar p * p.μ) := by positivity
  linarith [hdiff, hpos]

/-- Admissible parameter bundle (`α* = 1/5 > A₂ / A₁ = 1/8`) used to witness
`0 < exactBifA` for asymmetric positive nullvector weights (`ω₂ = 10`, `ω₃ = 1`, `v₂ = 1 / 100`,
`v₃ = 1`) above the line-745 threshold $A_2 / A_1$, refuting line 745 for general positive
weights permitted by Eqs. (21)–(22) (note that `exactBifA q 1 1 1 1 < 0`, so this witnesses
the positive sign of `exactBifA` for asymmetric weights rather than backward bifurcation itself). -/
noncomputable def asymmBifCounterexampleParams : ModelParams where
  ΛN := 1
  ΛM := 1
  μ := 1
  κ := 1
  α := 1 / 5
  σ := 3
  γ := 1
  ν := 1
  δ := 0
  β := 10
  ΛN_pos := by norm_num
  ΛM_pos := by norm_num
  μ_pos := by norm_num
  κ_pos := by norm_num
  α_pos := by norm_num
  σ_pos := by norm_num
  γ_pos := by norm_num
  ν_pos := by norm_num
  δ_nonneg := by norm_num
  β_pos := by norm_num

/-- Field values of `asymmBifCounterexampleParams`. -/
lemma asymmBifCounterexampleParams_eq :
    asymmBifCounterexampleParams.ΛN = 1 ∧ asymmBifCounterexampleParams.μ = 1 ∧
      asymmBifCounterexampleParams.κ = 1 ∧ asymmBifCounterexampleParams.σ = 3 ∧
      asymmBifCounterexampleParams.γ = 1 ∧ asymmBifCounterexampleParams.ν = 1 ∧
      asymmBifCounterexampleParams.δ = 0 ∧ asymmBifCounterexampleParams.β = 10 :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- **Disproof of line 745 (`twostrainbg.tex`)**:
1. At `p₁ := baselineParams.withSigma 0.2` (inside Table 1's ADE window),
   $A_2 / A_1 < \alpha^* < \alpha$ and `exactBifA p₁ 1 1 1 1 < 0`,
   disproving the literal claim that `$a < 0$` cannot be satisfied for $\alpha > A_2 / A_1$.
2. Even when `$a < 0$` is read as `$a > 0$` (backward bifurcation) and $\alpha$ as $\alpha^*$,
   at `asymmBifCounterexampleParams` with admissible positive eigenvectors
   `ω₂ = 10`, `ω₃ = 1`, `v₂ = 1 / 100`, `v₃ = 1` (Eqs. (21)–(22)), we have
   `bifA2 q / bifA1 q < alphaStar q` and `printedBifA q 10 1 (1 / 100) 1 < 0`, yet
   `0 < exactBifA q 10 1 (1 / 100) 1`. -/
theorem line745_threshold_counterexample :
    (let p₁ := baselineParams.withSigma 0.2 (by norm_num)
     bifA2 p₁ / bifA1 p₁ < alphaStar p₁ ∧
     alphaStar p₁ < p₁.α ∧
     exactBifA p₁ 1 1 1 1 < 0) ∧
    (let q := asymmBifCounterexampleParams
     bifA2 q / bifA1 q < alphaStar q ∧
     printedBifA q 10 1 (1 / 100) 1 < 0 ∧
     0 < exactBifA q 10 1 (1 / 100) 1) := by
  let p₁ := baselineParams.withSigma 0.2 (by norm_num)
  have hp1_eq : p₁.ΛN = 12.8 ∧ p₁.μ = 0.00128 ∧ p₁.κ = 1 ∧ p₁.α = 0.39 ∧
      p₁.σ = 0.2 ∧ p₁.γ = 2.0 ∧ p₁.ν = 0.111 ∧ p₁.δ = 0 ∧ p₁.β = 6 := by
    rcases baselineParams_eq with ⟨hLN, _, hμ, hκ, hα, _, hγ, hν, hδ, hβ⟩
    exact ⟨hLN, hμ, hκ, hα, rfl, hγ, hν, hδ, hβ⟩
  rcases hp1_eq with ⟨hLN, hμ, hκ, hα, hσ, hγ, hν, hδ, hβ⟩
  rcases asymmBifCounterexampleParams_eq with ⟨qLN, qμ, qκ, qσ, qγ, qν, qδ, qβ⟩
  refine ⟨?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [bifA2_def, bifA1_def, alphaStar_def, ModelParams.dfeS_def, ModelParams.γbar_def,
        ModelParams.νbar_def, ModelParams.δbar_def, hLN, hμ, hκ, hσ, hγ, hν, hδ, hβ]
      norm_num
    · rw [alphaStar_def, ModelParams.γbar_def, hκ, hγ, hμ, hβ, hα]
      norm_num
    · rw [exactBifA_def, bifA2_def, alphaStar_def, ModelParams.dfeS_def, ModelParams.γbar_def,
        ModelParams.νbar_def, ModelParams.δbar_def, hLN, hμ, hκ, hσ, hγ, hν, hδ, hβ]
      norm_num
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [bifA2_def, bifA1_def, alphaStar_def, ModelParams.dfeS_def, ModelParams.γbar_def,
        ModelParams.νbar_def, ModelParams.δbar_def, qLN, qμ, qκ, qσ, qγ, qν, qδ, qβ]
      norm_num
    · rw [printedBifA_def, bifA1_def, bifA2_def, alphaStar_def, ModelParams.dfeS_def,
        ModelParams.γbar_def, ModelParams.νbar_def, ModelParams.δbar_def,
        qLN, qμ, qκ, qσ, qγ, qν, qδ, qβ]
      norm_num
    · rw [exactBifA_def, bifA2_def, alphaStar_def, ModelParams.dfeS_def, ModelParams.γbar_def,
        ModelParams.νbar_def, ModelParams.δbar_def, qLN, qμ, qκ, qσ, qγ, qν, qδ, qβ]
      norm_num

end Papers.arxiv_2601_07403

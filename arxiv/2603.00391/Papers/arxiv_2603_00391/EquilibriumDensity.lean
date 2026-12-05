module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shulin Lyu, Yuanfei Lyu, "Hankel
   Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé
   III' Equation", arXiv:2603.00391 (v1), https://arxiv.org/abs/2603.00391. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2603_00391.AppendixIntegrals

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coulomb Fluid Equilibrium Density, Endpoints, and Double-Scaled Algebraic Equations

Formalization of the Coulomb fluid equilibrium density analysis for the two-time singularly
perturbed Laguerre weight $w(x; t_1, t_2) = x^\alpha \exp(-x - t_1 / x - t_2 / x^2)$:

1. Strict convexity of the external potential $v(x) = -\alpha \ln x + x + t_1 / x + t_2 / x^2$
   on $(0, \infty)$ for $\alpha > 0$, $t_1 \ge 0$, $t_2 \ge 0$, and the exact algebraic difference
   quotient decomposition of $(v'(y) - v'(x)) / (y - x)$.
2. Closed-form equilibrium density $\sigma(x)$, positivity, continuity, integrability, exact
   endpoint equations for $0 < a < b$, automatic normalization $\int_a^b \sigma(x)\,dx = n$,
   and the exact Lagrange multiplier formula $A$ via Fubini and the Appendix integrals.
3. Elimination of $Y = (a + b) / 2$ yielding the degree-9 algebraic equation for
   $X = \sqrt{ab}$, its exact double-scaled asymptotic expansion, and the limiting degree-5
   equation as $n \to \infty$ with $t_1 = s_1 / (2n)$ and $t_2 = s_2 / (4n^2)$.
4. Degenerations at $t_2 = 0$, $s_2 = 0$, and $t_1 = t_2 = 0$ (classical Laguerre equilibrium
   and Marchenko–Pastur density limit), together with an explicit rational intended-domain witness.

## Main declarations

* `Papers.arxiv_2603_00391.coulombPotential`,
  `Papers.arxiv_2603_00391.coulombPotentialDeriv`,
  `Papers.arxiv_2603_00391.coulombPotentialDeriv₂`,
  `Papers.arxiv_2603_00391.coulombDiffQuot`,
  `Papers.arxiv_2603_00391.equilibriumDensity`,
  `Papers.arxiv_2603_00391.eqXPoly`,
  `Papers.arxiv_2603_00391.eqX5Poly`
* `Papers.arxiv_2603_00391.hasDerivAt_coulombPotential`,
  `Papers.arxiv_2603_00391.hasDerivAt_coulombPotentialDeriv`,
  `Papers.arxiv_2603_00391.coulombPotentialDeriv₂_pos`,
  `Papers.arxiv_2603_00391.strictConvexOn_coulombPotential`,
  `Papers.arxiv_2603_00391.coulombPotentialDeriv_sub_div_eq`
* `Papers.arxiv_2603_00391.equilibriumDensity_eq_diffQuot_integral`,
  `Papers.arxiv_2603_00391.equilibriumDensity_eq_closedForm`,
  `Papers.arxiv_2603_00391.equilibriumDensity_formula`,
  `Papers.arxiv_2603_00391.equilibriumDensity_pos`,
  `Papers.arxiv_2603_00391.continuousOn_equilibriumDensity`,
  `Papers.arxiv_2603_00391.integrableOn_equilibriumDensity`
* `Papers.arxiv_2603_00391.integral_coulombPotentialDeriv_div_sqrt`,
  `Papers.arxiv_2603_00391.endpointEq1_iff`,
  `Papers.arxiv_2603_00391.integral_x_mul_coulombPotentialDeriv_div_sqrt`,
  `Papers.arxiv_2603_00391.endpointEq2_iff`,
  `Papers.arxiv_2603_00391.integral_equilibriumDensity_eq`,
  `Papers.arxiv_2603_00391.lagrangeMultiplier_eq`
* `Papers.arxiv_2603_00391.two_mul_t2_lt_geomMean_cube`,
  `Papers.arxiv_2603_00391.geomMean_degree_nine_eq`,
  `Papers.arxiv_2603_00391.eqX_doubleScaled_expansion`,
  `Papers.arxiv_2603_00391.geomMean_doubleScaling_degree_five_eq`
* `Papers.arxiv_2603_00391.equilibriumDensity_t2_zero`,
  `Papers.arxiv_2603_00391.lagrangeMultiplier_t2_zero`,
  `Papers.arxiv_2603_00391.eqX_t2_zero`,
  `Papers.arxiv_2603_00391.eqX5_s2_zero`,
  `Papers.arxiv_2603_00391.laguerre_equilibrium_reduction`,
  `Papers.arxiv_2603_00391.tendsto_marchenkoPastur`,
  `Papers.arxiv_2603_00391.equilibrium_endpoints_witness`

## Source correspondence

Corresponds to `pLUEdoubletime.tex` (`arXiv:2603.00391v1`),
Section 4.2 ("The equilibrium density", lines 893–1038):
* Potential and convexity (`\label{pf}`, lines 903–907): `coulombPotential`,
  `strictConvexOn_coulombPotential`, `coulombPotentialDeriv_sub_div_eq`.
* Equilibrium density and Proposition 4.4 (`\label{LA}`,
  lines 919–971): `equilibriumDensity_formula`, `endpointEq1_iff`, `endpointEq2_iff`,
  `integral_equilibriumDensity_eq`, `lagrangeMultiplier_eq`.
* Lemma 4.5 (`\label{eqX}`, lines 975–1003): `geomMean_degree_nine_eq`,
  `eqX_doubleScaled_expansion`, `geomMean_doubleScaling_degree_five_eq`.
* Remarks 7–8 (lines 1005–1038): `equilibriumDensity_t2_zero`, `lagrangeMultiplier_t2_zero`,
  `eqX_t2_zero`, `eqX5_s2_zero`, `laguerre_equilibrium_reduction`, `tendsto_marchenkoPastur`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00391

open Filter MeasureTheory Set Topology

/-! ### Two-time Coulomb potential, derivatives, and strict convexity -/

/-- External Coulomb potential $v(x) = -\alpha \ln x + x + t_1 / x + t_2 / x^2$ associated with
the two-time singularly perturbed Laguerre weight. -/
noncomputable def coulombPotential (α t₁ t₂ x : ℝ) : ℝ :=
  -α * Real.log x + x + t₁ / x + t₂ / x ^ 2

/-- Unfolding formula for `coulombPotential`. -/
lemma coulombPotential_def (α t₁ t₂ x : ℝ) :
    coulombPotential α t₁ t₂ x = -α * Real.log x + x + t₁ / x + t₂ / x ^ 2 := rfl

/-- First derivative $v'(x) = -\alpha / x + 1 - t_1 / x^2 - 2 t_2 / x^3$ of `coulombPotential`. -/
noncomputable def coulombPotentialDeriv (α t₁ t₂ x : ℝ) : ℝ :=
  -α / x + 1 - t₁ / x ^ 2 - 2 * t₂ / x ^ 3

/-- Unfolding formula for `coulombPotentialDeriv`. -/
lemma coulombPotentialDeriv_def (α t₁ t₂ x : ℝ) :
    coulombPotentialDeriv α t₁ t₂ x = -α / x + 1 - t₁ / x ^ 2 - 2 * t₂ / x ^ 3 := rfl

/-- Second derivative $v''(x) = \alpha / x^2 + 2 t_1 / x^3 + 6 t_2 / x^4$ of `coulombPotential`. -/
noncomputable def coulombPotentialDeriv₂ (α t₁ t₂ x : ℝ) : ℝ :=
  α / x ^ 2 + 2 * t₁ / x ^ 3 + 6 * t₂ / x ^ 4

/-- Unfolding formula for `coulombPotentialDeriv₂`. -/
lemma coulombPotentialDeriv₂_def (α t₁ t₂ x : ℝ) :
    coulombPotentialDeriv₂ α t₁ t₂ x = α / x ^ 2 + 2 * t₁ / x ^ 3 + 6 * t₂ / x ^ 4 := rfl

/-- Exact first derivative of `coulombPotential α t₁ t₂` at every nonzero `x`. -/
theorem hasDerivAt_coulombPotential {α t₁ t₂ x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (coulombPotential α t₁ t₂) (coulombPotentialDeriv α t₁ t₂ x) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -α * Real.log u) (-α * x⁻¹) x :=
    (Real.hasDerivAt_log hx).const_mul (-α)
  have h2 : HasDerivAt (fun u : ℝ ↦ t₁ / u) (-t₁ / x ^ 2) x := by
    have hd := (hasDerivAt_const x t₁).fun_div (hasDerivAt_id' x) hx
    convert hd using 1; field_simp [hx]; ring
  have h3 : HasDerivAt (fun u : ℝ ↦ t₂ / u ^ 2) (-2 * t₂ / x ^ 3) x := by
    have hd := (hasDerivAt_const x t₂).fun_div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
    convert hd using 1; field_simp [hx]; ring
  have htot := ((h1.fun_add (hasDerivAt_id' x)).fun_add h2).fun_add h3
  have hfun : coulombPotential α t₁ t₂ = fun u : ℝ ↦ -α * Real.log u + u + t₁ / u + t₂ / u ^ 2 :=
    rfl
  rw [hfun]
  convert htot using 1
  rw [coulombPotentialDeriv_def]; field_simp [hx]; ring

/-- Exact second derivative of `coulombPotential α t₁ t₂` at every nonzero `x`. -/
theorem hasDerivAt_coulombPotentialDeriv {α t₁ t₂ x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (coulombPotentialDeriv α t₁ t₂) (coulombPotentialDeriv₂ α t₁ t₂ x) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -α / u) (α / x ^ 2) x := by
    have hd := (hasDerivAt_const x (-α)).fun_div (hasDerivAt_id' x) hx
    convert hd using 1; field_simp [hx]; ring
  have h2 : HasDerivAt (fun u : ℝ ↦ t₁ / u ^ 2) (-2 * t₁ / x ^ 3) x := by
    have hd := (hasDerivAt_const x t₁).fun_div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
    convert hd using 1; field_simp [hx]; ring
  have h3 : HasDerivAt (fun u : ℝ ↦ 2 * t₂ / u ^ 3) (-6 * t₂ / x ^ 4) x := by
    have hd := (hasDerivAt_const x (2 * t₂)).fun_div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx)
    convert hd using 1; field_simp [hx]; ring
  have htot := ((h1.add_const 1).fun_sub h2).fun_sub h3
  have hfun : coulombPotentialDeriv α t₁ t₂ =
      fun u : ℝ ↦ -α / u + 1 - t₁ / u ^ 2 - 2 * t₂ / u ^ 3 := rfl
  rw [hfun]
  convert htot using 1
  rw [coulombPotentialDeriv₂_def]; field_simp [hx]; ring

/-- Positivity of the second derivative $v''(x)$ on $(0, \infty)$ for $\alpha > 0$,
$t_1 \ge 0$, $t_2 \ge 0$. -/
theorem coulombPotentialDeriv₂_pos {α t₁ t₂ x : ℝ} (hα : 0 < α) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hx : 0 < x) : 0 < coulombPotentialDeriv₂ α t₁ t₂ x := by
  rw [coulombPotentialDeriv₂_def]
  have h1 : 0 < α / x ^ 2 := by positivity
  have h2 : 0 ≤ 2 * t₁ / x ^ 3 := by positivity
  have h3 : 0 ≤ 6 * t₂ / x ^ 4 := by positivity
  linarith

/-- Strict convexity of `coulombPotential α t₁ t₂` on $(0, \infty)$ for $\alpha > 0$,
$t_1 \ge 0$, $t_2 \ge 0$. -/
theorem strictConvexOn_coulombPotential {α t₁ t₂ : ℝ} (hα : 0 < α) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (coulombPotential α t₁ t₂) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi (0 : ℝ))
    (fun x hx ↦
      (hasDerivAt_coulombPotential (Set.mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have heq : deriv (coulombPotential α t₁ t₂) =ᶠ[𝓝 x] coulombPotentialDeriv α t₁ t₂ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
    exact (hasDerivAt_coulombPotential (Set.mem_Ioi.mp hu).ne').deriv
  have hd2 : HasDerivAt (deriv (coulombPotential α t₁ t₂)) (coulombPotentialDeriv₂ α t₁ t₂ x) x :=
    (hasDerivAt_coulombPotentialDeriv hx0.ne').congr_of_eventuallyEq heq
  change 0 < deriv (deriv (coulombPotential α t₁ t₂)) x
  rw [hd2.deriv]
  exact coulombPotentialDeriv₂_pos hα ht₁ ht₂ hx0

/-- Desingularized algebraic difference quotient kernel matching $(v'(y) - v'(x)) / (y - x)$
for all nonzero $x \neq y$. -/
noncomputable def coulombDiffQuot (α t₁ t₂ x y : ℝ) : ℝ :=
  (α / x + t₁ / x ^ 2 + 2 * t₂ / x ^ 3) / y +
    (t₁ / x + 2 * t₂ / x ^ 2) / y ^ 2 + (2 * t₂ / x) / y ^ 3

/-- Unfolding formula for `coulombDiffQuot`. -/
lemma coulombDiffQuot_def (α t₁ t₂ x y : ℝ) :
    coulombDiffQuot α t₁ t₂ x y =
      (α / x + t₁ / x ^ 2 + 2 * t₂ / x ^ 3) / y +
        (t₁ / x + 2 * t₂ / x ^ 2) / y ^ 2 + (2 * t₂ / x) / y ^ 3 := rfl

/-- Exact difference-quotient decomposition of $(v'(y) - v'(x)) / (y - x)$ for $x, y \neq 0$
with $y \neq x$. -/
theorem coulombPotentialDeriv_sub_div_eq {α t₁ t₂ x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hyx : y ≠ x) :
    (coulombPotentialDeriv α t₁ t₂ y - coulombPotentialDeriv α t₁ t₂ x) / (y - x) =
      coulombDiffQuot α t₁ t₂ x y := by
  rw [coulombPotentialDeriv_def, coulombPotentialDeriv_def, coulombDiffQuot_def]
  field_simp [hx, hy, sub_ne_zero.mpr hyx]
  ring

/-! ### Equilibrium density, endpoint equations, and Lagrange multiplier -/

/-- Coulomb fluid equilibrium density $\sigma(x)$ on $(a, b)$ defined via the singular integral
representation with desingularized kernel `coulombDiffQuot`. -/
noncomputable def equilibriumDensity (α t₁ t₂ a b x : ℝ) : ℝ :=
  Real.sqrt ((b - x) * (x - a)) / (2 * Real.pi ^ 2) *
    ∫ y in a..b, coulombDiffQuot α t₁ t₂ x y / Real.sqrt ((b - y) * (y - a))

/-- Unfolding formula for `equilibriumDensity`. -/
lemma equilibriumDensity_def (α t₁ t₂ a b x : ℝ) :
    equilibriumDensity α t₁ t₂ a b x =
      Real.sqrt ((b - x) * (x - a)) / (2 * Real.pi ^ 2) *
        ∫ y in a..b, coulombDiffQuot α t₁ t₂ x y / Real.sqrt ((b - y) * (y - a)) := rfl

/-- Equivalence between `equilibriumDensity` and the raw difference-quotient integral
$\frac{\sqrt{(b - x)(x - a)}}{2\pi^2} \int_a^b \frac{v'(y) - v'(x)}{y - x}
\frac{dy}{\sqrt{(b - y)(y - a)}}$ for $0 < a < b$ and $x \in (a, b)$. -/
theorem equilibriumDensity_eq_diffQuot_integral {α t₁ t₂ a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Set.Ioo a b) :
    equilibriumDensity α t₁ t₂ a b x =
      Real.sqrt ((b - x) * (x - a)) / (2 * Real.pi ^ 2) *
        ∫ y in a..b,
          ((coulombPotentialDeriv α t₁ t₂ y - coulombPotentialDeriv α t₁ t₂ x) / (y - x)) /
            Real.sqrt ((b - y) * (y - a)) := by
  rw [equilibriumDensity_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := by
    rw [ae_iff]; simp
  filter_upwards [hne] with y hyx hy
  rw [Set.uIoc_of_le hab.le] at hy
  have hy0 : 0 < y := ha.trans hy.1
  have hx0 : 0 < x := ha.trans hx.1
  rw [coulombPotentialDeriv_sub_div_eq hx0.ne' hy0.ne' hyx]

private lemma intervalIntegrable_const_div_pow_sqrt {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (c : ℝ) (k : ℕ) :
    IntervalIntegrable (fun y ↦ (c / y ^ k) / Real.sqrt ((b - y) * (y - a))) volume a b := by
  refine intervalIntegrable_div_sqrt_of_continuousOn hab ?_
  exact continuousOn_const.div (continuousOn_id.pow k) fun y hy ↦
    pow_ne_zero k (ha.trans_le hy.1).ne'

private lemma integral_const_div_pow_sqrt {a b : ℝ} (c : ℝ) (k : ℕ) :
    ∫ y in a..b, (c / y ^ k) / Real.sqrt ((b - y) * (y - a)) =
      c * ∫ y in a..b, 1 / (y ^ k * Real.sqrt ((b - y) * (y - a))) := by
  have hrew : (fun y ↦ (c / y ^ k) / Real.sqrt ((b - y) * (y - a))) =
      fun y ↦ c * (1 / (y ^ k * Real.sqrt ((b - y) * (y - a)))) := by
    ext y; rw [div_div, mul_one_div]
  rw [hrew, intervalIntegral.integral_const_mul]

/-- Closed-form expression for `equilibriumDensity` valid for all nonzero $x$ and $0 < a < b$. -/
theorem equilibriumDensity_eq_closedForm {α t₁ t₂ a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ≠ 0) :
    equilibriumDensity α t₁ t₂ a b x =
      Real.sqrt ((b - x) * (x - a)) / (2 * Real.pi * Real.sqrt (a * b)) *
        ((1 / x) * (α + (a + b) / (2 * a * b) * t₁ +
          (3 * (a + b) ^ 2 - 4 * a * b) / (4 * (a * b) ^ 2) * t₂) +
        (1 / x ^ 2) * (t₁ + (a + b) / (a * b) * t₂) + 2 * t₂ / x ^ 3) := by
  have hb : 0 < b := ha.trans hab
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt hab_pos.le
  have hs_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab_pos
  set c₁ : ℝ := α / x + t₁ / x ^ 2 + 2 * t₂ / x ^ 3
  set c₂ : ℝ := t₁ / x + 2 * t₂ / x ^ 2
  set c₃ : ℝ := 2 * t₂ / x
  have hsplit : ∫ y in a..b, coulombDiffQuot α t₁ t₂ x y / Real.sqrt ((b - y) * (y - a)) =
      c₁ * (Real.pi / Real.sqrt (a * b)) +
        c₂ * ((a + b) / (2 * Real.sqrt (a * b) ^ 3) * Real.pi) +
        c₃ * ((3 * (a + b) ^ 2 - 4 * a * b) / (8 * Real.sqrt (a * b) ^ 5) * Real.pi) := by
    have hfun : (fun y ↦ coulombDiffQuot α t₁ t₂ x y / Real.sqrt ((b - y) * (y - a))) =
        fun y ↦ ((c₁ / y ^ 1) / Real.sqrt ((b - y) * (y - a)) +
          (c₂ / y ^ 2) / Real.sqrt ((b - y) * (y - a))) +
          (c₃ / y ^ 3) / Real.sqrt ((b - y) * (y - a)) := by
      ext y; rw [coulombDiffQuot_def, pow_one]; ring
    rw [hfun, intervalIntegral.integral_add
      ((intervalIntegrable_const_div_pow_sqrt ha hab c₁ 1).add
        (intervalIntegrable_const_div_pow_sqrt ha hab c₂ 2))
      (intervalIntegrable_const_div_pow_sqrt ha hab c₃ 3),
      intervalIntegral.integral_add
        (intervalIntegrable_const_div_pow_sqrt ha hab c₁ 1)
        (intervalIntegrable_const_div_pow_sqrt ha hab c₂ 2),
      integral_const_div_pow_sqrt c₁ 1, integral_const_div_pow_sqrt c₂ 2,
      integral_const_div_pow_sqrt c₃ 3]
    simp only [pow_one]
    rw [integral_inv_div_sqrt ha hab, integral_inv_sq_div_sqrt_eq_sqrt_pow ha hab,
      integral_inv_cube_div_sqrt_eq_sqrt_pow ha hab]
  rw [equilibriumDensity_def, hsplit]
  set X : ℝ := Real.sqrt (a * b)
  dsimp only [c₁, c₂, c₃]
  rw [show 2 * a * b = 2 * X ^ 2 by nlinarith [hsq],
    show 4 * (a * b) ^ 2 = 4 * X ^ 4 by nlinarith [hsq],
    show 4 * a * b = 4 * X ^ 2 by nlinarith [hsq],
    show a * b = X ^ 2 by exact hsq.symm]
  field_simp [Real.pi_pos.ne', hs_pos.ne', hx]
  ring

/-- Closed-form ratio identity for `equilibriumDensity` on $(a, b)$ for $0 < a < b$:
$\frac{2\pi\sqrt{ab}\,\sigma(x)}{\sqrt{(b - x)(x - a)}}
  = \frac{1}{x}\left(\alpha + \frac{a + b}{2ab} t_1 + \frac{3(a + b)^2 - 4ab}{4(ab)^2} t_2\right)
    + \frac{1}{x^2}\left(t_1 + \frac{a + b}{ab} t_2\right) + \frac{2t_2}{x^3}$. -/
theorem equilibriumDensity_formula {α t₁ t₂ a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Set.Ioo a b) :
    2 * Real.pi * Real.sqrt (a * b) * equilibriumDensity α t₁ t₂ a b x /
        Real.sqrt ((b - x) * (x - a)) =
      (1 / x) * (α + (a + b) / (2 * a * b) * t₁ +
          (3 * (a + b) ^ 2 - 4 * a * b) / (4 * (a * b) ^ 2) * t₂) +
        (1 / x ^ 2) * (t₁ + (a + b) / (a * b) * t₂) + 2 * t₂ / x ^ 3 := by
  have hx0 : 0 < x := ha.trans hx.1
  have hsqx : 0 < Real.sqrt ((b - x) * (x - a)) :=
    Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1))
  have hsab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha (ha.trans hab))
  rw [equilibriumDensity_eq_closedForm ha hab hx0.ne']
  field_simp [Real.pi_pos.ne', hsab.ne', hsqx.ne']

/-- Strict positivity of `equilibriumDensity` on $(a, b)$ when $0 < a < b$, $\alpha > 0$,
$t_1 \ge 0$, $t_2 \ge 0$. -/
theorem equilibriumDensity_pos {α t₁ t₂ a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hα : 0 < α) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hx : x ∈ Set.Ioo a b) :
    0 < equilibriumDensity α t₁ t₂ a b x := by
  have hb : 0 < b := ha.trans hab
  have hx0 : 0 < x := ha.trans hx.1
  have hsqx : 0 < Real.sqrt ((b - x) * (x - a)) :=
    Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1))
  have hsab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hdisc : 0 < 3 * (a + b) ^ 2 - 4 * a * b := by nlinarith
  rw [equilibriumDensity_eq_closedForm ha hab hx0.ne']
  refine mul_pos (div_pos hsqx (by positivity)) ?_
  have h1 : 0 < (1 / x) * (α + (a + b) / (2 * a * b) * t₁ +
      (3 * (a + b) ^ 2 - 4 * a * b) / (4 * (a * b) ^ 2) * t₂) := by
    refine mul_pos (by positivity) ?_
    have ha1 : 0 ≤ (a + b) / (2 * a * b) * t₁ := by positivity
    have ha2 : 0 ≤ (3 * (a + b) ^ 2 - 4 * a * b) / (4 * (a * b) ^ 2) * t₂ := by positivity
    linarith
  have h2 : 0 ≤ (1 / x ^ 2) * (t₁ + (a + b) / (a * b) * t₂) := by positivity
  have h3 : 0 ≤ 2 * t₂ / x ^ 3 := by positivity
  linarith

/-- Continuity of `equilibriumDensity` on the closed support $[a, b]$ for $0 < a < b$. -/
theorem continuousOn_equilibriumDensity {α t₁ t₂ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ContinuousOn (equilibriumDensity α t₁ t₂ a b) (Set.Icc a b) := by
  have hcont : ContinuousOn
      (fun x ↦ Real.sqrt ((b - x) * (x - a)) / (2 * Real.pi * Real.sqrt (a * b)) *
        ((1 / x) * (α + (a + b) / (2 * a * b) * t₁ +
          (3 * (a + b) ^ 2 - 4 * a * b) / (4 * (a * b) ^ 2) * t₂) +
        (1 / x ^ 2) * (t₁ + (a + b) / (a * b) * t₂) + 2 * t₂ / x ^ 3))
      (Set.Icc a b) := by
    have hne : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun x hx ↦ (ha.trans_le hx.1).ne'
    have hsq : ContinuousOn (fun x ↦ Real.sqrt ((b - x) * (x - a)) /
        (2 * Real.pi * Real.sqrt (a * b))) (Set.Icc a b) := by fun_prop
    have h1 : ContinuousOn (fun x ↦ (1 / x) * (α + (a + b) / (2 * a * b) * t₁ +
        (3 * (a + b) ^ 2 - 4 * a * b) / (4 * (a * b) ^ 2) * t₂)) (Set.Icc a b) :=
      (continuousOn_const.div continuousOn_id hne).mul continuousOn_const
    have h2 : ContinuousOn (fun x ↦ (1 / x ^ 2) * (t₁ + (a + b) / (a * b) * t₂)) (Set.Icc a b) :=
      (continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ pow_ne_zero 2 (hne x hx)).mul
        continuousOn_const
    have h3 : ContinuousOn (fun x ↦ 2 * t₂ / x ^ 3) (Set.Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 3) fun x hx ↦ pow_ne_zero 3 (hne x hx)
    exact hsq.mul ((h1.add h2).add h3)
  exact hcont.congr fun x hx ↦ equilibriumDensity_eq_closedForm ha hab (ha.trans_le hx.1).ne'

/-- Integrability of `equilibriumDensity` on $(a, b)$ for $0 < a < b$. -/
theorem integrableOn_equilibriumDensity {α t₁ t₂ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (equilibriumDensity α t₁ t₂ a b) (Set.Ioo a b) :=
  (continuousOn_equilibriumDensity ha hab).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

/-- Exact arcsine-weighted integral of $v'(x)$ on $[a, b]$ for $0 < a < b$. -/
theorem integral_coulombPotentialDeriv_div_sqrt {α t₁ t₂ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, coulombPotentialDeriv α t₁ t₂ x / Real.sqrt ((b - x) * (x - a)) =
      Real.pi * (1 - α / Real.sqrt (a * b) - (a + b) * t₁ / (2 * (a * b) ^ ((3 : ℝ) / 2)) -
        (3 * ((a + b) / 2) ^ 2 - a * b) / (a * b) ^ ((5 : ℝ) / 2) * t₂) := by
  have hfun : (fun x ↦ coulombPotentialDeriv α t₁ t₂ x / Real.sqrt ((b - x) * (x - a))) =
      fun x ↦ ((((-α) / x ^ 1) / Real.sqrt ((b - x) * (x - a)) +
        1 / Real.sqrt ((b - x) * (x - a))) -
        (t₁ / x ^ 2) / Real.sqrt ((b - x) * (x - a))) -
        ((2 * t₂) / x ^ 3) / Real.sqrt ((b - x) * (x - a)) := by
    ext x; rw [coulombPotentialDeriv_def, pow_one]; ring
  have hi0 : IntervalIntegrable (fun x ↦ 1 / Real.sqrt ((b - x) * (x - a))) volume a b :=
    intervalIntegrable_div_sqrt_of_continuousOn hab continuousOn_const
  have hi1 := intervalIntegrable_const_div_pow_sqrt ha hab (-α) 1
  have hi2 := intervalIntegrable_const_div_pow_sqrt ha hab t₁ 2
  have hi3 := intervalIntegrable_const_div_pow_sqrt ha hab (2 * t₂) 3
  rw [hfun, intervalIntegral.integral_sub ((hi1.add hi0).sub hi2) hi3,
    intervalIntegral.integral_sub (hi1.add hi0) hi2, intervalIntegral.integral_add hi1 hi0,
    integral_const_div_pow_sqrt (-α) 1, integral_const_div_pow_sqrt t₁ 2,
    integral_const_div_pow_sqrt (2 * t₂) 3]
  simp only [pow_one]
  rw [integral_one_div_sqrt hab, integral_inv_div_sqrt ha hab, integral_inv_sq_div_sqrt ha hab,
    integral_inv_cube_div_sqrt ha hab]
  ring

/-- Equivalence between the first supplementary condition
$\int_a^b \frac{v'(x)\,dx}{\sqrt{(b-x)(x-a)}} = 0$ and the first algebraic endpoint equation for
$0 < a < b$. -/
theorem endpointEq1_iff {α t₁ t₂ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in a..b, coulombPotentialDeriv α t₁ t₂ x / Real.sqrt ((b - x) * (x - a)) = 0) ↔
      α / Real.sqrt (a * b) + (a + b) * t₁ / (2 * (a * b) ^ ((3 : ℝ) / 2)) +
        (3 * ((a + b) / 2) ^ 2 - a * b) / (a * b) ^ ((5 : ℝ) / 2) * t₂ = 1 := by
  rw [integral_coulombPotentialDeriv_div_sqrt ha hab,
    mul_eq_zero_iff_left Real.pi_pos.ne']
  constructor <;> intro h <;> linarith

/-- Exact arcsine-weighted integral of $x\,v'(x)$ on $[a, b]$ for $0 < a < b$. -/
theorem integral_x_mul_coulombPotentialDeriv_div_sqrt {α t₁ t₂ a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, x * coulombPotentialDeriv α t₁ t₂ x / Real.sqrt ((b - x) * (x - a)) =
      Real.pi * ((a + b) / 2 - α - t₁ / Real.sqrt (a * b) -
        (a + b) * t₂ / (a * b) ^ ((3 : ℝ) / 2)) := by
  have hcongr : ∫ x in a..b, x * coulombPotentialDeriv α t₁ t₂ x / Real.sqrt ((b - x) * (x - a)) =
      ∫ x in a..b,
        ((((-α) / Real.sqrt ((b - x) * (x - a)) + x / Real.sqrt ((b - x) * (x - a))) -
          (t₁ / x ^ 1) / Real.sqrt ((b - x) * (x - a))) -
          ((2 * t₂) / x ^ 2) / Real.sqrt ((b - x) * (x - a))) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hx
    have hx0 : x ≠ 0 := (ha.trans_le hx.1).ne'
    rw [coulombPotentialDeriv_def, pow_one]
    have hmul : x * (-α / x + 1 - t₁ / x ^ 2 - 2 * t₂ / x ^ 3) =
        -α + x - t₁ / x - 2 * t₂ / x ^ 2 := by field_simp [hx0]
    rw [hmul]; ring
  have hi0 : IntervalIntegrable (fun x ↦ (-α) / Real.sqrt ((b - x) * (x - a))) volume a b :=
    intervalIntegrable_div_sqrt_of_continuousOn hab continuousOn_const
  have hiid : IntervalIntegrable (fun x ↦ x / Real.sqrt ((b - x) * (x - a))) volume a b :=
    intervalIntegrable_div_sqrt_of_continuousOn hab continuousOn_id
  have hi1 := intervalIntegrable_const_div_pow_sqrt ha hab t₁ 1
  have hi2 := intervalIntegrable_const_div_pow_sqrt ha hab (2 * t₂) 2
  rw [hcongr, intervalIntegral.integral_sub ((hi0.add hiid).sub hi1) hi2,
    intervalIntegral.integral_sub (hi0.add hiid) hi1, intervalIntegral.integral_add hi0 hiid,
    show ∫ x in a..b, (-α) / Real.sqrt ((b - x) * (x - a)) =
      (-α) * ∫ x in a..b, 1 / Real.sqrt ((b - x) * (x - a)) by
        simp_rw [show ∀ x : ℝ, (-α) / Real.sqrt ((b - x) * (x - a)) =
          (-α) * (1 / Real.sqrt ((b - x) * (x - a))) by intro; ring]
        exact intervalIntegral.integral_const_mul _ _,
    integral_const_div_pow_sqrt t₁ 1, integral_const_div_pow_sqrt (2 * t₂) 2]
  simp only [pow_one]
  rw [integral_one_div_sqrt hab, integral_id_div_sqrt hab, integral_inv_div_sqrt ha hab,
    integral_inv_sq_div_sqrt ha hab]
  ring

/-- Equivalence between the normalization condition
$\int_a^b \frac{x\,v'(x)\,dx}{\sqrt{(b-x)(x-a)}} = 2\pi n$ and the second algebraic endpoint
equation for $0 < a < b$. -/
theorem endpointEq2_iff {α t₁ t₂ n a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in a..b, x * coulombPotentialDeriv α t₁ t₂ x / Real.sqrt ((b - x) * (x - a)) =
        2 * Real.pi * n) ↔
      (a + b) / 2 - t₁ / Real.sqrt (a * b) - (a + b) * t₂ / (a * b) ^ ((3 : ℝ) / 2) =
        2 * n + α := by
  rw [integral_x_mul_coulombPotentialDeriv_div_sqrt ha hab,
    show 2 * Real.pi * n = Real.pi * (2 * n) by ring,
    mul_right_inj' Real.pi_pos.ne']
  constructor <;> intro h <;> linarith

private lemma rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = Real.sqrt x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_five_halves_eq_sqrt_pow_five {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = Real.sqrt x ^ 5 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Automatic total-mass consistency: whenever $0 < a < b$ satisfy both algebraic endpoint
equations, the equilibrium density integrates to $n$ over $[a, b]$. -/
theorem integral_equilibriumDensity_eq {α t₁ t₂ n a b : ℝ} (ha : 0 < a) (hab : a < b)
    (heq1 : α / Real.sqrt (a * b) + (a + b) * t₁ / (2 * (a * b) ^ ((3 : ℝ) / 2)) +
      (3 * ((a + b) / 2) ^ 2 - a * b) / (a * b) ^ ((5 : ℝ) / 2) * t₂ = 1)
    (heq2 : (a + b) / 2 - t₁ / Real.sqrt (a * b) -
      (a + b) * t₂ / (a * b) ^ ((3 : ℝ) / 2) = 2 * n + α) :
    ∫ x in a..b, equilibriumDensity α t₁ t₂ a b x = n := by
  have hb : 0 < b := ha.trans hab
  have hab_pos : 0 < a * b := mul_pos ha hb
  set X : ℝ := Real.sqrt (a * b)
  have hX : 0 < X := Real.sqrt_pos.mpr hab_pos
  have hX2 : X ^ 2 = a * b := Real.sq_sqrt hab_pos.le
  set C₁ : ℝ := α + (a + b) / (2 * a * b) * t₁ +
    (3 * (a + b) ^ 2 - 4 * a * b) / (4 * (a * b) ^ 2) * t₂
  set C₂ : ℝ := t₁ + (a + b) / (a * b) * t₂
  set C₃ : ℝ := 2 * t₂
  have hC₁_rel : C₁ = α + (a + b) / (2 * X ^ 2) * t₁ +
      (3 * (a + b) ^ 2 - 4 * X ^ 2) / (4 * X ^ 4) * t₂ := by
    dsimp only [C₁]
    rw [show 2 * a * b = 2 * X ^ 2 by nlinarith [hX2],
      show 4 * a * b = 4 * X ^ 2 by nlinarith [hX2],
      show 4 * (a * b) ^ 2 = 4 * X ^ 4 by nlinarith [hX2]]
  have hC₂_rel : C₂ = t₁ + (a + b) / X ^ 2 * t₂ := by
    dsimp only [C₂]; rw [hX2]
  have hC₁_eq : C₁ = X := by
    rw [rpow_three_halves_eq_sqrt_cube hab_pos.le,
      rpow_five_halves_eq_sqrt_pow_five hab_pos.le] at heq1
    change α / X + (a + b) * t₁ / (2 * X ^ 3) +
      (3 * ((a + b) / 2) ^ 2 - a * b) / X ^ 5 * t₂ = 1 at heq1
    rw [← hX2] at heq1
    rw [hC₁_rel]
    field_simp [hX.ne'] at heq1 ⊢
    linarith
  have hcongr : ∫ x in a..b, equilibriumDensity α t₁ t₂ a b x =
      (2 * Real.pi * X)⁻¹ * ∫ x in a..b,
        (((((-C₁) * x / Real.sqrt ((b - x) * (x - a)) +
          ((a + b) * C₁ - C₂) / Real.sqrt ((b - x) * (x - a))) +
          ((-(a * b) * C₁ + (a + b) * C₂ - C₃) / x ^ 1) / Real.sqrt ((b - x) * (x - a))) +
          ((-(a * b) * C₂ + (a + b) * C₃) / x ^ 2) / Real.sqrt ((b - x) * (x - a))) +
          ((-(a * b) * C₃) / x ^ 3) / Real.sqrt ((b - x) * (x - a))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc a b → x ∈ Set.Ioo a b := by
      rw [Set.uIoc_of_le hab.le]
      have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
      filter_upwards [hne] with x hxb hx
      exact ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    filter_upwards [hIoo] with x hx_imp hx_uIoc
    have hx := hx_imp hx_uIoc
    have hx0 : 0 < x := ha.trans hx.1
    have hprod_pos : 0 < (b - x) * (x - a) := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)
    have hsqx : 0 < Real.sqrt ((b - x) * (x - a)) := Real.sqrt_pos.mpr hprod_pos
    have hsqx2 : Real.sqrt ((b - x) * (x - a)) ^ 2 = (b - x) * (x - a) := Real.sq_sqrt hprod_pos.le
    rw [equilibriumDensity_eq_closedForm ha hab hx0.ne']
    change Real.sqrt ((b - x) * (x - a)) / (2 * Real.pi * X) *
      ((1 / x) * C₁ + (1 / x ^ 2) * C₂ + C₃ / x ^ 3) = _
    field_simp [Real.pi_pos.ne', hX.ne', hx0.ne', hsqx.ne']
    linear_combination (C₁ * x ^ 2 + C₂ * x + C₃) * hsqx2
  have hi_id : IntervalIntegrable (fun x ↦ (-C₁) * x / Real.sqrt ((b - x) * (x - a))) volume a b :=
    intervalIntegrable_div_sqrt_of_continuousOn hab (continuousOn_const.mul continuousOn_id)
  have hi_0 : IntervalIntegrable
      (fun x ↦ ((a + b) * C₁ - C₂) / Real.sqrt ((b - x) * (x - a))) volume a b :=
    intervalIntegrable_div_sqrt_of_continuousOn hab continuousOn_const
  have hi_1 := intervalIntegrable_const_div_pow_sqrt ha hab (-(a * b) * C₁ + (a + b) * C₂ - C₃) 1
  have hi_2 := intervalIntegrable_const_div_pow_sqrt ha hab (-(a * b) * C₂ + (a + b) * C₃) 2
  have hi_3 := intervalIntegrable_const_div_pow_sqrt ha hab (-(a * b) * C₃) 3
  rw [hcongr,
    intervalIntegral.integral_add (((hi_id.add hi_0).add hi_1).add hi_2) hi_3,
    intervalIntegral.integral_add ((hi_id.add hi_0).add hi_1) hi_2,
    intervalIntegral.integral_add (hi_id.add hi_0) hi_1,
    intervalIntegral.integral_add hi_id hi_0,
    show ∫ x in a..b, (-C₁) * x / Real.sqrt ((b - x) * (x - a)) =
      (-C₁) * ∫ x in a..b, x / Real.sqrt ((b - x) * (x - a)) by
        simp_rw [mul_div_assoc]; exact intervalIntegral.integral_const_mul _ _,
    show ∫ x in a..b, ((a + b) * C₁ - C₂) / Real.sqrt ((b - x) * (x - a)) =
      ((a + b) * C₁ - C₂) * ∫ x in a..b, 1 / Real.sqrt ((b - x) * (x - a)) by
        simp_rw [show ∀ x : ℝ, ((a + b) * C₁ - C₂) / Real.sqrt ((b - x) * (x - a)) =
          ((a + b) * C₁ - C₂) * (1 / Real.sqrt ((b - x) * (x - a))) by intro; ring]
        exact intervalIntegral.integral_const_mul _ _,
    integral_const_div_pow_sqrt _ 1, integral_const_div_pow_sqrt _ 2,
    integral_const_div_pow_sqrt _ 3]
  simp only [pow_one]
  rw [integral_id_div_sqrt hab, integral_one_div_sqrt hab, integral_inv_div_sqrt ha hab,
    integral_inv_sq_div_sqrt_eq_sqrt_pow ha hab, integral_inv_cube_div_sqrt_eq_sqrt_pow ha hab]
  rw [rpow_three_halves_eq_sqrt_cube hab_pos.le] at heq2
  change (a + b) / 2 - t₁ / X - (a + b) * t₂ / X ^ 3 = 2 * n + α at heq2
  change (2 * Real.pi * X)⁻¹ *
    ((-C₁) * ((a + b) / 2 * Real.pi) + ((a + b) * C₁ - C₂) * Real.pi +
      (-(a * b) * C₁ + (a + b) * C₂ - C₃) * (Real.pi / X) +
      (-(a * b) * C₂ + (a + b) * C₃) * ((a + b) / (2 * X ^ 3) * Real.pi) +
      (-(a * b) * C₃) * ((3 * (a + b) ^ 2 - 4 * a * b) / (8 * X ^ 5) * Real.pi)) = n
  rw [show 4 * a * b = 4 * X ^ 2 by nlinarith [hX2], ← hX2]
  have hsum_alg : (2 * Real.pi * X)⁻¹ *
      ((-C₁) * ((a + b) / 2 * Real.pi) + ((a + b) * C₁ - C₂) * Real.pi +
        (-X ^ 2 * C₁ + (a + b) * C₂ - C₃) * (Real.pi / X) +
        (-X ^ 2 * C₂ + (a + b) * C₃) * ((a + b) / (2 * X ^ 3) * Real.pi) +
        (-X ^ 2 * C₃) * ((3 * (a + b) ^ 2 - 4 * X ^ 2) / (8 * X ^ 5) * Real.pi)) =
      (2 * X)⁻¹ * (C₁ * ((a + b) / 2) - C₁ * X + C₂ * ((a + b) / (2 * X) - 1) +
        C₃ * ((a + b) ^ 2 - 4 * X ^ 2) / (8 * X ^ 3)) := by
    field_simp [Real.pi_pos.ne', hX.ne']; ring
  rw [hsum_alg, show C₁ * ((a + b) / 2) = X * ((a + b) / 2) by rw [hC₁_eq], hC₁_rel, hC₂_rel]
  dsimp only [C₃]
  have hcancel : X * ((a + b) / 2) -
      (α + (a + b) / (2 * X ^ 2) * t₁ + (3 * (a + b) ^ 2 - 4 * X ^ 2) / (4 * X ^ 4) * t₂) * X +
      (t₁ + (a + b) / X ^ 2 * t₂) * ((a + b) / (2 * X) - 1) +
      2 * t₂ * ((a + b) ^ 2 - 4 * X ^ 2) / (8 * X ^ 3) =
      X * ((a + b) / 2 - t₁ / X - (a + b) * t₂ / X ^ 3 - α) := by
    field_simp [hX.ne']; ring
  rw [hcancel, heq2]
  field_simp [hX.ne']; ring

/-- Exact Lagrange multiplier identity derived from the logarithmic equilibrium equation
$v(x) - 2 \int_a^b \ln|x - y|\,\sigma(y)\,dy = A$ on $(a, b)$ and $\int_a^b \sigma(y)\,dy = n$. -/
theorem lagrangeMultiplier_eq {α t₁ t₂ n a b A : ℝ} (ha : 0 < a) (hab : a < b)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Set.Ioo a b)) (hnorm : ∫ y in a..b, σ y = n)
    (hLA : ∀ x ∈ Set.Ioo a b,
      coulombPotential α t₁ t₂ x - 2 * ∫ y in a..b, Real.log |x - y| * σ y = A) :
    A = (a + b) / 2 - α * Real.log ((a + b + 2 * Real.sqrt (a * b)) / 4) -
        2 * n * Real.log ((b - a) / 4) + t₁ / Real.sqrt (a * b) +
        (a + b) * t₂ / (2 * (a * b) ^ ((3 : ℝ) / 2)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hEq : ∫ x in a..b,
        (coulombPotential α t₁ t₂ x - 2 * ∫ y in a..b, Real.log |x - y| * σ y) /
          Real.sqrt ((b - x) * (x - a)) =
      ∫ x in a..b, A / Real.sqrt ((b - x) * (x - a)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
    filter_upwards [hne] with x hxb hx
    rw [Set.uIoc_of_le hab.le] at hx
    rw [hLA x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩]
  have hRHS : ∫ x in a..b, A / Real.sqrt ((b - x) * (x - a)) = A * Real.pi := by
    simp_rw [show ∀ x : ℝ, A / Real.sqrt ((b - x) * (x - a)) =
      A * (1 / Real.sqrt ((b - x) * (x - a))) by intro; ring]
    rw [intervalIntegral.integral_const_mul, integral_one_div_sqrt hab]
  have hcont_v : ContinuousOn (coulombPotential α t₁ t₂) (Set.Icc a b) := by
    have hne : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun x hx ↦ (ha.trans_le hx.1).ne'
    have h1 : ContinuousOn (fun x ↦ -α * Real.log x) (Set.Icc a b) :=
      continuousOn_const.mul (ContinuousOn.log continuousOn_id hne)
    have h2 : ContinuousOn (fun x ↦ t₁ / x) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id hne
    have h3 : ContinuousOn (fun x ↦ t₂ / x ^ 2) (Set.Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ pow_ne_zero 2 (hne x hx)
    exact ((h1.add continuousOn_id).add h2).add h3
  have hiv := intervalIntegrable_div_sqrt_of_continuousOn hab hcont_v
  have hilog := (intervalIntegrable_integral_log_abs_sub_mul_div_sqrt hab hσ).const_mul 2
  have hLHS_split : ∫ x in a..b,
        (coulombPotential α t₁ t₂ x - 2 * ∫ y in a..b, Real.log |x - y| * σ y) /
          Real.sqrt ((b - x) * (x - a)) =
      (∫ x in a..b, coulombPotential α t₁ t₂ x / Real.sqrt ((b - x) * (x - a))) -
        2 * ∫ x in a..b,
          (∫ y in a..b, Real.log |x - y| * σ y) / Real.sqrt ((b - x) * (x - a)) := by
    have hsub : (fun x ↦ (coulombPotential α t₁ t₂ x - 2 * ∫ y in a..b, Real.log |x - y| * σ y) /
          Real.sqrt ((b - x) * (x - a))) =
        fun x ↦ coulombPotential α t₁ t₂ x / Real.sqrt ((b - x) * (x - a)) -
          2 * ((∫ y in a..b, Real.log |x - y| * σ y) / Real.sqrt ((b - x) * (x - a))) := by
      ext x; ring
    rw [hsub, intervalIntegral.integral_sub hiv hilog, intervalIntegral.integral_const_mul]
  have hv_int : ∫ x in a..b, coulombPotential α t₁ t₂ x / Real.sqrt ((b - x) * (x - a)) =
      Real.pi * ((a + b) / 2 - α * Real.log ((a + b + 2 * Real.sqrt (a * b)) / 4) +
        t₁ / Real.sqrt (a * b) + (a + b) * t₂ / (2 * (a * b) ^ ((3 : ℝ) / 2))) := by
    have hfun : (fun x ↦ coulombPotential α t₁ t₂ x / Real.sqrt ((b - x) * (x - a))) =
        fun x ↦ ((((-α) * (Real.log x / Real.sqrt ((b - x) * (x - a))) +
          x / Real.sqrt ((b - x) * (x - a))) +
          (t₁ / x ^ 1) / Real.sqrt ((b - x) * (x - a))) +
          (t₂ / x ^ 2) / Real.sqrt ((b - x) * (x - a))) := by
      ext x; rw [coulombPotential_def, pow_one]; ring
    have hi_log : IntervalIntegrable
        (fun x ↦ (-α) * (Real.log x / Real.sqrt ((b - x) * (x - a)))) volume a b :=
      (intervalIntegrable_div_sqrt_of_continuousOn hab
        (ContinuousOn.log continuousOn_id fun x hx ↦ (ha.trans_le hx.1).ne')).const_mul (-α)
    have hi_id : IntervalIntegrable (fun x ↦ x / Real.sqrt ((b - x) * (x - a))) volume a b :=
      intervalIntegrable_div_sqrt_of_continuousOn hab continuousOn_id
    have hi1 := intervalIntegrable_const_div_pow_sqrt ha hab t₁ 1
    have hi2 := intervalIntegrable_const_div_pow_sqrt ha hab t₂ 2
    rw [hfun, intervalIntegral.integral_add ((hi_log.add hi_id).add hi1) hi2,
      intervalIntegral.integral_add (hi_log.add hi_id) hi1,
      intervalIntegral.integral_add hi_log hi_id,
      intervalIntegral.integral_const_mul, integral_const_div_pow_sqrt t₁ 1,
      integral_const_div_pow_sqrt t₂ 2]
    simp only [pow_one]
    rw [integral_log_div_sqrt_eq_pi_mul_log ha hab, integral_id_div_sqrt hab,
      integral_inv_div_sqrt ha hab, integral_inv_sq_div_sqrt ha hab]
    ring
  have hlog4 : Real.log ((b - a) / 4) = Real.log (b - a) - 2 * Real.log 2 := by
    rw [Real.log_div hba.ne' (by norm_num : (4 : ℝ) ≠ 0),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hLHS_split, hv_int, integral_integral_log_abs_sub_mul_div_sqrt hab hσ, hnorm, hRHS] at hEq
  have hpi : A * Real.pi = Real.pi * ((a + b) / 2 -
      α * Real.log ((a + b + 2 * Real.sqrt (a * b)) / 4) -
      2 * n * Real.log ((b - a) / 4) + t₁ / Real.sqrt (a * b) +
      (a + b) * t₂ / (2 * (a * b) ^ ((3 : ℝ) / 2))) := by
    rw [hlog4]; linarith
  exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith)

/-! ### Degree-9 and double-scaled degree-5 algebraic equations for `X = √(ab)` -/

/-- Degree-9 polynomial in $X = \sqrt{ab}$ obtained by eliminating $Y = (a + b) / 2$ from the
endpoint equations. -/
def eqXPoly (α n t₁ t₂ X : ℝ) : ℝ :=
  X ^ 9 - α * X ^ 8 - ((2 * n + α) * t₁ + 3 * t₂) * X ^ 6 + (4 * α * t₂ - t₁ ^ 2) * X ^ 5 -
    3 * t₂ * (2 * n + α) ^ 2 * X ^ 4 - 4 * t₁ * t₂ * (2 * n + α) * X ^ 3 -
    t₂ * (t₁ ^ 2 + 4 * α * t₂) * X ^ 2 + 4 * t₂ ^ 3

/-- Unfolding formula for `eqXPoly`. -/
lemma eqXPoly_def (α n t₁ t₂ X : ℝ) :
    eqXPoly α n t₁ t₂ X =
      X ^ 9 - α * X ^ 8 - ((2 * n + α) * t₁ + 3 * t₂) * X ^ 6 + (4 * α * t₂ - t₁ ^ 2) * X ^ 5 -
        3 * t₂ * (2 * n + α) ^ 2 * X ^ 4 - 4 * t₁ * t₂ * (2 * n + α) * X ^ 3 -
        t₂ * (t₁ ^ 2 + 4 * α * t₂) * X ^ 2 + 4 * t₂ ^ 3 := rfl

/-- Limiting degree-5 polynomial in $X$ under the double scaling $t_1 = s_1 / (2n)$,
$t_2 = s_2 / (4n^2)$ as $n \to \infty$. -/
def eqX5Poly (α s₁ s₂ X : ℝ) : ℝ :=
  X ^ 5 - α * X ^ 4 - s₁ * X ^ 2 - 3 * s₂

/-- Unfolding formula for `eqX5Poly`. -/
lemma eqX5Poly_def (α s₁ s₂ X : ℝ) :
    eqX5Poly α s₁ s₂ X = X ^ 5 - α * X ^ 4 - s₁ * X ^ 2 - 3 * s₂ := rfl

/-- Strict inequality $2 t_2 < (\sqrt{ab})^3$ (in particular $(\sqrt{ab})^3 \neq 2 t_2$) deduced
directly from the second endpoint equation when $0 < a < b$, $\alpha > 0$, $t_1 > 0$, $n \ge 0$. -/
theorem two_mul_t2_lt_geomMean_cube {α t₁ t₂ n a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hα : 0 < α) (ht₁ : 0 < t₁) (hn : 0 ≤ n)
    (heq2 : (a + b) / 2 - t₁ / Real.sqrt (a * b) -
      (a + b) * t₂ / (a * b) ^ ((3 : ℝ) / 2) = 2 * n + α) :
    2 * t₂ < Real.sqrt (a * b) ^ 3 := by
  have hb : 0 < b := ha.trans hab
  have hab_pos : 0 < a * b := mul_pos ha hb
  set X : ℝ := Real.sqrt (a * b)
  have hX : 0 < X := Real.sqrt_pos.mpr hab_pos
  have hY : 0 < (a + b) / 2 := by linarith
  rw [rpow_three_halves_eq_sqrt_cube hab_pos.le] at heq2
  change (a + b) / 2 - t₁ / X - (a + b) * t₂ / X ^ 3 = 2 * n + α at heq2
  have hfact : (a + b) / 2 * (X ^ 3 - 2 * t₂) = ((2 * n + α) + t₁ / X) * X ^ 3 := by
    field_simp [hX.ne'] at heq2 ⊢; linarith
  have hrhs : 0 < ((2 * n + α) + t₁ / X) * X ^ 3 := by positivity
  nlinarith

/-- Degree-9 algebraic equation satisfied by the geometric mean $X = \sqrt{ab}$ whenever
$0 < a < b$ satisfy the two algebraic endpoint equations. -/
theorem geomMean_degree_nine_eq {α t₁ t₂ n a b : ℝ} (ha : 0 < a) (hab : a < b)
    (heq1 : α / Real.sqrt (a * b) + (a + b) * t₁ / (2 * (a * b) ^ ((3 : ℝ) / 2)) +
      (3 * ((a + b) / 2) ^ 2 - a * b) / (a * b) ^ ((5 : ℝ) / 2) * t₂ = 1)
    (heq2 : (a + b) / 2 - t₁ / Real.sqrt (a * b) -
      (a + b) * t₂ / (a * b) ^ ((3 : ℝ) / 2) = 2 * n + α) :
    let X := Real.sqrt (a * b)
    X ^ 9 - α * X ^ 8 - ((2 * n + α) * t₁ + 3 * t₂) * X ^ 6 + (4 * α * t₂ - t₁ ^ 2) * X ^ 5 -
      3 * t₂ * (2 * n + α) ^ 2 * X ^ 4 - 4 * t₁ * t₂ * (2 * n + α) * X ^ 3 -
      t₂ * (t₁ ^ 2 + 4 * α * t₂) * X ^ 2 + 4 * t₂ ^ 3 = 0 := by
  have hb : 0 < b := ha.trans hab
  have hab_pos : 0 < a * b := mul_pos ha hb
  set X : ℝ := Real.sqrt (a * b)
  set Y : ℝ := (a + b) / 2
  have hX : 0 < X := Real.sqrt_pos.mpr hab_pos
  have hX2 : X ^ 2 = a * b := Real.sq_sqrt hab_pos.le
  rw [rpow_three_halves_eq_sqrt_cube hab_pos.le,
    rpow_five_halves_eq_sqrt_pow_five hab_pos.le] at heq1
  rw [rpow_three_halves_eq_sqrt_cube hab_pos.le] at heq2
  have h1 : X ^ 5 - α * X ^ 4 - t₁ * Y * X ^ 2 - (3 * Y ^ 2 - X ^ 2) * t₂ = 0 := by
    have heq1' : α / X + (2 * Y) * t₁ / (2 * X ^ 3) + (3 * Y ^ 2 - X ^ 2) / X ^ 5 * t₂ = 1 := by
      dsimp only [Y]; rw [hX2]; convert heq1 using 2; ring
    field_simp [hX.ne'] at heq1'; linarith
  have h2 : (X ^ 3 - 2 * t₂) * Y - ((2 * n + α) * X ^ 3 + t₁ * X ^ 2) = 0 := by
    have heq2' : Y - t₁ / X - (2 * Y) * t₂ / X ^ 3 = 2 * n + α := by
      dsimp only [Y]; convert heq2 using 2; ring
    field_simp [hX.ne'] at heq2'; linarith
  have hmul : X ^ 2 * (X ^ 9 - α * X ^ 8 - ((2 * n + α) * t₁ + 3 * t₂) * X ^ 6 +
      (4 * α * t₂ - t₁ ^ 2) * X ^ 5 - 3 * t₂ * (2 * n + α) ^ 2 * X ^ 4 -
      4 * t₁ * t₂ * (2 * n + α) * X ^ 3 - t₂ * (t₁ ^ 2 + 4 * α * t₂) * X ^ 2 +
      4 * t₂ ^ 3) = 0 := by
    linear_combination (X ^ 3 - 2 * t₂) ^ 2 * h1 +
      (t₁ * X ^ 2 * (X ^ 3 - 2 * t₂) +
        3 * t₂ * ((X ^ 3 - 2 * t₂) * Y + (2 * n + α) * X ^ 3 + t₁ * X ^ 2)) * h2
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hX.ne')

/-- Exact asymptotic expansion of `eqXPoly` under the double scaling $t_1 = s_1 / (2n)$,
$t_2 = s_2 / (4n^2)$ for every $n \neq 0$. -/
theorem eqX_doubleScaled_expansion {α s₁ s₂ X n : ℝ} (hn : n ≠ 0) :
    eqXPoly α n (s₁ / (2 * n)) (s₂ / (4 * n ^ 2)) X =
      X ^ 4 * eqX5Poly α s₁ s₂ X +
        ((-α * s₁ / 2 * X ^ 6 - 3 * α * s₂ * X ^ 4) / n +
        ((-3 * s₂ / 4 * X ^ 6 + (α * s₂ - s₁ ^ 2 / 4) * X ^ 5 -
            3 * α ^ 2 * s₂ / 4 * X ^ 4 - s₁ * s₂ * X ^ 3) / n ^ 2) +
        (-α * s₁ * s₂ / 2 * X ^ 3) / n ^ 3 +
        (-s₂ * (s₁ ^ 2 / 4 + α * s₂) / 4 * X ^ 2) / n ^ 4 +
        (s₂ ^ 3 / 16) / n ^ 6) := by
  rw [eqXPoly_def, eqX5Poly_def]
  field_simp [hn]
  ring

private lemma tendsto_div_pow_nat_zero {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ k) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    simpa [one_pow, div_pow, zero_pow (Nat.pos_iff_ne_zero.mp hk)] using h1.pow k
  simpa [div_eq_mul_inv] using hf.mul hinv

/-- Double-scaling limit of the degree-9 equation: if $X_n \to X_0 \neq 0$ and $X_n$ satisfies
the degree-9 equation with $t_1 = s_1 / (2n)$ and $t_2 = s_2 / (4n^2)$ for all sufficiently large
$n$, then $X_0^5 - \alpha X_0^4 - s_1 X_0^2 - 3 s_2 = 0$. -/
theorem geomMean_doubleScaling_degree_five_eq {α s₁ s₂ X₀ : ℝ} {X : ℕ → ℝ}
    (hlim : Tendsto X atTop (𝓝 X₀)) (hX₀ : X₀ ≠ 0)
    (heq : ∀ᶠ n : ℕ in atTop,
      eqXPoly α (n : ℝ) (s₁ / (2 * (n : ℝ))) (s₂ / (4 * (n : ℝ) ^ 2)) (X n) = 0) :
    X₀ ^ 5 - α * X₀ ^ 4 - s₁ * X₀ ^ 2 - 3 * s₂ = 0 := by
  have hlead : Tendsto (fun n : ℕ ↦ X n ^ 4 * eqX5Poly α s₁ s₂ (X n)) atTop
      (𝓝 (X₀ ^ 4 * eqX5Poly α s₁ s₂ X₀)) := by
    simp only [eqX5Poly_def]
    exact (hlim.pow 4).mul ((((hlim.pow 5).sub ((hlim.pow 4).const_mul α)).sub
      ((hlim.pow 2).const_mul s₁)).sub tendsto_const_nhds)
  have hr1 : Tendsto (fun n : ℕ ↦ (-α * s₁ / 2 * X n ^ 6 - 3 * α * s₂ * X n ^ 4) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa [pow_one] using tendsto_div_pow_nat_zero
      (((hlim.pow 6).const_mul (-α * s₁ / 2)).sub ((hlim.pow 4).const_mul (3 * α * s₂)))
      (k := 1) le_rfl
  have hr2 : Tendsto (fun n : ℕ ↦
      (-3 * s₂ / 4 * X n ^ 6 + (α * s₂ - s₁ ^ 2 / 4) * X n ^ 5 -
        3 * α ^ 2 * s₂ / 4 * X n ^ 4 - s₁ * s₂ * X n ^ 3) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_div_pow_nat_zero
      ((((((hlim.pow 6).const_mul (-3 * s₂ / 4)).add
        ((hlim.pow 5).const_mul (α * s₂ - s₁ ^ 2 / 4))).sub
        ((hlim.pow 4).const_mul (3 * α ^ 2 * s₂ / 4))).sub
        ((hlim.pow 3).const_mul (s₁ * s₂)))) (by decide : 1 ≤ 2)
  have hr3 : Tendsto (fun n : ℕ ↦ (-α * s₁ * s₂ / 2 * X n ^ 3) / (n : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_div_pow_nat_zero ((hlim.pow 3).const_mul (-α * s₁ * s₂ / 2)) (by decide : 1 ≤ 3)
  have hr4 : Tendsto (fun n : ℕ ↦ (-s₂ * (s₁ ^ 2 / 4 + α * s₂) / 4 * X n ^ 2) / (n : ℝ) ^ 4)
      atTop (𝓝 0) :=
    tendsto_div_pow_nat_zero ((hlim.pow 2).const_mul (-s₂ * (s₁ ^ 2 / 4 + α * s₂) / 4))
      (by decide : 1 ≤ 4)
  have hr6 : Tendsto (fun n : ℕ ↦ (s₂ ^ 3 / 16) / (n : ℝ) ^ 6) atTop (𝓝 0) :=
    tendsto_div_pow_nat_zero (tendsto_const_nhds (x := s₂ ^ 3 / 16)) (by decide : 1 ≤ 6)
  have hsum : Tendsto
      (fun n : ℕ ↦ eqXPoly α (n : ℝ) (s₁ / (2 * (n : ℝ))) (s₂ / (4 * (n : ℝ) ^ 2)) (X n))
      atTop (𝓝 (X₀ ^ 4 * eqX5Poly α s₁ s₂ X₀)) := by
    have hcomb := hlead.add ((((hr1.add hr2).add hr3).add hr4).add hr6)
    simp only [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (eqX_doubleScaled_expansion (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))).symm
  have hzero : Tendsto
      (fun n : ℕ ↦ eqXPoly α (n : ℝ) (s₁ / (2 * (n : ℝ))) (s₂ / (4 * (n : ℝ) ^ 2)) (X n))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
  have hprod : X₀ ^ 4 * eqX5Poly α s₁ s₂ X₀ = 0 := tendsto_nhds_unique hsum hzero
  rw [← eqX5Poly_def]
  exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 4 hX₀)

/-! ### Degenerations (`t₂ = 0`, `s₂ = 0`, classical Laguerre) and Marchenko–Pastur limit -/

/-- Specialization of the equilibrium density ratio identity at $t_2 = 0$. -/
theorem equilibriumDensity_t2_zero {α t₁ a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Set.Ioo a b) :
    2 * Real.pi * Real.sqrt (a * b) * equilibriumDensity α t₁ 0 a b x /
        Real.sqrt ((b - x) * (x - a)) =
      (1 / x) * (α + (a + b) / (2 * a * b) * t₁) + t₁ / x ^ 2 := by
  rw [equilibriumDensity_formula ha hab hx]; ring

/-- Specialization of the Lagrange multiplier identity at $t_2 = 0$. -/
theorem lagrangeMultiplier_t2_zero {α t₁ n a b A : ℝ} (ha : 0 < a) (hab : a < b)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Set.Ioo a b)) (hnorm : ∫ y in a..b, σ y = n)
    (hLA : ∀ x ∈ Set.Ioo a b,
      coulombPotential α t₁ 0 x - 2 * ∫ y in a..b, Real.log |x - y| * σ y = A) :
    A = (a + b) / 2 - α * Real.log ((a + b + 2 * Real.sqrt (a * b)) / 4) -
        2 * n * Real.log ((b - a) / 4) + t₁ / Real.sqrt (a * b) := by
  simpa using lagrangeMultiplier_eq (t₂ := 0) ha hab hσ hnorm hLA

/-- Factorization of the degree-9 polynomial at $t_2 = 0$ into $X^5$ times a quartic. -/
theorem eqX_t2_zero (α n t₁ X : ℝ) :
    eqXPoly α n t₁ 0 X = X ^ 5 * (X ^ 4 - α * X ^ 3 - (2 * n + α) * t₁ * X - t₁ ^ 2) := by
  rw [eqXPoly_def]; ring

/-- Factorization of the double-scaled degree-5 polynomial at $s_2 = 0$ into $X^2$ times a cubic. -/
theorem eqX5_s2_zero (α s₁ X : ℝ) :
    eqX5Poly α s₁ 0 X = X ^ 2 * (X ^ 3 - α * X ^ 2 - s₁) := by
  rw [eqX5Poly_def]; ring

/-- Classical Laguerre reduction ($t_1 = t_2 = 0$): for $0 < a < b$, $\alpha > 0$, $n > 0$
satisfying the endpoint equations and equilibrium relation, $\sqrt{ab} = \alpha$,
$(a + b) / 2 = 2n + \alpha$, the equilibrium density simplifies to
$\frac{\sqrt{-x^2 + 2(2n + \alpha)x - \alpha^2}}{2\pi x}$ on $(a, b)$, and
$A = 2n + \alpha - (n + \alpha) \ln(n + \alpha) - n \ln n$. -/
theorem laguerre_equilibrium_reduction {α n a b A : ℝ} (ha : 0 < a) (hab : a < b)
    (hα : 0 < α) (hn : 0 < n)
    (heq1 : α / Real.sqrt (a * b) + (a + b) * (0 : ℝ) / (2 * (a * b) ^ ((3 : ℝ) / 2)) +
      (3 * ((a + b) / 2) ^ 2 - a * b) / (a * b) ^ ((5 : ℝ) / 2) * (0 : ℝ) = 1)
    (heq2 : (a + b) / 2 - (0 : ℝ) / Real.sqrt (a * b) -
      (a + b) * (0 : ℝ) / (a * b) ^ ((3 : ℝ) / 2) = 2 * n + α)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Set.Ioo a b)) (hnorm : ∫ y in a..b, σ y = n)
    (hLA : ∀ x ∈ Set.Ioo a b,
      coulombPotential α 0 0 x - 2 * ∫ y in a..b, Real.log |x - y| * σ y = A) :
    Real.sqrt (a * b) = α ∧
      (a + b) / 2 = 2 * n + α ∧
      (∀ x ∈ Set.Ioo a b,
        equilibriumDensity α 0 0 a b x =
          Real.sqrt (-x ^ 2 + 2 * (2 * n + α) * x - α ^ 2) / (2 * Real.pi * x)) ∧
      A = 2 * n + α - (n + α) * Real.log (n + α) - n * Real.log n := by
  have hb : 0 < b := ha.trans hab
  have hsab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hX : Real.sqrt (a * b) = α := by
    simp only [mul_zero, zero_div, add_zero] at heq1
    exact ((div_eq_one_iff_eq hsab.ne').mp heq1).symm
  have hY : (a + b) / 2 = 2 * n + α := by
    simpa only [zero_div, mul_zero, sub_zero] using heq2
  have hab_eq : a * b = α ^ 2 := by
    rw [← hX, Real.sq_sqrt (mul_pos ha hb).le]
  refine ⟨hX, hY, fun x hx ↦ ?_, ?_⟩
  · have hx0 : 0 < x := ha.trans hx.1
    rw [equilibriumDensity_eq_closedForm ha hab hx0.ne', hX]
    simp only [mul_zero, add_zero, zero_div]
    rw [show (b - x) * (x - a) = -x ^ 2 + 2 * (2 * n + α) * x - α ^ 2 by
      nlinarith [hY, hab_eq]]
    field_simp [Real.pi_pos.ne', hα.ne', hx0.ne']
  · have hA := lagrangeMultiplier_eq ha hab hσ hnorm hLA
    simp only [zero_div, mul_zero, add_zero] at hA
    rw [hA, hY, hX, show (a + b + 2 * α) / 4 = n + α by linarith]
    have hba_sq : ((b - a) / 4) ^ 2 = n * (n + α) := by
      have h1 : (b - a) ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by ring
      nlinarith [h1, hY, hab_eq]
    have hlog_ba : 2 * Real.log ((b - a) / 4) = Real.log n + Real.log (n + α) := by
      rw [← Real.log_mul hn.ne' (add_pos hn hα).ne', ← hba_sq, Real.log_pow]
      push_cast; ring
    linear_combination -n * hlog_ba

/-- Marchenko–Pastur scaling limit of the classical Laguerre equilibrium density: for every
finite $\alpha \in \mathbb{R}$ and $y \in (0, 1)$,
$\lim_{n \to \infty} \frac{\sqrt{-(4ny)^2 + 2(2n + \alpha)(4ny) - \alpha^2}}{2\pi (4ny)}
  = \frac{1}{2\pi}\sqrt{\frac{1 - y}{y}}$. -/
theorem tendsto_marchenkoPastur (α : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt (-(4 * (n : ℝ) * y) ^ 2 + 2 * (2 * (n : ℝ) + α) * (4 * (n : ℝ) * y) - α ^ 2) /
          (2 * Real.pi * (4 * (n : ℝ) * y)))
      atTop (𝓝 (Real.sqrt ((1 - y) / y) / (2 * Real.pi))) := by
  have hy0 : 0 < y := hy.1
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have ht1 : Tendsto (fun n : ℕ ↦ (α * y / 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have ht2 : Tendsto (fun n : ℕ ↦ (α ^ 2 / 16) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_div_pow_nat_zero (tendsto_const_nhds (x := α ^ 2 / 16)) (by decide : 1 ≤ 2)
  have hrad : Tendsto (fun n : ℕ ↦ y * (1 - y) + (α * y / 2) / (n : ℝ) -
      (α ^ 2 / 16) / (n : ℝ) ^ 2) atTop (𝓝 (y * (1 - y))) := by
    simpa using (tendsto_const_nhds.add ht1).sub ht2
  have hlim : Tendsto (fun n : ℕ ↦
      Real.sqrt (y * (1 - y) + (α * y / 2) / (n : ℝ) - (α ^ 2 / 16) / (n : ℝ) ^ 2) /
        (2 * Real.pi * y))
      atTop (𝓝 (Real.sqrt (y * (1 - y)) / (2 * Real.pi * y))) :=
    (hrad.sqrt).div_const (2 * Real.pi * y)
  have htarget : Real.sqrt (y * (1 - y)) / (2 * Real.pi * y) =
      Real.sqrt ((1 - y) / y) / (2 * Real.pi) := by
    rw [Real.sqrt_div h1y.le]
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    rw [Real.sqrt_mul hy0.le]
    field_simp [Real.pi_pos.ne', hy0.ne', hsy.ne']
    nlinarith [hsqy]
  rw [← htarget]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac : -(4 * (n : ℝ) * y) ^ 2 + 2 * (2 * (n : ℝ) + α) * (4 * (n : ℝ) * y) - α ^ 2 =
      (4 * (n : ℝ)) ^ 2 *
        (y * (1 - y) + (α * y / 2) / (n : ℝ) - (α ^ 2 / 16) / (n : ℝ) ^ 2) := by
    field_simp [hn_pos.ne']; ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * n)]
  field_simp [Real.pi_pos.ne', hy0.ne', hn_pos.ne']

/-! ### Intended-domain non-vacuity witness -/

/-- Concrete rational intended-domain witness establishing joint satisfiability of the positive
parameter bounds, both algebraic endpoint equations, total equilibrium mass `n = 3`, and the
degree-9 equation at $X = \sqrt{1 \cdot 16} = 4$. -/
theorem equilibrium_endpoints_witness :
    let a : ℝ := 1
    let b : ℝ := 16
    let α : ℝ := 971 / 768
    let t₁ : ℝ := 847 / 192
    let t₂ : ℝ := 1 / 2
    let n : ℝ := 3
    0 < a ∧ a < b ∧ 0 < α ∧ 0 < t₁ ∧ 0 < t₂ ∧
      (α / Real.sqrt (a * b) + (a + b) * t₁ / (2 * (a * b) ^ ((3 : ℝ) / 2)) +
        (3 * ((a + b) / 2) ^ 2 - a * b) / (a * b) ^ ((5 : ℝ) / 2) * t₂ = 1) ∧
      ((a + b) / 2 - t₁ / Real.sqrt (a * b) -
        (a + b) * t₂ / (a * b) ^ ((3 : ℝ) / 2) = 2 * n + α) ∧
      (∫ x in a..b, equilibriumDensity α t₁ t₂ a b x = n) ∧
      eqXPoly α n t₁ t₂ 4 = 0 := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have hab : (1 : ℝ) < 16 := by norm_num
  have hsqrt : Real.sqrt ((1 : ℝ) * 16) = 4 := by
    rw [show (1 : ℝ) * 16 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp3 : ((1 : ℝ) * 16) ^ ((3 : ℝ) / 2) = 64 := by
    rw [rpow_three_halves_eq_sqrt_cube (by norm_num), hsqrt]; norm_num
  have hp5 : ((1 : ℝ) * 16) ^ ((5 : ℝ) / 2) = 1024 := by
    rw [rpow_five_halves_eq_sqrt_pow_five (by norm_num), hsqrt]; norm_num
  have heq1 : (971 / 768 : ℝ) / Real.sqrt (1 * 16) +
      (1 + 16) * (847 / 192) / (2 * (1 * 16) ^ ((3 : ℝ) / 2)) +
      (3 * ((1 + 16) / 2) ^ 2 - 1 * 16) / (1 * 16) ^ ((5 : ℝ) / 2) * (1 / 2) = 1 := by
    rw [hsqrt, hp3, hp5]; norm_num
  have heq2 : ((1 : ℝ) + 16) / 2 - (847 / 192) / Real.sqrt (1 * 16) -
      (1 + 16) * (1 / 2) / (1 * 16) ^ ((3 : ℝ) / 2) = 2 * 3 + 971 / 768 := by
    rw [hsqrt, hp3]; norm_num
  refine ⟨ha, hab, by norm_num, by norm_num, by norm_num, heq1, heq2,
    integral_equilibriumDensity_eq ha hab heq1 heq2, ?_⟩
  have hdeg9 := geomMean_degree_nine_eq ha hab heq1 heq2
  rw [hsqrt] at hdeg9
  rw [eqXPoly_def]
  exact hdeg9

end Papers.arxiv_2603_00391

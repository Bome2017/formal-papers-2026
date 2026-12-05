module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmine Noory, "Cusp Bifurcation in
   Conceptual Thermohaline Circulation Model", arXiv:2602.11542 (v2),
   https://arxiv.org/abs/2602.11542. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Cusp Bifurcation in a Conceptual Thermohaline Circulation Model

This module defines the vector fields, Lyapunov potential functions, nondimensional and
redimensionalized parameter scalings, Tschirnhaus coordinate transformations, depressed cubic
normal-form coefficients, cubic discriminant, fold curves, and codimension-two cusp coordinates
for Jasmine Noory, *Cusp Bifurcation in Conceptual Thermohaline Circulation Model*
(`arXiv:2602.11542v2`).

## Main declarations

- **Dimensional Stommel–Cessi model and nondimensional Cessi reduction**:
  - `Papers.arxiv_2602_11542.densityDiff`, `Papers.arxiv_2602_11542.exchangeRate`,
    `Papers.arxiv_2602_11542.stommelCessiField`: linear equation-of-state density contrast,
    quadratic diffusive-advective box exchange law, and dimensional two-box ODE vector field.
  - `Papers.arxiv_2602_11542.cessi2DField`, `Papers.arxiv_2602_11542.cessi1DField`:
    nondimensional two-box Cessi vector field and its one-dimensional fast-temperature
    critical-manifold reduction at $x = 1$.
  - `Papers.arxiv_2602_11542.cessiPaperPotential`, `Papers.arxiv_2602_11542.cessiPotential`,
    `Papers.arxiv_2602_11542.hasDerivAt_cessiPotential`,
    `Papers.arxiv_2602_11542.deriv_cessiPotential`,
    `Papers.arxiv_2602_11542.deriv_deriv_cessiPotential`,
    `Papers.arxiv_2602_11542.hasDerivAt_cessiPaperPotential`: literal and sign-corrected
    Lyapunov potentials for the reduced Cessi model and their first and second derivatives.
- **Two-parameter reformulated thermohaline models**:
  - `Papers.arxiv_2602_11542.halineContractionRatio`,
    `Papers.arxiv_2602_11542.advectiveCoeff`,
    `Papers.arxiv_2602_11542.dimensionalFluxParam`: parameter groupings
    $\lambda = \alpha_S / \alpha_T$, $\beta = q t_d \alpha_T^2 / V$, and $P = (S_0 t_d / H) \bar F$.
  - `Papers.arxiv_2602_11542.reformulated2DField`, `Papers.arxiv_2602_11542.salinityField`,
    `Papers.arxiv_2602_11542.salinityPotential`: redimensionalized two-box vector field, reduced
    salinity vector field $f(S, \theta, P) = P - S(1 + \beta(\theta - \lambda S)^2)$, and its
    potential landscape, together with odd symmetry `Papers.arxiv_2602_11542.salinityField_neg`,
    joint smoothness `Papers.arxiv_2602_11542.contDiff_salinityField`, and partial/higher
    derivative formulas `Papers.arxiv_2602_11542.hasDerivAt_salinityField`,
    `Papers.arxiv_2602_11542.deriv_salinityField`,
    `Papers.arxiv_2602_11542.deriv_deriv_salinityField`,
    `Papers.arxiv_2602_11542.deriv_deriv_deriv_salinityField`,
    `Papers.arxiv_2602_11542.deriv_theta_salinityField`,
    `Papers.arxiv_2602_11542.deriv_P_salinityField`,
    `Papers.arxiv_2602_11542.hasDerivAt_salinityPotential`, and
    `Papers.arxiv_2602_11542.deriv_deriv_salinityPotential`.
- **Tschirnhaus coordinates, depressed cubic dynamics, discriminant, fold curves, and cusp point**:
  - `Papers.arxiv_2602_11542.tschirnhausPaperCoord`,
    `Papers.arxiv_2602_11542.tschirnhausCoord`, `Papers.arxiv_2602_11542.unshiftedSalinity`,
    `Papers.arxiv_2602_11542.tschirnhausEquiv`: literal and sign-corrected Tschirnhaus shifts
    between $\Delta S$ and $s$.
  - `Papers.arxiv_2602_11542.depressedLinearCoeff`,
    `Papers.arxiv_2602_11542.depressedConstCoeff`,
    `Papers.arxiv_2602_11542.depressedSalinityField`,
    `Papers.arxiv_2602_11542.salinityField_unshiftedSalinity`,
    `Papers.arxiv_2602_11542.depressedSalinityField_tschirnhausCoord`,
    `Papers.arxiv_2602_11542.salinityDiscriminant`: depressed cubic coefficients $r(\theta)$ and
    $h(\theta, P)$, shifted vector field, Tschirnhaus conjugacy identities, and cubic discriminant
    $\Delta(\theta, P)$.
  - `Papers.arxiv_2602_11542.lowerFoldFlux`, `Papers.arxiv_2602_11542.upperFoldFlux`,
    `Papers.arxiv_2602_11542.cuspTheta`, `Papers.arxiv_2602_11542.cuspFlux`,
    `Papers.arxiv_2602_11542.cuspSalinity`: explicit fold-curve parameterizations
    $P_\pm(\theta)$ and positive-branch cusp coordinates $(\theta_{\mathrm{cusp}},
    P_{\mathrm{cusp}}, S_c)$.

## Source correspondence

- Dimensional Stommel–Cessi equations and exchange law: `\label{Stommel Model}`,
  `\label{eqn: exchange function}` (`ex_article.tex`).
- Nondimensional Cessi system, reduced 1D ODE, and potential function:
  `\label{nondimensional Cessi model}`,
  `\label{eqn: potential function}` (`ex_article.tex`), `\label{eqn: cessi change of variables}`
  (`ex_supplement.tex`).
- Two-parameter reformulation and critical condition: `\label{eqn:temperature difference}`,
  `\label{eqn:critical_condition}`
  (`ex_article.tex`, `ex_supplement.tex`).
- Tschirnhaus shift, depressed cubic, discriminant, and cusp point:
  `\label{lemma: tschirnhaus transformation}`, `\label{eqn:cusp_constraint}` (`ex_article.tex`,
  `ex_supplement.tex`).

## Formalization notes

- In `\label{eqn: potential function}` (`ex_article.tex`), the displayed potential writes $+ y p$,
  formalized literally as `Papers.arxiv_2602_11542.cessiPaperPotential`, whose derivative
  satisfies $V_{\mathrm{paper}}'(y) = y(1 + \mu^2(1 - y)^2) + p$ so $-V_{\mathrm{paper}}'(y)$ has
  $-p$ in place of $+p$. `Papers.arxiv_2602_11542.cessiPotential` uses $- y p$
  so that $-V'(y) = p - y(1 + \mu^2(1 - y)^2)$ agrees with `\label{eqn: Cessi orig model}`.
- In `\label{lemma: tschirnhaus transformation}` (`ex_article.tex` and `ex_supplement.tex`), the
  lemma statement displays $s = \Delta S + \frac{2\theta}{3\lambda}$
  (`Papers.arxiv_2602_11542.tschirnhausPaperCoord`), whereas the supplementary proof substitutes
  $\Delta S = s + \frac{2\theta}{3\lambda}$ (`Papers.arxiv_2602_11542.unshiftedSalinity`),
  corresponding to $s = \Delta S - \frac{2\theta}{3\lambda}$
  (`Papers.arxiv_2602_11542.tschirnhausCoord`), which eliminates the quadratic term to yield
  `\label{eqn: depressed cubic salinity dynamics}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_11542

/-! ### Internal quartic derivative helper -/

private lemma hasDerivAt_of_quartic {f : ℝ → ℝ} {f' : ℝ} (a₀ a₁ a₂ a₃ a₄ x : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4)
    (hf' : f' = a₁ + 2 * a₂ * x + 3 * a₃ * x ^ 2 + 4 * a₄ * x ^ 3) :
    HasDerivAt f f' x := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ a₀) 0 x := hasDerivAt_const x a₀
  have h1 : HasDerivAt (fun t : ℝ ↦ a₁ * t) (a₁ * 1) x := (hasDerivAt_id x).const_mul a₁
  have h2 : HasDerivAt (fun t : ℝ ↦ a₂ * t ^ 2) (a₂ * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul a₂
  have h3 : HasDerivAt (fun t : ℝ ↦ a₃ * t ^ 3) (a₃ * (3 * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul a₃
  have h4 : HasDerivAt (fun t : ℝ ↦ a₄ * t ^ 4) (a₄ * (4 * x ^ (4 - 1))) x :=
    (hasDerivAt_pow 4 x).const_mul a₄
  have hsum := (((h0.add h1).add h2).add h3).add h4
  convert hsum using 1
  · ext t
    simp only [Pi.add_apply]
    exact hf t
  · rw [hf']
    ring

/-! ### Dimensional Stommel–Cessi model and nondimensional Cessi system -/

/-- Linear equation-of-state density difference $\Delta \rho = \alpha_S \Delta S - \alpha_T
\Delta T$ between the two ocean boxes, with haline contraction coefficient $\alpha_S$ and thermal
expansion coefficient $\alpha_T$. -/
def densityDiff (αS αT ΔS ΔT : ℝ) : ℝ := αS * ΔS - αT * ΔT

lemma densityDiff_def (αS αT ΔS ΔT : ℝ) : densityDiff αS αT ΔS ΔT = αS * ΔS - αT * ΔT := by rfl

@[simp, grind =]
lemma densityDiff_apply (αS αT ΔS ΔT : ℝ) : densityDiff αS αT ΔS ΔT = αS * ΔS - αT * ΔT := by rfl

/-- Oddness of `densityDiff` under simultaneous sign reversal of $(\Delta S, \Delta T)$. -/
lemma densityDiff_neg (αS αT ΔS ΔT : ℝ) :
    densityDiff αS αT (-ΔS) (-ΔT) = -densityDiff αS αT ΔS ΔT := by
  simp only [densityDiff_apply]; ring

/-- Smooth Cessi inter-box exchange rate $Q(\Delta \rho) = t_d^{-1} + M^{-1} q (\Delta \rho)^2$,
combining diffusive mixing at timescale $t_d$ with quadratic density-driven transport of box volume
$M$ and proportionality constant $q$. -/
def exchangeRate (td M q Δρ : ℝ) : ℝ := td⁻¹ + M⁻¹ * q * Δρ ^ 2

lemma exchangeRate_def (td M q Δρ : ℝ) : exchangeRate td M q Δρ = td⁻¹ + M⁻¹ * q * Δρ ^ 2 := by rfl

@[simp, grind =]
lemma exchangeRate_apply (td M q Δρ : ℝ) :
    exchangeRate td M q Δρ = td⁻¹ + M⁻¹ * q * Δρ ^ 2 := by rfl

/-- Evenness $Q(-\Delta \rho) = Q(\Delta \rho)$ of the quadratic exchange rate. -/
lemma exchangeRate_neg (td M q Δρ : ℝ) : exchangeRate td M q (-Δρ) = exchangeRate td M q Δρ := by
  simp only [exchangeRate_apply, even_two.neg_pow]

/-- Smoothness of the quadratic inter-box exchange rate $Q(\Delta \rho)$ in $\Delta \rho$. -/
lemma contDiff_exchangeRate (td M q : ℝ) : ContDiff ℝ ⊤ (exchangeRate td M q) := by
  change ContDiff ℝ ⊤ (fun Δρ : ℝ ↦ td⁻¹ + M⁻¹ * q * Δρ ^ 2); fun_prop

/-- Dimensional two-box Stommel–Cessi ODE vector field on state $u = (\Delta T, \Delta S) \in
\mathbb{R} \times \mathbb{R}$, governed by thermal relaxation at rate $t_r^{-1}$ toward target
temperature difference $\theta$, surface freshwater forcing $F S_0 / H$, and Cessi's quadratic
exchange law $Q(\alpha_S \Delta S - \alpha_T \Delta T)$. -/
def stommelCessiField (tr td M q αS αT S0 H θ Fval : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (-tr⁻¹ * (u.1 - θ) - exchangeRate td M q (densityDiff αS αT u.2 u.1) * u.1,
   Fval / H * S0 - exchangeRate td M q (densityDiff αS αT u.2 u.1) * u.2)

lemma stommelCessiField_def (tr td M q αS αT S0 H θ Fval : ℝ) (u : ℝ × ℝ) :
    stommelCessiField tr td M q αS αT S0 H θ Fval u =
      (-tr⁻¹ * (u.1 - θ) - exchangeRate td M q (densityDiff αS αT u.2 u.1) * u.1,
       Fval / H * S0 - exchangeRate td M q (densityDiff αS αT u.2 u.1) * u.2) := by rfl

@[simp, grind =]
lemma stommelCessiField_apply (tr td M q αS αT S0 H θ Fval : ℝ) (u : ℝ × ℝ) :
    stommelCessiField tr td M q αS αT S0 H θ Fval u =
      (-tr⁻¹ * (u.1 - θ) - exchangeRate td M q (densityDiff αS αT u.2 u.1) * u.1,
       Fval / H * S0 - exchangeRate td M q (densityDiff αS αT u.2 u.1) * u.2) := by rfl

/-- Temperature-difference component of `stommelCessiField`. -/
lemma stommelCessiField_fst (tr td M q αS αT S0 H θ Fval : ℝ) (u : ℝ × ℝ) :
    (stommelCessiField tr td M q αS αT S0 H θ Fval u).1 =
      -tr⁻¹ * (u.1 - θ) - exchangeRate td M q (densityDiff αS αT u.2 u.1) * u.1 := by rfl

/-- Salinity-difference component of `stommelCessiField`. -/
lemma stommelCessiField_snd (tr td M q αS αT S0 H θ Fval : ℝ) (u : ℝ × ℝ) :
    (stommelCessiField tr td M q αS αT S0 H θ Fval u).2 =
      Fval / H * S0 - exchangeRate td M q (densityDiff αS αT u.2 u.1) * u.2 := by rfl

/-- Nondimensional two-box Cessi ODE vector field on dimensionless state $u = (x, y) \in
\mathbb{R} \times \mathbb{R}$, with timescale ratio $\alpha = t_d / t_r$, advective-to-diffusive
parameter $\mu^2$, and dimensionless freshwater flux $p$:
$(x', y') = (-\alpha(x - 1) - x(1 + \mu^2(x - y)^2),\, p - y(1 + \mu^2(x - y)^2))$. -/
def cessi2DField (α μ p : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (-α * (u.1 - 1) - u.1 * (1 + μ ^ 2 * (u.1 - u.2) ^ 2),
   p - u.2 * (1 + μ ^ 2 * (u.1 - u.2) ^ 2))

lemma cessi2DField_def (α μ p : ℝ) (u : ℝ × ℝ) :
    cessi2DField α μ p u =
      (-α * (u.1 - 1) - u.1 * (1 + μ ^ 2 * (u.1 - u.2) ^ 2),
       p - u.2 * (1 + μ ^ 2 * (u.1 - u.2) ^ 2)) := by rfl

@[simp, grind =]
lemma cessi2DField_apply (α μ p : ℝ) (u : ℝ × ℝ) :
    cessi2DField α μ p u =
      (-α * (u.1 - 1) - u.1 * (1 + μ ^ 2 * (u.1 - u.2) ^ 2),
       p - u.2 * (1 + μ ^ 2 * (u.1 - u.2) ^ 2)) := by rfl

/-- Dimensionless temperature component of `cessi2DField`. -/
lemma cessi2DField_fst (α μ p : ℝ) (u : ℝ × ℝ) :
    (cessi2DField α μ p u).1 = -α * (u.1 - 1) - u.1 * (1 + μ ^ 2 * (u.1 - u.2) ^ 2) := by rfl

/-- Dimensionless salinity component of `cessi2DField`. -/
lemma cessi2DField_snd (α μ p : ℝ) (u : ℝ × ℝ) :
    (cessi2DField α μ p u).2 = p - u.2 * (1 + μ ^ 2 * (u.1 - u.2) ^ 2) := by rfl

/-- Reduced one-dimensional Cessi salinity vector field $y' = p - y(1 + \mu^2(1 - y)^2)$ obtained
by restricting the nondimensional two-box model to the fast-temperature critical manifold
$x = 1$. -/
def cessi1DField (μ p y : ℝ) : ℝ := p - y * (1 + μ ^ 2 * (1 - y) ^ 2)

lemma cessi1DField_def (μ p y : ℝ) : cessi1DField μ p y = p - y * (1 + μ ^ 2 * (1 - y) ^ 2) := by
  rfl

@[simp, grind =]
lemma cessi1DField_apply (μ p y : ℝ) : cessi1DField μ p y = p - y * (1 + μ ^ 2 * (1 - y) ^ 2) := by
  rfl

/-- On the temperature critical manifold $x = 1$, the salinity component of `cessi2DField` equals
`cessi1DField`. -/
lemma cessi2DField_snd_one (α μ p y : ℝ) : (cessi2DField α μ p (1, y)).2 = cessi1DField μ p y := by
  rfl

/-- Smoothness of `cessi1DField` with respect to the dimensionless salinity variable $y$. -/
lemma contDiff_cessi1DField (μ p : ℝ) : ContDiff ℝ ⊤ (cessi1DField μ p) := by
  change ContDiff ℝ ⊤ (fun y : ℝ ↦ p - y * (1 + μ ^ 2 * (1 - y) ^ 2)); fun_prop

/-- First derivative of the reduced 1D Cessi vector field with respect to $y$. -/
lemma hasDerivAt_cessi1DField (μ p y : ℝ) :
    HasDerivAt (cessi1DField μ p) (-(1 + μ ^ 2 * (1 - 4 * y + 3 * y ^ 2))) y :=
  hasDerivAt_of_quartic p (-1 - μ ^ 2) (2 * μ ^ 2) (-μ ^ 2) 0 y
    (fun t ↦ by simp only [cessi1DField_apply]; ring) (by ring)

@[simp, grind =]
lemma deriv_cessi1DField (μ p y : ℝ) :
    deriv (cessi1DField μ p) y = -(1 + μ ^ 2 * (1 - 4 * y + 3 * y ^ 2)) :=
  (hasDerivAt_cessi1DField μ p y).deriv

/-- Potential function $V_{\mathrm{paper}}(y) = \frac{y^2}{2} + \mu^2\left(\frac{y^2}{2} -
\frac{2}{3} y^3 + \frac{y^4}{4}\right) + y p$ written literally in the source display, with linear
forcing sign $+ y p$. -/
def cessiPaperPotential (μ p y : ℝ) : ℝ :=
  y ^ 2 / 2 + μ ^ 2 * (y ^ 2 / 2 - 2 / 3 * y ^ 3 + y ^ 4 / 4) + y * p

lemma cessiPaperPotential_def (μ p y : ℝ) :
    cessiPaperPotential μ p y =
      y ^ 2 / 2 + μ ^ 2 * (y ^ 2 / 2 - 2 / 3 * y ^ 3 + y ^ 4 / 4) + y * p := by rfl

@[simp, grind =]
lemma cessiPaperPotential_apply (μ p y : ℝ) :
    cessiPaperPotential μ p y =
      y ^ 2 / 2 + μ ^ 2 * (y ^ 2 / 2 - 2 / 3 * y ^ 3 + y ^ 4 / 4) + y * p := by rfl

/-- Derivative of the literal potential `cessiPaperPotential`, showing that $+ y p$ differentiates
to $+ p$ so $-V_{\mathrm{paper}}'(y) = -p - y(1 + \mu^2(1 - y)^2)$. -/
lemma hasDerivAt_cessiPaperPotential (μ p y : ℝ) :
    HasDerivAt (cessiPaperPotential μ p) (y * (1 + μ ^ 2 * (1 - y) ^ 2) + p) y :=
  hasDerivAt_of_quartic 0 p ((1 + μ ^ 2) / 2) (-2 / 3 * μ ^ 2) (μ ^ 2 / 4) y
    (fun t ↦ by simp only [cessiPaperPotential_apply]; ring) (by ring)

@[simp, grind =]
lemma deriv_cessiPaperPotential (μ p y : ℝ) :
    deriv (cessiPaperPotential μ p) y = y * (1 + μ ^ 2 * (1 - y) ^ 2) + p :=
  (hasDerivAt_cessiPaperPotential μ p y).deriv

/-- Sign-corrected Lyapunov potential $V(y) = \frac{y^2}{2} + \mu^2\left(\frac{y^2}{2} -
\frac{2}{3} y^3 + \frac{y^4}{4}\right) - y p$ for the reduced 1D Cessi salinity model, satisfying
$-V'(y) = p - y(1 + \mu^2(1 - y)^2)$. -/
def cessiPotential (μ p y : ℝ) : ℝ :=
  y ^ 2 / 2 + μ ^ 2 * (y ^ 2 / 2 - 2 / 3 * y ^ 3 + y ^ 4 / 4) - y * p

lemma cessiPotential_def (μ p y : ℝ) :
    cessiPotential μ p y =
      y ^ 2 / 2 + μ ^ 2 * (y ^ 2 / 2 - 2 / 3 * y ^ 3 + y ^ 4 / 4) - y * p := by rfl

@[simp, grind =]
lemma cessiPotential_apply (μ p y : ℝ) :
    cessiPotential μ p y =
      y ^ 2 / 2 + μ ^ 2 * (y ^ 2 / 2 - 2 / 3 * y ^ 3 + y ^ 4 / 4) - y * p := by rfl

/-- Smoothness of `cessiPotential` with respect to $y$. -/
lemma contDiff_cessiPotential (μ p : ℝ) : ContDiff ℝ ⊤ (cessiPotential μ p) := by
  change ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2 + μ ^ 2 * (y ^ 2 / 2 - 2 / 3 * y ^ 3 + y ^ 4 / 4) -
    y * p)
  fun_prop

/-- Gradient-system relation $V'(y) = -\mathrm{cessi1DField}(\mu, p, y)$ for `cessiPotential`. -/
lemma hasDerivAt_cessiPotential (μ p y : ℝ) :
    HasDerivAt (cessiPotential μ p) (-cessi1DField μ p y) y :=
  hasDerivAt_of_quartic 0 (-p) ((1 + μ ^ 2) / 2) (-2 / 3 * μ ^ 2) (μ ^ 2 / 4) y
    (fun t ↦ by simp only [cessiPotential_apply]; ring)
    (by simp only [cessi1DField_apply]; ring)

@[simp, grind =]
lemma deriv_cessiPotential (μ p y : ℝ) : deriv (cessiPotential μ p) y = -cessi1DField μ p y :=
  (hasDerivAt_cessiPotential μ p y).deriv

/-- Second derivative $V''(y) = 1 + \mu^2(1 - 4y + 3y^2)$ of `cessiPotential`, governing linear
stability of equilibria of `cessi1DField`. -/
@[simp, grind =]
lemma deriv_deriv_cessiPotential (μ p y : ℝ) :
    deriv (deriv (cessiPotential μ p)) y = 1 + μ ^ 2 * (1 - 4 * y + 3 * y ^ 2) := by
  have hfun : deriv (cessiPotential μ p) = fun t ↦ -cessi1DField μ p t :=
    funext (deriv_cessiPotential μ p)
  rw [hfun]
  exact (hasDerivAt_of_quartic (-p) (1 + μ ^ 2) (-2 * μ ^ 2) (μ ^ 2) 0 y
    (fun t ↦ by simp only [cessi1DField_apply]; ring) (by ring)).deriv

/-- Curvature $V''(y)$ of `cessiPotential` equals the negative state derivative of
`cessi1DField`. -/
lemma deriv_deriv_cessiPotential_eq_neg_deriv (μ p y : ℝ) :
    deriv (deriv (cessiPotential μ p)) y = -deriv (cessi1DField μ p) y := by
  rw [deriv_deriv_cessiPotential, deriv_cessi1DField, neg_neg]

/-! ### Two-parameter reformulated 2D and 1D thermohaline models -/

/-- Ratio $\lambda = \alpha_S / \alpha_T$ of haline contraction to thermal expansion. -/
def halineContractionRatio (αS αT : ℝ) : ℝ := αS / αT

lemma halineContractionRatio_def (αS αT : ℝ) : halineContractionRatio αS αT = αS / αT := by rfl

@[simp, grind =]
lemma halineContractionRatio_apply (αS αT : ℝ) : halineContractionRatio αS αT = αS / αT := by rfl

/-- Redimensionalized advective exchange coefficient $\beta = q t_d \alpha_T^2 / V$ for reservoir
volume $V$, diffusive timescale $t_d$, flow constant $q$, and thermal expansion $\alpha_T$. -/
def advectiveCoeff (q td αT V : ℝ) : ℝ := q * td * αT ^ 2 / V

lemma advectiveCoeff_def (q td αT V : ℝ) : advectiveCoeff q td αT V = q * td * αT ^ 2 / V := by rfl

@[simp, grind =]
lemma advectiveCoeff_apply (q td αT V : ℝ) :
    advectiveCoeff q td αT V = q * td * αT ^ 2 / V := by rfl

/-- Redimensionalized freshwater forcing parameter $P = (S_0 t_d / H) \bar F$ for reference
salinity $S_0$, diffusive timescale $t_d$, box depth $H$, and freshwater flux $\bar F$. -/
def dimensionalFluxParam (S0 td H Fbar : ℝ) : ℝ := S0 * td / H * Fbar

lemma dimensionalFluxParam_def (S0 td H Fbar : ℝ) :
    dimensionalFluxParam S0 td H Fbar = S0 * td / H * Fbar := by rfl

@[simp, grind =]
lemma dimensionalFluxParam_apply (S0 td H Fbar : ℝ) :
    dimensionalFluxParam S0 td H Fbar = S0 * td / H * Fbar := by rfl

/-- Two-parameter redimensionalized two-box vector field on $u = (\Delta T, \Delta S) \in
\mathbb{R} \times \mathbb{R}$ in diffusive time $t' = t / t_d$:
$(\Delta T', \Delta S') = (-\alpha(\Delta T - \theta) - \Delta T(1 + \beta(\Delta T - \lambda
\Delta S)^2),\, P - \Delta S(1 + \beta(\Delta T - \lambda \Delta S)^2))$. -/
def reformulated2DField (α β lam θ P : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (-α * (u.1 - θ) - u.1 * (1 + β * (u.1 - lam * u.2) ^ 2),
   P - u.2 * (1 + β * (u.1 - lam * u.2) ^ 2))

lemma reformulated2DField_def (α β lam θ P : ℝ) (u : ℝ × ℝ) :
    reformulated2DField α β lam θ P u =
      (-α * (u.1 - θ) - u.1 * (1 + β * (u.1 - lam * u.2) ^ 2),
       P - u.2 * (1 + β * (u.1 - lam * u.2) ^ 2)) := by rfl

@[simp, grind =]
lemma reformulated2DField_apply (α β lam θ P : ℝ) (u : ℝ × ℝ) :
    reformulated2DField α β lam θ P u =
      (-α * (u.1 - θ) - u.1 * (1 + β * (u.1 - lam * u.2) ^ 2),
       P - u.2 * (1 + β * (u.1 - lam * u.2) ^ 2)) := by rfl

/-- Temperature-difference component of `reformulated2DField`. -/
lemma reformulated2DField_fst (α β lam θ P : ℝ) (u : ℝ × ℝ) :
    (reformulated2DField α β lam θ P u).1 =
      -α * (u.1 - θ) - u.1 * (1 + β * (u.1 - lam * u.2) ^ 2) := by rfl

/-- Salinity-difference component of `reformulated2DField`. -/
lemma reformulated2DField_snd (α β lam θ P : ℝ) (u : ℝ × ℝ) :
    (reformulated2DField α β lam θ P u).2 =
      P - u.2 * (1 + β * (u.1 - lam * u.2) ^ 2) := by rfl

/-- Reduced one-dimensional salinity-difference vector field
$f(S, \theta, P) = P - S(1 + \beta(\theta - \lambda S)^2)$ obtained on the fast-temperature
critical manifold $\Delta T = \theta$, retaining both thermal forcing $\theta$ and freshwater
forcing $P$ as control parameters. -/
def salinityField (β lam θ P S : ℝ) : ℝ := P - S * (1 + β * (θ - lam * S) ^ 2)

lemma salinityField_def (β lam θ P S : ℝ) :
    salinityField β lam θ P S = P - S * (1 + β * (θ - lam * S) ^ 2) := by rfl

@[simp, grind =]
lemma salinityField_apply (β lam θ P S : ℝ) :
    salinityField β lam θ P S = P - S * (1 + β * (θ - lam * S) ^ 2) := by rfl

/-- On the temperature quasi-equilibrium manifold $\Delta T = \theta$, the salinity component of
`reformulated2DField` equals `salinityField`. -/
lemma reformulated2DField_snd_theta (α β lam θ P S : ℝ) :
    (reformulated2DField α β lam θ P (θ, S)).2 = salinityField β lam θ P S := by rfl

/-- Specializing `salinityField` to $\beta = \mu^2$, $\lambda = 1$, and $\theta = 1$ recovers the
nondimensional reduced Cessi vector field `cessi1DField`. -/
lemma salinityField_one_one (μ p y : ℝ) : salinityField (μ ^ 2) 1 1 p y = cessi1DField μ p y := by
  simp

/-- Odd equivariance $f(-S, -\theta, -P) = -f(S, \theta, P)$ of the reduced salinity vector field
under simultaneous sign reversal of $(\theta, P, S)$. -/
lemma salinityField_neg (β lam θ P S : ℝ) :
    salinityField β lam (-θ) (-P) (-S) = -salinityField β lam θ P S := by
  simp only [salinityField_apply]; ring

/-- Joint $C^\infty$ smoothness of `salinityField` in $(\theta, P, S) \in \mathbb{R} \times
(\mathbb{R} \times \mathbb{R})$. -/
lemma contDiff_salinityField (β lam : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ salinityField β lam q.1 q.2.1 q.2.2) := by
  change ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ q.2.1 - q.2.2 * (1 + β * (q.1 - lam * q.2.2) ^ 2))
  fun_prop

/-- Joint $C^\infty$ smoothness of `salinityField` on parameter-state pairs $((\theta, P), S) \in
(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$. -/
lemma contDiff_salinityField_uncurry (β lam : ℝ) :
    ContDiff ℝ ⊤ (fun q : (ℝ × ℝ) × ℝ ↦ salinityField β lam q.1.1 q.1.2 q.2) := by
  change ContDiff ℝ ⊤ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 - q.2 * (1 + β * (q.1.1 - lam * q.2) ^ 2))
  fun_prop

/-- Joint $C^\infty$ smoothness of `salinityField` in $(\theta, S) \in \mathbb{R} \times
\mathbb{R}$ for fixed freshwater forcing $P$. -/
lemma contDiff_salinityField_theta_S (β lam P : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ salinityField β lam q.1 P q.2) := by
  change ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ P - q.2 * (1 + β * (q.1 - lam * q.2) ^ 2)); fun_prop

/-- Joint $C^\infty$ smoothness of `salinityField` in $(P, S) \in \mathbb{R} \times \mathbb{R}$ for
fixed thermal target $\theta$. -/
lemma contDiff_salinityField_P_S (β lam θ : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ salinityField β lam θ q.1 q.2) := by
  change ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 - q.2 * (1 + β * (θ - lam * q.2) ^ 2)); fun_prop

/-- Smoothness of `salinityField` in the state variable $S$ for fixed parameters. -/
lemma contDiff_salinityField_S (β lam θ P : ℝ) : ContDiff ℝ ⊤ (salinityField β lam θ P) := by
  change ContDiff ℝ ⊤ (fun S : ℝ ↦ P - S * (1 + β * (θ - lam * S) ^ 2)); fun_prop

/-- First state derivative $\frac{\partial f}{\partial S} = -\beta \theta^2 + 4 \beta \lambda S
\theta - (1 + 3 \beta \lambda^2 S^2)$ of `salinityField`. -/
lemma hasDerivAt_salinityField (β lam θ P S : ℝ) :
    HasDerivAt (salinityField β lam θ P)
      (-β * θ ^ 2 + 4 * β * lam * S * θ - (1 + 3 * β * lam ^ 2 * S ^ 2)) S :=
  hasDerivAt_of_quartic P (-1 - β * θ ^ 2) (2 * β * lam * θ) (-β * lam ^ 2) 0 S
    (fun t ↦ by simp only [salinityField_apply]; ring) (by ring)

@[simp, grind =]
lemma deriv_salinityField (β lam θ P S : ℝ) :
    deriv (salinityField β lam θ P) S =
      -β * θ ^ 2 + 4 * β * lam * S * θ - (1 + 3 * β * lam ^ 2 * S ^ 2) :=
  (hasDerivAt_salinityField β lam θ P S).deriv

/-- Derivative of $\frac{\partial f}{\partial S}$ with respect to $S$, giving the curvature
expression $2 \beta \lambda (2 \theta - 3 \lambda S)$. -/
lemma hasDerivAt_deriv_salinityField (β lam θ P S : ℝ) :
    HasDerivAt (deriv (salinityField β lam θ P)) (2 * β * lam * (2 * θ - 3 * lam * S)) S :=
  hasDerivAt_of_quartic (-1 - β * θ ^ 2) (4 * β * lam * θ) (-3 * β * lam ^ 2) 0 0 S
    (fun t ↦ by rw [deriv_salinityField]; ring) (by ring)

/-- Second state derivative $\frac{\partial^2 f}{\partial S^2} = 2 \beta \lambda (2 \theta -
3 \lambda S)$ of `salinityField`. -/
@[simp, grind =]
lemma deriv_deriv_salinityField (β lam θ P S : ℝ) :
    deriv (deriv (salinityField β lam θ P)) S = 2 * β * lam * (2 * θ - 3 * lam * S) :=
  (hasDerivAt_deriv_salinityField β lam θ P S).deriv

/-- Derivative of $\frac{\partial^2 f}{\partial S^2}$ with respect to $S$, giving the constant
cubic nondegeneracy factor $-6 \beta \lambda^2$. -/
lemma hasDerivAt_deriv_deriv_salinityField (β lam θ P S : ℝ) :
    HasDerivAt (deriv (deriv (salinityField β lam θ P))) (-6 * β * lam ^ 2) S :=
  hasDerivAt_of_quartic (4 * β * lam * θ) (-6 * β * lam ^ 2) 0 0 0 S
    (fun t ↦ by rw [deriv_deriv_salinityField]; ring) (by ring)

/-- Third state derivative $\frac{\partial^3 f}{\partial S^3} = -6 \beta \lambda^2$ of
`salinityField`. -/
@[simp, grind =]
lemma deriv_deriv_deriv_salinityField (β lam θ P S : ℝ) :
    deriv (deriv (deriv (salinityField β lam θ P))) S = -6 * β * lam ^ 2 :=
  (hasDerivAt_deriv_deriv_salinityField β lam θ P S).deriv

/-- Partial derivative $\frac{\partial f}{\partial \theta} = -2 \beta S (\theta - \lambda S)$ of
`salinityField` with respect to the thermal equilibrium contrast $\theta$. -/
lemma hasDerivAt_theta_salinityField (β lam θ P S : ℝ) :
    HasDerivAt (fun θ' ↦ salinityField β lam θ' P S) (-2 * β * S * (θ - lam * S)) θ :=
  hasDerivAt_of_quartic (P - S - β * lam ^ 2 * S ^ 3) (2 * β * lam * S ^ 2) (-β * S) 0 0 θ
    (fun t ↦ by simp only [salinityField_apply]; ring) (by ring)

/-- Value of the partial derivative of `salinityField` with respect to $\theta$. -/
lemma deriv_theta_salinityField (β lam θ P S : ℝ) :
    deriv (fun θ' ↦ salinityField β lam θ' P S) θ = -2 * β * S * (θ - lam * S) :=
  (hasDerivAt_theta_salinityField β lam θ P S).deriv

/-- Partial derivative $\frac{\partial f}{\partial P} = 1$ of `salinityField` with respect to the
freshwater flux parameter $P$. -/
lemma hasDerivAt_P_salinityField (β lam θ P S : ℝ) :
    HasDerivAt (fun P' ↦ salinityField β lam θ P' S) 1 P :=
  hasDerivAt_of_quartic (-S * (1 + β * (θ - lam * S) ^ 2)) 1 0 0 0 P
    (fun t ↦ by simp only [salinityField_apply]; ring) (by ring)

/-- Value of the partial derivative of `salinityField` with respect to $P$. -/
lemma deriv_P_salinityField (β lam θ P S : ℝ) :
    deriv (fun P' ↦ salinityField β lam θ P' S) P = 1 :=
  (hasDerivAt_P_salinityField β lam θ P S).deriv

/-- Quartic Lyapunov potential
$U(S) = \frac{1 + \beta \theta^2}{2} S^2 - \frac{2}{3} \beta \lambda \theta S^3 +
\frac{\beta \lambda^2}{4} S^4 - P S$ for the two-parameter reduced salinity dynamics, satisfying
$-U'(S) = f(S, \theta, P)$. -/
def salinityPotential (β lam θ P S : ℝ) : ℝ :=
  (1 + β * θ ^ 2) * S ^ 2 / 2 - 2 / 3 * β * lam * θ * S ^ 3 +
    β * lam ^ 2 * S ^ 4 / 4 - P * S

lemma salinityPotential_def (β lam θ P S : ℝ) :
    salinityPotential β lam θ P S =
      (1 + β * θ ^ 2) * S ^ 2 / 2 - 2 / 3 * β * lam * θ * S ^ 3 +
        β * lam ^ 2 * S ^ 4 / 4 - P * S := by rfl

@[simp, grind =]
lemma salinityPotential_apply (β lam θ P S : ℝ) :
    salinityPotential β lam θ P S =
      (1 + β * θ ^ 2) * S ^ 2 / 2 - 2 / 3 * β * lam * θ * S ^ 3 +
        β * lam ^ 2 * S ^ 4 / 4 - P * S := by rfl

/-- Specializing `salinityPotential` to $\beta = \mu^2$, $\lambda = 1$, and $\theta = 1$ recovers
`cessiPotential`. -/
lemma salinityPotential_one_one (μ p y : ℝ) :
    salinityPotential (μ ^ 2) 1 1 p y = cessiPotential μ p y := by
  simp only [salinityPotential_apply, cessiPotential_apply]; ring

/-- Smoothness of `salinityPotential` with respect to $S$. -/
lemma contDiff_salinityPotential (β lam θ P : ℝ) :
    ContDiff ℝ ⊤ (salinityPotential β lam θ P) := by
  change ContDiff ℝ ⊤ (fun S : ℝ ↦
    (1 + β * θ ^ 2) * S ^ 2 / 2 - 2 / 3 * β * lam * θ * S ^ 3 + β * lam ^ 2 * S ^ 4 / 4 - P * S)
  fun_prop

/-- Gradient-system identity $U'(S) = -f(S, \theta, P)$ for `salinityPotential`. -/
lemma hasDerivAt_salinityPotential (β lam θ P S : ℝ) :
    HasDerivAt (salinityPotential β lam θ P) (-salinityField β lam θ P S) S :=
  hasDerivAt_of_quartic 0 (-P) ((1 + β * θ ^ 2) / 2) (-2 / 3 * β * lam * θ) (β * lam ^ 2 / 4) S
    (fun t ↦ by simp only [salinityPotential_apply]; ring)
    (by simp only [salinityField_apply]; ring)

@[simp, grind =]
lemma deriv_salinityPotential (β lam θ P S : ℝ) :
    deriv (salinityPotential β lam θ P) S = -salinityField β lam θ P S :=
  (hasDerivAt_salinityPotential β lam θ P S).deriv

/-- Second derivative $U''(S) = \beta \theta^2 - 4 \beta \lambda S \theta +
(1 + 3 \beta \lambda^2 S^2) = -\frac{\partial f}{\partial S}$ of `salinityPotential`. -/
@[simp, grind =]
lemma deriv_deriv_salinityPotential (β lam θ P S : ℝ) :
    deriv (deriv (salinityPotential β lam θ P)) S =
      β * θ ^ 2 - 4 * β * lam * S * θ + (1 + 3 * β * lam ^ 2 * S ^ 2) := by
  have hfun : deriv (salinityPotential β lam θ P) = fun t ↦ -salinityField β lam θ P t :=
    funext (deriv_salinityPotential β lam θ P)
  rw [hfun]
  exact (hasDerivAt_of_quartic (-P) (1 + β * θ ^ 2) (-2 * β * lam * θ) (β * lam ^ 2) 0 S
    (fun t ↦ by simp only [salinityField_apply]; ring) (by ring)).deriv

/-- Curvature $U''(S)$ of `salinityPotential` equals the negative state derivative of
`salinityField`. -/
lemma deriv_deriv_salinityPotential_eq_neg_deriv (β lam θ P S : ℝ) :
    deriv (deriv (salinityPotential β lam θ P)) S = -deriv (salinityField β lam θ P) S := by
  rw [deriv_deriv_salinityPotential, deriv_salinityField]; ring

/-! ### Tschirnhaus coordinates, depressed dynamics, discriminant, fold curves, and cusp point -/

/-- Literal coordinate formula $s_{\mathrm{paper}} = S + \frac{2 \theta}{3 \lambda}$ displayed in
the Tschirnhaus transformation lemma statement. -/
def tschirnhausPaperCoord (lam θ S : ℝ) : ℝ := S + 2 * θ / (3 * lam)

lemma tschirnhausPaperCoord_def (lam θ S : ℝ) :
    tschirnhausPaperCoord lam θ S = S + 2 * θ / (3 * lam) := by rfl

@[simp, grind =]
lemma tschirnhausPaperCoord_apply (lam θ S : ℝ) :
    tschirnhausPaperCoord lam θ S = S + 2 * θ / (3 * lam) := by rfl

/-- Sign-corrected Tschirnhaus coordinate $s = S - \frac{2 \theta}{3 \lambda}$ inverse to
$S = s + \frac{2 \theta}{3 \lambda}$, eliminating the quadratic term of `salinityField` when
$\lambda \neq 0$. -/
def tschirnhausCoord (lam θ S : ℝ) : ℝ := S - 2 * θ / (3 * lam)

lemma tschirnhausCoord_def (lam θ S : ℝ) :
    tschirnhausCoord lam θ S = S - 2 * θ / (3 * lam) := by rfl

@[simp, grind =]
lemma tschirnhausCoord_apply (lam θ S : ℝ) :
    tschirnhausCoord lam θ S = S - 2 * θ / (3 * lam) := by rfl

/-- Inverse Tschirnhaus shift $S = s + \frac{2 \theta}{3 \lambda}$ mapping the depressed coordinate
$s$ back to the physical salinity difference $S = \Delta S$. -/
def unshiftedSalinity (lam θ s : ℝ) : ℝ := s + 2 * θ / (3 * lam)

lemma unshiftedSalinity_def (lam θ s : ℝ) :
    unshiftedSalinity lam θ s = s + 2 * θ / (3 * lam) := by rfl

@[simp, grind =]
lemma unshiftedSalinity_apply (lam θ s : ℝ) :
    unshiftedSalinity lam θ s = s + 2 * θ / (3 * lam) := by rfl

/-- Left-inverse identity `unshiftedSalinity lam θ (tschirnhausCoord lam θ S) = S`. -/
lemma unshiftedSalinity_tschirnhausCoord (lam θ S : ℝ) :
    unshiftedSalinity lam θ (tschirnhausCoord lam θ S) = S := by simp

/-- Right-inverse identity `tschirnhausCoord lam θ (unshiftedSalinity lam θ s) = s`. -/
lemma tschirnhausCoord_unshiftedSalinity (lam θ s : ℝ) :
    tschirnhausCoord lam θ (unshiftedSalinity lam θ s) = s := by simp

/-- Bundled Tschirnhaus translation equivalence $S \mapsto S - \frac{2 \theta}{3 \lambda}$ on
$\mathbb{R}$, with inverse $s \mapsto s + \frac{2 \theta}{3 \lambda}$. -/
def tschirnhausEquiv (lam θ : ℝ) : ℝ ≃ ℝ := Equiv.subRight (2 * θ / (3 * lam))

lemma tschirnhausEquiv_def (lam θ : ℝ) :
    tschirnhausEquiv lam θ = Equiv.subRight (2 * θ / (3 * lam)) := by rfl

@[simp, grind =]
lemma tschirnhausEquiv_apply (lam θ S : ℝ) :
    tschirnhausEquiv lam θ S = S - 2 * θ / (3 * lam) := by rfl

@[simp, grind =]
lemma tschirnhausEquiv_symm_apply (lam θ s : ℝ) :
    (tschirnhausEquiv lam θ).symm s = s + 2 * θ / (3 * lam) := by rfl

/-- Coercion of `tschirnhausEquiv` agrees with `tschirnhausCoord`. -/
lemma coe_tschirnhausEquiv (lam θ : ℝ) :
    ⇑(tschirnhausEquiv lam θ) = tschirnhausCoord lam θ := by rfl

/-- Coercion of `(tschirnhausEquiv lam θ).symm` agrees with `unshiftedSalinity`. -/
lemma coe_tschirnhausEquiv_symm (lam θ : ℝ) :
    ⇑(tschirnhausEquiv lam θ).symm = unshiftedSalinity lam θ := by rfl

/-- Linear coefficient $r(\theta) = \frac{\beta \theta^2}{3} - 1$ of the depressed cubic salinity
vector field. -/
def depressedLinearCoeff (β θ : ℝ) : ℝ := β * θ ^ 2 / 3 - 1

lemma depressedLinearCoeff_def (β θ : ℝ) : depressedLinearCoeff β θ = β * θ ^ 2 / 3 - 1 := by rfl

@[simp, grind =]
lemma depressedLinearCoeff_apply (β θ : ℝ) : depressedLinearCoeff β θ = β * θ ^ 2 / 3 - 1 := by rfl

/-- Evenness $r(-\theta) = r(\theta)$ of `depressedLinearCoeff`. -/
lemma depressedLinearCoeff_neg (β θ : ℝ) : depressedLinearCoeff β (-θ) = depressedLinearCoeff β θ :=
  by simp

/-- Constant (asymmetry) coefficient $h(\theta, P) = P - \frac{2 \theta}{3 \lambda} -
\frac{2 \beta \theta^3}{27 \lambda}$ of the depressed cubic salinity vector field. -/
def depressedConstCoeff (β lam θ P : ℝ) : ℝ := P - 2 * θ / (3 * lam) - 2 * β * θ ^ 3 / (27 * lam)

lemma depressedConstCoeff_def (β lam θ P : ℝ) :
    depressedConstCoeff β lam θ P = P - 2 * θ / (3 * lam) - 2 * β * θ ^ 3 / (27 * lam) := by rfl

@[simp, grind =]
lemma depressedConstCoeff_apply (β lam θ P : ℝ) :
    depressedConstCoeff β lam θ P = P - 2 * θ / (3 * lam) - 2 * β * θ ^ 3 / (27 * lam) := by rfl

/-- Oddness $h(-\theta, -P) = -h(\theta, P)$ of `depressedConstCoeff`. -/
lemma depressedConstCoeff_neg (β lam θ P : ℝ) :
    depressedConstCoeff β lam (-θ) (-P) = -depressedConstCoeff β lam θ P := by
  simp only [depressedConstCoeff_apply]; ring

/-- Depressed cubic salinity vector field $\dot s = h(\theta, P) + r(\theta) s - \beta \lambda^2
s^3$ in the Tschirnhaus variable $s = \Delta S - \frac{2 \theta}{3 \lambda}$. -/
def depressedSalinityField (β lam θ P s : ℝ) : ℝ :=
  depressedConstCoeff β lam θ P + depressedLinearCoeff β θ * s - β * lam ^ 2 * s ^ 3

lemma depressedSalinityField_def (β lam θ P s : ℝ) :
    depressedSalinityField β lam θ P s =
      depressedConstCoeff β lam θ P + depressedLinearCoeff β θ * s - β * lam ^ 2 * s ^ 3 := by rfl

@[simp, grind =]
lemma depressedSalinityField_apply (β lam θ P s : ℝ) :
    depressedSalinityField β lam θ P s =
      depressedConstCoeff β lam θ P + depressedLinearCoeff β θ * s - β * lam ^ 2 * s ^ 3 := by rfl

/-- Odd equivariance of `depressedSalinityField` under simultaneous sign reversal of
$(\theta, P, s)$. -/
lemma depressedSalinityField_neg (β lam θ P s : ℝ) :
    depressedSalinityField β lam (-θ) (-P) (-s) = -depressedSalinityField β lam θ P s := by
  simp only [depressedSalinityField_apply, depressedConstCoeff_apply, depressedLinearCoeff_apply]
  ring

/-- For $\lambda \neq 0$, substituting $S = s + \frac{2 \theta}{3 \lambda}$ into `salinityField`
yields the depressed cubic vector field `depressedSalinityField`. -/
lemma salinityField_unshiftedSalinity {lam : ℝ} (hlam : lam ≠ 0) (β θ P s : ℝ) :
    salinityField β lam θ P (unshiftedSalinity lam θ s) = depressedSalinityField β lam θ P s := by
  simp only [salinityField_apply, unshiftedSalinity_apply, depressedSalinityField_apply,
    depressedConstCoeff_apply, depressedLinearCoeff_apply]
  field_simp
  ring

/-- For $\lambda \neq 0$, evaluating `depressedSalinityField` at the Tschirnhaus coordinate
$s = S - \frac{2 \theta}{3 \lambda}$ recovers `salinityField`. -/
lemma depressedSalinityField_tschirnhausCoord {lam : ℝ} (hlam : lam ≠ 0) (β θ P S : ℝ) :
    depressedSalinityField β lam θ P (tschirnhausCoord lam θ S) = salinityField β lam θ P S := by
  rw [← salinityField_unshiftedSalinity hlam, unshiftedSalinity_tschirnhausCoord]

/-- Joint $C^\infty$ smoothness of `depressedSalinityField` in $(\theta, P, s) \in \mathbb{R}
\times (\mathbb{R} \times \mathbb{R})$. -/
lemma contDiff_depressedSalinityField (β lam : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ depressedSalinityField β lam q.1 q.2.1 q.2.2) := by
  change ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦
    (q.2.1 - 2 * q.1 / (3 * lam) - 2 * β * q.1 ^ 3 / (27 * lam)) +
      (β * q.1 ^ 2 / 3 - 1) * q.2.2 - β * lam ^ 2 * q.2.2 ^ 3)
  fun_prop

/-- First derivative $r(\theta) - 3 \beta \lambda^2 s^2$ of `depressedSalinityField` with respect
to $s$. -/
lemma hasDerivAt_depressedSalinityField (β lam θ P s : ℝ) :
    HasDerivAt (depressedSalinityField β lam θ P)
      (depressedLinearCoeff β θ - 3 * β * lam ^ 2 * s ^ 2) s :=
  hasDerivAt_of_quartic (depressedConstCoeff β lam θ P) (depressedLinearCoeff β θ) 0
    (-β * lam ^ 2) 0 s
    (fun t ↦ by simp only [depressedSalinityField_apply, depressedConstCoeff_apply,
      depressedLinearCoeff_apply]; ring)
    (by simp only [depressedLinearCoeff_apply]; ring)

@[simp, grind =]
lemma deriv_depressedSalinityField (β lam θ P s : ℝ) :
    deriv (depressedSalinityField β lam θ P) s =
      depressedLinearCoeff β θ - 3 * β * lam ^ 2 * s ^ 2 :=
  (hasDerivAt_depressedSalinityField β lam θ P s).deriv

/-- Second derivative $-6 \beta \lambda^2 s$ of `depressedSalinityField` with respect to $s$. -/
@[simp, grind =]
lemma deriv_deriv_depressedSalinityField (β lam θ P s : ℝ) :
    deriv (deriv (depressedSalinityField β lam θ P)) s = -6 * β * lam ^ 2 * s := by
  have hfun : deriv (depressedSalinityField β lam θ P) =
      fun t ↦ depressedLinearCoeff β θ - 3 * β * lam ^ 2 * t ^ 2 :=
    funext (deriv_depressedSalinityField β lam θ P)
  rw [hfun]
  exact (hasDerivAt_of_quartic (depressedLinearCoeff β θ) 0 (-3 * β * lam ^ 2) 0 0 s
    (fun t ↦ by ring) (by ring)).deriv

/-- Cubic discriminant $\Delta(\theta, P) = 4 (r(\theta) / (\beta \lambda^2))^3 -
27 (h(\theta, P) / (\beta \lambda^2))^2$ of the monic normalization $s^3 -
\frac{r(\theta)}{\beta \lambda^2} s - \frac{h(\theta, P)}{\beta \lambda^2} = 0$ of
`depressedSalinityField` for $\beta \neq 0$ and $\lambda \neq 0$. -/
def salinityDiscriminant (β lam θ P : ℝ) : ℝ :=
  4 * (depressedLinearCoeff β θ / (β * lam ^ 2)) ^ 3 -
    27 * (depressedConstCoeff β lam θ P / (β * lam ^ 2)) ^ 2

lemma salinityDiscriminant_def (β lam θ P : ℝ) :
    salinityDiscriminant β lam θ P =
      4 * (depressedLinearCoeff β θ / (β * lam ^ 2)) ^ 3 -
        27 * (depressedConstCoeff β lam θ P / (β * lam ^ 2)) ^ 2 := by rfl

@[simp, grind =]
lemma salinityDiscriminant_apply (β lam θ P : ℝ) :
    salinityDiscriminant β lam θ P =
      4 * (depressedLinearCoeff β θ / (β * lam ^ 2)) ^ 3 -
        27 * (depressedConstCoeff β lam θ P / (β * lam ^ 2)) ^ 2 := by rfl

/-- Invariance $\Delta(-\theta, -P) = \Delta(\theta, P)$ of `salinityDiscriminant` under joint sign
reversal of $(\theta, P)$. -/
lemma salinityDiscriminant_neg (β lam θ P : ℝ) :
    salinityDiscriminant β lam (-θ) (-P) = salinityDiscriminant β lam θ P := by
  simp only [salinityDiscriminant_apply, depressedLinearCoeff_apply, depressedConstCoeff_apply]
  ring

/-- Joint $C^\infty$ smoothness of `salinityDiscriminant` in $(\theta, P) \in \mathbb{R} \times
\mathbb{R}$. -/
lemma contDiff_salinityDiscriminant (β lam : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ salinityDiscriminant β lam q.1 q.2) := by
  change ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦
    4 * ((β * q.1 ^ 2 / 3 - 1) / (β * lam ^ 2)) ^ 3 -
      27 * ((q.2 - 2 * q.1 / (3 * lam) - 2 * β * q.1 ^ 3 / (27 * lam)) / (β * lam ^ 2)) ^ 2)
  fun_prop

/-- Lower fold curve $P_-(\theta) = \frac{2 \theta}{3 \lambda} + \frac{2 \beta \theta^3}{27 \lambda}
- \frac{2 \sqrt{r(\theta)}^3}{3 \lambda \sqrt{3 \beta}}$ bounding the bistable pleat in the regime
$\beta > 0$, $\lambda \neq 0$, and $r(\theta) = \beta \theta^2 / 3 - 1 \ge 0$. -/
def lowerFoldFlux (β lam θ : ℝ) : ℝ :=
  2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) -
    2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))

lemma lowerFoldFlux_def (β lam θ : ℝ) :
    lowerFoldFlux β lam θ =
      2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) -
        2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) := by rfl

@[simp, grind =]
lemma lowerFoldFlux_apply (β lam θ : ℝ) :
    lowerFoldFlux β lam θ =
      2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) -
        2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) := by rfl

/-- Upper fold curve $P_+(\theta) = \frac{2 \theta}{3 \lambda} + \frac{2 \beta \theta^3}{27 \lambda}
+ \frac{2 \sqrt{r(\theta)}^3}{3 \lambda \sqrt{3 \beta}}$ bounding the bistable pleat in the regime
$\beta > 0$, $\lambda \neq 0$, and $r(\theta) = \beta \theta^2 / 3 - 1 \ge 0$. -/
def upperFoldFlux (β lam θ : ℝ) : ℝ :=
  2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) +
    2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))

lemma upperFoldFlux_def (β lam θ : ℝ) :
    upperFoldFlux β lam θ =
      2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) +
        2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) := by rfl

@[simp, grind =]
lemma upperFoldFlux_apply (β lam θ : ℝ) :
    upperFoldFlux β lam θ =
      2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) +
        2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) := by rfl

/-- Reflection symmetry $P_-(-\theta) = -P_+(\theta)$ exchanging the lower and upper fold curves. -/
lemma lowerFoldFlux_neg (β lam θ : ℝ) : lowerFoldFlux β lam (-θ) = -upperFoldFlux β lam θ := by
  rw [lowerFoldFlux_def, upperFoldFlux_def, depressedLinearCoeff_neg]; ring

/-- Reflection symmetry $P_+(-\theta) = -P_-(\theta)$ exchanging the upper and lower fold curves. -/
lemma upperFoldFlux_neg (β lam θ : ℝ) : upperFoldFlux β lam (-θ) = -lowerFoldFlux β lam θ := by
  rw [upperFoldFlux_def, lowerFoldFlux_def, depressedLinearCoeff_neg]; ring

/-- Value of $h(\theta, P_-(\theta))$ along the lower fold curve. -/
lemma depressedConstCoeff_lowerFoldFlux (β lam θ : ℝ) :
    depressedConstCoeff β lam θ (lowerFoldFlux β lam θ) =
      -(2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β))) := by
  simp only [depressedConstCoeff_apply, lowerFoldFlux_apply]; ring

/-- Value of $h(\theta, P_+(\theta))$ along the upper fold curve. -/
lemma depressedConstCoeff_upperFoldFlux (β lam θ : ℝ) :
    depressedConstCoeff β lam θ (upperFoldFlux β lam θ) =
      2 * Real.sqrt (depressedLinearCoeff β θ) ^ 3 / (3 * lam * Real.sqrt (3 * β)) := by
  simp only [depressedConstCoeff_apply, upperFoldFlux_apply]; ring

/-- Critical thermal contrast $\theta_{\mathrm{cusp}} = \sqrt{3 / \beta}$ of the positive-branch
cusp singularity for $\beta > 0$. -/
def cuspTheta (β : ℝ) : ℝ := Real.sqrt (3 / β)

lemma cuspTheta_def (β : ℝ) : cuspTheta β = Real.sqrt (3 / β) := by rfl

@[simp, grind =]
lemma cuspTheta_apply (β : ℝ) : cuspTheta β = Real.sqrt (3 / β) := by rfl

/-- Algebraic product identity $\theta_{\mathrm{cusp}} \sqrt{3 \beta} = 3$ for $\beta > 0$. -/
lemma cuspTheta_mul_sqrt {β : ℝ} (hβ : 0 < β) : cuspTheta β * Real.sqrt (3 * β) = 3 := by
  have h0 : 0 ≤ 3 / β := by positivity
  rw [cuspTheta_def, ← Real.sqrt_mul h0 (3 * β)]
  have hmul : 3 / β * (3 * β) = 3 ^ 2 := by field_simp
  rw [hmul, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]

/-- For $\beta > 0$, the depressed linear coefficient $r(\theta)$ vanishes at `cuspTheta β`. -/
lemma depressedLinearCoeff_cuspTheta {β : ℝ} (hβ : 0 < β) :
    depressedLinearCoeff β (cuspTheta β) = 0 := by
  have hpos : 0 ≤ 3 / β := by positivity
  simp only [depressedLinearCoeff_apply, cuspTheta_apply, Real.sq_sqrt hpos]
  field_simp
  ring

/-- Critical freshwater forcing $P_{\mathrm{cusp}} = \frac{8}{3 \lambda \sqrt{3 \beta}}$ of the
positive-branch cusp singularity for $\beta > 0$ and $\lambda \neq 0$. -/
def cuspFlux (β lam : ℝ) : ℝ := 8 / (3 * lam * Real.sqrt (3 * β))

lemma cuspFlux_def (β lam : ℝ) : cuspFlux β lam = 8 / (3 * lam * Real.sqrt (3 * β)) := by rfl

@[simp, grind =]
lemma cuspFlux_apply (β lam : ℝ) : cuspFlux β lam = 8 / (3 * lam * Real.sqrt (3 * β)) := by rfl

/-- Critical salinity difference $S_c = \frac{2}{\lambda \sqrt{3 \beta}}$ at the positive-branch
cusp singularity for $\beta > 0$ and $\lambda \neq 0$. -/
def cuspSalinity (β lam : ℝ) : ℝ := 2 / (lam * Real.sqrt (3 * β))

lemma cuspSalinity_def (β lam : ℝ) : cuspSalinity β lam = 2 / (lam * Real.sqrt (3 * β)) := by rfl

@[simp, grind =]
lemma cuspSalinity_apply (β lam : ℝ) : cuspSalinity β lam = 2 / (lam * Real.sqrt (3 * β)) := by rfl

/-- At the positive-branch cusp point, $S_c = \frac{2 \theta_{\mathrm{cusp}}}{3 \lambda}$ for
$\beta > 0$ and $\lambda \neq 0$. -/
lemma cuspSalinity_eq_two_mul_cuspTheta_div {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    cuspSalinity β lam = 2 * cuspTheta β / (3 * lam) := by
  have hsqrt : Real.sqrt (3 * β) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [cuspSalinity_def]
  calc
    2 / (lam * Real.sqrt (3 * β)) = 2 * 3 / (3 * lam * Real.sqrt (3 * β)) := by field_simp
    _ = 2 * (cuspTheta β * Real.sqrt (3 * β)) / (3 * lam * Real.sqrt (3 * β)) := by
      rw [cuspTheta_mul_sqrt hβ]
    _ = 2 * cuspTheta β / (3 * lam) := by field_simp

/-- At the positive-branch cusp point $(\theta_{\mathrm{cusp}}, S_c)$ with $\beta > 0$ and
$\lambda \neq 0$, the Tschirnhaus coordinate $s = S_c - \frac{2 \theta_{\mathrm{cusp}}}{3 \lambda}$
vanishes. -/
lemma tschirnhausCoord_cusp {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    tschirnhausCoord lam (cuspTheta β) (cuspSalinity β lam) = 0 := by
  rw [tschirnhausCoord_def, cuspSalinity_eq_two_mul_cuspTheta_div hβ hlam, sub_self]

/-- Polynomial expansion $P_{\mathrm{cusp}} = \frac{2 \theta_{\mathrm{cusp}}}{3 \lambda} +
\frac{2 \beta \theta_{\mathrm{cusp}}^3}{27 \lambda}$ for $\beta > 0$ and $\lambda \neq 0$. -/
lemma cuspFlux_eq_sum {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    cuspFlux β lam = 2 * cuspTheta β / (3 * lam) + 2 * β * cuspTheta β ^ 3 / (27 * lam) := by
  have hsqrt : Real.sqrt (3 * β) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hsq : cuspTheta β ^ 2 = 3 / β := Real.sq_sqrt (by positivity)
  have hcube : β * cuspTheta β ^ 3 = 3 * cuspTheta β := by
    calc
      β * cuspTheta β ^ 3 = β * cuspTheta β ^ 2 * cuspTheta β := by ring
      _ = β * (3 / β) * cuspTheta β := by rw [hsq]
      _ = 3 * cuspTheta β := by field_simp
  rw [cuspFlux_def, show 2 * β * cuspTheta β ^ 3 = 2 * (β * cuspTheta β ^ 3) by ring, hcube]
  calc
    8 / (3 * lam * Real.sqrt (3 * β)) = 8 * 3 / (9 * lam * Real.sqrt (3 * β)) := by
      field_simp; ring
    _ = 8 * (cuspTheta β * Real.sqrt (3 * β)) / (9 * lam * Real.sqrt (3 * β)) := by
      rw [cuspTheta_mul_sqrt hβ]
    _ = 8 * cuspTheta β / (9 * lam) := by field_simp
    _ = 2 * cuspTheta β / (3 * lam) + 2 * (3 * cuspTheta β) / (27 * lam) := by ring

/-- At the positive-branch cusp point $(\theta_{\mathrm{cusp}}, P_{\mathrm{cusp}})$ with $\beta > 0$
and $\lambda \neq 0$, the depressed constant coefficient $h(\theta_{\mathrm{cusp}},
P_{\mathrm{cusp}})$ vanishes. -/
lemma depressedConstCoeff_cusp {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    depressedConstCoeff β lam (cuspTheta β) (cuspFlux β lam) = 0 := by
  rw [depressedConstCoeff_def, cuspFlux_eq_sum hβ hlam]; ring

/-- The lower fold curve equals `cuspFlux β lam` at `cuspTheta β` ($\beta > 0$,
$\lambda \neq 0$). -/
lemma lowerFoldFlux_cuspTheta {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    lowerFoldFlux β lam (cuspTheta β) = cuspFlux β lam := by
  rw [lowerFoldFlux_def, depressedLinearCoeff_cuspTheta hβ, Real.sqrt_zero,
    cuspFlux_eq_sum hβ hlam]
  ring

/-- The upper fold curve equals `cuspFlux β lam` at `cuspTheta β` ($\beta > 0$,
$\lambda \neq 0$). -/
lemma upperFoldFlux_cuspTheta {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    upperFoldFlux β lam (cuspTheta β) = cuspFlux β lam := by
  rw [upperFoldFlux_def, depressedLinearCoeff_cuspTheta hβ, Real.sqrt_zero,
    cuspFlux_eq_sum hβ hlam]
  ring

end Papers.arxiv_2602_11542

end

end

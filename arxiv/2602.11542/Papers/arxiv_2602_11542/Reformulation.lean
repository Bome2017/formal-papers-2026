module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmine Noory, "Cusp Bifurcation in
   Conceptual Thermohaline Circulation Model", arXiv:2602.11542 (v2),
   https://arxiv.org/abs/2602.11542. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2602_11542.Defs
import PaperLib.Analysis.ODE.GlobalLipschitzFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling Equivalences, Potential Landscape, Two-Parameter Reformulation, and Fast-Slow Reduction

This module establishes the coordinate-scaling equivalences, gradient-potential dynamics,
two-parameter redimensionalization, critical-manifold reformulation, global forward well-posedness,
and quantitative fast-slow singular-perturbation error bounds for Jasmine Noory,
*Cusp Bifurcation in Conceptual Thermohaline Circulation Model* (`arXiv:2602.11542v2`).

## Main declarations

- **Stommel–Cessi nondimensionalization and trajectory equivalence**:
  - `Papers.arxiv_2602_11542.densityDiff_scale`, `Papers.arxiv_2602_11542.exchangeRate_scale`,
    `Papers.arxiv_2602_11542.stommelCessiField_scale_eq`,
    `Papers.arxiv_2602_11542.cessi2DField_eq_rescaled_stommelCessiField`: pointwise algebraic
    identities connecting `Papers.arxiv_2602_11542.stommelCessiField` and
    `Papers.arxiv_2602_11542.cessi2DField` under $\Delta T = \theta x$,
    $\Delta S = \frac{\alpha_T \theta}{\alpha_S} y$, and $t = t_d t'$.
  - `Papers.arxiv_2602_11542.stommelCessi_hasDerivAt_iff_cessi2D`: exact `HasDerivAt` trajectory
    equivalence between the dimensional Stommel–Cessi box model and Cessi's nondimensional two-box
    ODE.
- **Potential landscape, forcing-sign discrepancy, and repaired gradient flow**:
  - `Papers.arxiv_2602_11542.neg_deriv_cessiPaperPotential_sub_cessi1DField`,
    `Papers.arxiv_2602_11542.neg_deriv_cessiPaperPotential_ne_cessi1DField`,
    `Papers.arxiv_2602_11542.cessiPaperPotential_ne_witness`: verification that the $+ y p$
    forcing sign in `Papers.arxiv_2602_11542.cessiPaperPotential` yields
    $-V_{\mathrm{paper}}'(y) - y' = -2 p \neq 0$ for all $p \neq 0$, instantiated at Cessi's
    positive physical parameters $\mu = \sqrt{31 / 5}$ and $p = 1$.
  - `Papers.arxiv_2602_11542.neg_deriv_cessiPotential_eq_cessi1DField`,
    `Papers.arxiv_2602_11542.cessi1DField_eq_zero_iff_deriv_cessiPotential_eq_zero`,
    `Papers.arxiv_2602_11542.hasDerivAt_cessiPotential_comp_of_solution`,
    `Papers.arxiv_2602_11542.cessiPotential_antitoneOn_of_solution`,
    `Papers.arxiv_2602_11542.deriv_deriv_cessiPotential_pos_iff`,
    `Papers.arxiv_2602_11542.isLocalMin_cessiPotential_of_deriv_deriv_pos`,
    `Papers.arxiv_2602_11542.isLocalMax_cessiPotential_of_deriv_deriv_neg`: gradient-flow
    identity, energy dissipation $\frac{d}{dt'} V(y(t')) = -(y'(t'))^2$, Lyapunov monotonicity,
    curvature-stability equivalence $V''(y) > 0 \iff f'(y) < 0$, and local minimum/maximum
    classification for `Papers.arxiv_2602_11542.cessiPotential`.
- **Two-parameter redimensionalization and critical-manifold reformulation**:
  - `Papers.arxiv_2602_11542.reformulated2DField_eq_scaled_cessi2DField`,
    `Papers.arxiv_2602_11542.cessi2D_hasDerivAt_iff_reformulated2D`: pointwise and `HasDerivAt`
    trajectory equivalence between `Papers.arxiv_2602_11542.cessi2DField` and
    `Papers.arxiv_2602_11542.reformulated2DField` with $\lambda = \alpha_S / \alpha_T$,
    $\beta = q t_d \alpha_T^2 / V$, and $P = (S_0 t_d / H) \bar F$.
  - `Papers.arxiv_2602_11542.salinityField_eq_scaled_cessi1DField`,
    `Papers.arxiv_2602_11542.cessi1D_hasDerivAt_iff_salinityField`,
    `Papers.arxiv_2602_11542.new_stommel_formulation_iff`,
    `Papers.arxiv_2602_11542.new_stommel_formulation_trajectory_iff`: exact critical-manifold
    algebraic and trajectory equivalences between `Papers.arxiv_2602_11542.cessi1DField` at
    $x = 1$ and `Papers.arxiv_2602_11542.salinityField` at $\Delta T = \theta$.
  - `Papers.arxiv_2602_11542.stommelCessi_timeDep_hasDerivAt_iff_cessi2D`,
    `Papers.arxiv_2602_11542.cessi2D_timeDep_hasDerivAt_iff_reformulated2D`: time-dependent
    freshwater-forcing trajectory equivalences between the dimensional Stommel–Cessi system,
    Cessi's nondimensional 2D system, and the two-parameter reformulated 2D system.
  - `Papers.arxiv_2602_11542.neg_deriv_salinityPotential_eq_salinityField`,
    `Papers.arxiv_2602_11542.hasDerivAt_salinityPotential_comp_of_solution`,
    `Papers.arxiv_2602_11542.salinityPotential_antitoneOn_of_solution`,
    `Papers.arxiv_2602_11542.deriv_deriv_salinityPotential_pos_iff`: gradient-flow and dissipation
    identities for `Papers.arxiv_2602_11542.salinityPotential`.
- **Global forward well-posedness and quantitative fast-slow Tikhonov reduction**:
  - `Papers.arxiv_2602_11542.contDiff_reformulated2DField`,
    `Papers.arxiv_2602_11542.abs_salinity_le_max_of_solution`,
    `Papers.arxiv_2602_11542.existsUnique_globalForward_salinityField`,
    `Papers.arxiv_2602_11542.abs_reformulated2D_le_max_of_solution`,
    `Papers.arxiv_2602_11542.existsUnique_globalForward_reformulated2DField`: smoothness, compact
    trapping bounds, and global forward existence and uniqueness on $[0, \infty)$ for both the 1D
    reduced salinity ODE and the 2D reformulated system.
  - `Papers.arxiv_2602_11542.fastSlow_salinity_error_le_div_alpha`,
    `Papers.arxiv_2602_11542.tendsto_fastSlow_salinity_error_zero`,
    `Papers.arxiv_2602_11542.tendsto_sSup_fastSlow_salinity_error_zero`,
    `Papers.arxiv_2602_11542.tendstoUniformlyOn_fastSlow_temperature`: uniform
    $\mathcal{O}(\alpha^{-1})$ slow-salinity error bound $|S_\alpha(t') - S_{\mathrm{red}}(t')| \le
    C / \alpha$ on $[0, T]$, exponential boundary-layer bound $|\Delta T_\alpha(t') - \theta| \le
    |T_0 - \theta| e^{-\alpha t'} + C / \alpha$, and uniform convergence as $\alpha \to \infty$.

## Source correspondence

- Dimensional Stommel–Cessi scaling to nondimensional Cessi equations:
  `\label{Stommel Model}`, `\label{nondimensional Cessi model}`
  (`ex_article.tex`).
- Reduced 1D Cessi ODE and Lyapunov potential landscape:
  `\label{eqn: Cessi orig model}`, `\label{eqn: potential function}` (`ex_article.tex`).
- Two-parameter redimensionalization and critical-manifold reformulation:
  `\label{eqn: cessi change of variables}`,
  `\label{eqn: theorem unnormalized salinity dyanmics}` (`ex_article.tex`), `\label{eqn:cessi
  salinity}` (`ex_supplement.tex`).

## Formalization notes

- In `\label{eqn: potential function}` (`ex_article.tex`), the linear freshwater forcing term is
  displayed with sign $+ y p$ (`Papers.arxiv_2602_11542.cessiPaperPotential`), giving
  $-V_{\mathrm{paper}}'(y) - \mathrm{cessi1DField}(\mu, p, y) = -2 p \neq 0$ whenever $p \neq 0$
  (`Papers.arxiv_2602_11542.neg_deriv_cessiPaperPotential_ne_cessi1DField`,
  `Papers.arxiv_2602_11542.cessiPaperPotential_ne_witness`). The sign-repaired potential
  `Papers.arxiv_2602_11542.cessiPotential` with $- y p$ satisfies
  $-V'(y) = \mathrm{cessi1DField}(\mu, p, y)$
  (`Papers.arxiv_2602_11542.neg_deriv_cessiPotential_eq_cessi1DField`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_11542

open Filter Set
open scoped Topology NNReal

/-! ### Internal derivative projection helpers on `ℝ × ℝ` -/

private lemma hasDerivAt_fst_of {u : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt u v t) :
    HasDerivAt (fun s ↦ (u s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_snd_of {u : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt u v t) :
    HasDerivAt (fun s ↦ (u s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivWithinAt_fst_of {u : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u v s t) :
    HasDerivWithinAt (fun r ↦ (u r).1) v.1 s t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivWithinAt_snd_of {u : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u v s t) :
    HasDerivWithinAt (fun r ↦ (u r).2) v.2 s t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

/-! ### 1. Stommel–Cessi Two-Box Scaling and Trajectory Equivalence -/

/-- Under the Cessi nondimensional scaling $\Delta T = \theta x$ and
$\Delta S = \frac{\alpha_T \theta}{\alpha_S} y$ with $\alpha_S \neq 0$, the linear density contrast
equals $-\alpha_T \theta (x - y)$. -/
theorem densityDiff_scale {αS : ℝ} (hαS : αS ≠ 0) (αT θ x y : ℝ) :
    densityDiff αS αT (αT * θ / αS * y) (θ * x) = -αT * θ * (x - y) := by
  rw [densityDiff_def]; field_simp; ring

/-- Under $\Delta T = \theta x$, $\Delta S = \frac{\alpha_T \theta}{\alpha_S} y$, and
$\mu^2 = \frac{q t_d (\alpha_T \theta)^2}{M}$ with $t_d \neq 0$, $M \neq 0$, and
$\alpha_S \neq 0$, the rescaled exchange rate $t_d Q(\Delta \rho)$ equals
$1 + \mu^2 (x - y)^2$. -/
theorem exchangeRate_scale {td M αS μ : ℝ} (htd : td ≠ 0) (hM : M ≠ 0) (hαS : αS ≠ 0)
    (q αT θ : ℝ) (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / M) (x y : ℝ) :
    td * exchangeRate td M q (densityDiff αS αT (αT * θ / αS * y) (θ * x)) =
      1 + μ ^ 2 * (x - y) ^ 2 := by
  rw [densityDiff_scale hαS, exchangeRate_def, hμ]; field_simp

/-- Pointwise scaling identity expressing the dimensional `stommelCessiField` at
$(\theta x, \frac{\alpha_T \theta}{\alpha_S} y)$ in terms of the nondimensional `cessi2DField`
with $\alpha = t_d / t_r$, $\mu^2 = q t_d (\alpha_T \theta)^2 / M$, and
$p = \frac{\alpha_S S_0 t_d}{\alpha_T \theta H} F$. -/
theorem stommelCessiField_scale_eq {tr td M q αS αT S0 H θ Fval μ p : ℝ}
    (htd : td ≠ 0) (htr : tr ≠ 0) (hM : M ≠ 0) (hH : H ≠ 0)
    (hθ : θ ≠ 0) (hαT : αT ≠ 0) (hαS : αS ≠ 0)
    (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / M)
    (hp : p = αS * S0 * td / (αT * θ * H) * Fval) (x y : ℝ) :
    stommelCessiField tr td M q αS αT S0 H θ Fval (θ * x, αT * θ / αS * y) =
      (θ / td * (cessi2DField (td / tr) μ p (x, y)).1,
       αT * θ / (αS * td) * (cessi2DField (td / tr) μ p (x, y)).2) := by
  apply Prod.ext
  · rw [stommelCessiField_fst, cessi2DField_fst, densityDiff_scale hαS, exchangeRate_def, hμ]
    field_simp
  · rw [stommelCessiField_snd, cessi2DField_snd, densityDiff_scale hαS, exchangeRate_def, hμ, hp]
    field_simp

/-- Inverse pointwise scaling identity expressing `cessi2DField (td / tr) μ p (x, y)` directly as
the dimensionally rescaled `stommelCessiField` evaluated at
$(\theta x, \frac{\alpha_T \theta}{\alpha_S} y)$. -/
theorem cessi2DField_eq_rescaled_stommelCessiField {tr td M q αS αT S0 H θ Fval μ p : ℝ}
    (htd : td ≠ 0) (htr : tr ≠ 0) (hM : M ≠ 0) (hH : H ≠ 0)
    (hθ : θ ≠ 0) (hαT : αT ≠ 0) (hαS : αS ≠ 0)
    (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / M)
    (hp : p = αS * S0 * td / (αT * θ * H) * Fval) (x y : ℝ) :
    cessi2DField (td / tr) μ p (x, y) =
      (td / θ * (stommelCessiField tr td M q αS αT S0 H θ Fval (θ * x, αT * θ / αS * y)).1,
       αS * td / (αT * θ) *
         (stommelCessiField tr td M q αS αT S0 H θ Fval (θ * x, αT * θ / αS * y)).2) := by
  rw [stommelCessiField_scale_eq htd htr hM hH hθ hαT hαS hμ hp]
  apply Prod.ext <;> field_simp

/-- Trajectory equivalence between the dimensional Stommel–Cessi two-box ODE and the
nondimensional Cessi two-box ODE: a curve $t \mapsto (\Delta T(t), \Delta S(t))$ satisfies the
dimensional system at $t = t_d t'$ if and only if
$t' \mapsto (\Delta T(t_d t') / \theta,\, \alpha_S \Delta S(t_d t') / (\alpha_T \theta))$
satisfies `cessi2DField (td / tr) μ p` at $t'$. -/
theorem stommelCessi_hasDerivAt_iff_cessi2D {tr td M q αS αT S0 H θ Fval μ p : ℝ}
    (htd : td ≠ 0) (htr : tr ≠ 0) (hM : M ≠ 0) (hH : H ≠ 0)
    (hθ : θ ≠ 0) (hαT : αT ≠ 0) (hαS : αS ≠ 0)
    (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / M)
    (hp : p = αS * S0 * td / (αT * θ * H) * Fval)
    (ΔT ΔS : ℝ → ℝ) (t' : ℝ) :
    HasDerivAt (fun t ↦ (ΔT t, ΔS t))
      (stommelCessiField tr td M q αS αT S0 H θ Fval (ΔT (td * t'), ΔS (td * t'))) (td * t') ↔
    HasDerivAt (fun τ ↦ (ΔT (td * τ) / θ, αS * ΔS (td * τ) / (αT * θ)))
      (cessi2DField (td / tr) μ p (ΔT (td * t') / θ, αS * ΔS (td * t') / (αT * θ))) t' := by
  let x₀ : ℝ := ΔT (td * t') / θ
  let y₀ : ℝ := αS * ΔS (td * t') / (αT * θ)
  have hx₀ : θ * x₀ = ΔT (td * t') := by dsimp [x₀]; field_simp
  have hy₀ : αT * θ / αS * y₀ = ΔS (td * t') := by dsimp [y₀]; field_simp
  constructor
  · intro h
    let v := stommelCessiField tr td M q αS αT S0 H θ Fval (ΔT (td * t'), ΔS (td * t'))
    have h1 : HasDerivAt ΔT v.1 (td * t') := hasDerivAt_fst_of h
    have h2 : HasDerivAt ΔS v.2 (td * t') := hasDerivAt_snd_of h
    have hlin : HasDerivAt (fun τ : ℝ ↦ td * τ) td t' := by
      simpa using (hasDerivAt_id t').const_mul td
    have hx_d : HasDerivAt (fun τ ↦ ΔT (td * τ) / θ) (td / θ * v.1) t' :=
      ((h1.comp t' hlin).div_const θ).congr_deriv (by ring)
    have hy_d : HasDerivAt (fun τ ↦ αS * ΔS (td * τ) / (αT * θ)) (αS * td / (αT * θ) * v.2) t' :=
      (((h2.comp t' hlin).const_mul αS).div_const (αT * θ)).congr_deriv (by ring)
    rw [cessi2DField_eq_rescaled_stommelCessiField htd htr hM hH hθ hαT hαS hμ hp x₀ y₀, hx₀, hy₀]
    exact hx_d.prodMk hy_d
  · intro h
    let w := cessi2DField (td / tr) μ p (x₀, y₀)
    have h1 : HasDerivAt (fun τ ↦ ΔT (td * τ) / θ) w.1 t' := hasDerivAt_fst_of h
    have h2 : HasDerivAt (fun τ ↦ αS * ΔS (td * τ) / (αT * θ)) w.2 t' := hasDerivAt_snd_of h
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / td) (1 / td) (td * t') := by
      simpa using (hasDerivAt_id (td * t')).div_const td
    rw [← mul_div_cancel_left₀ t' htd] at h1 h2
    have hT_d : HasDerivAt ΔT (θ / td * w.1) (td * t') := by
      have hc0 := HasDerivAt.comp (td * t') h1 hdiv
      have hc : HasDerivAt (fun t ↦ θ * (ΔT (td * (t / td)) / θ)) (θ / td * w.1) (td * t') :=
        (hc0.const_mul θ).congr_deriv (by ring)
      have hfn : (fun t ↦ θ * (ΔT (td * (t / td)) / θ)) = ΔT := by
        ext t; rw [mul_div_cancel₀ t htd]; field_simp
      rwa [hfn] at hc
    have hS_d : HasDerivAt ΔS (αT * θ / (αS * td) * w.2) (td * t') := by
      have hc0 := HasDerivAt.comp (td * t') h2 hdiv
      have hc : HasDerivAt (fun t ↦ αT * θ / αS * (αS * ΔS (td * (t / td)) / (αT * θ)))
          (αT * θ / (αS * td) * w.2) (td * t') :=
        (hc0.const_mul (αT * θ / αS)).congr_deriv (by ring)
      have hfn : (fun t ↦ αT * θ / αS * (αS * ΔS (td * (t / td)) / (αT * θ))) = ΔS := by
        ext t; rw [mul_div_cancel₀ t htd]; field_simp
      rwa [hfn] at hc
    rw [← hx₀, ← hy₀, stommelCessiField_scale_eq htd htr hM hH hθ hαT hαS hμ hp x₀ y₀]
    exact hT_d.prodMk hS_d

/-! ### 2. Potential Landscape, Sign-Discrepancy Disproof, and Repaired Gradient Flow -/

/-- Exact discrepancy between the negative derivative of `cessiPaperPotential` (which carries
$+ y p$) and `cessi1DField`: $-V_{\mathrm{paper}}'(y) - \mathrm{cessi1DField}(\mu, p, y) = -2 p$. -/
theorem neg_deriv_cessiPaperPotential_sub_cessi1DField (μ p y : ℝ) :
    -deriv (cessiPaperPotential μ p) y - cessi1DField μ p y = -2 * p := by
  rw [deriv_cessiPaperPotential, cessi1DField_def]; ring

/-- For any nonzero dimensionless freshwater forcing $p \neq 0$ and every $(\mu, y) \in \mathbb{R}
\times \mathbb{R}$, the literal potential `cessiPaperPotential` fails the gradient relation
$-V'(y) = \mathrm{cessi1DField}(\mu, p, y)$. -/
theorem neg_deriv_cessiPaperPotential_ne_cessi1DField {p : ℝ} (hp : p ≠ 0) (μ y : ℝ) :
    -deriv (cessiPaperPotential μ p) y ≠ cessi1DField μ p y := by
  intro h
  have hsub := neg_deriv_cessiPaperPotential_sub_cessi1DField μ p y
  rw [h, sub_self] at hsub
  exact hp (by linarith)

/-- Concrete positive-parameter counterexample at Cessi's physical parameter estimates
$\mu = \sqrt{31 / 5} > 0$ ($\mu^2 = 6.2$) and $p = 1 > 0$, certifying that
$-V_{\mathrm{paper}}'(y) \neq \mathrm{cessi1DField}(\mu, p, y)$ for every $y \in \mathbb{R}$. -/
theorem cessiPaperPotential_ne_witness :
    0 < Real.sqrt (31 / 5) ∧ (0 : ℝ) < 1 ∧
      ∀ y : ℝ,
        -deriv (cessiPaperPotential (Real.sqrt (31 / 5)) 1) y ≠
          cessi1DField (Real.sqrt (31 / 5)) 1 y :=
  ⟨Real.sqrt_pos.mpr (by norm_num), zero_lt_one,
    neg_deriv_cessiPaperPotential_ne_cessi1DField one_ne_zero (Real.sqrt (31 / 5))⟩

/-- Gradient-flow identity $-V'(y) = \mathrm{cessi1DField}(\mu, p, y)$ for the sign-corrected
quartic potential `cessiPotential`. -/
theorem neg_deriv_cessiPotential_eq_cessi1DField (μ p y : ℝ) :
    -deriv (cessiPotential μ p) y = cessi1DField μ p y := by
  rw [deriv_cessiPotential, neg_neg]

/-- Equilibria of `cessi1DField μ p` coincide with critical points of `cessiPotential μ p`. -/
theorem cessi1DField_eq_zero_iff_deriv_cessiPotential_eq_zero (μ p y : ℝ) :
    cessi1DField μ p y = 0 ↔ deriv (cessiPotential μ p) y = 0 := by
  rw [← neg_deriv_cessiPotential_eq_cessi1DField, neg_eq_zero]

/-- Energy dissipation identity along any `HasDerivAt` trajectory of `cessi1DField`:
$\frac{d}{dt} V(y(t)) = -(\mathrm{cessi1DField}(\mu, p, y(t)))^2$. -/
theorem hasDerivAt_cessiPotential_comp_of_solution {μ p : ℝ} {y : ℝ → ℝ} {t : ℝ}
    (hy : HasDerivAt y (cessi1DField μ p (y t)) t) :
    HasDerivAt (fun s ↦ cessiPotential μ p (y s)) (-(cessi1DField μ p (y t)) ^ 2) t :=
  ((hasDerivAt_cessiPotential μ p (y t)).comp t hy).congr_deriv (by ring)

/-- On any convex time set $I \subseteq \mathbb{R}$, the Lyapunov potential
$t \mapsto V(y(t))$ is nonincreasing along any `HasDerivAt` solution of `cessi1DField`. -/
theorem cessiPotential_antitoneOn_of_solution {μ p : ℝ} {y : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hy : ∀ t ∈ I, HasDerivAt y (cessi1DField μ p (y t)) t) :
    AntitoneOn (fun t ↦ cessiPotential μ p (y t)) I := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hI
    (f' := fun t ↦ -(cessi1DField μ p (y t)) ^ 2) ?_ ?_ (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))
  · exact fun t ht ↦
      (hasDerivAt_cessiPotential_comp_of_solution (hy t ht)).continuousAt.continuousWithinAt
  · exact fun t ht ↦
      (hasDerivAt_cessiPotential_comp_of_solution (hy t (interior_subset ht))).hasDerivWithinAt

/-- Positive curvature $V''(y) > 0$ of `cessiPotential` holds if and only if the state derivative
of `cessi1DField` is strictly negative (linear asymptotic stability at an equilibrium). -/
theorem deriv_deriv_cessiPotential_pos_iff (μ p y : ℝ) :
    0 < deriv (deriv (cessiPotential μ p)) y ↔ deriv (cessi1DField μ p) y < 0 := by
  rw [deriv_deriv_cessiPotential_eq_neg_deriv, neg_pos]

private lemma cessiPotential_sub_eq_sq_mul {μ p y₀ : ℝ} (heq : cessi1DField μ p y₀ = 0)
    (y : ℝ) :
    cessiPotential μ p y - cessiPotential μ p y₀ =
      (y - y₀) ^ 2 * (deriv (deriv (cessiPotential μ p)) y₀ / 2 +
        μ ^ 2 * (y₀ - 2 / 3) * (y - y₀) + μ ^ 2 / 4 * (y - y₀) ^ 2) := by
  have hp : p = y₀ * (1 + μ ^ 2 * (1 - y₀) ^ 2) := by
    rw [cessi1DField_apply] at heq; linarith
  rw [cessiPotential_apply, cessiPotential_apply, deriv_deriv_cessiPotential, hp]
  ring

/-- Any equilibrium of `cessi1DField` with positive potential curvature $V''(y_0) > 0$
(equivalently, linearly stable with $f'(y_0) < 0$) is a local minimum of `cessiPotential`. -/
theorem isLocalMin_cessiPotential_of_deriv_deriv_pos {μ p y₀ : ℝ}
    (heq : cessi1DField μ p y₀ = 0) (hcurv : 0 < deriv (deriv (cessiPotential μ p)) y₀) :
    IsLocalMin (cessiPotential μ p) y₀ := by
  let q : ℝ → ℝ := fun y ↦ deriv (deriv (cessiPotential μ p)) y₀ / 2 +
    μ ^ 2 * (y₀ - 2 / 3) * (y - y₀) + μ ^ 2 / 4 * (y - y₀) ^ 2
  have hcont : Continuous q := by fun_prop
  have htend : Tendsto q (𝓝 y₀) (𝓝 (q y₀)) := hcont.continuousAt
  have hpos₀ : 0 < q y₀ := by dsimp [q]; linarith
  filter_upwards [htend.eventually (lt_mem_nhds hpos₀)] with y hy
  have hdiff : 0 ≤ cessiPotential μ p y - cessiPotential μ p y₀ := by
    rw [cessiPotential_sub_eq_sq_mul heq y]
    exact mul_nonneg (sq_nonneg _) hy.le
  linarith

/-- Any equilibrium of `cessi1DField` with negative potential curvature $V''(y_0) < 0$
(equivalently, linearly unstable with $f'(y_0) > 0$) is a local maximum of `cessiPotential`. -/
theorem isLocalMax_cessiPotential_of_deriv_deriv_neg {μ p y₀ : ℝ}
    (heq : cessi1DField μ p y₀ = 0) (hcurv : deriv (deriv (cessiPotential μ p)) y₀ < 0) :
    IsLocalMax (cessiPotential μ p) y₀ := by
  let q : ℝ → ℝ := fun y ↦ deriv (deriv (cessiPotential μ p)) y₀ / 2 +
    μ ^ 2 * (y₀ - 2 / 3) * (y - y₀) + μ ^ 2 / 4 * (y - y₀) ^ 2
  have hcont : Continuous q := by fun_prop
  have htend : Tendsto q (𝓝 y₀) (𝓝 (q y₀)) := hcont.continuousAt
  have hneg₀ : q y₀ < 0 := by dsimp [q]; linarith
  filter_upwards [htend.eventually (gt_mem_nhds hneg₀)] with y hy
  have hdiff : cessiPotential μ p y - cessiPotential μ p y₀ ≤ 0 := by
    rw [cessiPotential_sub_eq_sq_mul heq y]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy.le
  linarith

/-! ### 3. Two-Parameter Redimensionalization and Critical-Manifold Reformulation -/

/-- Pointwise scaling identity relating `reformulated2DField` at
$(\Delta T, \Delta S) = (\theta x, \frac{\alpha_T \theta}{\alpha_S} y)$ with parameter groupings
$\lambda = \alpha_S / \alpha_T$, $\beta = q t_d \alpha_T^2 / V$, and $P = (S_0 t_d / H) \bar F$ to
`cessi2DField α μ p (x, y)` when $\mu^2 = q t_d (\alpha_T \theta)^2 / V$ and
$p = \frac{\alpha_S S_0 t_d}{\alpha_T \theta H} \bar F$. -/
theorem reformulated2DField_eq_scaled_cessi2DField {α q td αT αS V S0 H Fbar θ μ p : ℝ}
    (hθ : θ ≠ 0) (hαT : αT ≠ 0) (hαS : αS ≠ 0) (hV : V ≠ 0) (hH : H ≠ 0)
    (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / V)
    (hp : p = αS * S0 * td / (αT * θ * H) * Fbar) (x y : ℝ) :
    reformulated2DField α (advectiveCoeff q td αT V) (halineContractionRatio αS αT) θ
        (dimensionalFluxParam S0 td H Fbar) (θ * x, αT * θ / αS * y) =
      (θ * (cessi2DField α μ p (x, y)).1,
       αT * θ / αS * (cessi2DField α μ p (x, y)).2) := by
  apply Prod.ext
  · rw [reformulated2DField_fst, cessi2DField_fst, advectiveCoeff_def, halineContractionRatio_def,
      hμ]
    field_simp
  · rw [reformulated2DField_snd, cessi2DField_snd, advectiveCoeff_def, halineContractionRatio_def,
      dimensionalFluxParam_def, hμ, hp]
    field_simp

/-- Trajectory equivalence in diffusive time $t'$ between the nondimensional Cessi two-box ODE
`cessi2DField α μ p` on $(x, y)$ and the two-parameter redimensionalized two-box ODE
`reformulated2DField` on $(\Delta T, \Delta S) = (\theta x, \frac{\alpha_T \theta}{\alpha_S} y)$
with $\lambda = \mathrm{halineContractionRatio}(\alpha_S, \alpha_T)$,
$\beta = \mathrm{advectiveCoeff}(q, t_d, \alpha_T, V)$, and
$P = \mathrm{dimensionalFluxParam}(S_0, t_d, H, \bar F)$. -/
theorem cessi2D_hasDerivAt_iff_reformulated2D {α q td αT αS V S0 H Fbar θ μ p : ℝ}
    (hθ : θ ≠ 0) (hαT : αT ≠ 0) (hαS : αS ≠ 0) (hV : V ≠ 0) (hH : H ≠ 0)
    (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / V)
    (hp : p = αS * S0 * td / (αT * θ * H) * Fbar)
    (x y : ℝ → ℝ) (t' : ℝ) :
    HasDerivAt (fun τ ↦ (x τ, y τ)) (cessi2DField α μ p (x t', y t')) t' ↔
    HasDerivAt (fun τ ↦ (θ * x τ, αT * θ / αS * y τ))
      (reformulated2DField α (advectiveCoeff q td αT V) (halineContractionRatio αS αT) θ
        (dimensionalFluxParam S0 td H Fbar) (θ * x t', αT * θ / αS * y t')) t' := by
  rw [reformulated2DField_eq_scaled_cessi2DField hθ hαT hαS hV hH hμ hp (x t') (y t')]
  let w := cessi2DField α μ p (x t', y t')
  constructor
  · intro h
    exact ((hasDerivAt_fst_of h).const_mul θ).prodMk
      ((hasDerivAt_snd_of h).const_mul (αT * θ / αS))
  · intro h
    have hx : HasDerivAt x w.1 t' := by
      have hc : HasDerivAt (fun s ↦ θ⁻¹ * (θ * x s)) w.1 t' :=
        ((hasDerivAt_fst_of h).const_mul θ⁻¹).congr_deriv (by dsimp [w]; field_simp)
      have hfn : (fun s ↦ θ⁻¹ * (θ * x s)) = x := by ext s; field_simp
      rwa [hfn] at hc
    have hy : HasDerivAt y w.2 t' := by
      have hc : HasDerivAt (fun s ↦ αS / (αT * θ) * (αT * θ / αS * y s)) w.2 t' :=
        ((hasDerivAt_snd_of h).const_mul (αS / (αT * θ))).congr_deriv (by dsimp [w]; field_simp)
      have hfn : (fun s ↦ αS / (αT * θ) * (αT * θ / αS * y s)) = y := by ext s; field_simp
      rwa [hfn] at hc
    exact hx.prodMk hy

/-- Exact critical-manifold scaling identity: for $\theta \neq 0$, $\lambda \neq 0$,
$\mu^2 = \beta \theta^2$, and $p = \lambda P / \theta$, rescaling `cessi1DField μ p` at
$y = \lambda S / \theta$ by $\theta / \lambda$ recovers `salinityField β lam θ P S`. -/
theorem salinityField_eq_scaled_cessi1DField {β lam θ P μ p : ℝ}
    (hθ : θ ≠ 0) (hlam : lam ≠ 0) (hμ : μ ^ 2 = β * θ ^ 2) (hp : p = lam * P / θ) (S : ℝ) :
    θ / lam * cessi1DField μ p (lam * S / θ) = salinityField β lam θ P S := by
  rw [cessi1DField_def, salinityField_def, hμ, hp]; field_simp

/-- Trajectory equivalence between `cessi1DField μ p` on $y(\tau) = \lambda S(\tau) / \theta$ and
`salinityField β lam θ P` on $S(\tau)$ when $\theta \neq 0$, $\lambda \neq 0$,
$\mu^2 = \beta \theta^2$, and $p = \lambda P / \theta$. -/
theorem cessi1D_hasDerivAt_iff_salinityField {β lam θ P μ p : ℝ}
    (hθ : θ ≠ 0) (hlam : lam ≠ 0) (hμ : μ ^ 2 = β * θ ^ 2) (hp : p = lam * P / θ)
    (S : ℝ → ℝ) (t' : ℝ) :
    HasDerivAt (fun τ ↦ lam * S τ / θ) (cessi1DField μ p (lam * S t' / θ)) t' ↔
    HasDerivAt S (salinityField β lam θ P (S t')) t' := by
  constructor
  · intro h
    rw [← salinityField_eq_scaled_cessi1DField hθ hlam hμ hp (S t')]
    have hc := h.const_mul (θ / lam)
    have hfn : (fun τ ↦ θ / lam * (lam * S τ / θ)) = S := by ext τ; field_simp
    rwa [hfn] at hc
  · intro h
    exact ((h.const_mul lam).div_const θ).congr_deriv (by
      rw [← salinityField_eq_scaled_cessi1DField hθ hlam hμ hp (S t')]; field_simp)

/-- Critical-manifold reformulation rate equivalence: under the physical parameter definitions
$\lambda = \alpha_S / \alpha_T$, $\beta = q t_d \alpha_T^2 / V$, and $P = (S_0 t_d / H) \bar F$
with $\theta \neq 0$, $\alpha_T \neq 0$, $\alpha_S \neq 0$, $V \neq 0$, $H \neq 0$,
$\mu^2 = q t_d (\alpha_T \theta)^2 / V$, and
$p = \frac{\alpha_S S_0 t_d}{\alpha_T \theta H} \bar F$, a salinity rate $d\Delta S$ satisfies the
dimensionless reduced Cessi equation at $y = \frac{\alpha_S \Delta S}{\alpha_T \theta}$ if and only
if $d\Delta S$ equals `salinityField β lam θ P ΔS`. -/
theorem new_stommel_formulation_iff {q td αT αS V S0 H Fbar θ μ p : ℝ}
    (hθ : θ ≠ 0) (hαT : αT ≠ 0) (hαS : αS ≠ 0) (hV : V ≠ 0) (hH : H ≠ 0)
    (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / V)
    (hp : p = αS * S0 * td / (αT * θ * H) * Fbar) (ΔS dΔS : ℝ) :
    αS / (αT * θ) * dΔS = cessi1DField μ p (αS * ΔS / (αT * θ)) ↔
      dΔS = salinityField (advectiveCoeff q td αT V) (halineContractionRatio αS αT) θ
        (dimensionalFluxParam S0 td H Fbar) ΔS := by
  have hlam : halineContractionRatio αS αT ≠ 0 := by
    rw [halineContractionRatio_def]; exact div_ne_zero hαS hαT
  have hμ' : μ ^ 2 = advectiveCoeff q td αT V * θ ^ 2 := by rw [hμ, advectiveCoeff_def]; field_simp
  have hp' : p = halineContractionRatio αS αT * dimensionalFluxParam S0 td H Fbar / θ := by
    rw [hp, halineContractionRatio_def, dimensionalFluxParam_def]; field_simp
  have hy_eq : αS * ΔS / (αT * θ) = halineContractionRatio αS αT * ΔS / θ := by
    rw [halineContractionRatio_def]; field_simp
  rw [hy_eq, ← salinityField_eq_scaled_cessi1DField hθ hlam hμ' hp' ΔS, halineContractionRatio_def]
  exact ⟨fun h ↦ by rw [← h]; field_simp, fun h ↦ by rw [h]; field_simp⟩

/-- Critical-manifold trajectory equivalence: under $\lambda = \alpha_S / \alpha_T$,
$\beta = q t_d \alpha_T^2 / V$, and $P = (S_0 t_d / H) \bar F$ with $\theta \neq 0$,
$\alpha_T \neq 0$, $\alpha_S \neq 0$, $V \neq 0$, $H \neq 0$,
$\mu^2 = q t_d (\alpha_T \theta)^2 / V$, and
$p = \frac{\alpha_S S_0 t_d}{\alpha_T \theta H} \bar F$, a curve $\Delta S : \mathbb{R} \to
\mathbb{R}$ solves `salinityField` at $t'$ if and only if
$\tau \mapsto \frac{\alpha_S \Delta S(\tau)}{\alpha_T \theta}$ solves `cessi1DField μ p` at
$t'$. -/
theorem new_stommel_formulation_trajectory_iff {q td αT αS V S0 H Fbar θ μ p : ℝ}
    (hθ : θ ≠ 0) (hαT : αT ≠ 0) (hαS : αS ≠ 0) (hV : V ≠ 0) (hH : H ≠ 0)
    (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / V)
    (hp : p = αS * S0 * td / (αT * θ * H) * Fbar)
    (ΔS : ℝ → ℝ) (t' : ℝ) :
    HasDerivAt (fun τ ↦ αS * ΔS τ / (αT * θ)) (cessi1DField μ p (αS * ΔS t' / (αT * θ))) t' ↔
    HasDerivAt ΔS (salinityField (advectiveCoeff q td αT V) (halineContractionRatio αS αT) θ
      (dimensionalFluxParam S0 td H Fbar) (ΔS t')) t' := by
  have hlam : halineContractionRatio αS αT ≠ 0 := by
    rw [halineContractionRatio_def]; exact div_ne_zero hαS hαT
  have hμ' : μ ^ 2 = advectiveCoeff q td αT V * θ ^ 2 := by rw [hμ, advectiveCoeff_def]; field_simp
  have hp' : p = halineContractionRatio αS αT * dimensionalFluxParam S0 td H Fbar / θ := by
    rw [hp, halineContractionRatio_def, dimensionalFluxParam_def]; field_simp
  have hfn : (fun τ ↦ αS * ΔS τ / (αT * θ)) =
      fun τ ↦ halineContractionRatio αS αT * ΔS τ / θ := by
    ext τ; rw [halineContractionRatio_def]; field_simp
  rw [hfn, congrFun hfn t']
  exact cessi1D_hasDerivAt_iff_salinityField hθ hlam hμ' hp' ΔS t'

/-- Time-dependent forcing trajectory equivalence between the dimensional Stommel–Cessi two-box
ODE with freshwater flux $F(t)$ and the nondimensional Cessi two-box ODE with
$p(t') = \frac{\alpha_S S_0 t_d}{\alpha_T \theta H} F(t_d t')$ at $t = t_d t'$. -/
theorem stommelCessi_timeDep_hasDerivAt_iff_cessi2D {tr td M q αS αT S0 H θ μ : ℝ}
    {F p : ℝ → ℝ}
    (htd : td ≠ 0) (htr : tr ≠ 0) (hM : M ≠ 0) (hH : H ≠ 0)
    (hθ : θ ≠ 0) (hαT : αT ≠ 0) (hαS : αS ≠ 0)
    (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / M)
    (hp : ∀ τ, p τ = αS * S0 * td / (αT * θ * H) * F (td * τ))
    (ΔT ΔS : ℝ → ℝ) (t' : ℝ) :
    HasDerivAt (fun t ↦ (ΔT t, ΔS t))
      (stommelCessiField tr td M q αS αT S0 H θ (F (td * t'))
        (ΔT (td * t'), ΔS (td * t'))) (td * t') ↔
    HasDerivAt (fun τ ↦ (ΔT (td * τ) / θ, αS * ΔS (td * τ) / (αT * θ)))
      (cessi2DField (td / tr) μ (p t')
        (ΔT (td * t') / θ, αS * ΔS (td * t') / (αT * θ))) t' :=
  stommelCessi_hasDerivAt_iff_cessi2D htd htr hM hH hθ hαT hαS hμ (hp t') ΔT ΔS t'

/-- Time-dependent forcing trajectory equivalence in diffusive time $t'$ between the
nondimensional Cessi two-box ODE with $p(t') = \frac{\alpha_S S_0 t_d}{\alpha_T \theta H} F(t')$
and the two-parameter redimensionalized two-box ODE with $P(t') = \frac{S_0 t_d}{H} F(t')$. -/
theorem cessi2D_timeDep_hasDerivAt_iff_reformulated2D {α q td αT αS V S0 H θ μ : ℝ}
    {F p P : ℝ → ℝ}
    (hθ : θ ≠ 0) (hαT : αT ≠ 0) (hαS : αS ≠ 0) (hV : V ≠ 0) (hH : H ≠ 0)
    (hμ : μ ^ 2 = q * td * (αT * θ) ^ 2 / V)
    (hp : ∀ τ, p τ = αS * S0 * td / (αT * θ * H) * F τ)
    (hP : ∀ τ, P τ = dimensionalFluxParam S0 td H (F τ))
    (x y : ℝ → ℝ) (t' : ℝ) :
    HasDerivAt (fun τ ↦ (x τ, y τ)) (cessi2DField α μ (p t') (x t', y t')) t' ↔
    HasDerivAt (fun τ ↦ (θ * x τ, αT * θ / αS * y τ))
      (reformulated2DField α (advectiveCoeff q td αT V) (halineContractionRatio αS αT) θ
        (P t') (θ * x t', αT * θ / αS * y t')) t' := by
  rw [hP t']
  exact cessi2D_hasDerivAt_iff_reformulated2D hθ hαT hαS hV hH hμ (hp t') x y t'

/-- Gradient-flow identity $-U'(S) = f(S, \theta, P)$ for the two-parameter potential
`salinityPotential`. -/
theorem neg_deriv_salinityPotential_eq_salinityField (β lam θ P S : ℝ) :
    -deriv (salinityPotential β lam θ P) S = salinityField β lam θ P S := by
  rw [deriv_salinityPotential, neg_neg]

/-- Gradient energy dissipation along any `HasDerivAt` trajectory of `salinityField`:
$\frac{d}{dt} U(S(t)) = -(f(S(t), \theta, P))^2$. -/
theorem hasDerivAt_salinityPotential_comp_of_solution {β lam θ P : ℝ} {S : ℝ → ℝ} {t : ℝ}
    (hS : HasDerivAt S (salinityField β lam θ P (S t)) t) :
    HasDerivAt (fun s ↦ salinityPotential β lam θ P (S s))
      (-(salinityField β lam θ P (S t)) ^ 2) t :=
  ((hasDerivAt_salinityPotential β lam θ P (S t)).comp t hS).congr_deriv (by ring)

/-- On any convex time set $I \subseteq \mathbb{R}$, `salinityPotential` is nonincreasing along
every `HasDerivAt` trajectory of `salinityField`. -/
theorem salinityPotential_antitoneOn_of_solution {β lam θ P : ℝ} {S : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hS : ∀ t ∈ I, HasDerivAt S (salinityField β lam θ P (S t)) t) :
    AntitoneOn (fun t ↦ salinityPotential β lam θ P (S t)) I := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hI
    (f' := fun t ↦ -(salinityField β lam θ P (S t)) ^ 2) ?_ ?_
    (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))
  · exact fun t ht ↦
      (hasDerivAt_salinityPotential_comp_of_solution (hS t ht)).continuousAt.continuousWithinAt
  · exact fun t ht ↦
      (hasDerivAt_salinityPotential_comp_of_solution (hS t (interior_subset ht))).hasDerivWithinAt

/-- Positive curvature $U''(S) > 0$ of `salinityPotential` is equivalent to $\partial_S f < 0$. -/
theorem deriv_deriv_salinityPotential_pos_iff (β lam θ P S : ℝ) :
    0 < deriv (deriv (salinityPotential β lam θ P)) S ↔ deriv (salinityField β lam θ P) S < 0 := by
  rw [deriv_deriv_salinityPotential_eq_neg_deriv, neg_pos]

/-! ### 4. Global Forward Well-Posedness and Quantitative Fast-Slow Tikhonov Reduction -/

/-- Smoothness ($C^\infty$) of the two-parameter planar vector field `reformulated2DField` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_reformulated2DField (α β lam θ P : ℝ) :
    ContDiff ℝ ⊤ (reformulated2DField α β lam θ P) := by
  rw [funext (reformulated2DField_apply α β lam θ P)]
  fun_prop

/-- Scalar Grönwall exponential decay bound on `[a, b]` from a right-derivative inequality
`V' x ≤ -lam * V x` on `[a, b)`, proved via `le_gronwallBound_of_liminf_deriv_right_le`. -/
private lemma le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc {V V' : ℝ → ℝ} {a b lam : ℝ}
    (hcont : ContinuousOn V (Icc a b))
    (hderiv : ∀ x ∈ Ico a b, HasDerivWithinAt V (V' x) (Ici x) x)
    (hle : ∀ x ∈ Ico a b, V' x ≤ -lam * V x) {x : ℝ} (hx : x ∈ Icc a b) :
    V x ≤ V a * Real.exp (-lam * (x - a)) := by
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := V) (f' := V')
    (δ := V a) (K := -lam) (ε := 0) (a := a) (b := b) hcont
    (fun s hs r hr ↦ by
      have hdiff : Ici s \ {s} = Ioi s := by
        ext z
        simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi, lt_iff_le_and_ne, ne_comm]
      have htend : Tendsto (slope V s) (𝓝[>] s) (𝓝 (V' s)) := by
        simpa only [hdiff] using hasDerivWithinAt_iff_tendsto_slope.mp (hderiv s hs)
      have hev : ∀ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (V z - V s) < r := by
        filter_upwards [htend.eventually (Iio_mem_nhds hr)] with z hz
        simpa only [slope_def_module, smul_eq_mul] using hz
      exact hev.frequently)
    le_rfl (fun s hs ↦ by simpa only [add_zero] using hle s hs) x hx
  rwa [gronwallBound_ε0] at h

/-- Nonstrict scalar barrier comparison on `[0, T)`. -/
private lemma le_of_hasDerivWithinAt_nonpos_of_gt {y y' : ℝ → ℝ} {T B : ℝ}
    (hy : ContinuousOn y (Ico 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hy0 : y 0 ≤ B) (hdec : ∀ s ∈ Ico 0 T, B < y s → y' s ≤ 0) :
    ∀ t ∈ Ico 0 T, y t ≤ B := by
  intro t ht
  by_contra hnot
  have hyt : B < y t := not_le.mp hnot
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  let S : Set ℝ := {s ∈ Icc 0 t | y s ≤ B}
  have hS_closed : IsClosed S :=
    (hy.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sSup S
  have hmem : tstar ∈ S :=
    hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, hy0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hgt_after : ∀ s ∈ Ioc tstar t, B < y s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hle_c : ∀ c ∈ Ioo tstar t, y t ≤ y c := fun c hc ↦ by
    have h := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hy.mono (fun _ hr ↦ ⟨hmem.1.1.trans (hc.1.le.trans hr.1), hr.2.trans_lt ht.2⟩))
      (fun s hs ↦ hyd s ⟨hmem.1.1.trans (hc.1.le.trans hs.1), lt_trans hs.2 ht.2⟩)
      (fun s hs ↦ by
        simp only [neg_zero, zero_mul]
        exact hdec s ⟨hmem.1.1.trans (hc.1.le.trans hs.1), lt_trans hs.2 ht.2⟩
          (hgt_after s ⟨hc.1.trans_le hs.1, hs.2.le⟩))
      ⟨hc.2.le, le_rfl⟩
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h
  have htend : Tendsto y (𝓝[>] tstar) (𝓝 (y tstar)) :=
    (hy tstar (hsub hmem.1)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hlt)
        fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, lt_trans hs.2 ht.2⟩))
  have hyt_le : y t ≤ y tstar :=
    ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT hlt) hle_c)
  linarith [hmem.2]

/-- Coordinatewise projection of `x : ℝ` onto `[-B, B]`. -/
private def clamp1D (B x : ℝ) : ℝ := max (-B) (min B x)

private lemma abs_clamp1D_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clamp1D B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp1D_eq_self {B x : ℝ} (hx : |x| ≤ B) : clamp1D B x = x := by
  have hx' := abs_le.mp hx
  rw [clamp1D, min_eq_right hx'.2, max_eq_right hx'.1]

private lemma clamp1D_eq_of_gt {B x : ℝ} (hB : 0 ≤ B) (hx : B < x) : clamp1D B x = B := by
  rw [clamp1D, min_eq_left hx.le, max_eq_right (by linarith)]

private lemma clamp1D_eq_neg_of_lt {B x : ℝ} (hB : 0 ≤ B) (hx : B < -x) : clamp1D B x = -B := by
  rw [clamp1D, min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma abs_clamp1D_sub_le (B x y : ℝ) : |clamp1D B x - clamp1D B y| ≤ |x - y| := by
  have hmin : |min B x - min B y| ≤ |x - y| := by
    rcases le_total x B with hx | hx <;> rcases le_total y B with hy | hy
    · rw [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy, abs_le]
      constructor <;> linarith [neg_le_abs (x - y), le_abs_self (x - y)]
    · rw [min_eq_left hx, min_eq_right hy, abs_le]
      constructor <;> linarith [neg_le_abs (x - y), le_abs_self (x - y)]
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  simp only [clamp1D]
  rw [max_comm (-B) (min B x), max_comm (-B) (min B y)]
  exact (abs_max_sub_max_le_abs (min B x) (min B y) (-B)).trans hmin

/-- Coordinatewise projection of `u : ℝ × ℝ` onto `[-B₁, B₁] × [-B₂, B₂]`. -/
private def clamp2D (B₁ B₂ : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (clamp1D B₁ u.1, clamp1D B₂ u.2)

private lemma clamp2D_eq_self {B₁ B₂ : ℝ} {u : ℝ × ℝ} (h₁ : |u.1| ≤ B₁) (h₂ : |u.2| ≤ B₂) :
    clamp2D B₁ B₂ u = u :=
  Prod.ext (clamp1D_eq_self h₁) (clamp1D_eq_self h₂)

/-- Pointwise bound on the cubic salinity-coupling difference on the compact trapping box
$|T_1| \le R_T$, $|\theta| \le R_T$, $|S_1| \le R_S$, $|S_2| \le R_S$ for $\beta \ge 0$. -/
private lemma salinity_rhs_sub_abs_le {β lam θ P R_T R_S T₁ S₁ S₂ : ℝ}
    (hβ : 0 ≤ β) (hRT : 0 ≤ R_T) (hRS : 0 ≤ R_S)
    (hT₁ : |T₁| ≤ R_T) (hθ : |θ| ≤ R_T) (hS₁ : |S₁| ≤ R_S) (hS₂ : |S₂| ≤ R_S) :
    |(P - S₁ * (1 + β * (T₁ - lam * S₁) ^ 2)) - (P - S₂ * (1 + β * (θ - lam * S₂) ^ 2))| ≤
      (1 + β * R_T ^ 2 + 4 * β * |lam| * R_T * R_S + 3 * β * |lam| ^ 2 * R_S ^ 2) * |S₁ - S₂| +
        (2 * β * R_S * (R_T + |lam| * R_S)) * |T₁ - θ| := by
  have hid :
      (P - S₁ * (1 + β * (T₁ - lam * S₁) ^ 2)) - (P - S₂ * (1 + β * (θ - lam * S₂) ^ 2)) =
        -(1 + β * θ ^ 2 - 2 * β * lam * θ * (S₁ + S₂) +
            β * lam ^ 2 * (S₁ ^ 2 + S₁ * S₂ + S₂ ^ 2)) * (S₁ - S₂) +
          (-(β * S₁ * (T₁ + θ - 2 * lam * S₁))) * (T₁ - θ) := by ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hθ_sq : θ ^ 2 ≤ R_T ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    have hA : |1 + β * θ ^ 2| ≤ 1 + β * R_T ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith [mul_le_mul_of_nonneg_left hθ_sq hβ]
    have hB : |2 * β * lam * θ * (S₁ + S₂)| ≤ 4 * β * |lam| * R_T * R_S := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 2 * β by positivity)]
      have hsum : |S₁ + S₂| ≤ 2 * R_S := by linarith [abs_add_le S₁ S₂]
      calc 2 * β * |lam| * |θ| * |S₁ + S₂| ≤ 2 * β * |lam| * R_T * (2 * R_S) := by gcongr
        _ = 4 * β * |lam| * R_T * R_S := by ring
    have hC : |β * lam ^ 2 * (S₁ ^ 2 + S₁ * S₂ + S₂ ^ 2)| ≤ 3 * β * |lam| ^ 2 * R_S ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_pow]
      have hS₁_sq : S₁ ^ 2 ≤ R_S ^ 2 := by
        rw [← sq_abs S₁]; exact pow_le_pow_left₀ (abs_nonneg S₁) hS₁ 2
      have hS₂_sq : S₂ ^ 2 ≤ R_S ^ 2 := by
        rw [← sq_abs S₂]; exact pow_le_pow_left₀ (abs_nonneg S₂) hS₂ 2
      have hprod : |S₁ * S₂| ≤ R_S ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hS₁ hS₂ (abs_nonneg S₂) hRS
      have hquad : |S₁ ^ 2 + S₁ * S₂ + S₂ ^ 2| ≤ 3 * R_S ^ 2 := by
        have hq1 := abs_add_le (S₁ ^ 2 + S₁ * S₂) (S₂ ^ 2)
        have hq2 := abs_add_le (S₁ ^ 2) (S₁ * S₂)
        rw [abs_of_nonneg (sq_nonneg S₂)] at hq1
        rw [abs_of_nonneg (sq_nonneg S₁)] at hq2
        linarith
      calc β * |lam| ^ 2 * |S₁ ^ 2 + S₁ * S₂ + S₂ ^ 2| ≤ β * |lam| ^ 2 * (3 * R_S ^ 2) := by gcongr
        _ = 3 * β * |lam| ^ 2 * R_S ^ 2 := by ring
    have htri1 := abs_add_le (1 + β * θ ^ 2 - 2 * β * lam * θ * (S₁ + S₂))
      (β * lam ^ 2 * (S₁ ^ 2 + S₁ * S₂ + S₂ ^ 2))
    have htri2 := abs_sub (1 + β * θ ^ 2) (2 * β * lam * θ * (S₁ + S₂))
    linarith
  · rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hβ]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hlin : |T₁ + θ - 2 * lam * S₁| ≤ 2 * (R_T + |lam| * R_S) := by
      have h1 := abs_sub (T₁ + θ) (2 * lam * S₁)
      have h2 := abs_add_le T₁ θ
      have h3 : |2 * lam * S₁| = 2 * |lam| * |S₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [mul_le_mul_of_nonneg_left hS₁ (abs_nonneg lam)]
    calc β * |S₁| * |T₁ + θ - 2 * lam * S₁| ≤ β * R_S * (2 * (R_T + |lam| * R_S)) := by gcongr
      _ = 2 * β * R_S * (R_T + |lam| * R_S) := by ring

/-- Global Lipschitz property for the clamped 1D salinity vector field. -/
private lemma lipschitzWith_salinityField_clamp {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (lam θ P : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ salinityField β lam θ P (clamp1D B x)) := by
  let L : ℝ := 1 + β * |θ| ^ 2 + 4 * β * |lam| * |θ| * B + 3 * β * |lam| ^ 2 * B ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨⟨L, hL⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, salinityField_def, salinityField_def]
  have hsub := salinity_rhs_sub_abs_le (β := β) (lam := lam) (θ := θ) (P := P)
    (R_T := |θ|) (R_S := B) (T₁ := θ) (S₁ := clamp1D B x) (S₂ := clamp1D B y)
    hβ (abs_nonneg θ) hB le_rfl le_rfl (abs_clamp1D_le hB x) (abs_clamp1D_le hB y)
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_left (abs_clamp1D_sub_le B x y) hL)

/-- Pointwise bound on the temperature-component difference of `reformulated2DField` on a box. -/
private lemma reformulated2DField_fst_sub_abs_le {α β lam θ P R_T R_S T₁ T₂ S₁ S₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hRT : 0 ≤ R_T) (hRS : 0 ≤ R_S)
    (hT₁ : |T₁| ≤ R_T) (hT₂ : |T₂| ≤ R_T) (hS₁ : |S₁| ≤ R_S) (hS₂ : |S₂| ≤ R_S) :
    |(reformulated2DField α β lam θ P (T₁, S₁)).1 -
        (reformulated2DField α β lam θ P (T₂, S₂)).1| ≤
      (α + 1 + β * (|lam| * R_S) ^ 2 + 4 * β * (|lam| * R_S) * R_T + 3 * β * R_T ^ 2) *
          |T₁ - T₂| +
        (2 * β * R_T * (|lam| * R_S + R_T) * |lam|) * |S₁ - S₂| := by
  have hid :
      (reformulated2DField α β lam θ P (T₁, S₁)).1 -
          (reformulated2DField α β lam θ P (T₂, S₂)).1 =
        -α * (T₁ - T₂) +
          ((0 - T₁ * (1 + β * (lam * S₁ - T₁) ^ 2)) -
            (0 - T₂ * (1 + β * (lam * S₂ - T₂) ^ 2))) := by
    rw [reformulated2DField_fst, reformulated2DField_fst]
    ring
  have hnl := salinity_rhs_sub_abs_le (β := β) (lam := 1) (θ := lam * S₂) (P := 0)
    (R_T := |lam| * R_S) (R_S := R_T) (T₁ := lam * S₁) (S₁ := T₁) (S₂ := T₂)
    hβ (mul_nonneg (abs_nonneg lam) hRS) hRT
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS₁ (abs_nonneg lam))
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS₂ (abs_nonneg lam))
    hT₁ hT₂
  simp only [abs_one, one_pow, mul_one, one_mul] at hnl
  have hlin : |-α * (T₁ - T₂)| = α * |T₁ - T₂| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hα]
  have hS : |lam * S₁ - lam * S₂| = |lam| * |S₁ - S₂| := by
    rw [← mul_sub, abs_mul]
  rw [hS] at hnl
  rw [hid]
  calc |-α * (T₁ - T₂) + ((0 - T₁ * (1 + β * (lam * S₁ - T₁) ^ 2)) -
          (0 - T₂ * (1 + β * (lam * S₂ - T₂) ^ 2)))|
      ≤ |-α * (T₁ - T₂)| + |(0 - T₁ * (1 + β * (lam * S₁ - T₁) ^ 2)) -
          (0 - T₂ * (1 + β * (lam * S₂ - T₂) ^ 2))| := abs_add_le _ _
    _ ≤ α * |T₁ - T₂| + ((1 + β * (|lam| * R_S) ^ 2 + 4 * β * (|lam| * R_S) * R_T +
          3 * β * R_T ^ 2) * |T₁ - T₂| +
          2 * β * R_T * (|lam| * R_S + R_T) * (|lam| * |S₁ - S₂|)) := by
        rw [hlin]; exact add_le_add le_rfl hnl
    _ = (α + 1 + β * (|lam| * R_S) ^ 2 + 4 * β * (|lam| * R_S) * R_T + 3 * β * R_T ^ 2) *
          |T₁ - T₂| + (2 * β * R_T * (|lam| * R_S + R_T) * |lam|) * |S₁ - S₂| := by ring

/-- Global Lipschitz property for the clamped 2D thermohaline vector field. -/
private lemma lipschitzWith_reformulated2DField_clamp {α β B₁ B₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (lam θ P : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun u ↦ reformulated2DField α β lam θ P (clamp2D B₁ B₂ u)) := by
  let L₁T : ℝ := α + 1 + β * (|lam| * B₂) ^ 2 + 4 * β * (|lam| * B₂) * B₁ + 3 * β * B₁ ^ 2
  let L₁S : ℝ := 2 * β * B₁ * (|lam| * B₂ + B₁) * |lam|
  let L₂S : ℝ := 1 + β * B₁ ^ 2 + 4 * β * |lam| * B₁ * B₂ + 3 * β * |lam| ^ 2 * B₂ ^ 2
  let L₂T : ℝ := 2 * β * B₂ * (B₁ + |lam| * B₂)
  let K : ℝ := max (L₁T + L₁S) (L₂S + L₂T)
  have hL₁T : 0 ≤ L₁T := by dsimp [L₁T]; positivity
  have hL₁S : 0 ≤ L₁S := by dsimp [L₁S]; positivity
  have hL₂S : 0 ≤ L₂S := by dsimp [L₂S]; positivity
  have hL₂T : 0 ≤ L₂T := by dsimp [L₂T]; positivity
  have hK : 0 ≤ K := (add_nonneg hL₁T hL₁S).trans (le_max_left _ _)
  have hbox : LipschitzWith ⟨K, hK⟩
      (fun u : ℝ × ℝ ↦ reformulated2DField α β lam θ P (clamp2D B₁ B₂ u)) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    let c₁ := clamp2D B₁ B₂ u
    let c₂ := clamp2D B₁ B₂ v
    have hc₁₁ : |c₁.1| ≤ B₁ := abs_clamp1D_le hB₁ u.1
    have hc₁₂ : |c₁.2| ≤ B₂ := abs_clamp1D_le hB₂ u.2
    have hc₂₁ : |c₂.1| ≤ B₁ := abs_clamp1D_le hB₁ v.1
    have hc₂₂ : |c₂.2| ≤ B₂ := abs_clamp1D_le hB₂ v.2
    have hd1 : |c₁.1 - c₂.1| ≤ dist u v :=
      (abs_clamp1D_sub_le B₁ u.1 v.1).trans (by
        rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _)
    have hd2 : |c₁.2 - c₂.2| ≤ dist u v :=
      (abs_clamp1D_sub_le B₂ u.2 v.2).trans (by
        rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _)
    have hfst : |(reformulated2DField α β lam θ P c₁).1 -
        (reformulated2DField α β lam θ P c₂).1| ≤ K * dist u v := by
      have h1 := reformulated2DField_fst_sub_abs_le (α := α) (β := β) (lam := lam) (θ := θ)
        (P := P) hα hβ hB₁ hB₂ hc₁₁ hc₂₁ hc₁₂ hc₂₂
      have h1' : L₁T * |c₁.1 - c₂.1| + L₁S * |c₁.2 - c₂.2| ≤ (L₁T + L₁S) * dist u v := by
        nlinarith [mul_le_mul_of_nonneg_left hd1 hL₁T, mul_le_mul_of_nonneg_left hd2 hL₁S]
      exact h1.trans (h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
    have hsnd : |(reformulated2DField α β lam θ P c₁).2 -
        (reformulated2DField α β lam θ P c₂).2| ≤ K * dist u v := by
      have h2 := salinity_rhs_sub_abs_le (β := β) (lam := lam) (θ := c₂.1) (P := P)
        (R_T := B₁) (R_S := B₂) (T₁ := c₁.1) (S₁ := c₁.2) (S₂ := c₂.2)
        hβ hB₁ hB₂ hc₁₁ hc₂₁ hc₁₂ hc₂₂
      rw [reformulated2DField_snd, reformulated2DField_snd]
      have h2' : L₂S * |c₁.2 - c₂.2| + L₂T * |c₁.1 - c₂.1| ≤ (L₂S + L₂T) * dist u v := by
        nlinarith [mul_le_mul_of_nonneg_left hd2 hL₂S, mul_le_mul_of_nonneg_left hd1 hL₂T]
      exact h2.trans (h2'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le hfst hsnd
  exact ⟨⟨K, hK⟩, hbox⟩

/-- Scalar barrier helper for forcing-damped equations $y'(s) = F - y(s) Q(s)$ with $Q(s) \ge 1$
on $[0, T)$, yielding $|y(t)| \le \max(|y(0)|, |F|)$. -/
private lemma abs_le_max_of_forcing_damped_Ico {y Q : ℝ → ℝ} {F T : ℝ}
    (hy_cont : ContinuousOn y (Ico 0 T))
    (hy_right : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (F - y s * Q s) (Ici s) s)
    (hQ : ∀ s ∈ Ico 0 T, 1 ≤ Q s) :
    ∀ t ∈ Ico 0 T, |y t| ≤ max |y 0| |F| := by
  let B : ℝ := max |y 0| |F|
  have hB0 : 0 ≤ B := (abs_nonneg F).trans (le_max_right _ _)
  have h_up : ∀ t ∈ Ico 0 T, y t ≤ B :=
    le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hy_right
      ((le_abs_self (y 0)).trans (le_max_left _ _)) fun s hs hgt ↦ by
        linarith [(le_abs_self F).trans (le_max_right |y 0| |F|),
          le_mul_of_one_le_right (hB0.trans_lt hgt).le (hQ s hs)]
  have h_low : ∀ t ∈ Ico 0 T, -y t ≤ B :=
    le_of_hasDerivWithinAt_nonpos_of_gt hy_cont.neg (fun s hs ↦ (hy_right s hs).neg)
      ((neg_le_abs (y 0)).trans (le_max_left _ _)) fun s hs hgt ↦ by
        linarith [(neg_le_abs F).trans (le_max_right |y 0| |F|),
          le_mul_of_one_le_right (hB0.trans_lt hgt).le (hQ s hs)]
  exact fun t ht ↦ abs_le.mpr ⟨by linarith [h_low t ht], h_up t ht⟩

/-- Scalar barrier helper for relaxation-damped equations
$y'(s) = -\alpha(y(s) - \theta) - y(s) Q(s)$ with $\alpha \ge 0$ and $Q(s) \ge 1$ on $[0, T)$,
yielding $|y(t)| \le \max(|y(0)|, |\theta|)$. -/
private lemma abs_le_max_of_relaxation_damped_Ico {y Q : ℝ → ℝ} {α θ T : ℝ} (hα : 0 ≤ α)
    (hy_cont : ContinuousOn y (Ico 0 T))
    (hy_right : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (-α * (y s - θ) - y s * Q s) (Ici s) s)
    (hQ : ∀ s ∈ Ico 0 T, 1 ≤ Q s) :
    ∀ t ∈ Ico 0 T, |y t| ≤ max |y 0| |θ| := by
  let B : ℝ := max |y 0| |θ|
  have hB0 : 0 ≤ B := (abs_nonneg θ).trans (le_max_right _ _)
  have h_up : ∀ t ∈ Ico 0 T, y t ≤ B :=
    le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hy_right
      ((le_abs_self (y 0)).trans (le_max_left _ _)) fun s hs hgt ↦ by
        have hθB : θ ≤ B := (le_abs_self θ).trans (le_max_right _ _)
        linarith [mul_nonneg hα (show 0 ≤ y s - θ by linarith),
          le_mul_of_one_le_right (hB0.trans_lt hgt).le (hQ s hs)]
  have h_low : ∀ t ∈ Ico 0 T, -y t ≤ B :=
    le_of_hasDerivWithinAt_nonpos_of_gt hy_cont.neg (fun s hs ↦ (hy_right s hs).neg)
      ((neg_le_abs (y 0)).trans (le_max_left _ _)) fun s hs hgt ↦ by
        have hθB : -θ ≤ B := (neg_le_abs θ).trans (le_max_right _ _)
        linarith [mul_nonneg hα (show 0 ≤ -y s + θ by linarith),
          le_mul_of_one_le_right (hB0.trans_lt hgt).le (hQ s hs)]
  exact fun t ht ↦ abs_le.mpr ⟨by linarith [h_low t ht], h_up t ht⟩

/-- Extension of an a priori bound $|y(t)| \le B$ from $[0, T)$ to $[0, T]$ ($T \ge 0$) when $y$ is
continuous within $[0, T]$ at $T$. -/
private lemma abs_le_on_Icc_of_Ico {y : ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T) (hy0 : |y 0| ≤ B)
    (hIco : ∀ t ∈ Ico 0 T, |y t| ≤ B) (hcontT : ContinuousWithinAt y (Icc 0 T) T) :
    ∀ t ∈ Icc 0 T, |y t| ≤ B := by
  intro t ht
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rwa [le_antisymm ht.2 ht.1]
  · rcases eq_or_lt_of_le ht.2 with htT | hlt
    · rw [htT]
      have hten : Tendsto (fun s ↦ |y s|) (𝓝[Ioo 0 T] T) (𝓝 |y T|) :=
        (hcontT.norm.tendsto).mono_left (nhdsWithin_mono T Ioo_subset_Icc_self)
      have : (𝓝[Ioo (0 : ℝ) T] T).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hT_pos.ne |>.symm ▸
          right_mem_Icc.mpr hT)
      refine le_of_tendsto hten ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hIco s ⟨hs.1.le, hs.2⟩
    · exact hIco t ⟨ht.1, hlt⟩

/-- A priori compact trapping bound for the reduced 1D salinity ODE: when $\beta \ge 0$ and
$T \ge 0$, every `HasDerivAt` solution $S$ of `salinityField β lam θ P` on $[0, T]$ satisfies
$|S(t)| \le \max(|S(0)|, |P|)$ for all $t \in [0, T]$. -/
theorem abs_salinity_le_max_of_solution {β lam θ P T : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T)
    {S : ℝ → ℝ} (hS : ∀ t ∈ Icc 0 T, HasDerivAt S (salinityField β lam θ P (S t)) t) :
    ∀ t ∈ Icc 0 T, |S t| ≤ max |S 0| |P| := by
  have hIco : ∀ t ∈ Ico 0 T, |S t| ≤ max |S 0| |P| :=
    abs_le_max_of_forcing_damped_Ico (Q := fun s ↦ 1 + β * (θ - lam * S s) ^ 2)
      (fun s hs ↦ (hS s (Ico_subset_Icc_self hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        have hd := (hS s (Ico_subset_Icc_self hs)).hasDerivWithinAt (s := Ici s)
        rwa [salinityField_def] at hd)
      (fun s _ ↦ by linarith [mul_nonneg hβ (sq_nonneg (θ - lam * S s))])
  exact abs_le_on_Icc_of_Ico hT (le_max_left _ _) hIco
    (hS T ⟨hT, le_rfl⟩).continuousAt.continuousWithinAt

/-- Global forward existence and uniqueness on $[0, \infty)$ for the reduced 1D salinity ODE
`salinityField β lam θ P` when $\beta \ge 0$: for every initial state $S_0 \in \mathbb{R}$, there
exists a forward solution $S : \mathbb{R} \to \mathbb{R}$ with $S(0) = S_0$, trapped in
$|S(t)| \le \max(|S_0|, |P|)$ for all $t \ge 0$, and unique on $[0, \infty)$. -/
theorem existsUnique_globalForward_salinityField {β : ℝ} (hβ : 0 ≤ β) (lam θ P S₀ : ℝ) :
    ∃ S : ℝ → ℝ,
      S 0 = S₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        |S t| ≤ max |S₀| |P| ∧ HasDerivAt S (salinityField β lam θ P (S t)) t) ∧
      ∀ S₁ : ℝ → ℝ, S₁ 0 = S₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt S₁ (salinityField β lam θ P (S₁ t)) (Ici 0) t) →
        EqOn S₁ S (Ici 0) := by
  let B : ℝ := max |S₀| |P|
  have hB : 0 ≤ B := (abs_nonneg P).trans (le_max_right _ _)
  let vc : ℝ → ℝ := fun x ↦ salinityField β lam θ P (clamp1D B x)
  obtain ⟨K, hvc_lip⟩ := lipschitzWith_salinityField_clamp hβ hB lam θ P
  let S : ℝ → ℝ := fun t ↦ ODE.odeFlow vc t S₀
  have hS0 : S 0 = S₀ := ODE.odeFlow_zero vc S₀
  have hSd : ∀ t : ℝ, HasDerivAt S (vc (S t)) t := ODE.hasDerivAt_odeFlow hvc_lip S₀
  have hS_trap : ∀ t ∈ Ici (0 : ℝ), |S t| ≤ B := by
    intro t (ht : 0 ≤ t)
    let T : ℝ := t + 1
    have hcont : ContinuousOn S (Ico 0 T) :=
      fun s _ ↦ (hSd s).continuousAt.continuousWithinAt
    have h_up : ∀ s ∈ Ico 0 T, S s ≤ B :=
      le_of_hasDerivWithinAt_nonpos_of_gt hcont (fun s _ ↦ (hSd s).hasDerivWithinAt)
        (by rw [hS0]; exact (le_abs_self S₀).trans (le_max_left _ _))
        fun s _ hgt ↦ by
          dsimp [vc]
          rw [clamp1D_eq_of_gt hB hgt, salinityField_def]
          have hP : P ≤ B := (le_abs_self P).trans (le_max_right _ _)
          have hQ : 1 ≤ 1 + β * (θ - lam * B) ^ 2 := by
            linarith [mul_nonneg hβ (sq_nonneg (θ - lam * B))]
          linarith [le_mul_of_one_le_right hB hQ]
    have h_low : ∀ s ∈ Ico 0 T, -S s ≤ B :=
      le_of_hasDerivWithinAt_nonpos_of_gt hcont.neg (fun s _ ↦ (hSd s).neg.hasDerivWithinAt)
        (by rw [hS0]; exact (neg_le_abs S₀).trans (le_max_left _ _))
        fun s _ hgt ↦ by
          dsimp [vc]
          rw [clamp1D_eq_neg_of_lt hB hgt, salinityField_def]
          have hP : -P ≤ B := (neg_le_abs P).trans (le_max_right _ _)
          have hQ : 1 ≤ 1 + β * (θ - lam * (-B)) ^ 2 := by
            linarith [mul_nonneg hβ (sq_nonneg (θ - lam * (-B)))]
          linarith [le_mul_of_one_le_right hB hQ]
    exact abs_le.mpr ⟨by linarith [h_low t ⟨ht, lt_add_one t⟩], h_up t ⟨ht, lt_add_one t⟩⟩
  refine ⟨S, hS0, fun t ht ↦ ⟨hS_trap t ht, ?_⟩, fun S₁ hS₁0 hS₁ t (ht : 0 ≤ t) ↦ ?_⟩
  · have hct : clamp1D B (S t) = S t := clamp1D_eq_self (hS_trap t ht)
    simpa only [vc, hct] using hSd t
  · have hIco : ∀ s ∈ Ico 0 t, |S₁ s| ≤ B := by
      have hbd := abs_le_max_of_forcing_damped_Ico (T := t)
        (Q := fun r ↦ 1 + β * (θ - lam * S₁ r) ^ 2)
        (fun r hr ↦ (hS₁ r hr.1).continuousWithinAt.mono Ico_subset_Ici_self)
        (fun r hr ↦ by
          have hd := (hS₁ r hr.1).mono (Ici_subset_Ici.mpr hr.1)
          rwa [salinityField_def] at hd)
        (fun r _ ↦ by linarith [mul_nonneg hβ (sq_nonneg (θ - lam * S₁ r))])
      intro s hs
      have hbs := hbd s hs
      rwa [hS₁0] at hbs
    have hIcc : ∀ s ∈ Icc 0 t, |S₁ s| ≤ B :=
      abs_le_on_Icc_of_Ico ht (by rw [hS₁0]; exact le_max_left _ _) hIco
        ((hS₁ t ht).continuousWithinAt.mono Icc_subset_Ici_self)
    have hS₁_vc : ∀ s ∈ Icc 0 t, HasDerivWithinAt S₁ (vc (S₁ s)) (Icc 0 t) s := fun s hs ↦ by
      have hcs : clamp1D B (S₁ s) = S₁ s := clamp1D_eq_self (hIcc s hs)
      simpa only [vc, hcs] using (hS₁ s hs.1).mono Icc_subset_Ici_self
    exact ODE.eqOn_odeFlow_of_hasDerivWithinAt_Icc hvc_lip le_rfl ht hS₁0 hS₁_vc t ⟨ht, le_rfl⟩

/-- A priori compact trapping bounds for the two-parameter 2D thermohaline ODE: when $\alpha \ge 0$,
$\beta \ge 0$, and $T \ge 0$, every `HasDerivAt` solution $u$ of `reformulated2DField α β lam θ P`
on $[0, T]$ satisfies $|u_1(t)| \le \max(|u_1(0)|, |\theta|)$ and
$|u_2(t)| \le \max(|u_2(0)|, |P|)$ for all $t \in [0, T]$. -/
theorem abs_reformulated2D_le_max_of_solution {α β lam θ P T : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hT : 0 ≤ T) {u : ℝ → ℝ × ℝ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (reformulated2DField α β lam θ P (u t)) t) :
    ∀ t ∈ Icc 0 T,
      |(u t).1| ≤ max |(u 0).1| |θ| ∧ |(u t).2| ≤ max |(u 0).2| |P| := by
  let Q : ℝ → ℝ := fun s ↦ 1 + β * ((u s).1 - lam * (u s).2) ^ 2
  have hQ : ∀ s ∈ Ico 0 T, 1 ≤ Q s := fun s _ ↦ by
    dsimp [Q]; linarith [mul_nonneg hβ (sq_nonneg ((u s).1 - lam * (u s).2))]
  have h1_Ico : ∀ t ∈ Ico 0 T, |(u t).1| ≤ max |(u 0).1| |θ| :=
    abs_le_max_of_relaxation_damped_Ico hα
      (fun s hs ↦
        (hasDerivAt_fst_of (hu s (Ico_subset_Icc_self hs))).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        have hd := (hasDerivAt_fst_of (hu s (Ico_subset_Icc_self hs))).hasDerivWithinAt (s := Ici s)
        rwa [reformulated2DField_fst] at hd) hQ
  have h2_Ico : ∀ t ∈ Ico 0 T, |(u t).2| ≤ max |(u 0).2| |P| :=
    abs_le_max_of_forcing_damped_Ico
      (fun s hs ↦
        (hasDerivAt_snd_of (hu s (Ico_subset_Icc_self hs))).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        have hd := (hasDerivAt_snd_of (hu s (Ico_subset_Icc_self hs))).hasDerivWithinAt (s := Ici s)
        rwa [reformulated2DField_snd] at hd) hQ
  have huT := (hu T ⟨hT, le_rfl⟩).continuousAt
  exact fun t ht ↦
    ⟨abs_le_on_Icc_of_Ico hT (le_max_left _ _) h1_Ico huT.fst.continuousWithinAt t ht,
     abs_le_on_Icc_of_Ico hT (le_max_left _ _) h2_Ico huT.snd.continuousWithinAt t ht⟩

/-- Global forward existence and uniqueness on $[0, \infty)$ for the two-parameter 2D thermohaline
ODE `reformulated2DField α β lam θ P` when $\alpha \ge 0$ and $\beta \ge 0$, with uniform forward
trapping in $[-\max(|u_{0,1}|, |\theta|), \max(|u_{0,1}|, |\theta|)] \times
[-\max(|u_{0,2}|, |P|), \max(|u_{0,2}|, |P|)]$. -/
theorem existsUnique_globalForward_reformulated2DField {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (lam θ P : ℝ) (u₀ : ℝ × ℝ) :
    ∃ u : ℝ → ℝ × ℝ,
      u 0 = u₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        |(u t).1| ≤ max |u₀.1| |θ| ∧ |(u t).2| ≤ max |u₀.2| |P| ∧
        HasDerivAt u (reformulated2DField α β lam θ P (u t)) t) ∧
      ∀ u₁ : ℝ → ℝ × ℝ, u₁ 0 = u₀ →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt u₁ (reformulated2DField α β lam θ P (u₁ t)) (Ici 0) t) →
        EqOn u₁ u (Ici 0) := by
  let B₁ : ℝ := max |u₀.1| |θ|
  let B₂ : ℝ := max |u₀.2| |P|
  have hB₁ : 0 ≤ B₁ := (abs_nonneg θ).trans (le_max_right _ _)
  have hB₂ : 0 ≤ B₂ := (abs_nonneg P).trans (le_max_right _ _)
  let vc : ℝ × ℝ → ℝ × ℝ := fun w ↦ reformulated2DField α β lam θ P (clamp2D B₁ B₂ w)
  obtain ⟨K, hvc_lip⟩ := lipschitzWith_reformulated2DField_clamp hα hβ hB₁ hB₂ lam θ P
  let u : ℝ → ℝ × ℝ := fun t ↦ ODE.odeFlow vc t u₀
  have hu0 : u 0 = u₀ := ODE.odeFlow_zero vc u₀
  have hud : ∀ t : ℝ, HasDerivAt u (vc (u t)) t := ODE.hasDerivAt_odeFlow hvc_lip u₀
  have hu_trap : ∀ t ∈ Ici (0 : ℝ), |(u t).1| ≤ B₁ ∧ |(u t).2| ≤ B₂ := by
    intro t (ht : 0 ≤ t)
    let T : ℝ := t + 1
    have hcont1 : ContinuousOn (fun s ↦ (u s).1) (Ico 0 T) :=
      fun s _ ↦ (hasDerivAt_fst_of (hud s)).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn (fun s ↦ (u s).2) (Ico 0 T) :=
      fun s _ ↦ (hasDerivAt_snd_of (hud s)).continuousAt.continuousWithinAt
    have h1_up : ∀ s ∈ Ico 0 T, (u s).1 ≤ B₁ :=
      le_of_hasDerivWithinAt_nonpos_of_gt hcont1
        (fun s _ ↦ (hasDerivAt_fst_of (hud s)).hasDerivWithinAt)
        (by rw [hu0]; exact (le_abs_self u₀.1).trans (le_max_left _ _))
        fun s _ hgt ↦ by
          dsimp [vc]
          rw [reformulated2DField_fst, clamp2D, clamp1D_eq_of_gt hB₁ hgt]
          have hθB : θ ≤ B₁ := (le_abs_self θ).trans (le_max_right _ _)
          have hQ : 1 ≤ 1 + β * (B₁ - lam * clamp1D B₂ (u s).2) ^ 2 := by
            linarith [mul_nonneg hβ (sq_nonneg (B₁ - lam * clamp1D B₂ (u s).2))]
          linarith [mul_nonneg hα (show 0 ≤ B₁ - θ by linarith), le_mul_of_one_le_right hB₁ hQ]
    have h1_low : ∀ s ∈ Ico 0 T, -(u s).1 ≤ B₁ :=
      le_of_hasDerivWithinAt_nonpos_of_gt hcont1.neg
        (fun s _ ↦ (hasDerivAt_fst_of (hud s)).neg.hasDerivWithinAt)
        (by rw [hu0]; exact (neg_le_abs u₀.1).trans (le_max_left _ _))
        fun s _ hgt ↦ by
          dsimp [vc]
          rw [reformulated2DField_fst, clamp2D, clamp1D_eq_neg_of_lt hB₁ hgt]
          have hθB : -θ ≤ B₁ := (neg_le_abs θ).trans (le_max_right _ _)
          have hQ : 1 ≤ 1 + β * (-B₁ - lam * clamp1D B₂ (u s).2) ^ 2 := by
            linarith [mul_nonneg hβ (sq_nonneg (-B₁ - lam * clamp1D B₂ (u s).2))]
          linarith [mul_nonneg hα (show 0 ≤ B₁ + θ by linarith), le_mul_of_one_le_right hB₁ hQ]
    have h2_up : ∀ s ∈ Ico 0 T, (u s).2 ≤ B₂ :=
      le_of_hasDerivWithinAt_nonpos_of_gt hcont2
        (fun s _ ↦ (hasDerivAt_snd_of (hud s)).hasDerivWithinAt)
        (by rw [hu0]; exact (le_abs_self u₀.2).trans (le_max_left _ _))
        fun s _ hgt ↦ by
          dsimp [vc]
          rw [reformulated2DField_snd, clamp2D, clamp1D_eq_of_gt hB₂ hgt]
          have hPB : P ≤ B₂ := (le_abs_self P).trans (le_max_right _ _)
          have hQ : 1 ≤ 1 + β * (clamp1D B₁ (u s).1 - lam * B₂) ^ 2 := by
            linarith [mul_nonneg hβ (sq_nonneg (clamp1D B₁ (u s).1 - lam * B₂))]
          linarith [le_mul_of_one_le_right hB₂ hQ]
    have h2_low : ∀ s ∈ Ico 0 T, -(u s).2 ≤ B₂ :=
      le_of_hasDerivWithinAt_nonpos_of_gt hcont2.neg
        (fun s _ ↦ (hasDerivAt_snd_of (hud s)).neg.hasDerivWithinAt)
        (by rw [hu0]; exact (neg_le_abs u₀.2).trans (le_max_left _ _))
        fun s _ hgt ↦ by
          dsimp [vc]
          rw [reformulated2DField_snd, clamp2D, clamp1D_eq_neg_of_lt hB₂ hgt]
          have hPB : -P ≤ B₂ := (neg_le_abs P).trans (le_max_right _ _)
          have hQ : 1 ≤ 1 + β * (clamp1D B₁ (u s).1 - lam * (-B₂)) ^ 2 := by
            linarith [mul_nonneg hβ (sq_nonneg (clamp1D B₁ (u s).1 - lam * (-B₂)))]
          linarith [le_mul_of_one_le_right hB₂ hQ]
    exact ⟨abs_le.mpr ⟨by linarith [h1_low t ⟨ht, lt_add_one t⟩], h1_up t ⟨ht, lt_add_one t⟩⟩,
      abs_le.mpr ⟨by linarith [h2_low t ⟨ht, lt_add_one t⟩], h2_up t ⟨ht, lt_add_one t⟩⟩⟩
  refine ⟨u, hu0, fun t ht ↦ ⟨(hu_trap t ht).1, (hu_trap t ht).2, ?_⟩,
    fun u₁ hu₁0 hu₁ t (ht : 0 ≤ t) ↦ ?_⟩
  · have hct : clamp2D B₁ B₂ (u t) = u t :=
      clamp2D_eq_self (hu_trap t ht).1 (hu_trap t ht).2
    simpa only [vc, hct] using hud t
  · let Q : ℝ → ℝ := fun s ↦ 1 + β * ((u₁ s).1 - lam * (u₁ s).2) ^ 2
    have hQ : ∀ s ∈ Ico 0 t, 1 ≤ Q s := fun s _ ↦ by
      dsimp [Q]; linarith [mul_nonneg hβ (sq_nonneg ((u₁ s).1 - lam * (u₁ s).2))]
    have h1_Ico : ∀ s ∈ Ico 0 t, |(u₁ s).1| ≤ B₁ := by
      have hb := abs_le_max_of_relaxation_damped_Ico (y := fun r ↦ (u₁ r).1) hα
        (fun r hr ↦
          (continuous_fst.continuousAt.comp_continuousWithinAt
            ((hu₁ r hr.1).continuousWithinAt.mono Ico_subset_Ici_self)))
        (fun r hr ↦ by
          have hd := hasDerivWithinAt_fst_of ((hu₁ r hr.1).mono (Ici_subset_Ici.mpr hr.1))
          rwa [reformulated2DField_fst] at hd) hQ
      intro s hs; have hbs := hb s hs; rwa [hu₁0] at hbs
    have h2_Ico : ∀ s ∈ Ico 0 t, |(u₁ s).2| ≤ B₂ := by
      have hb := abs_le_max_of_forcing_damped_Ico (y := fun r ↦ (u₁ r).2)
        (fun r hr ↦
          (continuous_snd.continuousAt.comp_continuousWithinAt
            ((hu₁ r hr.1).continuousWithinAt.mono Ico_subset_Ici_self)))
        (fun r hr ↦ by
          have hd := hasDerivWithinAt_snd_of ((hu₁ r hr.1).mono (Ici_subset_Ici.mpr hr.1))
          rwa [reformulated2DField_snd] at hd) hQ
      intro s hs; have hbs := hb s hs; rwa [hu₁0] at hbs
    have hcontT : ContinuousWithinAt u₁ (Icc 0 t) t :=
      (hu₁ t ht).continuousWithinAt.mono Icc_subset_Ici_self
    have h1_Icc : ∀ s ∈ Icc 0 t, |(u₁ s).1| ≤ B₁ :=
      abs_le_on_Icc_of_Ico ht (by rw [hu₁0]; exact le_max_left _ _) h1_Ico
        (continuous_fst.continuousAt.comp_continuousWithinAt hcontT)
    have h2_Icc : ∀ s ∈ Icc 0 t, |(u₁ s).2| ≤ B₂ :=
      abs_le_on_Icc_of_Ico ht (by rw [hu₁0]; exact le_max_left _ _) h2_Ico
        (continuous_snd.continuousAt.comp_continuousWithinAt hcontT)
    have hu₁_vc : ∀ s ∈ Icc 0 t, HasDerivWithinAt u₁ (vc (u₁ s)) (Icc 0 t) s := fun s hs ↦ by
      have hcs : clamp2D B₁ B₂ (u₁ s) = u₁ s := clamp2D_eq_self (h1_Icc s hs) (h2_Icc s hs)
      simpa only [vc, hcs] using (hu₁ s hs.1).mono Icc_subset_Ici_self
    exact ODE.eqOn_odeFlow_of_hasDerivWithinAt_Icc hvc_lip le_rfl ht hu₁0 hu₁_vc t ⟨ht, le_rfl⟩

/-- Quantitative fast-slow Tikhonov singular-perturbation theorem on $[0, T]$: for $\beta \ge 0$
and $T \ge 0$, there exists a constant $C \ge 0$ depending only on
$(\beta, \lambda, \theta, P, T_0, S_0, T)$ (and completely independent of the fast-to-slow
timescale ratio $\alpha$) such that for every $\alpha \ge 1$, every solution $u$ of
`reformulated2DField α β lam θ P` on $[0, T]$ with $u(0) = (T_0, S_0)$, and every solution
$S_{\mathrm{red}}$ of `salinityField β lam θ P` on $[0, T]$ with $S_{\mathrm{red}}(0) = S_0$,
all $t \in [0, T]$ satisfy
$|(u(t))_1 - \theta| \le |T_0 - \theta| e^{-\alpha t} + C / \alpha$ and
$|(u(t))_2 - S_{\mathrm{red}}(t)| \le C / \alpha$. -/
theorem fastSlow_salinity_error_le_div_alpha {β : ℝ} (hβ : 0 ≤ β)
    (lam θ P T₀ S₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ α ≥ 1, ∀ (u : ℝ → ℝ × ℝ) (S_red : ℝ → ℝ),
      u 0 = (T₀, S₀) → S_red 0 = S₀ →
      (∀ t ∈ Icc 0 T, HasDerivAt u (reformulated2DField α β lam θ P (u t)) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt S_red (salinityField β lam θ P (S_red t)) t) →
      ∀ t ∈ Icc 0 T,
        |(u t).1 - θ| ≤ |T₀ - θ| * Real.exp (-α * t) + C / α ∧
        |(u t).2 - S_red t| ≤ C / α := by
  let R_T : ℝ := max |T₀| |θ|
  let R_S : ℝ := max |S₀| |P|
  have hRT : 0 ≤ R_T := (abs_nonneg θ).trans (le_max_right _ _)
  have hRS : 0 ≤ R_S := (abs_nonneg P).trans (le_max_right _ _)
  let M₀ : ℝ := R_T * (1 + β * (R_T + |lam| * R_S) ^ 2)
  let L_S : ℝ := 1 + β * R_T ^ 2 + 4 * β * |lam| * R_T * R_S + 3 * β * |lam| ^ 2 * R_S ^ 2
  let L_T : ℝ := 2 * β * R_S * (R_T + |lam| * R_S)
  let A : ℝ := L_T * |T₀ - θ|
  let B : ℝ := L_T * M₀
  let C_slow : ℝ := (A + B / L_S) * Real.exp (L_S * T)
  let C : ℝ := max M₀ C_slow
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hLS_pos : 0 < L_S := by
    have hnn : 0 ≤ β * R_T ^ 2 + 4 * β * |lam| * R_T * R_S + 3 * β * |lam| ^ 2 * R_S ^ 2 := by
      positivity
    dsimp [L_S]; linarith
  have hLT : 0 ≤ L_T := by dsimp [L_T]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C, le_max_of_le_left hM₀, fun α hα u S_red hu0 hS0 hu hS t ht ↦ ?_⟩
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hα_nn : 0 ≤ α := hα_pos.le
  have hu_trap : ∀ s ∈ Icc 0 T, |(u s).1| ≤ R_T ∧ |(u s).2| ≤ R_S := fun s hs ↦ by
    have hb := abs_reformulated2D_le_max_of_solution hα_nn hβ hT hu s hs
    rwa [hu0] at hb
  have hS_trap : ∀ s ∈ Icc 0 T, |S_red s| ≤ R_S := fun s hs ↦ by
    have hb := abs_salinity_le_max_of_solution hβ hT hS s hs
    rwa [hS0] at hb
  -- Fast temperature component bound via right-derivative Grönwall comparison.
  let w : ℝ → ℝ := fun s ↦ (u s).1 - θ
  let rem : ℝ → ℝ := fun s ↦ -(u s).1 * (1 + β * ((u s).1 - lam * (u s).2) ^ 2)
  have hrem_bd : ∀ s ∈ Icc 0 T, |rem s| ≤ M₀ := fun s hs ↦ by
    dsimp [rem, M₀]
    have hq_nn : 0 ≤ 1 + β * ((u s).1 - lam * (u s).2) ^ 2 := by positivity
    rw [abs_mul, abs_neg, abs_of_nonneg hq_nn]
    have hdiff : |(u s).1 - lam * (u s).2| ≤ R_T + |lam| * R_S := by
      have h1 := abs_sub ((u s).1) (lam * (u s).2)
      rw [abs_mul] at h1
      linarith [(hu_trap s hs).1, mul_le_mul_of_nonneg_left (hu_trap s hs).2 (abs_nonneg lam)]
    have hsq : ((u s).1 - lam * (u s).2) ^ 2 ≤ (R_T + |lam| * R_S) ^ 2 := by
      rw [← sq_abs ((u s).1 - lam * (u s).2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    exact mul_le_mul (hu_trap s hs).1 (by linarith [mul_le_mul_of_nonneg_left hsq hβ]) hq_nn hRT
  have hu1_cont : ContinuousOn (fun s ↦ (u s).1) (Icc 0 T) :=
    fun s hs ↦ (hasDerivAt_fst_of (hu s hs)).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Icc 0 T) := hu1_cont.sub continuousOn_const
  have hw_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt w (-α * w s + rem s) (Ici s) s := fun s hs ↦ by
    have hd := ((hasDerivAt_fst_of (hu s (Ico_subset_Icc_self hs))).sub_const θ).hasDerivWithinAt
      (s := Ici s)
    rw [reformulated2DField_fst] at hd
    exact hd.congr_deriv (by dsimp [w, rem]; ring)
  have hw_bound : ∀ s ∈ Icc 0 T, |w s| ≤ |T₀ - θ| * Real.exp (-α * s) + M₀ / α := fun s hs ↦ by
    have h_up := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun r ↦ w r - M₀ / α) (V' := fun r ↦ -α * w r + rem r) (a := 0) (b := T) (lam := α)
      (hw_cont.sub continuousOn_const) (fun r hr ↦ (hw_deriv r hr).sub_const (M₀ / α))
      (fun r hr ↦ by
        have h1 := (le_abs_self (rem r)).trans (hrem_bd r (Ico_subset_Icc_self hr))
        have h2 : -α * (w r - M₀ / α) = -α * w r + M₀ := by field_simp; ring
        linarith) hs
    have h_low := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun r ↦ -w r - M₀ / α) (V' := fun r ↦ α * w r - rem r) (a := 0) (b := T) (lam := α)
      (hw_cont.neg.sub continuousOn_const)
      (fun r hr ↦ ((hw_deriv r hr).neg.sub_const (M₀ / α)).congr_deriv (by ring))
      (fun r hr ↦ by
        have h1 := (neg_le_abs (rem r)).trans (hrem_bd r (Ico_subset_Icc_self hr))
        have h2 : -α * (-w r - M₀ / α) = α * w r + M₀ := by field_simp; ring
        linarith) hs
    have hw0 : w 0 = T₀ - θ := by dsimp [w]; rw [hu0]
    rw [hw0, sub_zero] at h_up h_low
    have hexp_pos : 0 ≤ Real.exp (-α * s) := (Real.exp_pos _).le
    have hMα_nn : 0 ≤ M₀ / α * Real.exp (-α * s) := mul_nonneg (div_nonneg hM₀ hα_nn) hexp_pos
    exact abs_le.mpr
      ⟨by linarith [mul_le_mul_of_nonneg_right (neg_le_abs (T₀ - θ)) hexp_pos],
       by linarith [mul_le_mul_of_nonneg_right (le_abs_self (T₀ - θ)) hexp_pos]⟩
  -- Slow salinity error bound via Grönwall right-slope comparison and smooth comparison φ.
  let d : ℝ → ℝ := fun s ↦ (u s).2 - S_red s
  let d' : ℝ → ℝ := fun s ↦
    (reformulated2DField α β lam θ P (u s)).2 - salinityField β lam θ P (S_red s)
  let φ : ℝ → ℝ := fun s ↦
    A / (L_S + α) * (Real.exp (L_S * s) - Real.exp (-α * s)) +
      B / (L_S * α) * (Real.exp (L_S * s) - 1)
  let φ' : ℝ → ℝ := fun s ↦ L_S * φ s + A * Real.exp (-α * s) + B / α
  have hLα_pos : 0 < L_S + α := by positivity
  have hLSα_pos : 0 < L_S * α := by positivity
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have he1 : HasDerivAt (fun r ↦ Real.exp (L_S * r)) (L_S * Real.exp (L_S * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul L_S).exp
    have he2 : HasDerivAt (fun r ↦ Real.exp (-α * r)) (-α * Real.exp (-α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-α)).exp
    refine (((he1.sub he2).const_mul (A / (L_S + α))).add
      ((he1.sub_const 1).const_mul (B / (L_S * α)))).congr_deriv ?_
    dsimp [φ', φ]
    have hne1 : L_S + α ≠ 0 := hLα_pos.ne'
    have hne2 : L_S ≠ 0 := hLS_pos.ne'
    have hne3 : α ≠ 0 := hα_pos.ne'
    field_simp
    ring
  have hu2_cont : ContinuousOn (fun s ↦ (u s).2) (Icc 0 T) :=
    fun s hs ↦ (hasDerivAt_snd_of (hu s hs)).continuousAt.continuousWithinAt
  have hSr_cont : ContinuousOn S_red (Icc 0 T) :=
    fun s hs ↦ (hS s hs).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt
  have hd_cont : ContinuousOn (fun s ↦ |d s| - φ s) (Icc 0 T) :=
    (hu2_cont.sub hSr_cont).abs.sub hφ_cont
  have hd_liminf : ∀ s ∈ Ico 0 T, ∀ r, |d' s| - φ' s < r →
      ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * ((|d z| - φ z) - (|d s| - φ s)) < r := by
    intro s hs r hr
    have hds : HasDerivAt d (d' s) s :=
      (hasDerivAt_snd_of (hu s (Ico_subset_Icc_self hs))).sub
        (hS s (Ico_subset_Icc_self hs))
    have htend_d : Tendsto (fun z ↦ |slope d s z|) (𝓝[>] s) (𝓝 |d' s|) :=
      ((hasDerivAt_iff_tendsto_slope.mp hds).mono_left
        (nhdsWithin_mono s fun _ hz ↦ ne_of_gt hz)).abs
    have htend_φ : Tendsto (slope φ s) (𝓝[>] s) (𝓝 (φ' s)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hφ_deriv s)).mono_left
        (nhdsWithin_mono s fun _ hz ↦ ne_of_gt hz)
    have htend : Tendsto (fun z ↦ |slope d s z| - slope φ s z) (𝓝[>] s) (𝓝 (|d' s| - φ' s)) :=
      htend_d.sub htend_φ
    have hev : ∀ᶠ z in 𝓝[>] s, (z - s)⁻¹ * ((|d z| - φ z) - (|d s| - φ s)) < r := by
      filter_upwards [htend.eventually (Iio_mem_nhds hr), self_mem_nhdsWithin] with z hz_lt hz_gt
      have hpos : 0 < z - s := sub_pos.mpr hz_gt
      have hinv : 0 ≤ (z - s)⁻¹ := (inv_pos.mpr hpos).le
      have h1 : (z - s)⁻¹ * (|d z| - |d s|) ≤ |slope d s z| := by
        rw [slope_def_module, smul_eq_mul, abs_mul, abs_of_nonneg hinv]
        exact mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (d z) (d s)) hinv
      have h2 : (z - s)⁻¹ * (φ z - φ s) = slope φ s z := by
        rw [slope_def_module, smul_eq_mul]
      have hsub_eq : (z - s)⁻¹ * ((|d z| - φ z) - (|d s| - φ s)) =
          (z - s)⁻¹ * (|d z| - |d s|) - (z - s)⁻¹ * (φ z - φ s) := by ring
      rw [hsub_eq, h2]
      linarith
    exact hev.frequently
  have hd_le_φ : |d t| ≤ φ t := by
    have hd0 : d 0 = 0 := by dsimp [d]; rw [hu0, hS0, sub_self]
    have hφ0 : φ 0 = 0 := by dsimp [φ]; simp
    have hcmp := le_gronwallBound_of_liminf_deriv_right_le
      (f := fun r ↦ |d r| - φ r) (f' := fun r ↦ |d' r| - φ' r)
      (δ := 0) (K := L_S) (ε := 0) (a := 0) (b := T) hd_cont hd_liminf
      (by simp [hd0, hφ0])
      (fun s hs ↦ by
        have hs_Icc := Ico_subset_Icc_self hs
        have hd'_bd : |d' s| ≤ L_S * |d s| + L_T * |w s| := by
          dsimp [d', L_S, L_T, d, w]
          rw [reformulated2DField_snd, salinityField_def]
          exact salinity_rhs_sub_abs_le hβ hRT hRS (hu_trap s hs_Icc).1 (le_max_right _ _)
            (hu_trap s hs_Icc).2 (hS_trap s hs_Icc)
        have hw_s := mul_le_mul_of_nonneg_left (hw_bound s hs_Icc) hLT
        have hAB : L_T * (|T₀ - θ| * Real.exp (-α * s) + M₀ / α) =
            A * Real.exp (-α * s) + B / α := by dsimp [A, B]; ring
        rw [hAB] at hw_s
        dsimp [φ']
        linarith) t ht
    rw [gronwallBound_ε0_δ0] at hcmp
    linarith
  have hφ_le : φ t ≤ C_slow / α := by
    have hexp_le : Real.exp (L_S * t) ≤ Real.exp (L_S * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hLS_pos.le)
    have he_diff1 : Real.exp (L_S * t) - Real.exp (-α * t) ≤ Real.exp (L_S * T) := by
      linarith [Real.exp_pos (-α * t)]
    have he_nn1 : 0 ≤ Real.exp (L_S * t) - Real.exp (-α * t) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [ht.1]))
    have he_diff2 : Real.exp (L_S * t) - 1 ≤ Real.exp (L_S * T) := by linarith
    have hterm1 : A / (L_S + α) * (Real.exp (L_S * t) - Real.exp (-α * t)) ≤
        (A / α) * Real.exp (L_S * T) :=
      mul_le_mul (div_le_div_of_nonneg_left hA hα_pos (by linarith)) he_diff1 he_nn1
        (div_nonneg hA hα_nn)
    have hterm2 : B / (L_S * α) * (Real.exp (L_S * t) - 1) ≤
        (B / (L_S * α)) * Real.exp (L_S * T) :=
      mul_le_mul_of_nonneg_left he_diff2 (div_nonneg hB hLSα_pos.le)
    have hsum_eq : (A / α) * Real.exp (L_S * T) + (B / (L_S * α)) * Real.exp (L_S * T) =
        C_slow / α := by dsimp [C_slow]; rw [div_mul_eq_div_div]; ring
    dsimp [φ]; linarith
  refine ⟨?_, ?_⟩
  · linarith [hw_bound t ht, div_le_div_of_nonneg_right (le_max_left M₀ C_slow) hα_nn]
  · exact (hd_le_φ.trans hφ_le).trans (div_le_div_of_nonneg_right (le_max_right M₀ C_slow) hα_nn)

/-- Uniform convergence on $[0, T]$ as $\alpha \to \infty$ of the slow salinity component
$t \mapsto (u_\alpha(t))_2$ of `reformulated2DField α β lam θ P` toward the critical-manifold
solution $S_{\mathrm{red}}$ of `salinityField β lam θ P`. -/
theorem tendsto_fastSlow_salinity_error_zero {β : ℝ} (hβ : 0 ≤ β)
    (lam θ P T₀ S₀ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ → ℝ × ℝ} {S_red : ℝ → ℝ}
    (hu0 : ∀ α ≥ 1, u α 0 = (T₀, S₀)) (hS0 : S_red 0 = S₀)
    (hu : ∀ α ≥ 1, ∀ t ∈ Icc 0 T, HasDerivAt (u α) (reformulated2DField α β lam θ P (u α t)) t)
    (hS : ∀ t ∈ Icc 0 T, HasDerivAt S_red (salinityField β lam θ P (S_red t)) t) :
    TendstoUniformlyOn (fun α t ↦ (u α t).2) S_red atTop (Icc 0 T) := by
  obtain ⟨C, _, hbound⟩ := fastSlow_salinity_error_le_div_alpha hβ lam θ P T₀ S₀ hT
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hten : Tendsto (fun α : ℝ ↦ C / α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hten.eventually (gt_mem_nhds hε)]
    with α hα hlt t ht
  rw [Real.dist_eq, abs_sub_comm]
  exact (hbound α hα (u α) S_red (hu0 α hα) hS0 (hu α hα) hS t ht).2.trans_lt hlt

/-- Supremum-norm convergence $\sup_{t \in [0, T]} |(u_\alpha(t))_2 - S_{\mathrm{red}}(t)| \to 0$
as $\alpha \to \infty$ for the fast-slow salinity reduction on $[0, T]$. -/
theorem tendsto_sSup_fastSlow_salinity_error_zero {β : ℝ} (hβ : 0 ≤ β)
    (lam θ P T₀ S₀ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ → ℝ × ℝ} {S_red : ℝ → ℝ}
    (hu0 : ∀ α ≥ 1, u α 0 = (T₀, S₀)) (hS0 : S_red 0 = S₀)
    (hu : ∀ α ≥ 1, ∀ t ∈ Icc 0 T, HasDerivAt (u α) (reformulated2DField α β lam θ P (u α t)) t)
    (hS : ∀ t ∈ Icc 0 T, HasDerivAt S_red (salinityField β lam θ P (S_red t)) t) :
    Tendsto (fun α ↦ sSup ((fun t ↦ |(u α t).2 - S_red t|) '' Icc 0 T)) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := fastSlow_salinity_error_le_div_alpha hβ lam θ P T₀ S₀ hT
  have hten : Tendsto (fun α : ℝ ↦ C / α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hten ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with α hα
    have hbdd : BddAbove ((fun t ↦ |(u α t).2 - S_red t|) '' Icc 0 T) :=
      ⟨C / α, by rintro _ ⟨t, ht, rfl⟩; exact (hbound α hα (u α) S_red (hu0 α hα) hS0
        (hu α hα) hS t ht).2⟩
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hT⟩, rfl⟩)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with α hα
    refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hbound α hα (u α) S_red (hu0 α hα) hS0 (hu α hα) hS t ht).2

/-- Away from the initial boundary layer ($\delta > 0$, $\delta \le T$), the fast temperature
component $t \mapsto (u_\alpha(t))_1$ converges uniformly on $[\delta, T]$ to the relaxation
equilibrium $\theta$ as $\alpha \to \infty$. -/
theorem tendstoUniformlyOn_fastSlow_temperature {β : ℝ} (hβ : 0 ≤ β)
    (lam θ P T₀ S₀ : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T)
    {u : ℝ → ℝ → ℝ × ℝ}
    (hu0 : ∀ α ≥ 1, u α 0 = (T₀, S₀))
    (hu : ∀ α ≥ 1, ∀ t ∈ Icc 0 T, HasDerivAt (u α) (reformulated2DField α β lam θ P (u α t)) t) :
    TendstoUniformlyOn (fun α t ↦ (u α t).1) (fun _ ↦ θ) atTop (Icc δ T) := by
  have hT : 0 ≤ T := hδ.le.trans hδT
  obtain ⟨S_red, hS0, hS_all, -⟩ := existsUnique_globalForward_salinityField hβ lam θ P S₀
  have hS : ∀ t ∈ Icc 0 T, HasDerivAt S_red (salinityField β lam θ P (S_red t)) t :=
    fun t ht ↦ (hS_all t ht.1).2
  obtain ⟨C, _, hbound⟩ := fastSlow_salinity_error_le_div_alpha hβ lam θ P T₀ S₀ hT
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hten_exp : Tendsto (fun α : ℝ ↦ |T₀ - θ| * Real.exp (-α * δ)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun α : ℝ ↦ -(δ * α)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hδ)
    have he : Tendsto (fun α : ℝ ↦ Real.exp (-α * δ)) atTop (𝓝 0) := by
      have hfn : (fun α : ℝ ↦ Real.exp (-α * δ)) = fun α : ℝ ↦ Real.exp (-(δ * α)) := by
        ext α; congr 1; ring
      rw [hfn]
      exact Real.tendsto_exp_atBot.comp hlin
    simpa using he.const_mul |T₀ - θ|
  have hten_div : Tendsto (fun α : ℝ ↦ C / α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hten_sum : Tendsto (fun α : ℝ ↦ |T₀ - θ| * Real.exp (-α * δ) + C / α) atTop (𝓝 0) := by
    simpa using hten_exp.add hten_div
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hten_sum.eventually (gt_mem_nhds hε)]
    with α hα hlt t ht
  have ht_Icc : t ∈ Icc 0 T := ⟨hδ.le.trans ht.1, ht.2⟩
  have h1 := (hbound α hα (u α) S_red (hu0 α hα) hS0 (hu α hα) hS t ht_Icc).1
  have hexp_mono : Real.exp (-α * t) ≤ Real.exp (-α * δ) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.1, hα])
  have hmul_mono := mul_le_mul_of_nonneg_left hexp_mono (abs_nonneg (T₀ - θ))
  rw [Real.dist_eq, abs_sub_comm]
  exact (h1.trans (by linarith)).trans_lt hlt

end Papers.arxiv_2602_11542

end

end

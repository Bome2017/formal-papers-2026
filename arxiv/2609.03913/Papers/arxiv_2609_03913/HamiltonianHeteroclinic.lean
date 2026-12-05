module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xin Xie, "Electromechanical Domain Wall
   Propagation in Dielectric Elastomers: An Exact Geometric Resolution via Conformal Mapping",
   arXiv:2609.03913 (v1), https://arxiv.org/abs/2609.03913. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.03913/README.md.
-/

public import Papers.arxiv_2609_03913.VariationalTopologicalMass
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hamiltonian Topology, Maxwell Equal-Area Immunity, and Exact Heteroclinic Orbit

This module formalizes Section VI (Equations (13)–(15)) of Yu-Xin Xie,
*Electromechanical Domain Wall Propagation in Dielectric Elastomers: An Exact Geometric
Resolution via Conformal Mapping* (`arXiv:2609.03913v1`).

## Main declarations

- `Papers.«arxiv-2609.03913».canonicalMomentum`,
  `Papers.«arxiv-2609.03913».domainWallHamiltonian`,
  `Papers.«arxiv-2609.03913».domainWallHamiltonian_eq_legendreTransform`: The canonical momentum
  $p = \partial\mathcal{L}/\partial\lambda_X = M(\lambda)\lambda_X$ and Hamiltonian first integral
  $\mathcal{H} = \frac{1}{2}M(\lambda)\lambda_X^2 - \mathcal{L}_0(\lambda)$ (Equation (13)).
- `Papers.«arxiv-2609.03913».eulerLagrangeResidual`,
  `Papers.«arxiv-2609.03913».hasDerivAt_domainWallHamiltonian_along_trajectory`,
  `Papers.«arxiv-2609.03913».deriv_domainWallHamiltonian_eq_zero_of_eulerLagrange`,
  `Papers.«arxiv-2609.03913».hamiltonian_const_and_maxwellEqualArea_of_global_eulerLagrange`:
  Exact spatial conservation $\mathrm{d}\mathcal{H}/\mathrm{d}X = 0$ along solutions of the
  Euler-Lagrange equation and global constancy yielding far-field Maxwell equal-area coexistence.
- `Papers.«arxiv-2609.03913».maxwellEqualArea_of_hamiltonianCoexistence`,
  `Papers.«arxiv-2609.03913».maxwellEqualArea_integral_eq_zero`: Topological immunity of the
  two-phase coexistence condition $\mathcal{L}_0(\lambda_1) = \mathcal{L}_0(\lambda_2)$ and the
  Maxwell equal-area rule
  $\int_{\lambda_1}^{\lambda_2} \mathcal{L}_0'(\lambda)\,\mathrm{d}\lambda = 0$
  to the higher-order interfacial metric $M(\lambda)$.
- `Papers.«arxiv-2609.03913».heteroclinicSlope`,
  `Papers.«arxiv-2609.03913».hamiltonian_eq_farField_iff_heteroclinicOrbit`,
  `Papers.«arxiv-2609.03913».heteroclinicProfileDisplacement`,
  `Papers.«arxiv-2609.03913».heteroclinicProfileX_eq_displacement`,
  `Papers.«arxiv-2609.03913».heteroclinicProfileKernel_not_intervalIntegrable_at_saddle`: The
  exact heteroclinic orbit
  $\lambda_X = \pm \frac{4\sqrt{3}\lambda^2}{\sqrt{\varepsilon V_0^2 H}}
  \sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}$ (Equation (14)), the interior-anchored
  spatial displacement integral $X(\lambda) - X(\lambda_0)$ (Equation (15), repaired per
  `README.md#formalization-notes`), and non-integrability of the literal saddle lower limit
  $\lambda_1$.
-/

public section

namespace Papers.arxiv_2609_03913

open Filter Interval intervalIntegral MeasureTheory Real Set

/-! ## Section VI.A: First Integral and Maxwell Equal-Area Rule -/

/-- Canonical momentum $p = \partial\mathcal{L}/\partial\lambda_X = M(\lambda)\lambda_X$
conjugate to $\lambda_X$ (`m0903a.tex:137`). -/
noncomputable def canonicalMomentum (ε V₀ H lam dlam : ℝ) : ℝ :=
  topologicalMass ε V₀ H lam * dlam

theorem canonicalMomentum_def (ε V₀ H lam dlam : ℝ) :
    canonicalMomentum ε V₀ H lam dlam = topologicalMass ε V₀ H lam * dlam := by
  rfl

/-- Partial derivative of the localized Lagrangian $\mathcal{L}(\lambda, \lambda_X)$ with respect
to $\lambda_X$ equals the canonical momentum $p = M(\lambda)\lambda_X$. -/
theorem hasDerivAt_localizedLagrangian_dlam (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam dlam : ℝ) :
    HasDerivAt (fun v : ℝ => localizedLagrangian H ε V₀ W lam v)
      (canonicalMomentum ε V₀ H lam dlam) dlam := by
  simp only [localizedLagrangian_def, canonicalMomentum_def, topologicalMass_apply]
  have hpow := hasDerivAt_pow 2 dlam
  have hkin := hpow.const_mul (ε * V₀ ^ 2 * H / (48 * lam ^ 4))
  have hfull := hkin.const_add (H * W lam - ε * V₀ ^ 2 * lam ^ 2 / (2 * H))
  refine hfull.congr_deriv ?_
  ring

/-- **Equation (13) (Domain-Wall Hamiltonian First Integral, `m0903a.tex:137–140`)**:
$$\mathcal{H}(\lambda, \lambda_X) =
\frac{1}{2} M(\lambda) \lambda_X^2 - \mathcal{L}_0(\lambda).$$ -/
noncomputable def domainWallHamiltonian (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam dlam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * topologicalMass ε V₀ H lam * dlam ^ 2 -
    uniformLagrangian H ε V₀ W lam

theorem domainWallHamiltonian_def (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam dlam : ℝ) :
    domainWallHamiltonian H ε V₀ W lam dlam =
      (1 / 2 : ℝ) * topologicalMass ε V₀ H lam * dlam ^ 2 -
        uniformLagrangian H ε V₀ W lam := by
  rfl

/-- **Legendre Transformation Identity (`m0903a.tex:137–140`)**:
$$\mathcal{H}(\lambda, \lambda_X) =
\frac{\partial\mathcal{L}}{\partial\lambda_X} \lambda_X - \mathcal{L}(\lambda, \lambda_X).$$ -/
theorem domainWallHamiltonian_eq_legendreTransform (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam dlam : ℝ) (hH : H ≠ 0) :
    canonicalMomentum ε V₀ H lam dlam * dlam -
        localizedLagrangian H ε V₀ W lam dlam =
      domainWallHamiltonian H ε V₀ W lam dlam := by
  rw [canonicalMomentum_def, localizedLagrangian_eq_sigmaModel H ε V₀ W lam dlam hH,
    domainWallHamiltonian_def]
  ring

/-- At any homogeneous state where $\lambda_X = 0$, the Hamiltonian evaluates to
$\mathcal{H}(\lambda, 0) = -\mathcal{L}_0(\lambda)$ (`m0903a.tex:141`). -/
@[simp]
theorem domainWallHamiltonian_zero_grad (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam : ℝ) :
    domainWallHamiltonian H ε V₀ W lam 0 = -uniformLagrangian H ε V₀ W lam := by
  simp [domainWallHamiltonian]

/-- Derivative of the topological mass $M(\lambda) = \frac{\varepsilon V_0^2 H}{24 \lambda^4}$
with respect to stretch $\lambda$:
$$M'(\lambda) = -\frac{\varepsilon V_0^2 H}{6 \lambda^5} = -\frac{4}{\lambda} M(\lambda).$$ -/
theorem hasDerivAt_topologicalMass {ε V₀ H lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (topologicalMass ε V₀ H)
      (-(ε * V₀ ^ 2 * H) / (6 * lam ^ 5)) lam := by
  have hpow := hasDerivAt_pow 4 lam
  have hpow_nz : lam ^ 4 ≠ 0 := pow_ne_zero 4 hlam
  have hinv := hpow.inv hpow_nz
  have hmul := hinv.const_mul (ε * V₀ ^ 2 * H / 24)
  convert hmul using 1
  · ext x
    rw [topologicalMass_apply, Pi.inv_apply]
    ring
  · norm_num
    field_simp [hlam]
    ring

/-- Euler-Lagrange residual of the localized Lagrangian
$\mathcal{L}(\lambda, \lambda_X) = \mathcal{L}_0(\lambda) + \frac{1}{2}M(\lambda)\lambda_X^2$:
$$\frac{\mathrm{d}}{\mathrm{d}X}\left(M(\lambda)\lambda_X\right) -
\frac{\partial\mathcal{L}}{\partial\lambda} =
M(\lambda)\lambda_{XX} + \frac{1}{2}M'(\lambda)\lambda_X^2 - \mathcal{L}_0'(\lambda).$$ -/
noncomputable def eulerLagrangeResidual (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam : ℝ → ℝ) (X : ℝ) : ℝ :=
  topologicalMass ε V₀ H (lam X) * deriv (deriv lam) X +
    (1 / 2 : ℝ) * deriv (topologicalMass ε V₀ H) (lam X) * deriv lam X ^ 2 -
    deriv (uniformLagrangian H ε V₀ W) (lam X)

theorem eulerLagrangeResidual_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam : ℝ → ℝ) (X : ℝ) :
    eulerLagrangeResidual H ε V₀ W lam X =
      topologicalMass ε V₀ H (lam X) * deriv (deriv lam) X +
        (1 / 2 : ℝ) * deriv (topologicalMass ε V₀ H) (lam X) * deriv lam X ^ 2 -
        deriv (uniformLagrangian H ε V₀ W) (lam X) := by
  rfl

/-- **Noether / First-Integral Identity (`m0903a.tex:137–140`)**:
Because $\mathcal{L}$ has no explicit dependence on the spatial coordinate $X$
($\partial\mathcal{L}/\partial X = 0$), the spatial derivative of the Hamiltonian along any
twice-differentiable stretch profile $\lambda(X)$ is
$$\frac{\mathrm{d}}{\mathrm{d}X} \mathcal{H}(\lambda(X), \lambda'(X)) =
\lambda'(X) \left[ M(\lambda)\lambda''(X) + \frac{1}{2}M'(\lambda)\lambda'(X)^2 -
\mathcal{L}_0'(\lambda) \right].$$ -/
theorem hasDerivAt_domainWallHamiltonian_along_trajectory
    {H ε V₀ : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ} {X : ℝ}
    (hlam₁ : DifferentiableAt ℝ lam X)
    (hlam₂ : DifferentiableAt ℝ (deriv lam) X)
    (hM : DifferentiableAt ℝ (topologicalMass ε V₀ H) (lam X))
    (hL₀ : DifferentiableAt ℝ (uniformLagrangian H ε V₀ W) (lam X)) :
    HasDerivAt (fun x => domainWallHamiltonian H ε V₀ W (lam x) (deriv lam x))
      (deriv lam X * eulerLagrangeResidual H ε V₀ W lam X) X := by
  have hM_comp : HasDerivAt (fun x => topologicalMass ε V₀ H (lam x))
      (deriv (topologicalMass ε V₀ H) (lam X) * deriv lam X) X :=
    HasDerivAt.comp X hM.hasDerivAt hlam₁.hasDerivAt
  have hdlam_sq : HasDerivAt (fun x => deriv lam x ^ 2)
      (2 * deriv lam X * deriv (deriv lam) X) X := by
    have hp := hlam₂.hasDerivAt.pow 2
    change HasDerivAt (fun x => deriv lam x ^ 2) _ X at hp
    refine hp.congr_deriv ?_
    ring
  have hkin := ((hM_comp.mul hdlam_sq).const_mul (1 / 2 : ℝ))
  have hL₀_comp : HasDerivAt (fun x => uniformLagrangian H ε V₀ W (lam x))
      (deriv (uniformLagrangian H ε V₀ W) (lam X) * deriv lam X) X :=
    HasDerivAt.comp X hL₀.hasDerivAt hlam₁.hasDerivAt
  have hfull := hkin.sub hL₀_comp
  convert hfull using 1
  · ext x
    rw [domainWallHamiltonian_def]
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  · rw [eulerLagrangeResidual_def]
    ring

/-- **Conservation of the Hamiltonian First Integral (Equation (13), `m0903a.tex:137–140`)**:
For any solution $\lambda(X)$ of the Euler-Lagrange equation
$M(\lambda)\lambda_{XX} + \frac{1}{2}M'(\lambda)\lambda_X^2 - \mathcal{L}_0'(\lambda) = 0$,
the spatial derivative of the Hamiltonian vanishes:
$$\frac{\mathrm{d}}{\mathrm{d}X} \mathcal{H}(\lambda(X), \lambda'(X)) = 0.$$ -/
theorem deriv_domainWallHamiltonian_eq_zero_of_eulerLagrange
    {H ε V₀ : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ} {X : ℝ}
    (hlam₁ : DifferentiableAt ℝ lam X)
    (hlam₂ : DifferentiableAt ℝ (deriv lam) X)
    (hM : DifferentiableAt ℝ (topologicalMass ε V₀ H) (lam X))
    (hL₀ : DifferentiableAt ℝ (uniformLagrangian H ε V₀ W) (lam X))
    (hEL : eulerLagrangeResidual H ε V₀ W lam X = 0) :
    deriv (fun x => domainWallHamiltonian H ε V₀ W (lam x) (deriv lam x)) X = 0 := by
  have hd := hasDerivAt_domainWallHamiltonian_along_trajectory hlam₁ hlam₂ hM hL₀
  rw [hd.deriv, hEL, mul_zero]

/-- **Global Conservation and Far-Field Maxwell Equal-Area Coexistence (`m0903a.tex:137–142`)**:
If $\lambda : \mathbb{R} \to \mathbb{R}$ is a global twice-differentiable solution of the
Euler-Lagrange equation on $\mathbb{R}$ approaching homogeneous far-field phases
$(\lambda(X), \lambda'(X)) \to (\lambda_1, 0)$ as $X \to -\infty$ and
$(\lambda(X), \lambda'(X)) \to (\lambda_2, 0)$ as $X \to +\infty$, then the Hamiltonian
$\mathcal{H}(\lambda(X), \lambda'(X))$ is constant on $\mathbb{R}$ and equals both
$-\mathcal{L}_0(\lambda_1)$ and $-\mathcal{L}_0(\lambda_2)$, proving
$\mathcal{L}_0(\lambda_1) = \mathcal{L}_0(\lambda_2)$. -/
theorem hamiltonian_const_and_maxwellEqualArea_of_global_eulerLagrange
    {H ε V₀ lam₁ lam₂ : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ}
    (hlam₁ : ∀ x : ℝ, DifferentiableAt ℝ lam x)
    (hlam₂ : ∀ x : ℝ, DifferentiableAt ℝ (deriv lam) x)
    (hM : ∀ x : ℝ, DifferentiableAt ℝ (topologicalMass ε V₀ H) (lam x))
    (hL₀ : ∀ x : ℝ, DifferentiableAt ℝ (uniformLagrangian H ε V₀ W) (lam x))
    (hEL : ∀ x : ℝ, eulerLagrangeResidual H ε V₀ W lam x = 0)
    (hW₁ : ContinuousAt W lam₁) (hW₂ : ContinuousAt W lam₂)
    (hlam₁_nz : lam₁ ≠ 0) (hlam₂_nz : lam₂ ≠ 0)
    (hLim_bot : Tendsto lam atBot (nhds lam₁))
    (hLim_top : Tendsto lam atTop (nhds lam₂))
    (hGrad_bot : Tendsto (deriv lam) atBot (nhds 0))
    (hGrad_top : Tendsto (deriv lam) atTop (nhds 0)) :
    (∀ x y : ℝ,
      domainWallHamiltonian H ε V₀ W (lam x) (deriv lam x) =
        domainWallHamiltonian H ε V₀ W (lam y) (deriv lam y)) ∧
    (∀ x : ℝ,
      domainWallHamiltonian H ε V₀ W (lam x) (deriv lam x) =
        -uniformLagrangian H ε V₀ W lam₁) ∧
    uniformLagrangian H ε V₀ W lam₁ = uniformLagrangian H ε V₀ W lam₂ := by
  let Hfun : ℝ → ℝ := fun x => domainWallHamiltonian H ε V₀ W (lam x) (deriv lam x)
  have hDiff : Differentiable ℝ Hfun := fun x =>
    (hasDerivAt_domainWallHamiltonian_along_trajectory
      (hlam₁ x) (hlam₂ x) (hM x) (hL₀ x)).differentiableAt
  have hDerivZero : ∀ x : ℝ, deriv Hfun x = 0 := fun x =>
    deriv_domainWallHamiltonian_eq_zero_of_eulerLagrange
      (hlam₁ x) (hlam₂ x) (hM x) (hL₀ x) (hEL x)
  have hConst : ∀ x y : ℝ, Hfun x = Hfun y :=
    fun x y => is_const_of_deriv_eq_zero hDiff hDerivZero x y
  have hCont_M : ∀ l : ℝ, l ≠ 0 → ContinuousAt (topologicalMass ε V₀ H) l := by
    intro l hl
    have hEq : topologicalMass ε V₀ H = fun x => ε * V₀ ^ 2 * H / (24 * x ^ 4) :=
      funext (topologicalMass_apply ε V₀ H)
    rw [hEq]
    exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 4))
      (mul_ne_zero (by norm_num) (pow_ne_zero 4 hl))
  have hCont_L₀ : ∀ l : ℝ, ContinuousAt W l → ContinuousAt (uniformLagrangian H ε V₀ W) l := by
    intro l hWl
    have hEq : uniformLagrangian H ε V₀ W =
        fun x => H * W x - (ε * V₀ ^ 2 * x ^ 2 / (2 * H ^ 2)) * H := by
      ext x
      rw [uniformLagrangian_def, nominalElectrostaticEnergy_apply]
    rw [hEq]
    exact (continuousAt_const.mul hWl).sub
      ((((continuousAt_const.mul (continuousAt_id.pow 2)).div_const (2 * H ^ 2))).mul
        continuousAt_const)
  have hH_bot : Tendsto Hfun atBot (nhds (-uniformLagrangian H ε V₀ W lam₁)) := by
    have hM_lim := (hCont_M lam₁ hlam₁_nz).tendsto.comp hLim_bot
    have hL_lim := (hCont_L₀ lam₁ hW₁).tendsto.comp hLim_bot
    have hD_lim : Tendsto (fun x => deriv lam x ^ 2) atBot (nhds (0 ^ 2)) :=
      hGrad_bot.pow 2
    have hFull := ((hM_lim.const_mul (1 / 2 : ℝ)).mul hD_lim).sub hL_lim
    simpa [Hfun, domainWallHamiltonian] using hFull
  have hH_top : Tendsto Hfun atTop (nhds (-uniformLagrangian H ε V₀ W lam₂)) := by
    have hM_lim := (hCont_M lam₂ hlam₂_nz).tendsto.comp hLim_top
    have hL_lim := (hCont_L₀ lam₂ hW₂).tendsto.comp hLim_top
    have hD_lim : Tendsto (fun x => deriv lam x ^ 2) atTop (nhds (0 ^ 2)) :=
      hGrad_top.pow 2
    have hFull := ((hM_lim.const_mul (1 / 2 : ℝ)).mul hD_lim).sub hL_lim
    simpa [Hfun, domainWallHamiltonian] using hFull
  have hEq1 : ∀ x : ℝ, Hfun x = -uniformLagrangian H ε V₀ W lam₁ := by
    intro x
    have hConst_lim : Tendsto Hfun atBot (nhds (Hfun x)) := by
      have : Hfun = fun _ => Hfun x := funext (fun y => hConst y x)
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hConst_lim hH_bot
  have hEq2 : ∀ x : ℝ, Hfun x = -uniformLagrangian H ε V₀ W lam₂ := by
    intro x
    have hConst_lim : Tendsto Hfun atTop (nhds (Hfun x)) := by
      have : Hfun = fun _ => Hfun x := funext (fun y => hConst y x)
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hConst_lim hH_top
  refine ⟨hConst, hEq1, ?_⟩
  have h01 := hEq1 0
  have h02 := hEq2 0
  linarith

/-- **Topological Immunity of Two-Phase Coexistence (`m0903a.tex:141–142`)**:
When a domain-wall orbit with conserved Hamiltonian $\mathcal{H} = C$ connects the homogeneous
thick phase $(\lambda_1, 0)$ to the homogeneous thin phase $(\lambda_2, 0)$ where gradients
vanish, $C = -\mathcal{L}_0(\lambda_1) = -\mathcal{L}_0(\lambda_2)$, so
$\mathcal{L}_0(\lambda_1) = \mathcal{L}_0(\lambda_2)$ holds identically regardless of the
topological mass $M(\lambda)$. -/
theorem maxwellEqualArea_of_hamiltonianCoexistence
    {H ε V₀ C lam₁ lam₂ : ℝ} {W : ℝ → ℝ}
    (h₁ : domainWallHamiltonian H ε V₀ W lam₁ 0 = C)
    (h₂ : domainWallHamiltonian H ε V₀ W lam₂ 0 = C) :
    C = -uniformLagrangian H ε V₀ W lam₁ ∧
    C = -uniformLagrangian H ε V₀ W lam₂ ∧
    uniformLagrangian H ε V₀ W lam₁ = uniformLagrangian H ε V₀ W lam₂ := by
  rw [domainWallHamiltonian_zero_grad] at h₁ h₂
  refine ⟨h₁.symm, h₂.symm, ?_⟩
  linarith

/-- **Maxwell Equal-Area Rule in Integral Form (`m0903a.tex:141–142`)**:
If $\mathcal{L}_0$ is differentiable on $[[\lambda_1, \lambda_2]]$ with integrable derivative and
the Hamiltonian coexistence relation $-\mathcal{L}_0(\lambda_1) = -\mathcal{L}_0(\lambda_2)$ holds,
then the net driving-force integral across the phase transition vanishes:
$$\int_{\lambda_1}^{\lambda_2} \mathcal{L}_0'(\lambda)\,\mathrm{d}\lambda = 0.$$ -/
theorem maxwellEqualArea_integral_eq_zero
    {H ε V₀ lam₁ lam₂ : ℝ} {W : ℝ → ℝ}
    (hL₀_diff : ∀ l ∈ uIcc lam₁ lam₂,
      HasDerivAt (uniformLagrangian H ε V₀ W) (deriv (uniformLagrangian H ε V₀ W) l) l)
    (hL₀_int : IntervalIntegrable (deriv (uniformLagrangian H ε V₀ W)) volume lam₁ lam₂)
    (hCoex : -uniformLagrangian H ε V₀ W lam₁ = -uniformLagrangian H ε V₀ W lam₂) :
    (∫ l in lam₁..lam₂, deriv (uniformLagrangian H ε V₀ W) l) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hL₀_diff hL₀_int]
  linarith

/-! ## Section VI.B: Exact Heteroclinic Orbit and Wall Width -/

/-- **Equation (14) Positive-Branch Heteroclinic Evolutionary Slope (`m0903a.tex:146–148`)**:
$$\lambda_X = \frac{4\sqrt{3}\lambda^2}{\sqrt{\varepsilon V_0^2 H}}
\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}.$$ -/
noncomputable def heteroclinicSlope (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam₁ lam : ℝ) : ℝ :=
  (4 * Real.sqrt 3 * lam ^ 2 / Real.sqrt (ε * V₀ ^ 2 * H)) *
    Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁)

theorem heteroclinicSlope_def (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam₁ lam : ℝ) :
    heteroclinicSlope H ε V₀ W lam₁ lam =
      (4 * Real.sqrt 3 * lam ^ 2 / Real.sqrt (ε * V₀ ^ 2 * H)) *
        Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁) := by
  rfl

/-- Fundamental algebraic identity connecting the topological mass $M(\lambda)$ and the
heteroclinic slope of Equation (14):
$$\frac{1}{2} M(\lambda) \left(\frac{4\sqrt{3}\lambda^2}{\sqrt{\varepsilon V_0^2 H}}
\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}\right)^2 =
\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1).$$ -/
theorem half_topologicalMass_mul_heteroclinicSlope_sq
    {H ε V₀ lam₁ lam : ℝ} {W : ℝ → ℝ}
    (hParam : 0 < ε * V₀ ^ 2 * H)
    (hlam : lam ≠ 0)
    (hBar : uniformLagrangian H ε V₀ W lam₁ ≤ uniformLagrangian H ε V₀ W lam) :
    (1 / 2 : ℝ) * topologicalMass ε V₀ H lam *
        (heteroclinicSlope H ε V₀ W lam₁ lam) ^ 2 =
      uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁ := by
  rw [topologicalMass_apply, heteroclinicSlope_def]
  set P := ε * V₀ ^ 2 * H
  set ΔL := uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁
  rw [mul_pow, div_pow, mul_pow, mul_pow]
  have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hP : Real.sqrt P ^ 2 = P := Real.sq_sqrt (le_of_lt hParam)
  have hL : Real.sqrt ΔL ^ 2 = ΔL := Real.sq_sqrt (sub_nonneg.mpr hBar)
  rw [h3, hP, hL]
  have hP_nz : P ≠ 0 := ne_of_gt hParam
  have hlam4_nz : lam ^ 4 ≠ 0 := pow_ne_zero 4 hlam
  field_simp [hP_nz, hlam4_nz]
  ring

/-- **Equation (14) (Exact Heteroclinic Orbit Characterization, `m0903a.tex:145–148`)**:
Along any phase-plane trajectory with $\mathcal{L}_0(\lambda) \ge \mathcal{L}_0(\lambda_1)$,
the Hamiltonian first-integral condition
$\mathcal{H}(\lambda, \lambda_X) = -\mathcal{L}_0(\lambda_1)$ holds if and only if
$$\lambda_X = \frac{4\sqrt{3}\lambda^2}{\sqrt{\varepsilon V_0^2 H}}
\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)} \quad\text{or}\quad
\lambda_X = -\frac{4\sqrt{3}\lambda^2}{\sqrt{\varepsilon V_0^2 H}}
\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}.$$ -/
theorem hamiltonian_eq_farField_iff_heteroclinicOrbit
    {H ε V₀ lam₁ lam dlam : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H) (hlam : lam ≠ 0)
    (hBar : uniformLagrangian H ε V₀ W lam₁ ≤ uniformLagrangian H ε V₀ W lam) :
    domainWallHamiltonian H ε V₀ W lam dlam = -uniformLagrangian H ε V₀ W lam₁ ↔
      dlam = heteroclinicSlope H ε V₀ W lam₁ lam ∨
      dlam = -heteroclinicSlope H ε V₀ W lam₁ lam := by
  have hParam : 0 < ε * V₀ ^ 2 * H := by
    have : 0 < V₀ ^ 2 := sq_pos_of_ne_zero hV₀
    positivity
  have hM_pos : 0 < topologicalMass ε V₀ H lam :=
    topologicalMass_pos hε hV₀ hH hlam
  have hM_nz : (1 / 2 : ℝ) * topologicalMass ε V₀ H lam ≠ 0 := by linarith
  rw [domainWallHamiltonian_def]
  have hSub :
      (1 / 2 : ℝ) * topologicalMass ε V₀ H lam * dlam ^ 2 -
          uniformLagrangian H ε V₀ W lam = -uniformLagrangian H ε V₀ W lam₁ ↔
        (1 / 2 : ℝ) * topologicalMass ε V₀ H lam * dlam ^ 2 =
          (1 / 2 : ℝ) * topologicalMass ε V₀ H lam *
            (heteroclinicSlope H ε V₀ W lam₁ lam) ^ 2 := by
    rw [half_topologicalMass_mul_heteroclinicSlope_sq hParam hlam hBar]
    constructor <;> intro h <;> linarith
  rw [hSub, mul_right_inj' hM_nz, sq_eq_sq_iff_eq_or_eq_neg]

/-- Integral kernel of the spatial transition profile in Equation (15):
$$\frac{1}{\tilde{\lambda}^2 \sqrt{\mathcal{L}_0(\tilde{\lambda}) - \mathcal{L}_0(\lambda_1)}}.$$ -/
noncomputable def heteroclinicProfileKernel (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam : ℝ) : ℝ :=
  1 / (lam ^ 2 *
    Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁))

theorem heteroclinicProfileKernel_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam : ℝ) :
    heteroclinicProfileKernel H ε V₀ W lam₁ lam =
      1 / (lam ^ 2 *
        Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁)) := by
  rfl

/-- **Equation (15) Repaired Interior-Anchored Spatial Displacement (`m0903a.tex:150–152`,
see `README.md#formalization-notes`)**:
Anchored at an interior reference stretch $\lambda_0 \in (\lambda_1, \lambda_2)$ rather than the
saddle point $\lambda_1$ (where the integral diverges logarithmically), the spatial displacement
across the transition zone is
$$X(\lambda) - X(\lambda_0) = \frac{\sqrt{\varepsilon V_0^2 H}}{4\sqrt{3}}
\int_{\lambda_0}^{\lambda}
\frac{1}{\tilde{\lambda}^2 \sqrt{\mathcal{L}_0(\tilde{\lambda}) - \mathcal{L}_0(\lambda_1)}}\,
\mathrm{d}\tilde{\lambda}.$$ -/
noncomputable def heteroclinicProfileDisplacement (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam₀ lam : ℝ) : ℝ :=
  (Real.sqrt (ε * V₀ ^ 2 * H) / (4 * Real.sqrt 3)) *
    ∫ l in lam₀..lam, heteroclinicProfileKernel H ε V₀ W lam₁ l

theorem heteroclinicProfileDisplacement_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam₀ lam : ℝ) :
    heteroclinicProfileDisplacement H ε V₀ W lam₁ lam₀ lam =
      (Real.sqrt (ε * V₀ ^ 2 * H) / (4 * Real.sqrt 3)) *
        ∫ l in lam₀..lam, heteroclinicProfileKernel H ε V₀ W lam₁ l := by
  rfl

@[simp]
theorem heteroclinicProfileDisplacement_self (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam₁ lam₀ : ℝ) :
    heteroclinicProfileDisplacement H ε V₀ W lam₁ lam₀ lam₀ = 0 := by
  simp [heteroclinicProfileDisplacement]

/-- Pointwise reciprocal relation $(\mathrm{d}X/\mathrm{d}\lambda) \cdot \lambda_X = 1$ between
the integrand of Equation (15) and the heteroclinic ODE slope of Equation (14). -/
theorem heteroclinicProfileKernel_mul_slope
    {H ε V₀ lam₁ lam : ℝ} {W : ℝ → ℝ}
    (hParam : 0 < ε * V₀ ^ 2 * H)
    (hlam : lam ≠ 0)
    (hBar : uniformLagrangian H ε V₀ W lam₁ < uniformLagrangian H ε V₀ W lam) :
    ((Real.sqrt (ε * V₀ ^ 2 * H) / (4 * Real.sqrt 3)) *
        heteroclinicProfileKernel H ε V₀ W lam₁ lam) *
      heteroclinicSlope H ε V₀ W lam₁ lam = 1 := by
  rw [heteroclinicProfileKernel_def, heteroclinicSlope_def]
  have h3_nz : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hP_nz : Real.sqrt (ε * V₀ ^ 2 * H) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hParam)
  have hL_nz :
      Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hBar))
  have hlam2_nz : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  field_simp [h3_nz, hP_nz, hL_nz, hlam2_nz]

/-- **Equation (15) Direct Integration of the Heteroclinic ODE (`m0903a.tex:149–152`)**:
Along any continuously differentiable positive-branch heteroclinic solution
$\lambda : \mathbb{R} \to \mathbb{R}$ satisfying Equation (14) on $[[X_0, X]]$ with continuous
profile kernel on the image $\lambda([[X_0, X]])$, direct change of variables yields the exact
interior-anchored spatial displacement formula
$$X(\lambda(X)) - X(\lambda(X_0)) = \frac{\sqrt{\varepsilon V_0^2 H}}{4\sqrt{3}}
\int_{\lambda(X_0)}^{\lambda(X)}
\frac{1}{\tilde{\lambda}^2 \sqrt{\mathcal{L}_0(\tilde{\lambda}) - \mathcal{L}_0(\lambda_1)}}\,
\mathrm{d}\tilde{\lambda} = X - X_0.$$ -/
theorem heteroclinicProfileX_eq_displacement
    {H ε V₀ lam₁ X₀ X : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ}
    (hParam : 0 < ε * V₀ ^ 2 * H)
    (hlam : ∀ x ∈ uIcc X₀ X,
      HasDerivAt lam (heteroclinicSlope H ε V₀ W lam₁ (lam x)) x)
    (hCont_slope : ContinuousOn (fun x => heteroclinicSlope H ε V₀ W lam₁ (lam x)) (uIcc X₀ X))
    (hCont_ker : ContinuousOn (heteroclinicProfileKernel H ε V₀ W lam₁) (lam '' uIcc X₀ X))
    (hnz : ∀ x ∈ uIcc X₀ X, lam x ≠ 0)
    (hBar : ∀ x ∈ uIcc X₀ X,
      uniformLagrangian H ε V₀ W lam₁ < uniformLagrangian H ε V₀ W (lam x)) :
    heteroclinicProfileDisplacement H ε V₀ W lam₁ (lam X₀) (lam X) = X - X₀ := by
  let c := Real.sqrt (ε * V₀ ^ 2 * H) / (4 * Real.sqrt 3)
  have hSubst := intervalIntegral.integral_comp_mul_deriv' hlam hCont_slope
    (hCont_ker.const_mul c)
  have hLhs :
      (∫ x in X₀..X,
          ((fun l => c * heteroclinicProfileKernel H ε V₀ W lam₁ l) ∘ lam) x *
            heteroclinicSlope H ε V₀ W lam₁ (lam x)) =
        X - X₀ := by
    have hCon :
        (∫ x in X₀..X,
            ((fun l => c * heteroclinicProfileKernel H ε V₀ W lam₁ l) ∘ lam) x *
              heteroclinicSlope H ε V₀ W lam₁ (lam x)) =
          ∫ _x in X₀..X, (1 : ℝ) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      exact heteroclinicProfileKernel_mul_slope hParam (hnz x hx) (hBar x hx)
    rw [hCon, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hLhs, intervalIntegral.integral_const_mul] at hSubst
  rw [heteroclinicProfileDisplacement_def]
  exact hSubst.symm

/-- **Non-Integrability of the Literal Saddle Lower Limit in Equation (15)
(`m0903a.tex:150–152`, documented in `README.md#formalization-notes`)**:
Whenever $\mathcal{L}_0(\tilde{\lambda}) - \mathcal{L}_0(\lambda_1)$ satisfies a quadratic
saddle-point bound $0 < \mathcal{L}_0(\tilde{\lambda}) - \mathcal{L}_0(\lambda_1) \le
C (\tilde{\lambda} - \lambda_1)^2$ on $(\lambda_1, \lambda]$ (as holds for every $C^2$ bistable
potential with $\mathcal{L}_0'(\lambda_1) = 0, \mathcal{L}_0''(\lambda_1) > 0$), the integrand
of Equation (15) is bounded below by a positive multiple of $(\tilde{\lambda} - \lambda_1)^{-1}$
and is not interval-integrable from the saddle lower limit $\lambda_1$. -/
theorem heteroclinicProfileKernel_not_intervalIntegrable_at_saddle
    {H ε V₀ lam₁ lam C : ℝ} {W : ℝ → ℝ}
    (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam) (hC : 0 < C)
    (hPos : ∀ l ∈ Ioc lam₁ lam,
      0 < uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁)
    (hQuad : ∀ l ∈ Ioc lam₁ lam,
      uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁ ≤ C * (l - lam₁) ^ 2) :
    ¬ IntervalIntegrable (heteroclinicProfileKernel H ε V₀ W lam₁) volume lam₁ lam := by
  intro hInt
  let c : ℝ := 1 / (lam ^ 2 * Real.sqrt C)
  have hc_pos : 0 < c := by
    have hlam_pos : 0 < lam := lt_trans hlam₁ hlt
    have hsq : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    positivity
  have hDom :
      ∀ l ∈ Ioc lam₁ lam,
        ‖c * (l - lam₁)⁻¹‖ ≤ heteroclinicProfileKernel H ε V₀ W lam₁ l := by
    intro l hl
    have hl_pos : 0 < l := lt_trans hlam₁ hl.1
    have hdl_pos : 0 < l - lam₁ := sub_pos.mpr hl.1
    have hNorm : ‖c * (l - lam₁)⁻¹‖ = c * (l - lam₁)⁻¹ := by
      rw [Real.norm_of_nonneg (by positivity)]
    rw [hNorm, heteroclinicProfileKernel_def]
    have hSqrt_le :
        Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁) ≤
          Real.sqrt C * (l - lam₁) := by
      calc
        Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁)
          ≤ Real.sqrt (C * (l - lam₁) ^ 2) := Real.sqrt_le_sqrt (hQuad l hl)
        _ = Real.sqrt C * Real.sqrt ((l - lam₁) ^ 2) := Real.sqrt_mul (le_of_lt hC) _
        _ = Real.sqrt C * (l - lam₁) := by rw [Real.sqrt_sq (le_of_lt hdl_pos)]
    have hL_pos :
        0 < Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁) :=
      Real.sqrt_pos.mpr (hPos l hl)
    have hDen_le :
        l ^ 2 * Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁) ≤
          lam ^ 2 * (Real.sqrt C * (l - lam₁)) := by
      have hl2_le : l ^ 2 ≤ lam ^ 2 := by nlinarith [hl.2]
      exact mul_le_mul hl2_le hSqrt_le (le_of_lt hL_pos) (sq_nonneg lam)
    have hDen_pos :
        0 < l ^ 2 * Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁) :=
      mul_pos (sq_pos_of_pos hl_pos) hL_pos
    calc
      c * (l - lam₁)⁻¹ = 1 / (lam ^ 2 * (Real.sqrt C * (l - lam₁))) := by
        dsimp [c]
        field_simp [ne_of_gt (lt_trans hlam₁ hlt), ne_of_gt (Real.sqrt_pos.mpr hC),
          ne_of_gt hdl_pos]
      _ ≤ 1 / (l ^ 2 *
            Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁)) :=
        one_div_le_one_div_of_le hDen_pos hDen_le
  have hInt_Ioc : IntegrableOn (heteroclinicProfileKernel H ε V₀ W lam₁) (Ioc lam₁ lam) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hlt)).mp hInt
  have hMeas : AEStronglyMeasurable (fun l : ℝ => c * (l - lam₁)⁻¹)
      (volume.restrict (Ioc lam₁ lam)) := by
    exact (measurable_const.mul ((measurable_id.sub measurable_const).inv)).aestronglyMeasurable
  have hInt_lb : IntegrableOn (fun l : ℝ => c * (l - lam₁)⁻¹) (Ioc lam₁ lam) volume :=
    hInt_Ioc.mono' hMeas (ae_restrict_of_forall_mem measurableSet_Ioc hDom)
  have hInt_inv_shift : IntervalIntegrable (fun l : ℝ => (l - lam₁)⁻¹) volume lam₁ lam := by
    have h1 : IntervalIntegrable (fun l : ℝ => c * (l - lam₁)⁻¹) volume lam₁ lam :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hlt)).mpr hInt_lb
    have h2 := h1.const_mul c⁻¹
    refine h2.congr (fun l _ => ?_)
    field_simp [ne_of_gt hc_pos]
  have hInt_inv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 (lam - lam₁) := by
    simpa [sub_self] using hInt_inv_shift.comp_add_right lam₁
  rw [intervalIntegrable_inv_iff] at hInt_inv
  rcases hInt_inv with hEq | hNotMem
  · linarith
  · apply hNotMem
    rw [uIcc_of_le (sub_nonneg.mpr (le_of_lt hlt))]
    exact ⟨le_rfl, sub_nonneg.mpr (le_of_lt hlt)⟩

end Papers.arxiv_2609_03913

end

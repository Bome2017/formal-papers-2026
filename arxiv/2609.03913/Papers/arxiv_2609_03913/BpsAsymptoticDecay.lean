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

public import Papers.arxiv_2609_03913.HamiltonianHeteroclinic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# BPS Interface Energy, Asymptotic Decay Lengths, and Joint Non-Vacuity

This module formalizes Section VII (Equations (16)–(17)) of Yu-Xin Xie,
*Electromechanical Domain Wall Propagation in Dielectric Elastomers: An Exact Geometric
Resolution via Conformal Mapping* (`arXiv:2609.03913v1`), together with concrete
intended-domain joint non-vacuity verifications for both the bistable decay-length model and an
explicit smooth global heteroclinic orbit.

## Main declarations

- `Papers.«arxiv-2609.03913».excessEnergyDensity`,
  `Papers.«arxiv-2609.03913».bpsEnergySegment`,
  `Papers.«arxiv-2609.03913».bpsInterfaceEnergy`,
  `Papers.«arxiv-2609.03913».excessEnergyDensity_bogomolnyi_sq`,
  `Papers.«arxiv-2609.03913».bpsBound_le_integral_excessEnergyDensity`,
  `Papers.«arxiv-2609.03913».integral_excessEnergyDensity_eq_bpsEnergySegment`,
  `Papers.«arxiv-2609.03913».bpsInterfaceEnergy_le_lim_excessEnergy`,
  `Papers.«arxiv-2609.03913».tendsto_integral_excessEnergyDensity_bpsInterfaceEnergy`: The
  Bogomol'nyi-Prasad-Sommerfield (BPS) completing-the-square identity, finite-segment and
  whole-line BPS lower bounds, and exact whole-line BPS interface energy $\gamma$ saturation
  along heteroclinic orbits connecting $\lambda_1$ at $-\infty$ to $\lambda_2$ at $+\infty$
  (Equation (16)).
- `Papers.«arxiv-2609.03913».asymptoticDecayLength`,
  `Papers.«arxiv-2609.03913».asymptoticDecayLengthClosedForm`,
  `Papers.«arxiv-2609.03913».asymptoticDecayLength_eq_closedForm`,
  `Papers.«arxiv-2609.03913».saddlePointJacobian`,
  `Papers.«arxiv-2609.03913».saddlePointJacobian_eigenvec_pos`,
  `Papers.«arxiv-2609.03913».saddlePointJacobian_eigenvec_neg`,
  `Papers.«arxiv-2609.03913».linearizedMode_solves_eulerLagrange`,
  `Papers.«arxiv-2609.03913».asymptoticDecayLength_ratio`,
  `Papers.«arxiv-2609.03913».asymptoticDecayLength_thinPhase_compressed`: The characteristic
  asymptotic decay lengths $\xi_i = \sqrt{M(\lambda_i)/\mathcal{L}_0''(\lambda_i)} =
  \frac{1}{2\sqrt{6}\lambda_i^2}\sqrt{\varepsilon V_0^2 H / \mathcal{L}_0''(\lambda_i)}$
  (Equation (17)), Jacobian eigenvalue analysis, and geometric thin-phase compression
  $\xi_2 / \xi_1 =
  (\lambda_1 / \lambda_2)^2 \sqrt{\mathcal{L}_0''(\lambda_1)/\mathcal{L}_0''(\lambda_2)}$.
- `Papers.«arxiv-2609.03913».bistableModel_joint_nonvacuity`,
  `Papers.«arxiv-2609.03913».eq15_bistableModel_lowerLimit_nonintegrable`,
  `Papers.«arxiv-2609.03913».concreteHeteroclinicOrbit_joint_nonvacuity`: Concrete
  intended-domain joint non-vacuity and counterexample verifications.
-/

public section

namespace Papers.arxiv_2609_03913

open Filter Interval intervalIntegral MeasureTheory Real Set

/-! ## Section VII.A: BPS Bound and Interface Energy -/

/-- Localized excess energy density of the domain wall relative to the homogeneous reference
phase $\lambda_1$:
$$\mathcal{E}(\lambda, \lambda_X) = \frac{1}{2}M(\lambda)\lambda_X^2 +
\left(\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)\right).$$ -/
noncomputable def excessEnergyDensity (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam dlam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * topologicalMass ε V₀ H lam * dlam ^ 2 +
    (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁)

theorem excessEnergyDensity_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam dlam : ℝ) :
    excessEnergyDensity H ε V₀ W lam₁ lam dlam =
      (1 / 2 : ℝ) * topologicalMass ε V₀ H lam * dlam ^ 2 +
        (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁) := by
  rfl

/-- Pointwise BPS topological density
$$\frac{\sqrt{\varepsilon V_0^2 H}}{2\sqrt{3}}
\frac{\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}}{\lambda^2}$$
appearing inside the interface energy integral of Equation (16) (`m0903a.tex:166–168`). -/
noncomputable def bpsEnergyKernel (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam : ℝ) : ℝ :=
  (Real.sqrt (ε * V₀ ^ 2 * H) / (2 * Real.sqrt 3)) *
    (Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁) / lam ^ 2)

theorem bpsEnergyKernel_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam : ℝ) :
    bpsEnergyKernel H ε V₀ W lam₁ lam =
      (Real.sqrt (ε * V₀ ^ 2 * H) / (2 * Real.sqrt 3)) *
        (Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁) /
          lam ^ 2) := by
  rfl

/-- BPS topological energy integral over an arbitrary stretch segment $[l_1, l_2]$ relative to
the reference phase $\lambda_1$:
$$\gamma_{[l_1, l_2]} = \frac{\sqrt{\varepsilon V_0^2 H}}{2\sqrt{3}}
\int_{l_1}^{l_2}
\frac{\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}}{\lambda^2}\,
\mathrm{d}\lambda.$$ -/
noncomputable def bpsEnergySegment (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ l₁ l₂ : ℝ) : ℝ :=
  (Real.sqrt (ε * V₀ ^ 2 * H) / (2 * Real.sqrt 3)) *
    ∫ lam in l₁..l₂,
      Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁) / lam ^ 2

theorem bpsEnergySegment_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ l₁ l₂ : ℝ) :
    bpsEnergySegment H ε V₀ W lam₁ l₁ l₂ =
      (Real.sqrt (ε * V₀ ^ 2 * H) / (2 * Real.sqrt 3)) *
        ∫ lam in l₁..l₂,
          Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁) /
            lam ^ 2 := by
  rfl

/-- **Equation (16) (BPS Interface Energy of the Domain Wall, `m0903a.tex:166–168`)**:
$$\gamma = \frac{\sqrt{\varepsilon V_0^2 H}}{2\sqrt{3}}
\int_{\lambda_1}^{\lambda_2}
\frac{\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}}{\lambda^2}\,
\mathrm{d}\lambda.$$ -/
noncomputable def bpsInterfaceEnergy (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam₂ : ℝ) : ℝ :=
  bpsEnergySegment H ε V₀ W lam₁ lam₁ lam₂

theorem bpsInterfaceEnergy_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam₁ lam₂ : ℝ) :
    bpsInterfaceEnergy H ε V₀ W lam₁ lam₂ =
      (Real.sqrt (ε * V₀ ^ 2 * H) / (2 * Real.sqrt 3)) *
        ∫ lam in lam₁..lam₂,
          Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁) /
            lam ^ 2 := by
  rfl

/-- Algebraic identity showing $M(\lambda) \cdot \text{heteroclinicSlope}(\lambda) =
\text{bpsEnergyKernel}(\lambda)$, i.e.
$$\frac{\varepsilon V_0^2 H}{24 \lambda^4} \cdot
\frac{4\sqrt{3}\lambda^2}{\sqrt{\varepsilon V_0^2 H}}
\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)} =
\frac{\sqrt{\varepsilon V_0^2 H}}{2\sqrt{3}}
\frac{\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}}{\lambda^2}.$$ -/
theorem topologicalMass_mul_heteroclinicSlope_eq_bpsEnergyKernel
    {H ε V₀ lam₁ lam : ℝ} {W : ℝ → ℝ}
    (hParam : 0 < ε * V₀ ^ 2 * H)
    (hlam : lam ≠ 0) :
    topologicalMass ε V₀ H lam * heteroclinicSlope H ε V₀ W lam₁ lam =
      bpsEnergyKernel H ε V₀ W lam₁ lam := by
  rw [topologicalMass_apply, heteroclinicSlope_def, bpsEnergyKernel_def]
  set P := ε * V₀ ^ 2 * H
  set sL := Real.sqrt (uniformLagrangian H ε V₀ W lam - uniformLagrangian H ε V₀ W lam₁)
  have hP_sq : Real.sqrt P ^ 2 = P := Real.sq_sqrt (le_of_lt hParam)
  have h3_sq : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hP_nz : Real.sqrt P ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hParam)
  have h3_nz : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hlam2_nz : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hlam4_nz : lam ^ 4 ≠ 0 := pow_ne_zero 4 hlam
  field_simp [hP_nz, h3_nz, hlam2_nz, hlam4_nz]
  rw [hP_sq, h3_sq]
  ring

/-- **Bogomol'nyi Completing-the-Square Identity (`m0903a.tex:165–168`)**:
$$\frac{1}{2}M(\lambda)\lambda_X^2 +
\left(\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)\right) =
\frac{1}{2}M(\lambda)\left(\lambda_X -
\frac{4\sqrt{3}\lambda^2}{\sqrt{\varepsilon V_0^2 H}}
\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}\right)^2 +
\frac{\sqrt{\varepsilon V_0^2 H}}{2\sqrt{3}}
\frac{\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}}{\lambda^2} \lambda_X.$$ -/
theorem excessEnergyDensity_bogomolnyi_sq
    {H ε V₀ lam₁ lam dlam : ℝ} {W : ℝ → ℝ}
    (hParam : 0 < ε * V₀ ^ 2 * H)
    (hlam : lam ≠ 0)
    (hBar : uniformLagrangian H ε V₀ W lam₁ ≤ uniformLagrangian H ε V₀ W lam) :
    excessEnergyDensity H ε V₀ W lam₁ lam dlam =
      (1 / 2 : ℝ) * topologicalMass ε V₀ H lam *
        (dlam - heteroclinicSlope H ε V₀ W lam₁ lam) ^ 2 +
      bpsEnergyKernel H ε V₀ W lam₁ lam * dlam := by
  rw [excessEnergyDensity_def,
    ← half_topologicalMass_mul_heteroclinicSlope_sq hParam hlam hBar,
    ← topologicalMass_mul_heteroclinicSlope_eq_bpsEnergyKernel hParam hlam]
  ring

/-- **Pointwise BPS Lower Bound (`m0903a.tex:165–168`)**:
At every point along the transition profile, the excess energy density is bounded below by the
topological derivative term:
$$\mathcal{E}(\lambda, \lambda_X) \ge
\frac{\sqrt{\varepsilon V_0^2 H}}{2\sqrt{3}}
\frac{\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}}{\lambda^2} \lambda_X.$$ -/
theorem bpsEnergyKernel_mul_le_excessEnergyDensity
    {H ε V₀ lam₁ lam dlam : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H) (hlam : lam ≠ 0)
    (hBar : uniformLagrangian H ε V₀ W lam₁ ≤ uniformLagrangian H ε V₀ W lam) :
    bpsEnergyKernel H ε V₀ W lam₁ lam * dlam ≤
      excessEnergyDensity H ε V₀ W lam₁ lam dlam := by
  have hParam : 0 < ε * V₀ ^ 2 * H := by
    have : 0 < V₀ ^ 2 := sq_pos_of_ne_zero hV₀
    positivity
  have hM : 0 < topologicalMass ε V₀ H lam :=
    topologicalMass_pos hε hV₀ hH hlam
  rw [excessEnergyDensity_bogomolnyi_sq hParam hlam hBar]
  have hsq : 0 ≤ (1 / 2 : ℝ) * topologicalMass ε V₀ H lam *
      (dlam - heteroclinicSlope H ε V₀ W lam₁ lam) ^ 2 := by positivity
  linarith

/-- **Pointwise BPS Saturation Along the Heteroclinic Orbit (`m0903a.tex:165–168`)**:
When $\lambda_X$ satisfies the positive-branch heteroclinic orbit Equation (14), the
Bogomol'nyi square vanishes and the excess energy density equals the exact BPS topological
derivative $\text{bpsEnergyKernel}(\lambda)\,\lambda_X$. -/
theorem excessEnergyDensity_eq_bpsEnergyKernel_of_heteroclinic
    {H ε V₀ lam₁ lam dlam : ℝ} {W : ℝ → ℝ}
    (hParam : 0 < ε * V₀ ^ 2 * H)
    (hlam : lam ≠ 0)
    (hBar : uniformLagrangian H ε V₀ W lam₁ ≤ uniformLagrangian H ε V₀ W lam)
    (hOde : dlam = heteroclinicSlope H ε V₀ W lam₁ lam) :
    excessEnergyDensity H ε V₀ W lam₁ lam dlam =
      bpsEnergyKernel H ε V₀ W lam₁ lam * dlam := by
  rw [excessEnergyDensity_bogomolnyi_sq hParam hlam hBar, hOde, sub_self]
  ring

/-- **Finite-Segment BPS Lower Bound (Equation (16), `m0903a.tex:165–168`)**:
For any continuously differentiable transition profile $\lambda : \mathbb{R} \to \mathbb{R}$ on
an arbitrary finite segment $[a, b]$ ($a \le b$) with continuous BPS kernel on $\lambda([a, b])$,
the segment excess energy is bounded below by the BPS segment energy between $\lambda(a)$ and
$\lambda(b)$:
$$\gamma_{[\lambda(a), \lambda(b)]} \le
\int_a^b \mathcal{E}(\lambda(X), \lambda'(X))\,\mathrm{d}X.$$ -/
theorem bpsBound_le_integral_excessEnergyDensity
    {H ε V₀ lam₁ a b : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ}
    (hab : a ≤ b)
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H)
    (hnz : ∀ x ∈ Icc a b, lam x ≠ 0)
    (hBar : ∀ x ∈ Icc a b,
      uniformLagrangian H ε V₀ W lam₁ ≤ uniformLagrangian H ε V₀ W (lam x))
    (hlam : ∀ x ∈ uIcc a b, HasDerivAt lam (deriv lam x) x)
    (hCont_dlam : ContinuousOn (deriv lam) (uIcc a b))
    (hCont_bps : ContinuousOn (bpsEnergyKernel H ε V₀ W lam₁) (lam '' uIcc a b))
    (hInt_exc : IntervalIntegrable
      (fun x => excessEnergyDensity H ε V₀ W lam₁ (lam x) (deriv lam x)) volume a b) :
    bpsEnergySegment H ε V₀ W lam₁ (lam a) (lam b) ≤
      ∫ x in a..b, excessEnergyDensity H ε V₀ W lam₁ (lam x) (deriv lam x) := by
  have hSubst := intervalIntegral.integral_comp_mul_deriv' hlam hCont_dlam hCont_bps
  simp only [Function.comp_apply] at hSubst
  have hBps_eq :
      (∫ x in a..b, bpsEnergyKernel H ε V₀ W lam₁ (lam x) * deriv lam x) =
        bpsEnergySegment H ε V₀ W lam₁ (lam a) (lam b) := by
    rw [hSubst, bpsEnergySegment_def]
    unfold bpsEnergyKernel
    rw [intervalIntegral.integral_const_mul]
  have hCont_lam : ContinuousOn lam (uIcc a b) := fun x hx =>
    (hlam x hx).continuousAt.continuousWithinAt
  have hInt_bps : IntervalIntegrable
      (fun x => bpsEnergyKernel H ε V₀ W lam₁ (lam x) * deriv lam x) volume a b := by
    have hComp : ContinuousOn (fun x => bpsEnergyKernel H ε V₀ W lam₁ (lam x)) (uIcc a b) :=
      hCont_bps.comp hCont_lam (Set.mapsTo_image lam (uIcc a b))
    exact (hComp.mul hCont_dlam).intervalIntegrable
  rw [← hBps_eq]
  exact intervalIntegral.integral_mono_on hab hInt_bps hInt_exc (fun x hx =>
    bpsEnergyKernel_mul_le_excessEnergyDensity hε hV₀ hH (hnz x hx) (hBar x hx))

/-- **Finite-Segment BPS Saturation Along an Interior Heteroclinic Arc (`m0903a.tex:165–169`)**:
On any finite spatial interval $[[a, b]]$, a continuously differentiable solution of the
positive-branch heteroclinic ODE Equation (14) saturates the segment BPS bound exactly:
$$\int_a^b \mathcal{E}(\lambda(X), \lambda'(X))\,\mathrm{d}X =
\frac{\sqrt{\varepsilon V_0^2 H}}{2\sqrt{3}}
\int_{\lambda(a)}^{\lambda(b)}
\frac{\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}}{\lambda^2}\,
\mathrm{d}\lambda.$$ -/
theorem integral_excessEnergyDensity_eq_bpsEnergySegment
    {H ε V₀ lam₁ a b : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ}
    (hParam : 0 < ε * V₀ ^ 2 * H)
    (hnz : ∀ x ∈ uIcc a b, lam x ≠ 0)
    (hBar : ∀ x ∈ uIcc a b,
      uniformLagrangian H ε V₀ W lam₁ ≤ uniformLagrangian H ε V₀ W (lam x))
    (hOde : ∀ x ∈ uIcc a b, deriv lam x = heteroclinicSlope H ε V₀ W lam₁ (lam x))
    (hlam : ∀ x ∈ uIcc a b, HasDerivAt lam (deriv lam x) x)
    (hCont_dlam : ContinuousOn (deriv lam) (uIcc a b))
    (hCont_bps : ContinuousOn (bpsEnergyKernel H ε V₀ W lam₁) (lam '' uIcc a b)) :
    (∫ x in a..b, excessEnergyDensity H ε V₀ W lam₁ (lam x) (deriv lam x)) =
      bpsEnergySegment H ε V₀ W lam₁ (lam a) (lam b) := by
  have hCon :
      (∫ x in a..b, excessEnergyDensity H ε V₀ W lam₁ (lam x) (deriv lam x)) =
        ∫ x in a..b, bpsEnergyKernel H ε V₀ W lam₁ (lam x) * deriv lam x := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    exact excessEnergyDensity_eq_bpsEnergyKernel_of_heteroclinic
      hParam (hnz x hx) (hBar x hx) (hOde x hx)
  rw [hCon]
  have hSubst := intervalIntegral.integral_comp_mul_deriv' hlam hCont_dlam hCont_bps
  simp only [Function.comp_apply] at hSubst
  rw [hSubst, bpsEnergySegment_def]
  unfold bpsEnergyKernel
  rw [intervalIntegral.integral_const_mul]

private theorem tendsto_bpsEnergySegment_asymptotic
    {H ε V₀ lam₁ lam₂ : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ}
    (h12 : lam₁ ≤ lam₂)
    (hRange : ∀ x : ℝ, lam x ∈ Icc lam₁ lam₂)
    (hCont_ker : ContinuousOn
      (fun l => Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁) / l ^ 2)
      (Icc lam₁ lam₂))
    (hLim_bot : Tendsto lam atBot (nhds lam₁))
    (hLim_top : Tendsto lam atTop (nhds lam₂)) :
    Tendsto (fun R : ℝ => bpsEnergySegment H ε V₀ W lam₁ (lam (-R)) (lam R))
      atTop (nhds (bpsInterfaceEnergy H ε V₀ W lam₁ lam₂)) := by
  let g : ℝ → ℝ := fun l =>
    Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁) / l ^ 2
  let F : ℝ → ℝ := fun l => ∫ t in lam₁..l, g t
  have hInt_g : IntegrableOn g (uIcc lam₁ lam₂) volume := by
    rw [uIcc_of_le h12]
    exact hCont_ker.integrableOn_Icc
  have hCont_F : ContinuousOn F (Icc lam₁ lam₂) := by
    simpa [F, uIcc_of_le h12] using intervalIntegral.continuousOn_primitive_interval hInt_g
  have hSub : ∀ R : ℝ,
      bpsEnergySegment H ε V₀ W lam₁ (lam (-R)) (lam R) =
        (Real.sqrt (ε * V₀ ^ 2 * H) / (2 * Real.sqrt 3)) * (F (lam R) - F (lam (-R))) := by
    intro R
    rw [bpsEnergySegment_def]
    congr 1
    have hI1 : IntervalIntegrable g volume lam₁ (lam (-R)) :=
      (hCont_ker.mono (uIcc_subset_Icc (left_mem_Icc.mpr h12) (hRange (-R)))).intervalIntegrable
    have hI2 : IntervalIntegrable g volume (lam (-R)) (lam R) :=
      (hCont_ker.mono (uIcc_subset_Icc (hRange (-R)) (hRange R))).intervalIntegrable
    have hAdd := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    dsimp [F]
    linarith
  have hLam_neg : Tendsto (fun R : ℝ => lam (-R)) atTop (nhdsWithin lam₁ (Icc lam₁ lam₂)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hLim_bot.comp tendsto_neg_atTop_atBot) (Eventually.of_forall (fun R => hRange (-R)))
  have hLam_pos : Tendsto lam atTop (nhdsWithin lam₂ (Icc lam₁ lam₂)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hLim_top (Eventually.of_forall hRange)
  have hF_neg : Tendsto (fun R : ℝ => F (lam (-R))) atTop (nhds (F lam₁)) :=
    (hCont_F lam₁ (left_mem_Icc.mpr h12)).tendsto.comp hLam_neg
  have hF_pos : Tendsto (fun R : ℝ => F (lam R)) atTop (nhds (F lam₂)) :=
    (hCont_F lam₂ (right_mem_Icc.mpr h12)).tendsto.comp hLam_pos
  have hF1 : F lam₁ = 0 := by simp [F]
  have hTend := (hF_pos.sub hF_neg).const_mul (Real.sqrt (ε * V₀ ^ 2 * H) / (2 * Real.sqrt 3))
  refine (hTend.congr (fun R => (hSub R).symm)).trans ?_
  rw [hF1, sub_zero, bpsInterfaceEnergy_def]

/-- **Whole-Line BPS Lower Bound (Equation (16), `m0903a.tex:165–169`)**:
For any global $C^1$ transition profile $\lambda : \mathbb{R} \to [\lambda_1, \lambda_2]$
connecting $\lambda(X) \to \lambda_1$ as $X \to -\infty$ to $\lambda(X) \to \lambda_2$ as
$X \to +\infty$ whose total excess energy converges to $E_{\mathrm{tot}}$, the total excess
energy is bounded below by the BPS interface energy $\gamma$:
$$\gamma \le E_{\mathrm{tot}}.$$ -/
theorem bpsInterfaceEnergy_le_lim_excessEnergy
    {H ε V₀ lam₁ lam₂ E_tot : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H)
    (h12 : lam₁ ≤ lam₂)
    (hRange : ∀ x : ℝ, lam x ∈ Icc lam₁ lam₂)
    (hnz : ∀ x : ℝ, lam x ≠ 0)
    (hBar : ∀ x : ℝ, uniformLagrangian H ε V₀ W lam₁ ≤ uniformLagrangian H ε V₀ W (lam x))
    (hlam : ∀ x : ℝ, HasDerivAt lam (deriv lam x) x)
    (hCont_dlam : Continuous (deriv lam))
    (hCont_ker : ContinuousOn
      (fun l => Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁) / l ^ 2)
      (Icc lam₁ lam₂))
    (hLim_bot : Tendsto lam atBot (nhds lam₁))
    (hLim_top : Tendsto lam atTop (nhds lam₂))
    (hInt_exc : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable
      (fun x => excessEnergyDensity H ε V₀ W lam₁ (lam x) (deriv lam x)) volume (-R) R)
    (hLim_E : Tendsto
      (fun R : ℝ => ∫ x in (-R)..R, excessEnergyDensity H ε V₀ W lam₁ (lam x) (deriv lam x))
      atTop (nhds E_tot)) :
    bpsInterfaceEnergy H ε V₀ W lam₁ lam₂ ≤ E_tot := by
  have hCont_bps : ContinuousOn (bpsEnergyKernel H ε V₀ W lam₁) (Icc lam₁ lam₂) :=
    hCont_ker.const_mul (Real.sqrt (ε * V₀ ^ 2 * H) / (2 * Real.sqrt 3))
  have hSeg_lim :=
    tendsto_bpsEnergySegment_asymptotic h12 hRange hCont_ker hLim_bot hLim_top
  have hEv_le : ∀ᶠ R : ℝ in atTop,
      bpsEnergySegment H ε V₀ W lam₁ (lam (-R)) (lam R) ≤
        ∫ x in (-R)..R, excessEnergyDensity H ε V₀ W lam₁ (lam x) (deriv lam x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hImg : lam '' uIcc (-R) R ⊆ Icc lam₁ lam₂ := by
      rintro _ ⟨x, _, rfl⟩
      exact hRange x
    exact bpsBound_le_integral_excessEnergyDensity (by linarith) hε hV₀ hH
      (fun x _ => hnz x) (fun x _ => hBar x) (fun x _ => hlam x)
      hCont_dlam.continuousOn (hCont_bps.mono hImg) (hInt_exc R hR)
  exact le_of_tendsto_of_tendsto hSeg_lim hLim_E hEv_le

/-- **Equation (16) (Whole-Line BPS Interface Energy Saturation, `m0903a.tex:165–169`)**:
Along a global $C^1$ heteroclinic orbit $\lambda : \mathbb{R} \to [\lambda_1, \lambda_2]$
satisfying the positive-branch heteroclinic ODE Equation (14) on all of $\mathbb{R}$ and
approaching the two saddle phases $\lambda(X) \to \lambda_1$ as $X \to -\infty$ and
$\lambda(X) \to \lambda_2$ as $X \to +\infty$, the excess energy integral over $[-R, R]$
converges as $R \to +\infty$ to the exact closed-form BPS interface energy $\gamma$:
$$\lim_{R \to +\infty} \int_{-R}^{R} \mathcal{E}(\lambda(X), \lambda'(X))\,\mathrm{d}X =
\frac{\sqrt{\varepsilon V_0^2 H}}{2\sqrt{3}}
\int_{\lambda_1}^{\lambda_2}
\frac{\sqrt{\mathcal{L}_0(\lambda) - \mathcal{L}_0(\lambda_1)}}{\lambda^2}\,
\mathrm{d}\lambda.$$ -/
theorem tendsto_integral_excessEnergyDensity_bpsInterfaceEnergy
    {H ε V₀ lam₁ lam₂ : ℝ} {W : ℝ → ℝ} {lam : ℝ → ℝ}
    (hParam : 0 < ε * V₀ ^ 2 * H)
    (h12 : lam₁ ≤ lam₂)
    (hRange : ∀ x : ℝ, lam x ∈ Icc lam₁ lam₂)
    (hnz : ∀ x : ℝ, lam x ≠ 0)
    (hBar : ∀ x : ℝ, uniformLagrangian H ε V₀ W lam₁ ≤ uniformLagrangian H ε V₀ W (lam x))
    (hOde : ∀ x : ℝ, deriv lam x = heteroclinicSlope H ε V₀ W lam₁ (lam x))
    (hlam : ∀ x : ℝ, HasDerivAt lam (deriv lam x) x)
    (hCont_dlam : Continuous (deriv lam))
    (hCont_ker : ContinuousOn
      (fun l => Real.sqrt (uniformLagrangian H ε V₀ W l - uniformLagrangian H ε V₀ W lam₁) / l ^ 2)
      (Icc lam₁ lam₂))
    (hLim_bot : Tendsto lam atBot (nhds lam₁))
    (hLim_top : Tendsto lam atTop (nhds lam₂)) :
    Tendsto
      (fun R : ℝ => ∫ x in (-R)..R, excessEnergyDensity H ε V₀ W lam₁ (lam x) (deriv lam x))
      atTop (nhds (bpsInterfaceEnergy H ε V₀ W lam₁ lam₂)) := by
  have hCont_bps : ContinuousOn (bpsEnergyKernel H ε V₀ W lam₁) (Icc lam₁ lam₂) :=
    hCont_ker.const_mul (Real.sqrt (ε * V₀ ^ 2 * H) / (2 * Real.sqrt 3))
  have hSeg_lim :=
    tendsto_bpsEnergySegment_asymptotic h12 hRange hCont_ker hLim_bot hLim_top
  refine hSeg_lim.congr (fun R => ?_)
  have hImg : lam '' uIcc (-R) R ⊆ Icc lam₁ lam₂ := by
    rintro _ ⟨x, _, rfl⟩
    exact hRange x
  exact (integral_excessEnergyDensity_eq_bpsEnergySegment hParam
    (fun x _ => hnz x) (fun x _ => hBar x) (fun x _ => hOde x) (fun x _ => hlam x)
    hCont_dlam.continuousOn (hCont_bps.mono hImg)).symm

/-! ## Section VII.B: Asymptotic Decay Lengths -/

/-- **Equation (17) (Characteristic Asymptotic Decay Length, `m0903a.tex:173–175`)**:
$$\xi_i = \sqrt{\frac{M(\lambda_i)}{\partial^2\mathcal{L}_0/\partial\lambda^2|_{\lambda_i}}}.$$ -/
noncomputable def asymptoticDecayLength (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam_i : ℝ) : ℝ :=
  Real.sqrt (topologicalMass ε V₀ H lam_i /
    deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i)

theorem asymptoticDecayLength_def (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam_i : ℝ) :
    asymptoticDecayLength H ε V₀ W lam_i =
      Real.sqrt (topologicalMass ε V₀ H lam_i /
        deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i) := by
  rfl

/-- **Equation (17) Closed-Form Expression for the Decay Length (`m0903a.tex:173–175`)**:
$$\xi_i = \frac{1}{2\sqrt{6}\lambda_i^2}
\sqrt{\frac{\varepsilon V_0^2 H}{\partial^2\mathcal{L}_0/\partial\lambda^2|_{\lambda_i}}}.$$ -/
noncomputable def asymptoticDecayLengthClosedForm (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam_i : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt 6 * lam_i ^ 2)) *
    Real.sqrt (ε * V₀ ^ 2 * H /
      deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i)

theorem asymptoticDecayLengthClosedForm_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam_i : ℝ) :
    asymptoticDecayLengthClosedForm H ε V₀ W lam_i =
      (1 / (2 * Real.sqrt 6 * lam_i ^ 2)) *
        Real.sqrt (ε * V₀ ^ 2 * H /
          deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i) := by
  rfl

/-- **Equation (17) (Equivalence of Definition and Closed-Form Decay Length, `m0903a.tex:174`)**:
For any positive phase stretch $\lambda_i > 0$,
$$\sqrt{\frac{M(\lambda_i)}{\mathcal{L}_0''(\lambda_i)}} =
\frac{1}{2\sqrt{6}\lambda_i^2}
\sqrt{\frac{\varepsilon V_0^2 H}{\mathcal{L}_0''(\lambda_i)}}.$$ -/
theorem asymptoticDecayLength_eq_closedForm
    {H ε V₀ lam_i : ℝ} {W : ℝ → ℝ}
    (hlam : 0 < lam_i) :
    asymptoticDecayLength H ε V₀ W lam_i =
      asymptoticDecayLengthClosedForm H ε V₀ W lam_i := by
  rw [asymptoticDecayLength_def, asymptoticDecayLengthClosedForm_def, topologicalMass_apply]
  have hFactor_nonneg : 0 ≤ 1 / (2 * Real.sqrt 6 * lam_i ^ 2) := by positivity
  have hFactor_sq :
      (1 / (2 * Real.sqrt 6 * lam_i ^ 2)) ^ 2 = 1 / (24 * lam_i ^ 4) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [← Real.sqrt_sq hFactor_nonneg, ← Real.sqrt_mul (sq_nonneg _), hFactor_sq]
  congr 1
  ring

theorem asymptoticDecayLength_pos
    {H ε V₀ lam_i : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H) (hlam : lam_i ≠ 0)
    (hCurv : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i) :
    0 < asymptoticDecayLength H ε V₀ W lam_i := by
  rw [asymptoticDecayLength_def]
  have hM : 0 < topologicalMass ε V₀ H lam_i :=
    topologicalMass_pos hε hV₀ hH hlam
  exact Real.sqrt_pos.mpr (div_pos hM hCurv)

theorem asymptoticDecayLength_sq
    {H ε V₀ lam_i : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H) (hlam : lam_i ≠ 0)
    (hCurv : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i) :
    asymptoticDecayLength H ε V₀ W lam_i ^ 2 =
      topologicalMass ε V₀ H lam_i /
        deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i := by
  rw [asymptoticDecayLength_def]
  have hM : 0 < topologicalMass ε V₀ H lam_i :=
    topologicalMass_pos hε hV₀ hH hlam
  exact Real.sq_sqrt (le_of_lt (div_pos hM hCurv))

/-- Linearized $2 \times 2$ phase-plane Jacobian matrix
$$J(\lambda_i) =
\begin{pmatrix} 0 & 1 \\ \mathcal{L}_0''(\lambda_i)/M(\lambda_i) & 0 \end{pmatrix}$$
governing the first-order dynamical system
$\frac{\mathrm{d}}{\mathrm{d}X}(\delta\lambda, \delta\lambda_X)$
in the vicinity of a critical point $\lambda_i$ (`m0903a.tex:172–175`). -/
noncomputable def saddlePointJacobian (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam_i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun r c =>
    if r = 0 then (if c = 0 then 0 else 1)
    else (if c = 0 then
      deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i / topologicalMass ε V₀ H lam_i
      else 0)

theorem saddlePointJacobian_def (H ε V₀ : ℝ) (W : ℝ → ℝ)
    (lam_i : ℝ) (r c : Fin 2) :
    saddlePointJacobian H ε V₀ W lam_i r c =
      if r = 0 then (if c = 0 then 0 else 1)
      else (if c = 0 then
        deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i / topologicalMass ε V₀ H lam_i
        else 0) := by
  rfl

/-- The phase-plane Jacobian $J(\lambda_i)$ is traceless (Hamiltonian area-preserving flow)
and has negative determinant $-\mathcal{L}_0''(\lambda_i)/M(\lambda_i) = -1/\xi_i^2 < 0$,
confirming that $(\lambda_i, 0)$ is a hyperbolic saddle point (`m0903a.tex:144, 172`). -/
theorem saddlePointJacobian_trace_eq_zero (H ε V₀ : ℝ) (W : ℝ → ℝ) (lam_i : ℝ) :
    saddlePointJacobian H ε V₀ W lam_i 0 0 +
      saddlePointJacobian H ε V₀ W lam_i 1 1 = 0 := by
  simp [saddlePointJacobian]

theorem saddlePointJacobian_det_eq_neg_inv_sq
    {H ε V₀ lam_i : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H) (hlam : lam_i ≠ 0)
    (hCurv : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i) :
    saddlePointJacobian H ε V₀ W lam_i 0 0 *
        saddlePointJacobian H ε V₀ W lam_i 1 1 -
      saddlePointJacobian H ε V₀ W lam_i 0 1 *
        saddlePointJacobian H ε V₀ W lam_i 1 0 =
      -(1 / asymptoticDecayLength H ε V₀ W lam_i ^ 2) := by
  rw [asymptoticDecayLength_sq hε hV₀ hH hlam hCurv]
  simp [saddlePointJacobian]

/-- **Jacobian Eigenvalue Verification for $+1/\xi_i$ (`m0903a.tex:172–175`)**:
The vector $(1, 1/\xi_i)^{\mathsf{T}}$ is an eigenvector of the phase-plane Jacobian
$J(\lambda_i)$ with unstable eigenvalue $+1/\xi_i$. -/
theorem saddlePointJacobian_eigenvec_pos
    {H ε V₀ lam_i : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H) (hlam : lam_i ≠ 0)
    (hCurv : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i) :
    let ξ_i := asymptoticDecayLength H ε V₀ W lam_i
    let J := saddlePointJacobian H ε V₀ W lam_i
    J 0 0 * 1 + J 0 1 * (1 / ξ_i) = (1 / ξ_i) * 1 ∧
    J 1 0 * 1 + J 1 1 * (1 / ξ_i) = (1 / ξ_i) * (1 / ξ_i) := by
  intro ξ_i J
  refine ⟨by simp [J, saddlePointJacobian], ?_⟩
  have hsq : ξ_i ^ 2 =
      topologicalMass ε V₀ H lam_i /
        deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i :=
    asymptoticDecayLength_sq hε hV₀ hH hlam hCurv
  have hM : topologicalMass ε V₀ H lam_i ≠ 0 :=
    ne_of_gt (topologicalMass_pos hε hV₀ hH hlam)
  have hC : deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i ≠ 0 := ne_of_gt hCurv
  simp only [J, saddlePointJacobian, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one,
    zero_mul, add_zero]
  calc
    deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i /
        topologicalMass ε V₀ H lam_i
      = 1 / (topologicalMass ε V₀ H lam_i /
          deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i) := by
        field_simp [hM, hC]
    _ = 1 / ξ_i ^ 2 := by rw [hsq]
    _ = (1 / ξ_i) * (1 / ξ_i) := by ring

/-- **Jacobian Eigenvalue Verification for $-1/\xi_i$ (`m0903a.tex:172–175`)**:
The vector $(1, -1/\xi_i)^{\mathsf{T}}$ is an eigenvector of the phase-plane Jacobian
$J(\lambda_i)$ with stable eigenvalue $-1/\xi_i$. -/
theorem saddlePointJacobian_eigenvec_neg
    {H ε V₀ lam_i : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H) (hlam : lam_i ≠ 0)
    (hCurv : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i) :
    let ξ_i := asymptoticDecayLength H ε V₀ W lam_i
    let J := saddlePointJacobian H ε V₀ W lam_i
    J 0 0 * 1 + J 0 1 * (-(1 / ξ_i)) = (-(1 / ξ_i)) * 1 ∧
    J 1 0 * 1 + J 1 1 * (-(1 / ξ_i)) = (-(1 / ξ_i)) * (-(1 / ξ_i)) := by
  intro ξ_i J
  have hpos := (saddlePointJacobian_eigenvec_pos hε hV₀ hH hlam hCurv).2
  refine ⟨by simp [J, saddlePointJacobian], ?_⟩
  simp only [J, saddlePointJacobian, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one,
    zero_mul, add_zero] at hpos ⊢
  rw [hpos]
  ring

/-- **Asymptotic Exponential Modes of the Linearized Dynamical System (`m0903a.tex:172–175`)**:
Any linear combination $\delta\lambda(X) = c_+ \mathrm{e}^{X/\xi_i} + c_- \mathrm{e}^{-X/\xi_i}$
with characteristic decay length $\xi_i$ from Equation (17) satisfies the linearized
Euler-Lagrange equation
$$M(\lambda_i)\,\delta\lambda_{XX}(X) -
\left.\frac{\partial^2\mathcal{L}_0}{\partial\lambda^2}\right|_{\lambda_i}
\delta\lambda(X) = 0.$$ -/
theorem linearizedMode_solves_eulerLagrange
    {H ε V₀ lam_i c_pos c_neg X : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H) (hlam : lam_i ≠ 0)
    (hCurv : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i) :
    let ξ_i := asymptoticDecayLength H ε V₀ W lam_i
    let δlam : ℝ → ℝ := fun x => c_pos * Real.exp (x / ξ_i) + c_neg * Real.exp (-x / ξ_i)
    topologicalMass ε V₀ H lam_i * deriv (deriv δlam) X -
      deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i * δlam X = 0 := by
  intro ξ_i δlam
  have hξ_nz : ξ_i ≠ 0 := ne_of_gt (asymptoticDecayLength_pos hε hV₀ hH hlam hCurv)
  have hsq : ξ_i ^ 2 =
      topologicalMass ε V₀ H lam_i /
        deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i :=
    asymptoticDecayLength_sq hε hV₀ hH hlam hCurv
  have hd1 : ∀ x : ℝ,
      HasDerivAt δlam
        ((c_pos / ξ_i) * Real.exp (x / ξ_i) - (c_neg / ξ_i) * Real.exp (-x / ξ_i)) x := by
    intro x
    have ha1 : HasDerivAt (fun t : ℝ => t / ξ_i) (1 / ξ_i) x := by
      simpa using (hasDerivAt_id x).div_const ξ_i
    have ha2 : HasDerivAt (fun t : ℝ => -t / ξ_i) (-1 / ξ_i) x := by
      simpa using ((hasDerivAt_id x).neg).div_const ξ_i
    have he1 := (Real.hasDerivAt_exp (x / ξ_i)).comp x ha1
    have he2 := (Real.hasDerivAt_exp (-x / ξ_i)).comp x ha2
    have hm := (he1.const_mul c_pos).add (he2.const_mul c_neg)
    change HasDerivAt δlam _ x at hm
    refine hm.congr_deriv ?_
    ring
  have hd1_eq : deriv δlam =
      fun x => (c_pos / ξ_i) * Real.exp (x / ξ_i) - (c_neg / ξ_i) * Real.exp (-x / ξ_i) := by
    ext x
    exact (hd1 x).deriv
  have hd2 : HasDerivAt (deriv δlam) ((1 / ξ_i ^ 2) * δlam X) X := by
    rw [hd1_eq]
    have ha1 : HasDerivAt (fun t : ℝ => t / ξ_i) (1 / ξ_i) X := by
      simpa using (hasDerivAt_id X).div_const ξ_i
    have ha2 : HasDerivAt (fun t : ℝ => -t / ξ_i) (-1 / ξ_i) X := by
      simpa using ((hasDerivAt_id X).neg).div_const ξ_i
    have he1 := (Real.hasDerivAt_exp (X / ξ_i)).comp X ha1
    have he2 := (Real.hasDerivAt_exp (-X / ξ_i)).comp X ha2
    have hm := (he1.const_mul (c_pos / ξ_i)).sub (he2.const_mul (c_neg / ξ_i))
    refine hm.congr_deriv ?_
    dsimp [δlam]
    field_simp [hξ_nz]
    ring
  rw [hd2.deriv]
  have hC_nz : deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i ≠ 0 := ne_of_gt hCurv
  have hM_eq : topologicalMass ε V₀ H lam_i =
      ξ_i ^ 2 * deriv (deriv (uniformLagrangian H ε V₀ W)) lam_i := by
    rw [hsq, div_mul_cancel₀ _ hC_nz]
  rw [hM_eq]
  field_simp [hξ_nz]
  ring

/-- **Geometric Asymmetry Ratio of Asymptotic Decay Lengths (`m0903a.tex:174–176`)**:
The ratio of the thin-phase decay length $\xi_2$ to the thick-phase decay length $\xi_1$ is
$$\frac{\xi_2}{\xi_1} = \left(\frac{\lambda_1}{\lambda_2}\right)^2
\sqrt{\frac{\mathcal{L}_0''(\lambda_1)}{\mathcal{L}_0''(\lambda_2)}}.$$ -/
theorem asymptoticDecayLength_ratio
    {H ε V₀ lam₁ lam₂ : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hCurv₁ : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁)
    (hCurv₂ : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂) :
    asymptoticDecayLength H ε V₀ W lam₂ /
        asymptoticDecayLength H ε V₀ W lam₁ =
      (lam₁ / lam₂) ^ 2 *
        Real.sqrt (deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁ /
          deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂) := by
  have hParam : 0 < ε * V₀ ^ 2 * H := by
    have : 0 < V₀ ^ 2 := sq_pos_of_ne_zero hV₀
    positivity
  rw [asymptoticDecayLength_eq_closedForm hlam₁,
    asymptoticDecayLength_eq_closedForm hlam₂,
    asymptoticDecayLengthClosedForm_def, asymptoticDecayLengthClosedForm_def]
  have h6_nz : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h1_nz : lam₁ ≠ 0 := ne_of_gt hlam₁
  have h2_nz : lam₂ ≠ 0 := ne_of_gt hlam₂
  have hP_nz : ε * V₀ ^ 2 * H ≠ 0 := ne_of_gt hParam
  have hC1_nz : deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁ ≠ 0 := ne_of_gt hCurv₁
  have hC2_nz : deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂ ≠ 0 := ne_of_gt hCurv₂
  have hSqrt :
      Real.sqrt (ε * V₀ ^ 2 * H / deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂) /
        Real.sqrt (ε * V₀ ^ 2 * H / deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁) =
      Real.sqrt (deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁ /
        deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂) := by
    rw [← Real.sqrt_div (le_of_lt (div_pos hParam hCurv₂))]
    congr 1
    field_simp [hP_nz, hC1_nz, hC2_nz]
  calc
    (1 / (2 * Real.sqrt 6 * lam₂ ^ 2) *
        Real.sqrt (ε * V₀ ^ 2 * H / deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂)) /
      (1 / (2 * Real.sqrt 6 * lam₁ ^ 2) *
        Real.sqrt (ε * V₀ ^ 2 * H / deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁))
      = ((1 / (2 * Real.sqrt 6 * lam₂ ^ 2)) / (1 / (2 * Real.sqrt 6 * lam₁ ^ 2))) *
          (Real.sqrt (ε * V₀ ^ 2 * H / deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂) /
            Real.sqrt (ε * V₀ ^ 2 * H / deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁)) := by
        ring
    _ = (lam₁ / lam₂) ^ 2 *
          Real.sqrt (deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁ /
            deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂) := by
        rw [hSqrt]
        congr 1
        field_simp [h6_nz, h1_nz, h2_nz]

/-- **Severe Compression of the Thin-Phase Decay Length (`m0903a.tex:175–177`)**:
When the thin phase is more stretched than the thick phase ($0 < \lambda_1 < \lambda_2$) and at
least as stiff ($\mathcal{L}_0''(\lambda_1) \le \mathcal{L}_0''(\lambda_2)$), the decay length
$\xi_2$ into the thin phase is compressed by at least $(\lambda_1 / \lambda_2)^2 < 1$:
$$\xi_2 \le \left(\frac{\lambda_1}{\lambda_2}\right)^2 \xi_1 < \xi_1.$$ -/
theorem asymptoticDecayLength_thinPhase_compressed
    {H ε V₀ lam₁ lam₂ : ℝ} {W : ℝ → ℝ}
    (hε : 0 < ε) (hV₀ : V₀ ≠ 0) (hH : 0 < H)
    (hlam₁ : 0 < lam₁) (h12 : lam₁ < lam₂)
    (hCurv₁ : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁)
    (hCurv_le : deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁ ≤
      deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂) :
    asymptoticDecayLength H ε V₀ W lam₂ ≤
      (lam₁ / lam₂) ^ 2 * asymptoticDecayLength H ε V₀ W lam₁ ∧
    (lam₁ / lam₂) ^ 2 * asymptoticDecayLength H ε V₀ W lam₁ <
      asymptoticDecayLength H ε V₀ W lam₁ := by
  have hlam₂ : 0 < lam₂ := lt_trans hlam₁ h12
  have hCurv₂ : 0 < deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂ :=
    lt_of_lt_of_le hCurv₁ hCurv_le
  have hξ₁ : 0 < asymptoticDecayLength H ε V₀ W lam₁ :=
    asymptoticDecayLength_pos hε hV₀ hH (ne_of_gt hlam₁) hCurv₁
  have hRatio := asymptoticDecayLength_ratio hε hV₀ hH hlam₁ hlam₂ hCurv₁ hCurv₂
  have hDiv_le :
      deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁ /
        deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂ ≤ 1 :=
    (div_le_one hCurv₂).mpr hCurv_le
  have hSqrt_le :
      Real.sqrt (deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁ /
        deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hDiv_le
  have hξ₂_eq :
      asymptoticDecayLength H ε V₀ W lam₂ =
        (lam₁ / lam₂) ^ 2 *
          Real.sqrt (deriv (deriv (uniformLagrangian H ε V₀ W)) lam₁ /
            deriv (deriv (uniformLagrangian H ε V₀ W)) lam₂) *
          asymptoticDecayLength H ε V₀ W lam₁ :=
    (div_eq_iff (ne_of_gt hξ₁)).mp hRatio
  have hRatio_lt_one : (lam₁ / lam₂) ^ 2 < 1 := by
    have hdiv_lt : lam₁ / lam₂ < 1 := (div_lt_one hlam₂).mpr h12
    have hdiv_pos : 0 < lam₁ / lam₂ := div_pos hlam₁ hlam₂
    nlinarith
  constructor
  · rw [hξ₂_eq]
    have hpos : 0 ≤ (lam₁ / lam₂) ^ 2 * asymptoticDecayLength H ε V₀ W lam₁ := by positivity
    nlinarith
  · nlinarith

/-! ## Concrete Intended-Domain Non-Vacuity and Counterexample Verifications -/

/-- Concrete bistable strain energy density $W_{\mathrm{model}}(\lambda) =
(\lambda - 1)^2(\lambda - 2)^2 + \frac{1}{2}\lambda^2$ whose uniform energy landscape at
$H = 1, \varepsilon = 1, V_0 = 1$ is the double-well potential
$\mathcal{L}_0(\lambda) = (\lambda - 1)^2(\lambda - 2)^2$ with coexisting thick phase
$\lambda_1 = 1$ and thin phase $\lambda_2 = 2$. -/
noncomputable def bistableStrainEnergyModel (lam : ℝ) : ℝ :=
  (lam - 1) ^ 2 * (lam - 2) ^ 2 + (1 / 2 : ℝ) * lam ^ 2

theorem bistableStrainEnergyModel_def (lam : ℝ) :
    bistableStrainEnergyModel lam =
      (lam - 1) ^ 2 * (lam - 2) ^ 2 + (1 / 2 : ℝ) * lam ^ 2 := by
  rfl

theorem uniformLagrangian_bistableStrainEnergyModel (lam : ℝ) :
    uniformLagrangian 1 1 1 bistableStrainEnergyModel lam =
      (lam - 1) ^ 2 * (lam - 2) ^ 2 := by
  rw [uniformLagrangian_def, bistableStrainEnergyModel_def, nominalElectrostaticEnergy_apply]
  ring

theorem deriv_uniformLagrangian_bistableStrainEnergyModel :
    deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel) =
      fun lam : ℝ => 2 * (lam - 1) * (lam - 2) * (2 * lam - 3) := by
  ext lam
  have hEq : uniformLagrangian 1 1 1 bistableStrainEnergyModel =
      fun x : ℝ => (x - 1) ^ 2 * (x - 2) ^ 2 := by
    ext x
    exact uniformLagrangian_bistableStrainEnergyModel x
  rw [hEq]
  have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (lam - 1)) lam := by
    have hp := ((hasDerivAt_id lam).sub_const 1).pow 2
    change HasDerivAt (fun x : ℝ => (x - 1) ^ 2) _ lam at hp
    refine hp.congr_deriv ?_
    simp only [id_eq]
    ring
  have h2 : HasDerivAt (fun x : ℝ => (x - 2) ^ 2) (2 * (lam - 2)) lam := by
    have hp := ((hasDerivAt_id lam).sub_const 2).pow 2
    change HasDerivAt (fun x : ℝ => (x - 2) ^ 2) _ lam at hp
    refine hp.congr_deriv ?_
    simp only [id_eq]
    ring
  have hm := h1.mul h2
  change HasDerivAt (fun x : ℝ => (x - 1) ^ 2 * (x - 2) ^ 2) _ lam at hm
  rw [hm.deriv]
  ring

theorem secondDeriv_uniformLagrangian_bistableStrainEnergyModel (lam : ℝ) :
    deriv (deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel)) lam =
      12 * lam ^ 2 - 36 * lam + 26 := by
  rw [deriv_uniformLagrangian_bistableStrainEnergyModel]
  have hEq : (fun x : ℝ => 2 * (x - 1) * (x - 2) * (2 * x - 3)) =
      fun x : ℝ => 4 * x ^ 3 - 18 * x ^ 2 + 26 * x - 12 := by
    ext x; ring
  rw [hEq]
  have h3 : HasDerivAt (fun x : ℝ => 4 * x ^ 3) (12 * lam ^ 2) lam := by
    have hp := (hasDerivAt_pow 3 lam).const_mul 4
    refine hp.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x : ℝ => 18 * x ^ 2) (36 * lam) lam := by
    have hp := (hasDerivAt_pow 2 lam).const_mul 18
    refine hp.congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun x : ℝ => 26 * x) 26 lam := by
    simpa using (hasDerivAt_id lam).const_mul 26
  have hfull := ((h3.sub h2).add h1).sub_const 12
  change HasDerivAt (fun x : ℝ => 4 * x ^ 3 - 18 * x ^ 2 + 26 * x - 12) _ lam at hfull
  rw [hfull.deriv]

/-- **Concrete Counterexample to the Literal Lower Limit $\lambda_1$ in Equation (15)
(`m0903a.tex:150–152`, documented in `README.md#formalization-notes`)**:
On the smooth bistable model $\mathcal{L}_0(\lambda) = (\lambda - 1)^2(\lambda - 2)^2$,
the Equation (15) profile kernel is not interval-integrable on $[1, 3/2]$. -/
theorem eq15_bistableModel_lowerLimit_nonintegrable :
    ¬ IntervalIntegrable
      (heteroclinicProfileKernel 1 1 1 bistableStrainEnergyModel 1) volume 1 (3 / 2 : ℝ) := by
  refine heteroclinicProfileKernel_not_intervalIntegrable_at_saddle
    (C := 1) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro l hl
    rw [uniformLagrangian_bistableStrainEnergyModel, uniformLagrangian_bistableStrainEnergyModel]
    have h1 : 0 < l - 1 := by linarith [hl.1]
    have h2 : 0 < 2 - l := by linarith [hl.2]
    nlinarith [sq_pos_of_pos h1, sq_pos_of_pos h2]
  · intro l hl
    rw [uniformLagrangian_bistableStrainEnergyModel, uniformLagrangian_bistableStrainEnergyModel]
    have h2 : (l - 2) ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
    nlinarith [sq_nonneg (l - 1)]

/-- **Joint Non-Vacuity of the Bistable Domain-Wall Theory**:
On the concrete bistable electromechanical system ($H = 1, \varepsilon = 1, V_0 = 1$,
$\lambda_1 = 1, \lambda_2 = 2$), all standing and local hypotheses of the Hamiltonian
coexistence, spinodal instability, heteroclinic orbit, and asymmetric decay-length theorems
hold simultaneously:
1. Equal-energy coexistence $\mathcal{L}_0(\lambda_1) = \mathcal{L}_0(\lambda_2) = 0$ and
   equilibrium criticality $\mathcal{L}_0'(\lambda_1) = \mathcal{L}_0'(\lambda_2) = 0$;
2. Strictly positive saddle-point curvatures $\mathcal{L}_0''(\lambda_1) = 2 > 0$ and
   $\mathcal{L}_0''(\lambda_2) = 2 > 0$ with negative Jacobian determinants;
3. Spinodal instability $\mathcal{L}_0''(3/2) = -1 < 0$ and positive barrier height
   $\mathcal{L}_0(3/2) = 1/16 > \mathcal{L}_0(\lambda_1)$ at the midpoint $\lambda = 3/2$;
4. Exact $4:1$ geometric compression of the thin-phase decay length:
   $\xi_2 = \frac{1}{4}\xi_1 < \xi_1$. -/
theorem bistableModel_joint_nonvacuity :
    uniformLagrangian 1 1 1 bistableStrainEnergyModel 1 = 0 ∧
    uniformLagrangian 1 1 1 bistableStrainEnergyModel 2 = 0 ∧
    deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel) 1 = 0 ∧
    deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel) 2 = 0 ∧
    deriv (deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel)) 1 = 2 ∧
    deriv (deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel)) 2 = 2 ∧
    deriv (deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel)) (3 / 2 : ℝ) = -1 ∧
    uniformLagrangian 1 1 1 bistableStrainEnergyModel (3 / 2 : ℝ) = 1 / 16 ∧
    asymptoticDecayLength 1 1 1 bistableStrainEnergyModel 2 =
      (1 / 4 : ℝ) * asymptoticDecayLength 1 1 1 bistableStrainEnergyModel 1 ∧
    asymptoticDecayLength 1 1 1 bistableStrainEnergyModel 2 <
      asymptoticDecayLength 1 1 1 bistableStrainEnergyModel 1 := by
  have hL1 : uniformLagrangian 1 1 1 bistableStrainEnergyModel 1 = 0 := by
    rw [uniformLagrangian_bistableStrainEnergyModel]; norm_num
  have hL2 : uniformLagrangian 1 1 1 bistableStrainEnergyModel 2 = 0 := by
    rw [uniformLagrangian_bistableStrainEnergyModel]; norm_num
  have hdL1 : deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel) 1 = 0 := by
    rw [deriv_uniformLagrangian_bistableStrainEnergyModel]; norm_num
  have hdL2 : deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel) 2 = 0 := by
    rw [deriv_uniformLagrangian_bistableStrainEnergyModel]; norm_num
  have hddL1 : deriv (deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel)) 1 = 2 := by
    rw [secondDeriv_uniformLagrangian_bistableStrainEnergyModel]; norm_num
  have hddL2 : deriv (deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel)) 2 = 2 := by
    rw [secondDeriv_uniformLagrangian_bistableStrainEnergyModel]; norm_num
  have hddLmid :
      deriv (deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel)) (3 / 2 : ℝ) = -1 := by
    rw [secondDeriv_uniformLagrangian_bistableStrainEnergyModel]; norm_num
  have hLmid :
      uniformLagrangian 1 1 1 bistableStrainEnergyModel (3 / 2 : ℝ) = 1 / 16 := by
    rw [uniformLagrangian_bistableStrainEnergyModel]; norm_num
  have hC1 : 0 < deriv (deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel)) 1 := by
    rw [hddL1]; norm_num
  have hC2 : 0 < deriv (deriv (uniformLagrangian 1 1 1 bistableStrainEnergyModel)) 2 := by
    rw [hddL2]; norm_num
  have hRatio := asymptoticDecayLength_ratio
    (W := bistableStrainEnergyModel)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) hC1 hC2
  rw [hddL1, hddL2, div_self (by norm_num), Real.sqrt_one, mul_one] at hRatio
  have hξ1_pos : 0 < asymptoticDecayLength 1 1 1 bistableStrainEnergyModel 1 :=
    asymptoticDecayLength_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC1
  have hξ2_eq :
      asymptoticDecayLength 1 1 1 bistableStrainEnergyModel 2 =
        (1 / 4 : ℝ) * asymptoticDecayLength 1 1 1 bistableStrainEnergyModel 1 := by
    have h := (div_eq_iff (ne_of_gt hξ1_pos)).mp hRatio
    linarith
  refine ⟨hL1, hL2, hdL1, hdL2, hddL1, hddL2, hddLmid, hLmid, hξ2_eq, ?_⟩
  linarith

/-- Smooth bistable strain energy density
$W_{\mathrm{kink}}(\lambda) = \frac{(\lambda - 1)^2(\lambda - 2)^2}{48\lambda^4} +
\frac{1}{2}\lambda^2$, whose uniform energy landscape at $H = 1, \varepsilon = 1, V_0 = 1$
admits the explicit smooth global heteroclinic orbit
$\lambda(X) = 1 + (1 + \mathrm{e}^{-X})^{-1}$ connecting $\lambda_1 = 1$ at $-\infty$ to
$\lambda_2 = 2$ at $+\infty$. -/
noncomputable def kinkStrainEnergyModel (lam : ℝ) : ℝ :=
  (lam - 1) ^ 2 * (lam - 2) ^ 2 / (48 * lam ^ 4) + (1 / 2 : ℝ) * lam ^ 2

/-- Explicit smooth global heteroclinic domain-wall profile
$\lambda(X) = 1 + (1 + \mathrm{e}^{-X})^{-1}$ connecting $\lambda_1 = 1$ to $\lambda_2 = 2$. -/
noncomputable def kinkOrbit (X : ℝ) : ℝ :=
  1 + (1 + Real.exp (-X))⁻¹

private theorem uniformLagrangian_kinkStrainEnergyModel (lam : ℝ) :
    uniformLagrangian 1 1 1 kinkStrainEnergyModel lam =
      (lam - 1) ^ 2 * (lam - 2) ^ 2 / (48 * lam ^ 4) := by
  rw [uniformLagrangian_def, kinkStrainEnergyModel, nominalElectrostaticEnergy_apply]
  ring

private theorem kinkOrbit_mem_Ioo (X : ℝ) : kinkOrbit X ∈ Ioo (1 : ℝ) 2 := by
  have he : 0 < Real.exp (-X) := Real.exp_pos (-X)
  have hden : 1 < 1 + Real.exp (-X) := by linarith
  have hinv_pos : 0 < (1 + Real.exp (-X))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : (1 + Real.exp (-X))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hden
  unfold kinkOrbit
  exact ⟨by linarith, by linarith⟩

private theorem hasDerivAt_kinkOrbit (X : ℝ) :
    HasDerivAt kinkOrbit ((kinkOrbit X - 1) * (2 - kinkOrbit X)) X := by
  have hden_pos : 0 < 1 + Real.exp (-X) := by linarith [Real.exp_pos (-X)]
  have hden_nz : 1 + Real.exp (-X) ≠ 0 := ne_of_gt hden_pos
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-X)) X := by
    have h := (Real.hasDerivAt_exp (-X)).comp X (hasDerivAt_id X).neg
    refine h.congr_deriv ?_
    ring
  have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp (-x))⁻¹)
      (Real.exp (-X) / (1 + Real.exp (-X)) ^ 2) X := by
    have h := (hexp.const_add (1 : ℝ)).inv hden_nz
    refine h.congr_deriv ?_
    ring
  have hfull := hinv.const_add (1 : ℝ)
  change HasDerivAt kinkOrbit _ X at hfull
  refine hfull.congr_deriv ?_
  unfold kinkOrbit
  field_simp [hden_nz]
  ring

private theorem heteroclinicSlope_kinkStrainEnergyModel {l : ℝ} (hl : l ∈ Icc (1 : ℝ) 2) :
    heteroclinicSlope 1 1 1 kinkStrainEnergyModel 1 l = (l - 1) * (2 - l) := by
  rw [heteroclinicSlope_def, uniformLagrangian_kinkStrainEnergyModel,
    uniformLagrangian_kinkStrainEnergyModel]
  have h1 : 0 ≤ l - 1 := sub_nonneg.mpr hl.1
  have h2 : 0 ≤ 2 - l := sub_nonneg.mpr hl.2
  have hl_pos : 0 < l := by linarith [hl.1]
  have hArg :
      (l - 1) ^ 2 * (l - 2) ^ 2 / (48 * l ^ 4) -
        (1 - 1) ^ 2 * (1 - 2) ^ 2 / (48 * (1 : ℝ) ^ 4) =
      ((l - 1) * (2 - l) / (4 * Real.sqrt 3 * l ^ 2)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [ne_of_gt hl_pos]
    ring
  have hNonneg : 0 ≤ (l - 1) * (2 - l) / (4 * Real.sqrt 3 * l ^ 2) := by positivity
  rw [hArg, Real.sqrt_sq hNonneg]
  have h3_nz : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hl2_nz : l ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hl_pos)
  simp only [one_pow, mul_one, Real.sqrt_one, div_one]
  field_simp [h3_nz, hl2_nz]

/-- **Joint Non-Vacuity on a Concrete Smooth Global Heteroclinic Orbit**:
For `kinkStrainEnergyModel` ($H = 1, \varepsilon = 1, V_0 = 1$) and the explicit smooth profile
$\lambda(X) = 1 + (1 + \mathrm{e}^{-X})^{-1}$:
1. $\lambda(X) \in (1, 2)$ globally, with far-field saddle limits $\lambda(X) \to 1$ as
   $X \to -\infty$ and $\lambda(X) \to 2$ as $X \to +\infty$;
2. $\lambda$ solves the Equation (14) heteroclinic ODE, conserves the Equation (13)
   Hamiltonian at $\mathcal{H} = 0 = -\mathcal{L}_0(1) = -\mathcal{L}_0(2)$, and satisfies the
   second-order Euler-Lagrange equation identically on $\mathbb{R}$;
3. $\lambda$ satisfies the repaired Equation (15) displacement integral on every pair
   $X_0, X \in \mathbb{R}$;
4. The excess energy integral over $[-R, R]$ converges as $R \to +\infty$ to the strictly
   positive closed-form Equation (16) BPS interface energy $\gamma > 0$. -/
theorem concreteHeteroclinicOrbit_joint_nonvacuity :
    (∀ x : ℝ, kinkOrbit x ∈ Ioo (1 : ℝ) 2) ∧
    Tendsto kinkOrbit atBot (nhds 1) ∧
    Tendsto kinkOrbit atTop (nhds 2) ∧
    (∀ x : ℝ, deriv kinkOrbit x =
      heteroclinicSlope 1 1 1 kinkStrainEnergyModel 1 (kinkOrbit x)) ∧
    (∀ x : ℝ, domainWallHamiltonian 1 1 1 kinkStrainEnergyModel
      (kinkOrbit x) (deriv kinkOrbit x) = 0) ∧
    (∀ x : ℝ, eulerLagrangeResidual 1 1 1 kinkStrainEnergyModel kinkOrbit x = 0) ∧
    (∀ X₀ X : ℝ,
      heteroclinicProfileDisplacement 1 1 1 kinkStrainEnergyModel 1
        (kinkOrbit X₀) (kinkOrbit X) = X - X₀) ∧
    Tendsto
      (fun R : ℝ => ∫ x in (-R)..R,
        excessEnergyDensity 1 1 1 kinkStrainEnergyModel 1 (kinkOrbit x) (deriv kinkOrbit x))
      atTop (nhds (bpsInterfaceEnergy 1 1 1 kinkStrainEnergyModel 1 2)) ∧
    0 < bpsInterfaceEnergy 1 1 1 kinkStrainEnergyModel 1 2 := by
  have hIoo : ∀ x : ℝ, kinkOrbit x ∈ Ioo (1 : ℝ) 2 := kinkOrbit_mem_Ioo
  have hIcc : ∀ x : ℝ, kinkOrbit x ∈ Icc (1 : ℝ) 2 := fun x => Ioo_subset_Icc_self (hIoo x)
  have hnz : ∀ x : ℝ, kinkOrbit x ≠ 0 := fun x => by linarith [(hIoo x).1]
  have hOde : ∀ x : ℝ,
      deriv kinkOrbit x = heteroclinicSlope 1 1 1 kinkStrainEnergyModel 1 (kinkOrbit x) := by
    intro x
    rw [(hasDerivAt_kinkOrbit x).deriv, heteroclinicSlope_kinkStrainEnergyModel (hIcc x)]
  have hL0_1 : uniformLagrangian 1 1 1 kinkStrainEnergyModel 1 = 0 := by
    rw [uniformLagrangian_kinkStrainEnergyModel]; norm_num
  have hBar : ∀ x : ℝ,
      uniformLagrangian 1 1 1 kinkStrainEnergyModel 1 ≤
        uniformLagrangian 1 1 1 kinkStrainEnergyModel (kinkOrbit x) := by
    intro x
    rw [hL0_1, uniformLagrangian_kinkStrainEnergyModel]
    positivity
  have hHam : ∀ x : ℝ,
      domainWallHamiltonian 1 1 1 kinkStrainEnergyModel (kinkOrbit x) (deriv kinkOrbit x) = 0 := by
    intro x
    have hiff := hamiltonian_eq_farField_iff_heteroclinicOrbit
      (H := 1) (ε := 1) (V₀ := 1) (W := kinkStrainEnergyModel) (lam₁ := 1)
      (lam := kinkOrbit x) (dlam := deriv kinkOrbit x)
      (by norm_num) (by norm_num) (by norm_num) (hnz x) (hBar x)
    rw [hL0_1, neg_zero] at hiff
    exact hiff.mpr (Or.inl (hOde x))
  have hEL : ∀ x : ℝ, eulerLagrangeResidual 1 1 1 kinkStrainEnergyModel kinkOrbit x = 0 := by
    intro x
    have hd1 : DifferentiableAt ℝ kinkOrbit x := (hasDerivAt_kinkOrbit x).differentiableAt
    have hdlam_eq : deriv kinkOrbit = fun y => (kinkOrbit y - 1) * (2 - kinkOrbit y) :=
      funext (fun y => (hasDerivAt_kinkOrbit y).deriv)
    have hd2 : DifferentiableAt ℝ (deriv kinkOrbit) x := by
      rw [hdlam_eq]
      exact (hd1.sub_const 1).mul (differentiableAt_const 2 |>.sub hd1)
    have hM : DifferentiableAt ℝ (topologicalMass 1 1 1) (kinkOrbit x) :=
      (hasDerivAt_topologicalMass (hnz x)).differentiableAt
    have hL₀ : DifferentiableAt ℝ (uniformLagrangian 1 1 1 kinkStrainEnergyModel)
        (kinkOrbit x) := by
      have hEq : uniformLagrangian 1 1 1 kinkStrainEnergyModel =
          fun l => (l - 1) ^ 2 * (l - 2) ^ 2 / (48 * l ^ 4) :=
        funext uniformLagrangian_kinkStrainEnergyModel
      rw [hEq]
      refine (((differentiableAt_id.sub_const 1).pow 2).mul
        ((differentiableAt_id.sub_const 2).pow 2)).div
        ((differentiableAt_id.pow 4).const_mul 48)
        (mul_ne_zero (by norm_num) (pow_ne_zero 4 (hnz x)))
    have hH_deriv := (hasDerivAt_domainWallHamiltonian_along_trajectory hd1 hd2 hM hL₀).deriv
    have hZero : deriv (fun y => domainWallHamiltonian 1 1 1 kinkStrainEnergyModel
        (kinkOrbit y) (deriv kinkOrbit y)) x = 0 := by
      have hFun : (fun y => domainWallHamiltonian 1 1 1 kinkStrainEnergyModel
          (kinkOrbit y) (deriv kinkOrbit y)) = fun _ => 0 := funext hHam
      rw [hFun, deriv_const]
    have hProd : deriv kinkOrbit x *
        eulerLagrangeResidual 1 1 1 kinkStrainEnergyModel kinkOrbit x = 0 := by
      linarith
    have hSlope_pos : 0 < deriv kinkOrbit x := by
      rw [(hasDerivAt_kinkOrbit x).deriv]
      exact mul_pos (sub_pos.mpr (hIoo x).1) (sub_pos.mpr (hIoo x).2)
    exact (mul_eq_zero.mp hProd).resolve_left (ne_of_gt hSlope_pos)
  have hLim_bot : Tendsto kinkOrbit atBot (nhds 1) := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atBot atTop :=
      tendsto_atTop_add_const_left atBot 1 h1
    have h3 : Tendsto (fun x : ℝ => (1 + Real.exp (-x))⁻¹) atBot (nhds 0) :=
      tendsto_inv_atTop_zero.comp h2
    have h4 := h3.const_add (1 : ℝ)
    rw [add_zero] at h4
    exact h4
  have hLim_top : Tendsto kinkOrbit atTop (nhds 2) := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (nhds (1 + 0)) :=
      h1.const_add (1 : ℝ)
    have h3 : Tendsto (fun x : ℝ => (1 + Real.exp (-x))⁻¹) atTop (nhds (1 + 0)⁻¹) :=
      h2.inv₀ (by norm_num)
    have h4 := h3.const_add (1 : ℝ)
    have hEq : (1 : ℝ) + (1 + 0)⁻¹ = 2 := by norm_num
    rw [hEq] at h4
    exact h4
  have hCont_lam : Continuous kinkOrbit :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_kinkOrbit x).continuousAt)
  have hCont_dlam : Continuous (deriv kinkOrbit) := by
    have hEq : deriv kinkOrbit = fun y => (kinkOrbit y - 1) * (2 - kinkOrbit y) :=
      funext (fun y => (hasDerivAt_kinkOrbit y).deriv)
    rw [hEq]
    exact (hCont_lam.sub continuous_const).mul (continuous_const.sub hCont_lam)
  have hDisp : ∀ X₀ X : ℝ,
      heteroclinicProfileDisplacement 1 1 1 kinkStrainEnergyModel 1
        (kinkOrbit X₀) (kinkOrbit X) = X - X₀ := by
    intro X₀ X
    have hCont_ker : ContinuousOn (heteroclinicProfileKernel 1 1 1 kinkStrainEnergyModel 1)
        (kinkOrbit '' uIcc X₀ X) := by
      have hKer_def : heteroclinicProfileKernel 1 1 1 kinkStrainEnergyModel 1 =
          fun t => 1 / (t ^ 2 * Real.sqrt (uniformLagrangian 1 1 1 kinkStrainEnergyModel t -
            uniformLagrangian 1 1 1 kinkStrainEnergyModel 1)) :=
        funext (heteroclinicProfileKernel_def 1 1 1 kinkStrainEnergyModel 1)
      rw [hKer_def]
      refine ContinuousOn.mono (s := Ioo (1 : ℝ) 2) ?_ (by rintro _ ⟨x, _, rfl⟩; exact hIoo x)
      intro l hl
      have hl_pos : 0 < l := by linarith [hl.1]
      have hBar_pos : 0 < uniformLagrangian 1 1 1 kinkStrainEnergyModel l -
          uniformLagrangian 1 1 1 kinkStrainEnergyModel 1 := by
        rw [hL0_1, sub_zero, uniformLagrangian_kinkStrainEnergyModel]
        have h1 : 0 < l - 1 := sub_pos.mpr hl.1
        have h2 : 0 < 2 - l := sub_pos.mpr hl.2
        have hnum : 0 < (l - 1) ^ 2 * (l - 2) ^ 2 := by
          nlinarith [sq_pos_of_pos h1, sq_pos_of_pos h2]
        exact div_pos hnum (by positivity)
      have hCont_L : ContinuousAt (uniformLagrangian 1 1 1 kinkStrainEnergyModel) l := by
        have hEq : uniformLagrangian 1 1 1 kinkStrainEnergyModel =
            fun t => (t - 1) ^ 2 * (t - 2) ^ 2 / (48 * t ^ 4) :=
          funext uniformLagrangian_kinkStrainEnergyModel
        rw [hEq]
        exact (((continuousAt_id.sub continuousAt_const).pow 2).mul
          ((continuousAt_id.sub continuousAt_const).pow 2)).div
          ((continuousAt_id.pow 4).const_mul 48)
          (mul_ne_zero (by norm_num) (pow_ne_zero 4 (ne_of_gt hl_pos)))
      have hCont_den : ContinuousAt
          (fun t => t ^ 2 * Real.sqrt (uniformLagrangian 1 1 1 kinkStrainEnergyModel t -
            uniformLagrangian 1 1 1 kinkStrainEnergyModel 1)) l :=
        (continuousAt_id.pow 2).mul ((hCont_L.sub continuousAt_const).sqrt)
      have hDen_nz : l ^ 2 * Real.sqrt (uniformLagrangian 1 1 1 kinkStrainEnergyModel l -
          uniformLagrangian 1 1 1 kinkStrainEnergyModel 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (ne_of_gt hl_pos)) (ne_of_gt (Real.sqrt_pos.mpr hBar_pos))
      exact (continuousAt_const.div hCont_den hDen_nz).continuousWithinAt
    refine heteroclinicProfileX_eq_displacement (by norm_num)
      (fun x _ => (hasDerivAt_kinkOrbit x).congr_deriv
        (by rw [← (hasDerivAt_kinkOrbit x).deriv, hOde x]))
      (by
        have hEq : (fun x => heteroclinicSlope 1 1 1 kinkStrainEnergyModel 1 (kinkOrbit x)) =
            deriv kinkOrbit := funext (fun x => (hOde x).symm)
        rw [hEq]
        exact hCont_dlam.continuousOn)
      hCont_ker
      (fun x _ => hnz x)
      (fun x _ => by
        rw [hL0_1, uniformLagrangian_kinkStrainEnergyModel]
        have h1 : 0 < kinkOrbit x - 1 := sub_pos.mpr (hIoo x).1
        have h2 : 0 < 2 - kinkOrbit x := sub_pos.mpr (hIoo x).2
        have hl_pos : 0 < kinkOrbit x := by linarith [(hIoo x).1]
        have hnum : 0 < (kinkOrbit x - 1) ^ 2 * (kinkOrbit x - 2) ^ 2 := by
          nlinarith [sq_pos_of_pos h1, sq_pos_of_pos h2]
        exact div_pos hnum (by positivity))
  have hKer_eq : ∀ l ∈ Icc (1 : ℝ) 2,
      Real.sqrt (uniformLagrangian 1 1 1 kinkStrainEnergyModel l -
          uniformLagrangian 1 1 1 kinkStrainEnergyModel 1) / l ^ 2 =
        (l - 1) * (2 - l) / (4 * Real.sqrt 3 * l ^ 4) := by
    intro l hl
    have hl_pos : 0 < l := by linarith [hl.1]
    have hSlope := heteroclinicSlope_kinkStrainEnergyModel hl
    rw [heteroclinicSlope_def] at hSlope
    simp only [one_pow, mul_one, Real.sqrt_one, div_one] at hSlope
    have h3_nz : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hl2_nz : l ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hl_pos)
    have hSq :
        Real.sqrt (uniformLagrangian 1 1 1 kinkStrainEnergyModel l -
            uniformLagrangian 1 1 1 kinkStrainEnergyModel 1) =
          (l - 1) * (2 - l) / (4 * Real.sqrt 3 * l ^ 2) := by
      have h4_nz : 4 * Real.sqrt 3 * l ^ 2 ≠ 0 := by positivity
      exact (eq_div_iff h4_nz).mpr (by linarith)
    rw [hSq]
    field_simp [h3_nz, hl2_nz]
  have hCont_ker : ContinuousOn
      (fun l => Real.sqrt (uniformLagrangian 1 1 1 kinkStrainEnergyModel l -
          uniformLagrangian 1 1 1 kinkStrainEnergyModel 1) / l ^ 2)
      (Icc (1 : ℝ) 2) := by
    have hCont_rhs : ContinuousOn (fun l : ℝ => (l - 1) * (2 - l) / (4 * Real.sqrt 3 * l ^ 4))
        (Icc (1 : ℝ) 2) := by
      intro l hl
      have hl_pos : 0 < l := by linarith [hl.1]
      have hden_nz : 4 * Real.sqrt 3 * l ^ 4 ≠ 0 := by positivity
      exact (((continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.sub continuousAt_id)).div
        ((continuousAt_id.pow 4).const_mul (4 * Real.sqrt 3))
        hden_nz).continuousWithinAt
    exact hCont_rhs.congr hKer_eq
  have hBps_lim := tendsto_integral_excessEnergyDensity_bpsInterfaceEnergy
    (H := 1) (ε := 1) (V₀ := 1) (W := kinkStrainEnergyModel) (lam₁ := 1) (lam₂ := 2)
    (lam := kinkOrbit)
    (by norm_num) (by norm_num) hIcc hnz hBar hOde
    (fun x => (hasDerivAt_kinkOrbit x).differentiableAt.hasDerivAt)
    hCont_dlam hCont_ker hLim_bot hLim_top
  have hBps_pos : 0 < bpsInterfaceEnergy 1 1 1 kinkStrainEnergyModel 1 2 := by
    rw [bpsInterfaceEnergy_def]
    have hCoef : 0 < Real.sqrt (1 * (1 : ℝ) ^ 2 * 1) / (2 * Real.sqrt 3) := by positivity
    refine mul_pos hCoef ?_
    have hInt_pos :
        0 < ∫ l in (1 : ℝ)..(2 : ℝ),
          Real.sqrt (uniformLagrangian 1 1 1 kinkStrainEnergyModel l -
              uniformLagrangian 1 1 1 kinkStrainEnergyModel 1) / l ^ 2 := by
      refine intervalIntegral.integral_pos (by norm_num) hCont_ker ?_ ?_
      · intro l hl
        rw [hKer_eq l (Ioc_subset_Icc_self hl)]
        have h1 : 0 ≤ l - 1 := sub_nonneg.mpr (le_of_lt hl.1)
        have h2 : 0 ≤ 2 - l := sub_nonneg.mpr hl.2
        have hl_pos : 0 < l := by linarith [hl.1]
        positivity
      · refine ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [hKer_eq (3 / 2) ⟨by norm_num, by norm_num⟩]
        positivity
    exact hInt_pos
  exact ⟨hIoo, hLim_bot, hLim_top, hOde, hHam, hEL, hDisp, hBps_lim, hBps_pos⟩

end Papers.arxiv_2609_03913

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Kun Xu, "Wave-Particle
   Decomposition for Kinetic Equations I: Theory and Numerics", arXiv:2606.26915 (v1),
   https://arxiv.org/abs/2606.26915v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26915.MomentBalances
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hydrodynamic Structure and Chapman–Enskog Expansion of the Wave Operator

This module formalizes Section 2.4 of Liu and Xu (`arXiv:2606.26915v1`, `wpd.tex`), establishing:
- Horizon decay weights $\mathcal{A}_0(\eta) = 1 - e^{-\eta}$,
  $\mathcal{A}_1(\eta) = 1 - (1 + \eta)e^{-\eta}$, and
  $\mathcal{A}_2(\eta) = 1 - (1 + \eta + \frac{1}{2}\eta^2)e^{-\eta}$ (`eq:A_coefficients`)
  together with their exact relaxation-kernel moment integrals.
- The Chapman–Enskog expansion of `waveOperator` over a frozen-relaxation horizon with an explicit
  $\mathcal{O}(\tau_0^2 M_2)$ quadratic Taylor remainder bound (`eq:wave_expansion`), and the
  exact uniform-equilibrium wave-particle split on `waveOperator` and `particleOperator`.
- Exact velocity-moment derivations $\mathbf{F}_{\mathrm{E}} = \langle \boldsymbol{\xi}
  \boldsymbol{\psi}\mathcal{M}\rangle$ connecting `massFlux`, `momentumFlux`, and `energyFlux` of
  `globalMaxwellian` to `eulerMassFlux`, `eulerMomentumFlux`, and `eulerEnergyFlux`
  (`eq:wave_flux_decomposition`).
- Symmetry and 3D tracelessness of the Newtonian viscous stress tensor (`eq:ns_constitutive`),
  the Euler-level and Navier–Stokes-level wave flux decompositions (`eq:wave_flux_components`,
  `eq:euler_system`, `eq:ns_system`), and the continuum ($\varepsilon \to 0^+$) and rarefied
  ($\varepsilon \to \infty$) asymptotic scaling laws in the Knudsen parameter
  $\varepsilon = \tau_0 / \mathcal{T} = 1 / \eta$.
-/

public section

namespace Papers.arxiv_2606_26915

open MeasureTheory KineticTransport Filter Topology Set intervalIntegral

section HorizonWeightsAndChapmanEnskog

/-- Zeroth-order horizon decay weight $\mathcal{A}_0(\eta) = 1 - e^{-\eta}$
(`wpd.tex`, Eq. `(eq:A_coefficients)`). -/
noncomputable def horizonWeightA0 (η : ℝ) : ℝ :=
  1 - Real.exp (-η)

/-- First-order horizon decay weight $\mathcal{A}_1(\eta) = 1 - (1 + \eta)e^{-\eta}$
(`wpd.tex`, Eq. `(eq:A_coefficients)`). -/
noncomputable def horizonWeightA1 (η : ℝ) : ℝ :=
  1 - (1 + η) * Real.exp (-η)

/-- Second-order horizon remainder weight
$\mathcal{A}_2(\eta) = 1 - \bigl(1 + \eta + \frac{1}{2}\eta^2\bigr)e^{-\eta}$
governing the $\mathcal{O}(\tau_0^2 D_t^2\mathcal{G}_0)$ term in Eq. `(eq:wave_expansion)`. -/
noncomputable def horizonWeightA2 (η : ℝ) : ℝ :=
  1 - (1 + η + (1 / 2 : ℝ) * η ^ 2) * Real.exp (-η)

theorem horizonWeightA0_def (η : ℝ) : horizonWeightA0 η = 1 - Real.exp (-η) := by
  unfold horizonWeightA0; rfl

theorem horizonWeightA1_def (η : ℝ) : horizonWeightA1 η = 1 - (1 + η) * Real.exp (-η) := by
  unfold horizonWeightA1; rfl

theorem horizonWeightA2_def (η : ℝ) :
    horizonWeightA2 η = 1 - (1 + η + (1 / 2 : ℝ) * η ^ 2) * Real.exp (-η) := by
  unfold horizonWeightA2; rfl

@[simp]
theorem horizonWeightA0_zero : horizonWeightA0 0 = 0 := by
  simp [horizonWeightA0]

@[simp]
theorem horizonWeightA1_zero : horizonWeightA1 0 = 0 := by
  simp [horizonWeightA1]

@[simp]
theorem horizonWeightA2_zero : horizonWeightA2 0 = 0 := by
  simp [horizonWeightA2]

/-- Exact zeroth-moment integral of the local frozen exponential relaxation kernel
(`wpd.tex`, Sections 2.4 & 3.1):
$$\int_0^{\mathcal{T}} \frac{1}{\tau} e^{-\sigma/\tau}\,\mathrm{d}\sigma
= \mathcal{A}_0(\mathcal{T}/\tau).$$ -/
theorem integral_horizonWeightA0 {τ : ℝ} (_hτ : τ ≠ 0) (T : ℝ) :
    (∫ σ in (0 : ℝ)..T, (1 / τ) * Real.exp (-σ / τ)) = horizonWeightA0 (T / τ) := by
  have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-u / τ)) ((1 / τ) * Real.exp (-σ / τ)) σ := by
    intro σ _
    have hinner : HasDerivAt (fun u : ℝ ↦ -u / τ) (-1 / τ) σ := by
      simpa only [Pi.neg_def, id_eq] using ((hasDerivAt_id σ).neg.div_const τ)
    convert hinner.exp.neg using 1
    ring
  have hint : IntervalIntegrable (fun σ : ℝ ↦ (1 / τ) * Real.exp (-σ / τ)) volume 0 T := by
    have hcont : Continuous (fun σ : ℝ ↦ (1 / τ) * Real.exp (-σ / τ)) := by fun_prop
    exact hcont.intervalIntegrable 0 T
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [neg_zero, zero_div, Real.exp_zero, horizonWeightA0, neg_div]
  ring

/-- Exact first-moment integral of the local frozen exponential relaxation kernel
(`wpd.tex`, Sections 2.4 & 3.1):
$$\int_0^{\mathcal{T}} \frac{1}{\tau} e^{-\sigma/\tau}\sigma\,\mathrm{d}\sigma
= \tau \mathcal{A}_1(\mathcal{T}/\tau).$$ -/
theorem integral_horizonWeightA1 {τ : ℝ} (hτ : τ ≠ 0) (T : ℝ) :
    (∫ σ in (0 : ℝ)..T, (1 / τ) * Real.exp (-σ / τ) * σ) = τ * horizonWeightA1 (T / τ) := by
  have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ -(u + τ) * Real.exp (-u / τ))
        ((1 / τ) * Real.exp (-σ / τ) * σ) σ := by
    intro σ _
    have hlin : HasDerivAt (fun u : ℝ ↦ -(u + τ)) (-1) σ := by
      simpa only [Pi.neg_def, id_eq] using ((hasDerivAt_id σ).add_const τ).neg
    have hinner : HasDerivAt (fun u : ℝ ↦ -u / τ) (-1 / τ) σ := by
      simpa only [Pi.neg_def, id_eq] using ((hasDerivAt_id σ).neg.div_const τ)
    convert hlin.mul hinner.exp using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun σ : ℝ ↦ (1 / τ) * Real.exp (-σ / τ) * σ) volume 0 T := by
    have hcont : Continuous (fun σ : ℝ ↦ (1 / τ) * Real.exp (-σ / τ) * σ) := by fun_prop
    exact hcont.intervalIntegrable 0 T
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_add, neg_zero, zero_div, Real.exp_zero, horizonWeightA1]
  field_simp
  ring

/-- Exact second-moment integral of the local frozen exponential relaxation kernel:
$$\int_0^{\mathcal{T}} \frac{1}{\tau} e^{-\sigma/\tau} \frac{\sigma^2}{2}\,\mathrm{d}\sigma
= \tau^2 \mathcal{A}_2(\mathcal{T}/\tau).$$ -/
theorem integral_horizonWeightA2 {τ : ℝ} (hτ : τ ≠ 0) (T : ℝ) :
    (∫ σ in (0 : ℝ)..T, (1 / τ) * Real.exp (-σ / τ) * (σ ^ 2 / 2)) =
      τ ^ 2 * horizonWeightA2 (T / τ) := by
  have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ -(τ ^ 2 + τ * u + u ^ 2 / 2) * Real.exp (-u / τ))
        ((1 / τ) * Real.exp (-σ / τ) * (σ ^ 2 / 2)) σ := by
    intro σ _
    have hquad : HasDerivAt (fun u : ℝ ↦ -(τ ^ 2 + τ * u + u ^ 2 / 2)) (-(τ + σ)) σ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ τ ^ 2 + τ * u) τ σ := by
        simpa using ((hasDerivAt_id σ).const_mul τ).const_add (τ ^ 2)
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) σ σ := by
        convert (((hasDerivAt_id σ).mul (hasDerivAt_id σ)).div_const (2 : ℝ)) using 1
        · ext u; simp only [Pi.mul_apply, id_eq]; ring
        · simp only [id_eq]; ring
      simpa only [Pi.neg_def, Pi.add_def] using (h1.add h2).neg
    have hinner : HasDerivAt (fun u : ℝ ↦ -u / τ) (-1 / τ) σ := by
      simpa only [Pi.neg_def, id_eq] using ((hasDerivAt_id σ).neg.div_const τ)
    convert hquad.mul hinner.exp using 1
    field_simp
    ring
  have hint : IntervalIntegrable
      (fun σ : ℝ ↦ (1 / τ) * Real.exp (-σ / τ) * (σ ^ 2 / 2)) volume 0 T := by
    have hcont : Continuous (fun σ : ℝ ↦ (1 / τ) * Real.exp (-σ / τ) * (σ ^ 2 / 2)) := by
      fun_prop
    exact hcont.intervalIntegrable 0 T
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, neg_zero, Real.exp_zero, horizonWeightA2]
  field_simp
  ring

/-- Unit-interval bound $0 \le \mathcal{A}_2(\eta) \le 1$ for $\eta \ge 0$. -/
theorem horizonWeightA2_bounds {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ horizonWeightA2 η ∧ horizonWeightA2 η ≤ 1 := by
  have h1 : horizonWeightA2 η ≤ 1 := by
    rw [horizonWeightA2_def]
    have hnn : 0 ≤ (1 + η + (1 / 2 : ℝ) * η ^ 2) * Real.exp (-η) := by positivity
    linarith
  have h0 : 0 ≤ horizonWeightA2 η := by
    have hint := integral_horizonWeightA2 (τ := 1) one_ne_zero η
    simp only [one_mul, div_one, one_pow] at hint
    rw [← hint]
    refine intervalIntegral.integral_nonneg hη fun σ _ ↦ ?_
    exact mul_nonneg (Real.exp_nonneg _) (by positivity)
  exact ⟨h0, h1⟩

/-- First-order Chapman–Enskog integral of the linearized target
(`wpd.tex`, Eq. `(eq:wave_expansion)`):
$$\int_0^{\mathcal{T}} \frac{1}{\tau_0} e^{-\sigma/\tau_0}
  \left(\mathcal{G}_0 - \sigma D_t \mathcal{G}_0\right)\mathrm{d}\sigma
= \mathcal{A}_0(\mathcal{T}/\tau_0)\,\mathcal{G}_0
  - \mathcal{A}_1(\mathcal{T}/\tau_0)\,\tau_0 D_t \mathcal{G}_0.$$ -/
theorem frozen_wave_first_order_expansion {τ0 : ℝ} (hτ0 : τ0 ≠ 0) (T G0 DtG0 : ℝ) :
    (∫ σ in (0 : ℝ)..T, (1 / τ0) * Real.exp (-σ / τ0) * (G0 - σ * DtG0)) =
      horizonWeightA0 (T / τ0) * G0 - horizonWeightA1 (T / τ0) * τ0 * DtG0 := by
  have h1 : IntervalIntegrable (fun σ : ℝ ↦ ((1 / τ0) * Real.exp (-σ / τ0)) * G0) volume 0 T := by
    have hcont : Continuous (fun σ : ℝ ↦ ((1 / τ0) * Real.exp (-σ / τ0)) * G0) := by fun_prop
    exact hcont.intervalIntegrable 0 T
  have h2 : IntervalIntegrable
      (fun σ : ℝ ↦ ((1 / τ0) * Real.exp (-σ / τ0) * σ) * DtG0) volume 0 T := by
    have hcont : Continuous (fun σ : ℝ ↦ ((1 / τ0) * Real.exp (-σ / τ0) * σ) * DtG0) := by
      fun_prop
    exact hcont.intervalIntegrable 0 T
  have hsplit : (fun σ : ℝ ↦ (1 / τ0) * Real.exp (-σ / τ0) * (G0 - σ * DtG0)) =
      fun σ ↦ ((1 / τ0) * Real.exp (-σ / τ0)) * G0 -
        ((1 / τ0) * Real.exp (-σ / τ0) * σ) * DtG0 := by
    ext σ; ring
  rw [hsplit, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_horizonWeightA0 hτ0 T, integral_horizonWeightA1 hτ0 T]
  ring

private lemma cumulativeCollisionFreq_const {d : ℕ} (τ0 : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t σ : ℝ) :
    cumulativeCollisionFreq (fun _ _ ↦ τ0) x ξ t σ = σ / τ0 := by
  rw [cumulativeCollisionFreq_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    div_eq_mul_inv]

/-- Exact Chapman–Enskog expansion of `waveOperator` with quadratic Taylor remainder
(`wpd.tex`, Eq. `(eq:wave_expansion)`): for constant local relaxation time $\tau_0 > 0$,
horizon $\mathcal{T}(\boldsymbol{x}, \boldsymbol{\xi}, t) \ge 0$, and retarded target profile
$g(\sigma) = \mathcal{G}(\boldsymbol{x} - \sigma\boldsymbol{\xi}, \boldsymbol{\xi}, t - \sigma)$
with second characteristic derivative bounded by $|g''(\sigma)| \le M_2$ on $[0, \mathcal{T}]$,
$$\left|\mathcal{W}_{\mathcal{T}}(\boldsymbol{x}, \boldsymbol{\xi}, t)
  - \bigl(\mathcal{A}_0(\mathcal{T}/\tau_0)\,\mathcal{G}_0
    - \mathcal{A}_1(\mathcal{T}/\tau_0)\,\tau_0 D_t\mathcal{G}_0\bigr)\right|
\le M_2 \tau_0^2 \mathcal{A}_2(\mathcal{T}/\tau_0) \le M_2 \tau_0^2.$$ -/
theorem waveOperator_frozen_taylor_remainder {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t τ0 M2 : ℝ}
    {g' g'' : ℝ → ℝ}
    (hτ0 : 0 < τ0)
    (hT_nn : 0 ≤ T x ξ t)
    (hM2_nn : 0 ≤ M2)
    (hG_diff : DifferentiableAt ℝ (Function.uncurry fun y s ↦ G y ξ s) (x, t))
    (hg_deriv : ∀ u ∈ Icc (0 : ℝ) (T x ξ t),
      HasDerivAt (fun v : ℝ ↦ G (x - v • ξ) ξ (t - v)) (g' u) u)
    (hg'_deriv : ∀ u ∈ Icc (0 : ℝ) (T x ξ t), HasDerivAt g' (g'' u) u)
    (hg''_cont : ContinuousOn g'' (Icc 0 (T x ξ t)))
    (hg''_bound : ∀ u ∈ Icc (0 : ℝ) (T x ξ t), |g'' u| ≤ M2) :
    |waveOperator G (fun _ _ ↦ τ0) T x ξ t -
        (horizonWeightA0 (T x ξ t / τ0) * G x ξ t -
          horizonWeightA1 (T x ξ t / τ0) * τ0 *
            trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)| ≤
      M2 * τ0 ^ 2 * horizonWeightA2 (T x ξ t / τ0) ∧
    M2 * τ0 ^ 2 * horizonWeightA2 (T x ξ t / τ0) ≤ M2 * τ0 ^ 2 := by
  let T0 : ℝ := T x ξ t
  have hτ0_ne : τ0 ≠ 0 := ne_of_gt hτ0
  have hη_nn : 0 ≤ T0 / τ0 := div_nonneg hT_nn (le_of_lt hτ0)
  -- Identify g'(0) = -D_t G_0
  have hg'0 : g' 0 = -trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t := by
    have hpt : HasFDerivAt (Function.uncurry fun y s ↦ G y ξ s)
        (fderiv ℝ (Function.uncurry fun y s ↦ G y ξ s) (x, t)) (x - (0 : ℝ) • ξ, t - 0) := by
      simpa using hG_diff.hasFDerivAt
    obtain ⟨_, hret0⟩ := hasDerivAt_retarded_characteristic (h := fun y s ↦ G y ξ s) (ξ := ξ) hpt
    have hdt0 :=
      trajectoryDerivative_eq_fderiv (f := fun y s ↦ G y ξ s) (ξ := ξ) hG_diff.hasFDerivAt
    have hd0 := hg_deriv 0 ⟨le_rfl, hT_nn⟩
    rw [hdt0, ← hd0.unique hret0]
  -- Quadratic Taylor remainder bound on [0, T0]
  let R : ℝ → ℝ := fun σ ↦
    G (x - σ • ξ) ξ (t - σ) - (G x ξ t - σ * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)
  have hR_cont : ContinuousOn R (Icc 0 T0) := by
    have hg_cont : ContinuousOn (fun v : ℝ ↦ G (x - v • ξ) ξ (t - v)) (Icc 0 T0) :=
      fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
    exact hg_cont.sub (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
  have hR_bound : ∀ σ ∈ Icc (0 : ℝ) T0, |R σ| ≤ M2 * (σ ^ 2 / 2) := by
    intro σ hσ
    have hg'_lip : ∀ u ∈ Icc (0 : ℝ) σ, |g' u - g' 0| ≤ M2 * u := by
      intro u hu
      have hu_T0 : u ∈ Icc (0 : ℝ) T0 := ⟨hu.1, hu.2.trans hσ.2⟩
      have hsub_u : uIcc (0 : ℝ) u ⊆ Icc 0 T0 := by
        rw [uIcc_of_le hu.1]
        exact fun v hv ↦ ⟨hv.1, hv.2.trans hu_T0.2⟩
      have hint_g'' : IntervalIntegrable g'' volume 0 u :=
        (hg''_cont.mono (by rw [uIcc_of_le hu.1] at hsub_u; exact hsub_u)).intervalIntegrable_of_Icc
          hu.1
      have hftc1 := integral_eq_sub_of_hasDerivAt
        (fun v hv ↦ hg'_deriv v (hsub_u hv)) hint_g''
      rw [← hftc1, ← Real.norm_eq_abs]
      calc
        ‖∫ v in (0 : ℝ)..u, g'' v‖ ≤ M2 * |u - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_
          rw [Real.norm_eq_abs]
          exact hg''_bound v (hsub_u (uIoc_subset_uIcc hv))
        _ = M2 * u := by rw [sub_zero, abs_of_nonneg hu.1]
    have hsub_σ : uIcc (0 : ℝ) σ ⊆ Icc 0 σ := by rw [uIcc_of_le hσ.1]
    have hR_deriv : ∀ u ∈ uIcc (0 : ℝ) σ, HasDerivAt R (g' u - g' 0) u := by
      intro u hu
      have hu_T0 : u ∈ Icc (0 : ℝ) T0 := ⟨(hsub_σ hu).1, (hsub_σ hu).2.trans hσ.2⟩
      have hd1 := hg_deriv u hu_T0
      have hd2 : HasDerivAt
          (fun v : ℝ ↦ G x ξ t - v * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)
          (-trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t) u := by
        simpa using ((hasDerivAt_id u).mul_const
          (trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)).const_sub (G x ξ t)
      refine ((hd1.sub hd2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [hg'0]
    have hg'_cont : ContinuousOn (fun u ↦ g' u - g' 0) (Icc 0 σ) :=
      (show ContinuousOn g' (Icc 0 σ) from fun u hu ↦
        (hg'_deriv u ⟨hu.1, hu.2.trans hσ.2⟩).continuousAt.continuousWithinAt).sub
        continuousOn_const
    have hftc2 := integral_eq_sub_of_hasDerivAt hR_deriv
      (hg'_cont.intervalIntegrable_of_Icc hσ.1)
    have hR0 : R 0 = 0 := by simp [R]
    rw [hR0, sub_zero] at hftc2
    rw [← hftc2, ← Real.norm_eq_abs]
    have hnorm_le : ‖∫ u in (0 : ℝ)..σ, (g' u - g' 0)‖ ≤ ∫ u in (0 : ℝ)..σ, M2 * u := by
      have hint_abs : IntervalIntegrable (fun u ↦ ‖g' u - g' 0‖) volume 0 σ :=
        hg'_cont.norm.intervalIntegrable_of_Icc hσ.1
      have hint_lin : IntervalIntegrable (fun u ↦ M2 * u) volume 0 σ :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 σ
      exact (intervalIntegral.norm_integral_le_integral_norm hσ.1).trans
        (intervalIntegral.integral_mono_on hσ.1 hint_abs hint_lin fun u hu ↦ by
          rw [Real.norm_eq_abs]
          exact hg'_lip u hu)
    have hint_lin_val : (∫ u in (0 : ℝ)..σ, M2 * u) = M2 * (σ ^ 2 / 2) := by
      have hd_quad : ∀ u ∈ uIcc (0 : ℝ) σ,
          HasDerivAt (fun v : ℝ ↦ M2 * (v ^ 2 / 2)) (M2 * u) u := by
        intro u _
        convert (((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const (2 : ℝ)).const_mul M2 using 1
        · ext v; simp only [Pi.mul_apply, id_eq]; ring
        · simp only [id_eq]; ring
      rw [integral_eq_sub_of_hasDerivAt hd_quad
        ((continuous_const.mul continuous_id).intervalIntegrable 0 σ)]
      ring
    linarith
  -- Bound the wave-operator integral error
  have hW_eq : waveOperator G (fun _ _ ↦ τ0) T x ξ t -
      (horizonWeightA0 (T0 / τ0) * G x ξ t -
        horizonWeightA1 (T0 / τ0) * τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t) =
      ∫ σ in (0 : ℝ)..T0, (1 / τ0) * Real.exp (-σ / τ0) * R σ := by
    rw [← frozen_wave_first_order_expansion hτ0_ne T0 (G x ξ t)
      (trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)]
    rw [waveOperator_def]
    simp_rw [relaxationKernel_def]
    have hK_int : IntervalIntegrable
        (fun σ : ℝ ↦ (G (x - σ • ξ) ξ (t - σ) / τ0) *
          Real.exp (-cumulativeCollisionFreq (fun _ _ ↦ τ0) x ξ t σ)) volume 0 T0 := by
      have hg_cont : ContinuousOn (fun σ : ℝ ↦ G (x - σ • ξ) ξ (t - σ)) (Icc 0 T0) :=
        fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
      have hexp_cont : ContinuousOn
          (fun σ : ℝ ↦ Real.exp (-cumulativeCollisionFreq (fun _ _ ↦ τ0) x ξ t σ)) (Icc 0 T0) := by
        simp_rw [cumulativeCollisionFreq_const]
        exact (Real.continuous_exp.comp (continuous_id.div_const τ0).neg).continuousOn
      exact ((hg_cont.div_const τ0).mul hexp_cont).intervalIntegrable_of_Icc hT_nn
    have hlin_int : IntervalIntegrable
        (fun σ : ℝ ↦ (1 / τ0) * Real.exp (-σ / τ0) *
          (G x ξ t - σ * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)) volume 0 T0 := by
      have hc : Continuous (fun σ : ℝ ↦ (1 / τ0) * Real.exp (-σ / τ0) *
          (G x ξ t - σ * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)) := by fun_prop
      exact hc.intervalIntegrable 0 T0
    rw [← intervalIntegral.integral_sub hK_int hlin_int]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    dsimp only [R]
    rw [cumulativeCollisionFreq_const, neg_div]
    ring
  refine ⟨?_, ?_⟩
  · rw [hW_eq, ← Real.norm_eq_abs]
    have hR_ker_cont : ContinuousOn
        (fun σ : ℝ ↦ ‖(1 / τ0) * Real.exp (-σ / τ0) * R σ‖) (Icc 0 T0) := by
      have hexp_c : ContinuousOn (fun σ : ℝ ↦ (1 / τ0) * Real.exp (-σ / τ0)) (Icc 0 T0) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_id.neg.div_const τ0))).continuousOn
      exact (hexp_c.mul hR_cont).norm
    have hquad_int : IntervalIntegrable
        (fun σ : ℝ ↦ M2 * ((1 / τ0) * Real.exp (-σ / τ0) * (σ ^ 2 / 2))) volume 0 T0 := by
      have hc : Continuous
          (fun σ : ℝ ↦ M2 * ((1 / τ0) * Real.exp (-σ / τ0) * (σ ^ 2 / 2))) := by fun_prop
      exact hc.intervalIntegrable 0 T0
    calc
      ‖∫ σ in (0 : ℝ)..T0, (1 / τ0) * Real.exp (-σ / τ0) * R σ‖ ≤
          ∫ σ in (0 : ℝ)..T0, ‖(1 / τ0) * Real.exp (-σ / τ0) * R σ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT_nn
      _ ≤ ∫ σ in (0 : ℝ)..T0, M2 * ((1 / τ0) * Real.exp (-σ / τ0) * (σ ^ 2 / 2)) := by
        refine intervalIntegral.integral_mono_on hT_nn
          (hR_ker_cont.intervalIntegrable_of_Icc hT_nn) hquad_int fun σ hσ ↦ ?_
        have hker_nn : 0 ≤ (1 / τ0) * Real.exp (-σ / τ0) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
        calc
          (1 / τ0) * Real.exp (-σ / τ0) * |R σ| ≤
              (1 / τ0) * Real.exp (-σ / τ0) * (M2 * (σ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (hR_bound σ hσ) hker_nn
          _ = M2 * ((1 / τ0) * Real.exp (-σ / τ0) * (σ ^ 2 / 2)) := by ring
      _ = M2 * τ0 ^ 2 * horizonWeightA2 (T0 / τ0) := by
        rw [intervalIntegral.integral_const_mul, integral_horizonWeightA2 hτ0_ne T0, mul_assoc]
  · obtain ⟨_, hA2_le⟩ := horizonWeightA2_bounds hη_nn
    calc
      M2 * τ0 ^ 2 * horizonWeightA2 (T0 / τ0) ≤ M2 * τ0 ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hA2_le (by positivity)
      _ = M2 * τ0 ^ 2 := mul_one _

/-- Uniform-equilibrium wave operator identity (`wpd.tex`, Section 2.4): for a spatially and
temporally uniform equilibrium $f = \mathcal{G} = \mathcal{M}(\boldsymbol{\xi})$ and constant
relaxation time $\tau_0 \ne 0$,
$\mathcal{W}_{\mathcal{T}}(\boldsymbol{x}, \boldsymbol{\xi}, t)
= \mathcal{A}_0(\mathcal{T}/\tau_0)\,\mathcal{M}(\boldsymbol{\xi})$. -/
theorem uniform_equilibrium_wave_integral {d : ℕ}
    (M : EuclideanSpace ℝ (Fin d) → ℝ) {τ0 : ℝ} (hτ0 : τ0 ≠ 0)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    waveOperator (fun _ v _ ↦ M v) (fun _ _ ↦ τ0) T x ξ t =
      horizonWeightA0 (T x ξ t / τ0) * M ξ := by
  rw [waveOperator_def]
  simp_rw [relaxationKernel_def]
  have hrew : (fun σ : ℝ ↦ (M ξ / τ0) *
      Real.exp (-cumulativeCollisionFreq (fun _ _ ↦ τ0) x ξ t σ)) =
      fun σ ↦ M ξ * ((1 / τ0) * Real.exp (-σ / τ0)) := by
    ext σ
    rw [cumulativeCollisionFreq_const, neg_div]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_horizonWeightA0 hτ0 (T x ξ t), mul_comm]

/-- Velocity-moment Chapman–Enskog flux expansion of `waveOperator` with quadratic Taylor remainder
(`wpd.tex`, Eq. `(eq:wave_flux_decomposition)`): for constant local relaxation time $\tau_0 > 0$,
velocity-independent horizon $\mathcal{T}(\boldsymbol{x}, t) \ge 0$, and second characteristic
derivative bounded pointwise in velocity by $|g''(\boldsymbol{\xi}, u)| \le M_2(\boldsymbol{\xi})$,
$$\left|\langle \xi_l \psi \mathcal{W}_{\mathcal{T}} \rangle
  - \bigl(\mathcal{A}_0(\mathcal{T}/\tau_0)\langle \xi_l \psi \mathcal{G}_0 \rangle
    + \mathcal{A}_1(\mathcal{T}/\tau_0)
      \langle \xi_l \psi (-\tau_0 D_t \mathcal{G}_0) \rangle\bigr)\right|
\le \tau_0^2 \mathcal{A}_2(\mathcal{T}/\tau_0)
  \langle |\xi_l \psi| M_2 \rangle.$$ -/
theorem waveOperator_flux_decomposition_remainder {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψ M2 : EuclideanSpace ℝ (Fin d) → ℝ}
    {g' g'' : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t τ0 : ℝ} (l : Fin d)
    (hτ0 : 0 < τ0)
    (hT_nn : 0 ≤ T x t)
    (hM2_nn : ∀ ξ, 0 ≤ M2 ξ)
    (hG_diff : ∀ ξ, DifferentiableAt ℝ (Function.uncurry fun y s ↦ G y ξ s) (x, t))
    (hg_deriv : ∀ ξ, ∀ u ∈ Icc (0 : ℝ) (T x t),
      HasDerivAt (fun v : ℝ ↦ G (x - v • ξ) ξ (t - v)) (g' ξ u) u)
    (hg'_deriv : ∀ ξ, ∀ u ∈ Icc (0 : ℝ) (T x t), HasDerivAt (g' ξ) (g'' ξ u) u)
    (hg''_cont : ∀ ξ, ContinuousOn (g'' ξ) (Icc 0 (T x t)))
    (hg''_bound : ∀ ξ, ∀ u ∈ Icc (0 : ℝ) (T x t), |g'' ξ u| ≤ M2 ξ)
    (hW_int : Integrable (fun ξ ↦
      ξ.ofLp l * ψ ξ * waveOperator G (fun _ _ ↦ τ0) (fun y _ s ↦ T y s) x ξ t) volume)
    (hG0_int : Integrable (fun ξ ↦ ξ.ofLp l * ψ ξ * G x ξ t) volume)
    (hG1_int : Integrable (fun ξ ↦
      ξ.ofLp l * ψ ξ * (-τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)) volume)
    (hM2_int : Integrable (fun ξ ↦ |ξ.ofLp l * ψ ξ| * M2 ξ) volume) :
    |velocityMoment (fun ξ ↦
        ξ.ofLp l * ψ ξ * waveOperator G (fun _ _ ↦ τ0) (fun y _ s ↦ T y s) x ξ t) -
      (horizonWeightA0 (T x t / τ0) *
          velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * G x ξ t) +
        horizonWeightA1 (T x t / τ0) *
          velocityMoment (fun ξ ↦
            ξ.ofLp l * ψ ξ * (-τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)))| ≤
      τ0 ^ 2 * horizonWeightA2 (T x t / τ0) *
        velocityMoment (fun ξ ↦ |ξ.ofLp l * ψ ξ| * M2 ξ) := by
  let η : ℝ := T x t / τ0
  let remIntegrand : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    (ξ.ofLp l * ψ ξ) *
      (waveOperator G (fun _ _ ↦ τ0) (fun y _ s ↦ T y s) x ξ t -
        (horizonWeightA0 η * G x ξ t -
          horizonWeightA1 η * τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t))
  have hcomb_int : Integrable remIntegrand volume := by
    have hsum_int := hW_int.sub ((hG0_int.const_mul (horizonWeightA0 η)).add
      (hG1_int.const_mul (horizonWeightA1 η)))
    refine hsum_int.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [remIntegrand, η, Pi.sub_apply, Pi.add_apply]
    ring
  have hdiff_eq :
      velocityMoment (fun ξ ↦
          ξ.ofLp l * ψ ξ * waveOperator G (fun _ _ ↦ τ0) (fun y _ s ↦ T y s) x ξ t) -
        (horizonWeightA0 η * velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * G x ξ t) +
          horizonWeightA1 η * velocityMoment (fun ξ ↦
            ξ.ofLp l * ψ ξ * (-τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t))) =
      ∫ ξ, remIntegrand ξ := by
    have hpt : remIntegrand = fun ξ ↦
        (ξ.ofLp l * ψ ξ * waveOperator G (fun _ _ ↦ τ0) (fun y _ s ↦ T y s) x ξ t) -
          (horizonWeightA0 η * (ξ.ofLp l * ψ ξ * G x ξ t) +
            horizonWeightA1 η *
              (ξ.ofLp l * ψ ξ * (-τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t))) := by
      ext ξ
      dsimp only [remIntegrand, η]
      ring
    have hsum_int : Integrable (fun ξ ↦
        horizonWeightA0 η * (ξ.ofLp l * ψ ξ * G x ξ t) +
          horizonWeightA1 η *
            (ξ.ofLp l * ψ ξ * (-τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t))) volume :=
      (hG0_int.const_mul (horizonWeightA0 η)).add (hG1_int.const_mul (horizonWeightA1 η))
    rw [hpt, MeasureTheory.integral_sub hW_int hsum_int,
      MeasureTheory.integral_add (hG0_int.const_mul (horizonWeightA0 η))
        (hG1_int.const_mul (horizonWeightA1 η)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      velocityMoment_def, velocityMoment_def, velocityMoment_def]
  change |velocityMoment (fun ξ ↦
        ξ.ofLp l * ψ ξ * waveOperator G (fun _ _ ↦ τ0) (fun y _ s ↦ T y s) x ξ t) -
      (horizonWeightA0 η * velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * G x ξ t) +
        horizonWeightA1 η * velocityMoment (fun ξ ↦
          ξ.ofLp l * ψ ξ * (-τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)))| ≤
    (τ0 ^ 2 * horizonWeightA2 η) * velocityMoment (fun ξ ↦ |ξ.ofLp l * ψ ξ| * M2 ξ)
  rw [hdiff_eq, ← Real.norm_eq_abs, velocityMoment_def,
    ← MeasureTheory.integral_const_mul (τ0 ^ 2 * horizonWeightA2 η)]
  refine (norm_integral_le_integral_norm remIntegrand).trans ?_
  refine integral_mono hcomb_int.norm (hM2_int.const_mul (τ0 ^ 2 * horizonWeightA2 η)) fun ξ ↦ ?_
  dsimp only [remIntegrand]
  rw [Real.norm_eq_abs, abs_mul]
  have hpt := (waveOperator_frozen_taylor_remainder (T := fun y _ s ↦ T y s)
    hτ0 hT_nn (hM2_nn ξ) (hG_diff ξ) (hg_deriv ξ) (hg'_deriv ξ) (hg''_cont ξ) (hg''_bound ξ)).1
  calc
    |ξ.ofLp l * ψ ξ| *
        |waveOperator G (fun _ _ ↦ τ0) (fun y _ s ↦ T y s) x ξ t -
          (horizonWeightA0 η * G x ξ t -
            horizonWeightA1 η * τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)| ≤
      |ξ.ofLp l * ψ ξ| * (M2 ξ * τ0 ^ 2 * horizonWeightA2 η) :=
      mul_le_mul_of_nonneg_left hpt (abs_nonneg _)
    _ = (τ0 ^ 2 * horizonWeightA2 η) * (|ξ.ofLp l * ψ ξ| * M2 ξ) := by ring

/-- Vanishing of the first-order Chapman–Enskog mass-flux correction (`wpd.tex`, Section 2.4,
line 512): when the first-order target derivative satisfies momentum compatibility
$\langle \xi_l D_t \mathcal{G}_0 \rangle = 0$, the $\mathcal{O}(\tau_0)$ mass-flux correction
$\langle \xi_l \psi_0 (-\tau_0 D_t \mathcal{G}_0) \rangle$ vanishes identically. -/
theorem firstOrderMassFluxCorrection_eq_zero {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (τ0 : ℝ) (l : Fin d)
    (hmom : velocityMoment
      (fun ξ ↦ ξ.ofLp l * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t) = 0) :
    velocityMoment (fun ξ ↦
      ξ.ofLp l * collisionInvariantMass ξ *
        (-τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)) = 0 := by
  rw [velocityMoment_def] at hmom ⊢
  have hrew : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ξ.ofLp l * collisionInvariantMass ξ *
        (-τ0 * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t)) =
      fun ξ ↦ (-τ0) * (ξ.ofLp l * trajectoryDerivative (fun y s ↦ G y ξ s) x ξ t) := by
    ext ξ
    rw [collisionInvariantMass_def]
    ring
  rw [hrew, MeasureTheory.integral_const_mul, hmom, mul_zero]

/-- Uniform-equilibrium particle operator identity (`wpd.tex`, Section 2.4): for a uniform
equilibrium state $f = \mathcal{M}(\boldsymbol{\xi})$ and positive relaxation time $\tau_0 > 0$,
$\mathcal{P}_{\mathcal{T}}(\boldsymbol{x}, \boldsymbol{\xi}, t)
= \bigl(1 - \mathcal{A}_0(\mathcal{T}/\tau_0)\bigr)\,\mathcal{M}(\boldsymbol{\xi})$. -/
theorem uniform_equilibrium_particle_fraction {d : ℕ}
    (M : EuclideanSpace ℝ (Fin d) → ℝ) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    particleOperator (fun _ v _ ↦ M v) (fun _ _ ↦ τ0) T x ξ t =
      (1 - horizonWeightA0 (T x ξ t / τ0)) * M ξ := by
  have hsplit := eq_waveOperator_add_particleOperator
    (f := fun _ v _ ↦ M v) (G := fun _ v _ ↦ M v) (τ := fun _ _ ↦ τ0)
    T (x := x) (ξ := ξ) (t := t) continuous_const continuous_const (fun _ _ ↦ hτ0)
    (fun σ _ ↦ by simpa [sub_self, zero_div] using hasDerivAt_const σ (M ξ))
  rw [uniform_equilibrium_wave_integral M (ne_of_gt hτ0) T x ξ t] at hsplit
  linarith

end HorizonWeightsAndChapmanEnskog

section EulerAndNavierStokesFluxes

/-- Euler inviscid mass flux component $F_{\mathrm{E},l}^\rho = \rho u_l$. -/
def eulerMassFlux {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (l : Fin d) : ℝ :=
  ρ * u.ofLp l

/-- Euler inviscid momentum flux component
$F_{\mathrm{E},ml}^{\rho u} = \rho u_m u_l + p \delta_{ml}$. -/
def eulerMomentumFlux {d : ℕ} (ρ p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (m l : Fin d) : ℝ :=
  ρ * u.ofLp m * u.ofLp l + (if m = l then p else 0)

/-- Euler inviscid energy flux component $F_{\mathrm{E},l}^{\rho E} = (\rho E + p) u_l$. -/
def eulerEnergyFlux {d : ℕ} (ρE p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (l : Fin d) : ℝ :=
  (ρE + p) * u.ofLp l

/-- Velocity-moment derivation of the Euler mass flux
(`wpd.tex`, Eq. `(eq:wave_flux_decomposition)`):
$\langle \xi_l \mathcal{M}_{\rho, \boldsymbol{u}, RT} \rangle = \rho u_l$. -/
theorem massFlux_globalMaxwellian_eq_eulerMassFlux {d : ℕ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {RT : ℝ} (hRT : 0 < RT) (l : Fin d) :
    massFlux (globalMaxwellian ρ u RT) l = eulerMassFlux ρ u l := by
  rw [massFlux_def]
  unfold eulerMassFlux
  exact integral_coord_mul_globalMaxwellian ρ u hRT l

/-- Velocity-moment derivation of the Euler momentum flux
(`wpd.tex`, Eq. `(eq:wave_flux_decomposition)`):
$\langle \xi_m \xi_l \mathcal{M}_{\rho, \boldsymbol{u}, RT} \rangle
= \rho u_m u_l + (\rho R T)\delta_{ml}$. -/
theorem momentumFlux_globalMaxwellian_eq_eulerMomentumFlux {d : ℕ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {RT : ℝ} (hRT : 0 < RT) (m l : Fin d) :
    momentumFlux (globalMaxwellian ρ u RT) m l = eulerMomentumFlux ρ (ρ * RT) u m l := by
  rw [momentumFlux_def]
  unfold eulerMomentumFlux
  exact integral_coord_mul_coord_mul_globalMaxwellian ρ u hRT m l

/-- Velocity-moment derivation of the Euler energy flux
(`wpd.tex`, Eq. `(eq:wave_flux_decomposition)`):
$\langle \frac{1}{2}\lVert\boldsymbol{\xi}\rVert^2 \xi_l
\mathcal{M}_{\rho, \boldsymbol{u}, RT} \rangle = (\rho E + p) u_l$
with $\rho E = \langle \frac{1}{2}\lVert\boldsymbol{\xi}\rVert^2
\mathcal{M}_{\rho, \boldsymbol{u}, RT} \rangle$ and $p = \rho R T$. -/
theorem energyFlux_globalMaxwellian_eq_eulerEnergyFlux {d : ℕ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {RT : ℝ} (hRT : 0 < RT) (l : Fin d) :
    energyFlux (globalMaxwellian ρ u RT) l =
      eulerEnergyFlux (totalEnergyDensity (globalMaxwellian ρ u RT)) (ρ * RT) u l := by
  rw [energyFlux_def]
  unfold eulerEnergyFlux
  rw [integral_kineticEnergy_flux_globalMaxwellian ρ u hRT l,
    totalEnergyDensity_globalMaxwellian ρ u hRT]
  ring

/-- Monatomic dynamic viscosity $\mu = p \tau_0$ (`wpd.tex`, Eq. `(eq:ns_constitutive)`). -/
def nsViscosity (p τ0 : ℝ) : ℝ :=
  p * τ0

theorem nsViscosity_def (p τ0 : ℝ) : nsViscosity p τ0 = p * τ0 := by
  unfold nsViscosity; rfl

/-- Monatomic thermal conductivity $\kappa = \frac{5 R p \tau_0}{2 \Pr}$
(`wpd.tex`, Eq. `(eq:ns_constitutive)`). -/
noncomputable def nsConductivity (R p τ0 Pr : ℝ) : ℝ :=
  5 * R * p * τ0 / (2 * Pr)

/-- Newtonian viscous stress tensor component
$\sigma_{\mathrm{NS},ml} = \mu \bigl(\partial_l u_m + \partial_m u_l
- \frac{2}{3}(\nabla\cdot\boldsymbol{u})\delta_{ml}\bigr)$
(`wpd.tex`, Eq. `(eq:ns_constitutive)`). -/
noncomputable def nsViscousStress {d : ℕ} (μ : ℝ) (gradU : Fin d → Fin d → ℝ)
    (m l : Fin d) : ℝ :=
  μ * (gradU l m + gradU m l -
    (if m = l then (2 / 3 : ℝ) * ∑ k : Fin d, gradU k k else 0))

/-- Symmetry of the Newtonian viscous stress tensor $\sigma_{\mathrm{NS},ml} =
\sigma_{\mathrm{NS},lm}$ (`wpd.tex`, Eq. `(eq:ns_constitutive)`). -/
theorem nsViscousStress_symm {d : ℕ} (μ : ℝ) (gradU : Fin d → Fin d → ℝ) (m l : Fin d) :
    nsViscousStress μ gradU m l = nsViscousStress μ gradU l m := by
  unfold nsViscousStress
  rcases eq_or_ne m l with rfl | hne
  · rfl
  · simp only [hne, hne.symm, ↓reduceIte]
    ring

/-- Zero mechanical bulk-viscosity trace in three dimensions:
$\sum_{m=1}^3 \sigma_{\mathrm{NS},mm} = 0$ (`wpd.tex`, Eq. `(eq:ns_constitutive)`). -/
theorem nsViscousStress_trace_three_eq_zero (μ : ℝ) (gradU : Fin 3 → Fin 3 → ℝ) :
    ∑ m : Fin 3, nsViscousStress μ gradU m m = 0 := by
  unfold nsViscousStress
  simp only [↓reduceIte, Fin.sum_univ_three]
  ring

/-- Fourier heat flux component $q_{\mathrm{NS},l} = -\kappa \partial_l T$
(`wpd.tex`, Eq. `(eq:ns_constitutive)`). -/
def nsHeatFlux {d : ℕ} (κ : ℝ) (gradT : Fin d → ℝ) (l : Fin d) : ℝ :=
  -(κ * gradT l)

/-- Truncated Navier–Stokes-level wave mass flux (`eq:wave_flux_components`). -/
noncomputable def waveTruncatedNSMassFlux {d : ℕ} (η ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (l : Fin d) : ℝ :=
  horizonWeightA0 η * eulerMassFlux ρ u l

/-- Truncated Navier–Stokes-level wave momentum flux (`eq:wave_flux_components`,
`eq:ns_system`). -/
noncomputable def waveTruncatedNSMomentumFlux {d : ℕ} (η ρ p μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradU : Fin d → Fin d → ℝ) (m l : Fin d) : ℝ :=
  horizonWeightA0 η * eulerMomentumFlux ρ p u m l -
    horizonWeightA1 η * nsViscousStress μ gradU m l

/-- Truncated Navier–Stokes-level wave energy flux (`eq:wave_flux_components`,
`eq:ns_system`). -/
noncomputable def waveTruncatedNSEnergyFlux {d : ℕ} (η ρE p μ κ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradU : Fin d → Fin d → ℝ) (gradT : Fin d → ℝ)
    (l : Fin d) : ℝ :=
  horizonWeightA0 η * eulerEnergyFlux ρE p u l -
    horizonWeightA1 η *
      ((∑ m : Fin d, nsViscousStress μ gradU m l * u.ofLp m) - nsHeatFlux κ gradT l)

/-- Exact connection between the velocity moments of the $\mathcal{A}_0$-weighted Maxwellian
equilibrium and the Navier–Stokes-level wave flux components (`wpd.tex`,
Eqs. `(eq:wave_flux_components)`, `(eq:euler_system)`, and `(eq:ns_system)`):
the inviscid part equals $\langle \boldsymbol{\xi}\boldsymbol{\psi}(\mathcal{A}_0\mathcal{M})
\rangle$, and subtracting the $\mathcal{A}_1$-weighted Newtonian viscous stress and Fourier heat
conduction yields `waveTruncatedNSMassFlux`, `waveTruncatedNSMomentumFlux`, and
`waveTruncatedNSEnergyFlux`. -/
theorem waveTruncatedNS_total_flux_split {d : ℕ} (η ρ μ κ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {RT : ℝ} (hRT : 0 < RT)
    (gradU : Fin d → Fin d → ℝ) (gradT : Fin d → ℝ) (m l : Fin d) :
    (massFlux (fun ξ ↦ horizonWeightA0 η * globalMaxwellian ρ u RT ξ) l =
      waveTruncatedNSMassFlux η ρ u l) ∧
    (momentumFlux (fun ξ ↦ horizonWeightA0 η * globalMaxwellian ρ u RT ξ) m l -
        horizonWeightA1 η * nsViscousStress μ gradU m l =
      waveTruncatedNSMomentumFlux η ρ (ρ * RT) μ u gradU m l) ∧
    (energyFlux (fun ξ ↦ horizonWeightA0 η * globalMaxwellian ρ u RT ξ) l -
        horizonWeightA1 η *
          ((∑ k : Fin d, nsViscousStress μ gradU k l * u.ofLp k) - nsHeatFlux κ gradT l) =
      waveTruncatedNSEnergyFlux η (totalEnergyDensity (globalMaxwellian ρ u RT)) (ρ * RT) μ κ u
        gradU gradT l) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold waveTruncatedNSMassFlux
    rw [massFlux_const_mul, massFlux_globalMaxwellian_eq_eulerMassFlux ρ u hRT l]
  · unfold waveTruncatedNSMomentumFlux
    rw [momentumFlux_const_mul, momentumFlux_globalMaxwellian_eq_eulerMomentumFlux ρ u hRT m l]
  · unfold waveTruncatedNSEnergyFlux
    rw [energyFlux_const_mul, energyFlux_globalMaxwellian_eq_eulerEnergyFlux ρ u hRT l]

/-- Inviscid Euler reduction of the truncated Navier–Stokes wave fluxes (`wpd.tex`,
Eq. `(eq:euler_system)`): when dynamic viscosity $\mu = 0$ and thermal conductivity $\kappa = 0$,
the truncated wave mass, momentum, and energy fluxes reduce to $\mathcal{A}_0(\eta)$ times the
compressible Euler fluxes. -/
theorem waveTruncatedNSFlux_euler_reduction {d : ℕ} (η ρ ρE p : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradU : Fin d → Fin d → ℝ) (gradT : Fin d → ℝ)
    (m l : Fin d) :
    waveTruncatedNSMassFlux η ρ u l = horizonWeightA0 η * eulerMassFlux ρ u l ∧
      waveTruncatedNSMomentumFlux η ρ p 0 u gradU m l =
        horizonWeightA0 η * eulerMomentumFlux ρ p u m l ∧
      waveTruncatedNSEnergyFlux η ρE p 0 0 u gradU gradT l =
        horizonWeightA0 η * eulerEnergyFlux ρE p u l := by
  unfold waveTruncatedNSMassFlux waveTruncatedNSMomentumFlux waveTruncatedNSEnergyFlux
    nsViscousStress nsHeatFlux
  refine ⟨rfl, ?_, ?_⟩
  · ring
  · simp only [zero_mul, Finset.sum_const_zero, neg_zero, sub_zero, mul_zero]

/-- Continuum limit ($\eta = \mathcal{T}/\tau_0 \to \infty$) of the truncated Navier–Stokes wave
fluxes (`wpd.tex`, Eq. `(eq:ns_system)`): as $\eta \to \infty$, `waveTruncatedNSMassFlux`,
`waveTruncatedNSMomentumFlux`, and `waveTruncatedNSEnergyFlux` converge to the full compressible
Navier–Stokes fluxes. -/
theorem tendsto_waveTruncatedNSFlux_continuum {d : ℕ} (ρ ρE p μ κ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradU : Fin d → Fin d → ℝ) (gradT : Fin d → ℝ)
    (m l : Fin d) :
    Tendsto (fun η : ℝ ↦ waveTruncatedNSMassFlux η ρ u l)
        atTop (nhds (eulerMassFlux ρ u l)) ∧
      Tendsto (fun η : ℝ ↦ waveTruncatedNSMomentumFlux η ρ p μ u gradU m l)
        atTop (nhds (eulerMomentumFlux ρ p u m l - nsViscousStress μ gradU m l)) ∧
      Tendsto (fun η : ℝ ↦ waveTruncatedNSEnergyFlux η ρE p μ κ u gradU gradT l)
        atTop (nhds (eulerEnergyFlux ρE p u l -
          ((∑ k : Fin d, nsViscousStress μ gradU k l * u.ofLp k) -
            nsHeatFlux κ gradT l))) := by
  have hA0_top : Tendsto horizonWeightA0 atTop (nhds 1) := by
    have h0 : Tendsto (fun η : ℝ ↦ Real.exp (-η)) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at hsub
    exact hsub.congr fun η ↦ (horizonWeightA0_def η).symm
  have hA1_top : Tendsto horizonWeightA1 atTop (nhds 1) := by
    have h0 : Tendsto (fun η : ℝ ↦ η ^ 0 * Real.exp (-η)) atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have h1 : Tendsto (fun η : ℝ ↦ η ^ 1 * Real.exp (-η)) atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hsum : Tendsto (fun η : ℝ ↦ (1 + η) * Real.exp (-η)) atTop (nhds 0) := by
      have hs := h0.add h1
      rw [add_zero] at hs
      exact hs.congr fun η ↦ by simp only [pow_zero, pow_one]; ring
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
    rw [sub_zero] at hsub
    exact hsub.congr fun η ↦ (horizonWeightA1_def η).symm
  refine ⟨?_, ?_, ?_⟩
  · unfold waveTruncatedNSMassFlux
    simpa [one_mul] using hA0_top.mul_const (eulerMassFlux ρ u l)
  · unfold waveTruncatedNSMomentumFlux
    simpa [one_mul] using
      (hA0_top.mul_const (eulerMomentumFlux ρ p u m l)).sub
        (hA1_top.mul_const (nsViscousStress μ gradU m l))
  · unfold waveTruncatedNSEnergyFlux
    simpa [one_mul] using
      (hA0_top.mul_const (eulerEnergyFlux ρE p u l)).sub
        (hA1_top.mul_const ((∑ k : Fin d, nsViscousStress μ gradU k l * u.ofLp k) -
          nsHeatFlux κ gradT l))

end EulerAndNavierStokesFluxes

section KnudsenParameterAsymptotics

/-- Continuum limit in the Knudsen parameter $\varepsilon = \tau_0 / \mathcal{T} = 1/\eta \to 0^+$
(`wpd.tex`, Section 2.4): $\lim_{\varepsilon \to 0^+} \mathcal{A}_0(1/\varepsilon) = 1$ and
$\lim_{\varepsilon \to 0^+} \mathcal{A}_1(1/\varepsilon) = 1$. -/
theorem tendsto_horizonWeights_inv_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ horizonWeightA0 (1 / ε)) (𝓝[>] 0) (nhds 1) ∧
      Tendsto (fun ε : ℝ ↦ horizonWeightA1 (1 / ε)) (𝓝[>] 0) (nhds 1) := by
  have hinv : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hA0_top : Tendsto horizonWeightA0 atTop (nhds 1) := by
    have h0 : Tendsto (fun η : ℝ ↦ Real.exp (-η)) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at hsub
    exact hsub.congr fun η ↦ (horizonWeightA0_def η).symm
  have hA1_top : Tendsto horizonWeightA1 atTop (nhds 1) := by
    have h0 : Tendsto (fun η : ℝ ↦ η ^ 0 * Real.exp (-η)) atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have h1 : Tendsto (fun η : ℝ ↦ η ^ 1 * Real.exp (-η)) atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hsum : Tendsto (fun η : ℝ ↦ (1 + η) * Real.exp (-η)) atTop (nhds 0) := by
      have hs := h0.add h1
      rw [add_zero] at hs
      exact hs.congr fun η ↦ by simp only [pow_zero, pow_one]; ring
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
    rw [sub_zero] at hsub
    exact hsub.congr fun η ↦ (horizonWeightA1_def η).symm
  exact ⟨hA0_top.comp hinv, hA1_top.comp hinv⟩

/-- Rarefied-limit asymptotic scaling in $\varepsilon = \tau_0 / \mathcal{T} = 1/\eta \to \infty$
(`wpd.tex`, Section 2.4): $\mathcal{A}_0(1/\varepsilon) \sim 1/\varepsilon$ and
$\mathcal{A}_1(1/\varepsilon) \sim 1/(2\varepsilon^2)$, i.e.,
$\lim_{\varepsilon \to \infty} \varepsilon\,\mathcal{A}_0(1/\varepsilon) = 1$ and
$\lim_{\varepsilon \to \infty} \varepsilon^2\,\mathcal{A}_1(1/\varepsilon) = \frac{1}{2}$. -/
theorem tendsto_horizonWeights_inv_rarefied_atTop :
    Tendsto (fun ε : ℝ ↦ ε * horizonWeightA0 (1 / ε)) atTop (nhds 1) ∧
      Tendsto (fun ε : ℝ ↦ ε ^ 2 * horizonWeightA1 (1 / ε)) atTop (nhds (1 / 2)) := by
  have hexp_lip : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → |Real.exp (-t) - 1| ≤ 2 * t := by
    intro t ht0 ht_half
    rw [abs_le]
    have hlow : -t ≤ Real.exp (-t) - 1 := by linarith [Real.add_one_le_exp (-t)]
    have hpos1 : 0 < 1 + t := by linarith
    have hexp_inv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos1 (by linarith [Real.add_one_le_exp t])
    refine ⟨by linarith, ?_⟩
    have hdiv_eq : (1 + t)⁻¹ - 1 = -t / (1 + t) := by field_simp; ring
    have hup : -t / (1 + t) ≤ 2 * t := by
      rw [div_le_iff₀ hpos1]
      nlinarith
    linarith
  have h_inv_zero : Tendsto (fun ε : ℝ ↦ 2 / ε) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      h_inv_zero.eventually (Metric.ball_mem_nhds 0 hδ)] with ε hε2 hε_small
    have hε_pos : 0 < ε := by linarith
    let u : ℝ := 1 / ε
    have hu_pos : 0 < u := div_pos one_pos hε_pos
    have hu_half : u ≤ 1 / 2 := by
      dsimp only [u]
      rw [div_le_div_iff₀ hε_pos two_pos]
      linarith
    -- |A0(u) - u| ≤ 2 * u^2 via FTC
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun v : ℝ ↦ Real.exp (-v) + v - 1) (-(Real.exp (-t) - 1)) t := by
      intro t _
      have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert (hexp.add (hasDerivAt_id t)).sub_const (1 : ℝ) using 1
      · ext v; simp only [Pi.add_apply, id_eq]
      · ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ -(Real.exp (-t) - 1)) volume 0 u :=
      (by fun_prop : Continuous fun t : ℝ ↦ -(Real.exp (-t) - 1)).intervalIntegrable 0 u
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [neg_zero, Real.exp_zero, add_zero, sub_self] at hftc
    have hA0_err : |horizonWeightA0 u - u| ≤ 2 * u ^ 2 := by
      have hrew : |horizonWeightA0 u - u| = ‖∫ t in (0 : ℝ)..u, -(Real.exp (-t) - 1)‖ := by
        rw [Real.norm_eq_abs, hftc, horizonWeightA0_def, ← abs_neg]
        congr 1; ring
      rw [hrew]
      calc
        ‖∫ t in (0 : ℝ)..u, -(Real.exp (-t) - 1)‖ ≤ (2 * u) * |u - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [Real.norm_eq_abs, abs_neg]
          have ht_mem : t ∈ Icc (0 : ℝ) u := by
            rw [← uIcc_of_le (le_of_lt hu_pos)]
            exact uIoc_subset_uIcc ht
          exact (hexp_lip t ht_mem.1 (ht_mem.2.trans hu_half)).trans
            (mul_le_mul_of_nonneg_left ht_mem.2 zero_le_two)
        _ = 2 * u ^ 2 := by rw [sub_zero, abs_of_pos hu_pos]; ring
    rw [Real.dist_eq]
    have hdiff : ε * horizonWeightA0 u - 1 = ε * (horizonWeightA0 u - u) := by
      dsimp only [u]; field_simp
    rw [hdiff, abs_mul, abs_of_pos hε_pos]
    have hbound : ε * |horizonWeightA0 u - u| ≤ 2 / ε := by
      calc
        ε * |horizonWeightA0 u - u| ≤ ε * (2 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hA0_err (le_of_lt hε_pos)
        _ = 2 / ε := by dsimp only [u]; field_simp
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos two_pos hε_pos)] at hε_small
    exact hbound.trans_lt hε_small
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      h_inv_zero.eventually (Metric.ball_mem_nhds 0 hδ)] with ε hε2 hε_small
    have hε_pos : 0 < ε := by linarith
    let u : ℝ := 1 / ε
    have hu_pos : 0 < u := div_pos one_pos hε_pos
    have hu_half : u ≤ 1 / 2 := by
      dsimp only [u]
      rw [div_le_div_iff₀ hε_pos two_pos]
      linarith
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun v : ℝ ↦ horizonWeightA1 v - (1 / 2 : ℝ) * v ^ 2)
          (t * (Real.exp (-t) - 1)) t := by
      intro t _
      have hA1 : HasDerivAt horizonWeightA1 (t * Real.exp (-t)) t := by
        have hlin : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        convert (hasDerivAt_const t (1 : ℝ)).sub (hlin.mul hexp) using 1
        · ext v; exact horizonWeightA1_def v
        · ring
      have hquad : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2) t t := by
        convert (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (1 / 2 : ℝ)) using 1
        · ext v; simp only [Pi.mul_apply, id_eq]; ring
        · simp only [id_eq]; ring
      convert hA1.sub hquad using 1
      ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ t * (Real.exp (-t) - 1)) volume 0 u :=
      (by fun_prop : Continuous fun t : ℝ ↦ t * (Real.exp (-t) - 1)).intervalIntegrable 0 u
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [horizonWeightA1_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_self, sub_zero] at hftc
    have hA1_err : |horizonWeightA1 u - (1 / 2 : ℝ) * u ^ 2| ≤ 2 * u ^ 3 := by
      rw [← hftc, ← Real.norm_eq_abs]
      calc
        ‖∫ t in (0 : ℝ)..u, t * (Real.exp (-t) - 1)‖ ≤ (2 * u ^ 2) * |u - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          have ht_mem : t ∈ Icc (0 : ℝ) u := by
            rw [← uIcc_of_le (le_of_lt hu_pos)]
            exact uIoc_subset_uIcc ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_mem.1]
          calc
            t * |Real.exp (-t) - 1| ≤ u * (2 * t) :=
              mul_le_mul ht_mem.2 (hexp_lip t ht_mem.1 (ht_mem.2.trans hu_half))
                (abs_nonneg _) (le_of_lt hu_pos)
            _ ≤ u * (2 * u) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_mem.2 zero_le_two)
                (le_of_lt hu_pos)
            _ = 2 * u ^ 2 := by ring
        _ = 2 * u ^ 3 := by rw [sub_zero, abs_of_pos hu_pos]; ring
    rw [Real.dist_eq]
    have hdiff : ε ^ 2 * horizonWeightA1 u - 1 / 2 =
        ε ^ 2 * (horizonWeightA1 u - (1 / 2 : ℝ) * u ^ 2) := by
      dsimp only [u]; field_simp
    rw [hdiff, abs_mul, abs_of_pos (sq_pos_of_pos hε_pos)]
    have hbound : ε ^ 2 * |horizonWeightA1 u - (1 / 2 : ℝ) * u ^ 2| ≤ 2 / ε := by
      calc
        ε ^ 2 * |horizonWeightA1 u - (1 / 2 : ℝ) * u ^ 2| ≤ ε ^ 2 * (2 * u ^ 3) :=
          mul_le_mul_of_nonneg_left hA1_err (by positivity)
        _ = 2 / ε := by dsimp only [u]; field_simp
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos two_pos hε_pos)] at hε_small
    exact hbound.trans_lt hε_small

end KnudsenParameterAsymptotics

end Papers.arxiv_2606_26915

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Kristian Jenssen, "Cumulative Euler
   flows", arXiv:2604.22073v1, https://arxiv.org/abs/2604.22073v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22073.RadialMotions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Radial Motions, Cumulative Behavior, and $\lambda \ne 0$ Setup

Formalization of Section 7 and the common setup of Section 9
(`\label{aff_lam_not_0}`, lines 1219–1308) of Helge Kristian Jenssen, *Cumulative Euler flows*
(`arXiv:2604.22073v1`).

We formalize the affine scale ODE, the pressure–density coupling, Observation 7.1, Definition 7.1,
total accumulation and pressure blowup along particle paths, the $\lambda \ne 0$ Eulerian fields
(`\label{rad_aff_density}`–`\label{rad_aff_pressure}`), sign compatibility,
the 1- and 3-characteristic ODE, the first integral, the threshold $a_0$
(`\label{a_constr}`–`\label{a_0}`), the turning
radius $\alpha_*$, and the exact quadratic family `alphaQuad` for
$n(\gamma - 1) = 2$.

## Source correspondence

Corresponds to `Cumulative_Euler_flows.tex` (`arXiv:2604.22073v1`),
Section 7 (lines 918–1026) and Section 9 setup (lines 1219–1308):
- `\label{alpha_eqn}`, Observation `\label{obs1}`,
  Definition `\label{def_accmln}`: `IsAffineScaleODE`, `IsAffinePressureDensity`,
  `IsAccumulatingMotion`, `IsRadialAccumulation`, `observation_obs1_velocity`,
  `observation_obs1_accel`, `affine_radial_accumulation_of_tendsto_zero`,
  `affine_pressure_blowup_of_tendsto_zero`.
- `\label{rad_aff_density}`–`\label{rad_aff_pressure}`,
  `\label{alpha_star}`: `affineNonzeroRho`, `affineNonzeroVel`, `affineNonzeroPressure`,
  `affineNonzero_sign_condition`, `affineNonzero_isRadialEulerFlow`,
  `affineNonzero_char_ode_iff`, `affineEnergy`, `affineEnergy_const_of_ode`, `aZero`,
  `a_ge_aZero_of_init`, `alphaStar`, `alphaStar_pos`, `alphaStar_rpow_beta`,
  `alphaStar_le_one_of_pos`, `alphaStar_ge_one_of_neg`, `alphaQuad`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_22073

open CompressibleEuler Filter Topology

/-! ### Section 7: Affine radial motions and cumulative behavior -/

section AffineOverview

/-- The affine scale ODE $\ddot{\alpha}(t) = \lambda\,\alpha(t)^{-n(\gamma - 1) - 1}$. -/
def IsAffineScaleODE (n : ℕ) (γ lam : ℝ) (α : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv α) t = lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1)

@[simp]
theorem isAffineScaleODE_iff (n : ℕ) (γ lam : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    IsAffineScaleODE n γ lam α t ↔
      deriv (deriv α) t = lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1) :=
  Iff.rfl

/-- Pressure–density coupling $\bar{p}'(s) = -\lambda s \bar{\rho}(s)$. -/
def IsAffinePressureDensity (lam : ℝ) (pBar ρBar : ℝ → ℝ) (s : ℝ) : Prop :=
  deriv pBar s = -lam * s * ρBar s

@[simp]
theorem isAffinePressureDensity_iff (lam : ℝ) (pBar ρBar : ℝ → ℝ) (s : ℝ) :
    IsAffinePressureDensity lam pBar ρBar s ↔ deriv pBar s = -lam * s * ρBar s :=
  Iff.rfl

/-- Definition 7.1: a multi-dimensional motion $\mathbf{X}(t, \mathbf{y})$
suffers *accumulation* at point $\mathbf{x}_0$ and time $t_c > 0$ if all fluid particles arrive at
$\mathbf{x}_0$ as $t \uparrow t_c$. -/
def IsAccumulatingMotion {n : ℕ}
    (X : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (tc : ℝ) : Prop :=
  0 < tc ∧ ∀ y, Tendsto (fun t ↦ X t y) (𝓝[<] tc) (𝓝 x₀)

@[simp]
theorem isAccumulatingMotion_iff {n : ℕ}
    (X : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (tc : ℝ) :
    IsAccumulatingMotion X x₀ tc ↔ 0 < tc ∧ ∀ y, Tendsto (fun t ↦ X t y) (𝓝[<] tc) (𝓝 x₀) :=
  Iff.rfl

/-- Radial accumulation at the origin $r = 0$ at time $t_c > 0$: all radial particles $s \ge 0$
converge to $0$ as $t \uparrow t_c$. -/
def IsRadialAccumulation (R : ℝ → ℝ → ℝ) (tc : ℝ) : Prop :=
  0 < tc ∧ ∀ s, 0 ≤ s → Tendsto (fun t ↦ R t s) (𝓝[<] tc) (𝓝 0)

@[simp]
theorem isRadialAccumulation_iff (R : ℝ → ℝ → ℝ) (tc : ℝ) :
    IsRadialAccumulation R tc ↔ 0 < tc ∧ ∀ s, 0 ≤ s → Tendsto (fun t ↦ R t s) (𝓝[<] tc) (𝓝 0) :=
  Iff.rfl

/-- Observation 7.1 (i): for a radial affine motion $R(t, s) = \alpha(t) s$ on
$s \ge 0$ with $\dot{\alpha}(0) \ne 0$, the initial radial velocity $\dot{R}(0, s)$ is unbounded
as $s \to \infty$. -/
theorem observation_obs1_velocity {α : ℝ → ℝ} (hα_diff : DifferentiableAt ℝ α 0)
    (hα'_ne : deriv α 0 ≠ 0) :
    Tendsto (fun s : ℝ ↦ |deriv (fun t ↦ α t * s) 0|) atTop atTop := by
  have heq : (fun s : ℝ ↦ |deriv (fun t ↦ α t * s) 0|) =ᶠ[atTop]
      (fun s : ℝ ↦ |deriv α 0| * s) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have h := (hα_diff.hasDerivAt.mul_const s).deriv
    rw [h, abs_mul, abs_of_nonneg hs]
  exact (Tendsto.const_mul_atTop (abs_pos.mpr hα'_ne) tendsto_id).congr' heq.symm

/-- Observation 7.1 (ii): for a radial affine motion $R(t, s) = \alpha(t) s$
satisfying `\label{init_alpha}` and `\label{alpha_eqn}` with $\lambda \ne 0$, the initial radial
acceleration $\ddot{R}(0, s) = \lambda s$ is unbounded as $s \to \infty$. -/
theorem observation_obs1_accel {n : ℕ} {γ lam : ℝ} {α : ℝ → ℝ}
    (hα0 : α 0 = 1) (hlam : lam ≠ 0)
    (hα_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ α t)
    (hα'_diff : DifferentiableAt ℝ (deriv α) 0)
    (hode : IsAffineScaleODE n γ lam α 0) :
    Tendsto (fun s : ℝ ↦ |deriv (fun t ↦ deriv (fun τ ↦ α τ * s) t) 0|) atTop atTop := by
  have heq : (fun s : ℝ ↦ |deriv (fun t ↦ deriv (fun τ ↦ α τ * s) t) 0|) =ᶠ[atTop]
      (fun s : ℝ ↦ |lam| * s) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hvel : (fun t ↦ deriv (fun τ ↦ α τ * s) t) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ deriv α t * s) :=
      hα_ev.mono fun t ht ↦ (ht.hasDerivAt.mul_const s).deriv
    rw [Filter.EventuallyEq.deriv_eq hvel, (hα'_diff.hasDerivAt.mul_const s).deriv,
      (isAffineScaleODE_iff _ _ _ _ _).mp hode, hα0, Real.one_rpow, mul_one, abs_mul,
      abs_of_nonneg hs]
  exact (Tendsto.const_mul_atTop (abs_pos.mpr hlam) tendsto_id).congr' heq.symm

/-- Total accumulation of radial affine motions (Section 7, lines 997–998; Section 11 (v)):
if $\alpha(t) \to 0$ as $t \uparrow t_c$ ($t_c > 0$), then all fluid particles accumulate at the
origin at time $t_c$, both radially and in $\mathbb{R}^n$. -/
theorem affine_radial_accumulation_of_tendsto_zero {α : ℝ → ℝ} {tc : ℝ}
    (htc : 0 < tc) (hα : Tendsto α (𝓝[<] tc) (𝓝 0)) :
    IsRadialAccumulation (fun t s ↦ α t * s) tc ∧
      ∀ (n : ℕ), IsAccumulatingMotion (n := n) (radialMotion (fun t s ↦ α t * s)) 0 tc := by
  refine ⟨⟨htc, fun s _ ↦ ?_⟩, fun n ↦ ⟨htc, fun y ↦ ?_⟩⟩
  · simpa using hα.mul_const s
  · have hmul : Tendsto (fun t ↦ α t * ‖y‖) (𝓝[<] tc) (𝓝 0) := by
      simpa using hα.mul_const ‖y‖
    have hsmul : Tendsto (fun t ↦ (α t * ‖y‖) • radialUnitDir y) (𝓝[<] tc)
        (𝓝 ((0 : ℝ) • radialUnitDir y)) :=
      hmul.smul_const (radialUnitDir y)
    simpa [radialMotion_def, radialVectorField_def] using hsmul

/-- Pressure blowup along every particle path during affine accumulation (Section 11 (v),
lines 1857–1859): if $n \ge 1$, $\gamma > 1$, $\bar{p}(s) > 0$, and $\alpha(t) \to 0^+$ as
$t \uparrow t_c$, then $p(t, \alpha(t) s) = \alpha(t)^{-n\gamma}\bar{p}(s) \to +\infty$. -/
theorem affine_pressure_blowup_of_tendsto_zero {n : ℕ} (hn : 1 ≤ n) {γ p₀ tc : ℝ}
    {α : ℝ → ℝ} (hγ : 1 < γ) (hp₀ : 0 < p₀)
    (hα : Tendsto α (𝓝[<] tc) (𝓝[>] 0)) :
    Tendsto (fun t ↦ (α t) ^ (-(n : ℝ) * γ) * p₀) (𝓝[<] tc) atTop := by
  have hnγ_pos : 0 < (n : ℝ) * γ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact mul_pos hn_pos (by linarith)
  rw [Filter.tendsto_atTop]
  intro M
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ : ℝ := (p₀ / B) ^ (((n : ℝ) * γ)⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hp₀ hB_pos) _
  filter_upwards [hα (Ioo_mem_nhdsGT hδ_pos)] with t ⟨hα_pos, hα_lt⟩
  have hpow_lt : (α t) ^ ((n : ℝ) * γ) < p₀ / B := by
    have h1 := Real.rpow_lt_rpow hα_pos.le hα_lt hnγ_pos
    have hδ_pow : δ ^ ((n : ℝ) * γ) = p₀ / B := by
      simp only [δ]
      rw [← Real.rpow_mul (div_pos hp₀ hB_pos).le, inv_mul_cancel₀ hnγ_pos.ne', Real.rpow_one]
    rwa [hδ_pow] at h1
  have hpow_pos : 0 < (α t) ^ ((n : ℝ) * γ) := Real.rpow_pos_of_pos hα_pos _
  rw [neg_mul, Real.rpow_neg hα_pos.le, inv_mul_eq_div]
  have hB_le : B ≤ p₀ / (α t) ^ ((n : ℝ) * γ) := by
    rw [le_div_iff₀ hpow_pos]
    have hmul := (lt_div_iff₀ hB_pos).mp hpow_lt
    linarith
  exact le_trans (le_max_left M 1) hB_le

end AffineOverview

/-! ### Section 9 common setup: radial affine flows with $\lambda \ne 0$ -/

section NonzeroLambdaSetup

/-- Density field for $\lambda \ne 0$ radial affine flows:
$\rho(t, r) = -\frac{\alpha(t)^{1 - n}}{\lambda r} \bar{p}'(r / \alpha(t))$. -/
def affineNonzeroRho (n : ℕ) (lam : ℝ) (pBar α : ℝ → ℝ) (t r : ℝ) : ℝ :=
  -((α t) ^ (1 - (n : ℝ)) / (lam * r)) * deriv pBar (r / α t)

theorem affineNonzeroRho_def (n : ℕ) (lam : ℝ) (pBar α : ℝ → ℝ) (t r : ℝ) :
    affineNonzeroRho n lam pBar α t r =
      -((α t) ^ (1 - (n : ℝ)) / (lam * r)) * deriv pBar (r / α t) := by rfl

/-- Velocity field for $\lambda \ne 0$ radial affine flows:
$u(t, r) = \frac{\dot{\alpha}(t)}{\alpha(t)} r$. -/
def affineNonzeroVel (α : ℝ → ℝ) (t r : ℝ) : ℝ :=
  deriv α t / α t * r

theorem affineNonzeroVel_def (α : ℝ → ℝ) (t r : ℝ) :
    affineNonzeroVel α t r = deriv α t / α t * r := by rfl

/-- Pressure field for $\lambda \ne 0$ radial affine flows:
$p(t, r) = \alpha(t)^{-n\gamma} \bar{p}(r / \alpha(t))$. -/
def affineNonzeroPressure (n : ℕ) (γ : ℝ) (pBar α : ℝ → ℝ) (t r : ℝ) : ℝ :=
  (α t) ^ (-(n : ℝ) * γ) * pBar (r / α t)

theorem affineNonzeroPressure_def (n : ℕ) (γ : ℝ) (pBar α : ℝ → ℝ) (t r : ℝ) :
    affineNonzeroPressure n γ pBar α t r = (α t) ^ (-(n : ℝ) * γ) * pBar (r / α t) := by rfl

/-- Sign compatibility condition: for $\alpha(t) > 0$, $r > 0$,
$\lambda \ne 0$, strict positivity of the density field holds iff
$\lambda\,\bar{p}'(r / \alpha(t)) < 0$ (equivalently $\mathrm{sgn}\,\bar{p}' =
-\mathrm{sgn}\,\lambda$). -/
theorem affineNonzero_sign_condition {n : ℕ} {lam t r : ℝ} {pBar α : ℝ → ℝ}
    (hα_pos : 0 < α t) (hr_pos : 0 < r) (hlam : lam ≠ 0) :
    0 < affineNonzeroRho n lam pBar α t r ↔ lam * deriv pBar (r / α t) < 0 := by
  rw [affineNonzeroRho_def]
  have hpow : 0 < (α t) ^ (1 - (n : ℝ)) := Real.rpow_pos_of_pos hα_pos _
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · have hden_neg : lam * r < 0 := mul_neg_of_neg_of_pos hneg hr_pos
    have hcoeff_pos : 0 < -((α t) ^ (1 - (n : ℝ)) / (lam * r)) :=
      neg_pos.mpr (div_neg_of_pos_of_neg hpow hden_neg)
    rw [mul_pos_iff_of_pos_left hcoeff_pos]
    constructor
    · intro h; exact mul_neg_of_neg_of_pos hneg h
    · intro h; exact pos_of_mul_neg_right h hneg.le
  · have hden_pos : 0 < lam * r := mul_pos hpos hr_pos
    have hcoeff_neg : -((α t) ^ (1 - (n : ℝ)) / (lam * r)) < 0 :=
      neg_lt_zero.mpr (div_pos hpow hden_pos)
    constructor
    · intro h
      have hneg : deriv pBar (r / α t) < 0 :=
        lt_of_not_ge fun hge ↦
          not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hcoeff_neg.le hge) h
      exact mul_neg_of_pos_of_neg hpos hneg
    · intro h
      exact mul_pos_of_neg_of_neg hcoeff_neg (neg_of_mul_neg_right h hpos.le)

/-- Any smooth positive solution $\alpha(t)$ of `\label{alpha_eqn}` (`IsAffineScaleODE`) and
smooth initial pressure profile $\bar{p}$ generate a radial Euler flow (`IsRadialEulerFlow`) via
`\label{rad_aff_density}`–`\label{rad_aff_pressure}`. -/
theorem affineNonzero_isRadialEulerFlow {n : ℕ} {γ lam t r : ℝ} {pBar α : ℝ → ℝ}
    (hα_pos : 0 < α t) (hr_pos : 0 < r) (hlam : lam ≠ 0)
    (hα_diff : DifferentiableAt ℝ α t) (hα'_diff : DifferentiableAt ℝ (deriv α) t)
    (hp_diff : DifferentiableAt ℝ pBar (r / α t))
    (hp'_diff : DifferentiableAt ℝ (deriv pBar) (r / α t))
    (hp'_ne : deriv pBar (r / α t) ≠ 0)
    (hode : IsAffineScaleODE n γ lam α t) :
    IsRadialEulerFlow n γ (affineNonzeroRho n lam pBar α) (affineNonzeroVel α)
      (affineNonzeroPressure n γ pBar α) t r := by
  have hα_ne : α t ≠ 0 := hα_pos.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have harg_t : HasDerivAt (fun τ ↦ r / α τ) (-(r * deriv α t) / (α t) ^ 2) t := by
    have h := (hasDerivAt_const t r).fun_div hα_diff.hasDerivAt hα_ne
    convert h using 1; ring
  have harg_r : HasDerivAt (fun ξ ↦ ξ / α t) (α t)⁻¹ r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' r).div_const (α t)
  have hur : deriv (affineNonzeroVel α t) r = deriv α t / α t := by
    have h : HasDerivAt (fun y ↦ deriv α t / α t * y) (deriv α t / α t) r := by
      simpa using (hasDerivAt_id' r).const_mul (deriv α t / α t)
    rw [show affineNonzeroVel α t = fun y ↦ deriv α t / α t * y from
      funext (affineNonzeroVel_def α t)]
    exact h.deriv
  have hut : deriv (fun τ ↦ affineNonzeroVel α τ r) t =
      (deriv (deriv α) t * α t - (deriv α t) ^ 2) / (α t) ^ 2 * r := by
    have h := (hα'_diff.hasDerivAt.fun_div hα_diff.hasDerivAt hα_ne).mul_const r
    have h' : deriv (fun τ ↦ affineNonzeroVel α τ r) t = _ := h.deriv
    rw [h']; ring
  have hdiv_u : deriv (affineNonzeroVel α t) r +
      ((n : ℝ) - 1) * affineNonzeroVel α t r / r = (n : ℝ) * deriv α t / α t := by
    rw [hur, affineNonzeroVel_def]
    field_simp [hα_ne, hr_ne]
    ring
  rw [isRadialEulerFlow_iff, radialMassEq_iff, radialMomEq_iff, radialPressureIdealEq_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Mass equation.
    have hρr : deriv (affineNonzeroRho n lam pBar α t) r =
        (α t) ^ (1 - (n : ℝ)) / (lam * r ^ 2) * deriv pBar (r / α t) -
          (α t) ^ (1 - (n : ℝ)) / (lam * r) * (deriv (deriv pBar) (r / α t) * (α t)⁻¹) := by
      have hc : HasDerivAt (fun ξ ↦ -((α t) ^ (1 - (n : ℝ)) / (lam * ξ)))
          ((α t) ^ (1 - (n : ℝ)) / (lam * r ^ 2)) r := by
        have h1 := ((hasDerivAt_const r ((α t) ^ (1 - (n : ℝ)))).fun_div
          ((hasDerivAt_id' r).const_mul lam) (mul_ne_zero hlam hr_ne)).fun_neg
        convert h1 using 1
        field_simp [hlam, hr_ne]
        ring
      have hp'r : HasDerivAt (fun ξ ↦ deriv pBar (ξ / α t))
          (deriv (deriv pBar) (r / α t) * (α t)⁻¹) r := by
        simpa [Function.comp_def] using hp'_diff.hasDerivAt.comp r harg_r
      have hprod := hc.fun_mul hp'r
      have hd : deriv (affineNonzeroRho n lam pBar α t) r = _ := hprod.deriv
      rw [hd]; ring
    have hρt : deriv (fun τ ↦ affineNonzeroRho n lam pBar α τ r) t =
        -((1 - (n : ℝ)) * (α t) ^ (-(n : ℝ)) * deriv α t / (lam * r)) * deriv pBar (r / α t) -
          (α t) ^ (1 - (n : ℝ)) / (lam * r) *
            (deriv (deriv pBar) (r / α t) * (-(r * deriv α t) / (α t) ^ 2)) := by
      have hpowd : HasDerivAt (fun τ ↦ (α τ) ^ (1 - (n : ℝ)))
          ((1 - (n : ℝ)) * (α t) ^ (-(n : ℝ)) * deriv α t) t := by
        have h := hα_diff.hasDerivAt.rpow_const (p := 1 - (n : ℝ)) (Or.inl hα_ne)
        convert h using 1
        rw [show 1 - (n : ℝ) - 1 = -(n : ℝ) by ring]
        ring
      have hc : HasDerivAt (fun τ ↦ -((α τ) ^ (1 - (n : ℝ)) / (lam * r)))
          (-((1 - (n : ℝ)) * (α t) ^ (-(n : ℝ)) * deriv α t / (lam * r))) t :=
        (hpowd.div_const (lam * r)).fun_neg
      have hp't : HasDerivAt (fun τ ↦ deriv pBar (r / α τ))
          (deriv (deriv pBar) (r / α t) * (-(r * deriv α t) / (α t) ^ 2)) t := by
        simpa [Function.comp_def] using hp'_diff.hasDerivAt.comp t harg_t
      have hprod := hc.fun_mul hp't
      have hd : deriv (fun τ ↦ affineNonzeroRho n lam pBar α τ r) t = _ := hprod.deriv
      rw [hd]; ring
    rw [hρt, hρr, hdiv_u, affineNonzeroVel_def, affineNonzeroRho_def]
    have hpow_rel : (α t) ^ (1 - (n : ℝ)) = α t * (α t) ^ (-(n : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hα_pos, Real.rpow_one]
    rw [hpow_rel]
    field_simp [hlam, hα_ne, hr_ne]
    ring
  · -- (2) Momentum equation.
    have hpr : deriv (affineNonzeroPressure n γ pBar α t) r =
        (α t) ^ (-(n : ℝ) * γ) * (deriv pBar (r / α t) * (α t)⁻¹) :=
      ((HasDerivAt.comp r hp_diff.hasDerivAt harg_r).const_mul ((α t) ^ (-(n : ℝ) * γ))).deriv
    rw [hut, hur, hpr, affineNonzeroVel_def, affineNonzeroRho_def,
      (isAffineScaleODE_iff _ _ _ _ _).mp hode]
    have hpow_comb : (α t) ^ (-(n : ℝ) * γ) / (α t) ^ (1 - (n : ℝ)) =
        (α t) ^ (-(n : ℝ) * (γ - 1) - 1) := by
      rw [← Real.rpow_sub hα_pos]; congr 1; ring
    have hpow1_ne : (α t) ^ (1 - (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
    have hfrac : (-((α t) ^ (1 - (n : ℝ)) / (lam * r)) * deriv pBar (r / α t))⁻¹ *
        ((α t) ^ (-(n : ℝ) * γ) * (deriv pBar (r / α t) * (α t)⁻¹)) =
        -(lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1) * r / α t) := by
      rw [← hpow_comb]
      field_simp [hlam, hα_ne, hr_ne, hp'_ne, hpow1_ne]
    rw [hfrac]
    field_simp [hα_ne]
    ring
  · -- (3) Pressure equation.
    have hpr : deriv (affineNonzeroPressure n γ pBar α t) r =
        (α t) ^ (-(n : ℝ) * γ) * (deriv pBar (r / α t) * (α t)⁻¹) :=
      ((HasDerivAt.comp r hp_diff.hasDerivAt harg_r).const_mul ((α t) ^ (-(n : ℝ) * γ))).deriv
    have hpt : deriv (fun τ ↦ affineNonzeroPressure n γ pBar α τ r) t =
        (-(n : ℝ) * γ * (α t) ^ (-(n : ℝ) * γ - 1) * deriv α t) * pBar (r / α t) +
          (α t) ^ (-(n : ℝ) * γ) * (deriv pBar (r / α t) * (-(r * deriv α t) / (α t) ^ 2)) := by
      have hpowd : HasDerivAt (fun τ ↦ (α τ) ^ (-(n : ℝ) * γ))
          (-(n : ℝ) * γ * (α t) ^ (-(n : ℝ) * γ - 1) * deriv α t) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          hα_diff.hasDerivAt.rpow_const (p := -(n : ℝ) * γ) (Or.inl hα_ne)
      have hpt' : HasDerivAt (fun τ ↦ pBar (r / α τ))
          (deriv pBar (r / α t) * (-(r * deriv α t) / (α t) ^ 2)) t :=
        HasDerivAt.comp t hp_diff.hasDerivAt harg_t
      exact (hpowd.fun_mul hpt').deriv
    rw [hpt, hpr, hdiv_u, affineNonzeroVel_def, affineNonzeroPressure_def]
    have hpow_rel : (α t) ^ (-(n : ℝ) * γ - 1) = (α t) ^ (-(n : ℝ) * γ) / α t := by
      rw [Real.rpow_sub hα_pos, Real.rpow_one]
    rw [hpow_rel]
    field_simp [hα_ne]
    ring

/-- Characteristic ODE for 1- and 3-characteristics ($s_\pm \in \{-1, 1\}$)
in a $\lambda \ne 0$ radial affine flow, written in terms of $F(t) = r(t) / \alpha(t)$. -/
theorem affineNonzero_char_ode_iff {n : ℕ} {γ lam sgn t : ℝ} {pBar α r : ℝ → ℝ}
    (hγ : 0 < γ) (hα_pos : 0 < α t) (hr_pos : 0 < r t) (hlam : lam ≠ 0)
    (hp_pos : 0 < pBar (r t / α t))
    (hsign : lam * deriv pBar (r t / α t) < 0)
    (hα_diff : DifferentiableAt ℝ α t) (hr_diff : DifferentiableAt ℝ r t) :
    let F : ℝ → ℝ := fun τ ↦ r τ / α τ
    deriv r t = affineNonzeroVel α t (r t) +
      sgn * soundSpeed γ (affineNonzeroRho n lam pBar α t (r t))
        (affineNonzeroPressure n γ pBar α t (r t)) ↔
    deriv F t * Real.sqrt (|deriv pBar (F t)| / (F t * pBar (F t))) =
      sgn * Real.sqrt (γ * |lam|) * (α t) ^ (-(n : ℝ) * (γ - 1) / 2 - 1) := by
  intro F
  have hα_ne : α t ≠ 0 := hα_pos.ne'
  have hr_ne : r t ≠ 0 := hr_pos.ne'
  have hF_pos : 0 < F t := div_pos hr_pos hα_pos
  have hp'_ne : deriv pBar (F t) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsign; exact lt_irrefl 0 hsign
  have hF_deriv : deriv F t = (deriv r t * α t - r t * deriv α t) / (α t) ^ 2 :=
    (hr_diff.hasDerivAt.fun_div hα_diff.hasDerivAt hα_ne).deriv
  have hρ_abs : affineNonzeroRho n lam pBar α t (r t) =
      (α t) ^ (1 - (n : ℝ)) / (|lam| * r t) * |deriv pBar (F t)| := by
    rw [affineNonzeroRho_def]
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · have hp'_pos : 0 < deriv pBar (F t) := pos_of_mul_neg_right hsign hneg.le
      rw [abs_of_neg hneg, abs_of_pos hp'_pos]
      ring
    · have hp'_neg : deriv pBar (F t) < 0 := neg_of_mul_neg_right hsign hpos.le
      rw [abs_of_pos hpos, abs_of_neg hp'_neg]
      ring
  have hc_eq : soundSpeed γ (affineNonzeroRho n lam pBar α t (r t))
      (affineNonzeroPressure n γ pBar α t (r t)) =
      Real.sqrt (γ * |lam|) * (α t) ^ (-(n : ℝ) * (γ - 1) / 2) /
        Real.sqrt (|deriv pBar (F t)| / (F t * pBar (F t))) := by
    rw [soundSpeed_def, polytropicSoundSpeedSq_def, hρ_abs, affineNonzeroPressure_def]
    have hpow_comb : (α t) ^ (-(n : ℝ) * γ) / (α t) ^ (1 - (n : ℝ)) * α t =
        (α t) ^ (-(n : ℝ) * (γ - 1)) := by
      rw [← Real.rpow_sub hα_pos, ← Real.rpow_add_one hα_ne]
      congr 1; ring
    have hquot : γ * ((α t) ^ (-(n : ℝ) * γ) * pBar (F t)) /
        ((α t) ^ (1 - (n : ℝ)) / (|lam| * r t) * |deriv pBar (F t)|) =
        (γ * |lam|) * (α t) ^ (-(n : ℝ) * (γ - 1)) /
          (|deriv pBar (F t)| / (F t * pBar (F t))) := by
      have h1 : (α t) ^ (1 - (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
      have h2 : |lam| ≠ 0 := abs_ne_zero.mpr hlam
      have h3 : |deriv pBar (F t)| ≠ 0 := abs_ne_zero.mpr hp'_ne
      rw [← hpow_comb]
      simp only [F]
      field_simp [h1, h2, h3, hα_ne, hr_ne, hp_pos.ne']
    have hsqrt_pow : Real.sqrt ((α t) ^ (-(n : ℝ) * (γ - 1))) =
        (α t) ^ (-(n : ℝ) * (γ - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα_pos.le]
      congr 1; ring
    rw [show r t / α t = F t from rfl, hquot,
      Real.sqrt_div (mul_nonneg (mul_nonneg hγ.le (abs_nonneg lam))
        (Real.rpow_nonneg hα_pos.le _)),
      Real.sqrt_mul (mul_nonneg hγ.le (abs_nonneg lam)), hsqrt_pow]
  have hsqrt_pos : 0 < Real.sqrt (|deriv pBar (F t)| / (F t * pBar (F t))) :=
    Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hp'_ne) (mul_pos hF_pos hp_pos))
  have hpow_sub : (α t) ^ (-(n : ℝ) * (γ - 1) / 2 - 1) =
      (α t) ^ (-(n : ℝ) * (γ - 1) / 2) / α t := by
    rw [Real.rpow_sub hα_pos, Real.rpow_one]
  rw [hc_eq, hF_deriv, hpow_sub, affineNonzeroVel_def]
  constructor
  · intro h
    rw [h]
    field_simp [hα_ne, hsqrt_pos.ne']
    ring
  · intro h
    field_simp [hα_ne, hsqrt_pos.ne'] at h ⊢
    linarith

/-- First-integral energy invariant for `\label{alpha_eqn}`:
$E(\alpha, \dot{\alpha}) = \dot{\alpha}^2 + \frac{2\lambda}{n(\gamma - 1)}\alpha^{-n(\gamma -
1)}$. -/
def affineEnergy (n : ℕ) (γ lam α α' : ℝ) : ℝ :=
  α' ^ 2 + 2 * lam / ((n : ℝ) * (γ - 1)) * α ^ (-(n : ℝ) * (γ - 1))

theorem affineEnergy_def (n : ℕ) (γ lam α α' : ℝ) :
    affineEnergy n γ lam α α' =
      α' ^ 2 + 2 * lam / ((n : ℝ) * (γ - 1)) * α ^ (-(n : ℝ) * (γ - 1)) := by rfl

/-- First integral: along any positive $C^2$ solution of
`\label{alpha_eqn}` on a convex interval $I$, the quantity
$\dot{\alpha}(t)^2 + \frac{2\lambda}{n(\gamma - 1)}\alpha(t)^{-n(\gamma - 1)}$ is constant. -/
theorem affineEnergy_const_of_ode {n : ℕ} (hn : 1 ≤ n) {γ lam : ℝ} {α : ℝ → ℝ}
    {I : Set ℝ} (hI : Convex ℝ I) (hγ : 1 < γ)
    (hα_pos : ∀ t ∈ I, 0 < α t)
    (hα_diff : ∀ t ∈ I, DifferentiableAt ℝ α t)
    (hα'_diff : ∀ t ∈ I, DifferentiableAt ℝ (deriv α) t)
    (hode : ∀ t ∈ I, IsAffineScaleODE n γ lam α t) :
    ∀ t₁ ∈ I, ∀ t₂ ∈ I,
      affineEnergy n γ lam (α t₁) (deriv α t₁) =
        affineEnergy n γ lam (α t₂) (deriv α t₂) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ1 : 0 < γ - 1 := by linarith
  let E : ℝ → ℝ := fun t ↦ affineEnergy n γ lam (α t) (deriv α t)
  have hEd : ∀ t ∈ I, HasDerivAt E 0 t := by
    intro t ht
    have hαt : 0 < α t := hα_pos t ht
    have h1 : HasDerivAt (fun τ ↦ (deriv α τ) ^ 2) (2 * deriv α t * deriv (deriv α) t) t := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hα'_diff t ht).hasDerivAt.fun_pow 2
    have h2 : HasDerivAt (fun τ ↦ 2 * lam / ((n : ℝ) * (γ - 1)) * (α τ) ^ (-(n : ℝ) * (γ - 1)))
        (2 * lam / ((n : ℝ) * (γ - 1)) *
          ((-(n : ℝ) * (γ - 1)) * (α t) ^ (-(n : ℝ) * (γ - 1) - 1) * deriv α t)) t := by
      have hp := (hα_diff t ht).hasDerivAt.rpow_const (p := -(n : ℝ) * (γ - 1)) (Or.inl hαt.ne')
      simpa [mul_assoc, mul_comm, mul_left_comm] using hp.const_mul (2 * lam / ((n : ℝ) * (γ - 1)))
    have hsum := h1.fun_add h2
    have hE_eq : E = fun τ ↦ (deriv α τ) ^ 2 +
        2 * lam / ((n : ℝ) * (γ - 1)) * (α τ) ^ (-(n : ℝ) * (γ - 1)) :=
      funext fun τ ↦ affineEnergy_def n γ lam (α τ) (deriv α τ)
    rw [hE_eq]
    convert hsum using 1
    rw [(isAffineScaleODE_iff _ _ _ _ _).mp (hode t ht)]
    field_simp [hn_pos.ne', hγ1.ne']
    ring
  intro t₁ ht₁ t₂ ht₂
  have hbound := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht ↦ (hEd t ht).hasDerivWithinAt) (fun t _ ↦ by simp) ht₁ ht₂
  have hzero : ‖E t₂ - E t₁‖ ≤ 0 := by simpa using hbound
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).symm

/-- Critical integration constant $a_0 = \frac{2\lambda}{n(\gamma - 1)}$ corresponding to initial
rest $\dot{\alpha}(0) = 0$. -/
def aZero (n : ℕ) (γ lam : ℝ) : ℝ :=
  2 * lam / ((n : ℝ) * (γ - 1))

theorem aZero_def (n : ℕ) (γ lam : ℝ) : aZero n γ lam = 2 * lam / ((n : ℝ) * (γ - 1)) := by rfl

/-- Integration-constant constraint: given $\alpha(0) = 1$ and
$E(\alpha(0), \dot{\alpha}(0)) = a$, we have $a \ge a_0$, with equality iff $\dot{\alpha}(0) = 0$.
-/
theorem a_ge_aZero_of_init {n : ℕ} {γ lam a : ℝ} {α : ℝ → ℝ}
    (hα0 : α 0 = 1) (hE : affineEnergy n γ lam (α 0) (deriv α 0) = a) :
    aZero n γ lam ≤ a ∧ (a = aZero n γ lam ↔ deriv α 0 = 0) := by
  rw [affineEnergy_def, hα0, Real.one_rpow, mul_one, ← aZero_def] at hE
  refine ⟨by nlinarith [sq_nonneg (deriv α 0)], ?_⟩
  constructor
  · intro ha
    have hsq : (deriv α 0) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro h0
    rw [h0] at hE; linarith

/-- Turning-point radius
$\alpha_* = \left(\frac{2|\lambda|}{n(\gamma - 1)|a|}\right)^{1/(n(\gamma - 1))}$. -/
def alphaStar (n : ℕ) (γ lam a : ℝ) : ℝ :=
  (2 * |lam| / ((n : ℝ) * (γ - 1) * |a|)) ^ (1 / ((n : ℝ) * (γ - 1)))

theorem alphaStar_def (n : ℕ) (γ lam a : ℝ) :
    alphaStar n γ lam a =
      (2 * |lam| / ((n : ℝ) * (γ - 1) * |a|)) ^ (1 / ((n : ℝ) * (γ - 1))) := by rfl

/-- Positivity of $\alpha_*$ whenever $n \ge 1$, $\gamma > 1$, $\lambda \ne 0$, $a \ne 0$. -/
theorem alphaStar_pos {n : ℕ} (hn : 1 ≤ n) {γ lam a : ℝ} (hγ : 1 < γ)
    (hlam : lam ≠ 0) (ha : a ≠ 0) : 0 < alphaStar n γ lam a := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ1 : 0 < γ - 1 := by linarith
  have h1 : 0 < |lam| := abs_pos.mpr hlam
  have h2 : 0 < |a| := abs_pos.mpr ha
  rw [alphaStar_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Defining power identity $\alpha_*^{n(\gamma - 1)} = \frac{2|\lambda|}{n(\gamma - 1)|a|}$. -/
theorem alphaStar_rpow_beta {n : ℕ} (hn : 1 ≤ n) {γ lam a : ℝ} (hγ : 1 < γ)
    (hlam : lam ≠ 0) (ha : a ≠ 0) :
    (alphaStar n γ lam a) ^ ((n : ℝ) * (γ - 1)) = 2 * |lam| / ((n : ℝ) * (γ - 1) * |a|) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ1 : 0 < γ - 1 := by linarith
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) := mul_pos hn_pos hγ1
  have hbase : 0 ≤ 2 * |lam| / ((n : ℝ) * (γ - 1) * |a|) := by positivity
  rw [alphaStar_def, ← Real.rpow_mul hbase, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]

/-- In Case (A) ($\lambda > 0$, $a \ge a_0 > 0$), $\alpha_* \le 1$, with $\alpha_* = 1$ iff
$a = a_0$ (Section 9.1, lines 1329–1330). -/
theorem alphaStar_le_one_of_pos {n : ℕ} (hn : 1 ≤ n) {γ lam a : ℝ} (hγ : 1 < γ)
    (hlam : 0 < lam) (ha : aZero n γ lam ≤ a) :
    alphaStar n γ lam a ≤ 1 ∧ (alphaStar n γ lam a = 1 ↔ a = aZero n γ lam) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ1 : 0 < γ - 1 := by linarith
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) := mul_pos hn_pos hγ1
  have ha0_pos : 0 < aZero n γ lam := by rw [aZero_def]; positivity
  have ha_pos : 0 < a := lt_of_lt_of_le ha0_pos ha
  have hquot_le : 2 * |lam| / ((n : ℝ) * (γ - 1) * |a|) ≤ 1 := by
    rw [abs_of_pos hlam, abs_of_pos ha_pos, div_le_one (mul_pos hβ_pos ha_pos)]
    rw [aZero_def, div_le_iff₀ hβ_pos] at ha
    linarith
  have hquot_pos : 0 < 2 * |lam| / ((n : ℝ) * (γ - 1) * |a|) := by
    rw [abs_of_pos hlam, abs_of_pos ha_pos]; positivity
  refine ⟨?_, ?_⟩
  · rw [alphaStar_def]
    exact Real.rpow_le_one hquot_pos.le hquot_le (by positivity)
  · constructor
    · intro h1
      have hp := alphaStar_rpow_beta hn hγ hlam.ne' ha_pos.ne'
      rw [h1, Real.one_rpow, abs_of_pos hlam, abs_of_pos ha_pos] at hp
      rw [aZero_def]
      field_simp [hβ_pos.ne', ha_pos.ne'] at hp ⊢
      linarith
    · intro heq
      rw [alphaStar_def, heq, aZero_def, abs_of_pos hlam,
        abs_of_pos (div_pos (by linarith) hβ_pos)]
      have hq1 : 2 * lam / ((n : ℝ) * (γ - 1) * (2 * lam / ((n : ℝ) * (γ - 1)))) = 1 := by
        field_simp [hlam.ne', hβ_pos.ne']
      rw [hq1, Real.one_rpow]

/-- In Case (B2) ($\lambda < 0$, $a_0 \le a < 0$), $\alpha_* \ge 1$, with $\alpha_* = 1$ iff
$a = a_0$. -/
theorem alphaStar_ge_one_of_neg {n : ℕ} (hn : 1 ≤ n) {γ lam a : ℝ} (hγ : 1 < γ)
    (hlam : lam < 0) (ha_ge : aZero n γ lam ≤ a) (ha_neg : a < 0) :
    1 ≤ alphaStar n γ lam a ∧ (alphaStar n γ lam a = 1 ↔ a = aZero n γ lam) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ1 : 0 < γ - 1 := by linarith
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) := mul_pos hn_pos hγ1
  have hpos : 0 < -a := neg_pos.mpr ha_neg
  have hquot_ge : 1 ≤ 2 * |lam| / ((n : ℝ) * (γ - 1) * |a|) := by
    rw [abs_of_neg hlam, abs_of_neg ha_neg, one_le_div (mul_pos hβ_pos hpos)]
    rw [aZero_def, div_le_iff₀ hβ_pos] at ha_ge
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [alphaStar_def]
    exact Real.one_le_rpow hquot_ge (by positivity)
  · constructor
    · intro h1
      have hp := alphaStar_rpow_beta hn hγ hlam.ne ha_neg.ne
      rw [h1, Real.one_rpow, abs_of_neg hlam, abs_of_neg ha_neg] at hp
      rw [aZero_def]
      field_simp [hβ_pos.ne', ha_neg.ne] at hp ⊢
      linarith
    · intro heq
      rw [alphaStar_def, heq, aZero_def, abs_of_neg hlam,
        abs_of_neg (div_neg_of_neg_of_pos (by linarith) hβ_pos)]
      have hq1 : 2 * -lam / ((n : ℝ) * (γ - 1) * -(2 * lam / ((n : ℝ) * (γ - 1)))) = 1 := by
        field_simp [hlam.ne, hβ_pos.ne']
      rw [hq1, Real.one_rpow]

/-- Exact quadratic scale solution $\alpha(t) = \sqrt{a t^2 + 2 b t + 1}$ for $n(\gamma - 1) = 2$
(Section 9, line 1304): solves `IsAffineScaleODE` with $\lambda = a - b^2$, $\alpha(0) = 1$,
$\dot{\alpha}(0) = b$, and energy $a$, providing explicit non-degenerate witnesses across all
subcases (A), (B1a), (B1b), (B2a), (B2b), and $a = 0$. -/
def alphaQuad (a b t : ℝ) : ℝ :=
  Real.sqrt (a * t ^ 2 + 2 * b * t + 1)

theorem alphaQuad_def (a b t : ℝ) :
    alphaQuad a b t = Real.sqrt (a * t ^ 2 + 2 * b * t + 1) := by rfl

/-- Initial normalization `alphaQuad a b 0 = 1`. -/
theorem alphaQuad_zero (a b : ℝ) : alphaQuad a b 0 = 1 := by
  simp [alphaQuad_def]

/-- First time derivative of `alphaQuad a b` wherever `a t^2 + 2 b t + 1 > 0`. -/
theorem hasDerivAt_alphaQuad {a b t : ℝ} (hq : 0 < a * t ^ 2 + 2 * b * t + 1) :
    HasDerivAt (alphaQuad a b) ((a * t + b) / alphaQuad a b t) t := by
  have hpoly : HasDerivAt (fun τ ↦ a * τ ^ 2 + 2 * b * τ + 1) (2 * a * t + 2 * b) t := by
    have h1 := ((hasDerivAt_id' t).fun_pow 2).const_mul a
    have h2 := (hasDerivAt_id' t).const_mul (2 * b)
    have h3 := (h1.fun_add h2).fun_add (hasDerivAt_const t (1 : ℝ))
    convert h3 using 1; ring
  have hsqrt := hpoly.sqrt hq.ne'
  rw [show alphaQuad a b = fun τ ↦ Real.sqrt (a * τ ^ 2 + 2 * b * τ + 1) from
    funext (alphaQuad_def a b)]
  convert hsqrt using 1
  dsimp only
  field_simp [(Real.sqrt_pos.mpr hq).ne']

/-- Initial time derivative `deriv (alphaQuad a b) 0 = b`. -/
theorem deriv_alphaQuad_zero (a b : ℝ) : deriv (alphaQuad a b) 0 = b := by
  have h := (hasDerivAt_alphaQuad (a := a) (b := b) (t := 0) (by norm_num)).deriv
  simpa [alphaQuad_zero] using h

/-- For $n(\gamma - 1) = 2$, `alphaQuad a b` solves `IsAffineScaleODE` with $\lambda = a - b^2$
wherever $a t^2 + 2 b t + 1 > 0$. -/
theorem alphaQuad_isAffineScaleODE {n : ℕ} {γ a b t : ℝ}
    (hβ : (n : ℝ) * (γ - 1) = 2) (hq : 0 < a * t ^ 2 + 2 * b * t + 1) :
    IsAffineScaleODE n γ (a - b ^ 2) (alphaQuad a b) t := by
  have hq_ev : ∀ᶠ τ in 𝓝 t, 0 < a * τ ^ 2 + 2 * b * τ + 1 :=
    (show ContinuousAt (fun τ ↦ a * τ ^ 2 + 2 * b * τ + 1) t by fun_prop).eventually
      (isOpen_Ioi.mem_nhds hq)
  have hderiv_ev : deriv (alphaQuad a b) =ᶠ[𝓝 t] fun τ ↦ (a * τ + b) / alphaQuad a b τ :=
    hq_ev.mono fun τ hτ ↦ (hasDerivAt_alphaQuad hτ).deriv
  rw [isAffineScaleODE_iff, Filter.EventuallyEq.deriv_eq hderiv_ev]
  have hnum : HasDerivAt (fun τ ↦ a * τ + b) a t := by
    simpa using ((hasDerivAt_id' t).const_mul a).fun_add (hasDerivAt_const t b)
  have hden : HasDerivAt (alphaQuad a b) ((a * t + b) / alphaQuad a b t) t :=
    hasDerivAt_alphaQuad hq
  have hα_pos : 0 < alphaQuad a b t := Real.sqrt_pos.mpr hq
  have hq' := hnum.fun_div hden hα_pos.ne'
  rw [hq'.deriv]
  have hαsq : (alphaQuad a b t) ^ 2 = a * t ^ 2 + 2 * b * t + 1 := Real.sq_sqrt hq.le
  have hexp : -(n : ℝ) * (γ - 1) - 1 = -(3 : ℝ) := by linarith
  rw [hexp, show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hα_pos.le, Real.rpow_natCast]
  field_simp [hα_pos.ne']
  have h1 : a * (alphaQuad a b t) ^ 2 - (a * t + b) ^ 2 = a - b ^ 2 := by
    rw [hαsq]; ring
  nlinarith [h1]

end NonzeroLambdaSetup

end Papers.arxiv_2604_22073

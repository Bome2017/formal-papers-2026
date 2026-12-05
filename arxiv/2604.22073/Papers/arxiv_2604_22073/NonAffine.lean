module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Kristian Jenssen, "Cumulative Euler
   flows", arXiv:2604.22073v1, https://arxiv.org/abs/2604.22073v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22073.AffineSetup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1-Dimensional Non-Affine Flows Exhibiting Accumulation

Formalization of Section 10 (`\label{non_affine}`, lines 1708–1814) of Helge Kristian Jenssen,
*Cumulative Euler flows* (`arXiv:2604.22073v1`).

We formalize the spatially constant Jacobian radial ansatz $R(t, s) = [\psi(t) + J(t)
s^n]^{1/n}$, its characterization and radial EOM, the complete repaired 1D classification, the
explicit non-affine family
(`\label{psi}`–`\label{non_aff_motns}`) with its generated 1D Euler flows (`IsRadialEulerFlow 1`)
and unbounded far-field speeds, global expansion ($b > 0$), finite-time blow-away ($b < 0$,
$\gamma \ge 2$), and finite-time total accumulation ($b < 0$, $1 < \gamma < 2$).

## Source correspondence

Corresponds to `Cumulative_Euler_flows.tex` (`arXiv:2604.22073v1`),
Section 10 (lines 1708–1814):
- `\label{jac_t_motn}`, `\label{jac_t_eom_1_d}`:
  `constJacMotion`, `constJacMotion_zero_psi`, `constJacMotion_init`,
  `radialJacobian_constJacMotion`, `constJac_motion_characterization`,
  `constJacMotion_isRadialEOM_iff`, `constJacMotion_eom_1d_iff`.
- Lines 1751–1767: `erratum_non_affine_dichotomy_counterexample`,
  `constJac_1d_classification_repaired`.
- `\label{psi}`, lines 1768–1798 and 1811–1813: `nonAffinePsi`,
  `nonAffineMotion`, `nonAffinePsi_zero`, `nonAffineMotion_init`, `nonAffineMotion_zero_lam`,
  `hasDerivAt_nonAffinePsi`, `nonAffinePsi_second_deriv`, `nonAffinePsi_add_linear_second_deriv`,
  `nonAffineMotion_solves_1d_eom`, `nonAffineMotion_isRadialEOM`, `nonAffineInv`, `nonAffineRho`,
  `nonAffineVel`, `nonAffinePressure`, `nonAffineMotion_generates_1d_euler`,
  `nonAffineMotion_unbounded_init_velocity`.
- Lines 1800–1809: `nonAffine_b_pos_global`, `nonAffine_b_neg_blow_away_gamma_ge_two`,
  `nonAffine_b_neg_accumulation_repaired`, `erratum_non_affine_rc_sign_counterexample`.

## Formalization Notes

- Line 1751 (Section 10): after `\label{jac_t_eom_1_d}`, the text states that either
  $\ddot{\psi} \equiv 0$ or $\ddot{J} \equiv 0$. In fact $J^\gamma \ddot{\psi} \equiv c_1$ and
  $J^\gamma \ddot{J} \equiv c_2$ can both be nonzero, giving a Galilean plus spatial translation
  of a 1D affine motion. Witnessed by `erratum_non_affine_dichotomy_counterexample` and repaired
  in `constJac_1d_classification_repaired`.
- Line 1807 (Section 10): for $b < 0$ and $1 < \gamma < 2$, the accumulation point as
  $t \uparrow t_c = -1/b$ is written $r_c := \frac{\lambda}{(\gamma - 1)(\gamma - 2)b^2}$ rather
  than $r_c := -\frac{\lambda}{(\gamma - 1)(\gamma - 2)b^2}$ (omitting the minus sign from $-1$
  in $[(1 + bt)^{2-\gamma} - 1]$). Witnessed by `erratum_non_affine_rc_sign_counterexample` and
  repaired in `nonAffine_b_neg_accumulation_repaired`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_22073

open CompressibleEuler Filter Topology

/-! ### Spatially constant Jacobian ansatz and radial EOM -/

section ConstJacAnsatz

/-- Radial motion with spatially constant Jacobian $J(t)$:
$R(t, s) = [\psi(t) + J(t) s^n]^{1/n}$. -/
def constJacMotion (n : ℕ) (ψ J : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (ψ t + J t * s ^ n) ^ ((n : ℝ)⁻¹)

theorem constJacMotion_def (n : ℕ) (ψ J : ℝ → ℝ) (t s : ℝ) :
    constJacMotion n ψ J t s = (ψ t + J t * s ^ n) ^ ((n : ℝ)⁻¹) := by rfl

/-- In dimension $n = 1$, the constant-Jacobian ansatz is $R(t, s) = \psi(t) + J(t) s$. -/
@[simp]
theorem constJacMotion_one (ψ J : ℝ → ℝ) (t s : ℝ) :
    constJacMotion 1 ψ J t s = ψ t + J t * s := by simp [constJacMotion_def]

/-- When $\psi \equiv 0$, `constJacMotion` reduces to the affine motion $J(t)^{1/n} s$
(Section 10, lines 1730–1731). -/
theorem constJacMotion_zero_psi {n : ℕ} (hn : 1 ≤ n) {J : ℝ → ℝ} {t s : ℝ}
    (hJ : 0 ≤ J t) (hs : 0 ≤ s) :
    constJacMotion n (fun _ ↦ 0) J t s = (J t) ^ ((n : ℝ)⁻¹) * s := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [constJacMotion_def, zero_add, Real.mul_rpow hJ (pow_nonneg hs n), ← Real.rpow_natCast s n,
    ← Real.rpow_mul hs, mul_inv_cancel₀ hn_ne, Real.rpow_one]

/-- Under $\psi(0) = 0$ and $J(0) = 1$, $R(0, s) = s$ for all $s \ge 0$. -/
theorem constJacMotion_init {n : ℕ} (hn : 1 ≤ n) {ψ J : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hψ0 : ψ 0 = 0) (hJ0 : J 0 = 1) :
    constJacMotion n ψ J 0 s = s := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [constJacMotion_def, hψ0, hJ0, zero_add, one_mul, ← Real.rpow_natCast s n,
    ← Real.rpow_mul hs, mul_inv_cancel₀ hn_ne, Real.rpow_one]

/-- The radial Jacobian of `constJacMotion n ψ J` equals $J(t)$ whenever $n \ge 1$, $s > 0$,
and $\psi(t) + J(t) s^n > 0$. -/
theorem radialJacobian_constJacMotion {n : ℕ} (hn : 1 ≤ n) {ψ J : ℝ → ℝ} {t s : ℝ}
    (hs : 0 < s) (hu : 0 < ψ t + J t * s ^ n) :
    radialJacobian n (constJacMotion n ψ J) t s = J t := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg : HasDerivAt (fun σ ↦ ψ t + J t * σ ^ n) (J t * ((n : ℝ) * s ^ (n - 1))) s := by
    simpa using (hasDerivAt_const s (ψ t)).fun_add (((hasDerivAt_id' s).fun_pow n).const_mul (J t))
  have hR : HasDerivAt (constJacMotion n ψ J t)
      (J t * ((n : ℝ) * s ^ (n - 1)) * (n : ℝ)⁻¹ * (ψ t + J t * s ^ n) ^ ((n : ℝ)⁻¹ - 1)) s := by
    rw [show constJacMotion n ψ J t = fun σ ↦ (ψ t + J t * σ ^ n) ^ ((n : ℝ)⁻¹) from
      funext (constJacMotion_def n ψ J t)]
    exact hg.rpow_const (p := (n : ℝ)⁻¹) (Or.inl hu.ne')
  rw [radialJacobian_def, hR.deriv, constJacMotion_def, div_pow,
    ← Real.rpow_natCast _ (n - 1), ← Real.rpow_mul hu.le]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn
  have hcomb : (ψ t + J t * s ^ n) ^ ((n : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ)) *
      (ψ t + J t * s ^ n) ^ ((n : ℝ)⁻¹ - 1) = 1 := by
    rw [← Real.rpow_add hu, hcast, show (n : ℝ)⁻¹ * ((n : ℝ) - 1) + ((n : ℝ)⁻¹ - 1) = 0 by
      field_simp [hn_ne]; ring, Real.rpow_zero]
  calc _ = J t * ((n : ℝ) * (n : ℝ)⁻¹) * (s ^ (n - 1) / s ^ (n - 1)) *
          ((ψ t + J t * s ^ n) ^ ((n : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ)) *
            (ψ t + J t * s ^ n) ^ ((n : ℝ)⁻¹ - 1)) := by ring
    _ = J t := by rw [mul_inv_cancel₀ hn_ne, div_self (pow_pos hs (n - 1)).ne', hcomb]; ring

/-- Converse characterization: if $n \ge 1$ and $R(t, \cdot)$ is positive
and differentiable on $(0, \infty)$ with `radialJacobian n R t s = J t`, then
$R(t, s) = [\psi_0 + J(t) s^n]^{1/n}$ for a constant $\psi_0 \in \mathbb{R}$. -/
theorem constJac_motion_characterization {n : ℕ} (hn : 1 ≤ n) {R : ℝ → ℝ → ℝ} {J : ℝ → ℝ}
    {t : ℝ} (hR_pos : ∀ s > 0, 0 < R t s)
    (hR_diff : ∀ s > 0, DifferentiableAt ℝ (R t) s)
    (hJ : ∀ s > 0, radialJacobian n R t s = J t) :
    ∃ ψ₀ : ℝ, ∀ s > 0, R t s = (ψ₀ + J t * s ^ n) ^ ((n : ℝ)⁻¹) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℝ → ℝ := fun σ ↦ (R t σ) ^ n - J t * σ ^ n
  have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 s := by
    intro s hs
    have hJs := hJ s hs
    rw [radialJacobian_def, div_pow] at hJs
    have hrel : (R t s) ^ (n - 1) * deriv (R t) s = J t * s ^ (n - 1) := by
      field_simp [(pow_pos hs (n - 1)).ne'] at hJs; linarith
    convert ((hR_diff s hs).hasDerivAt.fun_pow n).fun_sub
      (((hasDerivAt_id' s).fun_pow n).const_mul (J t)) using 1
    nlinarith [hrel]
  refine ⟨g 1, fun s hs ↦ ?_⟩
  have hbound := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun σ hσ ↦ (hg_deriv σ hσ).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hs
  have heq : g s = g 1 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound))
  have hpow : g 1 + J t * s ^ n = (R t s) ^ n := by simp only [g] at heq ⊢; linarith
  rw [hpow, ← Real.rpow_natCast (R t s) n, ← Real.rpow_mul (hR_pos s hs).le,
    mul_inv_cancel₀ hn_ne, Real.rpow_one]

/-- Radial equation of motion for the constant-Jacobian ansatz:
for $n \ge 1$, $s > 0$, $J(t) > 0$, $\psi(t) + J(t) s^n > 0$, $\bar{\rho}(s) \ne 0$, and smooth
$\psi, J, \bar{p}$, `IsRadialEOM` is equivalent to `\label{jac_t_eom}`. -/
theorem constJacMotion_isRadialEOM_iff {n : ℕ} (hn : 1 ≤ n) {γ t s : ℝ}
    {ρBar pBar ψ J : ℝ → ℝ}
    (hs : 0 < s) (hJ_pos : 0 < J t) (hu : 0 < ψ t + J t * s ^ n) (hρ : ρBar s ≠ 0)
    (hψ_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ ψ τ)
    (hJ_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ J τ)
    (hψ'_diff : DifferentiableAt ℝ (deriv ψ) t)
    (hJ'_diff : DifferentiableAt ℝ (deriv J) t)
    (hp_diff : DifferentiableAt ℝ pBar s) :
    IsRadialEOM n γ ρBar pBar (constJacMotion n ψ J) t s ↔
      (ψ t + J t * s ^ n) ^ (2 / (n : ℝ) - 3) *
        ((ψ t + J t * s ^ n) * (deriv (deriv ψ) t + deriv (deriv J) t * s ^ n) +
          (1 / (n : ℝ) - 1) * (deriv ψ t + deriv J t * s ^ n) ^ 2) =
        -(n : ℝ) * (J t) ^ (-γ) * (deriv pBar s / (s ^ (n - 1) * ρBar s)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let u : ℝ → ℝ := fun τ ↦ ψ τ + J τ * s ^ n
  have hu_ev : ∀ᶠ τ in 𝓝 t, 0 < u τ :=
    (hψ_ev.self_of_nhds.continuousAt.add
      (hJ_ev.self_of_nhds.continuousAt.mul continuousAt_const)).eventually (isOpen_Ioi.mem_nhds hu)
  have hvel_ev : (fun τ ↦ deriv (fun σ ↦ constJacMotion n ψ J σ s) τ) =ᶠ[𝓝 t]
      fun τ ↦ (n : ℝ)⁻¹ * (u τ) ^ ((n : ℝ)⁻¹ - 1) * (deriv ψ τ + deriv J τ * s ^ n) := by
    filter_upwards [hψ_ev, hJ_ev, hu_ev] with τ hψτ hJτ huτ
    have hud : HasDerivAt u (deriv ψ τ + deriv J τ * s ^ n) τ :=
      hψτ.hasDerivAt.fun_add (hJτ.hasDerivAt.mul_const (s ^ n))
    have hR : HasDerivAt (fun σ ↦ constJacMotion n ψ J σ s)
        ((n : ℝ)⁻¹ * (u τ) ^ ((n : ℝ)⁻¹ - 1) * (deriv ψ τ + deriv J τ * s ^ n)) τ := by
      rw [show (fun σ ↦ constJacMotion n ψ J σ s) = fun σ ↦ (u σ) ^ ((n : ℝ)⁻¹) from
        funext fun σ ↦ constJacMotion_def n ψ J σ s]
      convert hud.rpow_const (p := (n : ℝ)⁻¹) (Or.inl huτ.ne') using 1; ring
    exact hR.deriv
  set A : ℝ := u t * (deriv (deriv ψ) t + deriv (deriv J) t * s ^ n) +
    (1 / (n : ℝ) - 1) * (deriv ψ t + deriv J t * s ^ n) ^ 2
  have hacc : deriv (fun τ ↦ deriv (fun σ ↦ constJacMotion n ψ J σ s) τ) t =
      (n : ℝ)⁻¹ * (u t) ^ ((n : ℝ)⁻¹ - 2) * A := by
    rw [Filter.EventuallyEq.deriv_eq hvel_ev]
    have hud : HasDerivAt u (deriv ψ t + deriv J t * s ^ n) t :=
      hψ_ev.self_of_nhds.hasDerivAt.fun_add (hJ_ev.self_of_nhds.hasDerivAt.mul_const (s ^ n))
    have hup : HasDerivAt (fun τ ↦ (n : ℝ)⁻¹ * (u τ) ^ ((n : ℝ)⁻¹ - 1))
        ((n : ℝ)⁻¹ * (((n : ℝ)⁻¹ - 1) * (u t) ^ ((n : ℝ)⁻¹ - 2) *
          (deriv ψ t + deriv J t * s ^ n))) t := by
      convert (hud.rpow_const (p := (n : ℝ)⁻¹ - 1) (Or.inl hu.ne')).const_mul (n : ℝ)⁻¹ using 1
      rw [show (n : ℝ)⁻¹ - 1 - 1 = (n : ℝ)⁻¹ - 2 by ring]; ring
    rw [(hup.fun_mul (hψ'_diff.hasDerivAt.fun_add (hJ'_diff.hasDerivAt.mul_const (s ^ n)))).deriv]
    have hpow1 : (u t) ^ ((n : ℝ)⁻¹ - 1) = (u t) ^ ((n : ℝ)⁻¹ - 2) * u t := by
      rw [← Real.rpow_add_one hu.ne']; congr 1; ring
    rw [hpow1]; simp only [A, one_div]; ring
  have hspat_ev : (fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
        (deriv (constJacMotion n ψ J t) σ * (constJacMotion n ψ J t σ) ^ (n - 1)) ^ γ) =ᶠ[𝓝 s]
      fun σ ↦ (J t) ^ (-γ) * pBar σ := by
    have hu_s_ev : ∀ᶠ σ in 𝓝 s, 0 < ψ t + J t * σ ^ n :=
      (show ContinuousAt (fun σ ↦ ψ t + J t * σ ^ n) s by fun_prop).eventually
        (isOpen_Ioi.mem_nhds hu)
    filter_upwards [isOpen_Ioi.mem_nhds hs, hu_s_ev] with σ hσ huσ
    have hjac := radialJacobian_constJacMotion hn hσ huσ
    rw [radialJacobian_def, div_pow] at hjac
    have hσn_pos : 0 < σ ^ (n - 1) := pow_pos hσ (n - 1)
    have hprod : deriv (constJacMotion n ψ J t) σ * (constJacMotion n ψ J t σ) ^ (n - 1) =
        J t * σ ^ (n - 1) := by field_simp [hσn_pos.ne'] at hjac; linarith
    rw [hprod, Real.mul_rpow hJ_pos.le hσn_pos.le, ← Real.rpow_natCast σ (n - 1),
      ← Real.rpow_mul hσ.le, Real.rpow_neg hJ_pos.le]
    field_simp [(Real.rpow_pos_of_pos hσ _).ne', (Real.rpow_pos_of_pos hJ_pos _).ne']
  have hspat_deriv : deriv (fun σ ↦ σ ^ (((n - 1 : ℕ) : ℝ) * γ) * pBar σ /
      (deriv (constJacMotion n ψ J t) σ * (constJacMotion n ψ J t σ) ^ (n - 1)) ^ γ) s =
      (J t) ^ (-γ) * deriv pBar s := by
    rw [Filter.EventuallyEq.deriv_eq hspat_ev]
    exact (hp_diff.hasDerivAt.const_mul ((J t) ^ (-γ))).deriv
  rw [isRadialEOM_iff, hacc, hspat_deriv, constJacMotion_def, div_pow]
  have hfac_pos : 0 < (n : ℝ) * (u t) ^ ((n : ℝ)⁻¹ - 1) :=
    mul_pos hn_pos (Real.rpow_pos_of_pos hu _)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn
  have hlhs_mul : ((n : ℝ) * (u t) ^ ((n : ℝ)⁻¹ - 1)) *
      ((n : ℝ)⁻¹ * (u t) ^ ((n : ℝ)⁻¹ - 2) * A) = (u t) ^ (2 / (n : ℝ) - 3) * A := by
    have hpow : (u t) ^ ((n : ℝ)⁻¹ - 1) * (u t) ^ ((n : ℝ)⁻¹ - 2) = (u t) ^ (2 / (n : ℝ) - 3) := by
      rw [← Real.rpow_add hu]; congr 1; rw [div_eq_mul_inv]; ring
    calc _ = ((n : ℝ) * (n : ℝ)⁻¹) *
            ((u t) ^ ((n : ℝ)⁻¹ - 1) * (u t) ^ ((n : ℝ)⁻¹ - 2)) * A := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn_ne, one_mul, hpow]
  have hrhs_mul : ((n : ℝ) * (u t) ^ ((n : ℝ)⁻¹ - 1)) *
      (-(ρBar s)⁻¹ * (((u t) ^ ((n : ℝ)⁻¹)) ^ (n - 1) / s ^ (n - 1)) *
        ((J t) ^ (-γ) * deriv pBar s)) =
      -(n : ℝ) * (J t) ^ (-γ) * (deriv pBar s / (s ^ (n - 1) * ρBar s)) := by
    rw [← Real.rpow_natCast _ (n - 1), ← Real.rpow_mul hu.le]
    have hpow : (u t) ^ ((n : ℝ)⁻¹ - 1) * (u t) ^ ((n : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hu, hcast, show (n : ℝ)⁻¹ - 1 + (n : ℝ)⁻¹ * ((n : ℝ) - 1) = 0 by
        field_simp [hn_ne]; ring, Real.rpow_zero]
    calc _ = -(n : ℝ) * (J t) ^ (-γ) *
            ((u t) ^ ((n : ℝ)⁻¹ - 1) * (u t) ^ ((n : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ))) *
            ((ρBar s)⁻¹ * (deriv pBar s / s ^ (n - 1))) := by ring
      _ = _ := by rw [hpow, mul_one]; field_simp [hρ, (pow_pos hs (n - 1)).ne']
  constructor
  · intro h; have hm := congrArg (((n : ℝ) * (u t) ^ ((n : ℝ)⁻¹ - 1)) * ·) h
    rwa [hlhs_mul, hrhs_mul] at hm
  · intro h; apply mul_left_cancel₀ hfac_pos.ne'; rwa [hlhs_mul, hrhs_mul]

/-- 1-dimensional specialization of `\label{jac_t_eom}`: for $n = 1$,
$J(t) > 0$, smooth $\psi, J, \bar{p}$, and any $s \in \mathbb{R}$, `IsRadialEOM 1` reduces to
$\ddot{\psi}(t) + \ddot{J}(t) s = -J(t)^{-\gamma} \bar{p}'(s) / \bar{\rho}(s)$. -/
theorem constJacMotion_eom_1d_iff {γ t s : ℝ} {ρBar pBar ψ J : ℝ → ℝ}
    (hJ_pos : 0 < J t)
    (hψ_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ ψ τ)
    (hJ_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ J τ)
    (hψ'_diff : DifferentiableAt ℝ (deriv ψ) t)
    (hJ'_diff : DifferentiableAt ℝ (deriv J) t)
    (hp_diff : DifferentiableAt ℝ pBar s) :
    IsRadialEOM 1 γ ρBar pBar (constJacMotion 1 ψ J) t s ↔
      deriv (deriv ψ) t + deriv (deriv J) t * s = -(J t) ^ (-γ) * (deriv pBar s / ρBar s) := by
  have hvel_ev : (fun τ ↦ deriv (fun σ ↦ constJacMotion 1 ψ J σ s) τ) =ᶠ[𝓝 t]
      fun τ ↦ deriv ψ τ + deriv J τ * s := by
    filter_upwards [hψ_ev, hJ_ev] with τ hψτ hJτ
    rw [show (fun σ ↦ constJacMotion 1 ψ J σ s) = fun σ ↦ ψ σ + J σ * s from
      funext fun σ ↦ constJacMotion_one ψ J σ s]
    exact (hψτ.hasDerivAt.fun_add (hJτ.hasDerivAt.mul_const s)).deriv
  have hacc : deriv (fun τ ↦ deriv (fun σ ↦ constJacMotion 1 ψ J σ s) τ) t =
      deriv (deriv ψ) t + deriv (deriv J) t * s := by
    rw [Filter.EventuallyEq.deriv_eq hvel_ev]
    exact (hψ'_diff.hasDerivAt.fun_add (hJ'_diff.hasDerivAt.mul_const s)).deriv
  have hRs : ∀ σ : ℝ, deriv (constJacMotion 1 ψ J t) σ = J t := fun σ ↦ by
    rw [show constJacMotion 1 ψ J t = fun ξ ↦ ψ t + J t * ξ from
      funext (constJacMotion_one ψ J t)]
    have h : HasDerivAt (fun ξ ↦ ψ t + J t * ξ) (J t) σ := by
      simpa using (hasDerivAt_const σ (ψ t)).fun_add ((hasDerivAt_id' σ).const_mul (J t))
    exact h.deriv
  have hspat : deriv (fun σ ↦ σ ^ (((1 - 1 : ℕ) : ℝ) * γ) * pBar σ /
      (deriv (constJacMotion 1 ψ J t) σ * (constJacMotion 1 ψ J t σ) ^ (1 - 1)) ^ γ) s =
      (J t) ^ (-γ) * deriv pBar s := by
    rw [show (fun σ ↦ σ ^ (((1 - 1 : ℕ) : ℝ) * γ) * pBar σ /
        (deriv (constJacMotion 1 ψ J t) σ * (constJacMotion 1 ψ J t σ) ^ (1 - 1)) ^ γ) =
        fun σ ↦ (J t) ^ (-γ) * pBar σ from
      funext fun σ ↦ by rw [hRs σ]; simp [Real.rpow_neg hJ_pos.le, div_eq_mul_inv, mul_comm]]
    exact (hp_diff.hasDerivAt.const_mul ((J t) ^ (-γ))).deriv
  rw [isRadialEOM_iff, hacc, hspat]
  simp only [Nat.sub_self, pow_zero, mul_one, div_eq_mul_inv]
  constructor <;> intro h <;> linarith

end ConstJacAnsatz

/-! ### Counterexample to the literal dichotomy (line 1751) and complete 1D classification -/

section OneDClassification

/-- Counterexample to the literal dichotomy $\ddot{\psi} \equiv 0 \lor \ddot{J} \equiv 0$ stated
at line 1751 of Section 10: with $\gamma = 3$, $J(t) = \sqrt{1 - 2t}$,
$\psi(t) = \sqrt{1 - 2t} - 1$, $\bar{\rho}(s) = 1$, and $\bar{p}(s) = 1 + s + s^2 / 2$, all
initial and positivity conditions hold, $(\psi, J)$ solves `\label{jac_t_eom_1_d}` and
`IsRadialEOM 1` for all $t < 1/2$ and $s \in \mathbb{R}$, yet
$\ddot{\psi}(0) = \ddot{J}(0) = -1 \ne 0$. -/
theorem erratum_non_affine_dichotomy_counterexample :
    let J : ℝ → ℝ := fun t ↦ Real.sqrt (1 - 2 * t)
    let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (1 - 2 * t) - 1
    let ρBar : ℝ → ℝ := fun _ ↦ 1
    let pBar : ℝ → ℝ := fun s ↦ 1 + s + s ^ 2 / 2
    ψ 0 = 0 ∧ J 0 = 1 ∧ (∀ s, 0 < ρBar s ∧ 0 < pBar s) ∧
      (∀ t < (1 / 2 : ℝ), ∀ s : ℝ,
        IsRadialEOM 1 3 ρBar pBar (constJacMotion 1 ψ J) t s ∧
          deriv (deriv ψ) t + deriv (deriv J) t * s =
            -(J t) ^ (-(3 : ℝ)) * (deriv pBar s / ρBar s)) ∧
      deriv (deriv ψ) 0 ≠ 0 ∧ deriv (deriv J) 0 ≠ 0 := by
  intro J ψ ρBar pBar
  have hJ_d1 : ∀ t < (1 / 2 : ℝ), HasDerivAt J (-(J t)⁻¹) t := fun t ht ↦ by
    have hpos : 0 < 1 - 2 * t := by linarith
    have hlin : HasDerivAt (fun τ ↦ 1 - 2 * τ) (-2) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul (2 : ℝ))
    convert hlin.sqrt hpos.ne' using 1
    simp only [J]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
  have hJ_d2 : ∀ t < (1 / 2 : ℝ), HasDerivAt (deriv J) (-(J t) ^ (-(3 : ℝ))) t := fun t ht ↦ by
    have hJpos : 0 < J t := Real.sqrt_pos.mpr (by linarith)
    have hlt : ∀ᶠ τ in 𝓝 t, τ < 1 / 2 := Iio_mem_nhds ht
    have hinv : HasDerivAt (fun τ ↦ -(J τ)⁻¹) (-(J t) ^ (-(3 : ℝ))) t := by
      convert ((hJ_d1 t ht).inv hJpos.ne').neg using 1
      rw [show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hJpos.le, Real.rpow_natCast]
      field_simp [hJpos.ne']
    exact hinv.congr_of_eventuallyEq (hlt.mono fun τ hτ ↦ (hJ_d1 τ hτ).deriv)
  have hψ_d1 : ∀ t < (1 / 2 : ℝ), HasDerivAt ψ (-(J t)⁻¹) t := fun t ht ↦ by
    simpa [ψ] using (hJ_d1 t ht).sub_const (1 : ℝ)
  have hψ_d2 : ∀ t < (1 / 2 : ℝ), HasDerivAt (deriv ψ) (-(J t) ^ (-(3 : ℝ))) t := fun t ht ↦ by
    have hlt : ∀ᶠ τ in 𝓝 t, τ < 1 / 2 := Iio_mem_nhds ht
    exact (hJ_d2 t ht).congr_of_eventuallyEq
      (hlt.mono fun τ hτ ↦ by rw [(hψ_d1 τ hτ).deriv, (hJ_d1 τ hτ).deriv])
  have hp_d : ∀ s : ℝ, HasDerivAt pBar (1 + s) s := fun s ↦ by
    have h1 : HasDerivAt (fun σ : ℝ ↦ 1 + σ) 1 s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)
    have h2 : HasDerivAt (fun σ : ℝ ↦ σ ^ 2 / 2) s s := by
      convert ((hasDerivAt_id' s).fun_pow 2).div_const (2 : ℝ) using 1; ring
    exact h1.fun_add h2
  have h0_lt : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨by simp [ψ], by simp [J], fun s ↦ ⟨by norm_num [ρBar], by
    simp only [pBar]; nlinarith [sq_nonneg (s + 1)]⟩, ?_,
    by rw [(hψ_d2 0 h0_lt).deriv]; simp [J], by rw [(hJ_d2 0 h0_lt).deriv]; simp [J]⟩
  intro t ht s
  have hJpos : 0 < J t := Real.sqrt_pos.mpr (by linarith)
  have hlt : ∀ᶠ τ in 𝓝 t, τ < 1 / 2 := Iio_mem_nhds ht
  have heq : deriv (deriv ψ) t + deriv (deriv J) t * s =
      -(J t) ^ (-(3 : ℝ)) * (deriv pBar s / ρBar s) := by
    rw [(hψ_d2 t ht).deriv, (hJ_d2 t ht).deriv, (hp_d s).deriv]; simp only [ρBar, div_one]; ring
  refine ⟨?_, heq⟩
  rw [constJacMotion_eom_1d_iff hJpos (hlt.mono fun τ hτ ↦ (hψ_d1 τ hτ).differentiableAt)
    (hlt.mono fun τ hτ ↦ (hJ_d1 τ hτ).differentiableAt)
    (hψ_d2 t ht).differentiableAt (hJ_d2 t ht).differentiableAt (hp_d s).differentiableAt]
  exact heq

/-- Complete repaired classification of 1-dimensional constant-Jacobian solutions to
`\label{jac_t_eom_1_d}` on a convex time interval $I \ni 0$ with $\psi(0) = 0$, $J(0) = 1$,
and $J > 0$ on $I$: there exist constants $c_1, c_2 \in \mathbb{R}$ such that
$J^\gamma \ddot{\psi} \equiv c_1$, $J^\gamma \ddot{J} \equiv c_2$, and $q(s) = -(c_1 + c_2 s)$.
If $c_2 \ne 0$, the motion is a Galilean plus spatial translation of a 1D affine motion solving
`IsAffineScaleODE 1 γ c₂ J`; if $c_2 = 0$, then $J(t) = 1 + bt$ and
$\ddot{\psi}(t) = c_1 (1 + bt)^{-\gamma}$. -/
theorem constJac_1d_classification_repaired {γ s₀ s₁ : ℝ} {I : Set ℝ}
    {ψ J q : ℝ → ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hψ0 : ψ 0 = 0) (hJ0 : J 0 = 1) (hs : s₀ < s₁)
    (hJ_pos : ∀ t ∈ I, 0 < J t)
    (hψ_diff : ∀ t ∈ I, DifferentiableAt ℝ ψ t)
    (hψ'_diff : ∀ t ∈ I, DifferentiableAt ℝ (deriv ψ) t)
    (hJ_diff : ∀ t ∈ I, DifferentiableAt ℝ J t)
    (hJ'_diff : ∀ t ∈ I, DifferentiableAt ℝ (deriv J) t)
    (heom : ∀ t ∈ I, ∀ s ∈ Set.Icc s₀ s₁,
      deriv (deriv ψ) t + deriv (deriv J) t * s = -(J t) ^ (-γ) * q s) :
    ∃ c₁ c₂ : ℝ,
      (∀ t ∈ I, (J t) ^ γ * deriv (deriv ψ) t = c₁ ∧
        (J t) ^ γ * deriv (deriv J) t = c₂) ∧
      (∀ s ∈ Set.Icc s₀ s₁, q s = -(c₁ + c₂ * s)) ∧
      (c₂ ≠ 0 → ∃ k : ℝ,
        (∀ t ∈ I, IsAffineScaleODE 1 γ c₂ J t) ∧
        ∀ t ∈ I, ∀ s : ℝ, ψ t + J t * s = -(c₁ / c₂) + k * t + J t * (s + c₁ / c₂)) ∧
      (c₂ = 0 → ∃ b : ℝ,
        ∀ t ∈ I, J t = 1 + b * t ∧ deriv (deriv ψ) t = c₁ * (1 + b * t) ^ (-γ)) := by
  have hsep : ∀ t ∈ I, ∀ s ∈ Set.Icc s₀ s₁,
      (J t) ^ γ * deriv (deriv ψ) t + (J t) ^ γ * deriv (deriv J) t * s = -q s := by
    intro t ht s hs_mem
    have h := congrArg ((J t) ^ γ * ·) (heom t ht s hs_mem)
    have hcancel : (J t) ^ γ * (J t) ^ (-γ) = 1 := by
      rw [← Real.rpow_add (hJ_pos t ht), add_neg_cancel, Real.rpow_zero]
    have hrhs : (J t) ^ γ * (-(J t) ^ (-γ) * q s) = -q s := by
      calc _ = -((J t) ^ γ * (J t) ^ (-γ)) * q s := by ring
        _ = -q s := by rw [hcancel]; ring
    linarith
  let c₂ : ℝ := -(q s₁ - q s₀) / (s₁ - s₀)
  let c₁ : ℝ := -q s₀ - c₂ * s₀
  have hc : ∀ t ∈ I, (J t) ^ γ * deriv (deriv ψ) t = c₁ ∧
      (J t) ^ γ * deriv (deriv J) t = c₂ := fun t ht ↦ by
    have h0' := hsep t ht s₀ ⟨le_rfl, hs.le⟩
    have h1' := hsep t ht s₁ ⟨hs.le, le_rfl⟩
    have hc₂ : (J t) ^ γ * deriv (deriv J) t = c₂ :=
      eq_div_of_mul_eq (sub_ne_zero.mpr hs.ne') (by linarith)
    exact ⟨by simp only [c₁]; rw [hc₂] at h0'; linarith, hc₂⟩
  have hq : ∀ s ∈ Set.Icc s₀ s₁, q s = -(c₁ + c₂ * s) := fun s hs_mem ↦ by
    have h := hsep 0 h0 s hs_mem; obtain ⟨h1, h2⟩ := hc 0 h0; rw [h1, h2] at h; linarith
  have hconst : ∀ {f : ℝ → ℝ}, (∀ t ∈ I, HasDerivAt f 0 t) → ∀ t ∈ I, f t = f 0 := by
    intro f hf t ht
    have hbound := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun τ hτ ↦ (hf τ hτ).hasDerivWithinAt) (fun _ _ ↦ by simp) h0 ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound))
  refine ⟨c₁, c₂, hc, hq, ?_, ?_⟩
  · intro hc₂_ne
    have hJ_ode : ∀ t ∈ I, IsAffineScaleODE 1 γ c₂ J t := fun t ht ↦ by
      rw [isAffineScaleODE_iff, Nat.cast_one, show -(1 : ℝ) * (γ - 1) - 1 = -γ by ring,
        Real.rpow_neg (hJ_pos t ht).le]
      have h2 := (hc t ht).2
      field_simp [(Real.rpow_pos_of_pos (hJ_pos t ht) γ).ne']; linarith
    have hratio : ∀ t ∈ I, deriv (deriv ψ) t = (c₁ / c₂) * deriv (deriv J) t := fun t ht ↦ by
      obtain ⟨h1, h2⟩ := hc t ht
      apply mul_left_cancel₀ (Real.rpow_pos_of_pos (hJ_pos t ht) γ).ne'
      calc (J t) ^ γ * deriv (deriv ψ) t = c₁ := h1
        _ = (c₁ / c₂) * c₂ := by field_simp [hc₂_ne]
        _ = (c₁ / c₂) * ((J t) ^ γ * deriv (deriv J) t) := by rw [h2]
        _ = _ := by ring
    let g₁ : ℝ → ℝ := fun t ↦ deriv ψ t - (c₁ / c₂) * deriv J t
    have hg₁_eq : ∀ t ∈ I, g₁ t = g₁ 0 := hconst fun t ht ↦ by
      convert (hψ'_diff t ht).hasDerivAt.fun_sub
        ((hJ'_diff t ht).hasDerivAt.const_mul (c₁ / c₂)) using 1
      rw [hratio t ht, sub_self]
    refine ⟨g₁ 0, hJ_ode, ?_⟩
    let g₂ : ℝ → ℝ := fun t ↦ ψ t - (c₁ / c₂) * J t - g₁ 0 * t
    have hg₂_eq : ∀ t ∈ I, g₂ t = g₂ 0 := hconst fun t ht ↦ by
      have hd1 := (hψ_diff t ht).hasDerivAt.fun_sub ((hJ_diff t ht).hasDerivAt.const_mul (c₁ / c₂))
      have hd2 : HasDerivAt (fun τ ↦ g₁ 0 * τ) (g₁ 0) t := by
        simpa using (hasDerivAt_id' t).const_mul (g₁ 0)
      convert hd1.fun_sub hd2 using 1
      have h1 := hg₁_eq t ht; simp only [g₁] at h1; linarith
    intro t ht s
    have h2 := hg₂_eq t ht; simp only [g₂, hψ0, hJ0, mul_one, mul_zero, sub_zero] at h2; linarith
  · intro hc₂_zero
    have hJ''_zero : ∀ t ∈ I, deriv (deriv J) t = 0 := fun t ht ↦ by
      have h2 := (hc t ht).2; rw [hc₂_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left (Real.rpow_pos_of_pos (hJ_pos t ht) γ).ne'
    have hJ'_const : ∀ t ∈ I, deriv J t = deriv J 0 := hconst fun t ht ↦ by
      have hd := (hJ'_diff t ht).hasDerivAt; rwa [hJ''_zero t ht] at hd
    let b : ℝ := deriv J 0
    have hg_const : ∀ t ∈ I, J t - b * t = J 0 - b * 0 := hconst fun t ht ↦ by
      have hd2 : HasDerivAt (fun τ ↦ b * τ) b t := by simpa using (hasDerivAt_id' t).const_mul b
      convert (hJ_diff t ht).hasDerivAt.fun_sub hd2 using 1
      rw [hJ'_const t ht]; simp [b]
    refine ⟨b, fun t ht ↦ ?_⟩
    have hJt_eq : J t = 1 + b * t := by have h := hg_const t ht; rw [hJ0] at h; linarith
    refine ⟨hJt_eq, ?_⟩
    have hJt := hJ_pos t ht; have h1 := (hc t ht).1
    rw [← hJt_eq, Real.rpow_neg hJt.le]
    field_simp [(Real.rpow_pos_of_pos hJt γ).ne']; linarith

end OneDClassification

/-! ### Explicit 1D non-affine motions and Eulerian flow verification -/

section ExplicitNonAffine

/-- The non-affine shift function $\psi(t)$ (`\label{psi}` with Galilean term $k = 0$):
$-\frac{\lambda}{b^2}\log(1 + bt)$ for $\gamma = 2$, and
$\frac{\lambda}{(\gamma - 1)(\gamma - 2)b^2}[(1 + bt)^{2 - \gamma} - 1]$ for $\gamma \ne 2$. -/
def nonAffinePsi (γ lam b t : ℝ) : ℝ :=
  if γ = 2 then -(lam / b ^ 2) * Real.log (1 + b * t)
  else lam / ((γ - 1) * (γ - 2) * b ^ 2) * ((1 + b * t) ^ (2 - γ) - 1)

theorem nonAffinePsi_def (γ lam b t : ℝ) :
    nonAffinePsi γ lam b t =
      if γ = 2 then -(lam / b ^ 2) * Real.log (1 + b * t)
      else lam / ((γ - 1) * (γ - 2) * b ^ 2) * ((1 + b * t) ^ (2 - γ) - 1) := by rfl

/-- Explicit 1D non-affine motion $R(t, s) = \psi(t) + (1 + bt) s$. -/
def nonAffineMotion (γ lam b t s : ℝ) : ℝ :=
  nonAffinePsi γ lam b t + (1 + b * t) * s

theorem nonAffineMotion_def (γ lam b t s : ℝ) :
    nonAffineMotion γ lam b t s = nonAffinePsi γ lam b t + (1 + b * t) * s := by rfl

/-- `nonAffineMotion` is the $n = 1$ instance of `constJacMotion` with $J(t) = 1 + bt$. -/
theorem nonAffineMotion_eq_constJacMotion (γ lam b t s : ℝ) :
    nonAffineMotion γ lam b t s =
      constJacMotion 1 (nonAffinePsi γ lam b) (fun τ ↦ 1 + b * τ) t s := by
  simp [nonAffineMotion_def]

/-- Initial condition $\psi(0) = 0$. -/
@[simp]
theorem nonAffinePsi_zero (γ lam b : ℝ) : nonAffinePsi γ lam b 0 = 0 := by
  rw [nonAffinePsi_def]; split_ifs <;> simp

/-- Initial labeling $R(0, s) = s$ for `nonAffineMotion`. -/
@[simp]
theorem nonAffineMotion_init (γ lam b s : ℝ) : nonAffineMotion γ lam b 0 s = s := by
  simp [nonAffineMotion_def]

/-- When $\lambda = 0$, `nonAffineMotion` reduces to $(1 + bt) s$ (Section 10, line 1793). -/
theorem nonAffineMotion_zero_lam (γ b t s : ℝ) :
    nonAffineMotion γ 0 b t s = (1 + b * t) * s := by
  rw [nonAffineMotion_def, nonAffinePsi_def]; split_ifs <;> simp

private theorem hasDerivAt_one_add_mul (b t : ℝ) : HasDerivAt (fun τ ↦ 1 + b * τ) b t := by
  simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul b)

/-- Unified first time derivative of `nonAffinePsi` for all $\gamma > 1$ (covering both
$\gamma = 2$ and $\gamma \ne 2$):
$\dot{\psi}(t) = -\frac{\lambda}{(\gamma - 1)b}(1 + bt)^{1 - \gamma}$. -/
theorem hasDerivAt_nonAffinePsi {γ lam b t : ℝ} (hγ : 1 < γ) (hb : b ≠ 0) (hbt : 0 < 1 + b * t) :
    HasDerivAt (nonAffinePsi γ lam b)
      (-(lam / ((γ - 1) * b)) * (1 + b * t) ^ (1 - γ)) t := by
  have hlin := hasDerivAt_one_add_mul b t
  by_cases hγ2 : γ = 2
  · subst hγ2
    rw [show nonAffinePsi 2 lam b = fun τ ↦ -(lam / b ^ 2) * Real.log (1 + b * τ) from
      funext fun τ ↦ by simp [nonAffinePsi_def]]
    convert (hlin.log hbt.ne').const_mul (-(lam / b ^ 2)) using 1
    rw [show (1 : ℝ) - 2 = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hbt.le, Real.rpow_natCast,
      pow_one]
    field_simp [hb, hbt.ne']; ring
  · rw [show nonAffinePsi γ lam b =
        fun τ ↦ lam / ((γ - 1) * (γ - 2) * b ^ 2) * ((1 + b * τ) ^ (2 - γ) - 1) from
      funext fun τ ↦ by simp [nonAffinePsi_def, hγ2]]
    convert ((hlin.rpow_const (p := 2 - γ) (Or.inl hbt.ne')).sub_const (1 : ℝ)).const_mul
      (lam / ((γ - 1) * (γ - 2) * b ^ 2)) using 1
    have hγ1 : γ - 1 ≠ 0 := by linarith
    have hγ2' : γ - 2 ≠ 0 := sub_ne_zero.mpr hγ2
    rw [show (2 - γ) - 1 = 1 - γ by ring]; field_simp [hγ1, hγ2', hb]; ring

private theorem hasDerivAt_deriv_nonAffinePsi {γ lam b t : ℝ} (hγ : 1 < γ) (hb : b ≠ 0)
    (hbt : 0 < 1 + b * t) :
    HasDerivAt (deriv (nonAffinePsi γ lam b)) (lam / (1 + b * t) ^ γ) t := by
  have hbt_ev : ∀ᶠ τ in 𝓝 t, 0 < 1 + b * τ :=
    (show ContinuousAt (fun τ ↦ 1 + b * τ) t by fun_prop).eventually (isOpen_Ioi.mem_nhds hbt)
  have hd_ev : deriv (nonAffinePsi γ lam b) =ᶠ[𝓝 t]
      fun τ ↦ -(lam / ((γ - 1) * b)) * (1 + b * τ) ^ (1 - γ) :=
    hbt_ev.mono fun τ hτ ↦ (hasDerivAt_nonAffinePsi hγ hb hτ).deriv
  have h2 : HasDerivAt (fun τ ↦ -(lam / ((γ - 1) * b)) * (1 + b * τ) ^ (1 - γ))
      (lam / (1 + b * t) ^ γ) t := by
    convert ((hasDerivAt_one_add_mul b t).rpow_const (p := 1 - γ) (Or.inl hbt.ne')).const_mul
      (-(lam / ((γ - 1) * b))) using 1
    have hγ1 : γ - 1 ≠ 0 := by linarith
    rw [show (1 - γ) - 1 = -γ by ring, Real.rpow_neg hbt.le]
    field_simp [hγ1, hb, (Real.rpow_pos_of_pos hbt γ).ne']; ring
  exact h2.congr_of_eventuallyEq hd_ev

/-- Second time derivative of `nonAffinePsi`: for $\gamma > 1$, $b \ne 0$, and
$1 + bt > 0$ (both $\gamma = 2$ and $\gamma \ne 2$),
$\ddot{\psi}(t) = \frac{\lambda}{(1 + bt)^\gamma}$. -/
theorem nonAffinePsi_second_deriv {γ lam b t : ℝ} (hγ : 1 < γ) (hb : b ≠ 0)
    (hbt : 0 < 1 + b * t) :
    deriv (deriv (nonAffinePsi γ lam b)) t = lam / (1 + b * t) ^ γ :=
  (hasDerivAt_deriv_nonAffinePsi hγ hb hbt).deriv

/-- Adding any Galilean drift $k t$ to `nonAffinePsi` leaves the second
derivative $\lambda / (1 + bt)^\gamma$ unchanged. -/
theorem nonAffinePsi_add_linear_second_deriv {γ lam b k t : ℝ} (hγ : 1 < γ) (hb : b ≠ 0)
    (hbt : 0 < 1 + b * t) :
    deriv (deriv (fun τ ↦ k * τ + nonAffinePsi γ lam b τ)) t = lam / (1 + b * t) ^ γ := by
  have hbt_ev : ∀ᶠ τ in 𝓝 t, 0 < 1 + b * τ :=
    (show ContinuousAt (fun τ ↦ 1 + b * τ) t by fun_prop).eventually (isOpen_Ioi.mem_nhds hbt)
  have hd1_ev : deriv (fun τ ↦ k * τ + nonAffinePsi γ lam b τ) =ᶠ[𝓝 t]
      fun τ ↦ k + deriv (nonAffinePsi γ lam b) τ := by
    filter_upwards [hbt_ev] with τ hτ
    have hk : HasDerivAt (fun σ ↦ k * σ) k τ := by simpa using (hasDerivAt_id' τ).const_mul k
    have hψ := hasDerivAt_nonAffinePsi (lam := lam) hγ hb hτ
    rw [(hk.fun_add hψ).deriv, hψ.deriv]
  rw [Filter.EventuallyEq.deriv_eq hd1_ev,
    ((hasDerivAt_const t k).fun_add (hasDerivAt_deriv_nonAffinePsi hγ hb hbt)).deriv, zero_add]

/-- For $\gamma > 1$, $b \ne 0$, $1 + bt > 0$, and $\bar{p}'(s) / \bar{\rho}(s) = -\lambda$,
`nonAffineMotion` solves the 1D constant-Jacobian equation of motion. -/
theorem nonAffineMotion_solves_1d_eom {γ lam b t s : ℝ} {ρBar pBar : ℝ → ℝ}
    (hγ : 1 < γ) (hb : b ≠ 0) (hbt : 0 < 1 + b * t) (hrel : deriv pBar s / ρBar s = -lam) :
    deriv (deriv (nonAffinePsi γ lam b)) t + deriv (deriv (fun τ ↦ 1 + b * τ)) t * s =
      -((1 + b * t) ^ (-γ)) * (deriv pBar s / ρBar s) := by
  rw [nonAffinePsi_second_deriv hγ hb hbt,
    show deriv (fun τ ↦ 1 + b * τ) = fun _ ↦ b from
      funext fun τ ↦ (hasDerivAt_one_add_mul b τ).deriv,
    deriv_const, zero_mul, add_zero, hrel, Real.rpow_neg hbt.le, div_eq_mul_inv]
  ring

/-- `nonAffineMotion` solves `IsRadialEOM 1` whenever $\bar{p}$ is differentiable at $s$ with
$\bar{p}'(s) / \bar{\rho}(s) = -\lambda$. -/
theorem nonAffineMotion_isRadialEOM {γ lam b t s : ℝ} {ρBar pBar : ℝ → ℝ}
    (hγ : 1 < γ) (hb : b ≠ 0) (hbt : 0 < 1 + b * t)
    (hp_diff : DifferentiableAt ℝ pBar s) (hrel : deriv pBar s / ρBar s = -lam) :
    IsRadialEOM 1 γ ρBar pBar (nonAffineMotion γ lam b) t s := by
  have hbt_ev : ∀ᶠ τ in 𝓝 t, 0 < 1 + b * τ :=
    (show ContinuousAt (fun τ ↦ 1 + b * τ) t by fun_prop).eventually (isOpen_Ioi.mem_nhds hbt)
  have hJ'_diff : DifferentiableAt ℝ (deriv (fun τ ↦ 1 + b * τ)) t := by
    rw [show deriv (fun τ ↦ 1 + b * τ) = fun _ ↦ b from
      funext fun τ ↦ (hasDerivAt_one_add_mul b τ).deriv]
    exact differentiableAt_const b
  rw [show nonAffineMotion γ lam b =
      constJacMotion 1 (nonAffinePsi γ lam b) (fun τ ↦ 1 + b * τ) from
      funext fun τ ↦ funext fun σ ↦ nonAffineMotion_eq_constJacMotion γ lam b τ σ,
    constJacMotion_eom_1d_iff (J := fun τ ↦ 1 + b * τ) hbt
      (hbt_ev.mono fun τ hτ ↦ (hasDerivAt_nonAffinePsi hγ hb hτ).differentiableAt)
      (Filter.Eventually.of_forall fun τ ↦ (hasDerivAt_one_add_mul b τ).differentiableAt)
      (hasDerivAt_deriv_nonAffinePsi hγ hb hbt).differentiableAt hJ'_diff hp_diff]
  exact nonAffineMotion_solves_1d_eom hγ hb hbt hrel

/-- Explicit inverse position-to-label map $S(t, r) = (r - \psi(t)) / (1 + bt)$ for
`nonAffineMotion` (Section 10, lines 1811–1813). -/
def nonAffineInv (γ lam b t r : ℝ) : ℝ := (r - nonAffinePsi γ lam b t) / (1 + b * t)

theorem nonAffineInv_def (γ lam b t r : ℝ) :
    nonAffineInv γ lam b t r = (r - nonAffinePsi γ lam b t) / (1 + b * t) := by rfl

/-- Eulerian density field $\rho(t, r) = \bar{\rho}(S(t, r)) / (1 + bt)$ for `nonAffineMotion`. -/
def nonAffineRho (γ lam b : ℝ) (ρBar : ℝ → ℝ) (t r : ℝ) : ℝ :=
  ρBar (nonAffineInv γ lam b t r) / (1 + b * t)

theorem nonAffineRho_def (γ lam b : ℝ) (ρBar : ℝ → ℝ) (t r : ℝ) :
    nonAffineRho γ lam b ρBar t r = ρBar (nonAffineInv γ lam b t r) / (1 + b * t) := by rfl

/-- Eulerian velocity field $u(t, r) = \dot{\psi}(t) + b\,S(t, r)$ for `nonAffineMotion`. -/
def nonAffineVel (γ lam b t r : ℝ) : ℝ :=
  deriv (nonAffinePsi γ lam b) t + b * nonAffineInv γ lam b t r

theorem nonAffineVel_def (γ lam b t r : ℝ) :
    nonAffineVel γ lam b t r =
      deriv (nonAffinePsi γ lam b) t + b * nonAffineInv γ lam b t r := by rfl

/-- Eulerian pressure field $p(t, r) = \bar{p}(S(t, r)) / (1 + bt)^\gamma$ for
`nonAffineMotion`. -/
def nonAffinePressure (γ lam b : ℝ) (pBar : ℝ → ℝ) (t r : ℝ) : ℝ :=
  pBar (nonAffineInv γ lam b t r) / (1 + b * t) ^ γ

theorem nonAffinePressure_def (γ lam b : ℝ) (pBar : ℝ → ℝ) (t r : ℝ) :
    nonAffinePressure γ lam b pBar t r =
      pBar (nonAffineInv γ lam b t r) / (1 + b * t) ^ γ := by rfl

/-- Explicit Eulerian inversion and 1D Euler flow verification (Section 10, lines 1811–1813):
`nonAffineInv` is the exact spatial inverse of `nonAffineMotion`, and the resulting Eulerian
fields $(\rho, u, p)$ satisfy `IsRadialEulerFlow 1 γ ρ u p t r` for every $r \in \mathbb{R}$. -/
theorem nonAffineMotion_generates_1d_euler {γ lam b t r : ℝ} {ρBar pBar : ℝ → ℝ}
    (hγ : 1 < γ) (hb : b ≠ 0) (hbt : 0 < 1 + b * t)
    (hρ_pos : 0 < ρBar (nonAffineInv γ lam b t r))
    (hrel : deriv pBar (nonAffineInv γ lam b t r) = -lam * ρBar (nonAffineInv γ lam b t r))
    (hρ_diff : DifferentiableAt ℝ ρBar (nonAffineInv γ lam b t r))
    (hp_diff : DifferentiableAt ℝ pBar (nonAffineInv γ lam b t r)) :
    nonAffineMotion γ lam b t (nonAffineInv γ lam b t r) = r ∧
      IsRadialEulerFlow 1 γ (nonAffineRho γ lam b ρBar) (nonAffineVel γ lam b)
        (nonAffinePressure γ lam b pBar) t r := by
  set s := nonAffineInv γ lam b t r
  have hbt_ne : 1 + b * t ≠ 0 := hbt.ne'
  have hJγ_ne : (1 + b * t) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hbt γ).ne'
  refine ⟨by simp only [nonAffineMotion_def, s, nonAffineInv_def]; field_simp [hbt_ne]; ring, ?_⟩
  have hJ_d := hasDerivAt_one_add_mul b t
  have hψ_d : HasDerivAt (nonAffinePsi γ lam b) (deriv (nonAffinePsi γ lam b) t) t :=
    (hasDerivAt_nonAffinePsi hγ hb hbt).differentiableAt.hasDerivAt
  have hSr : HasDerivAt (nonAffineInv γ lam b t) (1 + b * t)⁻¹ r := by
    rw [show nonAffineInv γ lam b t = fun ξ ↦ (ξ - nonAffinePsi γ lam b t) / (1 + b * t) from
      funext (nonAffineInv_def γ lam b t)]
    simpa [one_div] using ((hasDerivAt_id' r).sub_const (nonAffinePsi γ lam b t)).div_const _
  have hSt : HasDerivAt (fun τ ↦ nonAffineInv γ lam b τ r)
      (-(nonAffineVel γ lam b t r) / (1 + b * t)) t := by
    rw [show (fun τ ↦ nonAffineInv γ lam b τ r) =
      fun τ ↦ (r - nonAffinePsi γ lam b τ) / (1 + b * τ) from
      funext fun τ ↦ nonAffineInv_def γ lam b τ r]
    convert ((hasDerivAt_const t r).fun_sub hψ_d).fun_div hJ_d hbt_ne using 1
    rw [nonAffineVel_def, nonAffineInv_def]; field_simp [hbt_ne]; ring
  have hur : deriv (nonAffineVel γ lam b t) r = b / (1 + b * t) := by
    have hd : deriv (nonAffineVel γ lam b t) r = 0 + b * (1 + b * t)⁻¹ :=
      ((hasDerivAt_const r (deriv (nonAffinePsi γ lam b) t)).fun_add (hSr.const_mul b)).deriv
    rw [hd, zero_add, div_eq_mul_inv]
  have hut : deriv (fun τ ↦ nonAffineVel γ lam b τ r) t =
      lam / (1 + b * t) ^ γ - b * nonAffineVel γ lam b t r / (1 + b * t) := by
    have hd : deriv (fun τ ↦ nonAffineVel γ lam b τ r) t = _ :=
      ((hasDerivAt_deriv_nonAffinePsi (lam := lam) hγ hb hbt).fun_add (hSt.const_mul b)).deriv
    rw [hd]; ring
  have hpr : deriv (nonAffinePressure γ lam b pBar t) r =
      deriv pBar s * (1 + b * t)⁻¹ / (1 + b * t) ^ γ :=
    ((hp_diff.hasDerivAt.comp r hSr).div_const ((1 + b * t) ^ γ)).deriv
  rw [isRadialEulerFlow_iff, radialMassEq_iff, radialMomEq_iff, radialPressureIdealEq_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hρt : deriv (fun τ ↦ nonAffineRho γ lam b ρBar τ r) t =
        (deriv ρBar s * (-(nonAffineVel γ lam b t r) / (1 + b * t)) * (1 + b * t) -
          ρBar s * b) / (1 + b * t) ^ 2 :=
      ((hρ_diff.hasDerivAt.comp t hSt).fun_div hJ_d hbt_ne).deriv
    have hρr : deriv (nonAffineRho γ lam b ρBar t) r =
        deriv ρBar s * (1 + b * t)⁻¹ / (1 + b * t) :=
      ((hρ_diff.hasDerivAt.comp r hSr).div_const (1 + b * t)).deriv
    rw [hρt, hρr, hur, nonAffineRho_def]
    simp only [Nat.cast_one, sub_self, zero_mul, zero_div, add_zero]
    field_simp [hbt_ne]; ring
  · rw [hut, hur, hpr, hrel, nonAffineRho_def]
    change _ + (ρBar s / (1 + b * t))⁻¹ * _ = 0
    field_simp [hbt_ne, hJγ_ne, hρ_pos.ne']; ring
  · have hJγ_d : HasDerivAt (fun τ ↦ (1 + b * τ) ^ γ) (γ * (1 + b * t) ^ (γ - 1) * b) t := by
      convert hJ_d.rpow_const (p := γ) (Or.inl hbt_ne) using 1; ring
    have hpt : deriv (fun τ ↦ nonAffinePressure γ lam b pBar τ r) t =
        (deriv pBar s * (-(nonAffineVel γ lam b t r) / (1 + b * t)) * (1 + b * t) ^ γ -
          pBar s * (γ * (1 + b * t) ^ (γ - 1) * b)) / ((1 + b * t) ^ γ) ^ 2 :=
      ((hp_diff.hasDerivAt.comp t hSt).fun_div hJγ_d hJγ_ne).deriv
    have hpow_rel : (1 + b * t) ^ (γ - 1) = (1 + b * t) ^ γ / (1 + b * t) := by
      rw [Real.rpow_sub hbt, Real.rpow_one]
    rw [hpt, hpr, hur, nonAffinePressure_def, hpow_rel]
    simp only [Nat.cast_one, sub_self, zero_mul, zero_div, add_zero]
    field_simp [hbt_ne, hJγ_ne]; ring

/-- Unbounded initial far-field particle speed as $s \to \pm\infty$ for any $\gamma > 1$ and
$b \ne 0$ (Section 10, lines 1797–1798). -/
theorem nonAffineMotion_unbounded_init_velocity {γ lam b : ℝ} (hγ : 1 < γ) (hb : b ≠ 0) :
    Tendsto (fun s : ℝ ↦ |deriv (fun t ↦ nonAffineMotion γ lam b t s) 0|) atTop atTop ∧
      Tendsto (fun s : ℝ ↦ |deriv (fun t ↦ nonAffineMotion γ lam b t s) 0|) atBot atTop := by
  have hψ0 := hasDerivAt_nonAffinePsi (lam := lam) hγ hb (t := 0) (by norm_num)
  set c : ℝ := -(lam / ((γ - 1) * b)) * (1 + b * 0) ^ (1 - γ)
  have hvel : ∀ s : ℝ, deriv (fun t ↦ nonAffineMotion γ lam b t s) 0 = c + b * s := fun s ↦
    (hψ0.fun_add ((hasDerivAt_one_add_mul b 0).mul_const s)).deriv
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have htri : ∀ s : ℝ, |b| * |s| - |c| ≤ |c + b * s| := fun s ↦ by
    have h := abs_sub_abs_le_abs_sub (b * s) (-c)
    rw [sub_neg_eq_add, abs_neg, abs_mul, add_comm] at h; linarith
  refine ⟨Filter.tendsto_atTop.mpr fun M ↦
    Filter.eventually_atTop.mpr ⟨(max M 0 + |c|) / |b|, fun s hs ↦ ?_⟩,
    Filter.tendsto_atTop.mpr fun M ↦
      Filter.eventually_atBot.mpr ⟨-((max M 0 + |c|) / |b|), fun s hs ↦ ?_⟩⟩
  · rw [hvel s]; have h1 := htri s
    rw [abs_of_nonneg (le_trans (by positivity) hs)] at h1
    have h2 := (div_le_iff₀ hb_pos).mp hs; linarith [le_max_left M 0]
  · rw [hvel s]; have h1 := htri s
    rw [abs_of_nonpos (le_trans hs (neg_nonpos.mpr (by positivity)))] at h1
    have h2 := (div_le_iff₀ hb_pos).mp (show (max M 0 + |c|) / |b| ≤ -s by linarith)
    linarith [le_max_left M 0]

end ExplicitNonAffine

/-! ### Asymptotic and finite-time singular behavior (Section 10, lines 1800–1809) -/

section AsymptoticsAndAccumulation

private theorem tendsto_nonAffinePsi_div_lin_atTop {γ lam b : ℝ} (hγ : 1 < γ) (hb : 0 < b) :
    Tendsto (fun t ↦ nonAffinePsi γ lam b t / (1 + b * t)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t ↦ 1 + b * t) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hb tendsto_id)
  by_cases hγ2 : γ = 2
  · subst hγ2
    have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    rw [show (fun t ↦ nonAffinePsi 2 lam b t / (1 + b * t)) =
      fun t ↦ -(lam / b ^ 2) * (Real.log (1 + b * t) / (1 + b * t)) from
      funext fun t ↦ by simp [nonAffinePsi_def]; ring]
    simpa using (hlog.comp hlin).const_mul (-(lam / b ^ 2))
  · have hev : (fun t ↦ nonAffinePsi γ lam b t / (1 + b * t)) =ᶠ[atTop]
        fun t ↦ lam / ((γ - 1) * (γ - 2) * b ^ 2) *
          ((1 + b * t) ^ (-(γ - 1)) - (1 + b * t) ^ (-(1 : ℝ))) := by
      filter_upwards [hlin (eventually_gt_atTop (0 : ℝ))] with t hbt
      simp only [nonAffinePsi_def, hγ2, ↓reduceIte, mul_div_assoc, sub_div]
      have h1 : (1 + b * t) ^ (2 - γ) / (1 + b * t) = (1 + b * t) ^ (-(γ - 1)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (1 + b * t)]
        rw [← Real.rpow_sub hbt]; congr 1; ring
      rw [h1, Real.rpow_neg_one, one_div]
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1)).comp hlin
    have h2 := (tendsto_rpow_neg_atTop zero_lt_one).comp hlin
    have hlim : Tendsto (fun t ↦ lam / ((γ - 1) * (γ - 2) * b ^ 2) *
        ((1 + b * t) ^ (-(γ - 1)) - (1 + b * t) ^ (-(1 : ℝ)))) atTop (𝓝 0) := by
      simpa using (h1.sub h2).const_mul (lam / ((γ - 1) * (γ - 2) * b ^ 2))
    exact hlim.congr' hev.symm

/-- Global expansion for $b > 0$ and $\gamma > 1$ (Section 10, lines 1801–1803): the Jacobian
$1 + bt$ remains strictly positive for all $t \ge 0$, every particle with $s > 0$ tends to
$+\infty$ as $t \to \infty$, and every particle with $s < 0$ tends to $-\infty$. -/
theorem nonAffine_b_pos_global {γ lam b : ℝ} (hγ : 1 < γ) (hb : 0 < b) :
    (∀ t ≥ (0 : ℝ), 0 < 1 + b * t) ∧
      (∀ s > (0 : ℝ), Tendsto (fun t ↦ nonAffineMotion γ lam b t s) atTop atTop) ∧
      (∀ s < (0 : ℝ), Tendsto (fun t ↦ nonAffineMotion γ lam b t s) atTop atBot) := by
  have hlin : Tendsto (fun t ↦ 1 + b * t) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hb tendsto_id)
  have hratio := tendsto_nonAffinePsi_div_lin_atTop (lam := lam) hγ hb
  have hfac_eq : ∀ s : ℝ, (fun t ↦ nonAffineMotion γ lam b t s) =ᶠ[atTop]
      fun t ↦ (1 + b * t) * (nonAffinePsi γ lam b t / (1 + b * t) + s) := fun s ↦ by
    filter_upwards [hlin (eventually_gt_atTop (0 : ℝ))] with t hbt
    rw [nonAffineMotion_def]; field_simp [hbt.ne']
  refine ⟨fun t ht ↦ by nlinarith,
    fun s hs ↦ (hlin.atTop_mul_pos hs (by simpa using hratio.add_const s)).congr' (hfac_eq s).symm,
    fun s hs ↦ (hlin.atTop_mul_neg hs (by simpa using hratio.add_const s)).congr' (hfac_eq s).symm⟩

private theorem tendsto_one_add_mul_nhdsLT {b : ℝ} (hb : b < 0) :
    Tendsto (fun t : ℝ ↦ 1 + b * t) (𝓝[<] (-b⁻¹)) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun t : ℝ ↦ 1 + b * t) (𝓝 (-b⁻¹)) (𝓝 (1 + b * (-b⁻¹))) :=
      (show Continuous (fun t : ℝ ↦ 1 + b * t) by fun_prop).continuousAt.tendsto
    rw [show 1 + b * (-b⁻¹) = 0 by field_simp [hb.ne]; ring] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < 1 + b * t
    have hmul : b * (-b⁻¹) < b * t := mul_lt_mul_of_neg_left ht hb
    have hval : b * (-b⁻¹) = -1 := by field_simp [hb.ne]
    linarith

/-- Finite-time blow-away for $b < 0$, $\lambda \ne 0$, and $\gamma \ge 2$ (Section 10, lines
1804–1805): as $t \uparrow t_c = -1/b$, every particle trajectory diverges in magnitude,
$|R(t, s)| \to +\infty$ for all $s \in \mathbb{R}$. -/
theorem nonAffine_b_neg_blow_away_gamma_ge_two {γ lam b : ℝ} (hb : b < 0) (hlam : lam ≠ 0)
    (hγ : 2 ≤ γ) (s : ℝ) :
    Tendsto (fun t ↦ |nonAffineMotion γ lam b t s|) (𝓝[<] (-b⁻¹)) atTop := by
  have hlin_gt := tendsto_one_add_mul_nhdsLT hb
  have hψ_abs : Tendsto (fun t ↦ |nonAffinePsi γ lam b t|) (𝓝[<] (-b⁻¹)) atTop := by
    by_cases hγ2 : γ = 2
    · subst hγ2
      have hcoeff_pos : 0 < |-(lam / b ^ 2)| := abs_pos.mpr
        (neg_ne_zero.mpr (div_ne_zero hlam (pow_ne_zero 2 hb.ne)))
      rw [show (fun t ↦ |nonAffinePsi 2 lam b t|) =
        fun t ↦ |-(lam / b ^ 2)| * |Real.log (1 + b * t)| from
        funext fun t ↦ by simp [nonAffinePsi_def, abs_mul]]
      exact Tendsto.const_mul_atTop hcoeff_pos
        (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hlin_gt))
    · have hγ_gt : 2 < γ := lt_of_le_of_ne hγ (Ne.symm hγ2)
      set C : ℝ := lam / ((γ - 1) * (γ - 2) * b ^ 2)
      have hC_pos : 0 < |C| := abs_pos.mpr (div_ne_zero hlam
        (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (pow_ne_zero 2 hb.ne)))
      have hpow : Tendsto (fun t ↦ (1 + b * t) ^ (2 - γ)) (𝓝[<] (-b⁻¹)) atTop := by
        refine ((tendsto_rpow_atTop (by linarith : 0 < γ - 2)).comp
          (tendsto_inv_nhdsGT_zero.comp hlin_gt)).congr' ?_
        filter_upwards [hlin_gt self_mem_nhdsWithin] with t hbt
        change 0 < 1 + b * t at hbt
        simp only [Function.comp_apply]
        rw [Real.inv_rpow hbt.le, ← Real.rpow_neg hbt.le]; congr 1; ring
      rw [show (fun t ↦ |nonAffinePsi γ lam b t|) =
        fun t ↦ |C| * |(1 + b * t) ^ (2 - γ) - 1| from
        funext fun t ↦ by simp [nonAffinePsi_def, hγ2, abs_mul, C]]
      exact Tendsto.const_mul_atTop hC_pos
        (tendsto_abs_atTop_atTop.comp (Filter.tendsto_atTop_add_const_right _ (-1) hpow))
  have hlin_s : Tendsto (fun t ↦ (1 + b * t) * s) (𝓝[<] (-b⁻¹)) (𝓝 0) := by
    simpa using (hlin_gt.mono_right nhdsWithin_le_nhds).mul_const s
  rw [Filter.tendsto_atTop]; intro M
  have hball : ∀ᶠ t in 𝓝[<] (-b⁻¹), (1 + b * t) * s ∈ Metric.ball (0 : ℝ) 1 :=
    hlin_s (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  filter_upwards [(Filter.tendsto_atTop.mp hψ_abs) (M + 1), hball] with t ht1 ht2
  rw [nonAffineMotion_def]
  have h2 : |(1 + b * t) * s| < 1 := by simpa [Real.dist_eq] using ht2
  have htri := abs_sub_abs_le_abs_sub (nonAffinePsi γ lam b t) (-((1 + b * t) * s))
  rw [sub_neg_eq_add, abs_neg] at htri; linarith

/-- Finite-time accumulation for $b < 0$ and $1 < \gamma < 2$ (repaired version of line 1807):
with $t_c = -1/b > 0$ and the corrected accumulation point
$r_c = -\frac{\lambda}{(\gamma - 1)(\gamma - 2)b^2}$, `nonAffinePsi` solves `\label{relsns}` on
$(-\infty, t_c)$, every particle trajectory converges to $r_c$ as $t \uparrow t_c$, and the 1D
motion suffers total accumulation (`IsAccumulatingMotion`) at $r_c \mathbf{e}_1$ and time $t_c$. -/
theorem nonAffine_b_neg_accumulation_repaired {γ lam b : ℝ} (hb : b < 0)
    (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    let tc : ℝ := -b⁻¹
    let rc : ℝ := -(lam / ((γ - 1) * (γ - 2) * b ^ 2))
    let X : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t y ↦ (nonAffineMotion γ lam b t (y 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    0 < tc ∧
      (∀ s : ℝ, Tendsto (fun t ↦ nonAffineMotion γ lam b t s) (𝓝[<] tc) (𝓝 rc)) ∧
      IsAccumulatingMotion X (rc • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) tc ∧
      (∀ t < tc, deriv (deriv (nonAffinePsi γ lam b)) t = lam / (1 + b * t) ^ γ) := by
  intro tc rc X
  have htc : 0 < tc := by
    have hinv : 0 < (-b)⁻¹ := inv_pos.mpr (neg_pos.mpr hb)
    rwa [inv_neg] at hinv
  have hlin_0 : Tendsto (fun t : ℝ ↦ 1 + b * t) (𝓝[<] tc) (𝓝 0) :=
    (tendsto_one_add_mul_nhdsLT hb).mono_right nhdsWithin_le_nhds
  have hlim : ∀ s : ℝ, Tendsto (fun t ↦ nonAffineMotion γ lam b t s) (𝓝[<] tc) (𝓝 rc) := fun s ↦ by
    have hpow : Tendsto (fun t ↦ (1 + b * t) ^ (2 - γ)) (𝓝[<] tc) (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (2 - γ)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by linarith))
      simpa [Function.comp_def, Real.zero_rpow (by linarith : 2 - γ ≠ 0)] using
        hcont.tendsto.comp hlin_0
    have hψ : Tendsto (fun t ↦ nonAffinePsi γ lam b t) (𝓝[<] tc) (𝓝 rc) := by
      rw [show nonAffinePsi γ lam b =
          fun t ↦ lam / ((γ - 1) * (γ - 2) * b ^ 2) * ((1 + b * t) ^ (2 - γ) - 1) from
        funext fun t ↦ by simp [nonAffinePsi_def, hγ2.ne]]
      convert (hpow.sub_const (1 : ℝ)).const_mul (lam / ((γ - 1) * (γ - 2) * b ^ 2)) using 1
      congr 1; simp only [rc]; ring
    have hlin_s : Tendsto (fun t ↦ (1 + b * t) * s) (𝓝[<] tc) (𝓝 0) := by
      simpa using hlin_0.mul_const s
    have hsum := hψ.add hlin_s
    simpa [nonAffineMotion_def] using hsum
  refine ⟨htc, hlim,
    (isAccumulatingMotion_iff _ _ _).mpr ⟨htc, fun y ↦ (hlim (y 0)).smul_const _⟩, fun t ht ↦ ?_⟩
  have hbt : 0 < 1 + b * t := by
    have hmul : b * (-b⁻¹) < b * t := mul_lt_mul_of_neg_left ht hb
    have hval : b * (-b⁻¹) = -1 := by field_simp [hb.ne]
    linarith
  exact nonAffinePsi_second_deriv hγ1 hb.ne hbt

/-- Sign counterexample for line 1807 of Section 10: with $\gamma = 3/2$, $\lambda = 1$,
$b = -1$, and $s = 0$, `nonAffineMotion (3 / 2) 1 (-1) t 0` converges to $4$ as
$t \uparrow t_c = 1$, whereas the literal formula $\frac{\lambda}{(\gamma - 1)(\gamma - 2)b^2}$
in line 1807 evaluates to $-4 \ne 4$. -/
theorem erratum_non_affine_rc_sign_counterexample :
    Tendsto (fun t ↦ nonAffineMotion (3 / 2) 1 (-1) t 0) (𝓝[<] (1 : ℝ)) (𝓝 4) ∧
      (1 : ℝ) / ((3 / 2 - 1) * (3 / 2 - 2) * (-1) ^ 2) = -4 ∧
      (4 : ℝ) ≠ (1 : ℝ) / ((3 / 2 - 1) * (3 / 2 - 2) * (-1) ^ 2) := by
  have hacc := (nonAffine_b_neg_accumulation_repaired (γ := 3 / 2) (lam := 1) (b := -1)
    (by norm_num) (by norm_num) (by norm_num)).2.1 0
  have htc : -((-1 : ℝ)⁻¹) = 1 := by norm_num
  have hrc : -((1 : ℝ) / ((3 / 2 - 1) * (3 / 2 - 2) * (-1) ^ 2)) = 4 := by norm_num
  rw [htc, hrc] at hacc
  exact ⟨hacc, by norm_num, by norm_num⟩

end AsymptoticsAndAccumulation

end Papers.arxiv_2604_22073

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abreu, Geng Chen, Faris El-Katri,
   Erivaldo Lima, "Complex Dynamics of Wave-Character Transitions in Radially Symmetric
   Isentropic Euler Flows: Theory and Numerics", arXiv:2603.09929 (v1),
   https://arxiv.org/abs/2603.09929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09929.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Characteristic Speed and Riccati Gradient Transport Equations

Derives the primitive non-conservative Euler equations, general-$\gamma$ Riemann-invariant
transport PDEs, $\gamma = 3$ characteristic speed equations along $\xi$ and $\psi$, and the
$\gamma = 3$ Riccati transport PDEs and characteristic ODEs for $\beta$ and $\alpha$ directly
from classical solutions of `IsRadialEulerSolution` (`arXiv:2603.09929v1`, Section 3).

## Main declarations

* `isRadialEulerSolution_primitive_pde`: primitive $(\rho, u)$ PDEs for general $\gamma$.
* `isRadialEulerSolution_riemann_transport`: Riemann-invariant transport PDEs for general
  $\gamma > 1$.
* `charSpeed1_pde_gamma_three`, `charSpeed2_pde_gamma_three`,
  `hasDerivAt_charSpeed1_along_flow`, `hasDerivAt_charSpeed2_along_flow`: $\gamma = 3$
  characteristic speed evolution equations along $\xi$ and $\psi$.
* `partialT_charSpeed1_eq`, `partialT_charSpeed2_eq`: exact $\gamma = 3$ temporal identities
  $\partial_t c_1 = -c_1 \beta$ and $\partial_t c_2 = -c_2 \alpha$.
* `gradBeta_pde_gamma_three`, `gradAlpha_pde_gamma_three`,
  `hasDerivAt_gradBeta_along_flow`, `hasDerivAt_gradAlpha_along_flow`: $\gamma = 3$ Riccati
  transport PDEs and characteristic ODEs for $\beta$ and $\alpha$ derived from `C²` solutions.

## Source correspondence

Source: `msVersion02Mar26.tex` (`arXiv:2603.09929v1`).
- Section 3 characteristic speed evolution (lines 284–286): `charSpeed1_pde_gamma_three`,
  `charSpeed2_pde_gamma_three`, `hasDerivAt_charSpeed1_along_flow`,
  `hasDerivAt_charSpeed2_along_flow`.
- Section 3 Riccati evolution `\eqref{Eqn:beta_evolve}`–`\eqref{Eqn:alpha_evolve}`
  (lines 288–290): `gradBeta_pde_gamma_three`, `gradAlpha_pde_gamma_three`,
  `hasDerivAt_gradBeta_along_flow`, `hasDerivAt_gradAlpha_along_flow`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_09929

open Set Filter Topology

/-! ### 1. Private Differentiation Helpers -/

section Helpers

private lemma hasDerivAt_fun_sq {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ (g s) ^ 2) (2 * g x * g') x := by
  have hm := hg.fun_mul hg
  refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq (g s))).congr_deriv ?_
  ring

private lemma hasDerivAt_const_div_four_mul (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r' : ℝ ↦ m / (4 * r')) (-(m / (4 * r ^ 2))) r := by
  have h4 : (4 : ℝ) * r ≠ 0 := mul_ne_zero (by norm_num) hr
  have hd := (hasDerivAt_const r m).fun_div ((hasDerivAt_id' r).const_mul 4) h4
  refine hd.congr_deriv ?_
  field_simp [hr]
  ring

end Helpers

/-! ### 2. Primitive and Riemann-Invariant PDEs for General $\gamma > 1$ -/

section GeneralGamma

/-- Primitive non-conservative Euler equations derived from `IsRadialEulerSolution` for `C¹`
solutions:
1. $\rho_t + u \rho_r + \rho u_r + \frac{m}{r} \rho u = 0$,
2. $u_t + u u_r + K \gamma \rho^{\gamma - 2} \rho_r = 0$. -/
theorem isRadialEulerSolution_primitive_pde {m K γ : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hsol : IsRadialEulerSolution m K γ U ρ u)
    (hp : p ∈ U) (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p) :
    partialT ρ p + u p * partialR ρ p + ρ p * partialR u p + (m / p.1) * ρ p * u p = 0 ∧
    partialT u p + u p * partialR u p + K * γ * (ρ p) ^ (γ - 2) * partialR ρ p = 0 := by
  obtain ⟨hr_pos, hρ_pos, hmass, hmom⟩ := hsol p hp
  have hrm_pos : 0 < p.1 ^ m := Real.rpow_pos_of_pos hr_pos m
  have hrm_ne : p.1 ^ m ≠ 0 := hrm_pos.ne'
  have hρ_ne : ρ p ≠ 0 := hρ_pos.ne'
  have hr_ne : p.1 ≠ 0 := hr_pos.ne'
  have hd_rm : HasDerivAt (fun r' : ℝ ↦ r' ^ m) (m * p.1 ^ (m - 1)) p.1 :=
    Real.hasDerivAt_rpow_const (Or.inl hr_ne)
  have hd_ρt : HasDerivAt (fun t' ↦ p.1 ^ m * ρ (p.1, t')) (p.1 ^ m * partialT ρ p) p.2 :=
    (hasDerivAt_partialT hρ).const_mul (p.1 ^ m)
  have hd_ρur : HasDerivAt (fun r' ↦ r' ^ m * ρ (r', p.2) * u (r', p.2))
      ((m * p.1 ^ (m - 1) * ρ p + p.1 ^ m * partialR ρ p) * u p +
        p.1 ^ m * ρ p * partialR u p) p.1 :=
    (hd_rm.fun_mul (hasDerivAt_partialR hρ)).fun_mul (hasDerivAt_partialR hu)
  have hmass_eq : p.1 ^ m * partialT ρ p +
      ((m * p.1 ^ (m - 1) * ρ p + p.1 ^ m * partialR ρ p) * u p +
        p.1 ^ m * ρ p * partialR u p) = 0 := by
    simpa only [partialT_apply, partialR_apply, hd_ρt.deriv, hd_ρur.deriv] using hmass
  have hrm_sub : p.1 ^ (m - 1) = p.1 ^ m / p.1 := by
    rw [Real.rpow_sub hr_pos, Real.rpow_one]
  have hmass_prim : partialT ρ p + u p * partialR ρ p + ρ p * partialR u p +
      (m / p.1) * ρ p * u p = 0 := by
    rw [hrm_sub] at hmass_eq
    have hfac : p.1 ^ m * (partialT ρ p + u p * partialR ρ p + ρ p * partialR u p +
        (m / p.1) * ρ p * u p) = 0 := by
      have : p.1 ^ m * (partialT ρ p + u p * partialR ρ p + ρ p * partialR u p +
          (m / p.1) * ρ p * u p) =
          p.1 ^ m * partialT ρ p +
            ((m * (p.1 ^ m / p.1) * ρ p + p.1 ^ m * partialR ρ p) * u p +
              p.1 ^ m * ρ p * partialR u p) := by field_simp [hr_ne]; ring
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left hrm_ne
  have hd_wt : HasDerivAt (fun t' ↦ p.1 ^ m * ρ (p.1, t') * u (p.1, t'))
      (p.1 ^ m * partialT ρ p * u p + p.1 ^ m * ρ p * partialT u p) p.2 :=
    hd_ρt.fun_mul (hasDerivAt_partialT hu)
  have hd_u2 : HasDerivAt (fun r' ↦ (u (r', p.2)) ^ 2) (2 * u p * partialR u p) p.1 :=
    hasDerivAt_fun_sq (hasDerivAt_partialR hu)
  have hd_wu2r : HasDerivAt (fun r' ↦ r' ^ m * ρ (r', p.2) * (u (r', p.2)) ^ 2)
      ((m * p.1 ^ (m - 1) * ρ p + p.1 ^ m * partialR ρ p) * (u p) ^ 2 +
        p.1 ^ m * ρ p * (2 * u p * partialR u p)) p.1 :=
    (hd_rm.fun_mul (hasDerivAt_partialR hρ)).fun_mul hd_u2
  have hd_pr : HasDerivAt (fun r' ↦ pressure K γ ρ (r', p.2))
      (K * (γ * (ρ p) ^ (γ - 1) * partialR ρ p)) p.1 := by
    have h1 : HasDerivAt (fun r' ↦ (ρ (r', p.2)) ^ γ)
        (γ * (ρ p) ^ (γ - 1) * partialR ρ p) p.1 := by
      have hpow := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hρ_ne)).comp p.1
        (hasDerivAt_partialR hρ)
      simpa only [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hpow
    simpa only [pressure_apply] using h1.const_mul K
  have hmom_eq : p.1 ^ m * partialT ρ p * u p + p.1 ^ m * ρ p * partialT u p +
      ((m * p.1 ^ (m - 1) * ρ p + p.1 ^ m * partialR ρ p) * (u p) ^ 2 +
        p.1 ^ m * ρ p * (2 * u p * partialR u p)) +
      p.1 ^ m * (K * (γ * (ρ p) ^ (γ - 1) * partialR ρ p)) = 0 := by
    simpa only [partialT_apply, partialR_apply, hd_wt.deriv, hd_wu2r.deriv, hd_pr.deriv] using hmom
  have hρ_sub : (ρ p) ^ (γ - 1) = ρ p * (ρ p) ^ (γ - 2) := by
    calc (ρ p) ^ (γ - 1) = (ρ p) ^ (1 + (γ - 2)) := by ring_nf
      _ = (ρ p) ^ (1 : ℝ) * (ρ p) ^ (γ - 2) := Real.rpow_add hρ_pos 1 (γ - 2)
      _ = ρ p * (ρ p) ^ (γ - 2) := by rw [Real.rpow_one]
  have hmom_prim :
      partialT u p + u p * partialR u p + K * γ * (ρ p) ^ (γ - 2) * partialR ρ p = 0 := by
    rw [hrm_sub, hρ_sub] at hmom_eq
    have hsub : p.1 ^ m * ρ p *
        (partialT u p + u p * partialR u p + K * γ * (ρ p) ^ (γ - 2) * partialR ρ p) =
        (p.1 ^ m * partialT ρ p * u p + p.1 ^ m * ρ p * partialT u p +
          ((m * (p.1 ^ m / p.1) * ρ p + p.1 ^ m * partialR ρ p) * (u p) ^ 2 +
            p.1 ^ m * ρ p * (2 * u p * partialR u p)) +
          p.1 ^ m * (K * (γ * (ρ p * (ρ p) ^ (γ - 2)) * partialR ρ p))) -
        (p.1 ^ m * u p) *
          (partialT ρ p + u p * partialR ρ p + ρ p * partialR u p + (m / p.1) * ρ p * u p) := by
      field_simp [hr_ne]; ring
    rw [hmom_eq, hmass_prim, mul_zero, sub_zero] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero hrm_ne hρ_ne)
  exact ⟨hmass_prim, hmom_prim⟩

/-- Sound-speed `(u, h)` system and Riemann-invariant transport equations for general $\gamma > 1$:
1. $z_t + c_1 z_r = \frac{m}{r} h u$,
2. $w_t + c_2 w_r = -\frac{m}{r} h u$. -/
theorem isRadialEulerSolution_riemann_transport {m K γ : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hK : 0 < K) (hγ : 1 < γ)
    (hsol : IsRadialEulerSolution m K γ U ρ u)
    (hp : p ∈ U) (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p) :
    partialT (riemannZ K γ ρ u) p + charSpeed1 K γ ρ u p * partialR (riemannZ K γ ρ u) p =
      (m / p.1) * soundSpeed K γ ρ p * u p ∧
    partialT (riemannW K γ ρ u) p + charSpeed2 K γ ρ u p * partialR (riemannW K γ ρ u) p =
      -((m / p.1) * soundSpeed K γ ρ p * u p) := by
  obtain ⟨_, hρ_pos, _, _⟩ := hsol p hp
  obtain ⟨hmass, hmom⟩ := isRadialEulerSolution_primitive_pde hsol hp hρ hu
  have hγpos : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρ_ne : ρ p ≠ 0 := hρ_pos.ne'
  have hKγ_nonneg : 0 ≤ K * γ := (mul_pos hK hγpos).le
  have hd_ht : HasDerivAt (fun t' ↦ soundSpeed K γ ρ (p.1, t'))
      (((γ - 1) / 2) * soundSpeed K γ ρ p / ρ p * partialT ρ p) p.2 := by
    have hpow := (Real.hasDerivAt_rpow_const (p := (γ - 1) / 2) (Or.inl hρ_ne)).comp p.2
      (hasDerivAt_partialT hρ)
    have h1 := hpow.const_mul (Real.sqrt (K * γ))
    refine h1.congr_deriv ?_
    have hexp : (ρ p) ^ ((γ - 1) / 2) = ρ p * (ρ p) ^ ((γ - 1) / 2 - 1) := by
      calc (ρ p) ^ ((γ - 1) / 2) = (ρ p) ^ (1 + ((γ - 1) / 2 - 1)) := by ring_nf
        _ = (ρ p) ^ (1 : ℝ) * (ρ p) ^ ((γ - 1) / 2 - 1) := Real.rpow_add hρ_pos _ _
        _ = ρ p * (ρ p) ^ ((γ - 1) / 2 - 1) := by rw [Real.rpow_one]
    rw [soundSpeed_apply, hexp]
    field_simp [hρ_ne]
  have hd_hr : HasDerivAt (fun r' ↦ soundSpeed K γ ρ (r', p.2))
      (((γ - 1) / 2) * soundSpeed K γ ρ p / ρ p * partialR ρ p) p.1 := by
    have hpow := (Real.hasDerivAt_rpow_const (p := (γ - 1) / 2) (Or.inl hρ_ne)).comp p.1
      (hasDerivAt_partialR hρ)
    have h1 := hpow.const_mul (Real.sqrt (K * γ))
    refine h1.congr_deriv ?_
    have hexp : (ρ p) ^ ((γ - 1) / 2) = ρ p * (ρ p) ^ ((γ - 1) / 2 - 1) := by
      calc (ρ p) ^ ((γ - 1) / 2) = (ρ p) ^ (1 + ((γ - 1) / 2 - 1)) := by ring_nf
        _ = (ρ p) ^ (1 : ℝ) * (ρ p) ^ ((γ - 1) / 2 - 1) := Real.rpow_add hρ_pos _ _
        _ = ρ p * (ρ p) ^ ((γ - 1) / 2 - 1) := by rw [Real.rpow_one]
    rw [soundSpeed_apply, hexp]
    field_simp [hρ_ne]
  have h2h_sq : (soundSpeed K γ ρ p) ^ 2 = K * γ * (ρ p) ^ (γ - 1) := by
    rw [soundSpeed_apply, mul_pow, Real.sq_sqrt hKγ_nonneg, ← Real.rpow_mul_natCast hρ_pos.le]
    congr 2; push_cast; ring
  have hρ_g1 : (ρ p) ^ (γ - 1) = ρ p * (ρ p) ^ (γ - 2) := by
    calc (ρ p) ^ (γ - 1) = (ρ p) ^ (1 + (γ - 2)) := by ring_nf
      _ = (ρ p) ^ (1 : ℝ) * (ρ p) ^ (γ - 2) := Real.rpow_add hρ_pos 1 (γ - 2)
      _ = ρ p * (ρ p) ^ (γ - 2) := by rw [Real.rpow_one]
  have hht : partialT (soundSpeed K γ ρ) p =
      ((γ - 1) / 2) * soundSpeed K γ ρ p / ρ p * partialT ρ p := hd_ht.deriv
  have hhr : partialR (soundSpeed K γ ρ) p =
      ((γ - 1) / 2) * soundSpeed K γ ρ p / ρ p * partialR ρ p := hd_hr.deriv
  have h_eq1 : partialT u p + u p * partialR u p +
      (2 / (γ - 1)) * soundSpeed K γ ρ p * partialR (soundSpeed K γ ρ) p = 0 := by
    have hterm : (2 / (γ - 1)) * soundSpeed K γ ρ p * partialR (soundSpeed K γ ρ) p =
        K * γ * (ρ p) ^ (γ - 2) * partialR ρ p := by
      rw [hhr]
      have hsq : soundSpeed K γ ρ p * soundSpeed K γ ρ p = K * γ * (ρ p * (ρ p) ^ (γ - 2)) := by
        rw [← sq, h2h_sq, hρ_g1]
      field_simp [hγ1, hρ_ne]
      linear_combination (partialR ρ p) * hsq
    linarith
  have h_eq2 : (2 / (γ - 1)) * (partialT (soundSpeed K γ ρ) p +
      u p * partialR (soundSpeed K γ ρ) p) +
      soundSpeed K γ ρ p * partialR u p = -((m / p.1) * soundSpeed K γ ρ p * u p) := by
    rw [hht, hhr]
    have hident : (2 / (γ - 1)) * (((γ - 1) / 2) * soundSpeed K γ ρ p / ρ p * partialT ρ p +
        u p * (((γ - 1) / 2) * soundSpeed K γ ρ p / ρ p * partialR ρ p)) +
        soundSpeed K γ ρ p * partialR u p + (m / p.1) * soundSpeed K γ ρ p * u p =
        (soundSpeed K γ ρ p / ρ p) *
          (partialT ρ p + u p * partialR ρ p + ρ p * partialR u p + (m / p.1) * ρ p * u p) := by
      field_simp [hγ1, hρ_ne]
    rw [hmass, mul_zero] at hident
    linarith
  have hzt : partialT (riemannZ K γ ρ u) p =
      partialT u p - (2 / (γ - 1)) * partialT (soundSpeed K γ ρ) p := by
    have hd := (hasDerivAt_partialT hu).fun_sub (hd_ht.const_mul (2 / (γ - 1)))
    rw [hht]; exact hd.deriv
  have hzr : partialR (riemannZ K γ ρ u) p =
      partialR u p - (2 / (γ - 1)) * partialR (soundSpeed K γ ρ) p := by
    have hd := (hasDerivAt_partialR hu).fun_sub (hd_hr.const_mul (2 / (γ - 1)))
    rw [hhr]; exact hd.deriv
  have hwt : partialT (riemannW K γ ρ u) p =
      partialT u p + (2 / (γ - 1)) * partialT (soundSpeed K γ ρ) p := by
    have hd := (hasDerivAt_partialT hu).fun_add (hd_ht.const_mul (2 / (γ - 1)))
    rw [hht]; exact hd.deriv
  have hwr : partialR (riemannW K γ ρ u) p =
      partialR u p + (2 / (γ - 1)) * partialR (soundSpeed K γ ρ) p := by
    have hd := (hasDerivAt_partialR hu).fun_add (hd_hr.const_mul (2 / (γ - 1)))
    rw [hhr]; exact hd.deriv
  rw [hzt, hzr, hwt, hwr, charSpeed1_apply, charSpeed2_apply]
  constructor <;> linarith

end GeneralGamma

/-! ### 3. Characteristic Speed and Riccati Transport Equations for $\gamma = 3$ -/

section GammaThree

/-- Characteristic speed PDE for $c_1$ when $\gamma = 3$:
$\partial_t c_1 + c_1 \partial_r c_1 = \frac{m}{4 r}(c_2^2 - c_1^2)$. -/
theorem charSpeed1_pde_gamma_three {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hK : 0 < K) (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hp : p ∈ U) (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p) :
    partialT (charSpeed1 K 3 ρ u) p + charSpeed1 K 3 ρ u p * partialR (charSpeed1 K 3 ρ u) p =
      (m / (4 * p.1)) * ((charSpeed2 K 3 ρ u p) ^ 2 - (charSpeed1 K 3 ρ u p) ^ 2) := by
  have h1 := (isRadialEulerSolution_riemann_transport hK (by norm_num : (1 : ℝ) < 3)
    hsol hp hρ hu).1
  have hz_eq : riemannZ K 3 ρ u = charSpeed1 K 3 ρ u := by
    ext q; exact riemannZ_gamma_three K ρ u q
  rw [hz_eq] at h1
  rw [h1, charSpeed2_sq_sub_charSpeed1_sq]; ring

/-- Characteristic speed PDE for $c_2$ when $\gamma = 3$:
$\partial_t c_2 + c_2 \partial_r c_2 = -\frac{m}{4 r}(c_2^2 - c_1^2)$. -/
theorem charSpeed2_pde_gamma_three {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hK : 0 < K) (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hp : p ∈ U) (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p) :
    partialT (charSpeed2 K 3 ρ u) p + charSpeed2 K 3 ρ u p * partialR (charSpeed2 K 3 ρ u) p =
      -((m / (4 * p.1)) * ((charSpeed2 K 3 ρ u p) ^ 2 - (charSpeed1 K 3 ρ u p) ^ 2)) := by
  have h2 := (isRadialEulerSolution_riemann_transport hK (by norm_num : (1 : ℝ) < 3)
    hsol hp hρ hu).2
  have hw_eq : riemannW K 3 ρ u = charSpeed2 K 3 ρ u := by
    ext q; exact riemannW_gamma_three K ρ u q
  rw [hw_eq] at h2
  rw [h2, charSpeed2_sq_sub_charSpeed1_sq]; ring

/-- Differentiability of `charSpeed1 K 3 ρ u` from `(ρ, u)`. -/
theorem differentiableAt_charSpeed1_gamma_three {K : ℝ} {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p) :
    DifferentiableAt ℝ (charSpeed1 K 3 ρ u) p := by
  have h_eq : charSpeed1 K 3 ρ u = fun q ↦ u q - Real.sqrt (K * 3) * ρ q := by
    ext q; rw [charSpeed1_apply, soundSpeed_gamma_three]
  rw [h_eq]; exact hu.sub (hρ.const_mul _)

/-- Differentiability of `charSpeed2 K 3 ρ u` from `(ρ, u)`. -/
theorem differentiableAt_charSpeed2_gamma_three {K : ℝ} {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p) :
    DifferentiableAt ℝ (charSpeed2 K 3 ρ u) p := by
  have h_eq : charSpeed2 K 3 ρ u = fun q ↦ u q + Real.sqrt (K * 3) * ρ q := by
    ext q; rw [charSpeed2_apply, soundSpeed_gamma_three]
  rw [h_eq]; exact hu.add (hρ.const_mul _)

/-- `ContDiffOn ℝ n` regularity of `charSpeed1 K 3 ρ u` from `ContDiffOn ℝ n` of `(ρ, u)`. -/
theorem contDiffOn_charSpeed1_gamma_three {K : ℝ} {U : Set (ℝ × ℝ)} {ρ u : ℝ × ℝ → ℝ} {n : ℕ}
    (hρ : ContDiffOn ℝ n ρ U) (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ n (charSpeed1 K 3 ρ u) U := by
  have h_eq : charSpeed1 K 3 ρ u = fun q ↦ u q - Real.sqrt (K * 3) * ρ q := by
    ext q; rw [charSpeed1_apply, soundSpeed_gamma_three]
  rw [h_eq]; exact hu.sub (contDiffOn_const.mul hρ)

/-- `ContDiffOn ℝ n` regularity of `charSpeed2 K 3 ρ u` from `ContDiffOn ℝ n` of `(ρ, u)`. -/
theorem contDiffOn_charSpeed2_gamma_three {K : ℝ} {U : Set (ℝ × ℝ)} {ρ u : ℝ × ℝ → ℝ} {n : ℕ}
    (hρ : ContDiffOn ℝ n ρ U) (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ n (charSpeed2 K 3 ρ u) U := by
  have h_eq : charSpeed2 K 3 ρ u = fun q ↦ u q + Real.sqrt (K * 3) * ρ q := by
    ext q; rw [charSpeed2_apply, soundSpeed_gamma_three]
  rw [h_eq]; exact hu.add (contDiffOn_const.mul hρ)

/-- Characteristic ODE for $c_1 \circ \xi$ along a 1-characteristic curve when $\gamma = 3$. -/
theorem hasDerivAt_charSpeed1_along_flow {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ_c : ℝ → ℝ} {t : ℝ}
    (hK : 0 < K) (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hmem : (γ_c t, t) ∈ U)
    (hρ : DifferentiableAt ℝ ρ (γ_c t, t)) (hu : DifferentiableAt ℝ u (γ_c t, t))
    (hγ : HasDerivAt γ_c (charSpeed1 K 3 ρ u (γ_c t, t)) t) :
    HasDerivAt (fun s ↦ charSpeed1 K 3 ρ u (γ_c s, s))
      ((m / (4 * γ_c t)) *
        ((charSpeed2 K 3 ρ u (γ_c t, t)) ^ 2 - (charSpeed1 K 3 ρ u (γ_c t, t)) ^ 2)) t := by
  have hc1 := differentiableAt_charSpeed1_gamma_three (K := K) hρ hu
  have hcomp := hasDerivAt_comp_along_curve hc1 hγ
  rwa [charSpeed1_pde_gamma_three hK hsol hmem hρ hu] at hcomp

/-- Characteristic ODE for $c_2 \circ \psi$ along a 2-characteristic curve when $\gamma = 3$. -/
theorem hasDerivAt_charSpeed2_along_flow {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ_c : ℝ → ℝ} {t : ℝ}
    (hK : 0 < K) (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hmem : (γ_c t, t) ∈ U)
    (hρ : DifferentiableAt ℝ ρ (γ_c t, t)) (hu : DifferentiableAt ℝ u (γ_c t, t))
    (hγ : HasDerivAt γ_c (charSpeed2 K 3 ρ u (γ_c t, t)) t) :
    HasDerivAt (fun s ↦ charSpeed2 K 3 ρ u (γ_c s, s))
      (-((m / (4 * γ_c t)) *
        ((charSpeed2 K 3 ρ u (γ_c t, t)) ^ 2 - (charSpeed1 K 3 ρ u (γ_c t, t)) ^ 2))) t := by
  have hc2 := differentiableAt_charSpeed2_gamma_three (K := K) hρ hu
  have hcomp := hasDerivAt_comp_along_curve hc2 hγ
  rwa [charSpeed2_pde_gamma_three hK hsol hmem hρ hu] at hcomp

/-- Exact $\gamma = 3$ temporal-derivative identity $\partial_t c_1 = -c_1 \beta$. -/
theorem partialT_charSpeed1_eq {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hK : 0 < K) (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hp : p ∈ U) (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p)
    (hc1_ne : charSpeed1 K 3 ρ u p ≠ 0) :
    partialT (charSpeed1 K 3 ρ u) p = -(charSpeed1 K 3 ρ u p * gradBeta m K 3 ρ u p) := by
  have hpde := charSpeed1_pde_gamma_three hK hsol hp hρ hu
  have hβ := gradBeta_gamma_three (m := m) (K := K) hρ hu
  rw [hβ]
  have hmul : charSpeed1 K 3 ρ u p *
      ((m / (4 * p.1)) * (((charSpeed2 K 3 ρ u p) ^ 2 - (charSpeed1 K 3 ρ u p) ^ 2) /
        charSpeed1 K 3 ρ u p)) =
      (m / (4 * p.1)) * ((charSpeed2 K 3 ρ u p) ^ 2 - (charSpeed1 K 3 ρ u p) ^ 2) := by
    field_simp [hc1_ne]
  linarith

/-- Exact $\gamma = 3$ temporal-derivative identity $\partial_t c_2 = -c_2 \alpha$. -/
theorem partialT_charSpeed2_eq {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hK : 0 < K) (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hp : p ∈ U) (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p)
    (hc2_ne : charSpeed2 K 3 ρ u p ≠ 0) :
    partialT (charSpeed2 K 3 ρ u) p = -(charSpeed2 K 3 ρ u p * gradAlpha m K 3 ρ u p) := by
  have hpde := charSpeed2_pde_gamma_three hK hsol hp hρ hu
  have hα := gradAlpha_gamma_three (m := m) (K := K) hρ hu
  rw [hα]
  have hmul : charSpeed2 K 3 ρ u p *
      ((m / (4 * p.1)) * (((charSpeed2 K 3 ρ u p) ^ 2 - (charSpeed1 K 3 ρ u p) ^ 2) /
        charSpeed2 K 3 ρ u p)) =
      (m / (4 * p.1)) * ((charSpeed2 K 3 ρ u p) ^ 2 - (charSpeed1 K 3 ρ u p) ^ 2) := by
    field_simp [hc2_ne]
  linarith

/-- Differentiability of `gradBeta m K 3 ρ u` at a point `p ∈ U` where `c₁ p ≠ 0`, for `C²`
`(ρ, u)` on open `U`. -/
theorem differentiableAt_gradBeta_gamma_three {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : IsOpen U) (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hp : p ∈ U) (hc1_ne : charSpeed1 K 3 ρ u p ≠ 0) :
    DifferentiableAt ℝ (gradBeta m K 3 ρ u) p := by
  set c₁ := charSpeed1 K 3 ρ u
  set c₂ := charSpeed2 K 3 ρ u
  have hc1_c2 : ContDiffOn ℝ 2 c₁ U := contDiffOn_charSpeed1_gamma_three hρ hu
  have hc2_c2 : ContDiffOn ℝ 2 c₂ U := contDiffOn_charSpeed2_gamma_three hρ hu
  have hc1_r_c1 : ContDiffOn ℝ 1 (partialR c₁) U := contDiffOn_partialR hU hc1_c2
  have h_eq : gradBeta m K 3 ρ u =ᶠ[𝓝 p] fun q ↦
      partialR c₁ q - (m / (4 * q.1)) * (((c₂ q) ^ 2 - (c₁ q) ^ 2) / c₁ q) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact gradBeta_gamma_three
      ((hρ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      ((hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  have hd_term : DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦
        partialR c₁ q - (m / (4 * q.1)) * (((c₂ q) ^ 2 - (c₁ q) ^ 2) / c₁ q)) p := by
    have h1 : DifferentiableAt ℝ (partialR c₁) p :=
      (hc1_r_c1.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ c₁ p :=
      (hc1_c2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ c₂ p :=
      (hc2_c2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have h4 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ m / (4 * q.1)) p :=
      (hasDerivAt_const_div_four_mul m (hsol p hp).1.ne').differentiableAt.comp p
        differentiableAt_fst
    have h5 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ((c₂ q) ^ 2 - (c₁ q) ^ 2) / c₁ q) p := by
      have hinv : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (c₁ q)⁻¹) p :=
        (hasDerivAt_inv hc1_ne).differentiableAt.comp p h2
      simpa only [div_eq_mul_inv] using ((h3.fun_pow 2).fun_sub (h2.fun_pow 2)).fun_mul hinv
    exact h1.fun_sub (h4.fun_mul h5)
  exact hd_term.congr_of_eventuallyEq h_eq

/-- Differentiability of `gradAlpha m K 3 ρ u` at a point `p ∈ U` where `c₂ p ≠ 0`, for `C²`
`(ρ, u)` on open `U`. -/
theorem differentiableAt_gradAlpha_gamma_three {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : IsOpen U) (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hp : p ∈ U) (hc2_ne : charSpeed2 K 3 ρ u p ≠ 0) :
    DifferentiableAt ℝ (gradAlpha m K 3 ρ u) p := by
  set c₁ := charSpeed1 K 3 ρ u
  set c₂ := charSpeed2 K 3 ρ u
  have hc1_c2 : ContDiffOn ℝ 2 c₁ U := contDiffOn_charSpeed1_gamma_three hρ hu
  have hc2_c2 : ContDiffOn ℝ 2 c₂ U := contDiffOn_charSpeed2_gamma_three hρ hu
  have hc2_r_c1 : ContDiffOn ℝ 1 (partialR c₂) U := contDiffOn_partialR hU hc2_c2
  have h_eq : gradAlpha m K 3 ρ u =ᶠ[𝓝 p] fun q ↦
      partialR c₂ q + (m / (4 * q.1)) * (((c₂ q) ^ 2 - (c₁ q) ^ 2) / c₂ q) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact gradAlpha_gamma_three
      ((hρ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      ((hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  have hd_term : DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦
        partialR c₂ q + (m / (4 * q.1)) * (((c₂ q) ^ 2 - (c₁ q) ^ 2) / c₂ q)) p := by
    have h1 : DifferentiableAt ℝ (partialR c₂) p :=
      (hc2_r_c1.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ c₁ p :=
      (hc1_c2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ c₂ p :=
      (hc2_c2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have h4 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ m / (4 * q.1)) p :=
      (hasDerivAt_const_div_four_mul m (hsol p hp).1.ne').differentiableAt.comp p
        differentiableAt_fst
    have h5 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ((c₂ q) ^ 2 - (c₁ q) ^ 2) / c₂ q) p := by
      have hinv : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (c₂ q)⁻¹) p :=
        (hasDerivAt_inv hc2_ne).differentiableAt.comp p h3
      simpa only [div_eq_mul_inv] using ((h3.fun_pow 2).fun_sub (h2.fun_pow 2)).fun_mul hinv
    exact h1.fun_add (h4.fun_mul h5)
  exact hd_term.congr_of_eventuallyEq h_eq

/-- Riccati transport PDE for $\beta$ when $\gamma = 3$:
$\partial_t \beta + c_1 \partial_r \beta = -\beta^2 + \frac{m c_2^2}{2 r c_1}(\alpha - \beta)$,
proved from `C²` classical solutions via Clairaut symmetry of mixed partials. -/
theorem gradBeta_pde_gamma_three {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : IsOpen U) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hp : p ∈ U) (hc1_ne : charSpeed1 K 3 ρ u p ≠ 0) (hc2_ne : charSpeed2 K 3 ρ u p ≠ 0) :
    partialT (gradBeta m K 3 ρ u) p + charSpeed1 K 3 ρ u p * partialR (gradBeta m K 3 ρ u) p =
      -(gradBeta m K 3 ρ u p) ^ 2 +
        (m * (charSpeed2 K 3 ρ u p) ^ 2 / (2 * p.1 * charSpeed1 K 3 ρ u p)) *
          (gradAlpha m K 3 ρ u p - gradBeta m K 3 ρ u p) := by
  set c₁ := charSpeed1 K 3 ρ u
  set c₂ := charSpeed2 K 3 ρ u
  set α := gradAlpha m K 3 ρ u
  set β := gradBeta m K 3 ρ u
  have hc1_c2 : ContDiffOn ℝ 2 c₁ U := contDiffOn_charSpeed1_gamma_three hρ hu
  have hc2_c2 : ContDiffOn ℝ 2 c₂ U := contDiffOn_charSpeed2_gamma_three hρ hu
  have hr_pos : 0 < p.1 := (hsol p hp).1
  have hr_ne : p.1 ≠ 0 := hr_pos.ne'
  have hc1_diff : DifferentiableAt ℝ c₁ p :=
    (hc1_c2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hc2_diff : DifferentiableAt ℝ c₂ p :=
    (hc2_c2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hc1_r_diff : DifferentiableAt ℝ (partialR c₁) p :=
    ((contDiffOn_partialR hU hc1_c2).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hc1_t_diff : DifferentiableAt ℝ (partialT c₁) p :=
    ((contDiffOn_partialT hU hc1_c2).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hpde_ev :
      (fun r' ↦ partialT c₁ (r', p.2) + c₁ (r', p.2) * partialR c₁ (r', p.2)) =ᶠ[𝓝 p.1]
      (fun r' ↦ (m / (4 * r')) * ((c₂ (r', p.2)) ^ 2 - (c₁ (r', p.2)) ^ 2)) := by
    have hnb : (fun r' ↦ (r', p.2)) ⁻¹' U ∈ 𝓝 p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
    filter_upwards [hnb] with r' hr'
    exact charSpeed1_pde_gamma_three hK hsol hr'
      ((hρ.contDiffAt (hU.mem_nhds hr')).differentiableAt (by simp))
      ((hu.contDiffAt (hU.mem_nhds hr')).differentiableAt (by simp))
  have hlhs_d : HasDerivAt
      (fun r' ↦ partialT c₁ (r', p.2) + c₁ (r', p.2) * partialR c₁ (r', p.2))
      (partialR (partialT c₁) p +
        (partialR c₁ p * partialR c₁ p + c₁ p * partialR (partialR c₁) p)) p.1 :=
    (hasDerivAt_partialR hc1_t_diff).fun_add
      ((hasDerivAt_partialR hc1_diff).fun_mul (hasDerivAt_partialR hc1_r_diff))
  have hrhs_d : HasDerivAt
      (fun r' ↦ (m / (4 * r')) * ((c₂ (r', p.2)) ^ 2 - (c₁ (r', p.2)) ^ 2))
      ((-(m / (4 * (p.1) ^ 2))) * ((c₂ p) ^ 2 - (c₁ p) ^ 2) +
        (m / (4 * p.1)) * (2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p)) p.1 :=
    (hasDerivAt_const_div_four_mul m hr_ne).fun_mul
      ((hasDerivAt_fun_sq (hasDerivAt_partialR hc2_diff)).fun_sub
        (hasDerivAt_fun_sq (hasDerivAt_partialR hc1_diff)))
  have hdiff_r : partialR (partialT c₁) p +
      (partialR c₁ p * partialR c₁ p + c₁ p * partialR (partialR c₁) p) =
      (-(m / (4 * (p.1) ^ 2))) * ((c₂ p) ^ 2 - (c₁ p) ^ 2) +
        (m / (4 * p.1)) * (2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) :=
    (hlhs_d.congr_of_eventuallyEq hpde_ev.symm).unique hrhs_d
  have hclairaut : partialT (partialR c₁) p = partialR (partialT c₁) p :=
    partialT_partialR_eq_partialR_partialT hU hc1_c2 hp
  let Q : ℝ × ℝ → ℝ := fun q ↦ (m / (4 * q.1)) * (((c₂ q) ^ 2 - (c₁ q) ^ 2) / c₁ q)
  have hβ_ev : β =ᶠ[𝓝 p] fun q ↦ partialR c₁ q - Q q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact gradBeta_gamma_three
      ((hρ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      ((hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  have hQt_d : HasDerivAt (fun t' ↦ Q (p.1, t'))
      ((m / (4 * p.1)) *
        (((2 * c₂ p * partialT c₂ p - 2 * c₁ p * partialT c₁ p) * c₁ p -
          ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialT c₁ p) / (c₁ p) ^ 2)) p.2 :=
    (((hasDerivAt_fun_sq (hasDerivAt_partialT hc2_diff)).fun_sub
      (hasDerivAt_fun_sq (hasDerivAt_partialT hc1_diff))).fun_div
      (hasDerivAt_partialT hc1_diff) hc1_ne).const_mul (m / (4 * p.1))
  have hQr_d : HasDerivAt (fun r' ↦ Q (r', p.2))
      ((-(m / (4 * (p.1) ^ 2))) * (((c₂ p) ^ 2 - (c₁ p) ^ 2) / c₁ p) +
        (m / (4 * p.1)) *
          (((2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) * c₁ p -
            ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialR c₁ p) / (c₁ p) ^ 2)) p.1 :=
    (hasDerivAt_const_div_four_mul m hr_ne).fun_mul
      (((hasDerivAt_fun_sq (hasDerivAt_partialR hc2_diff)).fun_sub
        (hasDerivAt_fun_sq (hasDerivAt_partialR hc1_diff))).fun_div
        (hasDerivAt_partialR hc1_diff) hc1_ne)
  have hβt : partialT β p = partialT (partialR c₁) p -
      (m / (4 * p.1)) *
        (((2 * c₂ p * partialT c₂ p - 2 * c₁ p * partialT c₁ p) * c₁ p -
          ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialT c₁ p) / (c₁ p) ^ 2) := by
    have hd := (hasDerivAt_partialT hc1_r_diff).fun_sub hQt_d
    exact (hd.congr_of_eventuallyEq
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hβ_ev)).deriv
  have hβr : partialR β p = partialR (partialR c₁) p -
      ((-(m / (4 * (p.1) ^ 2))) * (((c₂ p) ^ 2 - (c₁ p) ^ 2) / c₁ p) +
        (m / (4 * p.1)) *
          (((2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) * c₁ p -
            ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialR c₁ p) / (c₁ p) ^ 2)) := by
    have hd := (hasDerivAt_partialR hc1_r_diff).fun_sub hQr_d
    exact (hd.congr_of_eventuallyEq
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hβ_ev)).deriv
  have hρ_d : DifferentiableAt ℝ ρ p :=
    (hρ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hu_d : DifferentiableAt ℝ u p :=
    (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have htc1 : partialT c₁ p = -(c₁ p * β p) := partialT_charSpeed1_eq hK hsol hp hρ_d hu_d hc1_ne
  have htc2 : partialT c₂ p = -(c₂ p * α p) := partialT_charSpeed2_eq hK hsol hp hρ_d hu_d hc2_ne
  have hrc1 : partialR c₁ p = β p + Q p := by
    have hβ0 : β p = partialR c₁ p - Q p := gradBeta_gamma_three hρ_d hu_d
    linarith
  rw [hβt, hβr, hclairaut]
  have hcomb : partialR (partialT c₁) p + c₁ p * partialR (partialR c₁) p =
      (-(m / (4 * (p.1) ^ 2))) * ((c₂ p) ^ 2 - (c₁ p) ^ 2) +
        (m / (4 * p.1)) * (2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) -
        partialR c₁ p * partialR c₁ p := by linarith
  have hre : partialR (partialT c₁) p -
      (m / (4 * p.1)) *
        (((2 * c₂ p * partialT c₂ p - 2 * c₁ p * partialT c₁ p) * c₁ p -
          ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialT c₁ p) / (c₁ p) ^ 2) +
      c₁ p * (partialR (partialR c₁) p -
        ((-(m / (4 * (p.1) ^ 2))) * (((c₂ p) ^ 2 - (c₁ p) ^ 2) / c₁ p) +
          (m / (4 * p.1)) *
            (((2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) * c₁ p -
              ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialR c₁ p) / (c₁ p) ^ 2))) =
      (partialR (partialT c₁) p + c₁ p * partialR (partialR c₁) p) -
        (m / (4 * p.1)) *
          (((2 * c₂ p * partialT c₂ p - 2 * c₁ p * partialT c₁ p) * c₁ p -
            ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialT c₁ p) / (c₁ p) ^ 2) -
        c₁ p * ((-(m / (4 * (p.1) ^ 2))) * (((c₂ p) ^ 2 - (c₁ p) ^ 2) / c₁ p) +
          (m / (4 * p.1)) *
            (((2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) * c₁ p -
              ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialR c₁ p) / (c₁ p) ^ 2)) := by ring
  rw [hre, hcomb, htc1, htc2, hrc1]
  dsimp only [Q]
  field_simp [hr_ne, hc1_ne]
  ring

/-- Riccati transport PDE for $\alpha$ when $\gamma = 3$:
$\partial_t \alpha + c_2 \partial_r \alpha = -\alpha^2 + \frac{m c_1^2}{2 r c_2}(\beta - \alpha)$,
proved from `C²` classical solutions via Clairaut symmetry of mixed partials. -/
theorem gradAlpha_pde_gamma_three {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : IsOpen U) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hp : p ∈ U) (hc1_ne : charSpeed1 K 3 ρ u p ≠ 0) (hc2_ne : charSpeed2 K 3 ρ u p ≠ 0) :
    partialT (gradAlpha m K 3 ρ u) p + charSpeed2 K 3 ρ u p * partialR (gradAlpha m K 3 ρ u) p =
      -(gradAlpha m K 3 ρ u p) ^ 2 +
        (m * (charSpeed1 K 3 ρ u p) ^ 2 / (2 * p.1 * charSpeed2 K 3 ρ u p)) *
          (gradBeta m K 3 ρ u p - gradAlpha m K 3 ρ u p) := by
  set c₁ := charSpeed1 K 3 ρ u
  set c₂ := charSpeed2 K 3 ρ u
  set α := gradAlpha m K 3 ρ u
  set β := gradBeta m K 3 ρ u
  have hc1_c2 : ContDiffOn ℝ 2 c₁ U := contDiffOn_charSpeed1_gamma_three hρ hu
  have hc2_c2 : ContDiffOn ℝ 2 c₂ U := contDiffOn_charSpeed2_gamma_three hρ hu
  have hr_pos : 0 < p.1 := (hsol p hp).1
  have hr_ne : p.1 ≠ 0 := hr_pos.ne'
  have hc1_diff : DifferentiableAt ℝ c₁ p :=
    (hc1_c2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hc2_diff : DifferentiableAt ℝ c₂ p :=
    (hc2_c2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hc2_r_diff : DifferentiableAt ℝ (partialR c₂) p :=
    ((contDiffOn_partialR hU hc2_c2).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hc2_t_diff : DifferentiableAt ℝ (partialT c₂) p :=
    ((contDiffOn_partialT hU hc2_c2).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hpde_ev :
      (fun r' ↦ partialT c₂ (r', p.2) + c₂ (r', p.2) * partialR c₂ (r', p.2)) =ᶠ[𝓝 p.1]
      (fun r' ↦ -((m / (4 * r')) * ((c₂ (r', p.2)) ^ 2 - (c₁ (r', p.2)) ^ 2))) := by
    have hnb : (fun r' ↦ (r', p.2)) ⁻¹' U ∈ 𝓝 p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
    filter_upwards [hnb] with r' hr'
    exact charSpeed2_pde_gamma_three hK hsol hr'
      ((hρ.contDiffAt (hU.mem_nhds hr')).differentiableAt (by simp))
      ((hu.contDiffAt (hU.mem_nhds hr')).differentiableAt (by simp))
  have hlhs_d : HasDerivAt
      (fun r' ↦ partialT c₂ (r', p.2) + c₂ (r', p.2) * partialR c₂ (r', p.2))
      (partialR (partialT c₂) p +
        (partialR c₂ p * partialR c₂ p + c₂ p * partialR (partialR c₂) p)) p.1 :=
    (hasDerivAt_partialR hc2_t_diff).fun_add
      ((hasDerivAt_partialR hc2_diff).fun_mul (hasDerivAt_partialR hc2_r_diff))
  have hrhs_d : HasDerivAt
      (fun r' ↦ -((m / (4 * r')) * ((c₂ (r', p.2)) ^ 2 - (c₁ (r', p.2)) ^ 2)))
      (-((-(m / (4 * (p.1) ^ 2))) * ((c₂ p) ^ 2 - (c₁ p) ^ 2) +
        (m / (4 * p.1)) * (2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p))) p.1 :=
    ((hasDerivAt_const_div_four_mul m hr_ne).fun_mul
      ((hasDerivAt_fun_sq (hasDerivAt_partialR hc2_diff)).fun_sub
        (hasDerivAt_fun_sq (hasDerivAt_partialR hc1_diff)))).fun_neg
  have hdiff_r : partialR (partialT c₂) p +
      (partialR c₂ p * partialR c₂ p + c₂ p * partialR (partialR c₂) p) =
      -((-(m / (4 * (p.1) ^ 2))) * ((c₂ p) ^ 2 - (c₁ p) ^ 2) +
        (m / (4 * p.1)) * (2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p)) :=
    (hlhs_d.congr_of_eventuallyEq hpde_ev.symm).unique hrhs_d
  have hclairaut : partialT (partialR c₂) p = partialR (partialT c₂) p :=
    partialT_partialR_eq_partialR_partialT hU hc2_c2 hp
  let Q : ℝ × ℝ → ℝ := fun q ↦ (m / (4 * q.1)) * (((c₂ q) ^ 2 - (c₁ q) ^ 2) / c₂ q)
  have hα_ev : α =ᶠ[𝓝 p] fun q ↦ partialR c₂ q + Q q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact gradAlpha_gamma_three
      ((hρ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      ((hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  have hQt_d : HasDerivAt (fun t' ↦ Q (p.1, t'))
      ((m / (4 * p.1)) *
        (((2 * c₂ p * partialT c₂ p - 2 * c₁ p * partialT c₁ p) * c₂ p -
          ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialT c₂ p) / (c₂ p) ^ 2)) p.2 :=
    (((hasDerivAt_fun_sq (hasDerivAt_partialT hc2_diff)).fun_sub
      (hasDerivAt_fun_sq (hasDerivAt_partialT hc1_diff))).fun_div
      (hasDerivAt_partialT hc2_diff) hc2_ne).const_mul (m / (4 * p.1))
  have hQr_d : HasDerivAt (fun r' ↦ Q (r', p.2))
      ((-(m / (4 * (p.1) ^ 2))) * (((c₂ p) ^ 2 - (c₁ p) ^ 2) / c₂ p) +
        (m / (4 * p.1)) *
          (((2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) * c₂ p -
            ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialR c₂ p) / (c₂ p) ^ 2)) p.1 :=
    (hasDerivAt_const_div_four_mul m hr_ne).fun_mul
      (((hasDerivAt_fun_sq (hasDerivAt_partialR hc2_diff)).fun_sub
        (hasDerivAt_fun_sq (hasDerivAt_partialR hc1_diff))).fun_div
        (hasDerivAt_partialR hc2_diff) hc2_ne)
  have hαt : partialT α p = partialT (partialR c₂) p +
      (m / (4 * p.1)) *
        (((2 * c₂ p * partialT c₂ p - 2 * c₁ p * partialT c₁ p) * c₂ p -
          ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialT c₂ p) / (c₂ p) ^ 2) := by
    have hd := (hasDerivAt_partialT hc2_r_diff).fun_add hQt_d
    exact (hd.congr_of_eventuallyEq
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hα_ev)).deriv
  have hαr : partialR α p = partialR (partialR c₂) p +
      ((-(m / (4 * (p.1) ^ 2))) * (((c₂ p) ^ 2 - (c₁ p) ^ 2) / c₂ p) +
        (m / (4 * p.1)) *
          (((2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) * c₂ p -
            ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialR c₂ p) / (c₂ p) ^ 2)) := by
    have hd := (hasDerivAt_partialR hc2_r_diff).fun_add hQr_d
    exact (hd.congr_of_eventuallyEq
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hα_ev)).deriv
  have hρ_d : DifferentiableAt ℝ ρ p :=
    (hρ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hu_d : DifferentiableAt ℝ u p :=
    (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have htc1 : partialT c₁ p = -(c₁ p * β p) := partialT_charSpeed1_eq hK hsol hp hρ_d hu_d hc1_ne
  have htc2 : partialT c₂ p = -(c₂ p * α p) := partialT_charSpeed2_eq hK hsol hp hρ_d hu_d hc2_ne
  have hrc2 : partialR c₂ p = α p - Q p := by
    have hα0 : α p = partialR c₂ p + Q p := gradAlpha_gamma_three hρ_d hu_d
    linarith
  rw [hαt, hαr, hclairaut]
  have hcomb : partialR (partialT c₂) p + c₂ p * partialR (partialR c₂) p =
      -((-(m / (4 * (p.1) ^ 2))) * ((c₂ p) ^ 2 - (c₁ p) ^ 2) +
        (m / (4 * p.1)) * (2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p)) -
        partialR c₂ p * partialR c₂ p := by linarith
  have hre : partialR (partialT c₂) p +
      (m / (4 * p.1)) *
        (((2 * c₂ p * partialT c₂ p - 2 * c₁ p * partialT c₁ p) * c₂ p -
          ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialT c₂ p) / (c₂ p) ^ 2) +
      c₂ p * (partialR (partialR c₂) p +
        ((-(m / (4 * (p.1) ^ 2))) * (((c₂ p) ^ 2 - (c₁ p) ^ 2) / c₂ p) +
          (m / (4 * p.1)) *
            (((2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) * c₂ p -
              ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialR c₂ p) / (c₂ p) ^ 2))) =
      (partialR (partialT c₂) p + c₂ p * partialR (partialR c₂) p) +
        (m / (4 * p.1)) *
          (((2 * c₂ p * partialT c₂ p - 2 * c₁ p * partialT c₁ p) * c₂ p -
            ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialT c₂ p) / (c₂ p) ^ 2) +
        c₂ p * ((-(m / (4 * (p.1) ^ 2))) * (((c₂ p) ^ 2 - (c₁ p) ^ 2) / c₂ p) +
          (m / (4 * p.1)) *
            (((2 * c₂ p * partialR c₂ p - 2 * c₁ p * partialR c₁ p) * c₂ p -
              ((c₂ p) ^ 2 - (c₁ p) ^ 2) * partialR c₂ p) / (c₂ p) ^ 2)) := by ring
  rw [hre, hcomb, htc1, htc2, hrc2]
  dsimp only [Q]
  field_simp [hr_ne, hc2_ne]
  ring

/-- Riccati ODE for $\beta \circ \xi$ along a 1-characteristic curve when $\gamma = 3$. -/
theorem hasDerivAt_gradBeta_along_flow {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ_c : ℝ → ℝ} {t : ℝ}
    (hU : IsOpen U) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ_c t, t) ∈ U)
    (hc1_ne : charSpeed1 K 3 ρ u (γ_c t, t) ≠ 0)
    (hc2_ne : charSpeed2 K 3 ρ u (γ_c t, t) ≠ 0)
    (hγ : HasDerivAt γ_c (charSpeed1 K 3 ρ u (γ_c t, t)) t) :
    HasDerivAt (fun s ↦ gradBeta m K 3 ρ u (γ_c s, s))
      (-(gradBeta m K 3 ρ u (γ_c t, t)) ^ 2 +
        (m * (charSpeed2 K 3 ρ u (γ_c t, t)) ^ 2 /
          (2 * γ_c t * charSpeed1 K 3 ρ u (γ_c t, t))) *
          (gradAlpha m K 3 ρ u (γ_c t, t) - gradBeta m K 3 ρ u (γ_c t, t))) t := by
  have hβd := differentiableAt_gradBeta_gamma_three hU hsol hρ hu hmem hc1_ne
  have hcomp := hasDerivAt_comp_along_curve hβd hγ
  rwa [gradBeta_pde_gamma_three hU hK hsol hρ hu hmem hc1_ne hc2_ne] at hcomp

/-- Riccati ODE for $\alpha \circ \psi$ along a 2-characteristic curve when $\gamma = 3$. -/
theorem hasDerivAt_gradAlpha_along_flow {m K : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} {γ_c : ℝ → ℝ} {t : ℝ}
    (hU : IsOpen U) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hmem : (γ_c t, t) ∈ U)
    (hc1_ne : charSpeed1 K 3 ρ u (γ_c t, t) ≠ 0)
    (hc2_ne : charSpeed2 K 3 ρ u (γ_c t, t) ≠ 0)
    (hγ : HasDerivAt γ_c (charSpeed2 K 3 ρ u (γ_c t, t)) t) :
    HasDerivAt (fun s ↦ gradAlpha m K 3 ρ u (γ_c s, s))
      (-(gradAlpha m K 3 ρ u (γ_c t, t)) ^ 2 +
        (m * (charSpeed1 K 3 ρ u (γ_c t, t)) ^ 2 /
          (2 * γ_c t * charSpeed2 K 3 ρ u (γ_c t, t))) *
          (gradBeta m K 3 ρ u (γ_c t, t) - gradAlpha m K 3 ρ u (γ_c t, t))) t := by
  have hαd := differentiableAt_gradAlpha_gamma_three hU hsol hρ hu hmem hc2_ne
  have hcomp := hasDerivAt_comp_along_curve hαd hγ
  rwa [gradAlpha_pde_gamma_three hU hK hsol hρ hu hmem hc1_ne hc2_ne] at hcomp

end GammaThree

end Papers.arxiv_2603_09929

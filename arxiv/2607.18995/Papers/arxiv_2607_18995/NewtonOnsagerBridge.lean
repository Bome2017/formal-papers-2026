module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2607_18995.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Block

/-!
# Newton-to-Onsager Mapping, Mechanical Energy Conservation, and Column Realisations

Formalizes the energy-normalised Newton-to-Onsager contact mapping, exact mechanical energy
conservation, strain-controlled wall-spring velocity envelope, and $N_c$-contact column nullity in
Part 3 Supplement §S3 of `arXiv:2607.18995v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.18995».newtonNormFlux`,
  `Papers.«arxiv-2607.18995».kineticEnergy_newtonNormFlux`,
  `Papers.«arxiv-2607.18995».hasDerivAt_newtonNormFlux`,
  `Papers.«arxiv-2607.18995».hasDerivAt_newtonNormFlux_zero_stiffness`,
  `Papers.«arxiv-2607.18995».hasDerivAt_newtonNormFlux_relative_contact`
* `Papers.«arxiv-2607.18995».newtonEnergy`, `Papers.«arxiv-2607.18995».hasDerivAt_newtonEnergy`,
  `Papers.«arxiv-2607.18995».newtonEnergy_eq_initial`,
  `Papers.«arxiv-2607.18995».clamped_wall_velocity_envelope`,
  `Papers.«arxiv-2607.18995».wallReactionForce`,
  `Papers.«arxiv-2607.18995».hasDerivAt_wall_impulse_momentum`
* `Papers.«arxiv-2607.18995».blockDiagVMC`, `Papers.«arxiv-2607.18995».contactNullMode`,
  `Papers.«arxiv-2607.18995».finrank_ker_blockDiagVMC`,
  `Papers.«arxiv-2607.18995».blockDiagVMC_axialEnd_vs_bodyForcing_activation`,
  `Papers.«arxiv-2607.18995».finrank_ker_skewChain_odd_eq_one`

## Source correspondence

* `Paper3_Upscaling_Supplement.tex` (`arXiv:2607.18995v1`) §S3: `\label{sec:S3}`,
  `\label{eq:nm_x}`, `\label{eq:nm_th}`, `\label{eq:nm_y}`, `\label{eq:flux_definition}`,
  `\label{eq:Vdot}`, `\label{eq:Mdot}`, `\label{eq:Cdot}`, `\label{eq:energy_normalised}`,
  `\label{eq:L_block}`, `\label{sec:S3_verification}`, `\label{fig:newton_verification}`.
-/

public section

namespace Papers.arxiv_2607_18995

open Matrix

private lemma eq_const_of_hasDerivAt_zero_aux {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

private lemma vmc_norm_sq_pos {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) : 0 < lVM ^ 2 + lMC ^ 2 :=
  hω.elim (fun h ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg lMC))
    (fun h ↦ add_pos_of_nonneg_of_pos (sq_nonneg lVM) (sq_pos_of_ne_zero h))

/-! ### 1. Energy-Normalised Newton-to-Onsager Contact Mapping -/

/-- Energy-normalised VMC channel flux vector
$\widetilde{\mathbf{q}} = (\sqrt{m}\,V, \sqrt{m}\,M, \sqrt{I}\,\omega_\theta)^T$. -/
noncomputable def newtonNormFlux (m I_rot v_x v_s ω_θ : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt m * v_x, Real.sqrt m * v_s, Real.sqrt I_rot * ω_θ]
theorem newtonNormFlux_def (m I_rot v_x v_s ω_θ : ℝ) :
    newtonNormFlux m I_rot v_x v_s ω_θ =
      ![Real.sqrt m * v_x, Real.sqrt m * v_s, Real.sqrt I_rot * ω_θ] := by rfl
@[simp] theorem newtonNormFlux_zero (m I_rot v_x v_s ω_θ : ℝ) :
    newtonNormFlux m I_rot v_x v_s ω_θ 0 = Real.sqrt m * v_x := by rfl
@[simp] theorem newtonNormFlux_one (m I_rot v_x v_s ω_θ : ℝ) :
    newtonNormFlux m I_rot v_x v_s ω_θ 1 = Real.sqrt m * v_s := by rfl
@[simp] theorem newtonNormFlux_two (m I_rot v_x v_s ω_θ : ℝ) :
    newtonNormFlux m I_rot v_x v_s ω_θ 2 = Real.sqrt I_rot * ω_θ := by rfl

/-- Energy normalisation equates $\frac{1}{2}\|\widetilde{\mathbf{q}}\|^2$ to the physical
translational-rotational kinetic energy. -/
theorem kineticEnergy_newtonNormFlux {m I_rot : ℝ} (hm : 0 ≤ m) (hI : 0 ≤ I_rot)
    (v_x v_s ω_θ : ℝ) :
    (2⁻¹ : ℝ) * dotProduct (newtonNormFlux m I_rot v_x v_s ω_θ)
        (newtonNormFlux m I_rot v_x v_s ω_θ) =
      (2⁻¹ : ℝ) * (m * v_x ^ 2 + m * v_s ^ 2 + I_rot * ω_θ ^ 2) := by
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, newtonNormFlux_zero,
    newtonNormFlux_one, newtonNormFlux_two]
  linear_combination (2⁻¹ : ℝ) * v_x ^ 2 * Real.mul_self_sqrt hm +
    (2⁻¹ : ℝ) * v_s ^ 2 * Real.mul_self_sqrt hm +
    (2⁻¹ : ℝ) * ω_θ ^ 2 * Real.mul_self_sqrt hI

/-- Finite-stiffness Newton-to-Onsager time derivative of `newtonNormFlux`, isolating the
skew-symmetric VMC block ($L_{VM} = \alpha_{VM}/m$, $L_{MC} = \alpha_{MC}/\sqrt{m I}$) from
elastic spring restoring terms. -/
theorem hasDerivAt_newtonNormFlux {m I_rot : ℝ} (hm : 0 < m) (hI : 0 < I_rot)
    {k_x k_s k_θ α_VM α_MC f₀ : ℝ} {x s θ v_x v_s ω_θ : ℝ → ℝ} {a_x a_s a_θ t : ℝ}
    (hv_x : HasDerivAt v_x a_x t) (hv_s : HasDerivAt v_s a_s t) (hω_θ : HasDerivAt ω_θ a_θ t)
    (hm_x : m * a_x = -k_x * x t + α_VM * v_s t + f₀)
    (hm_s : m * a_s = -k_s * s t - α_VM * v_x t + α_MC * ω_θ t)
    (hI_θ : I_rot * a_θ = -k_θ * θ t - α_MC * v_s t) :
    HasDerivAt (fun τ ↦ newtonNormFlux m I_rot (v_x τ) (v_s τ) (ω_θ τ))
      (vmcContactMatrix (α_VM / m) (α_MC / Real.sqrt (m * I_rot)) *ᵥ
        newtonNormFlux m I_rot (v_x t) (v_s t) (ω_θ t) +
        ![-(k_x / Real.sqrt m) * x t, -(k_s / Real.sqrt m) * s t,
          -(k_θ / Real.sqrt I_rot) * θ t] +
        axialForcing 3 (f₀ / Real.sqrt m)) t := by
  have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hsI_ne : Real.sqrt I_rot ≠ 0 := (Real.sqrt_pos.mpr hI).ne'
  have hm_x' : Real.sqrt m ^ 2 * a_x = -k_x * x t + α_VM * v_s t + f₀ := by
    rwa [Real.sq_sqrt hm.le]
  have hm_s' : Real.sqrt m ^ 2 * a_s = -k_s * s t - α_VM * v_x t + α_MC * ω_θ t := by
    rwa [Real.sq_sqrt hm.le]
  have hI_θ' : Real.sqrt I_rot ^ 2 * a_θ = -k_θ * θ t - α_MC * v_s t := by
    rwa [Real.sq_sqrt hI.le]
  have hdiv_m : α_VM / m = α_VM / Real.sqrt m ^ 2 := by rw [Real.sq_sqrt hm.le]
  have hmul_sqrt : Real.sqrt (m * I_rot) = Real.sqrt m * Real.sqrt I_rot :=
    Real.sqrt_mul hm.le I_rot
  rw [hasDerivAt_pi]; intro i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, newtonNormFlux_zero,
      newtonNormFlux_one, newtonNormFlux_two, vmcContactMatrix_def, vmcSkewFull_def,
      Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, of_apply,
      cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, axialForcing_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      hdiv_m, hmul_sqrt]
  · convert hv_x.const_mul (Real.sqrt m) using 1
    field_simp [hsm_ne]; linear_combination -hm_x'
  · convert hv_s.const_mul (Real.sqrt m) using 1
    field_simp [hsm_ne, hsI_ne]; linear_combination -hm_s'
  · convert hω_θ.const_mul (Real.sqrt I_rot) using 1
    field_simp [hsm_ne, hsI_ne]; linear_combination -hI_θ'

/-- Exact Newton-to-Onsager Gateway reduction in the conservative zero-stiffness limit
($k_x = k_s = k_\theta = 0$). -/
theorem hasDerivAt_newtonNormFlux_zero_stiffness {m I_rot : ℝ} (hm : 0 < m) (hI : 0 < I_rot)
    {α_VM α_MC f₀ : ℝ} {v_x v_s ω_θ : ℝ → ℝ} {a_x a_s a_θ t : ℝ}
    (hv_x : HasDerivAt v_x a_x t) (hv_s : HasDerivAt v_s a_s t) (hω_θ : HasDerivAt ω_θ a_θ t)
    (hm_x : m * a_x = α_VM * v_s t + f₀)
    (hm_s : m * a_s = -α_VM * v_x t + α_MC * ω_θ t)
    (hI_θ : I_rot * a_θ = -α_MC * v_s t) :
    HasDerivAt (fun τ ↦ newtonNormFlux m I_rot (v_x τ) (v_s τ) (ω_θ τ))
      (vmcContactMatrix (α_VM / m) (α_MC / Real.sqrt (m * I_rot)) *ᵥ
        newtonNormFlux m I_rot (v_x t) (v_s t) (ω_θ t) +
        axialForcing 3 (f₀ / Real.sqrt m)) t := by
  have h := hasDerivAt_newtonNormFlux hm hI (k_x := 0) (k_s := 0) (k_θ := 0)
    (α_VM := α_VM) (α_MC := α_MC) (f₀ := f₀) (x := fun _ ↦ 0) (s := fun _ ↦ 0) (θ := fun _ ↦ 0)
    hv_x hv_s hω_θ (by linarith) (by linarith) (by linarith)
  have hzero : ![-((0 : ℝ) / Real.sqrt m) * 0, -((0 : ℝ) / Real.sqrt m) * 0,
      -((0 : ℝ) / Real.sqrt I_rot) * 0] = (0 : Fin 3 → ℝ) := by ext i; fin_cases i <;> simp
  simpa only [hzero, add_zero] using h

/-- Relative-velocity contact mapping: for two adjacent grains satisfying the conservative
gyroscopic Newton equations, the contact-level relative flux satisfies the same VMC Onsager
equation under differential axial forcing $\Delta_c f_x$. -/
theorem hasDerivAt_newtonNormFlux_relative_contact {m I_rot : ℝ} (hm : 0 < m) (hI : 0 < I_rot)
    {α_VM α_MC f₁ f₀ : ℝ} {vx₁ vs₁ ω₁ vx₀ vs₀ ω₀ : ℝ → ℝ} {ax₁ as₁ aθ₁ ax₀ as₀ aθ₀ t : ℝ}
    (hvx₁ : HasDerivAt vx₁ ax₁ t) (hvs₁ : HasDerivAt vs₁ as₁ t) (hω₁ : HasDerivAt ω₁ aθ₁ t)
    (hvx₀ : HasDerivAt vx₀ ax₀ t) (hvs₀ : HasDerivAt vs₀ as₀ t) (hω₀ : HasDerivAt ω₀ aθ₀ t)
    (hmx₁ : m * ax₁ = α_VM * vs₁ t + f₁) (hms₁ : m * as₁ = -α_VM * vx₁ t + α_MC * ω₁ t)
    (hIθ₁ : I_rot * aθ₁ = -α_MC * vs₁ t) (hmx₀ : m * ax₀ = α_VM * vs₀ t + f₀)
    (hms₀ : m * as₀ = -α_VM * vx₀ t + α_MC * ω₀ t) (hIθ₀ : I_rot * aθ₀ = -α_MC * vs₀ t) :
    HasDerivAt
      (fun τ ↦ newtonNormFlux m I_rot (vx₁ τ - vx₀ τ) (vs₁ τ - vs₀ τ) (ω₁ τ - ω₀ τ))
      (vmcContactMatrix (α_VM / m) (α_MC / Real.sqrt (m * I_rot)) *ᵥ
        newtonNormFlux m I_rot (vx₁ t - vx₀ t) (vs₁ t - vs₀ t) (ω₁ t - ω₀ t) +
        axialForcing 3 ((f₁ - f₀) / Real.sqrt m)) t :=
  hasDerivAt_newtonNormFlux_zero_stiffness hm hI (hvx₁.sub hvx₀) (hvs₁.sub hvs₀) (hω₁.sub hω₀)
    (by linear_combination hmx₁ - hmx₀) (by linear_combination hms₁ - hms₀)
    (by linear_combination hIθ₁ - hIθ₀)

/-! ### 2. Mechanical Energy Conservation and Clamped Wall Envelope -/

/-- Total mechanical energy
$H = \frac{1}{2}(m v_x^2 + m v_s^2 + I \omega_\theta^2) +
\frac{1}{2}(k_x x^2 + k_s s^2 + k_\theta \theta^2) - f_0 x$
of the gyroscopic linear Newton contact system. -/
noncomputable def newtonEnergy (m I_rot k_x k_s k_θ f₀ x s θ v_x v_s ω_θ : ℝ) : ℝ :=
  (2⁻¹ : ℝ) * (m * v_x ^ 2 + m * v_s ^ 2 + I_rot * ω_θ ^ 2) +
    (2⁻¹ : ℝ) * (k_x * x ^ 2 + k_s * s ^ 2 + k_θ * θ ^ 2) - f₀ * x
theorem newtonEnergy_def (m I_rot k_x k_s k_θ f₀ x s θ v_x v_s ω_θ : ℝ) :
    newtonEnergy m I_rot k_x k_s k_θ f₀ x s θ v_x v_s ω_θ =
      (2⁻¹ : ℝ) * (m * v_x ^ 2 + m * v_s ^ 2 + I_rot * ω_θ ^ 2) +
        (2⁻¹ : ℝ) * (k_x * x ^ 2 + k_s * s ^ 2 + k_θ * θ ^ 2) - f₀ * x := by rfl
@[simp] theorem newtonEnergy_zero_state (m I_rot k_x k_s k_θ f₀ : ℝ) :
    newtonEnergy m I_rot k_x k_s k_θ f₀ 0 0 0 0 0 0 = 0 := by simp [newtonEnergy_def]

private lemma hasDerivAt_sq_aux {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun τ ↦ f τ ^ 2) (2 * f t * d) t := by
  convert hf.fun_mul hf using 1
  · funext τ; exact sq (f τ)
  · ring

/-- Exact instantaneous mechanical energy conservation $dH/dt = 0$ along any trajectory of the
gyroscopic Newton system at arbitrary stiffnesses $k_x, k_s, k_\theta$. -/
theorem hasDerivAt_newtonEnergy {m I_rot k_x k_s k_θ α_VM α_MC f₀ : ℝ}
    {x s θ v_x v_s ω_θ : ℝ → ℝ} {a_x a_s a_θ t : ℝ}
    (hx : HasDerivAt x (v_x t) t) (hs : HasDerivAt s (v_s t) t) (hθ : HasDerivAt θ (ω_θ t) t)
    (hv_x : HasDerivAt v_x a_x t) (hv_s : HasDerivAt v_s a_s t) (hω_θ : HasDerivAt ω_θ a_θ t)
    (hm_x : m * a_x = -k_x * x t + α_VM * v_s t + f₀)
    (hm_s : m * a_s = -k_s * s t - α_VM * v_x t + α_MC * ω_θ t)
    (hI_θ : I_rot * a_θ = -k_θ * θ t - α_MC * v_s t) :
    HasDerivAt
      (fun τ ↦ newtonEnergy m I_rot k_x k_s k_θ f₀ (x τ) (s τ) (θ τ) (v_x τ) (v_s τ) (ω_θ τ))
      0 t := by
  have hkin := (((hasDerivAt_sq_aux hv_x).const_mul m).fun_add
    ((hasDerivAt_sq_aux hv_s).const_mul m) |>.fun_add
    ((hasDerivAt_sq_aux hω_θ).const_mul I_rot)).const_mul (2⁻¹ : ℝ)
  have hpot := (((hasDerivAt_sq_aux hx).const_mul k_x).fun_add
    ((hasDerivAt_sq_aux hs).const_mul k_s) |>.fun_add
    ((hasDerivAt_sq_aux hθ).const_mul k_θ)).const_mul (2⁻¹ : ℝ)
  convert (hkin.fun_add hpot).fun_sub (hx.const_mul f₀) using 1
  · rfl
  · linear_combination -(v_x t * hm_x) - v_s t * hm_s - ω_θ t * hI_θ

/-- Global conservation $H(t) = H(0)$ for all $t \in \mathbb{R}$ along any differentiable
trajectory of the gyroscopic Newton contact equations. -/
theorem newtonEnergy_eq_initial {m I_rot k_x k_s k_θ α_VM α_MC f₀ : ℝ}
    {x s θ v_x v_s ω_θ a_x a_s a_θ : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v_x t) t) (hs : ∀ t, HasDerivAt s (v_s t) t)
    (hθ : ∀ t, HasDerivAt θ (ω_θ t) t) (hv_x : ∀ t, HasDerivAt v_x (a_x t) t)
    (hv_s : ∀ t, HasDerivAt v_s (a_s t) t) (hω_θ : ∀ t, HasDerivAt ω_θ (a_θ t) t)
    (hm_x : ∀ t, m * a_x t = -k_x * x t + α_VM * v_s t + f₀)
    (hm_s : ∀ t, m * a_s t = -k_s * s t - α_VM * v_x t + α_MC * ω_θ t)
    (hI_θ : ∀ t, I_rot * a_θ t = -k_θ * θ t - α_MC * v_s t) (t : ℝ) :
    newtonEnergy m I_rot k_x k_s k_θ f₀ (x t) (s t) (θ t) (v_x t) (v_s t) (ω_θ t) =
      newtonEnergy m I_rot k_x k_s k_θ f₀ (x 0) (s 0) (θ 0) (v_x 0) (v_s 0) (ω_θ 0) :=
  eq_const_of_hasDerivAt_zero_aux
    (fun τ ↦ hasDerivAt_newtonEnergy (hx τ) (hs τ) (hθ τ) (hv_x τ) (hv_s τ) (hω_θ τ)
      (hm_x τ) (hm_s τ) (hI_θ τ)) t

/-- Strain-controlled wall-spring envelope: starting from rest under an axial wall spring
$K_{\mathrm{wall}} > 0$ with $m > 0$, $I > 0$, $k_s \ge 0$, $k_\theta \ge 0$, energy conservation
bounds $|v_x(t)| \le |f_0| / \sqrt{K_{\mathrm{wall}} m}$ and $|v_{0,V} v_x(t)| \le
|f_0| |v_{0,V}| / \sqrt{K_{\mathrm{wall}} m}$ for all $t \in \mathbb{R}$. -/
theorem clamped_wall_velocity_envelope {m I_rot K_wall k_s k_θ α_VM α_MC f₀ : ℝ}
    (hm : 0 < m) (hI : 0 < I_rot) (hK : 0 < K_wall) (hks : 0 ≤ k_s) (hkθ : 0 ≤ k_θ)
    {x s θ v_x v_s ω_θ a_x a_s a_θ : ℝ → ℝ}
    (hx0 : x 0 = 0) (hs0 : s 0 = 0) (hθ0 : θ 0 = 0)
    (hvx0 : v_x 0 = 0) (hvs0 : v_s 0 = 0) (hω0 : ω_θ 0 = 0)
    (hx : ∀ t, HasDerivAt x (v_x t) t) (hs : ∀ t, HasDerivAt s (v_s t) t)
    (hθ : ∀ t, HasDerivAt θ (ω_θ t) t) (hv_x : ∀ t, HasDerivAt v_x (a_x t) t)
    (hv_s : ∀ t, HasDerivAt v_s (a_s t) t) (hω_θ : ∀ t, HasDerivAt ω_θ (a_θ t) t)
    (hm_x : ∀ t, m * a_x t = -K_wall * x t + α_VM * v_s t + f₀)
    (hm_s : ∀ t, m * a_s t = -k_s * s t - α_VM * v_x t + α_MC * ω_θ t)
    (hI_θ : ∀ t, I_rot * a_θ t = -k_θ * θ t - α_MC * v_s t) (v₀_V t : ℝ) :
    |v_x t| ≤ |f₀| / Real.sqrt (K_wall * m) ∧
      |v₀_V * v_x t| ≤ |f₀| * |v₀_V| / Real.sqrt (K_wall * m) := by
  have hHt := newtonEnergy_eq_initial hx hs hθ hv_x hv_s hω_θ hm_x hm_s hI_θ t
  rw [hx0, hs0, hθ0, hvx0, hvs0, hω0, newtonEnergy_zero_state, newtonEnergy_def] at hHt
  have hK_ne : K_wall ≠ 0 := hK.ne'
  have hcomp : m * v_x t ^ 2 + m * v_s t ^ 2 + I_rot * ω_θ t ^ 2 + k_s * s t ^ 2 +
      k_θ * θ t ^ 2 + K_wall * (x t - f₀ / K_wall) ^ 2 = f₀ ^ 2 / K_wall := by
    field_simp [hK_ne]; linear_combination 2 * K_wall * hHt
  have hmv_le : m * v_x t ^ 2 ≤ f₀ ^ 2 / K_wall := by
    have := mul_nonneg hm.le (sq_nonneg (v_s t))
    have := mul_nonneg hI.le (sq_nonneg (ω_θ t))
    have := mul_nonneg hks (sq_nonneg (s t))
    have := mul_nonneg hkθ (sq_nonneg (θ t))
    have := mul_nonneg hK.le (sq_nonneg (x t - f₀ / K_wall))
    linarith
  have hv_sq : v_x t ^ 2 ≤ (|f₀| / Real.sqrt (K_wall * m)) ^ 2 := by
    rw [div_pow, sq_abs, Real.sq_sqrt (mul_pos hK hm).le, ← div_div]
    exact (le_div_iff₀ hm).mpr (by simpa [mul_comm] using hmv_le)
  have hv_abs : |v_x t| ≤ |f₀| / Real.sqrt (K_wall * m) :=
    abs_le.mpr (abs_le_of_sq_le_sq' hv_sq (by positivity))
  refine ⟨hv_abs, ?_⟩
  calc |v₀_V * v_x t| = |v₀_V| * |v_x t| := abs_mul v₀_V (v_x t)
    _ ≤ |v₀_V| * (|f₀| / Real.sqrt (K_wall * m)) :=
        mul_le_mul_of_nonneg_left hv_abs (abs_nonneg v₀_V)
    _ = |f₀| * |v₀_V| / Real.sqrt (K_wall * m) := by ring

/-- Elastic wall reaction force $F_{\mathrm{wall}}(x) = -K_{\mathrm{wall}} x$. -/
def wallReactionForce (K_wall x : ℝ) : ℝ := -K_wall * x
theorem wallReactionForce_def (K_wall x : ℝ) : wallReactionForce K_wall x = -K_wall * x := by rfl
@[simp] theorem wallReactionForce_apply (K_wall x : ℝ) :
    wallReactionForce K_wall x = -K_wall * x := by rfl

/-- Impulse-momentum balance under an axial clamping spring: $F_{\mathrm{wall}}(t) =
-K_{\mathrm{wall}} x(t)$ equals the time derivative of $m v_x(t) - \alpha_{VM} s(t) - f_0 t$. -/
theorem hasDerivAt_wall_impulse_momentum {m K_wall α_VM f₀ : ℝ} {x s v_x v_s : ℝ → ℝ}
    {a_x t : ℝ} (hs : HasDerivAt s (v_s t) t) (hv_x : HasDerivAt v_x a_x t)
    (hm_x : m * a_x = -K_wall * x t + α_VM * v_s t + f₀) :
    HasDerivAt (fun τ ↦ m * v_x τ - α_VM * s τ - f₀ * τ)
      (wallReactionForce K_wall (x t)) t := by
  have hlin : HasDerivAt (fun τ ↦ f₀ * τ) f₀ t := by simpa using (hasDerivAt_id' t).const_mul f₀
  convert ((hv_x.const_mul m).sub (hs.const_mul α_VM)).sub hlin using 1
  rw [wallReactionForce_apply]; linear_combination -hm_x

/-! ### 3. Block-Diagonal Multi-Contact Column vs. Coupled Chain Nullity -/

/-- Uncoupled $N_c$-contact block-diagonal VMC column operator
$\mathsf{L}_{\mathrm{full}} = \mathrm{diag}(\mathsf{L}_0, \dots, \mathsf{L}_{N_c - 1})$ of size
$3 N_c \times 3 N_c$. -/
def blockDiagVMC (N_c : ℕ) (lVM lMC : Fin N_c → ℝ) :
    Matrix (Fin N_c × Fin 3) (Fin N_c × Fin 3) ℝ :=
  (Matrix.blockDiagonal fun c ↦ vmcContactMatrix (lVM c) (lMC c)).submatrix Prod.swap Prod.swap
theorem blockDiagVMC_def (N_c : ℕ) (lVM lMC : Fin N_c → ℝ) :
    blockDiagVMC N_c lVM lMC =
      (Matrix.blockDiagonal fun c ↦ vmcContactMatrix (lVM c) (lMC c)).submatrix
        Prod.swap Prod.swap := by rfl
@[simp] theorem blockDiagVMC_apply (N_c : ℕ) (lVM lMC : Fin N_c → ℝ) (ci cj : Fin N_c × Fin 3) :
    blockDiagVMC N_c lVM lMC ci cj =
      if ci.1 = cj.1 then vmcContactMatrix (lVM ci.1) (lMC ci.1) ci.2 cj.2 else 0 := by
  rcases ci with ⟨c, i⟩; rcases cj with ⟨c', j⟩
  simp [blockDiagVMC_def, Matrix.blockDiagonal_apply]

/-- Skew-symmetry of the $3 N_c \times 3 N_c$ block-diagonal VMC column operator. -/
@[simp] theorem transpose_blockDiagVMC (N_c : ℕ) (lVM lMC : Fin N_c → ℝ) :
    (blockDiagVMC N_c lVM lMC)ᵀ = -blockDiagVMC N_c lVM lMC := by
  ext ⟨c, i⟩ ⟨c', j⟩
  change blockDiagVMC N_c lVM lMC (c', j) (c, i) = -blockDiagVMC N_c lVM lMC (c, i) (c', j)
  by_cases h : c = c'
  · subst h; simp only [blockDiagVMC_apply, ↓reduceIte]
    change (vmcContactMatrix (lVM c) (lMC c))ᵀ i j = -vmcContactMatrix (lVM c) (lMC c) i j
    rw [transpose_vmcContactMatrix]; rfl
  · have h' : c' ≠ c := Ne.symm h; simp [blockDiagVMC_apply, h, h']

@[simp] theorem blockDiagVMC_mulVec_apply (N_c : ℕ) (lVM lMC : Fin N_c → ℝ)
    (q : Fin N_c × Fin 3 → ℝ) (c : Fin N_c) (i : Fin 3) :
    (blockDiagVMC N_c lVM lMC *ᵥ q) (c, i) =
      (vmcContactMatrix (lVM c) (lMC c) *ᵥ fun j ↦ q (c, j)) i := by
  simp only [mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
    blockDiagVMC_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'; simp [hc'.symm]
  · intro hc; exact (hc (Finset.mem_univ c)).elim

/-- Contact-localised normalised VMC null mode supported exclusively at contact $c$. -/
noncomputable def contactNullMode (N_c : ℕ) (lVM lMC : Fin N_c → ℝ) (c : Fin N_c) :
    Fin N_c × Fin 3 → ℝ :=
  fun x ↦ if x.1 = c then vmcNullVec (lVM c) (lMC c) x.2 else 0
theorem contactNullMode_def (N_c : ℕ) (lVM lMC : Fin N_c → ℝ) (c : Fin N_c) :
    contactNullMode N_c lVM lMC c =
      fun x : Fin N_c × Fin 3 ↦ if x.1 = c then vmcNullVec (lVM c) (lMC c) x.2 else 0 := by rfl
@[simp] theorem contactNullMode_apply (N_c : ℕ) (lVM lMC : Fin N_c → ℝ) (c : Fin N_c)
    (x : Fin N_c × Fin 3) :
    contactNullMode N_c lVM lMC c x =
      if x.1 = c then vmcNullVec (lVM c) (lMC c) x.2 else 0 := by rfl

private lemma vmcContactMatrix_mulVec_null_aux (a b : ℝ) :
    vmcContactMatrix a b *ᵥ vmcNullVec a b = 0 := by
  ext i
  fin_cases i <;>
    simp [vmcContactMatrix_def, vmcSkewFull_def, vmcNullVec_def, mulVec, dotProduct,
      Fin.sum_univ_three]
  ring

private lemma vmcContactMatrix_ker_eq_smul {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {u : Fin 3 → ℝ}
    (hu : vmcContactMatrix a b *ᵥ u = 0) :
    u = dotProduct (vmcNullVec a b) u • vmcNullVec a b := by
  have h0 : a * u 1 = 0 := by
    simpa [vmcContactMatrix_def, vmcSkewFull_def, mulVec, dotProduct, Fin.sum_univ_three] using
      congr_fun hu 0
  have h1 : -a * u 0 + b * u 2 = 0 := by
    simpa [vmcContactMatrix_def, vmcSkewFull_def, mulVec, dotProduct, Fin.sum_univ_three] using
      congr_fun hu 1
  have h2 : -b * u 1 = 0 := by
    simpa [vmcContactMatrix_def, vmcSkewFull_def, mulVec, dotProduct, Fin.sum_univ_three] using
      congr_fun hu 2
  have hu1 : u 1 = 0 := by
    rcases hab with ha | hb
    · exact (mul_eq_zero.mp h0).resolve_left ha
    · exact (mul_eq_zero.mp (neg_eq_zero.mp (by linarith))).resolve_left hb
  have hω_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (vmc_norm_sq_pos hab)).ne'
  have hω_sq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 :=
    Real.sq_sqrt (vmc_norm_sq_pos hab).le
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_three, Fin.isValue, vmcNullVec_zero, vmcNullVec_one,
      vmcNullVec_two, hu1, mul_zero, add_zero]
  · field_simp [hω_ne]; linear_combination u 0 * hω_sq - a * h1
  · field_simp [hω_ne]; linear_combination u 2 * hω_sq + b * h1

/-- Each `contactNullMode` lies in the kernel of `blockDiagVMC`. -/
theorem blockDiagVMC_mulVec_contactNullMode (N_c : ℕ) (lVM lMC : Fin N_c → ℝ) (c : Fin N_c) :
    blockDiagVMC N_c lVM lMC *ᵥ contactNullMode N_c lVM lMC c = 0 := by
  ext ⟨c', i⟩; rw [blockDiagVMC_mulVec_apply, Pi.zero_apply]
  by_cases h : c' = c
  · subst h
    rw [show (fun j ↦ contactNullMode N_c lVM lMC c' (c', j)) = vmcNullVec (lVM c') (lMC c') by
      ext j; simp, vmcContactMatrix_mulVec_null_aux, Pi.zero_apply]
  · rw [show (fun j ↦ contactNullMode N_c lVM lMC c (c', j)) = 0 by ext j; simp [h],
      mulVec_zero, Pi.zero_apply]

/-- Whenever every contact has at least one non-zero gyroscopic coupling, `blockDiagVMC` has
kernel dimension $N_c$ (one independent Gateway zero mode per contact). -/
theorem finrank_ker_blockDiagVMC (N_c : ℕ) {lVM lMC : Fin N_c → ℝ}
    (hω : ∀ c, lVM c ≠ 0 ∨ lMC c ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (blockDiagVMC N_c lVM lMC).mulVecLin) = N_c := by
  let e : (Fin N_c → ℝ) ≃ₗ[ℝ] LinearMap.ker (blockDiagVMC N_c lVM lMC).mulVecLin :=
    { toFun := fun ξ ↦ ⟨fun ci ↦ ξ ci.1 * vmcNullVec (lVM ci.1) (lMC ci.1) ci.2, by
        rw [LinearMap.mem_ker, mulVecLin_apply]; ext ⟨c, i⟩
        rw [blockDiagVMC_mulVec_apply, Pi.zero_apply]
        change (vmcContactMatrix (lVM c) (lMC c) *ᵥ (ξ c • vmcNullVec (lVM c) (lMC c))) i = 0
        rw [mulVec_smul, vmcContactMatrix_mulVec_null_aux, smul_zero, Pi.zero_apply]⟩
      map_add' := fun ξ₁ ξ₂ ↦ Subtype.ext <| funext fun ci ↦ by simp [add_mul]
      map_smul' := fun r ξ ↦ Subtype.ext <| funext fun ci ↦ by simp [mul_assoc]
      invFun := fun q c ↦ dotProduct (vmcNullVec (lVM c) (lMC c)) (fun j ↦ q.1 (c, j))
      left_inv := fun ξ ↦ funext fun c ↦ by
        have hω_ne : Real.sqrt (lVM c ^ 2 + lMC c ^ 2) ≠ 0 :=
          (Real.sqrt_pos.mpr (vmc_norm_sq_pos (hω c))).ne'
        have hω_sq : Real.sqrt (lVM c ^ 2 + lMC c ^ 2) ^ 2 = lVM c ^ 2 + lMC c ^ 2 :=
          Real.sq_sqrt (vmc_norm_sq_pos (hω c)).le
        simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, vmcNullVec_zero,
          vmcNullVec_one, vmcNullVec_two]
        field_simp [hω_ne]; linear_combination -ξ c * hω_sq
      right_inv := fun q ↦ Subtype.ext <| funext fun ⟨c, i⟩ ↦ by
        have hker : vmcContactMatrix (lVM c) (lMC c) *ᵥ (fun j ↦ q.1 (c, j)) = 0 := by
          ext j
          simpa only [mulVecLin_apply, blockDiagVMC_mulVec_apply, Pi.zero_apply] using
            congr_fun (LinearMap.mem_ker.mp q.2) (c, j)
        exact (congr_fun (vmcContactMatrix_ker_eq_smul (hω c) hker) i).symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Per-contact axial forcing profile $f_c$ embedded into the $3 N_c$-channel column space. -/
def columnAxialForcing (N_c : ℕ) (f : Fin N_c → ℝ) : Fin N_c × Fin 3 → ℝ :=
  fun ci ↦ axialForcing 3 (f ci.1) ci.2
theorem columnAxialForcing_def (N_c : ℕ) (f : Fin N_c → ℝ) :
    columnAxialForcing N_c f = fun ci : Fin N_c × Fin 3 ↦ axialForcing 3 (f ci.1) ci.2 := by rfl
@[simp] theorem columnAxialForcing_apply (N_c : ℕ) (f : Fin N_c → ℝ) (ci : Fin N_c × Fin 3) :
    columnAxialForcing N_c f ci = axialForcing 3 (f ci.1) ci.2 := by rfl

/-- Projection of `columnAxialForcing` onto contact $c$'s null mode equals its local
`boundaryWorkRate`. -/
theorem dotProduct_contactNullMode_columnAxialForcing (N_c : ℕ) (lVM lMC f : Fin N_c → ℝ)
    (c : Fin N_c) :
    dotProduct (contactNullMode N_c lVM lMC c) (columnAxialForcing N_c f) =
      boundaryWorkRate (lVM c) (lMC c) (f c) := by
  simp only [dotProduct, ← Finset.univ_product_univ, Finset.sum_product, contactNullMode_apply,
    columnAxialForcing_apply]
  rw [Finset.sum_eq_single c]
  · simp [boundaryWorkRate_def]; ring
  · intro c' _ hc'; simp [hc']
  · intro hc; exact (hc (Finset.mem_univ c)).elim

/-- Forcing-pattern discrimination on `blockDiagVMC`: axial-end forcing loads only contact $0$,
whereas any nonzero per-contact forcing profile $f_c \ne 0$ with $L_{MC,c} \ne 0$ activates all
$N_c$ contact null modes simultaneously. -/
theorem blockDiagVMC_axialEnd_vs_bodyForcing_activation (N_c : ℕ) {lVM lMC : Fin N_c → ℝ}
    (hlMC : ∀ c, lMC c ≠ 0) {f₀ : ℝ} (hf₀ : f₀ ≠ 0) {fBody : Fin N_c → ℝ}
    (hfBody : ∀ c, fBody c ≠ 0) :
    (∀ c : Fin N_c,
      dotProduct (contactNullMode N_c lVM lMC c)
        (columnAxialForcing N_c (fun k ↦ if (k : ℕ) = 0 then f₀ else 0)) ≠ 0 ↔ (c : ℕ) = 0) ∧
      ∀ c : Fin N_c,
        dotProduct (contactNullMode N_c lVM lMC c) (columnAxialForcing N_c fBody) ≠ 0 := by
  have hrate_ne : ∀ (c : Fin N_c) {x : ℝ}, x ≠ 0 → boundaryWorkRate (lVM c) (lMC c) x ≠ 0 := by
    intro c x hx; rw [boundaryWorkRate_def]
    exact div_ne_zero (mul_ne_zero (hlMC c) hx)
      (Real.sqrt_pos.mpr (vmc_norm_sq_pos (Or.inr (hlMC c)))).ne'
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [dotProduct_contactNullMode_columnAxialForcing]
    by_cases hc0 : (c : ℕ) = 0
    · simp [hc0, hrate_ne c hf₀]
    · simp [hc0, boundaryWorkRate_def]
  · rw [dotProduct_contactNullMode_columnAxialForcing]; exact hrate_ne c (hfBody c)

private lemma skewChain_mulVec_apply_aux (N : ℕ) (γ : ℕ → ℝ) (u : Fin N → ℝ) (i : Fin N) :
    (skewChain N γ *ᵥ u) i =
      (if h0 : 0 < (i : ℕ) then -γ ((i : ℕ) - 1) * u ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h1 : (i : ℕ) + 1 < N then γ i * u ⟨(i : ℕ) + 1, h1⟩ else 0) := by
  have hsplit : ∀ j : Fin N, skewChain N γ i j * u j =
      (if (i : ℕ) = (j : ℕ) + 1 then -γ j * u j else 0) +
        (if (i : ℕ) + 1 = (j : ℕ) then γ i * u j else 0) := fun j ↦ by
    rw [skewChain_apply]; split_ifs <;> first | omega | ring
  simp only [mulVec, dotProduct, hsplit, Finset.sum_add_distrib]; congr 1
  · split_ifs with h0
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · simp; omega
      · intro ⟨j, _⟩ _ hne; have : j ≠ (i : ℕ) - 1 := fun e ↦ hne (Fin.ext e); simp; omega
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun ⟨j, _⟩ _ ↦ ?_; simp; omega
  · split_ifs with h1
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h1⟩]
      · simp
      · intro ⟨j, _⟩ _ hne; have : j ≠ (i : ℕ) + 1 := fun e ↦ hne (Fin.ext e); simp; omega
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun ⟨j, _⟩ _ ↦ ?_; simp; omega

private noncomputable def heteroOddChainNullVec (m : ℕ) (γ : ℕ → ℝ) (j : Fin (2 * m + 1)) : ℝ :=
  if (j : ℕ) % 2 = 0 then ∏ r ∈ Finset.range ((j : ℕ) / 2), (γ (2 * r) / γ (2 * r + 1)) else 0

private lemma skewChain_odd_mulVec_heteroNull {m : ℕ} {γ : ℕ → ℝ} (hγ : ∀ k < 2 * m, γ k ≠ 0) :
    skewChain (2 * m + 1) γ *ᵥ heteroOddChainNullVec m γ = 0 := by
  ext idx; rw [skewChain_mulVec_apply_aux, Pi.zero_apply]
  by_cases hpar : (idx : ℕ) % 2 = 0
  · split_ifs with h0 h1
    · simp [heteroOddChainNullVec, show ((idx : ℕ) - 1) % 2 ≠ 0 by omega,
        show ((idx : ℕ) + 1) % 2 ≠ 0 by omega]
    · simp [heteroOddChainNullVec, show ((idx : ℕ) - 1) % 2 ≠ 0 by omega]
    · simp [heteroOddChainNullVec, show ((idx : ℕ) + 1) % 2 ≠ 0 by omega]
    · simp
  · rcases idx with ⟨i, hi⟩
    change ¬ i % 2 = 0 at hpar
    obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    have h0 : 0 < 2 * k + 1 := by omega
    have h1 : (2 * k + 1) + 1 < 2 * m + 1 := by omega
    have hdiv0 : (2 * k) / 2 = k := by omega
    have hdiv1 : (2 * k + 2) / 2 = k + 1 := by omega
    have he0 : (2 * k) % 2 = 0 := by omega
    have he1 : (2 * k + 2) % 2 = 0 := by omega
    have hγ1 : γ (2 * k + 1) ≠ 0 := hγ (2 * k + 1) (by omega)
    simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel, heteroOddChainNullVec, he0, he1,
      ↓reduceIte, hdiv0, hdiv1, Finset.prod_range_succ]
    field_simp [hγ1]; ring

private lemma skewChain_odd_ker_eq_smul {m : ℕ} {γ : ℕ → ℝ} (hγ : ∀ k < 2 * m, γ k ≠ 0)
    {u : Fin (2 * m + 1) → ℝ} (hu : skewChain (2 * m + 1) γ *ᵥ u = 0) :
    u = u ⟨0, by omega⟩ • heteroOddChainNullVec m γ := by
  suffices hall : ∀ n (hn : n < 2 * m + 1),
      u ⟨n, hn⟩ = u ⟨0, by omega⟩ * heteroOddChainNullVec m γ ⟨n, hn⟩ by
    ext ⟨n, hn⟩; exact hall n hn
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; rcases n with _ | _ | n'
    · simp [heteroOddChainNullVec]
    · have hr := congr_fun hu ⟨0, by omega⟩
      rw [skewChain_mulVec_apply_aux, Pi.zero_apply] at hr
      simp only [lt_irrefl, ↓reduceDIte, zero_add, hn] at hr
      have hu1 : u ⟨1, hn⟩ = 0 := (mul_eq_zero.mp hr).resolve_left (hγ 0 (by omega))
      simp [hu1, heteroOddChainNullVec]
    · have hr := congr_fun hu ⟨n' + 1, by omega⟩
      rw [skewChain_mulVec_apply_aux, Pi.zero_apply] at hr
      have h0 : 0 < n' + 1 := by omega
      simp only [h0, hn, ↓reduceDIte, Nat.add_sub_cancel] at hr
      have hγn : γ (n' + 1) ≠ 0 := hγ (n' + 1) (by omega)
      have ih0 := ih n' (by omega) (by omega)
      by_cases hp : (n' + 2) % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n' = 2 * k := ⟨n' / 2, by omega⟩
        have hdiv0 : (2 * k) / 2 = k := by omega
        have hdiv2 : (2 * k + 2) / 2 = k + 1 := by omega
        have hp0 : (2 * k) % 2 = 0 := by omega
        simp only [heteroOddChainNullVec, hp0, hp, ↓reduceIte, hdiv0, hdiv2,
          Finset.prod_range_succ] at ih0 ⊢
        rw [ih0] at hr; field_simp [hγn] at hr ⊢; linarith
      · have hp0 : n' % 2 ≠ 0 := by omega
        simp only [heteroOddChainNullVec, hp0, hp, ↓reduceIte, mul_zero] at ih0 ⊢
        rw [ih0, mul_zero, zero_add] at hr; exact (mul_eq_zero.mp hr).resolve_left hγn

/-- In contrast to the $N_c$-dimensional kernel of `blockDiagVMC`, any odd-dimension coupled
tridiagonal chain `skewChain (2 * m + 1) γ` with non-vanishing couplings $\gamma_k \ne 0$
possesses a single parity-mandated zero mode ($\dim \ker \mathsf{L}_{2m+1} = 1$). -/
theorem finrank_ker_skewChain_odd_eq_one (m : ℕ) {γ : ℕ → ℝ} (hγ : ∀ k < 2 * m, γ k ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (skewChain (2 * m + 1) γ).mulVecLin) = 1 := by
  let e : ℝ ≃ₗ[ℝ] LinearMap.ker (skewChain (2 * m + 1) γ).mulVecLin :=
    { toFun := fun c ↦ ⟨c • heteroOddChainNullVec m γ, by
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_smul,
          skewChain_odd_mulVec_heteroNull hγ, smul_zero]⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| add_smul c₁ c₂ _
      map_smul' := fun r c ↦ Subtype.ext <| mul_smul r c _
      invFun := fun u ↦ u.1 ⟨0, by omega⟩
      left_inv := fun c ↦ by simp [heteroOddChainNullVec]
      right_inv := fun u ↦ Subtype.ext <|
        (skewChain_odd_ker_eq_smul hγ (LinearMap.mem_ker.mp u.2)).symm }
  rw [← e.finrank_eq, Module.finrank_self]

end Papers.arxiv_2607_18995

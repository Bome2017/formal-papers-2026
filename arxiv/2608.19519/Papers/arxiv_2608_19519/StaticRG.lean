module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Beyond
   Integrability Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with
   Time-Dependent Interaction Strengths", arXiv:2608.19519 (v1),
   https://arxiv.org/abs/2608.19519v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Static Non-Hermitian Kondo Model: RG Flow and Bound-State Phases

Formalization of the static non-Hermitian $SU(2)$ Kondo model renormalization-group (RG)
structure from Parameshwar R. Pasnoori, *Beyond Integrability Preserving Renormalization-Group
Protocol in Non-Hermitian Hamiltonians with Time-Dependent Interaction Strengths*,
`arXiv:2608.19519v1` (`main.tex:117-150`, `fig1.pdf`), under standard Lean axioms.

## Main declarations

- `bareCouplingParam`, `bareCouplingRe`, `bareCouplingIm`, `bareCouplingParam_sub_inv_half`:
  bare coupling parameter $f(J) = \frac{1}{2J}(1 - \frac{3}{4}J^2)$, its real and negative
  imaginary parts, and the universal small-$J$ asymptotic relation (`main.tex:133`).
- `kondoTemp`, `kondoTemp_pos`, `kondoTemp_eq_iff`, `tendsto_cutoff_atTop_of_kondoTemp`:
  Kondo temperature $T_K = 2\Lambda e^{-\pi f_r}$ and scaling limit (`main.tex:134-136`).
- `boundEnergy`, `boundEnergyRe`, `boundEnergyIm`, `boundEnergy_eq_i_mul_exp`, and sign lemmas:
  $\widetilde{\mathrm{YSR}}$ complex bound-state energy $E_B + i E_i$ and the phase-transition
  sign changes on $(1/2, 1)$, at $f_i = 1$, and on $(1, 3/2)$ (`main.tex:140-143`).
- `rgTrajectory`, `hasDerivAt_inv_rgTrajectory`, `rg_ode_solution`, `rg_circle_trajectory`,
  `rgTrajectory_bijOn`, `rgInvariant_eq_iff_mem_sphere`, `rgInvariant_lt_iff_dist_gt`,
  `lt_rgInvariant_iff_mem_ball`: one-loop RG equation $\frac{d}{d\log\Lambda}(1/J) =
  \frac{1}{\pi}$, RG invariance of $\mathrm{Im}(1/J)$, limit-cycle circle theorem, and
  phase-boundary disk/exterior geometry (`main.tex:145-150`, `fig1.pdf`).
- `angularVelocity_rgTrajectory`, `erratum_rg_uv_clockwise_in_upper_half_plane`,
  `erratum_exists_clockwise_upper_half_plane_rg`: exact signed angular velocity along the RG
  circle and upper-half-plane clockwise witness.

## Source correspondence

Corresponds to `main.tex:117-150` (`\label{kondotemp}`,
`fig1.pdf`) of `arXiv:2608.19519v1`.

## Formalization Notes

In `main.tex:149` and `fig1.pdf`, the UV RG flow (increasing $\log \Lambda$) in the upper
half-plane ($\mathrm{Im}(J) > 0$, i.e., $f_i = -\mathrm{Im}(1/J) > 0$) is described as
counter-clockwise. Because $\frac{d}{d\log\Lambda}(1/J) = +\frac{1}{\pi}$ gives
$(\overline{J(\ell) - c}) J'(\ell) = -\frac{i}{2\pi f_i (( \ell/\pi + f_{r0})^2 + f_i^2)}$,
the signed angular velocity is strictly negative (clockwise) in the upper half-plane $f_i > 0$
and strictly positive (counter-clockwise) in the lower half-plane $f_i < 0$; see
`angularVelocity_rgTrajectory` and `erratum_rg_uv_clockwise_in_upper_half_plane`.
-/

public section

namespace Papers.arxiv_2608_19519

open Filter
open scoped Topology

/-! ### Bare coupling parameter and universal small-coupling regime -/

/-- Non-universal bare coupling parameter $f(J) = \frac{1}{2J}(1 - \frac{3}{4}J^2)$. -/
noncomputable def bareCouplingParam (J : ℂ) : ℂ :=
  (1 / (2 * J)) * (1 - 3 * J ^ 2 / 4)

/-- Real part $f_r = \mathrm{Re}(f(J))$ of the bare coupling parameter. -/
noncomputable def bareCouplingRe (J : ℂ) : ℝ :=
  (bareCouplingParam J).re

/-- Negative imaginary part $f_i = -\mathrm{Im}(f(J))$ of the bare coupling parameter. -/
noncomputable def bareCouplingIm (J : ℂ) : ℝ :=
  -(bareCouplingParam J).im

theorem bareCouplingParam_def :
    bareCouplingParam = fun J : ℂ ↦ (1 / (2 * J)) * (1 - 3 * J ^ 2 / 4) := by
  rfl

@[simp]
theorem bareCouplingParam_apply (J : ℂ) :
    bareCouplingParam J = (1 / (2 * J)) * (1 - 3 * J ^ 2 / 4) := by
  rfl

theorem bareCouplingRe_def :
    bareCouplingRe = fun J : ℂ ↦ (bareCouplingParam J).re := by
  rfl

@[simp]
theorem bareCouplingRe_apply (J : ℂ) :
    bareCouplingRe J = (bareCouplingParam J).re := by
  rfl

theorem bareCouplingIm_def :
    bareCouplingIm = fun J : ℂ ↦ -(bareCouplingParam J).im := by
  rfl

@[simp]
theorem bareCouplingIm_apply (J : ℂ) :
    bareCouplingIm J = -(bareCouplingParam J).im := by
  rfl

/-- Exact algebraic difference between $2 f(J)$ and $J^{-1}$ for nonzero $J$. -/
theorem bareCouplingParam_sub_inv_half {J : ℂ} (hJ : J ≠ 0) :
    2 * bareCouplingParam J - J⁻¹ = -(3 / 4 : ℂ) * J := by
  rw [bareCouplingParam_apply]
  field_simp [hJ]
  ring

/-- Universal small-coupling ratio $2 J f(J) = 1 - \frac{3}{4} J^2$ for nonzero $J$. -/
theorem bareCouplingParam_universal_ratio {J : ℂ} (hJ : J ≠ 0) :
    2 * J * bareCouplingParam J = 1 - 3 * J ^ 2 / 4 := by
  rw [bareCouplingParam_apply]
  field_simp [hJ]

/-- Universal regime asymptotic $2 f(J) - J^{-1} \to 0$ as $J \to 0$ along $\mathcal{N}[≠](0)$. -/
theorem tendsto_two_mul_bareCouplingParam_sub_inv :
    Tendsto (fun J : ℂ ↦ 2 * bareCouplingParam J - J⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Continuous (fun J : ℂ ↦ -(3 / 4 : ℂ) * J) := continuous_const.mul continuous_id
  have hlim0 : Tendsto (fun J : ℂ ↦ -(3 / 4 : ℂ) * J) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := (0 : ℂ))).tendsto
  have hlim : Tendsto (fun J : ℂ ↦ -(3 / 4 : ℂ) * J) (𝓝[≠] 0) (𝓝 0) :=
    hlim0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with J hJ
  exact (bareCouplingParam_sub_inv_half hJ).symm

/-- Universal regime ratio $2 J f(J) \to 1$ as $J \to 0$ along $\mathcal{N}[≠](0)$. -/
theorem tendsto_two_mul_id_mul_bareCouplingParam :
    Tendsto (fun J : ℂ ↦ 2 * J * bareCouplingParam J) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : Continuous (fun J : ℂ ↦ (1 : ℂ) - 3 * J ^ 2 / 4) :=
    continuous_const.sub ((continuous_const.mul (continuous_id.pow 2)).div_const 4)
  have hlim0 : Tendsto (fun J : ℂ ↦ (1 : ℂ) - 3 * J ^ 2 / 4) (𝓝 (0 : ℂ)) (𝓝 1) := by
    simpa using (hcont.continuousAt (x := (0 : ℂ))).tendsto
  have hlim : Tendsto (fun J : ℂ ↦ (1 : ℂ) - 3 * J ^ 2 / 4) (𝓝[≠] 0) (𝓝 1) :=
    hlim0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with J hJ
  exact (bareCouplingParam_universal_ratio hJ).symm

/-! ### Kondo scale and scaling limit -/

/-- Dynamically generated Kondo temperature scale $T_K = 2\Lambda e^{-\pi f_r}$. -/
noncomputable def kondoTemp (Λ f_r : ℝ) : ℝ :=
  2 * Λ * Real.exp (-Real.pi * f_r)

theorem kondoTemp_def :
    kondoTemp = fun Λ f_r : ℝ ↦ 2 * Λ * Real.exp (-Real.pi * f_r) := by
  rfl

@[simp]
theorem kondoTemp_apply (Λ f_r : ℝ) :
    kondoTemp Λ f_r = 2 * Λ * Real.exp (-Real.pi * f_r) := by
  rfl

/-- Positivity of the Kondo temperature for a positive cutoff $\Lambda > 0$. -/
theorem kondoTemp_pos {Λ : ℝ} (hΛ : 0 < Λ) (f_r : ℝ) : 0 < kondoTemp Λ f_r := by
  rw [kondoTemp_apply]
  exact mul_pos (mul_pos two_pos hΛ) (Real.exp_pos _)

/-- Solving $T_K = 2\Lambda e^{-\pi f_r}$ for the cutoff $\Lambda$. -/
theorem kondoTemp_eq_iff (Λ T_K f_r : ℝ) :
    kondoTemp Λ f_r = T_K ↔ Λ = (T_K / 2) * Real.exp (Real.pi * f_r) := by
  rw [kondoTemp_apply]
  constructor
  · intro h
    have h1 : 2 * Λ = T_K * Real.exp (Real.pi * f_r) := by
      calc
        2 * Λ = (2 * Λ * Real.exp (-Real.pi * f_r)) * Real.exp (Real.pi * f_r) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        _ = T_K * Real.exp (Real.pi * f_r) := by rw [h]
    linarith
  · intro h
    rw [h]
    calc
      2 * ((T_K / 2) * Real.exp (Real.pi * f_r)) * Real.exp (-Real.pi * f_r)
          = T_K * (Real.exp (Real.pi * f_r) * Real.exp (-Real.pi * f_r)) := by ring
      _ = T_K := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- Solving $T_K = 2\Lambda e^{-\pi f_r}$ for $f_r$ when $\Lambda > 0$ and $T_K > 0$. -/
theorem kondoTemp_eq_iff_log {Λ T_K f_r : ℝ} (hΛ : 0 < Λ) (hT : 0 < T_K) :
    kondoTemp Λ f_r = T_K ↔ f_r = Real.log (2 * Λ / T_K) / Real.pi := by
  rw [kondoTemp_eq_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    have hratio : Real.exp (Real.pi * f_r) = 2 * Λ / T_K := by
      field_simp [hT.ne'] at h ⊢
      linarith
    have hlog : Real.pi * f_r = Real.log (2 * Λ / T_K) := by
      rw [← hratio, Real.log_exp]
    field_simp [hpi]
    linarith
  · intro h
    have hpi_fr : Real.pi * f_r = Real.log (2 * Λ / T_K) := by
      rw [h]
      field_simp [hpi]
    rw [hpi_fr, Real.exp_log (div_pos (mul_pos two_pos hΛ) hT)]
    field_simp [hT.ne']

/-- Scaling limit: holding $T_K > 0$ fixed, $\Lambda(f_r) = \frac{T_K}{2} e^{\pi f_r} \to \infty$
as $f_r \to \infty$. -/
theorem tendsto_cutoff_atTop_of_kondoTemp {T_K : ℝ} (hT : 0 < T_K) :
    Tendsto (fun f_r : ℝ ↦ (T_K / 2) * Real.exp (Real.pi * f_r)) atTop atTop := by
  have hmul : Tendsto (fun f_r : ℝ ↦ Real.pi * f_r) atTop atTop :=
    Tendsto.const_mul_atTop Real.pi_pos tendsto_id
  have hexp : Tendsto (fun f_r : ℝ ↦ Real.exp (Real.pi * f_r)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hmul
  exact Tendsto.const_mul_atTop (div_pos hT two_pos) hexp

/-- Scaling limit: holding $T_K > 0$ fixed, $f_r(\Lambda) = \frac{1}{\pi}\log\frac{2\Lambda}{T_K}
\to \infty$ as $\Lambda \to \infty$. -/
theorem tendsto_f_r_atTop_of_kondoTemp {T_K : ℝ} (hT : 0 < T_K) :
    Tendsto (fun Λ : ℝ ↦ Real.log (2 * Λ / T_K) / Real.pi) atTop atTop := by
  have h1 : Tendsto (fun Λ : ℝ ↦ (2 / T_K) * Λ) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos two_pos hT) tendsto_id
  have h2 : Tendsto (fun Λ : ℝ ↦ Real.log (2 * Λ / T_K)) atTop atTop := by
    have heq : (fun Λ : ℝ ↦ Real.log (2 * Λ / T_K)) = fun Λ ↦ Real.log ((2 / T_K) * Λ) := by
      ext Λ
      ring_nf
    rw [heq]
    exact Real.tendsto_log_atTop.comp h1
  have heq2 : (fun Λ : ℝ ↦ Real.log (2 * Λ / T_K) / Real.pi) =
      fun Λ ↦ (1 / Real.pi) * Real.log (2 * Λ / T_K) := by
    ext Λ
    ring
  rw [heq2]
  exact Tendsto.const_mul_atTop (one_div_pos.mpr Real.pi_pos) h2

/-- Equivalence of the scaling limits $\Lambda \to \infty$ and $f_r \to \infty$ at fixed
$T_K > 0$. -/
theorem kondoTemp_scaling_limit_iff {α : Type*} {l : Filter α} {Λ f_r : α → ℝ} {T_K : ℝ}
    (hT : 0 < T_K) (hfix : ∀ x, kondoTemp (Λ x) (f_r x) = T_K) :
    Tendsto Λ l atTop ↔ Tendsto f_r l atTop := by
  have hΛpos : ∀ x, 0 < Λ x := by
    intro x
    have hx := (kondoTemp_eq_iff (Λ x) T_K (f_r x)).mp (hfix x)
    rw [hx]
    exact mul_pos (div_pos hT two_pos) (Real.exp_pos _)
  constructor
  · intro hΛ
    have heq : f_r = fun x ↦ Real.log (2 * Λ x / T_K) / Real.pi := by
      ext x
      exact (kondoTemp_eq_iff_log (hΛpos x) hT).mp (hfix x)
    rw [heq]
    exact (tendsto_f_r_atTop_of_kondoTemp hT).comp hΛ
  · intro hf
    have heq : Λ = fun x ↦ (T_K / 2) * Real.exp (Real.pi * f_r x) := by
      ext x
      exact (kondoTemp_eq_iff (Λ x) T_K (f_r x)).mp (hfix x)
    rw [heq]
    exact (tendsto_cutoff_atTop_of_kondoTemp hT).comp hf

/-! ### $\widetilde{\mathrm{YSR}}$ bound-state complex energy -/

/-- Real part $E_B = -T_K \sin(\pi f_i)$ of the $\widetilde{\mathrm{YSR}}$ bound-state energy. -/
noncomputable def boundEnergyRe (T_K f_i : ℝ) : ℝ :=
  -T_K * Real.sin (Real.pi * f_i)

/-- Imaginary part $E_i = T_K \cos(\pi f_i)$ of the $\widetilde{\mathrm{YSR}}$ bound-state
energy. -/
noncomputable def boundEnergyIm (T_K f_i : ℝ) : ℝ :=
  T_K * Real.cos (Real.pi * f_i)

/-- Complex $\widetilde{\mathrm{YSR}}$ bound-state energy $E_B + i E_i$. -/
noncomputable def boundEnergy (T_K f_i : ℝ) : ℂ :=
  ⟨boundEnergyRe T_K f_i, boundEnergyIm T_K f_i⟩

theorem boundEnergyRe_def :
    boundEnergyRe = fun T_K f_i : ℝ ↦ -T_K * Real.sin (Real.pi * f_i) := by
  rfl

@[simp]
theorem boundEnergyRe_apply (T_K f_i : ℝ) :
    boundEnergyRe T_K f_i = -T_K * Real.sin (Real.pi * f_i) := by
  rfl

theorem boundEnergyIm_def :
    boundEnergyIm = fun T_K f_i : ℝ ↦ T_K * Real.cos (Real.pi * f_i) := by
  rfl

@[simp]
theorem boundEnergyIm_apply (T_K f_i : ℝ) :
    boundEnergyIm T_K f_i = T_K * Real.cos (Real.pi * f_i) := by
  rfl

theorem boundEnergy_def :
    boundEnergy = fun T_K f_i : ℝ ↦ ⟨boundEnergyRe T_K f_i, boundEnergyIm T_K f_i⟩ := by
  rfl

@[simp]
theorem boundEnergy_apply (T_K f_i : ℝ) :
    boundEnergy T_K f_i = ⟨boundEnergyRe T_K f_i, boundEnergyIm T_K f_i⟩ := by
  rfl

/-- Complex exponential form $E_B + i E_i = i T_K e^{i \pi f_i}$ of the bound-state energy. -/
theorem boundEnergy_eq_i_mul_exp (T_K f_i : ℝ) :
    boundEnergy T_K f_i = Complex.I * (T_K : ℂ) * Complex.exp (Complex.I * (Real.pi * f_i)) := by
  have hexp : Complex.exp (Complex.I * (Real.pi * f_i)) =
      (Real.cos (Real.pi * f_i) : ℂ) + (Real.sin (Real.pi * f_i) : ℂ) * Complex.I := by
    have hcomm : Complex.I * ((Real.pi : ℂ) * (f_i : ℂ)) =
        ((Real.pi * f_i : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hcomm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  apply Complex.ext
  · rw [boundEnergy_apply, boundEnergyRe_apply]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, one_mul, sub_zero, zero_sub, Complex.add_re, Complex.add_im,
      Complex.mul_im, mul_zero, zero_add]
    ring
  · rw [boundEnergy_apply, boundEnergyIm_apply]
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, one_mul, add_zero, Complex.add_re, Complex.mul_re,
      Complex.add_im, mul_zero, zero_add, sub_self]

/-- For $1/2 < f_i < 1$ and $T_K > 0$, the real part $E_B$ is strictly negative (the screened
bound state is the ground state). -/
theorem boundEnergyRe_neg_of_mem_Ioo {T_K f_i : ℝ} (hT : 0 < T_K)
    (hf : f_i ∈ Set.Ioo (1 / 2) 1) : boundEnergyRe T_K f_i < 0 := by
  rw [boundEnergyRe_apply]
  have h1 : 0 < Real.pi * f_i := mul_pos Real.pi_pos (by linarith [hf.1])
  have h2 : Real.pi * f_i < Real.pi := by nlinarith [Real.pi_pos, hf.2]
  have hsin : 0 < Real.sin (Real.pi * f_i) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  nlinarith

/-- At $f_i = 1$, the real part $E_B$ vanishes (first-order ground-state transition). -/
theorem boundEnergyRe_one (T_K : ℝ) : boundEnergyRe T_K 1 = 0 := by
  rw [boundEnergyRe_apply, mul_one, Real.sin_pi, mul_zero]

/-- For $1 < f_i < 3/2$ and $T_K > 0$, the real part $E_B$ is strictly positive (the screened
bound state is an excited state). -/
theorem boundEnergyRe_pos_of_mem_Ioo {T_K f_i : ℝ} (hT : 0 < T_K)
    (hf : f_i ∈ Set.Ioo 1 (3 / 2)) : 0 < boundEnergyRe T_K f_i := by
  rw [boundEnergyRe_apply]
  have h1 : 0 < Real.pi * (f_i - 1) := mul_pos Real.pi_pos (by linarith [hf.1])
  have h2 : Real.pi * (f_i - 1) < Real.pi := by nlinarith [Real.pi_pos, hf.2]
  have hsin_pos : 0 < Real.sin (Real.pi * (f_i - 1)) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hshift : Real.sin (Real.pi * f_i) = -Real.sin (Real.pi * (f_i - 1)) := by
    rw [← Real.sin_add_pi]
    ring_nf
  rw [hshift]
  nlinarith

/-- Throughout the $\widetilde{\mathrm{YSR}}$ phase $1/2 < f_i < 3/2$ (with $T_K > 0$), the
imaginary part $E_i$ is strictly negative, indicating a finite bound-state lifetime. -/
theorem boundEnergyIm_neg_of_mem_Ioo {T_K f_i : ℝ} (hT : 0 < T_K)
    (hf : f_i ∈ Set.Ioo (1 / 2) (3 / 2)) : boundEnergyIm T_K f_i < 0 := by
  rw [boundEnergyIm_apply]
  have h1 : -(Real.pi / 2) < Real.pi * f_i - Real.pi := by nlinarith [Real.pi_pos, hf.1]
  have h2 : Real.pi * f_i - Real.pi < Real.pi / 2 := by nlinarith [Real.pi_pos, hf.2]
  have hcos_pos : 0 < Real.cos (Real.pi * f_i - Real.pi) := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hshift : Real.cos (Real.pi * f_i) = -Real.cos (Real.pi * f_i - Real.pi) := by
    rw [← Real.cos_add_pi]
    ring_nf
  rw [hshift]
  nlinarith

/-! ### One-loop RG equation, limit cycles, and UV flow orientation -/

/-- Explicit one-loop RG trajectory $J(\ell) = (\ell / \pi + f_{r0} - i f_i)^{-1}$. -/
noncomputable def rgTrajectory (f_r0 f_i ℓ : ℝ) : ℂ :=
  (((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i)⁻¹

theorem rgTrajectory_def :
    rgTrajectory = fun f_r0 f_i ℓ : ℝ ↦ (((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i)⁻¹ := by
  rfl

@[simp]
theorem rgTrajectory_apply (f_r0 f_i ℓ : ℝ) :
    rgTrajectory f_r0 f_i ℓ = (((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i)⁻¹ := by
  rfl

/-- Inverse of `rgTrajectory` (holds unconditionally by `inv_inv`). -/
theorem inv_rgTrajectory (f_r0 f_i ℓ : ℝ) :
    (rgTrajectory f_r0 f_i ℓ)⁻¹ = ((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i := by
  rw [rgTrajectory_apply, inv_inv]

/-- Nonvanishing of `rgTrajectory` whenever $f_i \neq 0$. -/
theorem rgTrajectory_ne_zero {f_r0 f_i : ℝ} (hf : f_i ≠ 0) (ℓ : ℝ) :
    rgTrajectory f_r0 f_i ℓ ≠ 0 := by
  rw [rgTrajectory_apply]
  refine inv_ne_zero ?_
  intro h0
  have him : (((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i).im = 0 := by
    rw [h0, Complex.zero_im]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im,
    mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add, zero_sub, neg_eq_zero] at him
  exact hf him

/-- Real part of `rgTrajectory`. -/
theorem rgTrajectory_re (f_r0 f_i ℓ : ℝ) :
    (rgTrajectory f_r0 f_i ℓ).re =
      (ℓ / Real.pi + f_r0) / ((ℓ / Real.pi + f_r0) ^ 2 + f_i ^ 2) := by
  rw [rgTrajectory_apply, Complex.inv_re]
  simp [Complex.normSq_apply]
  ring

/-- Imaginary part of `rgTrajectory`. -/
theorem rgTrajectory_im (f_r0 f_i ℓ : ℝ) :
    (rgTrajectory f_r0 f_i ℓ).im =
      f_i / ((ℓ / Real.pi + f_r0) ^ 2 + f_i ^ 2) := by
  rw [rgTrajectory_apply, Complex.inv_im]
  simp [Complex.normSq_apply]
  ring

/-- `rgTrajectory` satisfies the one-loop RG equation $\frac{d}{d\ell}(1/J) = 1/\pi$. -/
theorem hasDerivAt_inv_rgTrajectory {f_r0 f_i : ℝ} (hf : f_i ≠ 0) (ℓ : ℝ) :
    rgTrajectory f_r0 f_i ℓ ≠ 0 ∧
      HasDerivAt (fun t ↦ (rgTrajectory f_r0 f_i t)⁻¹) (1 / Real.pi : ℂ) ℓ := by
  refine ⟨rgTrajectory_ne_zero hf ℓ, ?_⟩
  have heq : (fun t ↦ (rgTrajectory f_r0 f_i t)⁻¹) =
      fun t : ℝ ↦ ((t / Real.pi : ℝ) : ℂ) + ((f_r0 : ℂ) - Complex.I * f_i) := by
    ext t
    rw [inv_rgTrajectory]
    push_cast
    ring
  rw [heq]
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / Real.pi) (1 / Real.pi) ℓ := by
    simpa using (hasDerivAt_id ℓ).div_const Real.pi
  have hofReal : HasDerivAt (fun t : ℝ ↦ ((t / Real.pi : ℝ) : ℂ)) ((1 / Real.pi : ℝ) : ℂ) ℓ :=
    hdiv.ofReal_comp
  simpa using hofReal.add_const ((f_r0 : ℂ) - Complex.I * f_i)

/-- Uniqueness of solutions to the one-loop RG ODE $\frac{d}{d\ell}(1/J) = 1/\pi$, together
with RG invariance of $\mathrm{Im}(1/J)$ and linear flow of $\mathrm{Re}(1/J)$. -/
theorem rg_ode_solution {J : ℝ → ℂ}
    (hderiv : ∀ t, HasDerivAt (fun s ↦ (J s)⁻¹) (1 / Real.pi : ℂ) t) (ℓ : ℝ) :
    (J ℓ)⁻¹ = (ℓ / Real.pi : ℂ) + (J 0)⁻¹ ∧
      (J ℓ)⁻¹.im = (J 0)⁻¹.im ∧
      (J ℓ)⁻¹.re = ℓ / Real.pi + (J 0)⁻¹.re ∧
      J ℓ = rgTrajectory ((J 0)⁻¹.re) (-(J 0)⁻¹.im) ℓ := by
  let g : ℝ → ℂ := fun t ↦ (J t)⁻¹ - ((t / Real.pi : ℝ) : ℂ)
  have hgderiv : ∀ t, deriv g t = 0 := by
    intro t
    have hdiv : HasDerivAt (fun s : ℝ ↦ ((s / Real.pi : ℝ) : ℂ)) ((1 / Real.pi : ℝ) : ℂ) t :=
      ((hasDerivAt_id t).div_const Real.pi).ofReal_comp
    have hsub : HasDerivAt g ((1 / Real.pi : ℂ) - ((1 / Real.pi : ℝ) : ℂ)) t :=
      (hderiv t).sub hdiv
    have h0 : (1 / Real.pi : ℂ) - ((1 / Real.pi : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [h0] at hsub
    exact hsub.deriv
  have hdiff : ∀ t, DifferentiableAt ℝ g t := fun t ↦
    ((hderiv t).sub (((hasDerivAt_id t).div_const Real.pi).ofReal_comp)).differentiableAt
  have hconst : g ℓ = g 0 := is_const_of_deriv_eq_zero hdiff hgderiv ℓ 0
  have hinv : (J ℓ)⁻¹ = (ℓ / Real.pi : ℂ) + (J 0)⁻¹ := by
    dsimp [g] at hconst
    simp only [zero_div, Complex.ofReal_zero, sub_zero] at hconst
    push_cast at hconst ⊢
    linear_combination hconst
  refine ⟨hinv, ?_, ?_, ?_⟩
  · have him := congrArg Complex.im hinv
    simpa using him
  · have hre := congrArg Complex.re hinv
    simpa using hre
  · have hJinv : (J ℓ)⁻¹ = (rgTrajectory ((J 0)⁻¹.re) (-(J 0)⁻¹.im) ℓ)⁻¹ := by
      rw [hinv, inv_rgTrajectory]
      apply Complex.ext
      · simp
      · simp
    calc
      J ℓ = ((J ℓ)⁻¹)⁻¹ := (inv_inv (J ℓ)).symm
      _ = ((rgTrajectory ((J 0)⁻¹.re) (-(J 0)⁻¹.im) ℓ)⁻¹)⁻¹ := by rw [hJinv]
      _ = rgTrajectory ((J 0)⁻¹.re) (-(J 0)⁻¹.im) ℓ := inv_inv _

/-- Any everywhere-nonzero solution to the one-loop RG ODE has nonzero RG invariant
$-\mathrm{Im}(J(0)^{-1})$. -/
theorem rg_ode_im_ne_zero {J : ℝ → ℂ} (hJne : ∀ t, J t ≠ 0)
    (hderiv : ∀ t, HasDerivAt (fun s ↦ (J s)⁻¹) (1 / Real.pi : ℂ) t) :
    -(J 0)⁻¹.im ≠ 0 := by
  intro him0
  have hsol := (rg_ode_solution hderiv (-Real.pi * (J 0)⁻¹.re)).1
  have him_zero : (J 0)⁻¹.im = 0 := by linarith
  have hzero : (J (-Real.pi * (J 0)⁻¹.re))⁻¹ = 0 := by
    rw [hsol]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.div_ofReal_re, Complex.ofReal_re, Complex.zero_re]
      field_simp [Real.pi_ne_zero]
      ring
    · simp [him_zero]
  exact hJne (-Real.pi * (J 0)⁻¹.re) (inv_eq_zero.mp hzero)

/-- A nonvanishing solution of $\frac{dJ}{d\ell} = -\frac{1}{\pi} J^2$ satisfies the one-loop RG
ODE $\frac{d}{d\ell}(1/J) = \frac{1}{\pi}$. -/
theorem rg_ode_of_hasDerivAt {J : ℝ → ℂ} (hJne : ∀ t, J t ≠ 0)
    (hderiv : ∀ t, HasDerivAt J (-(1 / Real.pi : ℂ) * J t ^ 2) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (J s)⁻¹) (1 / Real.pi : ℂ) t := by
  have hinv := (hderiv t).inv (hJne t)
  have hval : -(-(1 / Real.pi : ℂ) * J t ^ 2) / J t ^ 2 = (1 / Real.pi : ℂ) := by
    field_simp [hJne t]
  exact hinv.congr_deriv hval

private theorem dist_sq_center_eq (J : ℂ) {f_i : ℝ} (hf : f_i ≠ 0) :
    dist J (Complex.I / (2 * (f_i : ℂ))) ^ 2 =
      Complex.normSq J - J.im / f_i + 1 / (4 * f_i ^ 2) := by
  rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (Complex.I / (2 * (f_i : ℂ))).re = 0 := by
    simp [Complex.div_re, Complex.normSq_ofReal]
  have him : (Complex.I / (2 * (f_i : ℂ))).im = 1 / (2 * f_i) := by
    simp [Complex.div_im, Complex.normSq_ofReal]
    field_simp [hf]
  simp only [Complex.sub_re, Complex.sub_im, hre, him, sub_zero]
  rw [Complex.normSq_apply]
  field_simp [hf]
  ring

/-- Characterization of the level set $-\mathrm{Im}(J^{-1}) = f_i$ as the punctured circle
centered at $i / (2 f_i)$ of radius $1 / (2 |f_i|)$. -/
theorem rgInvariant_eq_iff_mem_sphere {J : ℂ} (hJ : J ≠ 0) {f_i : ℝ} (hf : f_i ≠ 0) :
    -(J⁻¹).im = f_i ↔
      J ∈ Metric.sphere (Complex.I / (2 * (f_i : ℂ))) (1 / (2 * |f_i|)) := by
  rw [Metric.mem_sphere]
  have hnorm_ne : Complex.normSq J ≠ 0 := (Complex.normSq_pos.mpr hJ).ne'
  have hR_pos : 0 ≤ 1 / (2 * |f_i|) := by positivity
  rw [← sq_eq_sq₀ dist_nonneg hR_pos, dist_sq_center_eq J hf]
  have hsqR : (1 / (2 * |f_i|)) ^ 2 = 1 / (4 * f_i ^ 2) := by
    rw [div_pow, one_pow, mul_pow, sq_abs]
    ring
  rw [hsqR]
  have him_inv : -(J⁻¹).im = J.im / Complex.normSq J := by
    rw [Complex.inv_im]
    ring
  rw [him_inv, div_eq_iff hnorm_ne]
  constructor
  · intro h
    have h1 : J.im / f_i = Complex.normSq J := by
      rw [h]
      field_simp [hf]
    linarith
  · intro h
    have h2 : Complex.normSq J = J.im / f_i := by linarith
    field_simp [hf] at h2 ⊢
    linarith

/-- For $f_i > 0$ and $J \neq 0$, the exterior region $-\mathrm{Im}(J^{-1}) < f_i$ coincides with
the strict exterior of the circle of center $i/(2 f_i)$ and radius $1/(2 f_i)$. -/
theorem rgInvariant_lt_iff_dist_gt {J : ℂ} (hJ : J ≠ 0) {f_i : ℝ} (hf : 0 < f_i) :
    -(J⁻¹).im < f_i ↔
      1 / (2 * f_i) < dist J (Complex.I / (2 * (f_i : ℂ))) := by
  have hnorm_pos : 0 < Complex.normSq J := Complex.normSq_pos.mpr hJ
  have hR_pos : 0 ≤ 1 / (2 * f_i) := by positivity
  rw [← sq_lt_sq₀ hR_pos dist_nonneg, dist_sq_center_eq J hf.ne']
  have hsqR : (1 / (2 * f_i)) ^ 2 = 1 / (4 * f_i ^ 2) := by ring
  rw [hsqR]
  have him_inv : -(J⁻¹).im = J.im / Complex.normSq J := by
    rw [Complex.inv_im]
    ring
  rw [him_inv, div_lt_iff₀ hnorm_pos]
  constructor
  · intro h
    have h1 : J.im / f_i < Complex.normSq J := (div_lt_iff₀ hf).mpr (by linarith)
    linarith
  · intro h
    have h2 : J.im / f_i < Complex.normSq J := by linarith
    have h3 : J.im < Complex.normSq J * f_i := (div_lt_iff₀ hf).mp h2
    linarith

/-- For $f_i > 0$, the interior phase region $f_i < -\mathrm{Im}(J^{-1})$ coincides with the open
disk centered at $i / (2 f_i)$ of radius $1 / (2 f_i)$. -/
theorem lt_rgInvariant_iff_mem_ball {J : ℂ} {f_i : ℝ} (hf : 0 < f_i) :
    f_i < -(J⁻¹).im ↔
      J ∈ Metric.ball (Complex.I / (2 * (f_i : ℂ))) (1 / (2 * f_i)) := by
  rw [Metric.mem_ball]
  have hR_pos : 0 ≤ 1 / (2 * f_i) := by positivity
  rw [← sq_lt_sq₀ dist_nonneg hR_pos, dist_sq_center_eq J hf.ne']
  have hsqR : (1 / (2 * f_i)) ^ 2 = 1 / (4 * f_i ^ 2) := by ring
  rw [hsqR]
  have him_inv : -(J⁻¹).im = J.im / Complex.normSq J := by
    rw [Complex.inv_im]
    ring
  rw [him_inv]
  by_cases hJ : J = 0
  · subst hJ
    simp only [Complex.zero_im, zero_div, Complex.normSq_zero, sub_zero]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · have hnorm_pos : 0 < Complex.normSq J := Complex.normSq_pos.mpr hJ
    rw [lt_div_iff₀ hnorm_pos]
    constructor
    · intro h
      have h1 : Complex.normSq J < J.im / f_i := (lt_div_iff₀ hf).mpr (by linarith)
      linarith
    · intro h
      have h2 : Complex.normSq J < J.im / f_i := by linarith
      have h3 : Complex.normSq J * f_i < J.im := (lt_div_iff₀ hf).mp h2
      linarith

/-- Every `rgTrajectory` point lies on the limit-cycle circle centered at $i/(2 f_i)$ of radius
$1/(2|f_i|)$. -/
theorem rgTrajectory_mem_sphere {f_r0 f_i : ℝ} (hf : f_i ≠ 0) (ℓ : ℝ) :
    rgTrajectory f_r0 f_i ℓ ∈
      Metric.sphere (Complex.I / (2 * (f_i : ℂ))) (1 / (2 * |f_i|)) := by
  refine (rgInvariant_eq_iff_mem_sphere (rgTrajectory_ne_zero hf ℓ) hf).mp ?_
  rw [inv_rgTrajectory]
  simp

/-- UV convergence $J(\ell) \to 0$ as $\ell \to +\infty$. -/
theorem tendsto_rgTrajectory_atTop (f_r0 f_i : ℝ) :
    Tendsto (rgTrajectory f_r0 f_i) atTop (𝓝 0) := by
  have hre : Tendsto (fun ℓ : ℝ ↦ ℓ / Real.pi + f_r0) atTop atTop :=
    (Tendsto.atTop_add (tendsto_id.atTop_div_const Real.pi_pos) tendsto_const_nhds)
  have hnorm : Tendsto (fun ℓ : ℝ ↦ ‖((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i‖)
      atTop atTop := by
    refine tendsto_atTop_mono (fun ℓ ↦ ?_) (tendsto_abs_atTop_atTop.comp hre)
    have hre_eq : (((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i).re =
        ℓ / Real.pi + f_r0 := by
      simp
    calc
      |ℓ / Real.pi + f_r0| = |(((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i).re| := by
        rw [hre_eq]
      _ ≤ ‖((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i‖ := Complex.abs_re_le_norm _
  have hinv_norm : Tendsto (fun ℓ : ℝ ↦ ‖rgTrajectory f_r0 f_i ℓ‖) atTop (𝓝 0) := by
    have heq : (fun ℓ : ℝ ↦ ‖rgTrajectory f_r0 f_i ℓ‖) =
        fun ℓ : ℝ ↦ ‖((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i‖⁻¹ := by
      ext ℓ
      rw [rgTrajectory_apply, norm_inv]
    rw [heq]
    exact tendsto_inv_atTop_zero.comp hnorm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hinv_norm

/-- IR/reverse-flow limit $J(\ell) \to 0$ as $\ell \to -\infty$. -/
theorem tendsto_rgTrajectory_atBot (f_r0 f_i : ℝ) :
    Tendsto (rgTrajectory f_r0 f_i) atBot (𝓝 0) := by
  have hre : Tendsto (fun ℓ : ℝ ↦ ℓ / Real.pi + f_r0) atBot atBot := by
    have h1 : Tendsto (fun ℓ : ℝ ↦ (1 / Real.pi) * ℓ) atBot atBot :=
      Tendsto.const_mul_atBot (one_div_pos.mpr Real.pi_pos) tendsto_id
    have heq : (fun ℓ : ℝ ↦ ℓ / Real.pi + f_r0) = fun ℓ ↦ (1 / Real.pi) * ℓ + f_r0 := by
      ext ℓ
      ring
    rw [heq]
    exact h1.atBot_add tendsto_const_nhds
  have hnorm : Tendsto (fun ℓ : ℝ ↦ ‖((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i‖)
      atBot atTop := by
    refine tendsto_atTop_mono (fun ℓ ↦ ?_) (tendsto_abs_atBot_atTop.comp hre)
    have hre_eq : (((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i).re =
        ℓ / Real.pi + f_r0 := by
      simp
    calc
      |ℓ / Real.pi + f_r0| = |(((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i).re| := by
        rw [hre_eq]
      _ ≤ ‖((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i‖ := Complex.abs_re_le_norm _
  have hinv_norm : Tendsto (fun ℓ : ℝ ↦ ‖rgTrajectory f_r0 f_i ℓ‖) atBot (𝓝 0) := by
    have heq : (fun ℓ : ℝ ↦ ‖rgTrajectory f_r0 f_i ℓ‖) =
        fun ℓ : ℝ ↦ ‖((ℓ / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i‖⁻¹ := by
      ext ℓ
      rw [rgTrajectory_apply, norm_inv]
    rw [heq]
    exact tendsto_inv_atTop_zero.comp hnorm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hinv_norm

/-- Limit-cycle circle theorem for any solution of the one-loop RG equation with nonzero RG
invariant $f_i = -\mathrm{Im}(J(0)^{-1}) \neq 0$. -/
theorem rg_circle_trajectory {J : ℝ → ℂ}
    (hderiv : ∀ t, HasDerivAt (fun s ↦ (J s)⁻¹) (1 / Real.pi : ℂ) t)
    (hf : -(J 0)⁻¹.im ≠ 0) :
    let f_i := -(J 0)⁻¹.im
    let c : ℂ := Complex.I / (2 * (f_i : ℂ))
    let R : ℝ := 1 / (2 * |f_i|)
    (∀ ℓ, J ℓ ∈ Metric.sphere c R) ∧
      2 * R = |1 / (J 0)⁻¹.im| ∧
      (∀ ℓ, J ℓ ≠ 0) ∧
      Tendsto J atTop (𝓝 0) ∧
      Tendsto J atBot (𝓝 0) := by
  intro f_i c R
  have hR_eq : 2 * R = |1 / (J 0)⁻¹.im| := by
    dsimp [R, f_i]
    rw [abs_div, abs_one, abs_neg]
    ring_nf
  have heq : J = rgTrajectory ((J 0)⁻¹.re) f_i := by
    ext ℓ
    exact (rg_ode_solution hderiv ℓ).2.2.2
  refine ⟨?_, hR_eq, ?_, ?_, ?_⟩ <;> rw [heq]
  · exact fun ℓ ↦ rgTrajectory_mem_sphere hf ℓ
  · exact fun ℓ ↦ rgTrajectory_ne_zero hf ℓ
  · exact tendsto_rgTrajectory_atTop _ _
  · exact tendsto_rgTrajectory_atBot _ _

/-- Bijectivity of `rgTrajectory f_r0 f_i` onto the punctured limit-cycle circle
$\mathrm{sphere}(i / (2 f_i), 1 / (2 |f_i|)) \setminus \{0\}$. -/
theorem rgTrajectory_bijOn {f_r0 f_i : ℝ} (hf : f_i ≠ 0) :
    Set.BijOn (rgTrajectory f_r0 f_i) Set.univ
      (Metric.sphere (Complex.I / (2 * (f_i : ℂ))) (1 / (2 * |f_i|)) \ {0}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ _
    exact ⟨rgTrajectory_mem_sphere hf ℓ, rgTrajectory_ne_zero hf ℓ⟩
  · intro ℓ₁ _ ℓ₂ _ h
    have hinv : (rgTrajectory f_r0 f_i ℓ₁)⁻¹ = (rgTrajectory f_r0 f_i ℓ₂)⁻¹ := by rw [h]
    rw [inv_rgTrajectory, inv_rgTrajectory] at hinv
    have hre := congrArg Complex.re hinv
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero] at hre
    have hdiv : ℓ₁ / Real.pi = ℓ₂ / Real.pi := by linarith
    exact (div_left_inj₀ Real.pi_ne_zero).mp hdiv
  · rintro z ⟨hz_sphere, hz_ne⟩
    have hz_ne' : z ≠ 0 := hz_ne
    have him : -(z⁻¹).im = f_i := (rgInvariant_eq_iff_mem_sphere hz_ne' hf).mpr hz_sphere
    refine ⟨Real.pi * ((z⁻¹).re - f_r0), trivial, ?_⟩
    have hinv : (rgTrajectory f_r0 f_i (Real.pi * ((z⁻¹).re - f_r0)))⁻¹ = z⁻¹ := by
      rw [inv_rgTrajectory]
      apply Complex.ext
      · simp [Real.pi_ne_zero]
      · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_re, one_mul, zero_add, zero_sub]
        linarith
    calc
      rgTrajectory f_r0 f_i (Real.pi * ((z⁻¹).re - f_r0))
          = ((rgTrajectory f_r0 f_i (Real.pi * ((z⁻¹).re - f_r0)))⁻¹)⁻¹ := (inv_inv _).symm
      _ = (z⁻¹)⁻¹ := by rw [hinv]
      _ = z := inv_inv z

/-- Derivative of `rgTrajectory` along the RG parameter $\ell$:
$J'(\ell) = -\frac{1}{\pi} J(\ell)^2$. -/
theorem hasDerivAt_rgTrajectory {f_r0 f_i : ℝ} (hf : f_i ≠ 0) (ℓ : ℝ) :
    HasDerivAt (rgTrajectory f_r0 f_i)
      (-(1 / Real.pi : ℂ) * (rgTrajectory f_r0 f_i ℓ) ^ 2) ℓ := by
  let w : ℝ → ℂ := fun t ↦ ((t / Real.pi + f_r0 : ℝ) : ℂ) - Complex.I * f_i
  have hw_ne : w ℓ ≠ 0 := by
    intro h0
    have him : (w ℓ).im = 0 := by rw [h0, Complex.zero_im]
    dsimp [w] at him
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, zero_sub, neg_eq_zero] at him
    exact hf him
  have hw_deriv : HasDerivAt w (1 / Real.pi : ℂ) ℓ := by
    have heq : w = fun t : ℝ ↦ ((t / Real.pi : ℝ) : ℂ) + ((f_r0 : ℂ) - Complex.I * f_i) := by
      ext t
      dsimp [w]
      push_cast
      ring
    rw [heq]
    have hofReal : HasDerivAt (fun t : ℝ ↦ ((t / Real.pi : ℝ) : ℂ)) ((1 / Real.pi : ℝ) : ℂ) ℓ :=
      ((hasDerivAt_id ℓ).div_const Real.pi).ofReal_comp
    simpa using hofReal.add_const ((f_r0 : ℂ) - Complex.I * f_i)
  have hinv := hw_deriv.inv hw_ne
  have heq_J : w⁻¹ = rgTrajectory f_r0 f_i := by
    ext t
    rfl
  rw [heq_J] at hinv
  have hval : -(1 / Real.pi : ℂ) / w ℓ ^ 2 =
      -(1 / Real.pi : ℂ) * (rgTrajectory f_r0 f_i ℓ) ^ 2 := by
    change -(1 / Real.pi : ℂ) / w ℓ ^ 2 = -(1 / Real.pi : ℂ) * ((w ℓ)⁻¹) ^ 2
    ring
  exact hinv.congr_deriv hval

/-- Value of the derivative `deriv (rgTrajectory f_r0 f_i) ℓ`. -/
theorem deriv_rgTrajectory {f_r0 f_i : ℝ} (hf : f_i ≠ 0) (ℓ : ℝ) :
    deriv (rgTrajectory f_r0 f_i) ℓ = -(1 / Real.pi : ℂ) * (rgTrajectory f_r0 f_i ℓ) ^ 2 :=
  (hasDerivAt_rgTrajectory hf ℓ).deriv

/-- Exact signed angular velocity along the one-loop RG limit cycle:
$\mathrm{Im}(\overline{J(\ell) - c}\, J'(\ell)) =
-\frac{1}{2\pi f_i ((\ell/\pi + f_{r0})^2 + f_i^2)}$. -/
theorem angularVelocity_rgTrajectory {f_r0 f_i : ℝ} (hf : f_i ≠ 0) (ℓ : ℝ) :
    (star (rgTrajectory f_r0 f_i ℓ - Complex.I / (2 * (f_i : ℂ))) *
        deriv (rgTrajectory f_r0 f_i) ℓ).im =
      -(1 / (2 * Real.pi * f_i * ((ℓ / Real.pi + f_r0) ^ 2 + f_i ^ 2))) := by
  rw [deriv_rgTrajectory hf ℓ, rgTrajectory_apply]
  set x : ℝ := ℓ / Real.pi + f_r0
  set w : ℂ := (x : ℂ) - Complex.I * f_i
  have hw_re : w.re = x := by simp [w]
  have hw_im : w.im = -f_i := by simp [w]
  have hw_ne : w ≠ 0 := by
    intro h0
    have him : w.im = 0 := by rw [h0, Complex.zero_im]
    rw [hw_im] at him
    exact hf (neg_eq_zero.mp him)
  have hw_conj_ne : star w ≠ 0 := star_ne_zero.mpr hw_ne
  have hfi : (f_i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiff : w⁻¹ - Complex.I / (2 * (f_i : ℂ)) = (-Complex.I * star w) / (2 * f_i * w) := by
    field_simp [hw_ne, hfi]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, hw_re, hw_im]
      ring
    · simp [Complex.mul_im, Complex.conj_re, Complex.conj_im, hw_re, hw_im]
  have hstar_diff : star (w⁻¹ - Complex.I / (2 * (f_i : ℂ))) =
      (Complex.I * w) / (2 * (f_i : ℂ) * star w) := by
    rw [hdiff]
    simp [Complex.conj_I]
  have hww : w * star w = ((x ^ 2 + f_i ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, hw_re, hw_im]
      ring
    · rw [Complex.ofReal_im]
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im, hw_re, hw_im]
      ring
  have hprod : star (w⁻¹ - Complex.I / (2 * (f_i : ℂ))) * (-(1 / Real.pi : ℂ) * w⁻¹ ^ 2) =
      -Complex.I / (2 * (Real.pi : ℂ) * f_i * ((x ^ 2 + f_i ^ 2 : ℝ) : ℂ)) := by
    rw [hstar_diff]
    calc
      (Complex.I * w) / (2 * (f_i : ℂ) * star w) * (-(1 / (Real.pi : ℂ)) * w⁻¹ ^ 2)
          = -Complex.I / (2 * (Real.pi : ℂ) * f_i * (w * star w)) := by
              field_simp [hw_ne, hw_conj_ne, hfi, hpi]
      _ = -Complex.I / (2 * (Real.pi : ℂ) * f_i * ((x ^ 2 + f_i ^ 2 : ℝ) : ℂ)) := by
            rw [hww]
  rw [hprod]
  have hden_im : (2 * (Real.pi : ℂ) * f_i * ((x ^ 2 + f_i ^ 2 : ℝ) : ℂ)) =
      ((2 * Real.pi * f_i * (x ^ 2 + f_i ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hden_im, Complex.div_ofReal_im, Complex.neg_im, Complex.I_im, neg_div]

/-- In the upper half-plane ($f_i > 0$), the UV RG flow has strictly negative angular velocity
(clockwise orientation). -/
theorem angularVelocity_rgTrajectory_neg_of_pos {f_r0 f_i : ℝ} (hf : 0 < f_i) (ℓ : ℝ) :
    (star (rgTrajectory f_r0 f_i ℓ - Complex.I / (2 * (f_i : ℂ))) *
        deriv (rgTrajectory f_r0 f_i) ℓ).im < 0 := by
  rw [angularVelocity_rgTrajectory hf.ne' ℓ]
  have hden : 0 < 2 * Real.pi * f_i * ((ℓ / Real.pi + f_r0) ^ 2 + f_i ^ 2) := by
    have hsq : 0 < (ℓ / Real.pi + f_r0) ^ 2 + f_i ^ 2 := by positivity
    exact mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hf) hsq
  linarith [one_div_pos.mpr hden]

/-- In the lower half-plane ($f_i < 0$), the UV RG flow has strictly positive angular velocity
(counter-clockwise orientation). -/
theorem angularVelocity_rgTrajectory_pos_of_neg {f_r0 f_i : ℝ} (hf : f_i < 0) (ℓ : ℝ) :
    0 < (star (rgTrajectory f_r0 f_i ℓ - Complex.I / (2 * (f_i : ℂ))) *
        deriv (rgTrajectory f_r0 f_i) ℓ).im := by
  rw [angularVelocity_rgTrajectory hf.ne ℓ]
  have hden : 2 * Real.pi * f_i * ((ℓ / Real.pi + f_r0) ^ 2 + f_i ^ 2) < 0 := by
    have hsq : 0 < (ℓ / Real.pi + f_r0) ^ 2 + f_i ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hf.ne)
    have h1 : 2 * Real.pi * f_i < 0 := mul_neg_of_pos_of_neg (mul_pos two_pos Real.pi_pos) hf
    exact mul_neg_of_neg_of_pos h1 hsq
  have hinv : 1 / (2 * Real.pi * f_i * ((ℓ / Real.pi + f_r0) ^ 2 + f_i ^ 2)) < 0 :=
    one_div_neg.mpr hden
  linarith

/-- Explicit upper-half-plane counterexample at $f_{r0} = 0$, $f_i = 1$, $\ell = 0$ showing that
the one-loop RG flow $\frac{d}{d\ell}(1/J) = 1/\pi$ traverses the circle in the clockwise
direction (negative signed angular velocity), refuting the counter-clockwise UV orientation in
the upper half-plane. -/
theorem erratum_rg_uv_clockwise_in_upper_half_plane :
    let J := rgTrajectory 0 1
    (∀ t, J t ≠ 0) ∧
      (∀ t, HasDerivAt (fun s ↦ (J s)⁻¹) (1 / Real.pi : ℂ) t) ∧
      (∀ t, 0 < (J t).im) ∧
      (∀ t, J t ∈ Metric.sphere (Complex.I / 2) (1 / 2)) ∧
      J 0 = Complex.I ∧
      deriv J 0 = (1 / Real.pi : ℂ) ∧
      (star (J 0 - Complex.I / 2) * deriv J 0).im = -(1 / (2 * Real.pi)) ∧
      (∀ t, (star (J t - Complex.I / 2) * deriv J t).im < 0) := by
  intro J
  have hJ0 : J 0 = Complex.I := by
    dsimp [J]
    rw [rgTrajectory_apply]
    simp
  have hderiv0 : deriv J 0 = (1 / Real.pi : ℂ) := by
    dsimp [J]
    rw [deriv_rgTrajectory one_ne_zero 0]
    have hsq : (rgTrajectory 0 1 0) ^ 2 = -1 := by
      have h0 : rgTrajectory 0 1 0 = Complex.I := hJ0
      rw [h0, Complex.I_sq]
    rw [hsq]
    ring
  have hc : Complex.I / (2 * ((1 : ℝ) : ℂ)) = Complex.I / 2 := by norm_num
  have hR : (1 : ℝ) / (2 * |(1 : ℝ)|) = 1 / 2 := by norm_num
  refine ⟨fun t ↦ rgTrajectory_ne_zero one_ne_zero t,
    fun t ↦ (hasDerivAt_inv_rgTrajectory one_ne_zero t).2,
    fun t ↦ ?_,
    fun t ↦ ?_,
    hJ0, hderiv0, ?_, ?_⟩
  · dsimp [J]
    rw [rgTrajectory_im]
    positivity
  · dsimp [J]
    simpa [hc, hR] using rgTrajectory_mem_sphere (f_r0 := 0) (f_i := 1) one_ne_zero t
  · have hω := angularVelocity_rgTrajectory (f_r0 := 0) (f_i := 1) one_ne_zero 0
    simpa [J, hc] using hω
  · intro t
    have hω := angularVelocity_rgTrajectory_neg_of_pos (f_r0 := 0) (f_i := 1) one_pos t
    simpa [J, hc] using hω

/-- Existential witness form of the upper-half-plane clockwise UV orientation counterexample. -/
theorem erratum_exists_clockwise_upper_half_plane_rg :
    ∃ J : ℝ → ℂ,
      (∀ t, J t ≠ 0) ∧
      (∀ t, HasDerivAt (fun s ↦ (J s)⁻¹) (1 / Real.pi : ℂ) t) ∧
      (∀ t, 0 < (J t).im) ∧
      (∀ t, J t ∈ Metric.sphere (Complex.I / 2) (1 / 2)) ∧
      J 0 = Complex.I ∧
      deriv J 0 = (1 / Real.pi : ℂ) ∧
      (star (J 0 - Complex.I / 2) * deriv J 0).im = -(1 / (2 * Real.pi)) ∧
      (∀ t, (star (J t - Complex.I / 2) * deriv J t).im < 0) :=
  ⟨rgTrajectory 0 1, erratum_rg_uv_clockwise_in_upper_half_plane⟩

end Papers.arxiv_2608_19519

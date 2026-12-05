module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Heredia, "From Adam to Adam-Like
   Lagrangians: Second-Order Nonlocal Dynamics", arXiv:2602.09101 (v1),
   https://arxiv.org/abs/2602.09101. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09101.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Inertial Adam Dynamics, Proposition 1, and Lemma 1

Section 2 (Algorithm 1, Proposition 1, and Lemma 1) of `arXiv:2602.09101v1` (*From Adam to
Adam-Like Lagrangians: Second-Order Nonlocal Dynamics* by Carlos Heredia).

## Main declarations
- **Discrete Adam & 1D bridge**: `isotropicAdamStep_secondMoment_nonneg`,
  `isotropicAdamRollout_secondMoment_nonneg`, `isotropicSecondMomentHat_rollout_nonneg`,
  `isotropicAdamRollout_of_gradient_zero`, `isotropicAdamStep_fin1_eq_adamStep`.
- **Characteristic roots & kernel ODE**: `charRootPlus`, `charRootMinus`, `charPoly_charRootPlus`,
  `charPoly_charRootMinus`, `charRootPlus_re_neg`, `charRootMinus_re_neg`,
  `adamKernel_eq_charRoots`, `contDiff_adamKernel`, `deriv_adamKernel_zero`, `adamKernel_ode`,
  `abs_adamKernel_le`.
- **Proposition 1 & Lemma 1**: `eq_of_secondOrder_ode_zero_init`, `adamMoment1_ode`,
  `eq_adamMoment1_of_ode`, `adamMoment2_ode`, `eq_adamMoment2_of_ode`,
  `biasCorrected_ratio_eq_eta_smul_force`, `norm_taylor2_step_sub_le`,
  `solvesInertialAdamOn_Ici_iff_shifted`, `adamKernelNegInt_le_decay_mul_posInt`,
  `adamMoment2_nonneg_of_lt_half`, `adamMoment2_nonneg_of_half_le`.

## Source correspondence
`iclr_conference.tex` (`arXiv:2602.09101v1`), lines 159–405.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2602_09101

open Filter MeasureTheory Optimization Real Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Isotropic Discrete Adam Invariants and 1D `Optimization.adamStep` Bridge -/

/-- Step counter invariant for the isotropic discrete Adam rollout. -/
theorem isotropicAdamRollout_step {d : ℕ} (cfg : AdamParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : (isotropicAdamRollout cfg f θ₀ k).step = k :=
  Optimization.isotropicAdamRollout_step cfg f θ₀ k
/-- Single-step preservation of scalar second-moment nonnegativity when `β₂ ∈ [0, 1]`. -/
theorem isotropicAdamStep_secondMoment_nonneg {d : ℕ} (cfg : AdamParams)
    (st : IsotropicAdamState (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d))
    (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment) :
    0 ≤ (isotropicAdamStep cfg st g).secondMoment :=
  Optimization.isotropicAdamStep_secondMoment_nonneg cfg st g hβ0 hβ1 hv
/-- Every isotropic Adam rollout iterate has nonnegative second moment when `β₂ ∈ [0, 1]`. -/
theorem isotropicAdamRollout_secondMoment_nonneg {d : ℕ} {cfg : AdamParams}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 ≤ 1) :
    0 ≤ (isotropicAdamRollout cfg f θ₀ k).secondMoment :=
  Optimization.isotropicAdamRollout_secondMoment_nonneg f θ₀ k hβ0 hβ1
/-- Nonnegativity of `isotropicSecondMomentHat` along an isotropic Adam rollout for `k ≠ 0`. -/
theorem isotropicSecondMomentHat_rollout_nonneg {d : ℕ} {cfg : AdamParams}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    (hcfg : cfg.IsAdmissible) (hk : k ≠ 0) :
    0 ≤ isotropicSecondMomentHat cfg (isotropicAdamRollout cfg f θ₀ k) :=
  Optimization.isotropicSecondMomentHat_rollout_nonneg f θ₀ hcfg hk
/-- Stationarity of the closed-loop isotropic Adam rollout at `gradient f θ₀ = 0`. -/
theorem isotropicAdamRollout_of_gradient_zero {d : ℕ} (cfg : AdamParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (hg : gradient f θ₀ = 0)
    (k : ℕ) : isotropicAdamRollout cfg f θ₀ k = ⟨k, θ₀, 0, 0⟩ :=
  Optimization.isotropicAdamRollout_of_gradient_zero cfg f θ₀ hg k
/-- Canonical identification of `IsotropicAdamState (EuclideanSpace ℝ (Fin 1))` with
`Optimization.AdamState (Fin 1)`. -/
def IsotropicAdamState.toAdamState (st : IsotropicAdamState (EuclideanSpace ℝ (Fin 1))) :
    AdamState (Fin 1) :=
  ⟨st.step, st.params.ofLp, st.firstMoment.ofLp, fun _ ↦ st.secondMoment⟩
/-- Unfolding equation for `IsotropicAdamState.toAdamState`. -/
theorem IsotropicAdamState.toAdamState_def (st : IsotropicAdamState (EuclideanSpace ℝ (Fin 1))) :
    IsotropicAdamState.toAdamState st =
      ⟨st.step, st.params.ofLp, st.firstMoment.ofLp, fun _ ↦ st.secondMoment⟩ := rfl
/-- In dimension `d = 1`, `isotropicAdamStep` agrees identically with `Optimization.adamStep`. -/
theorem isotropicAdamStep_fin1_eq_adamStep (cfg : AdamParams)
    (st : IsotropicAdamState (EuclideanSpace ℝ (Fin 1))) (g : EuclideanSpace ℝ (Fin 1)) :
    IsotropicAdamState.toAdamState (isotropicAdamStep cfg st g) =
      Optimization.adamStep cfg (IsotropicAdamState.toAdamState st) g.ofLp := by
  have hnorm : ‖g‖ ^ 2 = (g.ofLp 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  ext i
  · simp [IsotropicAdamState.toAdamState, isotropicAdamStep_step]
  · rw [Fin.eq_zero i]
    simp only [IsotropicAdamState.toAdamState, isotropicAdamStep_def, Optimization.adamStep_params,
      WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, hnorm]; ring
  · simp [IsotropicAdamState.toAdamState, isotropicAdamStep_def]
  · rw [Fin.eq_zero i]; simp [IsotropicAdamState.toAdamState, isotropicAdamStep_def, hnorm]

/-! ### 2. Characteristic Roots and Homogeneous Kernel ODE -/

/-- Upper characteristic root `ω_+` of `(α^2 / 2) ω^2 + α ω + (1 - β) = 0`. -/
def charRootPlus (α β : ℝ) : ℂ :=
  if 1 / 2 ≤ β then ((-1 + Real.sqrt (2 * β - 1) : ℝ) : ℂ) / α
  else ((-1 : ℂ) + Complex.I * Real.sqrt (1 - 2 * β)) / α
/-- Unfolding equation for `charRootPlus`. -/
theorem charRootPlus_def (α β : ℝ) : charRootPlus α β =
    if 1 / 2 ≤ β then ((-1 + Real.sqrt (2 * β - 1) : ℝ) : ℂ) / α
    else ((-1 : ℂ) + Complex.I * Real.sqrt (1 - 2 * β)) / α := rfl
/-- Lower characteristic root `ω_-` of `(α^2 / 2) ω^2 + α ω + (1 - β) = 0`. -/
def charRootMinus (α β : ℝ) : ℂ :=
  if 1 / 2 ≤ β then ((-1 - Real.sqrt (2 * β - 1) : ℝ) : ℂ) / α
  else ((-1 : ℂ) - Complex.I * Real.sqrt (1 - 2 * β)) / α
/-- Unfolding equation for `charRootMinus`. -/
theorem charRootMinus_def (α β : ℝ) : charRootMinus α β =
    if 1 / 2 ≤ β then ((-1 - Real.sqrt (2 * β - 1) : ℝ) : ℂ) / α
    else ((-1 : ℂ) - Complex.I * Real.sqrt (1 - 2 * β)) / α := rfl
/-- `charRootPlus α β` solves `(α^2 / 2) ω^2 + α ω + (1 - β) = 0` when `α ≠ 0`. -/
theorem charPoly_charRootPlus {α β : ℝ} (hα : α ≠ 0) :
    ((α : ℂ) ^ 2 / 2) * charRootPlus α β ^ 2 + α * charRootPlus α β + (1 - β) = 0 := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [charRootPlus_def]; split_ifs with hβ
  · have hsq : ((Real.sqrt (2 * β - 1) : ℂ)) ^ 2 = 2 * (β : ℂ) - 1 := by
      norm_cast; exact Real.sq_sqrt (by linarith)
    push_cast; field_simp [hαc]; linear_combination hsq
  · have hsq : ((Real.sqrt (1 - 2 * β) : ℂ)) ^ 2 = 1 - 2 * (β : ℂ) := by
      norm_cast; exact Real.sq_sqrt (by linarith)
    field_simp [hαc]; linear_combination -hsq + ((Real.sqrt (1 - 2 * β) : ℂ)) ^ 2 * Complex.I_sq
/-- `charRootMinus α β` solves `(α^2 / 2) ω^2 + α ω + (1 - β) = 0` when `α ≠ 0`. -/
theorem charPoly_charRootMinus {α β : ℝ} (hα : α ≠ 0) :
    ((α : ℂ) ^ 2 / 2) * charRootMinus α β ^ 2 + α * charRootMinus α β + (1 - β) = 0 := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [charRootMinus_def]; split_ifs with hβ
  · have hsq : ((Real.sqrt (2 * β - 1) : ℂ)) ^ 2 = 2 * (β : ℂ) - 1 := by
      norm_cast; exact Real.sq_sqrt (by linarith)
    push_cast; field_simp [hαc]; linear_combination hsq
  · have hsq : ((Real.sqrt (1 - 2 * β) : ℂ)) ^ 2 = 1 - 2 * (β : ℂ) := by
      norm_cast; exact Real.sq_sqrt (by linarith)
    field_simp [hαc]; linear_combination -hsq + ((Real.sqrt (1 - 2 * β) : ℂ)) ^ 2 * Complex.I_sq
/-- Exponential stability `Re(ω_+) < 0` for `0 < α` and `β < 1`. -/
theorem charRootPlus_re_neg {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : (charRootPlus α β).re < 0 := by
  rw [charRootPlus_def]; split_ifs with h
  · rw [← Complex.ofReal_div, Complex.ofReal_re]
    have hlt := Real.sqrt_lt_sqrt (by linarith) (show 2 * β - 1 < 1 by linarith)
    rw [Real.sqrt_one] at hlt; exact div_neg_of_neg_of_pos (by linarith) hα
  · rw [show (((-1 : ℂ) + Complex.I * Real.sqrt (1 - 2 * β)) / α).re = -1 / α by
      simp [div_eq_mul_inv]; field_simp [hα.ne']]; exact div_neg_of_neg_of_pos (by norm_num) hα
/-- Exponential stability `Re(ω_-) < 0` for `0 < α`. -/
theorem charRootMinus_re_neg {α : ℝ} (hα : 0 < α) (β : ℝ) : (charRootMinus α β).re < 0 := by
  rw [charRootMinus_def]; split_ifs with h
  · rw [← Complex.ofReal_div, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (by linarith [Real.sqrt_nonneg (2 * β - 1)]) hα
  · rw [show (((-1 : ℂ) - Complex.I * Real.sqrt (1 - 2 * β)) / α).re = -1 / α by
      simp [div_eq_mul_inv]; field_simp [hα.ne']]; exact div_neg_of_neg_of_pos (by norm_num) hα
/-- Green's formula expressing `adamKernel` via `charRootPlus` and `charRootMinus` (`β ≠ 1 / 2`). -/
theorem adamKernel_eq_charRoots {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 1 / 2) (s : ℝ) :
    (adamKernel α β s : ℂ) = (2 / ((α : ℂ) * (charRootPlus α β - charRootMinus α β))) *
      (Complex.exp (charRootPlus α β * s) - Complex.exp (charRootMinus α β * s)) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · have hρc : (underdampedRho β : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    simp only [adamKernel_of_lt_half hlt, charRootPlus_def, charRootMinus_def, not_le.mpr hlt,
      ↓reduceIte, ← underdampedRho_def]
    set z : ℂ := ((underdampedRho β * s / α : ℝ) : ℂ)
    rw [show (2 : ℂ) / ((α : ℂ) * (((-1 : ℂ) + Complex.I * underdampedRho β) / α -
          ((-1 : ℂ) - Complex.I * underdampedRho β) / α)) = 1 / (Complex.I * underdampedRho β) by
        field_simp [hαc, hρc, Complex.I_ne_zero]; ring,
      show ((-1 : ℂ) + Complex.I * underdampedRho β) / α * s =
          ((-s / α : ℝ) : ℂ) + z * Complex.I by simp only [z]; push_cast; ring,
      show ((-1 : ℂ) - Complex.I * underdampedRho β) / α * s =
          ((-s / α : ℝ) : ℂ) + -(z * Complex.I) by simp only [z]; push_cast; ring,
      Complex.exp_add, Complex.exp_add, ← mul_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_sin, Complex.sin, neg_mul,
      show ((2 / underdampedRho β : ℝ) : ℂ) = 2 / (underdampedRho β : ℂ) by push_cast; rfl]
    set E := Complex.exp ((-s / α : ℝ) : ℂ); set Ep := Complex.exp (z * Complex.I)
    set Em := Complex.exp (-(z * Complex.I))
    field_simp [hρc, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
  · have hκc : (overdampedKappa β : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    simp only [adamKernel_of_gt_half hgt, charRootPlus_def, charRootMinus_def, hgt.le, ↓reduceIte,
      ← overdampedKappa_def, Real.sinh_eq]
    rw [show (2 : ℂ) / ((α : ℂ) * (((-1 + overdampedKappa β : ℝ) : ℂ) / α -
          ((-1 - overdampedKappa β : ℝ) : ℂ) / α)) = 1 / overdampedKappa β by
        push_cast; field_simp [hαc, hκc]; ring,
      show ((-1 + overdampedKappa β : ℝ) : ℂ) / α * s =
          ((-s / α : ℝ) : ℂ) + ((overdampedKappa β * s / α : ℝ) : ℂ) by push_cast; ring,
      show ((-1 - overdampedKappa β : ℝ) : ℂ) / α * s =
          ((-s / α : ℝ) : ℂ) + ((-(overdampedKappa β * s / α) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_add]; push_cast; field_simp [hκc]

/-- Smoothness (`C^∞`) of the second-order Adam memory kernel `s ↦ adamKernel α β s`. -/
theorem contDiff_adamKernel (α β : ℝ) : ContDiff ℝ ∞ (adamKernel α β) := by
  rcases lt_trichotomy β (1 / 2) with h | rfl | h
  · rw [funext (adamKernel_of_lt_half h)]; fun_prop
  · rw [funext (adamKernel_one_half α)]; fun_prop
  · rw [funext (adamKernel_of_gt_half h)]; fun_prop

private lemma damped_exp_ode {α β : ℝ} (hα : α ≠ 0) {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (((2 * β - 1) / α ^ 2) * g t) t) :
    let φ := fun t ↦ Real.exp (-t / α) * g t
    (∀ t, HasDerivAt φ (Real.exp (-t / α) * ((-1 / α) * g t + g' t)) t) ∧
      ∀ t, (α ^ 2 / 2) * deriv (deriv φ) t + α * deriv φ t + (1 - β) * φ t = 0 := by
  intro φ
  have hexp : ∀ t, HasDerivAt (fun u ↦ Real.exp (-u / α)) (Real.exp (-t / α) * (-1 / α)) t :=
    fun t ↦ (((hasDerivAt_id' t).neg).div_const α).exp.congr_deriv rfl
  have hd1 : ∀ t, HasDerivAt φ (Real.exp (-t / α) * ((-1 / α) * g t + g' t)) t :=
    fun t ↦ ((hexp t).mul (hg t)).congr_deriv (by ring)
  refine ⟨hd1, fun t ↦ ?_⟩
  have hd2 : HasDerivAt (deriv φ) (Real.exp (-t / α) * (-1 / α) * ((-1 / α) * g t + g' t) +
      Real.exp (-t / α) * ((-1 / α) * g' t + ((2 * β - 1) / α ^ 2) * g t)) t := by
    rw [show deriv φ = fun s ↦ Real.exp (-s / α) * ((-1 / α) * g s + g' s) from
      funext fun s ↦ (hd1 s).deriv]; exact (hexp t).mul (((hg t).const_mul (-1 / α)).add (hg' t))
  rw [hd2.deriv, (hd1 t).deriv]; dsimp only [φ]; field_simp [hα]; ring

private structure KernelSep (α β : ℝ) where
  (ψ₁ φ₂ ψ₂ : ℝ → ℝ)
  (cont_ψ₁ : Continuous ψ₁) (cont_ψ₂ : Continuous ψ₂) (smooth_φ₂ : ContDiff ℝ ∞ φ₂)
  (ψ₁_zero : ψ₁ 0 = 1) (ψ₂_zero : ψ₂ 0 = 0)
  sep : ∀ t τ, adamKernel α β (t - τ) = adamKernel α β t * ψ₁ τ - φ₂ t * ψ₂ τ
  wronsk : ∀ t, deriv (adamKernel α β) t * ψ₁ t - deriv φ₂ t * ψ₂ t = 2 / α
  ode₁ : ∀ t, (α ^ 2 / 2) * deriv (deriv (adamKernel α β)) t +
    α * deriv (adamKernel α β) t + (1 - β) * adamKernel α β t = 0
  ode₂ : ∀ t, (α ^ 2 / 2) * deriv (deriv φ₂) t + α * deriv φ₂ t + (1 - β) * φ₂ t = 0

private lemma exists_adamKernel_sep {α : ℝ} (hα : α ≠ 0) (β : ℝ) : Nonempty (KernelSep α β) := by
  have hexp_inv : ∀ t : ℝ, Real.exp (-t / α) * Real.exp (t / α) = 1 := fun t ↦ by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  rcases lt_trichotomy β (1 / 2) with hlt | rfl | hgt
  · set ρ := underdampedRho β
    have h2β : 2 * β - 1 = -ρ ^ 2 := by
      dsimp only [ρ]; rw [underdampedRho_def, Real.sq_sqrt (by linarith)]; ring
    have hρ : ρ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hu : ∀ t, HasDerivAt (fun s ↦ ρ * s / α) (ρ / α) t :=
      fun t ↦ (((hasDerivAt_id' t).const_mul ρ).div_const α).congr_deriv (by ring)
    obtain ⟨hd₁, hode₁⟩ := damped_exp_ode (β := β) hα
      (fun t ↦ ((hu t).sin.const_mul (2 / ρ)).congr_deriv (by field_simp [hρ]))
      (fun t ↦ ((hu t).cos.const_mul (2 / α)).congr_deriv (by rw [h2β]; field_simp [hα, hρ]))
    obtain ⟨hd₂, hode₂⟩ := damped_exp_ode (β := β) hα
      (fun t ↦ ((hu t).cos.const_mul (2 / ρ)).congr_deriv (by field_simp [hρ]))
      (fun t ↦ ((hu t).sin.const_mul (-(2 / α))).congr_deriv (by rw [h2β]; field_simp [hα, hρ]))
    have hK : adamKernel α β = fun t ↦ Real.exp (-t / α) * ((2 / ρ) * Real.sin (ρ * t / α)) := by
      ext t; rw [adamKernel_of_lt_half hlt, ← show ρ = underdampedRho β from rfl]; ring
    refine ⟨⟨fun τ ↦ Real.exp (τ / α) * Real.cos (ρ * τ / α),
      fun t ↦ Real.exp (-t / α) * ((2 / ρ) * Real.cos (ρ * t / α)),
      fun τ ↦ Real.exp (τ / α) * Real.sin (ρ * τ / α), by fun_prop, by fun_prop, by fun_prop,
      by simp, by simp, fun t τ ↦ ?_, fun t ↦ ?_, fun t ↦ by rw [hK]; exact hode₁ t, hode₂⟩⟩
    · simp only [adamKernel_of_lt_half hlt, ← show ρ = underdampedRho β from rfl]
      rw [show -(t - τ) / α = -t / α + τ / α by ring, Real.exp_add,
        show ρ * (t - τ) / α = ρ * t / α - ρ * τ / α by ring, Real.sin_sub]; ring
    · rw [hK, (hd₁ t).deriv, (hd₂ t).deriv]; linear_combination (2 / α) * hexp_inv t +
        (2 / α) * (Real.exp (-t / α) * Real.exp (t / α)) * Real.cos_sq_add_sin_sq (ρ * t / α)
  · obtain ⟨hd₁, hode₁⟩ := damped_exp_ode (β := 1 / 2) hα
      (g := fun s ↦ (2 / α) * s) (g' := fun _ ↦ 2 / α)
      (fun t ↦ ((hasDerivAt_id' t).const_mul (2 / α)).congr_deriv (by ring))
      (fun t ↦ (hasDerivAt_const t (2 / α)).congr_deriv (by ring))
    obtain ⟨hd₂, hode₂⟩ := damped_exp_ode (β := 1 / 2) hα (g := fun _ ↦ 2 / α) (g' := fun _ ↦ 0)
      (fun t ↦ hasDerivAt_const t (2 / α))
      (fun t ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring))
    have hK : adamKernel α (1 / 2) = fun t ↦ Real.exp (-t / α) * ((2 / α) * t) := by
      ext t; rw [adamKernel_one_half]; ring
    refine ⟨⟨fun τ ↦ Real.exp (τ / α), fun t ↦ Real.exp (-t / α) * (2 / α),
      fun τ ↦ τ * Real.exp (τ / α), by fun_prop, by fun_prop, by fun_prop, by simp, by simp,
      fun t τ ↦ ?_, fun t ↦ ?_, fun t ↦ by rw [hK]; exact hode₁ t, hode₂⟩⟩
    · simp only [adamKernel_one_half]
      rw [show -(t - τ) / α = -t / α + τ / α by ring, Real.exp_add]; ring
    · rw [hK, (hd₁ t).deriv, (hd₂ t).deriv]; linear_combination (2 / α) * hexp_inv t
  · set κ := overdampedKappa β; have hκ2 : κ ^ 2 = 2 * β - 1 := Real.sq_sqrt (by linarith)
    have hκ : κ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hu : ∀ t, HasDerivAt (fun s ↦ κ * s / α) (κ / α) t :=
      fun t ↦ (((hasDerivAt_id' t).const_mul κ).div_const α).congr_deriv (by ring)
    obtain ⟨hd₁, hode₁⟩ := damped_exp_ode (β := β) hα
      (fun t ↦ ((hu t).sinh.const_mul (2 / κ)).congr_deriv (by field_simp [hκ]))
      (fun t ↦ ((hu t).cosh.const_mul (2 / α)).congr_deriv (by rw [← hκ2]; field_simp [hα, hκ]))
    obtain ⟨hd₂, hode₂⟩ := damped_exp_ode (β := β) hα
      (fun t ↦ ((hu t).cosh.const_mul (2 / κ)).congr_deriv (by field_simp [hκ]))
      (fun t ↦ ((hu t).sinh.const_mul (2 / α)).congr_deriv (by rw [← hκ2]; field_simp [hα, hκ]))
    have hK : adamKernel α β = fun t ↦ Real.exp (-t / α) * ((2 / κ) * Real.sinh (κ * t / α)) := by
      ext t; rw [adamKernel_of_gt_half hgt, ← show κ = overdampedKappa β from rfl]; ring
    refine ⟨⟨fun τ ↦ Real.exp (τ / α) * Real.cosh (κ * τ / α),
      fun t ↦ Real.exp (-t / α) * ((2 / κ) * Real.cosh (κ * t / α)),
      fun τ ↦ Real.exp (τ / α) * Real.sinh (κ * τ / α), by fun_prop, by fun_prop, by fun_prop,
      by simp, by simp, fun t τ ↦ ?_, fun t ↦ ?_, fun t ↦ by rw [hK]; exact hode₁ t, hode₂⟩⟩
    · simp only [adamKernel_of_gt_half hgt, ← show κ = overdampedKappa β from rfl]
      rw [show -(t - τ) / α = -t / α + τ / α by ring, Real.exp_add,
        show κ * (t - τ) / α = κ * t / α - κ * τ / α by ring, Real.sinh_sub]; ring
    · rw [hK, (hd₁ t).deriv, (hd₂ t).deriv]; linear_combination (2 / α) * hexp_inv t +
        (2 / α) * (Real.exp (-t / α) * Real.exp (t / α)) * Real.cosh_sq_sub_sinh_sq (κ * t / α)

/-- Initial velocity `K_β'(0) = 2 / α` of `adamKernel` when `α ≠ 0`. -/
theorem deriv_adamKernel_zero {α : ℝ} (hα : α ≠ 0) (β : ℝ) : deriv (adamKernel α β) 0 = 2 / α := by
  obtain ⟨S⟩ := exists_adamKernel_sep hα β; simpa [S.ψ₁_zero, S.ψ₂_zero] using S.wronsk 0
/-- The kernel `adamKernel α β` solves `(α^2 / 2) K''(s) + α K'(s) + (1 - β) K(s) = 0` (`α ≠ 0`). -/
theorem adamKernel_ode {α : ℝ} (hα : α ≠ 0) (β s : ℝ) :
    (α ^ 2 / 2) * deriv (deriv (adamKernel α β)) s + α * deriv (adamKernel α β) s +
      (1 - β) * adamKernel α β s = 0 := (exists_adamKernel_sep hα β).some.ode₁ s

/-- Uniform exponential envelope `|K_β(s)| ≤ (2 s / α) exp(-((1 - β) s / α))`. -/
theorem abs_adamKernel_le {α β s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    |adamKernel α β s| ≤ (2 * s / α) * Real.exp (-((1 - β) * s / α)) := by
  have hexp_mono : Real.exp (-s / α) ≤ Real.exp (-((1 - β) * s / α)) := by
    rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_right (by nlinarith) hα.le))
  rcases lt_trichotomy β (1 / 2) with hlt | rfl | hgt
  · have hρ : 0 < underdampedRho β := Real.sqrt_pos.mpr (by linarith)
    set x := underdampedRho β * s / α; have hx : 0 ≤ x := div_nonneg (mul_nonneg hρ.le hs) hα.le
    have hsin : |Real.sin x| ≤ x := by
      have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
        Real.continuous_sin.continuousOn (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt)
        (fun u _ ↦ by simpa using Real.abs_cos_le_one u) x (right_mem_Icc.mpr hx)
      rw [Real.sin_zero, sub_zero, Real.norm_eq_abs] at hmvt; linarith
    rw [adamKernel_of_lt_half hlt, abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_two hρ),
      abs_of_pos (Real.exp_pos _)]
    calc (2 / underdampedRho β) * Real.exp (-s / α) * |Real.sin x|
        ≤ (2 / underdampedRho β) * Real.exp (-((1 - β) * s / α)) * x := by gcongr
      _ = (2 * s / α) * Real.exp (-((1 - β) * s / α)) := by
        simp only [x]; field_simp [hρ.ne', hα.ne']
  · rw [adamKernel_one_half, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hα.le),
      abs_of_pos (Real.exp_pos _)]; gcongr
  · have hκ : 0 < overdampedKappa β := Real.sqrt_pos.mpr (by linarith)
    set x := overdampedKappa β * s / α; have hx : 0 ≤ x := div_nonneg (mul_nonneg hκ.le hs) hα.le
    have hsinh_le : Real.sinh x ≤ x * Real.exp x := by
      have he : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
      rw [Real.sinh_eq]; nlinarith [Real.exp_pos x, Real.add_one_le_exp (-2 * x)]
    have hκ_le : overdampedKappa β ≤ β :=
      Real.sqrt_le_iff.mpr ⟨hβ, by nlinarith [sq_nonneg (β - 1)]⟩
    rw [adamKernel_of_gt_half hgt, abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_two hκ),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
    calc (2 / overdampedKappa β) * Real.exp (-s / α) * Real.sinh x
        ≤ (2 / overdampedKappa β) * Real.exp (-s / α) * (x * Real.exp x) := by gcongr
      _ = ((2 / overdampedKappa β) * x) * (Real.exp (-s / α) * Real.exp x) := by ring
      _ = (2 * s / α) * Real.exp (-((1 - overdampedKappa β) * s / α)) := by
        rw [← Real.exp_add]; congr 1
        · simp only [x]; field_simp [hκ.ne', hα.ne']
        · congr 1; simp only [x]; ring
      _ ≤ (2 * s / α) * Real.exp (-((1 - β) * s / α)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hs) hα.le)))
          (div_nonneg (by linarith) hα.le)

/-! ### 3. Proposition 1: Causal-Convolution IVPs, Bias Identity, Taylor Step, and Time Shift -/

private lemma smooth_derivs {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∀ t, HasDerivAt f (deriv f t) t) ∧
      (∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t) ∧ Continuous (deriv (deriv f)) := by
  have h3 : ContDiff ℝ 3 f := hf.of_le (by decide)
  have hd2 : ContDiff ℝ 2 (deriv f) := ((contDiff_succ_iff_deriv (n := 2)).mp h3).2.2
  exact ⟨fun t ↦ (h3.differentiable (by decide) t).hasDerivAt,
    fun t ↦ (hd2.differentiable (by decide) t).hasDerivAt,
    ((contDiff_succ_iff_deriv (n := 1)).mp hd2).2.2.continuous⟩
private lemma ftc_prim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hg : Continuous g) :
    (∀ t, HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t) ∧
      Continuous (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) := by
  have hd : ∀ t, HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  exact ⟨hd, Differentiable.continuous fun t ↦ (hd t).differentiableAt⟩

private lemma causalConv_ivp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α : ℝ} (hα : α ≠ 0) (β : ℝ) {r : ℝ → E} (hr : Continuous r) :
    let y : ℝ → E := fun t ↦ momentRate α β • ∫ τ in (0 : ℝ)..t, adamKernel α β (t - τ) • r τ
    ContDiff ℝ 2 y ∧ deriv y 0 = 0 ∧
      ∀ t, (α ^ 2 / 2) • deriv (deriv y) t + α • deriv y t + (1 - β) • y t = (1 - β) • r t := by
  intro y; obtain ⟨S⟩ := exists_adamKernel_sep hα β
  obtain ⟨hdφ₁, hd2φ₁, hc2φ₁⟩ := smooth_derivs (contDiff_adamKernel α β)
  obtain ⟨hdφ₂, hd2φ₂, hc2φ₂⟩ := smooth_derivs S.smooth_φ₂
  obtain ⟨hdI₁, hcontI₁⟩ := ftc_prim (g := fun τ ↦ S.ψ₁ τ • r τ) (S.cont_ψ₁.smul hr)
  obtain ⟨hdI₂, hcontI₂⟩ := ftc_prim (g := fun τ ↦ S.ψ₂ τ • r τ) (S.cont_ψ₂.smul hr)
  set I₁ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, S.ψ₁ τ • r τ
  set I₂ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, S.ψ₂ τ • r τ
  set J : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, adamKernel α β (t - τ) • r τ
  have hJ_eq : J = fun t ↦ adamKernel α β t • I₁ t - S.φ₂ t • I₂ t := by
    ext t; dsimp only [J]
    have hci₁ : IntervalIntegrable (fun τ ↦ adamKernel α β t • (S.ψ₁ τ • r τ)) volume 0 t :=
      (continuous_const.smul (S.cont_ψ₁.smul hr)).intervalIntegrable 0 t
    have hci₂ : IntervalIntegrable (fun τ ↦ S.φ₂ t • (S.ψ₂ τ • r τ)) volume 0 t :=
      (continuous_const.smul (S.cont_ψ₂.smul hr)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_congr fun τ _ ↦ by rw [S.sep t τ, sub_smul, mul_smul, mul_smul],
      intervalIntegral.integral_sub hci₁ hci₂,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  have hdJ : ∀ t, HasDerivAt J (deriv (adamKernel α β) t • I₁ t - deriv S.φ₂ t • I₂ t) t :=
    fun t ↦ by
      rw [hJ_eq]; refine (((hdφ₁ t).smul (hdI₁ t)).sub ((hdφ₂ t).smul (hdI₂ t))).congr_deriv ?_
      have hdiag : adamKernel α β t * S.ψ₁ t = S.φ₂ t * S.ψ₂ t :=
        sub_eq_zero.mp (by simpa using (S.sep t t).symm)
      rw [← mul_smul, ← mul_smul, hdiag]; abel
  have hderivJ : deriv J = fun t ↦ deriv (adamKernel α β) t • I₁ t - deriv S.φ₂ t • I₂ t :=
    funext fun t ↦ (hdJ t).deriv
  have hd2J : ∀ t, HasDerivAt (deriv J)
      (deriv (deriv (adamKernel α β)) t • I₁ t - deriv (deriv S.φ₂) t • I₂ t + (2 / α) • r t) t :=
    fun t ↦ by
      rw [hderivJ]; refine (((hd2φ₁ t).smul (hdI₁ t)).sub ((hd2φ₂ t).smul (hdI₂ t))).congr_deriv ?_
      rw [← mul_smul, ← mul_smul, show deriv (adamKernel α β) t * S.ψ₁ t =
        deriv S.φ₂ t * S.ψ₂ t + 2 / α by linarith [S.wronsk t], add_smul]; abel
  have hderiv2J : deriv (deriv J) = fun t ↦
      deriv (deriv (adamKernel α β)) t • I₁ t - deriv (deriv S.φ₂) t • I₂ t + (2 / α) • r t :=
    funext fun t ↦ (hd2J t).deriv
  have hcd1 : ContDiff ℝ 1 (deriv J) := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hd2J t).differentiableAt,
      by rw [hderiv2J]; exact ((hc2φ₁.smul hcontI₁).sub (hc2φ₂.smul hcontI₂)).add (hr.const_smul _)⟩
  have hcdJ : ContDiff ℝ 2 J :=
    (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t ↦ (hdJ t).differentiableAt, by simp, hcd1⟩
  have hy_eq : y = momentRate α β • J := rfl
  have hdy_fn : deriv y = momentRate α β • deriv J := by
    rw [hy_eq]; ext s
    simpa [Pi.smul_apply, (hdJ s).deriv] using ((hdJ s).const_smul (momentRate α β)).deriv
  refine ⟨hcdJ.const_smul (momentRate α β), ?_, fun t ↦ ?_⟩
  · rw [hdy_fn, Pi.smul_apply, hderivJ]; simp [I₁, I₂]
  · have hd2y : deriv (deriv y) t = momentRate α β • deriv (deriv J) t := by
      rw [hdy_fn]; simpa [(hd2J t).deriv] using ((hd2J t).const_smul (momentRate α β)).deriv
    have hodeJ : (α ^ 2 / 2) • deriv (deriv J) t + α • deriv J t + (1 - β) • J t = α • r t := by
      rw [hderiv2J, hderivJ, hJ_eq]; simp only [smul_add, smul_sub, smul_smul]
      rw [show α ^ 2 / 2 * deriv (deriv (adamKernel α β)) t =
            -(α * deriv (adamKernel α β) t + (1 - β) * adamKernel α β t) by linarith [S.ode₁ t],
        show α ^ 2 / 2 * deriv (deriv S.φ₂) t =
            -(α * deriv S.φ₂ t + (1 - β) * S.φ₂ t) by linarith [S.ode₂ t],
        show α ^ 2 / 2 * (2 / α) = α by field_simp [hα], neg_smul, neg_smul, add_smul, add_smul]
      abel
    rw [hd2y, hdy_fn, hy_eq, Pi.smul_apply, Pi.smul_apply]
    calc _ = momentRate α β • ((α ^ 2 / 2) • deriv (deriv J) t + α • deriv J t + (1 - β) • J t) :=
          by simp only [smul_add, smul_smul, mul_comm _ (momentRate α β)]
      _ = (1 - β) • r t := by rw [hodeJ, smul_smul, momentRate_def, div_mul_cancel₀ (1 - β) hα]

/-- Uniqueness on `[0, ∞)` for `(α^2 / 2) w'' + α w' + (1 - β) w = 0` with `w(0) = w'(0) = 0`,
`0 < α`, and `β < 1`. -/
theorem eq_of_secondOrder_ode_zero_init {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α β : ℝ} (hα : 0 < α) (hβ : β < 1) {w : ℝ → E}
    (hw1 : Differentiable ℝ w) (hw2 : Differentiable ℝ (deriv w)) (hw0 : w 0 = 0)
    (hdw0 : deriv w 0 = 0)
    (hode : ∀ t ≥ 0, (α ^ 2 / 2) • deriv (deriv w) t + α • deriv w t + (1 - β) • w t = 0)
    {t : ℝ} (ht : 0 ≤ t) : w t = 0 := by
  let En : ℝ → ℝ := fun s ↦ (α ^ 2 / 4) * ‖deriv w s‖ ^ 2 + ((1 - β) / 2) * ‖w s‖ ^ 2
  have hdEn : ∀ s, HasDerivAt En
      ⟪deriv w s, (α ^ 2 / 2) • deriv (deriv w) s + (1 - β) • w s⟫ s := fun s ↦ by
    refine (((hw2 s).hasDerivAt.norm_sq.const_mul (α ^ 2 / 4)).add
      ((hw1 s).hasDerivAt.norm_sq.const_mul ((1 - β) / 2))).congr_deriv ?_
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm (w s)]; ring
  have hdEn_le : ∀ s ∈ Ico 0 t, HasDerivWithinAt En (-α * ‖deriv w s‖ ^ 2) (Ici s) s := by
    intro s hs; refine (hdEn s).hasDerivWithinAt.congr_deriv ?_
    have hsub : (α ^ 2 / 2) • deriv (deriv w) s + (1 - β) • w s = -(α • deriv w s) := by
      calc _ = ((α ^ 2 / 2) • deriv (deriv w) s + α • deriv w s + (1 - β) • w s) -
          α • deriv w s := by abel
        _ = -(α • deriv w s) := by rw [hode s hs.1, zero_sub]
    rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hEn_nonpos : En t ≤ 0 := image_le_of_deriv_right_le_deriv_boundary
    (fun s _ ↦ (hdEn s).continuousAt.continuousWithinAt) hdEn_le (by simp [En, hw0, hdw0])
    continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Ici s) 0)
    (fun s _ ↦ by nlinarith [sq_nonneg ‖deriv w s‖]) (right_mem_Icc.mpr ht)
  dsimp only [En] at hEn_nonpos; have h1 : 0 ≤ (α ^ 2 / 4) * ‖deriv w t‖ ^ 2 := by positivity
  have hsq : ‖w t‖ ^ 2 ≤ 0 := by nlinarith [show 0 < (1 - β) / 2 by linarith]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private lemma eq_causalConv_of_ode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {α β : ℝ} (hα : 0 < α) (hβ : β < 1) {r u : ℝ → E} (hr : Continuous r)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u)) (hu0 : u 0 = 0)
    (hdu0 : deriv u 0 = 0) (hode : ∀ t ≥ 0, (α ^ 2 / 2) • deriv (deriv u) t + α • deriv u t +
      (1 - β) • u t = (1 - β) • r t) {t : ℝ} (ht : 0 ≤ t) :
    u t = momentRate α β • ∫ τ in (0 : ℝ)..t, adamKernel α β (t - τ) • r τ := by
  obtain ⟨hcd, hdy0, hode_y⟩ := causalConv_ivp hα.ne' β hr
  set y : ℝ → E := fun s ↦ momentRate α β • ∫ τ in (0 : ℝ)..s, adamKernel α β (s - τ) • r τ
  have hy1 : Differentiable ℝ y := hcd.differentiable (by decide)
  have hy2 : Differentiable ℝ (deriv y) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hcd).2.2.differentiable (by decide)
  have hd1 : deriv (u - y) = deriv u - deriv y := funext fun s ↦ deriv_sub (hu1 s) (hy1 s)
  refine sub_eq_zero.mp (eq_of_secondOrder_ode_zero_init hα hβ (hu1.sub hy1)
    (by rw [hd1]; exact hu2.sub hy2) (by simp [y, hu0]) (by rw [hd1]; simp [hdu0, hdy0])
    (fun s hs ↦ ?_) ht)
  rw [show deriv (deriv (u - y)) s = deriv (deriv u) s - deriv (deriv y) s by
      rw [hd1]; exact deriv_sub (hu2 s) (hy2 s), hd1]; simp only [Pi.sub_apply, smul_sub]
  calc _ = ((α ^ 2 / 2) • deriv (deriv u) s + α • deriv u s + (1 - β) • u s) -
        ((α ^ 2 / 2) • deriv (deriv y) s + α • deriv y s + (1 - β) • y s) := by abel
    _ = 0 := by rw [hode s hs, hode_y s, sub_self]

/-- `C^2` regularity of `adamMoment1` for continuous `t ↦ gradient f (θ t)` (`cfg.lr ≠ 0`). -/
theorem contDiff_adamMoment1 {d : ℕ} {cfg : AdamParams} (hlr : cfg.lr ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hg : Continuous (fun t ↦ gradient f (θ t))) :
    ContDiff ℝ 2 (adamMoment1 cfg f θ) := by
  rw [funext (adamMoment1_def cfg f θ)]
  exact (causalConv_ivp hlr cfg.beta1 hg).1
/-- Zero initial velocity `m'(0) = 0` of `adamMoment1`. -/
theorem deriv_adamMoment1_zero {d : ℕ} {cfg : AdamParams} (hlr : cfg.lr ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hg : Continuous (fun t ↦ gradient f (θ t))) :
    deriv (adamMoment1 cfg f θ) 0 = 0 := by
  rw [funext (adamMoment1_def cfg f θ)]
  exact (causalConv_ivp hlr cfg.beta1 hg).2.1
/-- `adamMoment1` solves `(α^2 / 2) m''(t) + α m'(t) + (1 - β₁) m(t) = (1 - β₁) ∇f(θ(t))`. -/
theorem adamMoment1_ode {d : ℕ} {cfg : AdamParams} (hlr : cfg.lr ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hg : Continuous (fun t ↦ gradient f (θ t))) (t : ℝ) :
    (cfg.lr ^ 2 / 2) • deriv (deriv (adamMoment1 cfg f θ)) t +
      cfg.lr • deriv (adamMoment1 cfg f θ) t + (1 - cfg.beta1) • adamMoment1 cfg f θ t =
        (1 - cfg.beta1) • gradient f (θ t) := by
  rw [funext (adamMoment1_def cfg f θ)]
  exact (causalConv_ivp hlr cfg.beta1 hg).2.2 t
/-- Unique initial-value-problem characterization of `adamMoment1` on `[0, ∞)`. -/
theorem eq_adamMoment1_of_ode {d : ℕ} {cfg : AdamParams} (hlr : 0 < cfg.lr)
    (hβ1 : cfg.beta1 < 1) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ m : ℝ → EuclideanSpace ℝ (Fin d)) (hg : Continuous (fun t ↦ gradient f (θ t)))
    (hm1 : Differentiable ℝ m) (hm2 : Differentiable ℝ (deriv m)) (hm0 : m 0 = 0)
    (hdm0 : deriv m 0 = 0) (hode : ∀ t ≥ 0, (cfg.lr ^ 2 / 2) • deriv (deriv m) t +
      cfg.lr • deriv m t + (1 - cfg.beta1) • m t = (1 - cfg.beta1) • gradient f (θ t))
    {t : ℝ} (ht : 0 ≤ t) : m t = adamMoment1 cfg f θ t := by
  rw [adamMoment1_def]
  exact eq_causalConv_of_ode hlr hβ1 hg hm1 hm2 hm0 hdm0 hode ht

/-- `C^2` regularity of `adamMoment2` for continuous `t ↦ ‖gradient f (θ t)‖ ^ 2` (`cfg.lr ≠ 0`). -/
theorem contDiff_adamMoment2 {d : ℕ} {cfg : AdamParams} (hlr : cfg.lr ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hr : Continuous (fun t ↦ ‖gradient f (θ t)‖ ^ 2)) :
    ContDiff ℝ 2 (adamMoment2 cfg f θ) := by
  rw [funext (adamMoment2_def cfg f θ)]
  exact (causalConv_ivp hlr cfg.beta2 hr).1
/-- Zero initial velocity `v'(0) = 0` of `adamMoment2`. -/
theorem deriv_adamMoment2_zero {d : ℕ} {cfg : AdamParams} (hlr : cfg.lr ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hr : Continuous (fun t ↦ ‖gradient f (θ t)‖ ^ 2)) :
    deriv (adamMoment2 cfg f θ) 0 = 0 := by
  rw [funext (adamMoment2_def cfg f θ)]
  exact (causalConv_ivp hlr cfg.beta2 hr).2.1
/-- `adamMoment2` solves `(α^2 / 2) v''(t) + α v'(t) + (1 - β₂) v(t) = (1 - β₂) ‖∇f(θ(t))‖^2`. -/
theorem adamMoment2_ode {d : ℕ} {cfg : AdamParams} (hlr : cfg.lr ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hr : Continuous (fun t ↦ ‖gradient f (θ t)‖ ^ 2)) (t : ℝ) :
    (cfg.lr ^ 2 / 2) * deriv (deriv (adamMoment2 cfg f θ)) t +
      cfg.lr * deriv (adamMoment2 cfg f θ) t + (1 - cfg.beta2) * adamMoment2 cfg f θ t =
        (1 - cfg.beta2) * ‖gradient f (θ t)‖ ^ 2 := by
  rw [funext (adamMoment2_def cfg f θ)]
  exact (causalConv_ivp hlr cfg.beta2 hr).2.2 t
/-- Unique initial-value-problem characterization of `adamMoment2` on `[0, ∞)`. -/
theorem eq_adamMoment2_of_ode {d : ℕ} {cfg : AdamParams} (hlr : 0 < cfg.lr)
    (hβ2 : cfg.beta2 < 1) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (v : ℝ → ℝ)
    (hr : Continuous (fun t ↦ ‖gradient f (θ t)‖ ^ 2)) (hv1 : Differentiable ℝ v)
    (hv2 : Differentiable ℝ (deriv v)) (hv0 : v 0 = 0) (hdv0 : deriv v 0 = 0)
    (hode : ∀ t ≥ 0, (cfg.lr ^ 2 / 2) * deriv (deriv v) t + cfg.lr * deriv v t +
      (1 - cfg.beta2) * v t = (1 - cfg.beta2) * ‖gradient f (θ t)‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) : v t = adamMoment2 cfg f θ t := by
  rw [adamMoment2_def]
  exact eq_causalConv_of_ode hlr hβ2 hr hv1 hv2 hv0 hdv0 hode ht
/-- Continuous bias-correction identity `(√v̂ + ε)⁻¹ • m̂ = η • T`. -/
theorem biasCorrected_ratio_eq_eta_smul_force {d : ℕ} {cfg : AdamParams}
    (hcfg : cfg.IsAdmissible) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) (hv : 0 ≤ adamMoment2 cfg f θ t) :
    let mHat := (1 - cfg.beta1 ^ (t / cfg.lr))⁻¹ • adamMoment1 cfg f θ t
    let vHat := adamMoment2 cfg f θ t / (1 - cfg.beta2 ^ (t / cfg.lr))
    (Real.sqrt vHat + cfg.eps)⁻¹ • mHat = adamEta cfg t • adamNormalizedForce cfg f θ t := by
  dsimp only; set s₂ := Real.sqrt (1 - cfg.beta2 ^ (t / cfg.lr))
  have hlt := Real.rpow_lt_one hcfg.beta2_nonneg hcfg.beta2_lt_one (div_pos ht hcfg.lr_pos)
  have hs₂ : s₂ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [Real.sqrt_div hv, adamEta_def, adamNormalizedForce_def, adamEps_def, smul_smul, smul_smul]
  congr 1; rw [show Real.sqrt (adamMoment2 cfg f θ t) / s₂ + cfg.eps =
      (Real.sqrt (adamMoment2 cfg f θ t) + cfg.eps * s₂) / s₂ by field_simp [hs₂], inv_div]; ring
/-- Quantitative second-order Taylor remainder `‖z(t + α) - (z(t) + α z'(t) + (α^2 / 2) z''(t))‖ ≤
(M / 6) α^3` for any `C^3` curve `z` with `‖z'''‖ ≤ M` on `[t, t + α]`. -/
theorem norm_taylor2_step_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℝ → E} (hz : ContDiff ℝ 3 z) {t α M : ℝ} (hα : 0 ≤ α)
    (hM : ∀ s ∈ Icc t (t + α), ‖deriv (deriv (deriv z)) s‖ ≤ M) :
    ‖z (t + α) - (z t + α • deriv z t + (α ^ 2 / 2) • deriv (deriv z) t)‖ ≤ (M / 6) * α ^ 3 := by
  have hz1 : Differentiable ℝ z := hz.differentiable (by decide)
  have hcd2 : ContDiff ℝ 2 (deriv z) := ((contDiff_succ_iff_deriv (n := 2)).mp hz).2.2
  have hz2 : Differentiable ℝ (deriv z) := hcd2.differentiable (by decide)
  have hz3 : Differentiable ℝ (deriv (deriv z)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hcd2).2.2.differentiable (by decide)
  have hsh : ∀ {g : ℝ → E}, Differentiable ℝ g → ∀ u, HasDerivAt (fun s ↦ g (t + s))
      (deriv g (t + u)) u := fun hg u ↦
    ((hg (t + u)).hasDerivAt.scomp u ((hasDerivAt_id' u).const_add t)).congr_deriv (one_smul ℝ _)
  have hmvt : ∀ {R R' : ℝ → E} {B B' : ℝ → ℝ}, (∀ u, HasDerivAt R (R' u) u) → R 0 = 0 → B 0 = 0 →
      (∀ u, HasDerivAt B (B' u) u) → (∀ u ∈ Icc 0 α, ‖R' u‖ ≤ B' u) → ∀ u ∈ Icc 0 α, ‖R u‖ ≤ B u :=
    fun hdR hR0 hB0 hdB hb ↦ image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun u _ ↦ (hdR u).continuousAt.continuousWithinAt) (fun u _ ↦ (hdR u).hasDerivWithinAt)
      (by simp [hR0, hB0]) hdB fun u hu ↦ hb u ⟨hu.1, hu.2.le⟩
  let R₂ : ℝ → E := fun u ↦ deriv (deriv z) (t + u) - deriv (deriv z) t
  have hbR₂ := hmvt (R := R₂) (fun u ↦ (hsh hz3 u).sub_const _) (by simp [R₂]) (by simp)
    (fun u ↦ ((hasDerivAt_id' u).const_mul M).congr_deriv (by ring))
    (fun u hu ↦ hM (t + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  let R₁ : ℝ → E := fun u ↦ deriv z (t + u) - deriv z t - u • deriv (deriv z) t
  have hbR₁ := hmvt (R := R₁) (B := fun u ↦ (M / 2) * u ^ 2)
    (fun u ↦ (((hsh hz2 u).sub_const _).sub ((hasDerivAt_id' u).smul_const _)).congr_deriv
      (by simp [R₂])) (by simp [R₁]) (by simp)
    (fun u ↦ (((hasDerivAt_id' u).pow 2).const_mul (M / 2)).congr_deriv (by ring)) hbR₂
  let R₀ : ℝ → E := fun u ↦ z (t + u) - (z t + u • deriv z t + (u ^ 2 / 2) • deriv (deriv z) t)
  have hdR₀ : ∀ u, HasDerivAt R₀ (R₁ u) u := fun u ↦ by
    have hq : HasDerivAt (fun s ↦ s ^ 2 / 2) u u :=
      (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv (by ring)
    refine ((hsh hz1 u).sub (((hasDerivAt_const u (z t)).add
      ((hasDerivAt_id' u).smul_const _)).add (hq.smul_const _))).congr_deriv ?_
    simp only [R₁, zero_add, one_smul]; abel
  exact hmvt (B := fun u ↦ (M / 6) * u ^ 3) hdR₀ (by simp [R₀]) (by simp)
    (fun u ↦ (((hasDerivAt_id' u).pow 3).const_mul (M / 6)).congr_deriv (by ring))
    hbR₁ α (right_mem_Icc.mpr hα)
/-- Equivalence between `SolvesInertialAdamOn` on `I` and `SolvesShiftedInertialAdamOn` on
`(· + α) '' I` (`s = t + α`). -/
theorem solvesInertialAdamOn_iff_solvesShiftedInertialAdamOn {d : ℕ} (cfg : AdamParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) :
    SolvesInertialAdamOn cfg f θ I ↔ SolvesShiftedInertialAdamOn cfg f θ ((· + cfg.lr) '' I) := by
  constructor
  · rintro h _ ⟨t, ht, rfl⟩; simpa [add_sub_cancel_right] using h t ht
  · intro h t ht; simpa [add_sub_cancel_right] using h (t + cfg.lr) (mem_image_of_mem _ ht)
/-- Canonical half-line shifted-time equivalence between `t ∈ [0, ∞)` and `s ∈ [α, ∞)`. -/
theorem solvesInertialAdamOn_Ici_iff_shifted {d : ℕ} (cfg : AdamParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)) :
    SolvesInertialAdamOn cfg f θ (Ici 0) ↔ SolvesShiftedInertialAdamOn cfg f θ (Ici cfg.lr) := by
  rw [solvesInertialAdamOn_iff_solvesShiftedInertialAdamOn]
  suffices (· + cfg.lr) '' Ici (0 : ℝ) = Ici cfg.lr by rw [this]
  ext s; simp only [mem_image, mem_Ici]
  exact ⟨fun ⟨t, ht, hts⟩ ↦ by linarith, fun hs ↦ ⟨s - cfg.lr, by linarith, sub_add_cancel _ _⟩⟩

/-! ### 4. Lemma 1: Underdamped and Overdamped Positivity of `adamMoment2` -/

/-- Strict positivity `0 < ρ_β` in the underdamped regime `β < 1 / 2`. -/
theorem underdampedRho_pos {β : ℝ} (hβ : β < 1 / 2) : 0 < underdampedRho β :=
  Real.sqrt_pos.mpr (by linarith)
/-- Membership `ρ_β ∈ (0, 1]` when `0 ≤ β < 1 / 2`. -/
theorem underdampedRho_mem_Ioc {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) :
    underdampedRho β ∈ Ioc 0 1 := ⟨underdampedRho_pos hβ1, Real.sqrt_le_one.mpr (by linarith)⟩
/-- Half-period anti-periodicity `K_β(s + π α / ρ_β) = -q_β K_β(s)`. -/
theorem adamKernel_add_halfPeriod {α β : ℝ} (hα : 0 < α) (hβ : β < 1 / 2) (s : ℝ) :
    adamKernel α β (s + Real.pi * α / underdampedRho β) =
      -underdampedDecayFactor β * adamKernel α β s := by
  have hρ : underdampedRho β ≠ 0 := (underdampedRho_pos hβ).ne'
  rw [adamKernel_of_lt_half hβ, adamKernel_of_lt_half hβ, underdampedDecayFactor_def,
    show -(s + Real.pi * α / underdampedRho β) / α = -s / α + (-Real.pi / underdampedRho β) by
      field_simp [hα.ne', hρ]; ring, Real.exp_add,
    show underdampedRho β * (s + Real.pi * α / underdampedRho β) / α =
      underdampedRho β * s / α + Real.pi by field_simp [hα.ne', hρ], Real.sin_add_pi]; ring
/-- Pointwise shift identity `K_-(s + π α / ρ_β) = q_β K_+(s)`. -/
theorem adamKernelNeg_add_halfPeriod {α β : ℝ} (hα : 0 < α) (hβ : β < 1 / 2) (s : ℝ) :
    adamKernelNeg α β (s + Real.pi * α / underdampedRho β) =
      underdampedDecayFactor β * adamKernelPos α β s := by
  have hq : 0 ≤ underdampedDecayFactor β := Real.exp_nonneg _
  rw [adamKernelNeg_def, adamKernelPos_def, adamKernel_add_halfPeriod hα hβ, neg_mul, neg_neg,
    ← mul_zero (underdampedDecayFactor β), ← mul_max_of_nonneg _ _ hq, mul_zero]
/-- Pointwise shift identity `K_+(s + π α / ρ_β) = q_β K_-(s)`. -/
theorem adamKernelPos_add_halfPeriod {α β : ℝ} (hα : 0 < α) (hβ : β < 1 / 2) (s : ℝ) :
    adamKernelPos α β (s + Real.pi * α / underdampedRho β) =
      underdampedDecayFactor β * adamKernelNeg α β s := by
  have hq : 0 ≤ underdampedDecayFactor β := Real.exp_nonneg _
  rw [adamKernelPos_def, adamKernelNeg_def, adamKernel_add_halfPeriod hα hβ, neg_mul, ← mul_neg,
    ← mul_zero (underdampedDecayFactor β), ← mul_max_of_nonneg _ _ hq, mul_zero]

/-- Truncated lobe inequality `A_-(t) ≤ q_β A_+(t)` for `0 < α`, `β < 1 / 2`, and `0 ≤ t`. -/
theorem adamKernelNegInt_le_decay_mul_posInt {α β t : ℝ} (hα : 0 < α) (hβ : β < 1 / 2)
    (ht : 0 ≤ t) :
    adamKernelNegInt α β t ≤ underdampedDecayFactor β * adamKernelPosInt α β t := by
  have hρ : 0 < underdampedRho β := underdampedRho_pos hβ
  set δ := Real.pi * α / underdampedRho β; have hδ : 0 < δ := div_pos (mul_pos Real.pi_pos hα) hρ
  have hcontK : Continuous (adamKernel α β) := (contDiff_adamKernel α β).continuous
  have hcontPos : Continuous (adamKernelPos α β) := by
    rw [funext (adamKernelPos_def α β)]; exact hcontK.max continuous_const
  have hcontNeg : Continuous (adamKernelNeg α β) := by
    rw [funext (adamKernelNeg_def α β)]; exact hcontK.neg.max continuous_const
  have hneg_zero_on : ∀ u ∈ Icc 0 δ, adamKernelNeg α β u = 0 := by
    rintro u ⟨hu0, huδ⟩
    have hargπ : underdampedRho β * u / α ≤ Real.pi :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huδ hρ.le) hα.le).trans_eq
        (by simp only [δ]; field_simp [hα.ne', hρ.ne'])
    have hK0 : 0 ≤ adamKernel α β u := by
      rw [adamKernel_of_lt_half hβ]
      exact mul_nonneg (mul_nonneg (div_nonneg zero_le_two hρ.le) (Real.exp_nonneg _))
        (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (mul_nonneg hρ.le hu0) hα.le) hargπ)
    rw [adamKernelNeg_def, max_eq_right (neg_nonpos.mpr hK0)]
  rcases le_or_gt t δ with htδ | hδt
  · have hAneg : adamKernelNegInt α β t = 0 := by
      rw [adamKernelNegInt_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦
        by rw [uIcc_of_le ht] at hu; exact hneg_zero_on u ⟨hu.1, hu.2.trans htδ⟩,
        intervalIntegral.integral_zero]
    rw [hAneg, adamKernelPosInt_def]; exact mul_nonneg (Real.exp_nonneg _)
      (intervalIntegral.integral_nonneg ht fun s _ ↦ adamKernelPos_nonneg α β s)
  · rw [adamKernelNegInt_def, adamKernelPosInt_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcontNeg.intervalIntegrable (μ := volume) 0 δ)
        (hcontNeg.intervalIntegrable (μ := volume) δ t),
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ by
        rw [uIcc_of_le hδ.le] at hu; exact hneg_zero_on u hu),
      intervalIntegral.integral_zero, zero_add]
    have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := t - δ)
      (adamKernelNeg α β) δ
    simp only [zero_add, sub_add_cancel] at hcomp
    rw [← hcomp, intervalIntegral.integral_congr fun s _ ↦ adamKernelNeg_add_halfPeriod hα hβ s,
      intervalIntegral.integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hpos_split := (intervalIntegral.integral_add_adjacent_intervals
      (hcontPos.intervalIntegrable (μ := volume) 0 (t - δ))
      (hcontPos.intervalIntegrable (μ := volume) (t - δ) t)).symm
    have htail : 0 ≤ ∫ s in (t - δ)..t, adamKernelPos α β s :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith)
        fun s _ ↦ adamKernelPos_nonneg α β s
    linarith

/-- In the underdamped regime `β₂ < 1 / 2`, if
`inf_{0 ≤ s ≤ t} ‖∇f(θ(t - s))‖^2 ≥ q_{β₂} sup_{0 ≤ s ≤ t} ‖∇f(θ(t - s))‖^2`, then
`0 ≤ adamMoment2 cfg f θ t`. -/
theorem adamMoment2_nonneg_of_lt_half {d : ℕ} {cfg : AdamParams} (hlr : 0 < cfg.lr)
    (hβ2 : cfg.beta2 < 1 / 2) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn (fun τ ↦ ‖gradient f (θ τ)‖ ^ 2) (Icc 0 t))
    (hratio : underdampedDecayFactor cfg.beta2 *
        sSup ((fun s ↦ ‖gradient f (θ (t - s))‖ ^ 2) '' Icc 0 t) ≤
      sInf ((fun s ↦ ‖gradient f (θ (t - s))‖ ^ 2) '' Icc 0 t)) :
    0 ≤ adamMoment2 cfg f θ t := by
  set g : ℝ → ℝ := fun s ↦ ‖gradient f (θ (t - s))‖ ^ 2; set S : Set ℝ := g '' Icc 0 t
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hcont.comp (continuous_const.sub continuous_id').continuousOn
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hS_comp : IsCompact S := isCompact_Icc.image_of_continuousOn hg_cont
  have hcontK : Continuous (adamKernel cfg.lr cfg.beta2) :=
    (contDiff_adamKernel cfg.lr cfg.beta2).continuous
  have hcontKPos : Continuous (adamKernelPos cfg.lr cfg.beta2) := by
    rw [funext (adamKernelPos_def cfg.lr cfg.beta2)]; exact hcontK.max continuous_const
  have hcontKNeg : Continuous (adamKernelNeg cfg.lr cfg.beta2) := by
    rw [funext (adamKernelNeg_def cfg.lr cfg.beta2)]; exact hcontK.neg.max continuous_const
  have hcontPos : ContinuousOn (fun s ↦ adamKernelPos cfg.lr cfg.beta2 s * g s) (uIcc 0 t) := by
    rw [uIcc_of_le ht]; exact hcontKPos.continuousOn.mul hg_cont
  have hcontNeg : ContinuousOn (fun s ↦ adamKernelNeg cfg.lr cfg.beta2 s * g s) (uIcc 0 t) := by
    rw [uIcc_of_le ht]; exact hcontKNeg.continuousOn.mul hg_cont
  have hlow : sInf S * adamKernelPosInt cfg.lr cfg.beta2 t ≤
      ∫ s in (0 : ℝ)..t, adamKernelPos cfg.lr cfg.beta2 s * g s := by
    rw [adamKernelPosInt_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht
      ((hcontKPos.const_mul _).intervalIntegrable 0 t)
      hcontPos.intervalIntegrable fun s hs ↦ ?_
    rw [mul_comm (sInf S)]; exact mul_le_mul_of_nonneg_left
      (csInf_le hS_comp.bddBelow ⟨s, hs, rfl⟩) (adamKernelPos_nonneg _ _ s)
  have hhigh : (∫ s in (0 : ℝ)..t, adamKernelNeg cfg.lr cfg.beta2 s * g s) ≤
      sSup S * adamKernelNegInt cfg.lr cfg.beta2 t := by
    rw [adamKernelNegInt_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht hcontNeg.intervalIntegrable
      ((hcontKNeg.const_mul _).intervalIntegrable 0 t) fun s hs ↦ ?_
    rw [mul_comm (sSup S)]; exact mul_le_mul_of_nonneg_left
      (le_csSup hS_comp.bddAbove ⟨s, hs, rfl⟩) (adamKernelNeg_nonneg _ _ s)
  have hsSup_nonneg : 0 ≤ sSup S := (sq_nonneg ‖gradient f (θ (t - 0))‖).trans
    (le_csSup hS_comp.bddAbove ⟨0, left_mem_Icc.mpr ht, rfl⟩)
  have hApos_nonneg : 0 ≤ adamKernelPosInt cfg.lr cfg.beta2 t := by
    rw [adamKernelPosInt_def]
    exact intervalIntegral.integral_nonneg ht fun s _ ↦ adamKernelPos_nonneg _ _ s
  have hdiff_int : (∫ s in (0 : ℝ)..t, adamKernel cfg.lr cfg.beta2 s * g s) =
      (∫ s in (0 : ℝ)..t, adamKernelPos cfg.lr cfg.beta2 s * g s) -
        ∫ s in (0 : ℝ)..t, adamKernelNeg cfg.lr cfg.beta2 s * g s := by
    rw [← intervalIntegral.integral_sub hcontPos.intervalIntegrable hcontNeg.intervalIntegrable]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← sub_mul, adamKernelPos_sub_adamKernelNeg]
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, adamKernel cfg.lr cfg.beta2 s * g s := by
    rw [hdiff_int]
    linarith [mul_le_mul_of_nonneg_left (adamKernelNegInt_le_decay_mul_posInt hlr hβ2 ht)
      hsSup_nonneg, mul_le_mul_of_nonneg_right hratio hApos_nonneg]
  have hpull : (∫ τ in (0 : ℝ)..t, secondOrderKernel cfg.lr cfg.beta2 τ * g τ) =
      momentRate cfg.lr cfg.beta2 * ∫ τ in (0 : ℝ)..t, adamKernel cfg.lr cfg.beta2 τ * g τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [secondOrderKernel_def, mul_assoc]
  rw [adamMoment2_eq_sub_conv, hpull]
  exact mul_nonneg (momentRate_pos hlr (by linarith)).le hint_nonneg

/-- Pointwise nonnegativity `0 ≤ K_β(s)` for `0 < α`, `1 / 2 ≤ β`, and `0 ≤ s`. -/
theorem adamKernel_nonneg_of_half_le {α β s : ℝ} (hα : 0 < α) (hβ : 1 / 2 ≤ β) (hs : 0 ≤ s) :
    0 ≤ adamKernel α β s :=
  Optimization.adamKernel_nonneg_of_half_le hα hβ hs
/-- Vanishing of `A_-(t) = 0` when `0 < α`, `1 / 2 ≤ β`, and `0 ≤ t`. -/
theorem adamKernelNegInt_eq_zero_of_half_le {α β t : ℝ} (hα : 0 < α) (hβ : 1 / 2 ≤ β)
    (ht : 0 ≤ t) : adamKernelNegInt α β t = 0 := by
  rw [adamKernelNegInt_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ by
    rw [uIcc_of_le ht] at hs; have hK := adamKernel_nonneg_of_half_le hα hβ hs.1
    rw [adamKernelNeg_def, max_eq_right (neg_nonpos.mpr hK)]), intervalIntegral.integral_zero]
/-- Unconditional nonnegativity `0 ≤ adamMoment2 cfg f θ t` for `1 / 2 ≤ cfg.beta2 ≤ 1`,
`0 < cfg.lr`, and `0 ≤ t`. -/
theorem adamMoment2_nonneg_of_half_le {d : ℕ} {cfg : AdamParams} (hlr : 0 < cfg.lr)
    (hβ0 : 1 / 2 ≤ cfg.beta2) (hβ1 : cfg.beta2 ≤ 1) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ adamMoment2 cfg f θ t := by
  rw [adamMoment2_def]; refine mul_nonneg (div_nonneg (sub_nonneg.mpr hβ1) hlr.le) ?_
  exact intervalIntegral.integral_nonneg ht fun τ hτ ↦
    mul_nonneg (adamKernel_nonneg_of_half_le hlr hβ0 (sub_nonneg.mpr hτ.2)) (sq_nonneg _)

end Papers.arxiv_2602_09101

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, "Minimal speed of unbounded
   traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the
   dynamics at infinity", arXiv:2605.07198v1, https://arxiv.org/abs/2605.07198v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_07198/README.md.
-/

public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reaction Term, Traveling-Wave PDE Reduction, Planar ODE, and Desingularization

Formalizes Sections 1, 3 (prelude), 3.1 (linearization and diagonalization at $E_0$), and the
quadrant vector-field sign conditions of Subsection 3.5 of Yu Ichida's preprint *"Minimal speed of
unbounded traveling wave solutions for a 1D reaction-diffusion equation and their relationship with
the dynamics at infinity"* (`arXiv:2605.07198v1`) under standard Lean axioms.

## Main declarations

* `reaction`, `deriv_reaction_zero`, `IsProfileSolution`, `IsTravelingWavePDE`,
  `isTravelingWavePDE_comp_iff`, `isProfileSolution_iff_isDampedSecondOrderSolution`: reaction
  nonlinearity, PDE reduction, and canonical second-order ODE bridge.
* `planarField`, `planarSol`, `no_finite_blowup_isProfileSolution`: planar first-order system,
  global flow, and absence of finite-time blowup.
* `desingField`, `desingField_fst_neg_of_psi_neg`, `desingField_third_quadrant_signs`,
  `exists_desingTime_reparam`, `desingJacobianZero`, `diagTransform`, `diagInv`,
  `diagDesingField`, `sourceDiagDesingField`, `sourceDiagDesingErratum_witness`: desingularized
  vector field, third-quadrant flow signs, linearization, and diagonalization around $E_0$.

## Source correspondence

Corresponds to `arXiv-ichidayu.tex`, Section 1
(`\label{eq:UBTW-int1}`–`\label{eq:UBTW-int4}`), Section 3 prelude and
Subsection 3.1 (`\label{eq:UBTW-dyn1}`–`\label{eq:UBTW-dyn4}`), and the quadrant sign relations
for $\Phi_1, \Phi_2$ in Subsection 3.5.

## Formalization Notes

* Equation `\label{eq:UBTW-dyn4}` (`arXiv:2605.07198v1`, lines 393–394): the printed equation
  contains `--c^{-1}\tilde{\phi}^3` in `\tilde{\phi}_{\tilde{s}}` and swaps `-cs` and `-2cs`
  between `\tilde{\phi}\tilde{\psi}^2` and `\tilde{\psi}^3` in `\tilde{\psi}_{\tilde{s}}`.
  The true conjugated field is `diagDesingField`, witnessed by `sourceDiagDesingErratum_witness`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Matrix NNReal

namespace Papers.arxiv_2605_07198

/-! ### 1. Reaction Term and Traveling-Wave PDE Reduction -/

section Reaction

/-- The asymptotically linear reaction nonlinearity `f(u) = u ^ 3 / (1 + s * u ^ 2)`. -/
noncomputable def reaction (s u : ℝ) : ℝ := u ^ 3 / (1 + s * u ^ 2)

theorem reaction_def (s u : ℝ) : reaction s u = u ^ 3 / (1 + s * u ^ 2) := (rfl)

@[simp, grind =] theorem reaction_apply (s u : ℝ) :
    reaction s u = u ^ 3 / (1 + s * u ^ 2) := (rfl)

private lemma one_add_mul_sq_pos {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : 0 < 1 + s * u ^ 2 := by positivity

/-- Vanishing `reaction s 0 = 0` at the origin. -/
theorem reaction_zero (s : ℝ) : reaction s 0 = 0 := by simp

/-- Odd symmetry `reaction s (-u) = -reaction s u`. -/
theorem reaction_neg (s u : ℝ) : reaction s (-u) = -reaction s u := by simp only [reaction]; ring

/-- Strict positivity `0 < reaction s u` for `0 ≤ s` and `0 < u`. -/
theorem reaction_pos {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) : 0 < reaction s u :=
  div_pos (pow_pos hu 3) (one_add_mul_sq_pos hs u)

/-- Strict negativity `reaction s u < 0` for `0 ≤ s` and `u < 0`. -/
theorem reaction_neg_of_neg {s u : ℝ} (hs : 0 ≤ s) (hu : u < 0) : reaction s u < 0 := by
  rw [← neg_neg u, reaction_neg]; exact neg_lt_zero.mpr (reaction_pos hs (neg_pos.mpr hu))

/-- Cubic upper bound `|reaction s u| ≤ |u| ^ 3` near the origin for `0 ≤ s`. -/
theorem abs_reaction_le_cube {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : |reaction s u| ≤ |u| ^ 3 := by
  rw [reaction_apply, abs_div, abs_pow, abs_of_pos (one_add_mul_sq_pos hs u)]
  exact div_le_self (pow_nonneg (abs_nonneg u) 3) (by nlinarith [sq_nonneg u])

/-- Global linear growth bound `|reaction s u| ≤ |u| / s` for `0 < s`. -/
theorem abs_reaction_le_div {s : ℝ} (hs : 0 < s) (u : ℝ) : |reaction s u| ≤ |u| / s := by
  rw [reaction_apply, abs_div, abs_pow, abs_of_pos (one_add_mul_sq_pos hs.le u),
    div_le_div_iff₀ (one_add_mul_sq_pos hs.le u) hs, pow_three, ← sq, sq_abs]
  nlinarith [abs_nonneg u]

/-- Smoothness `ContDiff ℝ n (reaction s)` of arbitrary order `n` for `0 ≤ s`. -/
theorem contDiff_reaction {s : ℝ} (hs : 0 ≤ s) (n : WithTop ℕ∞) :
    ContDiff ℝ n (reaction s) :=
  (contDiff_id.pow 3).div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
    (fun u ↦ (one_add_mul_sq_pos hs u).ne')

/-- Explicit derivative formula `f'(u) = u² (3 + s u²) / (1 + s u²)²` for `0 ≤ s`. -/
theorem hasDerivAt_reaction {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    HasDerivAt (reaction s) (u ^ 2 * (3 + s * u ^ 2) / (1 + s * u ^ 2) ^ 2) u := by
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + s * x ^ 2) (2 * s * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul s).const_add (1 : ℝ) using 1; ring
  exact ((hasDerivAt_pow 3 u).div h2 (one_add_mul_sq_pos hs u).ne').congr_deriv (by ring)

/-- Degenerate zero derivative `f'(0) = 0` of `reaction s` at the origin. -/
@[simp, grind =] theorem deriv_reaction_zero (s : ℝ) : deriv (reaction s) 0 = 0 := by
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + s * x ^ 2) 0 0 := by
    convert ((hasDerivAt_pow 2 (0 : ℝ)).const_mul s).const_add (1 : ℝ) using 1; ring
  exact (((hasDerivAt_pow 3 (0 : ℝ)).div h2 (by norm_num)).congr_deriv (by norm_num)).deriv

/-- Nonnegativity `0 ≤ deriv (reaction s) u` for `0 ≤ s`. -/
theorem deriv_reaction_nonneg {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : 0 ≤ deriv (reaction s) u := by
  rw [(hasDerivAt_reaction hs u).deriv]; positivity

/-- Global derivative upper bound `deriv (reaction s) u ≤ 9 / (8 * s)` for `0 < s`. -/
theorem deriv_reaction_le {s : ℝ} (hs : 0 < s) (u : ℝ) :
    deriv (reaction s) u ≤ 9 / (8 * s) := by
  rw [(hasDerivAt_reaction hs.le u).deriv,
    div_le_div_iff₀ (sq_pos_of_pos (one_add_mul_sq_pos hs.le u)) (by positivity)]
  nlinarith [sq_nonneg (s * u ^ 2 - 3)]

/-- Global Lipschitz continuity of `reaction s` with constant `9 / (8 * s)` for `0 < s`. -/
theorem lipschitzWith_reaction {s : ℝ} (hs : 0 < s) :
    LipschitzWith (Real.toNNReal (9 / (8 * s))) (reaction s) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_reaction hs.le u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (deriv_reaction_nonneg hs.le u),
    Real.coe_toNNReal _ (by positivity)]
  exact deriv_reaction_le hs u

/-- Exact linear-asymptotic remainder `u / s - reaction s u = u / (s * (1 + s * u ^ 2))`. -/
theorem reaction_sub_div {s : ℝ} (hs : 0 < s) (u : ℝ) :
    u / s - reaction s u = u / (s * (1 + s * u ^ 2)) := by
  have hden : 1 + s * u ^ 2 ≠ 0 := (one_add_mul_sq_pos hs.le u).ne'
  rw [reaction_apply]; field_simp [hs.ne', hden]; ring

/-- Positive-infinity linear asymptotics `reaction s u / u → 1 / s` as `u → +∞`. -/
theorem tendsto_reaction_div_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun u : ℝ ↦ reaction s u / u) atTop (𝓝 (1 / s)) := by
  have hev : (fun u : ℝ ↦ reaction s u / u) =ᶠ[atTop]
      fun u : ℝ ↦ 1 / s - 1 / (s * (1 + s * u ^ 2)) := by
    filter_upwards [eventually_ne_atTop 0] with u hu
    have h1 := congrArg (· / u) (reaction_sub_div hs u)
    field_simp [hu, hs.ne', (one_add_mul_sq_pos hs.le u).ne'] at h1 ⊢; linarith
  have hden : Tendsto (fun u : ℝ ↦ s * (1 + s * u ^ 2)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop 1
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hs)).const_mul_atTop hs
  have hlim : Tendsto (fun u : ℝ ↦ 1 / s - 1 / (s * (1 + s * u ^ 2))) atTop (𝓝 (1 / s - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  rw [sub_zero] at hlim
  exact (hlim.congr fun u ↦ by ring).congr' hev.symm

/-- Negative-infinity linear asymptotics `reaction s u / u → 1 / s` as `u → -∞`. -/
theorem tendsto_reaction_div_atBot {s : ℝ} (hs : 0 < s) :
    Tendsto (fun u : ℝ ↦ reaction s u / u) atBot (𝓝 (1 / s)) := by
  rw [show (fun u : ℝ ↦ reaction s u / u) = fun u : ℝ ↦ reaction s (-u) / (-u) from
    funext fun u ↦ by rw [reaction_neg, neg_div_neg_eq]]
  exact (tendsto_reaction_div_atTop hs).comp tendsto_neg_atBot_atTop

end Reaction

section ProfileAndPDE

/-- Traveling-wave profile ODE `-c * φ' = φ'' + reaction s φ` on `ℝ` for a `C²` profile `φ`. -/
def IsProfileSolution (s c : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ ∀ ξ : ℝ, -c * deriv φ ξ = deriv (deriv φ) ξ + reaction s (φ ξ)

theorem isProfileSolution_def (s c : ℝ) (φ : ℝ → ℝ) : IsProfileSolution s c φ =
    (ContDiff ℝ 2 φ ∧ ∀ ξ : ℝ, -c * deriv φ ξ = deriv (deriv φ) ξ + reaction s (φ ξ)) := (rfl)

@[simp, grind =] theorem isProfileSolution_iff {s c : ℝ} {φ : ℝ → ℝ} : IsProfileSolution s c φ ↔
    ContDiff ℝ 2 φ ∧ ∀ ξ : ℝ, -c * deriv φ ξ = deriv (deriv φ) ξ + reaction s (φ ξ) := Iff.rfl

/-- `C²` regularity of a profile solution `φ`. -/
theorem IsProfileSolution.contDiff {s c : ℝ} {φ : ℝ → ℝ} (h : IsProfileSolution s c φ) :
    ContDiff ℝ 2 φ := h.1

/-- Pointwise profile ODE identity `-c * φ'(ξ) = φ''(ξ) + reaction s (φ ξ)`. -/
theorem IsProfileSolution.eq {s c : ℝ} {φ : ℝ → ℝ} (h : IsProfileSolution s c φ) (ξ : ℝ) :
    -c * deriv φ ξ = deriv (deriv φ) ξ + reaction s (φ ξ) := h.2 ξ

/-- First derivative `HasDerivAt φ (deriv φ ξ) ξ` of a profile solution. -/
theorem IsProfileSolution.hasDerivAt {s c : ℝ} {φ : ℝ → ℝ} (h : IsProfileSolution s c φ)
    (ξ : ℝ) : HasDerivAt φ (deriv φ ξ) ξ :=
  (h.1.differentiable (by norm_num) ξ).hasDerivAt

/-- Second derivative `HasDerivAt (deriv φ) (-c * deriv φ ξ - reaction s (φ ξ)) ξ`. -/
theorem IsProfileSolution.hasDerivAt_deriv {s c : ℝ} {φ : ℝ → ℝ}
    (h : IsProfileSolution s c φ) (ξ : ℝ) :
    HasDerivAt (deriv φ) (-c * deriv φ ξ - reaction s (φ ξ)) ξ :=
  (h.1.differentiable_deriv_two ξ).hasDerivAt.congr_deriv (by linarith [h.2 ξ])

/-- First-order `HasDerivAt` characterization of `IsProfileSolution s c φ` for `0 ≤ s`. -/
theorem isProfileSolution_iff_hasDerivAt {s c : ℝ} (hs : 0 ≤ s) {φ : ℝ → ℝ} :
    IsProfileSolution s c φ ↔ ∀ ξ : ℝ, HasDerivAt φ (deriv φ ξ) ξ ∧
      HasDerivAt (deriv φ) (-c * deriv φ ξ - reaction s (φ ξ)) ξ := by
  refine ⟨fun h ξ ↦ ⟨h.hasDerivAt ξ, h.hasDerivAt_deriv ξ⟩, fun h ↦ ?_⟩
  have hdiffφ : Differentiable ℝ φ := fun ξ ↦ (h ξ).1.differentiableAt
  have hdiffd : Differentiable ℝ (deriv φ) := fun ξ ↦ (h ξ).2.differentiableAt
  have hdeq : ∀ ξ, deriv (deriv φ) ξ = -c * deriv φ ξ - reaction s (φ ξ) := fun ξ ↦ (h ξ).2.deriv
  refine ⟨contDiff_succ_iff_deriv.mpr ⟨hdiffφ, by norm_num, contDiff_one_iff_deriv.mpr ⟨hdiffd,
    by rw [show deriv (deriv φ) = fun ξ ↦ -c * deriv φ ξ - reaction s (φ ξ) from funext hdeq]
       exact (continuous_const.mul hdiffd.continuous).sub
         ((contDiff_reaction hs 0).continuous.comp hdiffφ.continuous)⟩⟩,
    fun ξ ↦ by linarith [hdeq ξ]⟩

/-- Equivalence between `IsProfileSolution s c φ` and the canonical
`ODE.IsDampedSecondOrderSolution (reaction s) c φ`. -/
theorem isProfileSolution_iff_isDampedSecondOrderSolution {s c : ℝ} (hs : 0 ≤ s)
    {φ : ℝ → ℝ} :
    IsProfileSolution s c φ ↔ ODE.IsDampedSecondOrderSolution (reaction s) c φ :=
  (isProfileSolution_iff_hasDerivAt hs).trans ODE.isDampedSecondOrderSolution_iff.symm

/-- The identically zero profile `φ ≡ 0` satisfies `IsProfileSolution s c`. -/
theorem isProfileSolution_zero (s c : ℝ) : IsProfileSolution s c (fun _ ↦ 0) :=
  ⟨contDiff_const, fun _ ↦ by simp⟩

/-- Odd negation symmetry: if `φ` is a profile solution, then `-φ` is a profile solution. -/
theorem IsProfileSolution.neg {s c : ℝ} {φ : ℝ → ℝ} (h : IsProfileSolution s c φ) :
    IsProfileSolution s c (fun ξ ↦ -φ ξ) := by
  refine ⟨h.1.neg, fun ξ ↦ ?_⟩
  have hd1 : ∀ x, deriv (fun y ↦ -φ y) x = -deriv φ x := fun x ↦ (h.hasDerivAt x).neg.deriv
  have hd2 : deriv (deriv (fun y ↦ -φ y)) ξ = -deriv (deriv φ) ξ := by
    rw [show deriv (fun y ↦ -φ y) = fun y ↦ -deriv φ y from funext hd1]
    exact (h.hasDerivAt_deriv ξ).neg.deriv.trans (by rw [(h.hasDerivAt_deriv ξ).deriv])
  rw [hd1 ξ, hd2, reaction_neg]; linarith [h.2 ξ]

/-- Spatial shift invariance: if `φ` is a profile solution, then `ξ ↦ φ (ξ + τ)` is as well. -/
theorem IsProfileSolution.translate {s c : ℝ} {φ : ℝ → ℝ}
    (h : IsProfileSolution s c φ) (τ : ℝ) : IsProfileSolution s c (fun ξ ↦ φ (ξ + τ)) := by
  refine ⟨h.1.comp (contDiff_id.add contDiff_const), fun ξ ↦ ?_⟩
  have hd1 : ∀ x, deriv (fun y ↦ φ (y + τ)) x = deriv φ (x + τ) := fun x ↦ by
    simpa [Function.comp_def] using
      ((h.hasDerivAt (x + τ)).scomp x ((hasDerivAt_id x).add_const τ)).deriv
  have hd2 : deriv (deriv (fun y ↦ φ (y + τ))) ξ = deriv (deriv φ) (ξ + τ) := by
    rw [show deriv (fun y ↦ φ (y + τ)) = fun y ↦ deriv φ (y + τ) from funext hd1]
    simpa [Function.comp_def] using (((h.hasDerivAt_deriv (ξ + τ)).congr_deriv
      (h.hasDerivAt_deriv (ξ + τ)).deriv.symm).scomp ξ ((hasDerivAt_id ξ).add_const τ)).deriv
  rw [hd1 ξ, hd2]; exact h.2 (ξ + τ)

/-- Full-space 1D reaction-diffusion PDE `u_t = u_{xx} + reaction s u`. -/
def IsTravelingWavePDE (s : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (u t)) ∧
    ∀ t x : ℝ, HasDerivAt (fun τ ↦ u τ x) (deriv (deriv (u t)) x + reaction s (u t x)) t

theorem isTravelingWavePDE_def (s : ℝ) (u : ℝ → ℝ → ℝ) : IsTravelingWavePDE s u =
    ((∀ t : ℝ, ContDiff ℝ 2 (u t)) ∧
      ∀ t x : ℝ, HasDerivAt (fun τ ↦ u τ x) (deriv (deriv (u t)) x + reaction s (u t x)) t) := (rfl)

@[simp, grind =] theorem isTravelingWavePDE_iff {s : ℝ} {u : ℝ → ℝ → ℝ} : IsTravelingWavePDE s u ↔
    (∀ t : ℝ, ContDiff ℝ 2 (u t)) ∧ ∀ t x : ℝ,
      HasDerivAt (fun τ ↦ u τ x) (deriv (deriv (u t)) x + reaction s (u t x)) t := Iff.rfl

/-- Traveling-wave reduction: for `C²` profile `φ`, `u(t, x) = φ(x - c * t)` solves the
reaction-diffusion PDE `u_t = u_{xx} + reaction s u` iff `φ` solves `IsProfileSolution s c φ`. -/
theorem isTravelingWavePDE_comp_iff {s c : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    IsTravelingWavePDE s (fun t x ↦ φ (x - c * t)) ↔ IsProfileSolution s c φ := by
  have hdφ : ∀ ξ : ℝ, HasDerivAt φ (deriv φ ξ) ξ :=
    fun ξ ↦ (hφ.differentiable (by norm_num) ξ).hasDerivAt
  have hx1 : ∀ t x : ℝ, deriv (fun y ↦ φ (y - c * t)) x = deriv φ (x - c * t) := fun t x ↦ by
    simpa [Function.comp_def] using
      ((hdφ (x - c * t)).scomp x ((hasDerivAt_id x).sub_const (c * t))).deriv
  have hx2 : ∀ t x : ℝ, deriv (deriv (fun y ↦ φ (y - c * t))) x =
      deriv (deriv φ) (x - c * t) := fun t x ↦ by
    rw [show deriv (fun y ↦ φ (y - c * t)) = fun y ↦ deriv φ (y - c * t) from funext (hx1 t)]
    simpa [Function.comp_def] using ((hφ.differentiable_deriv_two (x - c * t)).hasDerivAt.scomp x
      ((hasDerivAt_id x).sub_const (c * t))).deriv
  have ht : ∀ t x : ℝ, HasDerivAt (fun τ ↦ φ (x - c * τ)) (-c * deriv φ (x - c * t)) t :=
    fun t x ↦ ((hdφ (x - c * t)).scomp t
      (((hasDerivAt_id' t).const_mul c).const_sub x)).congr_deriv (by simp [smul_eq_mul])
  refine ⟨fun ⟨_, hpde⟩ ↦ ⟨hφ, fun ξ ↦ ?_⟩,
    fun hprof ↦ ⟨fun _ ↦ hφ.comp (contDiff_id.sub contDiff_const), fun t x ↦ ?_⟩⟩
  · have h1 := (hpde 0 ξ).unique (ht 0 ξ); have h2 := hx2 0 ξ
    simp only [mul_zero, sub_zero] at h1 h2; linarith
  · rw [hx2 t x, ← hprof.2 (x - c * t)]; exact ht t x

end ProfileAndPDE

/-! ### 2. Planar Traveling-Wave ODE, Global Flow, and No Finite-Time Blowup -/

section PlanarODE

/-- Planar vector field `(ψ, -c * ψ - reaction s φ)` associated to the traveling-wave ODE. -/
noncomputable def planarField (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -c * p.2 - reaction s p.1)

theorem planarField_def (c s : ℝ) (p : ℝ × ℝ) :
    planarField c s p = (p.2, -c * p.2 - reaction s p.1) := (rfl)

@[grind =] theorem planarField_apply (c s : ℝ) (p : ℝ × ℝ) :
    planarField c s p = (p.2, -c * p.2 - reaction s p.1) := (rfl)

@[simp, grind =] theorem planarField_fst (c s : ℝ) (p : ℝ × ℝ) :
    (planarField c s p).1 = p.2 := (rfl)

@[simp, grind =] theorem planarField_snd (c s : ℝ) (p : ℝ × ℝ) :
    (planarField c s p).2 = -c * p.2 - reaction s p.1 := (rfl)

/-- Equilibrium of `planarField c s` at the origin `(0, 0)`. -/
theorem planarField_zero (c s : ℝ) : planarField c s (0, 0) = (0, 0) := by ext <;> simp

/-- Odd symmetry `planarField c s (-p) = -planarField c s p`. -/
theorem planarField_neg (c s : ℝ) (p : ℝ × ℝ) :
    planarField c s (-p) = -planarField c s p := by
  ext <;> [simp; (simp; ring)]

/-- Smoothness `ContDiff ℝ n (planarField c s)` of arbitrary order `n` for `0 ≤ s`. -/
theorem contDiff_planarField (c : ℝ) {s : ℝ} (hs : 0 ≤ s) (n : WithTop ℕ∞) :
    ContDiff ℝ n (planarField c s) :=
  contDiff_snd.prodMk ((contDiff_const.mul contDiff_snd).sub
    ((contDiff_reaction hs n).comp contDiff_fst))

/-- Global Lipschitz bound on `planarField c s` with constant `max |c| 0 + 1 + 9 / (8 * s)`. -/
theorem lipschitzWith_planarField (c : ℝ) {s : ℝ} (hs : 0 < s) :
    LipschitzWith (Real.toNNReal (max |c| 0 + 1 + 9 / (8 * s))) (planarField c s) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq]
  have hp1 : |p.1 - q.1| ≤ dist p q := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hp2 : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have hreac : |reaction s p.1 - reaction s q.1| ≤ (9 / (8 * s)) * dist p q := by
    have hr := (lipschitzWith_reaction hs).dist_le_mul p.1 q.1
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
  refine max_le ((by simpa [Real.dist_eq] using hp2 : dist p.2 q.2 ≤ dist p q).trans
    (le_mul_of_one_le_left dist_nonneg
      (by linarith [le_max_right |c| 0, show 0 ≤ 9 / (8 * s) by positivity]))) ?_
  rw [planarField_snd, planarField_snd, Real.dist_eq, show (-c * p.2 - reaction s p.1) -
    (-c * q.2 - reaction s q.1) = -(c * (p.2 - q.2)) - (reaction s p.1 - reaction s q.1) by ring]
  calc _ ≤ |-(c * (p.2 - q.2))| + |reaction s p.1 - reaction s q.1| := abs_sub _ _
    _ ≤ (|c| + 9 / (8 * s)) * dist p q := by
        rw [abs_neg, abs_mul]; linarith [mul_le_mul_of_nonneg_left hp2 (abs_nonneg c)]
    _ ≤ _ := by gcongr; linarith [le_max_left |c| 0]

/-- Existence of a global Lipschitz constant for `planarField c s` when `0 < s`. -/
theorem exists_lipschitzWith_planarField (c : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ≥0, LipschitzWith K (planarField c s) := ⟨_, lipschitzWith_planarField c hs⟩

/-- Global solution of the planar traveling-wave system `φ' = ψ`, `ψ' = -c * ψ - reaction s φ`. -/
noncomputable def planarSol (c s : ℝ) (hs : 0 < s) (p₀ : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  ODE.globalSolution (planarField c s) (lipschitzWith_planarField c hs) p₀

theorem planarSol_def (c s : ℝ) (hs : 0 < s) (p₀ : ℝ × ℝ) :
    planarSol c s hs p₀ =
      ODE.globalSolution (planarField c s) (lipschitzWith_planarField c hs) p₀ := (rfl)

/-- `planarSol c s hs p₀` solves `γ' = planarField c s γ` at every `ξ ∈ ℝ`. -/
theorem hasDerivAt_planarSol (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) (ξ : ℝ) :
    HasDerivAt (planarSol c s hs p₀) (planarField c s (planarSol c s hs p₀ ξ)) ξ :=
  ODE.hasDerivAt_globalSolution (planarField c s) (lipschitzWith_planarField c hs) p₀ ξ

/-- First-component derivative `(planarSol c s hs p₀)'_1(ξ) = (planarSol c s hs p₀ ξ).2`. -/
theorem hasDerivAt_planarSol_fst (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) (ξ : ℝ) :
    HasDerivAt (fun t ↦ (planarSol c s hs p₀ t).1) (planarSol c s hs p₀ ξ).2 ξ :=
  (hasDerivAt_planarSol c hs p₀ ξ).fst

/-- Second-component derivative of `planarSol c s hs p₀`. -/
theorem hasDerivAt_planarSol_snd (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) (ξ : ℝ) :
    HasDerivAt (fun t ↦ (planarSol c s hs p₀ t).2)
      (-c * (planarSol c s hs p₀ ξ).2 - reaction s (planarSol c s hs p₀ ξ).1) ξ :=
  (hasDerivAt_planarSol c hs p₀ ξ).snd

/-- Initial value `planarSol c s hs p₀ 0 = p₀`. -/
@[simp] theorem planarSol_zero (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) :
    planarSol c s hs p₀ 0 = p₀ := ODE.globalSolution_zero _ _ p₀

/-- Continuity of the trajectory `ξ ↦ planarSol c s hs p₀ ξ`. -/
@[fun_prop] theorem continuous_planarSol_apply (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) :
    Continuous (planarSol c s hs p₀) := ODE.continuous_globalSolution_apply _ _ p₀

/-- Joint continuity of `(ξ, p₀) ↦ planarSol c s hs p₀ ξ`. -/
theorem continuous_planarSol (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : ℝ × (ℝ × ℝ) ↦ planarSol c s hs p.2 p.1 := ODE.continuous_globalSolution _ _

/-- Global uniqueness of trajectories of `planarField c s`. -/
theorem eq_planarSol (c : ℝ) {s : ℝ} (hs : 0 < s) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ ξ : ℝ, HasDerivAt γ (planarField c s (γ ξ)) ξ) : γ = planarSol c s hs (γ 0) :=
  ODE.eq_globalSolution (planarField c s) (lipschitzWith_planarField c hs) hγ

/-- Autonomous flow group law for `planarSol c s hs` under time addition `ξ₁ + ξ₂`. -/
theorem planarSol_add (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) (ξ₁ ξ₂ : ℝ) :
    planarSol c s hs p₀ (ξ₁ + ξ₂) = planarSol c s hs (planarSol c s hs p₀ ξ₁) ξ₂ :=
  ODE.globalSolution_add _ _ p₀ ξ₁ ξ₂

/-- Odd equivariance `planarSol c s hs (-p₀) ξ = -planarSol c s hs p₀ ξ`. -/
theorem planarSol_neg_init (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) (ξ : ℝ) :
    planarSol c s hs (-p₀) ξ = -planarSol c s hs p₀ ξ := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun u ↦ -planarSol c s hs p₀ u)
      (planarField c s (-planarSol c s hs p₀ t)) t := fun t ↦ by
    change HasDerivAt (-planarSol c s hs p₀) _ t
    simpa [planarField_neg] using (hasDerivAt_planarSol c hs p₀ t).neg
  simpa [planarSol_zero] using (congrFun (eq_planarSol c hs hγ) ξ).symm

/-- Stationary zero orbit `planarSol c s hs (0, 0) ξ = (0, 0)`. -/
@[simp] theorem planarSol_zero_init (c : ℝ) {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    planarSol c s hs (0, 0) ξ = (0, 0) := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) (planarField c s (0, 0)) t :=
    fun t ↦ by rw [planarField_zero]; exact hasDerivAt_const t (0, 0)
  exact (congrFun (eq_planarSol c hs hγ) ξ).symm

/-- The first coordinate of `planarSol c s hs p₀` is a `C²` solution `IsProfileSolution s c`. -/
theorem isProfileSolution_fst_planarSol (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) :
    IsProfileSolution s c (fun ξ ↦ (planarSol c s hs p₀ ξ).1) := by
  refine (isProfileSolution_iff_hasDerivAt hs.le).mpr fun ξ ↦ ?_
  have hd1 := hasDerivAt_planarSol_fst c hs p₀ ξ
  have hdeq : deriv (fun u ↦ (planarSol c s hs p₀ u).1) = fun t ↦ (planarSol c s hs p₀ t).2 :=
    funext fun t ↦ (hasDerivAt_planarSol_fst c hs p₀ t).deriv
  refine ⟨by simpa [hd1.deriv] using hd1, ?_⟩; rw [hdeq]; exact hasDerivAt_planarSol_snd c hs p₀ ξ

/-- Every `IsProfileSolution s c φ` coincides with `planarSol c s hs (φ 0, deriv φ 0)`. -/
theorem eq_planarSol_of_isProfileSolution {c s : ℝ} (hs : 0 < s) {φ : ℝ → ℝ}
    (hφ : IsProfileSolution s c φ) (ξ : ℝ) :
    (φ ξ, deriv φ ξ) = planarSol c s hs (φ 0, deriv φ 0) ξ :=
  congrFun (eq_planarSol c hs fun t ↦ (hφ.hasDerivAt t).prodMk (hφ.hasDerivAt_deriv t)) ξ

/-- Cauchy uniqueness at `(0, 0)`: if `φ ξ₀ = 0` and `deriv φ ξ₀ = 0`, then `φ ≡ 0`. -/
theorem isProfileSolution_eq_zero_of_pair_zero {c s : ℝ} (hs : 0 < s) {φ : ℝ → ℝ}
    (hφ : IsProfileSolution s c φ) {ξ₀ : ℝ} (h0 : φ ξ₀ = 0) (hd0 : deriv φ ξ₀ = 0) (ξ : ℝ) :
    φ ξ = 0 := by
  have hd0' : deriv (fun t ↦ φ (t + ξ₀)) 0 = 0 := by
    have hd := (show (0 : ℝ) + ξ₀ = ξ₀ by ring ▸ hφ.hasDerivAt ξ₀).scomp 0
      ((hasDerivAt_id (0 : ℝ)).add_const ξ₀)
    simpa [Function.comp_def, hd0] using hd.deriv
  have heq := congrArg Prod.fst (eq_planarSol_of_isProfileSolution hs (hφ.translate ξ₀) (ξ - ξ₀))
  dsimp only at heq; rw [zero_add, h0, hd0', planarSol_zero_init] at heq
  simpa [sub_add_cancel] using heq

/-- Any global `C²` profile solution is bounded on compact intervals and exhibits no finite-time
blowup. -/
theorem no_finite_blowup_isProfileSolution {s c : ℝ} {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ) :
    (∀ a b : ℝ, ∃ M : ℝ, ∀ ξ ∈ Icc a b, |φ ξ| ≤ M) ∧
      ∀ ξ_star : ℝ, ¬ Tendsto (fun ξ ↦ |φ ξ|) (𝓝 ξ_star) atTop := by
  have hcont : Continuous fun ξ ↦ |φ ξ| := hφ.contDiff.continuous.abs
  refine ⟨fun a b ↦ ?_, fun ξ_star hlim ↦ ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image hcont).bddAbove; exact ⟨M, fun ξ hξ ↦ hM ⟨ξ, hξ, rfl⟩⟩
  · obtain ⟨ξ, hlt, hgt⟩ :=
      (((hcont.continuousAt.tendsto).eventually (Iio_mem_nhds (lt_add_one |φ ξ_star|))).and
        (hlim.eventually (Ioi_mem_atTop (|φ ξ_star| + 1)))).exists
    linarith

end PlanarODE

/-! ### 3. Desingularized System and Diagonalization at the Origin -/

section Desingularization

/-- Desingularized planar vector field `(ψ + s φ² ψ, -c ψ - c s φ² ψ - φ³)`. -/
noncomputable def desingField (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 + s * p.1 ^ 2 * p.2, -c * p.2 - c * s * p.1 ^ 2 * p.2 - p.1 ^ 3)

theorem desingField_def (c s : ℝ) (p : ℝ × ℝ) : desingField c s p =
    (p.2 + s * p.1 ^ 2 * p.2, -c * p.2 - c * s * p.1 ^ 2 * p.2 - p.1 ^ 3) := (rfl)

@[grind =] theorem desingField_apply (c s : ℝ) (p : ℝ × ℝ) : desingField c s p =
    (p.2 + s * p.1 ^ 2 * p.2, -c * p.2 - c * s * p.1 ^ 2 * p.2 - p.1 ^ 3) := (rfl)

@[simp, grind =] theorem desingField_fst (c s : ℝ) (p : ℝ × ℝ) :
    (desingField c s p).1 = p.2 + s * p.1 ^ 2 * p.2 := (rfl)

@[simp, grind =] theorem desingField_snd (c s : ℝ) (p : ℝ × ℝ) :
    (desingField c s p).2 = -c * p.2 - c * s * p.1 ^ 2 * p.2 - p.1 ^ 3 := (rfl)

/-- Equilibrium `desingField c s (0, 0) = (0, 0)` at the origin `E₀`. -/
theorem desingField_zero (c s : ℝ) : desingField c s (0, 0) = (0, 0) := by ext <;> simp

/-- Odd symmetry `desingField c s (-p) = -desingField c s p`. -/
theorem desingField_neg (c s : ℝ) (p : ℝ × ℝ) : desingField c s (-p) = -desingField c s p := by
  ext <;> simp <;> ring

/-- On the lower half-plane `ψ < 0` (including the negative `ψ`-axis `Φ₁ = {φ = 0, ψ < 0}`),
the first component `φ_{s̃}` of `desingField c s` is strictly negative for `s ≥ 0`. -/
theorem desingField_fst_neg_of_psi_neg (c : ℝ) {s : ℝ} (hs : 0 ≤ s) {p : ℝ × ℝ} (hψ : p.2 < 0) :
    (desingField c s p).1 < 0 := by
  rw [desingField_fst, show p.2 + s * p.1 ^ 2 * p.2 = (1 + s * p.1 ^ 2) * p.2 by ring]
  exact mul_neg_of_pos_of_neg (one_add_mul_sq_pos hs p.1) hψ

/-- In the open third quadrant `Φ₂ = {φ < 0, ψ < 0}`, `desingField c s` satisfies `φ_{s̃} < 0`
and `ψ_{s̃} > 0` whenever `c ≥ 0` and `s ≥ 0`. -/
theorem desingField_third_quadrant_signs {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) {p : ℝ × ℝ}
    (hφ : p.1 < 0) (hψ : p.2 < 0) :
    (desingField c s p).1 < 0 ∧ 0 < (desingField c s p).2 := by
  refine ⟨desingField_fst_neg_of_psi_neg c hs hψ, ?_⟩
  rw [desingField_snd,
    show -c * p.2 - c * s * p.1 ^ 2 * p.2 - p.1 ^ 3 =
      c * (1 + s * p.1 ^ 2) * (-p.2) + (-p.1) ^ 3 by ring]
  have h1 : 0 ≤ c * (1 + s * p.1 ^ 2) * (-p.2) :=
    mul_nonneg (mul_nonneg hc (one_add_mul_sq_pos hs p.1).le) (neg_nonneg.mpr hψ.le)
  have h2 : 0 < (-p.1) ^ 3 := pow_pos (neg_pos.mpr hφ) 3
  linarith

/-- Positive scalar rescaling `desingField c s p = (1 + s * p.1 ^ 2) • planarField c s p`. -/
theorem desingField_eq_smul_planarField {c s : ℝ} (hs : 0 ≤ s) (p : ℝ × ℝ) :
    desingField c s p = (1 + s * p.1 ^ 2) • planarField c s p := by
  have hden : 1 + s * p.1 ^ 2 ≠ 0 := (one_add_mul_sq_pos hs p.1).ne'
  ext <;> simp only [desingField_fst, desingField_snd, Prod.smul_fst, Prod.smul_snd,
    planarField_fst, planarField_snd, reaction_apply, smul_eq_mul] <;>
    [ring; (field_simp [hden]; ring)]

/-- Time-reparametrization chain rule carrying an orbit of `planarField` to `desingField`. -/
theorem planarSol_reparam_hasDerivAt_desingField {c s : ℝ} (hs : 0 ≤ s)
    {γ : ℝ → ℝ × ℝ} {ξ : ℝ → ℝ} {t : ℝ} (hγ : HasDerivAt γ (planarField c s (γ (ξ t))) (ξ t))
    (hξ : HasDerivAt ξ (1 + s * (γ (ξ t)).1 ^ 2) t) :
    HasDerivAt (fun τ ↦ γ (ξ τ)) (desingField c s (γ (ξ t))) t := by
  simpa only [Function.comp_def, desingField_eq_smul_planarField hs] using hγ.scomp t hξ

/-- Global time-rescaling reparametrization `ds̃ / dξ = (1 + s φ²)⁻¹` turning `planarSol` into an
integral curve of `desingField`. -/
theorem exists_desingTime_reparam (c : ℝ) {s : ℝ} (hs : 0 < s) (p₀ : ℝ × ℝ) :
    ∃ (τ : ℝ → ℝ) (ξ : ℝ → ℝ), StrictMono τ ∧ τ 0 = 0 ∧ ξ 0 = 0 ∧ (∀ x : ℝ, ξ (τ x) = x) ∧
      (∀ t ∈ Set.range τ, τ (ξ t) = t) ∧ (∀ t ∈ Set.range τ,
        HasDerivAt (fun u ↦ planarSol c s hs p₀ (ξ u))
          (desingField c s (planarSol c s hs p₀ (ξ t))) t) := by
  let γ := planarSol c s hs p₀; let f : ℝ → ℝ := fun x ↦ (1 + s * (γ x).1 ^ 2)⁻¹
  have hf_cont : Continuous f := (continuous_const.add (continuous_const.mul
    ((continuous_planarSol_apply c hs p₀).fst.pow 2))).inv₀
      fun x ↦ (one_add_mul_sq_pos hs.le (γ x).1).ne'
  let τ : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, f r
  have hτ_deriv : ∀ x : ℝ, HasDerivAt τ (f x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hf_pos : ∀ x : ℝ, 0 < f x := fun x ↦ inv_pos.mpr (one_add_mul_sq_pos hs.le (γ x).1)
  have hτ_strict : StrictMono τ := strictMono_of_deriv_pos fun x ↦ (hτ_deriv x).deriv ▸ hf_pos x
  let ξ : ℝ → ℝ := Function.invFun τ
  have hξ_left : ∀ x : ℝ, ξ (τ x) = x := Function.leftInverse_invFun hτ_strict.injective
  have hξ_right : ∀ t ∈ Set.range τ, τ (ξ t) = t := fun _ ht ↦ Function.invFun_eq ht
  have hτ_cont : Continuous τ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0
  have hrange_open : IsOpen (Set.range τ) := isOpen_iff_mem_nhds.mpr <| by
    rintro t ⟨x, rfl⟩
    refine mem_nhds_iff.mpr ⟨Ioo (τ (x - 1)) (τ (x + 1)), fun u hu ↦ ?_, isOpen_Ioo,
      ⟨hτ_strict (by linarith), hτ_strict (by linarith)⟩⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (show x - 1 ≤ x + 1 by linarith)
      hτ_cont.continuousOn ⟨hu.1.le, hu.2.le⟩
    exact Set.mem_range.mpr ⟨y, hy⟩
  have hξ_cont : ContinuousOn ξ (Set.range τ) := by
    rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]; rintro ⟨t, x, rfl⟩ ε hε
    refine ⟨min (τ x - τ (x - ε / 2)) (τ (x + ε / 2) - τ x), lt_min
      (sub_pos.mpr (hτ_strict (by linarith))) (sub_pos.mpr (hτ_strict (by linarith))),
      fun ⟨u, y, hy⟩ hu ↦ ?_⟩
    subst hy; rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hu; dsimp only at hu
    have hy1 := hτ_strict.lt_iff_lt.mp (show τ (x - ε / 2) < τ y by
      linarith [min_le_left (τ x - τ (x - ε / 2)) (τ (x + ε / 2) - τ x)])
    have hy2 := hτ_strict.lt_iff_lt.mp (show τ y < τ (x + ε / 2) by
      linarith [min_le_right (τ x - τ (x - ε / 2)) (τ (x + ε / 2) - τ x)])
    change dist (ξ (τ y)) (ξ (τ x)) < ε; rw [hξ_left y, hξ_left x, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hξ_deriv : ∀ t ∈ Set.range τ, HasDerivAt ξ (1 + s * (γ (ξ t)).1 ^ 2) t := fun t ht ↦
    ((hτ_deriv (ξ t)).of_local_left_inverse (hξ_cont.continuousAt (hrange_open.mem_nhds ht))
      (hf_pos (ξ t)).ne' (eventually_of_mem (hrange_open.mem_nhds ht) hξ_right)).congr_deriv
      (by dsimp only [f]; rw [inv_inv])
  exact ⟨τ, ξ, hτ_strict, by simp [τ], by simpa [τ] using hξ_left 0, hξ_left, hξ_right,
    fun t ht ↦ planarSol_reparam_hasDerivAt_desingField hs.le
      (hasDerivAt_planarSol c hs p₀ (ξ t)) (hξ_deriv t ht)⟩

/-- Jacobian matrix `J₀ = ![![0, 1], ![0, -c]]` of `desingField` at `E₀ = (0, 0)`. -/
def desingJacobianZero (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, -c]]

theorem desingJacobianZero_def (c : ℝ) : desingJacobianZero c = ![![0, 1], ![0, -c]] := (rfl)

@[simp, grind =] theorem desingJacobianZero_apply (c : ℝ) (i j : Fin 2) :
    desingJacobianZero c i j = ![![0, 1], ![0, -c]] i j := (rfl)

/-- Fréchet derivative linear map `(φ, ψ) ↦ (ψ, -c * ψ)` of `desingField` at `E₀ = (0, 0)`. -/
def desingJacobianZeroCLM (c : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-c) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem desingJacobianZeroCLM_def (c : ℝ) : desingJacobianZeroCLM c =
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-c) • ContinuousLinearMap.snd ℝ ℝ ℝ) := (rfl)

@[simp, grind =] theorem desingJacobianZeroCLM_apply (c : ℝ) (p : ℝ × ℝ) :
    desingJacobianZeroCLM c p = (p.2, -c * p.2) := (rfl)

/-- Fréchet differentiability of `desingField c s` at `(0, 0)` with derivative
`desingJacobianZeroCLM c`. -/
theorem hasFDerivAt_desingField_zero (c s : ℝ) :
    HasFDerivAt (desingField c s) (desingJacobianZeroCLM c) (0, 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun p : ℝ × ℝ ↦ desingField c s ((0, 0) + p) - desingField c s (0, 0) -
      desingJacobianZeroCLM c p) =O[𝓝 (0 : ℝ × ℝ)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (|s| + |c * s| + 1) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) zero_lt_one] with p hp
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    have hp1 : |p.1| ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hp2 : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have hp1_sq : |p.1| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp1 2
    have hmul : ∀ a : ℝ, |a * p.1 ^ 2 * p.2| ≤ |a| * ‖p‖ ^ 2 := fun a ↦ by
      rw [abs_mul, abs_mul, abs_pow]; exact (mul_le_mul (mul_le_mul_of_nonneg_left hp1_sq
        (abs_nonneg _)) (hp2.trans hp) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hb : |p.1 ^ 3| ≤ ‖p‖ ^ 2 := by
      rw [abs_pow, pow_succ]
      exact (mul_le_mul hp1_sq (hp1.trans hp) (abs_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
    rw [show ((0 : ℝ), (0 : ℝ)) + p = p from by ext <;> simp, desingField_zero,
      show desingField c s p - ((0 : ℝ), (0 : ℝ)) = desingField c s p from by ext <;> simp,
      Real.norm_of_nonneg (sq_nonneg ‖p‖), Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [Prod.fst_sub, desingField_fst, desingJacobianZeroCLM_apply, Real.norm_eq_abs,
        add_sub_cancel_left]
      exact (hmul s).trans (by nlinarith [sq_nonneg ‖p‖, abs_nonneg (c * s)])
    · simp only [Prod.snd_sub, desingField_snd, desingJacobianZeroCLM_apply, Real.norm_eq_abs,
        show -c * p.2 - c * s * p.1 ^ 2 * p.2 - p.1 ^ 3 - -c * p.2 =
          (-c * s) * p.1 ^ 2 * p.2 - p.1 ^ 3 by ring]
      exact ((abs_sub _ _).trans (add_le_add (hmul (-c * s) |>.trans_eq (by
        rw [show -c * s = -(c * s) by ring, abs_neg])) hb)).trans
        (by nlinarith [sq_nonneg ‖p‖, abs_nonneg s])
  refine hO.trans_isLittleO (Asymptotics.isLittleO_iff.mpr fun r hr ↦ ?_)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) hr] with p hp
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  simpa [Real.norm_of_nonneg (sq_nonneg ‖p‖), sq] using
    mul_le_mul_of_nonneg_right hp (norm_nonneg p)

/-- Center eigenvector `![1, 0]` of `desingJacobianZero c` with eigenvalue `0`. -/
theorem desingJacobianZero_mulVec_v1 (c : ℝ) : (desingJacobianZero c).mulVec ![1, 0] = 0 := by
  ext i; fin_cases i <;> simp [desingJacobianZero, Matrix.mulVec, dotProduct]

/-- Stable eigenvector `![1, -c]` of `desingJacobianZero c` with eigenvalue `-c`. -/
theorem desingJacobianZero_mulVec_v2 (c : ℝ) :
    (desingJacobianZero c).mulVec ![1, -c] = (-c) • ![1, -c] := by
  ext i; fin_cases i <;> simp [desingJacobianZero, Matrix.mulVec, dotProduct]

/-- Diagonalizing change of coordinates `(φ̃, ψ̃) = P⁻¹ (φ, ψ) = (φ + ψ / c, -ψ / c)`. -/
noncomputable def diagTransform (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2 / c, -p.2 / c)

theorem diagTransform_def (c : ℝ) (p : ℝ × ℝ) :
    diagTransform c p = (p.1 + p.2 / c, -p.2 / c) := (rfl)

@[simp, grind =] theorem diagTransform_fst (c : ℝ) (p : ℝ × ℝ) :
    (diagTransform c p).1 = p.1 + p.2 / c := (rfl)

@[simp, grind =] theorem diagTransform_snd (c : ℝ) (p : ℝ × ℝ) :
    (diagTransform c p).2 = -p.2 / c := (rfl)

/-- Inverse diagonalizing change of coordinates `P (φ̃, ψ̃) = (φ̃ + ψ̃, -c * ψ̃)`. -/
def diagInv (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + q.2, -c * q.2)

theorem diagInv_def (c : ℝ) (q : ℝ × ℝ) : diagInv c q = (q.1 + q.2, -c * q.2) := (rfl)

@[simp, grind =] theorem diagInv_fst (c : ℝ) (q : ℝ × ℝ) : (diagInv c q).1 = q.1 + q.2 := (rfl)

@[simp, grind =] theorem diagInv_snd (c : ℝ) (q : ℝ × ℝ) : (diagInv c q).2 = -c * q.2 := (rfl)

/-- Left-right inverse identity `diagInv c (diagTransform c p) = p` for `c ≠ 0`. -/
theorem diagInv_diagTransform {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    diagInv c (diagTransform c p) = p := by
  ext <;> simp [diagTransform, diagInv] <;> field_simp [hc]; ring

/-- Right-left inverse identity `diagTransform c (diagInv c q) = q` for `c ≠ 0`. -/
theorem diagTransform_diagInv {c : ℝ} (hc : c ≠ 0) (q : ℝ × ℝ) :
    diagTransform c (diagInv c q) = q := by
  ext <;> simp [diagTransform, diagInv] <;> field_simp [hc]; ring

/-- Exact diagonalized vector field `q ↦ P⁻¹ F(P q)` around the origin `E₀`. -/
noncomputable def diagDesingField (c s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-c⁻¹ * (q.1 + q.2) ^ 3, -c * q.2 + c⁻¹ * q.1 ^ 3 + (c⁻¹ - c * s) * q.2 ^ 3 +
    (3 * c⁻¹ - c * s) * q.1 ^ 2 * q.2 + (3 * c⁻¹ - 2 * c * s) * q.1 * q.2 ^ 2)

theorem diagDesingField_def (c s : ℝ) (q : ℝ × ℝ) : diagDesingField c s q =
    (-c⁻¹ * (q.1 + q.2) ^ 3, -c * q.2 + c⁻¹ * q.1 ^ 3 + (c⁻¹ - c * s) * q.2 ^ 3 +
      (3 * c⁻¹ - c * s) * q.1 ^ 2 * q.2 + (3 * c⁻¹ - 2 * c * s) * q.1 * q.2 ^ 2) := (rfl)

@[grind =] theorem diagDesingField_apply (c s : ℝ) (q : ℝ × ℝ) : diagDesingField c s q =
    (-c⁻¹ * (q.1 + q.2) ^ 3, -c * q.2 + c⁻¹ * q.1 ^ 3 + (c⁻¹ - c * s) * q.2 ^ 3 +
      (3 * c⁻¹ - c * s) * q.1 ^ 2 * q.2 + (3 * c⁻¹ - 2 * c * s) * q.1 * q.2 ^ 2) := (rfl)

@[simp, grind =] theorem diagDesingField_fst (c s : ℝ) (q : ℝ × ℝ) :
    (diagDesingField c s q).1 = -c⁻¹ * (q.1 + q.2) ^ 3 := (rfl)

@[simp, grind =] theorem diagDesingField_snd (c s : ℝ) (q : ℝ × ℝ) :
    (diagDesingField c s q).2 = -c * q.2 + c⁻¹ * q.1 ^ 3 + (c⁻¹ - c * s) * q.2 ^ 3 +
      (3 * c⁻¹ - c * s) * q.1 ^ 2 * q.2 + (3 * c⁻¹ - 2 * c * s) * q.1 * q.2 ^ 2 := (rfl)

/-- Exact conjugation identity `P⁻¹ F(P q) = diagDesingField c s q` for `c ≠ 0`. -/
theorem diagTransform_desingField_diagInv {c : ℝ} (hc : c ≠ 0) (s : ℝ) (q : ℝ × ℝ) :
    diagTransform c (desingField c s (diagInv c q)) = diagDesingField c s q := by
  ext <;> simp [diagTransform, diagInv, desingField, diagDesingField] <;> field_simp [hc] <;> ring

/-- Literal printed diagonalized vector field formula retaining `--c⁻¹` on `q.1 ^ 3` and swapped
`-c * s` and `-2 * c * s` coefficients on `q.1 * q.2 ^ 2` and `q.2 ^ 3`. -/
noncomputable def sourceDiagDesingField (c s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-(-c⁻¹) * q.1 ^ 3 - 3 * c⁻¹ * q.1 ^ 2 * q.2 - 3 * c⁻¹ * q.1 * q.2 ^ 2 - c⁻¹ * q.2 ^ 3,
    -c * q.2 + c⁻¹ * q.1 ^ 3 + (c⁻¹ - 2 * c * s) * q.2 ^ 3 +
      (3 * c⁻¹ - c * s) * q.1 ^ 2 * q.2 + (3 * c⁻¹ - c * s) * q.1 * q.2 ^ 2)

theorem sourceDiagDesingField_def (c s : ℝ) (q : ℝ × ℝ) : sourceDiagDesingField c s q =
    (-(-c⁻¹) * q.1 ^ 3 - 3 * c⁻¹ * q.1 ^ 2 * q.2 - 3 * c⁻¹ * q.1 * q.2 ^ 2 - c⁻¹ * q.2 ^ 3,
      -c * q.2 + c⁻¹ * q.1 ^ 3 + (c⁻¹ - 2 * c * s) * q.2 ^ 3 +
        (3 * c⁻¹ - c * s) * q.1 ^ 2 * q.2 + (3 * c⁻¹ - c * s) * q.1 * q.2 ^ 2) := (rfl)

@[simp, grind =] theorem sourceDiagDesingField_apply (c s : ℝ) (q : ℝ × ℝ) :
    sourceDiagDesingField c s q =
      (-(-c⁻¹) * q.1 ^ 3 - 3 * c⁻¹ * q.1 ^ 2 * q.2 - 3 * c⁻¹ * q.1 * q.2 ^ 2 - c⁻¹ * q.2 ^ 3,
        -c * q.2 + c⁻¹ * q.1 ^ 3 + (c⁻¹ - 2 * c * s) * q.2 ^ 3 +
          (3 * c⁻¹ - c * s) * q.1 ^ 2 * q.2 + (3 * c⁻¹ - c * s) * q.1 * q.2 ^ 2) := (rfl)

/-- Witness at `(c, s) = (1, 1)` and `q = (0, 1)` that `sourceDiagDesingField` differs from the
exact conjugated vector field `diagTransform c (desingField c s (diagInv c q))`. -/
theorem sourceDiagDesingErratum_witness :
    sourceDiagDesingField 1 1 (0, 1) ≠ diagTransform 1 (desingField 1 1 (diagInv 1 (0, 1))) := by
  norm_num [sourceDiagDesingField, diagTransform, desingField, diagInv]

end Desingularization

end Papers.arxiv_2605_07198

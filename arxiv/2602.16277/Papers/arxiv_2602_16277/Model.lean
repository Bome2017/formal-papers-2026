module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Zigelman, Gilad Israel, Yizhar Or,
   Yuli Starosvetsky, "Passive Vibration-Driven Locomotion", arXiv:2602.16277 (v1),
   https://arxiv.org/abs/2602.16277v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.OrderClosed

/-!
# Capsule–Pendulum Mechanical Model, Nondimensionalization, and Scaling Regimes

Formalizes the mechanical model, Euler–Lagrange derivation, nondimensionalization, exact
reformulations, asymptotic expansions, and benchmark configurations for passive vibration-driven
capsule–pendulum locomotion in `arXiv:2602.16277v1` under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_16277`:
* **Damping**: `asymmetricDampingCoeff`, `asymmetricDampingForce`,
  `continuous_asymmetricDampingForce`, `strictMono_asymmetricDampingForce`,
  `asymmetricDampingForce_eq_of_boundary_convention`.
* **Dimensional**: `CapsulePendulum`, `baseVerticalDisp`, `capsuleLagrangian`,
  `capsuleMomentumX`, `capsuleMomentumTheta`, `capsuleForceTheta`,
  `hasDerivAt_capsuleMomentumX`, `hasDerivAt_capsuleMomentumTheta`, `DimensionalEOM`,
  `dimensionalEOM_iff_eulerLagrange`.
* **Nondimensionalization**: `NondimCapsulePendulum`, `CapsulePendulum.naturalFreq`,
  `CapsulePendulum.toNondim`, `nondim_mass_ratio_mem_Ioo`, `NondimEOM`,
  `nondimEOM_iff_dimensional`, `PrintedEq7`, `eq7_printed_first_order_mismatch`.
* **Regimes**: `massMatrixDet`, `decoupledCapsuleAccel`, `decoupledPendulumAccel`,
  `nondimEOM_iff_decoupled`, `rotatoryScaledEq34_iff_eq35`, `oscScaledCapsuleAccel`,
  `oscScaledPendulumAccel`, `oscScaledCapsuleAccel_isBigO`, `oscScaledPendulumAccel_isBigO`,
  `oscillatoryCase2_toNondim`, `rotatory_toNondim`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2602.16277v1`):
* Sec. 2 (`\label{S:sec 2}`, lines 126–200): `\eqref{E:1}`–`\eqref{E:7}`.
* Sec. 3 (`\label{S:3}`, lines 253–270): Case 2 and rotatory.
* Sec. 4 (`\label{S:41}`, lines 271–305): `\eqref{E:8}`, `\eqref{E:10}`–`\eqref{E:12}`.
* Sec. 5 (`\label{S:42}`, lines 525–564): `\eqref{E:9}`, `\eqref{E:34}`, `\eqref{E:35}`.

## Formalization Notes

Statement discrepancy in `manuscript.tex` (`arXiv:2602.16277v1`):
* **Eq. (7) (`\label{E:7}`, line 188)**: prints $\varepsilon\cos(\theta)\theta'$ instead of
  $\varepsilon\cos(\theta)\theta''$ (`eq7_printed_first_order_mismatch` refutes `PrintedEq7`;
  corrected form in `NondimEOM` and `nondimEOM_iff_dimensional`).
-/

public section
open Filter Set
open scoped Topology
namespace Papers.arxiv_2602_16277

/-! ### 1. Asymmetric Piecewise-Linear Viscous Damping -/

section AsymmetricDamping

/-- Piecewise-constant asymmetric viscous damping coefficient (`c₁` if `0 < v`, else `c₂`). -/
noncomputable def asymmetricDampingCoeff (c₁ c₂ v : ℝ) : ℝ := if 0 < v then c₁ else c₂
theorem asymmetricDampingCoeff_def (c₁ c₂ v : ℝ) :
    asymmetricDampingCoeff c₁ c₂ v = if 0 < v then c₁ else c₂ := by rfl
@[simp, grind =] theorem asymmetricDampingCoeff_of_pos (c₁ c₂ : ℝ) {v : ℝ} (hv : 0 < v) :
    asymmetricDampingCoeff c₁ c₂ v = c₁ := ite_eq_left_iff.mpr fun h ↦ absurd hv h
@[simp, grind =] theorem asymmetricDampingCoeff_of_nonpos (c₁ c₂ : ℝ) {v : ℝ} (hv : v ≤ 0) :
    asymmetricDampingCoeff c₁ c₂ v = c₂ := ite_eq_right_iff.mpr fun h ↦ absurd h hv.not_gt
theorem asymmetricDampingCoeff_zero (c₁ c₂ : ℝ) :
    asymmetricDampingCoeff c₁ c₂ 0 = c₂ := asymmetricDampingCoeff_of_nonpos c₁ c₂ le_rfl
@[simp, grind =] theorem asymmetricDampingCoeff_self (c v : ℝ) :
    asymmetricDampingCoeff c c v = c := by simp [asymmetricDampingCoeff]
/-- Positive velocity scaling preserves the asymmetric damping coefficient. -/
theorem asymmetricDampingCoeff_mul_pos (c₁ c₂ : ℝ) {k : ℝ} (hk : 0 < k) (v : ℝ) :
    asymmetricDampingCoeff c₁ c₂ (k * v) = asymmetricDampingCoeff c₁ c₂ v := by
  simp only [asymmetricDampingCoeff_def, mul_pos_iff_of_pos_left hk]
/-- Positivity of `asymmetricDampingCoeff` when both branch coefficients are positive. -/
theorem asymmetricDampingCoeff_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (v : ℝ) :
    0 < asymmetricDampingCoeff c₁ c₂ v := by
  rcases lt_or_ge 0 v with hv | hv <;> simp [hv, hc₁, hc₂]
/-- Nonnegativity of `asymmetricDampingCoeff` when both branch coefficients are nonnegative. -/
theorem asymmetricDampingCoeff_nonneg {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (v : ℝ) :
    0 ≤ asymmetricDampingCoeff c₁ c₂ v := by
  rcases lt_or_ge 0 v with hv | hv <;> simp [hv, hc₁, hc₂]
/-- Asymmetric piecewise-linear viscous damping force magnitude `μ(v) * v`. -/
noncomputable def asymmetricDampingForce (c₁ c₂ v : ℝ) : ℝ := asymmetricDampingCoeff c₁ c₂ v * v
theorem asymmetricDampingForce_def (c₁ c₂ v : ℝ) :
    asymmetricDampingForce c₁ c₂ v = asymmetricDampingCoeff c₁ c₂ v * v := by rfl
@[simp, grind =] theorem asymmetricDampingForce_of_pos (c₁ c₂ : ℝ) {v : ℝ} (hv : 0 < v) :
    asymmetricDampingForce c₁ c₂ v = c₁ * v := by
  rw [asymmetricDampingForce_def, asymmetricDampingCoeff_of_pos c₁ c₂ hv]
@[simp, grind =] theorem asymmetricDampingForce_of_nonpos (c₁ c₂ : ℝ) {v : ℝ} (hv : v ≤ 0) :
    asymmetricDampingForce c₁ c₂ v = c₂ * v := by
  rw [asymmetricDampingForce_def, asymmetricDampingCoeff_of_nonpos c₁ c₂ hv]
theorem asymmetricDampingForce_zero (c₁ c₂ : ℝ) : asymmetricDampingForce c₁ c₂ 0 = 0 := by simp
@[simp, grind =] theorem asymmetricDampingForce_self (c v : ℝ) :
    asymmetricDampingForce c c v = c * v := by simp [asymmetricDampingForce]
/-- Choosing `0 ≤ v` versus `0 < v` at the velocity threshold gives the same damping force. -/
theorem asymmetricDampingForce_eq_of_boundary_convention (c₁ c₂ v : ℝ) :
    (if 0 ≤ v then c₁ else c₂) * v = asymmetricDampingForce c₁ c₂ v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv.not_ge),
      asymmetricDampingForce_of_nonpos c₁ c₂ hv.le]
  · simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv.le h), asymmetricDampingForce_of_pos c₁ c₂ hv]
/-- Continuity of `asymmetricDampingForce` on `ℝ`. -/
theorem continuous_asymmetricDampingForce (c₁ c₂ : ℝ) :
    Continuous (asymmetricDampingForce c₁ c₂) := by
  have heq : asymmetricDampingForce c₁ c₂ = fun v ↦ if v ≤ 0 then c₂ * v else c₁ * v := by
    ext v; rcases le_or_gt v 0 with hv | hv
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h), asymmetricDampingForce_of_nonpos c₁ c₂ hv]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv.not_ge), asymmetricDampingForce_of_pos c₁ c₂ hv]
  rw [heq]; exact continuous_if_le continuous_id continuous_const (continuous_const.mul
    continuous_id).continuousOn (continuous_const.mul continuous_id).continuousOn (by simp)
/-- Positive homogeneity of `asymmetricDampingForce` for all nonnegative scale factors. -/
theorem asymmetricDampingForce_mul_nonneg {k : ℝ} (hk : 0 ≤ k) (c₁ c₂ v : ℝ) :
    asymmetricDampingForce c₁ c₂ (k * v) = k * asymmetricDampingForce c₁ c₂ v := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp
  · rw [asymmetricDampingForce_def, asymmetricDampingCoeff_mul_pos c₁ c₂ hk_pos,
      asymmetricDampingForce_def]; ring
/-- Left scalar linearity of `asymmetricDampingForce` in the branch coefficients. -/
theorem asymmetricDampingForce_mul_coeffs (a c₁ c₂ v : ℝ) :
    asymmetricDampingForce (a * c₁) (a * c₂) v = a * asymmetricDampingForce c₁ c₂ v := by
  rcases lt_or_ge 0 v with hv | hv <;> simp [hv, mul_assoc]
/-- Strict monotonicity of `asymmetricDampingForce` when both branch coefficients are positive. -/
theorem strictMono_asymmetricDampingForce {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    StrictMono (asymmetricDampingForce c₁ c₂) := by
  intro u v huv; rcases le_or_gt v 0 with hv | hv
  · rw [asymmetricDampingForce_of_nonpos c₁ c₂ (huv.le.trans hv),
      asymmetricDampingForce_of_nonpos c₁ c₂ hv]; exact mul_lt_mul_of_pos_left huv hc₂
  · rcases le_or_gt u 0 with hu | hu
    · rw [asymmetricDampingForce_of_nonpos c₁ c₂ hu, asymmetricDampingForce_of_pos c₁ c₂ hv]
      exact (mul_nonpos_of_nonneg_of_nonpos hc₂.le hu).trans_lt (mul_pos hc₁ hv)
    · rw [asymmetricDampingForce_of_pos c₁ c₂ hu, asymmetricDampingForce_of_pos c₁ c₂ hv]
      exact mul_lt_mul_of_pos_left huv hc₁

end AsymmetricDamping

/-! ### 2. Twice-Differentiable Trajectories & Dimensional Capsule–Pendulum Model -/

section TwiceDiffHelpers

/-- `f : ℝ → ℝ` is differentiable near `t` and `deriv f` is differentiable at `t`. -/
def IsTwiceDiffAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t
theorem isTwiceDiffAt_def (f : ℝ → ℝ) (t : ℝ) : IsTwiceDiffAt f t ↔
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t := Iff.rfl
/-- Every globally twice-differentiable function satisfies `IsTwiceDiffAt` everywhere. -/
theorem isTwiceDiffAt_of_differentiable {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (t : ℝ) : IsTwiceDiffAt f t :=
  ⟨Eventually.of_forall hf, hf' t⟩
/-- First derivative `HasDerivAt` extracted from `IsTwiceDiffAt`. -/
theorem IsTwiceDiffAt.hasDerivAt {f : ℝ → ℝ} {t : ℝ} (h : IsTwiceDiffAt f t) :
    HasDerivAt f (deriv f t) t := h.1.self_of_nhds.hasDerivAt
/-- Second derivative `HasDerivAt` extracted from `IsTwiceDiffAt`. -/
theorem IsTwiceDiffAt.hasDerivAt_deriv {f : ℝ → ℝ} {t : ℝ} (h : IsTwiceDiffAt f t) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t := h.2.hasDerivAt
/-- Constructing `IsTwiceDiffAt` from `HasDerivAt` hypotheses near `t`. -/
theorem isTwiceDiffAt_of_hasDerivAt {f fd : ℝ → ℝ} {fdd t : ℝ}
    (h₁ : ∀ᶠ s in 𝓝 t, HasDerivAt f (fd s) s) (h₂ : HasDerivAt fd fdd t) : IsTwiceDiffAt f t :=
  ⟨h₁.mono fun _ hs ↦ hs.differentiableAt,
    (h₂.congr_of_eventuallyEq (h₁.mono fun _ hs ↦ hs.deriv)).differentiableAt⟩

private lemma differentiableAt_comp_mul_div_iff {f : ℝ → ℝ} {a b s : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    DifferentiableAt ℝ (fun u ↦ f (a * u) / b) s ↔ DifferentiableAt ℝ f (a * s) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp s (differentiableAt_id.const_mul a)).div_const b⟩
  have h' : DifferentiableAt ℝ (fun u ↦ f (a * u) / b) (a⁻¹ * (a * s)) := by
    rwa [inv_mul_cancel_left₀ ha]
  exact ((h'.comp (a * s) (differentiableAt_id.const_mul a⁻¹)).const_mul b
    ).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by dsimp; field_simp [ha, hb])

private lemma deriv_comp_mul_div (f : ℝ → ℝ) (a b s : ℝ) :
    deriv (fun u ↦ f (a * u) / b) s = a * deriv f (a * s) / b := by
  rw [deriv_div_const, show (fun u ↦ f (a * u)) = (f <| a * ·) from rfl, deriv_comp_mul_left,
    smul_eq_mul]
/-- Behavior of `IsTwiceDiffAt` under linear rescaling `u ↦ f (a * u) / b` for `a ≠ 0, b ≠ 0`. -/
theorem isTwiceDiffAt_comp_mul_div_iff {f : ℝ → ℝ} {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsTwiceDiffAt (fun u ↦ f (a * u) / b) t ↔ IsTwiceDiffAt f (a * t) := by
  have ht := ((continuousAt_id (x := t)).const_mul a).tendsto
  have htin : Tendsto (fun w ↦ a⁻¹ * w) (𝓝 (a * t)) (𝓝 t) := by
    simpa only [id_eq, inv_mul_cancel_left₀ ha] using
      ((continuousAt_id (x := a * t)).const_mul a⁻¹).tendsto
  have h1 : (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun u ↦ f (a * u) / b) s) ↔
      (∀ᶠ w in 𝓝 (a * t), DifferentiableAt ℝ f w) :=
    ⟨fun hs ↦ (htin.eventually hs).mono fun w hw ↦ by
        have hw' := (differentiableAt_comp_mul_div_iff ha hb).mp hw
        rwa [mul_inv_cancel_left₀ ha] at hw',
      fun hw ↦ (ht.eventually hw).mono fun _ hs ↦ (differentiableAt_comp_mul_div_iff ha hb).mpr hs⟩
  have hfn : (fun s ↦ deriv (fun u ↦ f (a * u) / b) s) = fun s ↦ deriv f (a * s) / (b / a) := by
    ext s; rw [deriv_comp_mul_div f a b s]; field_simp [ha, hb]
  exact and_congr h1 (by
    change DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ f (a * u) / b) s) t ↔ _
    rw [hfn]; exact differentiableAt_comp_mul_div_iff ha (div_ne_zero hb ha))
private lemma deriv_deriv_comp_mul_div (f : ℝ → ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    deriv (deriv (fun u ↦ f (a * u) / b)) t = a ^ 2 * deriv (deriv f) (a * t) / b := by
  have hfn : (fun s ↦ deriv (fun u ↦ f (a * u) / b) s) = fun s ↦ deriv f (a * s) / (b / a) := by
    ext s; rw [deriv_comp_mul_div f a b s]; field_simp [ha, hb]
  change deriv (fun s ↦ deriv (fun u ↦ f (a * u) / b) s) t = _
  rw [hfn, deriv_comp_mul_div (deriv f) a (b / a) t]; field_simp [ha, hb]

end TwiceDiffHelpers

section DimensionalSystem

/-- Dimensional physical capsule–pendulum mechanical system under vertical harmonic base
excitation. -/
@[ext] structure CapsulePendulum where
  /-- Mass `M` of the capsule frame. -/
  M : ℝ
  /-- Tip mass `m` of the internal pendulum. -/
  m : ℝ
  /-- Length `l` of the internal pendulum. -/
  l : ℝ
  /-- Gravitational acceleration `g`. -/
  g : ℝ
  /-- Vertical harmonic base-excitation amplitude `A₀`. -/
  A₀ : ℝ
  /-- Angular excitation frequency `Ω`. -/
  Ω : ℝ
  /-- Forward capsule viscous damping coefficient `lam₁` (`X' > 0`). -/
  lam₁ : ℝ
  /-- Backward capsule viscous damping coefficient `lam₂` (`X' ≤ 0`). -/
  lam₂ : ℝ
  /-- Linear viscous hinge damping coefficient `c` of the pendulum. -/
  c : ℝ

/-- Vertical harmonic base displacement `Y(T) = A₀ * cos(Ω * T)`. -/
noncomputable def baseVerticalDisp (A₀ Ω T : ℝ) : ℝ := A₀ * Real.cos (Ω * T)
theorem baseVerticalDisp_def (A₀ Ω T : ℝ) :
    baseVerticalDisp A₀ Ω T = A₀ * Real.cos (Ω * T) := by rfl
/-- Exact first time derivative of `baseVerticalDisp A₀ Ω` at `T`. -/
theorem hasDerivAt_baseVerticalDisp (A₀ Ω T : ℝ) :
    HasDerivAt (fun s ↦ baseVerticalDisp A₀ Ω s) (-Ω * A₀ * Real.sin (Ω * T)) T := by
  have hlin : HasDerivAt (fun s ↦ Ω * s) Ω T := by simpa using (hasDerivAt_id T).const_mul Ω
  exact ((hlin.cos).const_mul A₀).congr_deriv (by ring)
/-- Pointwise `deriv` formula for `baseVerticalDisp A₀ Ω`. -/
theorem deriv_baseVerticalDisp (A₀ Ω T : ℝ) :
    deriv (baseVerticalDisp A₀ Ω) T = -Ω * A₀ * Real.sin (Ω * T) :=
  (hasDerivAt_baseVerticalDisp A₀ Ω T).deriv
/-- Exact second time derivative `Y''(T) = -Ω^2 * A₀ * cos(Ω * T)` of `baseVerticalDisp`. -/
theorem hasDerivAt_deriv_baseVerticalDisp (A₀ Ω T : ℝ) :
    HasDerivAt (deriv (baseVerticalDisp A₀ Ω)) (-Ω ^ 2 * A₀ * Real.cos (Ω * T)) T := by
  rw [show deriv (baseVerticalDisp A₀ Ω) = fun s ↦ -Ω * A₀ * Real.sin (Ω * s) from
    funext (deriv_baseVerticalDisp A₀ Ω)]
  have hlin : HasDerivAt (fun s ↦ Ω * s) Ω T := by simpa using (hasDerivAt_id T).const_mul Ω
  exact ((hlin.sin).const_mul (-Ω * A₀)).congr_deriv (by ring)

/-- Undamped capsule–pendulum Lagrangian `L(Xd, Y, Yd, θ, θd)`. -/
noncomputable def capsuleLagrangian (M m l g Xd Y Yd θ θd : ℝ) : ℝ :=
  (1 / 2) * M * Yd ^ 2 + (1 / 2) * M * Xd ^ 2 + (1 / 2) * m * (Yd ^ 2 + Xd ^ 2 + l ^ 2 * θd ^ 2 +
    2 * l * θd * (Yd * Real.sin θ + Xd * Real.cos θ)) -
    (M * g * Y + m * g * (Y + l * (1 - Real.cos θ)))
theorem capsuleLagrangian_def (M m l g Xd Y Yd θ θd : ℝ) :
    capsuleLagrangian M m l g Xd Y Yd θ θd =
      (1 / 2) * M * Yd ^ 2 + (1 / 2) * M * Xd ^ 2 + (1 / 2) * m * (Yd ^ 2 + Xd ^ 2 +
        l ^ 2 * θd ^ 2 + 2 * l * θd * (Yd * Real.sin θ + Xd * Real.cos θ)) -
      (M * g * Y + m * g * (Y + l * (1 - Real.cos θ))) := by rfl
/-- Generalized horizontal momentum `∂L / ∂Xd`. -/
noncomputable def capsuleMomentumX (M m l Xd θ θd : ℝ) : ℝ :=
  (M + m) * Xd + m * l * θd * Real.cos θ
theorem capsuleMomentumX_def (M m l Xd θ θd : ℝ) :
    capsuleMomentumX M m l Xd θ θd = (M + m) * Xd + m * l * θd * Real.cos θ := by rfl
/-- Generalized angular momentum `∂L / ∂θd`. -/
noncomputable def capsuleMomentumTheta (m l Xd Yd θ θd : ℝ) : ℝ :=
  m * l ^ 2 * θd + m * l * (Yd * Real.sin θ + Xd * Real.cos θ)
theorem capsuleMomentumTheta_def (m l Xd Yd θ θd : ℝ) :
    capsuleMomentumTheta m l Xd Yd θ θd =
      m * l ^ 2 * θd + m * l * (Yd * Real.sin θ + Xd * Real.cos θ) := by rfl
/-- Partial derivative `∂L / ∂θ` of the capsule–pendulum Lagrangian with respect to `θ`. -/
noncomputable def capsuleForceTheta (m l g Xd Yd θ θd : ℝ) : ℝ :=
  m * l * θd * (Yd * Real.cos θ - Xd * Real.sin θ) - m * g * l * Real.sin θ
theorem capsuleForceTheta_def (m l g Xd Yd θ θd : ℝ) :
    capsuleForceTheta m l g Xd Yd θ θd =
      m * l * θd * (Yd * Real.cos θ - Xd * Real.sin θ) - m * g * l * Real.sin θ := by rfl
/-- `capsuleLagrangian` is independent of `X`, so its partial derivative w.r.t. `X` is `0`. -/
theorem hasDerivAt_capsuleLagrangian_X (M m l g Xd Y Yd θ θd X : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ capsuleLagrangian M m l g Xd Y Yd θ θd) 0 X := hasDerivAt_const X _

/-- Exact partial derivative `∂L / ∂Xd = capsuleMomentumX`. -/
theorem hasDerivAt_capsuleLagrangian_Xd (M m l g Xd Y Yd θ θd : ℝ) :
    HasDerivAt (fun x' ↦ capsuleLagrangian M m l g x' Y Yd θ θd)
      (capsuleMomentumX M m l Xd θ θd) Xd := by
  have hsq : HasDerivAt (fun x' : ℝ ↦ x' ^ 2) (2 * Xd) Xd := by simpa using hasDerivAt_pow 2 Xd
  have h1 := (hasDerivAt_const Xd ((1 / 2) * M * Yd ^ 2)).add (hsq.const_mul ((1 / 2) * M))
  have h2 := (((hasDerivAt_const Xd (Yd ^ 2)).add hsq).add
    (hasDerivAt_const Xd (l ^ 2 * θd ^ 2))).add (((hasDerivAt_const Xd (Yd * Real.sin θ)).add
      ((hasDerivAt_id Xd).mul_const (Real.cos θ))).const_mul (2 * l * θd))
  refine ((h1.add (h2.const_mul ((1 / 2) * m))).sub
    (hasDerivAt_const Xd (M * g * Y + m * g * (Y + l * (1 - Real.cos θ))))).congr_deriv ?_
  rw [capsuleMomentumX_def]; ring
/-- Exact partial derivative `∂L / ∂θd = capsuleMomentumTheta`. -/
theorem hasDerivAt_capsuleLagrangian_thetaDot (M m l g Xd Y Yd θ θd : ℝ) :
    HasDerivAt (fun th' ↦ capsuleLagrangian M m l g Xd Y Yd θ th')
      (capsuleMomentumTheta m l Xd Yd θ θd) θd := by
  have hsq : HasDerivAt (fun th' : ℝ ↦ th' ^ 2) (2 * θd) θd := by simpa using hasDerivAt_pow 2 θd
  have ha := (hasDerivAt_const θd (Yd ^ 2 + Xd ^ 2)).add (hsq.const_mul (l ^ 2))
  have hb := ((hasDerivAt_id θd).const_mul (2 * l)).mul_const (Yd * Real.sin θ + Xd * Real.cos θ)
  refine (((hasDerivAt_const θd ((1 / 2) * M * Yd ^ 2 + (1 / 2) * M * Xd ^ 2)).add
    ((ha.add hb).const_mul ((1 / 2) * m))).sub
    (hasDerivAt_const θd (M * g * Y + m * g * (Y + l * (1 - Real.cos θ))))).congr_deriv ?_
  rw [capsuleMomentumTheta_def]; ring
/-- Exact partial derivative `∂L / ∂θ = capsuleForceTheta`. -/
theorem hasDerivAt_capsuleLagrangian_theta (M m l g Xd Y Yd θ θd : ℝ) :
    HasDerivAt (fun th ↦ capsuleLagrangian M m l g Xd Y Yd th θd)
      (capsuleForceTheta m l g Xd Yd θ θd) θ := by
  have htrig := ((Real.hasDerivAt_sin θ).const_mul Yd).add ((Real.hasDerivAt_cos θ).const_mul Xd)
  have hkin := ((hasDerivAt_const θ (Yd ^ 2 + Xd ^ 2 + l ^ 2 * θd ^ 2)).add
    (htrig.const_mul (2 * l * θd))).const_mul ((1 / 2) * m)
  have hpot := (hasDerivAt_const θ (M * g * Y)).add (((hasDerivAt_const θ Y).add
    (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).const_mul l)).const_mul (m * g))
  refine (((hasDerivAt_const θ ((1 / 2) * M * Yd ^ 2 + (1 / 2) * M * Xd ^ 2)).add hkin).sub
    hpot).congr_deriv ?_
  rw [capsuleForceTheta_def]; ring
/-- Time derivative of `∂L / ∂Xd` along trajectories with `HasDerivAt` for `Xd, θ, θd`. -/
theorem hasDerivAt_capsuleMomentumX (M m l : ℝ) {Xd θ θd : ℝ → ℝ} {Xdd θdd T : ℝ}
    (hXd : HasDerivAt Xd Xdd T) (hθ : HasDerivAt θ (θd T) T) (hθd : HasDerivAt θd θdd T) :
    HasDerivAt (fun s ↦ capsuleMomentumX M m l (Xd s) (θ s) (θd s))
      ((M + m) * Xdd + m * l * θdd * Real.cos (θ T) - m * l * (θd T) ^ 2 * Real.sin (θ T)) T := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ T) * θd T) T :=
    (Real.hasDerivAt_cos (θ T)).comp T hθ
  exact ((hXd.const_mul (M + m)).add ((hθd.const_mul (m * l)).mul hcos)).congr_deriv (by ring)
/-- Time derivative of `∂L / ∂θd` along trajectories with `Y(s) = baseVerticalDisp A₀ Ω s`. -/
theorem hasDerivAt_capsuleMomentumTheta (m l g A₀ Ω : ℝ) {Xd θ θd : ℝ → ℝ} {Xdd θdd T : ℝ}
    (hXd : HasDerivAt Xd Xdd T) (hθ : HasDerivAt θ (θd T) T) (hθd : HasDerivAt θd θdd T) :
    HasDerivAt
      (fun s ↦ capsuleMomentumTheta m l (Xd s) (deriv (baseVerticalDisp A₀ Ω) s) (θ s) (θd s))
      (capsuleForceTheta m l g (Xd T) (deriv (baseVerticalDisp A₀ Ω) T) (θ T) (θd T) +
        m * l * (Xdd * Real.cos (θ T) + l * θdd +
          (g - Ω ^ 2 * A₀ * Real.cos (Ω * T)) * Real.sin (θ T))) T := by
  have hsin : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ T) * θd T) T :=
    (Real.hasDerivAt_sin (θ T)).comp T hθ
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ T) * θd T) T :=
    (Real.hasDerivAt_cos (θ T)).comp T hθ
  have hterm := (((hasDerivAt_deriv_baseVerticalDisp A₀ Ω T).mul hsin).add
    (hXd.mul hcos)).const_mul (m * l)
  refine ((hθd.const_mul (m * l ^ 2)).add hterm).congr_deriv ?_
  rw [capsuleForceTheta_def]; ring
/-- Dimensional equations of motion for the capsule–pendulum system at time `T`. -/
def DimensionalEOM (p : CapsulePendulum) (X θ : ℝ → ℝ) (T : ℝ) : Prop :=
  IsTwiceDiffAt X T ∧ IsTwiceDiffAt θ T ∧
  (p.M + p.m) * deriv (deriv X) T + p.m * p.l * deriv (deriv θ) T * Real.cos (θ T) -
      p.m * p.l * (deriv θ T) ^ 2 * Real.sin (θ T) =
    -asymmetricDampingForce p.lam₁ p.lam₂ (deriv X T) ∧
  p.m * p.l * (deriv (deriv X) T * Real.cos (θ T) + p.l * deriv (deriv θ) T +
      (p.g - p.Ω ^ 2 * p.A₀ * Real.cos (p.Ω * T)) * Real.sin (θ T)) = -p.c * deriv θ T
theorem dimensionalEOM_def (p : CapsulePendulum) (X θ : ℝ → ℝ) (T : ℝ) :
    DimensionalEOM p X θ T ↔ IsTwiceDiffAt X T ∧ IsTwiceDiffAt θ T ∧
      (p.M + p.m) * deriv (deriv X) T + p.m * p.l * deriv (deriv θ) T * Real.cos (θ T) -
          p.m * p.l * (deriv θ T) ^ 2 * Real.sin (θ T) =
        -asymmetricDampingForce p.lam₁ p.lam₂ (deriv X T) ∧
      p.m * p.l * (deriv (deriv X) T * Real.cos (θ T) + p.l * deriv (deriv θ) T +
          (p.g - p.Ω ^ 2 * p.A₀ * Real.cos (p.Ω * T)) * Real.sin (θ T)) = -p.c * deriv θ T :=
  Iff.rfl
/-- Equivalence of `DimensionalEOM` with the Euler–Lagrange equations for
`capsuleLagrangian` with external damping `-λ(X') X'` and internal hinge torque `-c θ'`. -/
theorem dimensionalEOM_iff_eulerLagrange (p : CapsulePendulum) {X θ : ℝ → ℝ}
    {T : ℝ} (hX : IsTwiceDiffAt X T) (hθ : IsTwiceDiffAt θ T) :
    DimensionalEOM p X θ T ↔
      HasDerivAt (fun s ↦ capsuleMomentumX p.M p.m p.l (deriv X s) (θ s) (deriv θ s))
          (-asymmetricDampingForce p.lam₁ p.lam₂ (deriv X T)) T ∧
      HasDerivAt (fun s ↦ capsuleMomentumTheta p.m p.l (deriv X s)
            (deriv (baseVerticalDisp p.A₀ p.Ω) s) (θ s) (deriv θ s))
          (capsuleForceTheta p.m p.l p.g (deriv X T) (deriv (baseVerticalDisp p.A₀ p.Ω) T)
            (θ T) (deriv θ T) - p.c * deriv θ T) T := by
  have hmX := hasDerivAt_capsuleMomentumX p.M p.m p.l
    hX.hasDerivAt_deriv hθ.hasDerivAt hθ.hasDerivAt_deriv
  have hmT := hasDerivAt_capsuleMomentumTheta p.m p.l p.g p.A₀ p.Ω
    hX.hasDerivAt_deriv hθ.hasDerivAt hθ.hasDerivAt_deriv
  exact ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨hmX.congr_deriv h1, hmT.congr_deriv (by rw [h2]; ring)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hX, hθ, hmX.unique h1, by linarith [hmT.unique h2]⟩⟩

end DimensionalSystem

/-! ### 3. Nondimensionalization, Exact Dimensionless EOM, and Erratum Counterexample -/

section Nondimensionalization

/-- Dimensionless capsule–pendulum dynamical system. -/
@[ext] structure NondimCapsulePendulum where
  /-- Pendulum-to-total mass ratio `ε = m / (M + m)`. -/
  ε : ℝ
  /-- Dimensionless forcing frequency `ω = Ω / Ω_s`. -/
  ω : ℝ
  /-- Dimensionless forcing amplitude `A = Ω^2 A₀ / g`. -/
  A : ℝ
  /-- Dimensionless internal hinge damping coefficient `ζ`. -/
  ζ : ℝ
  /-- Dimensionless forward capsule damping coefficient `μ₁` (`x' > 0`). -/
  μ₁ : ℝ
  /-- Dimensionless backward capsule damping coefficient `μ₂` (`x' ≤ 0`). -/
  μ₂ : ℝ

/-- Natural linear pendulum frequency `Ω_s = √(g / l)`. -/
noncomputable def CapsulePendulum.naturalFreq (p : CapsulePendulum) : ℝ :=
  Real.sqrt (p.g / p.l)
theorem CapsulePendulum.naturalFreq_def (p : CapsulePendulum) :
    p.naturalFreq = Real.sqrt (p.g / p.l) := by rfl
theorem CapsulePendulum.naturalFreq_pos {p : CapsulePendulum} (hl : 0 < p.l)
    (hg : 0 < p.g) : 0 < p.naturalFreq := Real.sqrt_pos.mpr (div_pos hg hl)
theorem CapsulePendulum.sq_naturalFreq {p : CapsulePendulum} (hl : 0 < p.l)
    (hg : 0 < p.g) : p.naturalFreq ^ 2 = p.g / p.l := Real.sq_sqrt (div_pos hg hl).le

/-- Conversion from dimensional `CapsulePendulum` to dimensionless `NondimCapsulePendulum`. -/
noncomputable def CapsulePendulum.toNondim (p : CapsulePendulum) : NondimCapsulePendulum where
  ε := p.m / (p.M + p.m); ω := p.Ω / p.naturalFreq; A := p.Ω ^ 2 * p.A₀ / p.g
  ζ := p.c / (p.m * p.l ^ 2) * Real.sqrt (p.l / p.g)
  μ₁ := Real.sqrt (p.l / p.g) * (p.lam₁ / (p.M + p.m))
  μ₂ := Real.sqrt (p.l / p.g) * (p.lam₂ / (p.M + p.m))
theorem CapsulePendulum.toNondim_def (p : CapsulePendulum) : p.toNondim =
    { ε := p.m / (p.M + p.m), ω := p.Ω / p.naturalFreq, A := p.Ω ^ 2 * p.A₀ / p.g,
      ζ := p.c / (p.m * p.l ^ 2) * Real.sqrt (p.l / p.g),
      μ₁ := Real.sqrt (p.l / p.g) * (p.lam₁ / (p.M + p.m)),
      μ₂ := Real.sqrt (p.l / p.g) * (p.lam₂ / (p.M + p.m)) } := by rfl
/-- For strictly positive masses `M` and `m`, `p.toNondim.ε` lies strictly in `(0, 1)`. -/
theorem nondim_mass_ratio_mem_Ioo {p : CapsulePendulum} (hM : 0 < p.M) (hm : 0 < p.m) :
    p.toNondim.ε ∈ Set.Ioo 0 1 := by
  refine ⟨div_pos hm (add_pos hM hm), ?_⟩
  rw [CapsulePendulum.toNondim, div_lt_one (add_pos hM hm)]; linarith
/-- Corrected dimensionless equations of motion at time `t` (with `θ''` in `ε cos(θ) θ''`). -/
def NondimEOM (q : NondimCapsulePendulum) (x th : ℝ → ℝ) (t : ℝ) : Prop :=
  IsTwiceDiffAt x t ∧ IsTwiceDiffAt th t ∧
  deriv (deriv x) t + q.ε * Real.cos (th t) * deriv (deriv th) t -
      q.ε * (deriv th t) ^ 2 * Real.sin (th t) = -asymmetricDampingForce q.μ₁ q.μ₂ (deriv x t) ∧
  deriv (deriv x) t * Real.cos (th t) + deriv (deriv th) t +
      (1 - q.A * Real.cos (q.ω * t)) * Real.sin (th t) = -q.ζ * deriv th t
theorem nondimEOM_def (q : NondimCapsulePendulum) (x th : ℝ → ℝ) (t : ℝ) :
    NondimEOM q x th t ↔ IsTwiceDiffAt x t ∧ IsTwiceDiffAt th t ∧
      deriv (deriv x) t + q.ε * Real.cos (th t) * deriv (deriv th) t -
          q.ε * (deriv th t) ^ 2 * Real.sin (th t) =
        -asymmetricDampingForce q.μ₁ q.μ₂ (deriv x t) ∧
      deriv (deriv x) t * Real.cos (th t) + deriv (deriv th) t +
          (1 - q.A * Real.cos (q.ω * t)) * Real.sin (th t) = -q.ζ * deriv th t := Iff.rfl
private lemma nondim_eq1_iff {M m l Ωs Xd Xdd th thd thdd lam₁ lam₂ : ℝ}
    (hMm : M + m ≠ 0) (hl : 0 < l) (hΩs : 0 < Ωs) :
    Xdd / (l * Ωs ^ 2) + (m / (M + m)) * Real.cos th * (thdd / Ωs ^ 2) -
        (m / (M + m)) * (thd / Ωs) ^ 2 * Real.sin th = -asymmetricDampingForce
          (Ωs⁻¹ * (lam₁ / (M + m))) (Ωs⁻¹ * (lam₂ / (M + m))) (Xd / (l * Ωs)) ↔
    (M + m) * Xdd + m * l * thdd * Real.cos th - m * l * thd ^ 2 * Real.sin th =
      -asymmetricDampingForce lam₁ lam₂ Xd := by
  have hsc : (M + m) * l * Ωs ^ 2 ≠ 0 := by positivity
  have hdamp : asymmetricDampingForce (Ωs⁻¹ * (lam₁ / (M + m))) (Ωs⁻¹ * (lam₂ / (M + m)))
      (Xd / (l * Ωs)) = asymmetricDampingForce lam₁ lam₂ Xd / ((M + m) * l * Ωs ^ 2) := by
    conv_rhs => rw [show Xd = (l * Ωs) * (Xd / (l * Ωs)) by field_simp [hl.ne', hΩs.ne'],
      asymmetricDampingForce_mul_nonneg (mul_pos hl hΩs).le]
    rcases lt_or_ge 0 (Xd / (l * Ωs)) with hv | hv <;> simp [hv] <;>
      field_simp [hMm, hl.ne', hΩs.ne']
  rw [show Xdd / (l * Ωs ^ 2) + (m / (M + m)) * Real.cos th * (thdd / Ωs ^ 2) -
      (m / (M + m)) * (thd / Ωs) ^ 2 * Real.sin th = ((M + m) * Xdd + m * l * thdd * Real.cos th -
        m * l * thd ^ 2 * Real.sin th) / ((M + m) * l * Ωs ^ 2) by
      field_simp [hMm, hl.ne', hΩs.ne'], hdamp, ← neg_div, div_left_inj₀ hsc]
private lemma nondim_eq2_iff {m l g A₀ Ω Ωs Xdd th thd thdd c ωt : ℝ}
    (hm : m ≠ 0) (hl : l ≠ 0) (hg : g ≠ 0) (hΩs : Ωs ≠ 0) (hsq : Ωs ^ 2 = g / l) :
    Xdd / (l * Ωs ^ 2) * Real.cos th + thdd / Ωs ^ 2 +
        (1 - Ω ^ 2 * A₀ / g * Real.cos ωt) * Real.sin th =
      -(c / (m * l ^ 2) * Ωs⁻¹) * (thd / Ωs) ↔
    m * l * (Xdd * Real.cos th + l * thdd + (g - Ω ^ 2 * A₀ * Real.cos ωt) * Real.sin th) =
      -c * thd := by
  have hsc : m * l * g ≠ 0 := mul_ne_zero (mul_ne_zero hm hl) hg
  rw [show Xdd / (l * Ωs ^ 2) * Real.cos th + thdd / Ωs ^ 2 + (1 - Ω ^ 2 * A₀ / g * Real.cos ωt) *
      Real.sin th = (m * l * (Xdd * Real.cos th + l * thdd + (g - Ω ^ 2 * A₀ * Real.cos ωt) *
      Real.sin th)) / (m * l * g) by rw [hsq]; field_simp [hm, hl, hg],
    show -(c / (m * l ^ 2) * Ωs⁻¹) * (thd / Ωs) = (-c * thd) / (m * l * g) by
      field_simp [hm, hl, hg, hΩs]; rw [hsq]; field_simp [hl, hg], div_left_inj₀ hsc]
/-- Exact equivalence between `DimensionalEOM` for `(X, θ)` at `T = t / Ω_s` and `NondimEOM` for
`x(t) = X(t / Ω_s) / l`, `θ̃(t) = θ(t / Ω_s)` whenever `M, m, l, g > 0`. -/
theorem nondimEOM_iff_dimensional {p : CapsulePendulum} (hM : 0 < p.M)
    (hm : 0 < p.m) (hl : 0 < p.l) (hg : 0 < p.g) (X θ : ℝ → ℝ) (t : ℝ) :
    NondimEOM p.toNondim (fun s ↦ X (s / p.naturalFreq) / p.l)
        (fun s ↦ θ (s / p.naturalFreq)) t ↔
      DimensionalEOM p X θ (t / p.naturalFreq) := by
  have hΩs := p.naturalFreq_pos hl hg; have hinv := inv_ne_zero hΩs.ne'
  have hT : p.naturalFreq⁻¹ * t = t / p.naturalFreq := by ring
  rw [nondimEOM_def, dimensionalEOM_def,
    show (fun s ↦ X (s / p.naturalFreq) / p.l) = fun s ↦ X (p.naturalFreq⁻¹ * s) / p.l by
      ext s; ring_nf,
    show (fun s ↦ θ (s / p.naturalFreq)) = fun s ↦ θ (p.naturalFreq⁻¹ * s) / 1 by ext s; ring_nf,
    isTwiceDiffAt_comp_mul_div_iff hinv hl.ne', isTwiceDiffAt_comp_mul_div_iff hinv one_ne_zero, hT,
    deriv_comp_mul_div X p.naturalFreq⁻¹ p.l t, deriv_deriv_comp_mul_div X hinv hl.ne' t,
    deriv_comp_mul_div θ p.naturalFreq⁻¹ 1 t, deriv_deriv_comp_mul_div θ hinv one_ne_zero t, hT,
    show p.naturalFreq⁻¹ * deriv X (t / p.naturalFreq) / p.l =
      deriv X (t / p.naturalFreq) / (p.l * p.naturalFreq) by ring,
    show (p.naturalFreq⁻¹) ^ 2 * deriv (deriv X) (t / p.naturalFreq) / p.l =
      deriv (deriv X) (t / p.naturalFreq) / (p.l * p.naturalFreq ^ 2) by ring,
    show p.naturalFreq⁻¹ * deriv θ (t / p.naturalFreq) / 1 =
      deriv θ (t / p.naturalFreq) / p.naturalFreq by ring,
    show (p.naturalFreq⁻¹) ^ 2 * deriv (deriv θ) (t / p.naturalFreq) / 1 =
      deriv (deriv θ) (t / p.naturalFreq) / p.naturalFreq ^ 2 by ring,
    show p.toNondim.ω * t = p.Ω * (t / p.naturalFreq) by rw [CapsulePendulum.toNondim]; ring,
    CapsulePendulum.toNondim]; dsimp only
  rw [show Real.sqrt (p.l / p.g) = p.naturalFreq⁻¹ by
    rw [CapsulePendulum.naturalFreq_def, ← Real.sqrt_inv, inv_div]]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (nondim_eq1_iff (add_pos hM hm).ne' hl hΩs)
      (nondim_eq2_iff hm.ne' hl.ne' hg.ne' hΩs.ne' (p.sq_naturalFreq hl hg))
/-- Dimensionless system with first-order coupling `ε * cos(θ) * θ'` in place of
`ε * cos(θ) * θ''`. -/
def PrintedEq7 (q : NondimCapsulePendulum) (x th : ℝ → ℝ) (t : ℝ) : Prop :=
  IsTwiceDiffAt x t ∧ IsTwiceDiffAt th t ∧
  deriv (deriv x) t + q.ε * Real.cos (th t) * deriv th t -
      q.ε * (deriv th t) ^ 2 * Real.sin (th t) = -asymmetricDampingForce q.μ₁ q.μ₂ (deriv x t) ∧
  deriv (deriv x) t * Real.cos (th t) + deriv (deriv th) t +
      (1 - q.A * Real.cos (q.ω * t)) * Real.sin (th t) = -q.ζ * deriv th t
theorem printedEq7_def (q : NondimCapsulePendulum) (x th : ℝ → ℝ) (t : ℝ) :
    PrintedEq7 q x th t ↔ IsTwiceDiffAt x t ∧ IsTwiceDiffAt th t ∧
      deriv (deriv x) t + q.ε * Real.cos (th t) * deriv th t -
          q.ε * (deriv th t) ^ 2 * Real.sin (th t) =
        -asymmetricDampingForce q.μ₁ q.μ₂ (deriv x t) ∧
      deriv (deriv x) t * Real.cos (th t) + deriv (deriv th) t +
          (1 - q.A * Real.cos (q.ω * t)) * Real.sin (th t) = -q.ζ * deriv th t := Iff.rfl
/-- Concrete physical counterexample satisfying all positivity and asymmetry assumptions, refuting
the first-order coupling `ε * cos(θ) * θ'` in `PrintedEq7`. -/
theorem eq7_printed_first_order_mismatch :
    ∃ (p : CapsulePendulum) (X θ : ℝ → ℝ),
      0 < p.M ∧ 0 < p.m ∧ p.m < p.M ∧ 0 < p.l ∧ 0 < p.g ∧ 0 < p.A₀ ∧ 0 < p.Ω ∧
      0 < p.lam₁ ∧ p.lam₁ < p.lam₂ ∧ 0 < p.c ∧
      DimensionalEOM p X θ 0 ∧ NondimEOM p.toNondim
        (fun s ↦ X (s / p.naturalFreq) / p.l) (fun s ↦ θ (s / p.naturalFreq)) 0 ∧
      deriv (deriv θ) 0 ≠ deriv θ 0 ∧ ¬ PrintedEq7 p.toNondim
        (fun s ↦ X (s / p.naturalFreq) / p.l) (fun s ↦ θ (s / p.naturalFreq)) 0 := by
  let p : CapsulePendulum :=
    { M := 99, m := 1, l := 1, g := 1, A₀ := 0.02, Ω := 2, lam₁ := 1, lam₂ := 2, c := 0.01 }
  let X : ℝ → ℝ := fun T ↦ (23 / 9950 : ℝ) * T ^ 2
  let θ : ℝ → ℝ := fun T ↦ Real.pi / 4 - (46 * Real.sqrt 2 / 199) * T ^ 2
  have hX1 : ∀ s, HasDerivAt X ((23 / 4975 : ℝ) * s) s := fun s ↦
    ((hasDerivAt_pow 2 s).const_mul (23 / 9950 : ℝ)).congr_deriv (by simp; ring)
  have hX2 : HasDerivAt (fun u ↦ (23 / 4975 : ℝ) * u) (23 / 4975 : ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (23 / 4975 : ℝ)
  have hθ1 : ∀ s, HasDerivAt θ (-(92 * Real.sqrt 2 / 199) * s) s := fun s ↦
    ((hasDerivAt_const s (Real.pi / 4)).sub
      ((hasDerivAt_pow 2 s).const_mul (46 * Real.sqrt 2 / 199))).congr_deriv (by simp; ring)
  have hθ2 : HasDerivAt (fun u ↦ -(92 * Real.sqrt 2 / 199) * u) (-(92 * Real.sqrt 2 / 199)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(92 * Real.sqrt 2 / 199))
  have hddX : deriv (deriv X) 0 = 23 / 4975 := by
    rw [show deriv X = fun u ↦ (23 / 4975 : ℝ) * u from funext fun u ↦ (hX1 u).deriv, hX2.deriv]
  have hddθ : deriv (deriv θ) 0 = -(92 * Real.sqrt 2 / 199) := by
    rw [show deriv θ = fun u ↦ -(92 * Real.sqrt 2 / 199) * u from funext fun u ↦ (hθ1 u).deriv,
      hθ2.deriv]
  have hdX : deriv X 0 = 0 := by rw [(hX1 0).deriv]; ring
  have hdθ : deriv θ 0 = 0 := by rw [(hθ1 0).deriv]; ring
  have hdim : DimensionalEOM p X θ 0 := by
    refine ⟨isTwiceDiffAt_of_hasDerivAt (Eventually.of_forall hX1) hX2,
      isTwiceDiffAt_of_hasDerivAt (Eventually.of_forall hθ1) hθ2, ?_, ?_⟩
    · rw [hddX, hddθ, hdθ, hdX, show Real.cos (θ 0) = Real.sqrt 2 / 2 by simp [θ],
        show Real.sin (θ 0) = Real.sqrt 2 / 2 by simp [θ], asymmetricDampingForce_zero]
      dsimp [p]; linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    · rw [hddX, hddθ, hdθ, show Real.cos (θ 0) = Real.sqrt 2 / 2 by simp [θ],
        show Real.sin (θ 0) = Real.sqrt 2 / 2 by simp [θ]]
      dsimp [p]; simp only [mul_zero, Real.cos_zero]; ring
  have hnat : p.naturalFreq = 1 := by simp [CapsulePendulum.naturalFreq, p]
  refine ⟨p, X, θ, by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p],
    by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p],
    by norm_num [p], hdim,
    (nondimEOM_iff_dimensional (p := p) (by norm_num [p]) (by norm_num [p])
      (by norm_num [p]) (by norm_num [p]) X θ 0).mpr (by simpa [hnat] using hdim),
    by rw [hddθ, hdθ]; norm_num, fun hprint ↦ ?_⟩
  rw [show (fun s ↦ X (s / p.naturalFreq) / p.l) = X by ext s; simp [hnat, p],
    show (fun s ↦ θ (s / p.naturalFreq)) = θ by ext s; simp [hnat]] at hprint
  have heq1 := hprint.2.2.1; rw [hddX, hdθ, hdX, asymmetricDampingForce_zero] at heq1
  norm_num at heq1
end Nondimensionalization

/-! ### 4. Decoupled Form, Rotatory Equivalence, Oscillatory `IsBigO`, & Witnesses -/

section DecoupledAndRegimes

/-- Mass-matrix determinant `1 - ε * cos(θ)^2` of the coupled capsule–pendulum system. -/
noncomputable def massMatrixDet (ε θ : ℝ) : ℝ := 1 - ε * Real.cos θ ^ 2
theorem massMatrixDet_def (ε θ : ℝ) : massMatrixDet ε θ = 1 - ε * Real.cos θ ^ 2 := by rfl
/-- Whenever `ε < 1`, `massMatrixDet ε θ` is strictly positive for every `θ : ℝ`. -/
theorem massMatrixDet_pos {ε : ℝ} (hε : ε < 1) (θ : ℝ) : 0 < massMatrixDet ε θ := by
  rw [massMatrixDet_def]; rcases le_or_gt ε 0 with hε0 | hε0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg (Real.cos θ))]
  · linarith [mul_le_of_le_one_right hε0.le (Real.cos_sq_le_one θ)]
/-- Explicit decoupled capsule acceleration `x''` obtained by inverting the coupled mass matrix. -/
noncomputable def decoupledCapsuleAccel (q : NondimCapsulePendulum) (t xd th thd : ℝ) : ℝ :=
  ((q.ε * thd ^ 2 * Real.sin th - asymmetricDampingForce q.μ₁ q.μ₂ xd) -
      q.ε * Real.cos th * (-q.ζ * thd - (1 - q.A * Real.cos (q.ω * t)) * Real.sin th)) /
    massMatrixDet q.ε th
theorem decoupledCapsuleAccel_def (q : NondimCapsulePendulum) (t xd th thd : ℝ) :
    decoupledCapsuleAccel q t xd th thd =
      ((q.ε * thd ^ 2 * Real.sin th - asymmetricDampingForce q.μ₁ q.μ₂ xd) -
          q.ε * Real.cos th * (-q.ζ * thd - (1 - q.A * Real.cos (q.ω * t)) * Real.sin th)) /
        massMatrixDet q.ε th := by rfl
/-- Explicit decoupled pendulum acceleration `θ''` obtained by inverting the coupled mass
matrix. -/
noncomputable def decoupledPendulumAccel (q : NondimCapsulePendulum) (t xd th thd : ℝ) : ℝ :=
  ((-q.ζ * thd - (1 - q.A * Real.cos (q.ω * t)) * Real.sin th) -
      Real.cos th * (q.ε * thd ^ 2 * Real.sin th - asymmetricDampingForce q.μ₁ q.μ₂ xd)) /
    massMatrixDet q.ε th
theorem decoupledPendulumAccel_def (q : NondimCapsulePendulum) (t xd th thd : ℝ) :
    decoupledPendulumAccel q t xd th thd =
      ((-q.ζ * thd - (1 - q.A * Real.cos (q.ω * t)) * Real.sin th) -
          Real.cos th * (q.ε * thd ^ 2 * Real.sin th - asymmetricDampingForce q.μ₁ q.μ₂ xd)) /
        massMatrixDet q.ε th := by rfl
/-- Algebraic equivalence between the coupled dimensionless EOM and the decoupled acceleration
formulas whenever `q.ε < 1`. -/
theorem nondimEOM_algebraic_iff_decoupled {q : NondimCapsulePendulum} (hε : q.ε < 1)
    (t xd xdd th thd thdd : ℝ) :
    (xdd + q.ε * Real.cos th * thdd - q.ε * thd ^ 2 * Real.sin th =
        -asymmetricDampingForce q.μ₁ q.μ₂ xd ∧
      xdd * Real.cos th + thdd + (1 - q.A * Real.cos (q.ω * t)) * Real.sin th = -q.ζ * thd) ↔
    (xdd = decoupledCapsuleAccel q t xd th thd ∧ thdd = decoupledPendulumAccel q t xd th thd) := by
  have hdet : massMatrixDet q.ε th ≠ 0 := (massMatrixDet_pos hε th).ne'
  rw [decoupledCapsuleAccel_def, decoupledPendulumAccel_def]; constructor
  · rintro ⟨h1, h2⟩
    have hr1 : xdd + q.ε * Real.cos th * thdd =
        q.ε * thd ^ 2 * Real.sin th - asymmetricDampingForce q.μ₁ q.μ₂ xd := by linarith
    have hr2 : xdd * Real.cos th + thdd =
        -q.ζ * thd - (1 - q.A * Real.cos (q.ω * t)) * Real.sin th := by linarith
    constructor <;> apply eq_div_of_mul_eq hdet <;> · rw [massMatrixDet_def, ← hr1, ← hr2]; ring
  · rintro ⟨hxdd, hthdd⟩; rw [hxdd, hthdd]
    constructor <;> · field_simp [hdet]; rw [massMatrixDet_def]; ring
/-- Exact equivalence between `NondimEOM` and the decoupled ODE system for `q.ε < 1`. -/
theorem nondimEOM_iff_decoupled {q : NondimCapsulePendulum} (hε : q.ε < 1)
    (x th : ℝ → ℝ) (t : ℝ) :
    NondimEOM q x th t ↔ IsTwiceDiffAt x t ∧ IsTwiceDiffAt th t ∧
      deriv (deriv x) t = decoupledCapsuleAccel q t (deriv x t) (th t) (deriv th t) ∧
      deriv (deriv th) t = decoupledPendulumAccel q t (deriv x t) (th t) (deriv th t) := by
  rw [nondimEOM_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    nondimEOM_algebraic_iff_decoupled hε t (deriv x t) (deriv (deriv x) t)
      (th t) (deriv th t) (deriv (deriv th) t)
/-- Trivial equilibrium `(0, 0)` solves `NondimEOM` for every dimensionless configuration. -/
theorem nondimEOM_zero (q : NondimCapsulePendulum) (t : ℝ) :
    NondimEOM q (fun _ ↦ 0) (fun _ ↦ 0) t := by
  have hc := isTwiceDiffAt_of_differentiable (differentiable_const (0 : ℝ)) (by simp) t
  exact ⟨hc, hc, by simp, by simp⟩
/-- Dimensionless capsule–pendulum system under the rotatory resonance scaling `μ ↦ ε * μ`. -/
def rotatoryNondimPendulum (ε ω A ζ μ₁ μ₂ : ℝ) : NondimCapsulePendulum where
  ε := ε; ω := ω; A := A; ζ := ζ; μ₁ := ε * μ₁; μ₂ := ε * μ₂
theorem rotatoryNondimPendulum_def (ε ω A ζ μ₁ μ₂ : ℝ) :
    rotatoryNondimPendulum ε ω A ζ μ₁ μ₂ =
      { ε := ε, ω := ω, A := A, ζ := ζ, μ₁ := ε * μ₁, μ₂ := ε * μ₂ } := by rfl
/-- Coupled first-stage equations for the rotatory regime under `μ ↦ ε * μ`. -/
def rotatoryScaledEq34 (ε ω A ζ μ₁ μ₂ t v vp th thp thpp : ℝ) : Prop :=
  vp = ε * thp ^ 2 * Real.sin th - ε * Real.cos th * thpp - ε * asymmetricDampingForce μ₁ μ₂ v ∧
  thpp = -ζ * thp - (1 - A * Real.cos (ω * t)) * Real.sin th - vp * Real.cos th
theorem rotatoryScaledEq34_def (ε ω A ζ μ₁ μ₂ t v vp th thp thpp : ℝ) :
    rotatoryScaledEq34 ε ω A ζ μ₁ μ₂ t v vp th thp thpp ↔
      vp = ε * thp ^ 2 * Real.sin th - ε * Real.cos th * thpp -
          ε * asymmetricDampingForce μ₁ μ₂ v ∧
      thpp = -ζ * thp - (1 - A * Real.cos (ω * t)) * Real.sin th - vp * Real.cos th := Iff.rfl
/-- Substituted second-stage equations for the rotatory regime with `sin(2 * θ)`. -/
def rotatoryScaledEq35 (ε ω A ζ μ₁ μ₂ t v vp th thp thpp : ℝ) : Prop :=
  vp = ε * thp ^ 2 * Real.sin th - ε * Real.cos th * thpp - ε * asymmetricDampingForce μ₁ μ₂ v ∧
  thpp + (1 - A * Real.cos (ω * t)) * Real.sin th = -ζ * thp + ε * (Real.cos th ^ 2 * thpp +
    asymmetricDampingForce μ₁ μ₂ v * Real.cos th - (1 / 2) * thp ^ 2 * Real.sin (2 * th))
theorem rotatoryScaledEq35_def (ε ω A ζ μ₁ μ₂ t v vp th thp thpp : ℝ) :
    rotatoryScaledEq35 ε ω A ζ μ₁ μ₂ t v vp th thp thpp ↔
      vp = ε * thp ^ 2 * Real.sin th - ε * Real.cos th * thpp -
          ε * asymmetricDampingForce μ₁ μ₂ v ∧
      thpp + (1 - A * Real.cos (ω * t)) * Real.sin th = -ζ * thp + ε * (Real.cos th ^ 2 * thpp +
        asymmetricDampingForce μ₁ μ₂ v * Real.cos th - (1 / 2) * thp ^ 2 * Real.sin (2 * th)) :=
  Iff.rfl
/-- Exact algebraic equivalence between the two rotatory-regime formulations. -/
theorem rotatoryScaledEq34_iff_eq35 (ε ω A ζ μ₁ μ₂ t v vp th thp thpp : ℝ) :
    rotatoryScaledEq34 ε ω A ζ μ₁ μ₂ t v vp th thp thpp ↔
      rotatoryScaledEq35 ε ω A ζ μ₁ μ₂ t v vp th thp thpp := by
  rw [rotatoryScaledEq34_def, rotatoryScaledEq35_def]
  have hsin2 : (1 / 2 : ℝ) * thp ^ 2 * Real.sin (2 * th) = thp ^ 2 * Real.sin th * Real.cos th := by
    rw [Real.sin_two_mul]; ring
  refine and_congr_right fun hvp ↦ ?_
  rw [hvp, hsin2]; constructor <;> intro h <;> linarith
/-- Equivalence between `NondimEOM` under `μ ↦ ε * μ` and `rotatoryScaledEq34`. -/
theorem nondimEOM_rotatory_iff_eq34 (ε ω A ζ μ₁ μ₂ : ℝ) (x th : ℝ → ℝ) (t : ℝ) :
    NondimEOM (rotatoryNondimPendulum ε ω A ζ μ₁ μ₂) x th t ↔
      IsTwiceDiffAt x t ∧ IsTwiceDiffAt th t ∧ rotatoryScaledEq34 ε ω A ζ μ₁ μ₂ t (deriv x t)
        (deriv (deriv x) t) (th t) (deriv th t) (deriv (deriv th) t) := by
  rw [nondimEOM_def, rotatoryScaledEq34_def, rotatoryNondimPendulum_def]
  dsimp only; rw [asymmetricDampingForce_mul_coeffs]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
/-- Dimensionless capsule–pendulum system under the oscillatory resonance scaling
`A = ε * P`, `ζ = ε * ξ`, `μ ↦ ε * μ`. -/
def oscNondimPendulum (ε P ξ μ₁ μ₂ ω : ℝ) : NondimCapsulePendulum where
  ε := ε; ω := ω; A := ε * P; ζ := ε * ξ; μ₁ := ε * μ₁; μ₂ := ε * μ₂
theorem oscNondimPendulum_def (ε P ξ μ₁ μ₂ ω : ℝ) : oscNondimPendulum ε P ξ μ₁ μ₂ ω =
    { ε := ε, ω := ω, A := ε * P, ζ := ε * ξ, μ₁ := ε * μ₁, μ₂ := ε * μ₂ } := by rfl
/-- Exact scaled capsule acceleration `V' = x'' / √ε` under the oscillatory scaling. -/
noncomputable def oscScaledCapsuleAccel (P ξ μ₁ μ₂ ω t V Θ Θd ε : ℝ) : ℝ :=
  decoupledCapsuleAccel (oscNondimPendulum ε P ξ μ₁ μ₂ ω) t
    (Real.sqrt ε * V) (Real.sqrt ε * Θ) (Real.sqrt ε * Θd) / Real.sqrt ε
theorem oscScaledCapsuleAccel_def (P ξ μ₁ μ₂ ω t V Θ Θd ε : ℝ) :
    oscScaledCapsuleAccel P ξ μ₁ μ₂ ω t V Θ Θd ε =
      decoupledCapsuleAccel (oscNondimPendulum ε P ξ μ₁ μ₂ ω) t
        (Real.sqrt ε * V) (Real.sqrt ε * Θ) (Real.sqrt ε * Θd) / Real.sqrt ε := by rfl
/-- Exact scaled pendulum acceleration `Θ'' = θ'' / √ε` under the oscillatory scaling. -/
noncomputable def oscScaledPendulumAccel (P ξ μ₁ μ₂ ω t V Θ Θd ε : ℝ) : ℝ :=
  decoupledPendulumAccel (oscNondimPendulum ε P ξ μ₁ μ₂ ω) t
    (Real.sqrt ε * V) (Real.sqrt ε * Θ) (Real.sqrt ε * Θd) / Real.sqrt ε
theorem oscScaledPendulumAccel_def (P ξ μ₁ μ₂ ω t V Θ Θd ε : ℝ) :
    oscScaledPendulumAccel P ξ μ₁ μ₂ ω t V Θ Θd ε =
      decoupledPendulumAccel (oscNondimPendulum ε P ξ μ₁ μ₂ ω) t
        (Real.sqrt ε * V) (Real.sqrt ε * Θ) (Real.sqrt ε * Θd) / Real.sqrt ε := by rfl

private lemma osc_eventually_small_bounds (Θ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 / 2 ∧ |Real.sqrt ε * Θ| ≤ 1 := by
  have h01 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 / 2 := by
    rw [eventually_nhdsWithin_iff]
    exact (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ hε hpos ↦ ⟨hpos, hε.le⟩
  let δ : ℝ := 1 / (Θ ^ 2 + 1)
  have hth : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ δ := by
    rw [eventually_nhdsWithin_iff]
    exact (eventually_lt_nhds (by positivity : 0 < δ)).mono fun _ hε _ ↦ hε.le
  filter_upwards [h01, hth] with ε ⟨hpos, hle⟩ hεδ
  refine ⟨hpos, hle, ?_⟩
  rw [← sq_le_one_iff_abs_le_one, mul_pow, Real.sq_sqrt hpos.le]
  exact (mul_le_mul_of_nonneg_right hεδ (sq_nonneg Θ)).trans
    (by rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith)
private lemma osc_trig_approx_bounds {ε Θ : ℝ} (hpos : 0 < ε) (hbd : |Real.sqrt ε * Θ| ≤ 1) :
    |Real.sin (Real.sqrt ε * Θ) / Real.sqrt ε - (Θ - (1 / 6) * ε * Θ ^ 3)| ≤
      ε ^ 2 * (|Θ| ^ 5 / 100) ∧
    |Real.cos (Real.sqrt ε * Θ) - (1 - (1 / 2) * ε * Θ ^ 2)| ≤ ε ^ 2 * (Θ ^ 4 * (5 / 96)) := by
  have hsq := Real.sq_sqrt hpos.le; have hrt := Real.sqrt_pos.mpr hpos
  constructor
  · have hs_diff : Real.sin (Real.sqrt ε * Θ) / Real.sqrt ε - (Θ - (1 / 6) * ε * Θ ^ 3) =
        (Real.sin (Real.sqrt ε * Θ) - (Real.sqrt ε * Θ - (Real.sqrt ε * Θ) ^ 3 / 6)) /
          Real.sqrt ε := by
      rw [show (Real.sqrt ε * Θ) ^ 3 = Real.sqrt ε * ε * Θ ^ 3 by
        calc (Real.sqrt ε * Θ) ^ 3 = Real.sqrt ε * Real.sqrt ε ^ 2 * Θ ^ 3 := by ring
          _ = Real.sqrt ε * ε * Θ ^ 3 := by rw [hsq]]; field_simp [hrt.ne']
    rw [hs_diff, abs_div, abs_of_pos hrt]
    have hnum : |Real.sqrt ε * Θ| ^ 5 / 100 = Real.sqrt ε * (ε ^ 2 * (|Θ| ^ 5 / 100)) := by
      rw [abs_mul, abs_of_pos hrt, mul_pow,
        show Real.sqrt ε ^ 5 = Real.sqrt ε * (Real.sqrt ε ^ 2) ^ 2 by ring, hsq]; ring
    exact (div_le_div_of_nonneg_right (Real.sin_bound hbd) hrt.le).trans_eq
      (by rw [hnum, mul_div_cancel_left₀ _ hrt.ne'])
  · have heq1 : (Real.sqrt ε * Θ) ^ 2 / 2 = (1 / 2) * ε * Θ ^ 2 := by rw [mul_pow, hsq]; ring
    have heq2 : |Real.sqrt ε * Θ| ^ 4 * (5 / 96) = ε ^ 2 * (Θ ^ 4 * (5 / 96)) := by
      rw [abs_mul, abs_of_pos hrt, mul_pow,
        show Real.sqrt ε ^ 4 = (Real.sqrt ε ^ 2) ^ 2 by ring, hsq,
        show |Θ| ^ 4 = Θ ^ 4 by rw [show |Θ| ^ 4 = (|Θ| ^ 2) ^ 2 by ring, sq_abs]; ring]; ring
    simpa only [heq1, heq2] using Real.cos_bound hbd
private lemma isBigO_pow_le {m n : ℕ} (hmn : m ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] 0] (fun ε ↦ ε ^ m) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [osc_eventually_small_bounds 0] with ε ⟨hpos, hle, _⟩
  simp only [Real.norm_eq_abs, one_mul, abs_pow, abs_of_pos hpos]
  exact pow_le_pow_of_le_one hpos.le (hle.trans (by norm_num)) hmn
private lemma isBigO_pow_mul_const {m n : ℕ} (hmn : m ≤ n) (a : ℝ) :
    (fun ε : ℝ ↦ ε ^ n * a) =O[𝓝[>] 0] (fun ε ↦ ε ^ m) := by
  simpa only [mul_comm a] using (isBigO_pow_le hmn).const_mul_left a
private lemma isBigO_linear_const (a b : ℝ) :
    (fun ε : ℝ ↦ a + ε * b) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
  (by simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0)).const_mul_left a :
    (fun _ : ℝ ↦ a) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))).add
    (by simpa only [pow_zero, pow_one] using isBigO_pow_mul_const (by omega : 0 ≤ 1) b)
private lemma isBigO_one_sub_mul (k : ℝ) :
    (fun ε : ℝ ↦ 1 - ε * k) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  simpa only [sub_eq_add_neg, mul_neg] using isBigO_linear_const 1 (-k)
private lemma isBigO_det_inv (Θ : ℝ) :
    (fun ε ↦ (massMatrixDet ε (Real.sqrt ε * Θ))⁻¹) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [osc_eventually_small_bounds Θ] with ε ⟨hpos, hle, _⟩
  have hdet_ge : (1 / 2 : ℝ) ≤ massMatrixDet ε (Real.sqrt ε * Θ) := by
    rw [massMatrixDet_def]
    linarith [mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (Real.sqrt ε * Θ)) hpos.le]
  have hdet_pos : 0 < massMatrixDet ε (Real.sqrt ε * Θ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_inv, abs_of_pos hdet_pos,
    inv_le_comm₀ hdet_pos (by norm_num)]; linarith
private lemma isBigO_cos_scaled (Θ : ℝ) :
    (fun ε ↦ Real.cos (Real.sqrt ε * Θ)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
  Asymptotics.IsBigO.of_bound 1
    (Eventually.of_forall fun ε ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
private lemma isBigO_sin_err (Θ : ℝ) : (fun ε ↦ Real.sin (Real.sqrt ε * Θ) / Real.sqrt ε -
      (Θ - (1 / 6) * ε * Θ ^ 3)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (|Θ| ^ 5 / 100) ?_
  filter_upwards [osc_eventually_small_bounds Θ] with ε ⟨hpos, _, hbd⟩
  simpa [Real.norm_eq_abs, abs_pow, abs_of_pos hpos, mul_comm] using
    (osc_trig_approx_bounds hpos hbd).1
private lemma isBigO_cos_err (Θ : ℝ) : (fun ε ↦ Real.cos (Real.sqrt ε * Θ) -
      (1 - (1 / 2) * ε * Θ ^ 2)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (Θ ^ 4 * (5 / 96)) ?_
  filter_upwards [osc_eventually_small_bounds Θ] with ε ⟨hpos, _, hbd⟩
  simpa [Real.norm_eq_abs, abs_pow, abs_of_pos hpos, mul_comm] using
    (osc_trig_approx_bounds hpos hbd).2
private lemma isBigO_s0 (Θ : ℝ) : (fun ε : ℝ ↦ Θ - (1 / 6) * ε * Θ ^ 3) =O[𝓝[>] 0]
    (fun _ ↦ (1 : ℝ)) := by
  simpa only [sub_eq_add_neg, mul_neg, mul_assoc, mul_left_comm] using
    isBigO_linear_const Θ (-((1 / 6) * Θ ^ 3))
private lemma isBigO_mul_one {f g h : ℝ → ℝ} (hf : f =O[𝓝[>] 0] g)
    (hh : h =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) : (fun ε ↦ f ε * h ε) =O[𝓝[>] 0] g := by
  simpa only [mul_one] using hf.mul hh
private lemma isBigO_cos_add_c0_mul (Θ a b : ℝ) : (fun ε ↦ (Real.cos (Real.sqrt ε * Θ) +
    (1 - (1 / 2) * ε * Θ ^ 2)) * (a + ε * b)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  have hc0 : (fun ε : ℝ ↦ 1 - (1 / 2) * ε * Θ ^ 2) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa only [sub_eq_add_neg, mul_neg, mul_assoc, mul_left_comm] using
      isBigO_linear_const 1 (-((1 / 2) * Θ ^ 2))
  exact isBigO_mul_one ((isBigO_cos_scaled Θ).add hc0) (isBigO_linear_const a b)
private lemma isBigO_poly3 (a b c : ℝ) :
    (fun ε : ℝ ↦ ε ^ 3 * a + ε ^ 4 * b + ε ^ 5 * c) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) :=
  ((isBigO_pow_mul_const (le_refl 3) a).add (isBigO_pow_mul_const (by omega) b)).add
    (isBigO_pow_mul_const (by omega) c)
private lemma isBigO_poly2 (a b c : ℝ) :
    (fun ε : ℝ ↦ ε ^ 2 * a + ε ^ 3 * b + ε ^ 4 * c) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
  ((isBigO_pow_mul_const (le_refl 2) a).add (isBigO_pow_mul_const (by omega) b)).add
    (isBigO_pow_mul_const (by omega) c)
private lemma isBigO_eps_sin_err (Θ : ℝ) : (fun ε ↦ ε * (Real.sin (Real.sqrt ε * Θ) /
    Real.sqrt ε - (Θ - (1 / 6) * ε * Θ ^ 3))) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) :=
  ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] 0)).mul (isBigO_sin_err Θ)).congr_right
    fun ε ↦ by ring
private lemma isBigO_eps_cos_err (Θ : ℝ) : (fun ε ↦ ε * (Real.cos (Real.sqrt ε * Θ) -
    (1 - (1 / 2) * ε * Θ ^ 2))) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) :=
  ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] 0)).mul (isBigO_cos_err Θ)).congr_right
    fun ε ↦ by ring
private lemma osc_isBigO_div_det {Θ : ℝ} {f err rem : ℝ → ℝ} (hrem : rem =O[𝓝[>] 0] f)
    (hid : ∀ᶠ ε in 𝓝[>] 0, err ε = (massMatrixDet ε (Real.sqrt ε * Θ))⁻¹ * rem ε) :
    err =O[𝓝[>] 0] f := (by simpa only [one_mul] using (isBigO_det_inv Θ).mul hrem :
  (fun ε ↦ (massMatrixDet ε (Real.sqrt ε * Θ))⁻¹ * rem ε) =O[𝓝[>] 0] f).congr'
  (hid.mono fun _ h ↦ h.symm) EventuallyEq.rfl
private lemma osc_damp_div_sqrt {ε μ₁ μ₂ V : ℝ} (hpos : 0 < ε) :
    asymmetricDampingForce (ε * μ₁) (ε * μ₂) (Real.sqrt ε * V) / Real.sqrt ε =
      ε * asymmetricDampingForce μ₁ μ₂ V := by
  have hrt := Real.sqrt_pos.mpr hpos
  rw [asymmetricDampingForce_mul_coeffs, asymmetricDampingForce_mul_nonneg hrt.le]
  field_simp [hrt.ne']
private lemma osc_capsule_alg_id {ε cw μV ξΘd Θ Θd2 s c ds dc : ℝ}
    (hs : s = Θ - (1 / 6) * ε * Θ ^ 3 + ds) (hc : c = 1 - (1 / 2) * ε * Θ ^ 2 + dc) :
    let A₁ := Θ - μV; let A₂ := Θ + Θ * Θd2 - (2 / 3) * Θ ^ 3 - cw * Θ - μV + ξΘd
    (ε ^ 2 * Θd2 * s - ε * μV - ε * c * (-ε * ξΘd - (1 - ε * cw) * s)) -
        (ε * A₁ + ε ^ 2 * A₂) * (1 - ε * c ^ 2) =
      (ε ^ 3 * (-(1 / 6) * Θ ^ 3 * Θd2 - (1 / 2) * Θ ^ 2 * ξΘd + (2 / 3) * cw * Θ ^ 3 +
          (1 / 12) * Θ ^ 5 - Θ ^ 2 * A₁ + A₂) +
        ε ^ 4 * (-(1 / 12) * cw * Θ ^ 5 - Θ ^ 2 * A₂ + (1 / 4) * Θ ^ 4 * A₁) +
        ε ^ 5 * ((1 / 4) * Θ ^ 4 * A₂)) + ε * ds * (ε * Θd2 + c * (1 - ε * cw)) +
      ε * dc * (ε * ξΘd + (1 - ε * cw) * (Θ - (1 / 6) * ε * Θ ^ 3) +
        (c + (1 - (1 / 2) * ε * Θ ^ 2)) * (ε * A₁ + ε ^ 2 * A₂)) := by subst hs hc; ring
private lemma osc_pendulum_alg_id {ε cw μV ξΘd Θ Θd2 s c ds dc : ℝ}
    (hs : s = Θ - (1 / 6) * ε * Θ ^ 3 + ds) (hc : c = 1 - (1 / 2) * ε * Θ ^ 2 + dc) :
    let B₁ := cw * Θ + (1 / 6) * Θ ^ 3 - Θ + μV - ξΘd; let target := -Θ + ε * B₁
    ((-ε * ξΘd - (1 - ε * cw) * s) - c * (ε ^ 2 * Θd2 * s - ε * μV)) -
        target * (1 - ε * c ^ 2) =
      (ε ^ 2 * (-(1 / 6) * cw * Θ ^ 3 - Θ * Θd2 - (1 / 2) * Θ ^ 2 * μV + B₁ + Θ ^ 3) +
        ε ^ 3 * ((2 / 3) * Θ ^ 3 * Θd2 - Θ ^ 2 * B₁ - (1 / 4) * Θ ^ 5) +
        ε ^ 4 * (-(1 / 12) * Θ ^ 5 * Θd2 + (1 / 4) * Θ ^ 4 * B₁)) +
      ds * (-(1 - ε * cw) - c * ε ^ 2 * Θd2) + dc * (-(ε ^ 2 * Θd2 *
        (Θ - (1 / 6) * ε * Θ ^ 3) - ε * μV) + ε * (c + (1 - (1 / 2) * ε * Θ ^ 2)) * target) := by
  subst hs hc; ring
private lemma osc_det_cancel {ε Θ a : ℝ} (h : massMatrixDet ε (Real.sqrt ε * Θ) ≠ 0) :
    (massMatrixDet ε (Real.sqrt ε * Θ))⁻¹ * a * massMatrixDet ε (Real.sqrt ε * Θ) = a := by
  rw [mul_right_comm, inv_mul_cancel₀ h, one_mul]
/-- Rigorous `O(ε^3)` asymptotic expansion of the scaled capsule acceleration `V'` near the `(2:1)`
oscillatory resonance as `ε → 0⁺`. -/
theorem oscScaledCapsuleAccel_isBigO (P ξ μ₁ μ₂ ω t V Θ Θd : ℝ) :
    (fun ε ↦ oscScaledCapsuleAccel P ξ μ₁ μ₂ ω t V Θ Θd ε -
      (ε * (Θ - asymmetricDampingForce μ₁ μ₂ V) +
        ε ^ 2 * (Θ + Θ * Θd ^ 2 - (2 / 3) * Θ ^ 3 - P * Real.cos (ω * t) * Θ -
          asymmetricDampingForce μ₁ μ₂ V + ξ * Θd))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  let μV := asymmetricDampingForce μ₁ μ₂ V; let cw := P * Real.cos (ω * t)
  let A₁ := Θ - μV; let A₂ := Θ + Θ * Θd ^ 2 - (2 / 3) * Θ ^ 3 - cw * Θ - μV + ξ * Θd
  let c3 := -(1 / 6) * Θ ^ 3 * Θd ^ 2 - (1 / 2) * Θ ^ 2 * (ξ * Θd) +
    (2 / 3) * cw * Θ ^ 3 + (1 / 12) * Θ ^ 5 - Θ ^ 2 * A₁ + A₂
  let c4 := -(1 / 12) * cw * Θ ^ 5 - Θ ^ 2 * A₂ + (1 / 4) * Θ ^ 4 * A₁
  let c5 := (1 / 4) * Θ ^ 4 * A₂
  let s := fun ε ↦ Real.sin (Real.sqrt ε * Θ) / Real.sqrt ε
  let c := fun ε ↦ Real.cos (Real.sqrt ε * Θ)
  let s₀ := fun ε ↦ Θ - (1 / 6) * ε * Θ ^ 3; let c₀ := fun ε ↦ 1 - (1 / 2) * ε * Θ ^ 2
  let ds := fun ε ↦ s ε - s₀ ε; let dc := fun ε ↦ c ε - c₀ ε
  have hε1 : (fun ε : ℝ ↦ ε) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa only [pow_zero, pow_one] using isBigO_pow_le (show 0 ≤ 1 by omega)
  have hfac1 : (fun ε ↦ ε * Θd ^ 2 + c ε * (1 - ε * cw)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    (by simpa only [zero_add] using isBigO_linear_const 0 (Θd ^ 2) :
        (fun ε ↦ ε * Θd ^ 2) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))).add
      (isBigO_mul_one (isBigO_cos_scaled Θ) (isBigO_one_sub_mul cw))
  have hfac2 : (fun ε ↦ ε * (ξ * Θd) + (1 - ε * cw) * s₀ ε +
      (c ε + c₀ ε) * (ε * A₁ + ε ^ 2 * A₂)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    ((by simpa only [zero_add] using isBigO_linear_const 0 (ξ * Θd) :
        (fun ε ↦ ε * (ξ * Θd)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))).add
      (isBigO_mul_one (isBigO_one_sub_mul cw) (isBigO_s0 Θ))).add
      ((isBigO_mul_one hε1 (isBigO_cos_add_c0_mul Θ A₁ A₂)).congr_left fun ε ↦ by
        dsimp [c, c₀]; ring)
  refine osc_isBigO_div_det (Θ := Θ) (((isBigO_poly3 c3 c4 c5).add
      (isBigO_mul_one (isBigO_eps_sin_err Θ) hfac1)).add
      (isBigO_mul_one (isBigO_eps_cos_err Θ) hfac2)) ?_
  filter_upwards [osc_eventually_small_bounds Θ] with ε ⟨hpos, hle, _⟩
  have hdet_ne := (massMatrixDet_pos (hle.trans_lt (by norm_num)) (Real.sqrt ε * Θ)).ne'
  have hrt_ne := (Real.sqrt_pos.mpr hpos).ne'
  have hacc : oscScaledCapsuleAccel P ξ μ₁ μ₂ ω t V Θ Θd ε = ((ε ^ 2 * Θd ^ 2 * s ε - ε * μV) -
      ε * c ε * (-ε * (ξ * Θd) - (1 - ε * cw) * s ε)) / massMatrixDet ε (Real.sqrt ε * Θ) := by
    rw [oscScaledCapsuleAccel_def, decoupledCapsuleAccel_def, oscNondimPendulum_def]; dsimp only
    rw [div_right_comm]; congr 1
    rw [sub_div, sub_div, osc_damp_div_sqrt hpos, mul_pow, Real.sq_sqrt hpos.le]
    dsimp [s, c, cw, μV]; field_simp [hrt_ne]
  apply mul_right_cancel₀ hdet_ne
  rw [hacc, sub_mul, div_mul_cancel₀ _ hdet_ne, osc_det_cancel hdet_ne, massMatrixDet_def]
  have hid := osc_capsule_alg_id (ε := ε) (cw := cw) (μV := μV) (ξΘd := ξ * Θd) (Θ := Θ)
    (Θd2 := Θd ^ 2) (show s ε = Θ - (1 / 6) * ε * Θ ^ 3 + ds ε by dsimp [ds, s₀]; ring)
    (show c ε = 1 - (1 / 2) * ε * Θ ^ 2 + dc ε by dsimp [dc, c₀]; ring)
  dsimp only [c3, c4, c5, A₁, A₂, μV, cw, s, c, s₀, c₀, ds, dc] at hid ⊢; exact hid
/-- Rigorous `O(ε^2)` asymptotic expansion of the scaled pendulum equation `Θ'' + Θ` near the
`(2:1)` oscillatory resonance as `ε → 0⁺`. -/
theorem oscScaledPendulumAccel_isBigO (P ξ μ₁ μ₂ ω t V Θ Θd : ℝ) :
    (fun ε ↦ (oscScaledPendulumAccel P ξ μ₁ μ₂ ω t V Θ Θd ε + Θ) -
      ε * (P * Real.cos (ω * t) * Θ + (1 / 6) * Θ ^ 3 - Θ +
        asymmetricDampingForce μ₁ μ₂ V - ξ * Θd)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  let μV := asymmetricDampingForce μ₁ μ₂ V; let cw := P * Real.cos (ω * t)
  let B₁ := cw * Θ + (1 / 6) * Θ ^ 3 - Θ + μV - ξ * Θd
  let d2 := -(1 / 6) * cw * Θ ^ 3 - Θ * Θd ^ 2 - (1 / 2) * Θ ^ 2 * μV + B₁ + Θ ^ 3
  let d3 := (2 / 3) * Θ ^ 3 * Θd ^ 2 - Θ ^ 2 * B₁ - (1 / 4) * Θ ^ 5
  let d4 := -(1 / 12) * Θ ^ 5 * Θd ^ 2 + (1 / 4) * Θ ^ 4 * B₁
  let s := fun ε ↦ Real.sin (Real.sqrt ε * Θ) / Real.sqrt ε
  let c := fun ε ↦ Real.cos (Real.sqrt ε * Θ)
  let s₀ := fun ε ↦ Θ - (1 / 6) * ε * Θ ^ 3; let c₀ := fun ε ↦ 1 - (1 / 2) * ε * Θ ^ 2
  let ds := fun ε ↦ s ε - s₀ ε; let dc := fun ε ↦ c ε - c₀ ε
  have hε1 : (fun ε : ℝ ↦ ε) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa only [pow_zero, pow_one] using isBigO_pow_le (show 0 ≤ 1 by omega)
  have hε2d : (fun ε : ℝ ↦ ε ^ 2 * Θd ^ 2) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa only [pow_zero] using isBigO_pow_mul_const (by omega : 0 ≤ 2) (Θd ^ 2)
  have hfac1 : (fun ε ↦ -(1 - ε * cw) - c ε * ε ^ 2 * Θd ^ 2) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    (isBigO_one_sub_mul cw).neg_left.sub
      ((isBigO_mul_one (isBigO_cos_scaled Θ) hε2d).congr_left fun ε ↦ by ring)
  have hfac2 : (fun ε ↦ -(ε ^ 2 * Θd ^ 2 * s₀ ε - ε * μV) +
      ε * (c ε + c₀ ε) * (-Θ + ε * B₁)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    (((isBigO_mul_one hε2d (isBigO_s0 Θ)).congr_left fun ε ↦ by ring).sub
      (by simpa only [pow_zero, pow_one] using isBigO_pow_mul_const (by omega : 0 ≤ 1) μV)
      ).neg_left.add ((isBigO_mul_one hε1 (isBigO_cos_add_c0_mul Θ (-Θ) B₁)).congr_left
        fun ε ↦ by dsimp [c, c₀]; ring)
  refine osc_isBigO_div_det (Θ := Θ) (((isBigO_poly2 d2 d3 d4).add
      (isBigO_mul_one (isBigO_sin_err Θ) hfac1)).add
      (isBigO_mul_one (isBigO_cos_err Θ) hfac2)) ?_
  filter_upwards [osc_eventually_small_bounds Θ] with ε ⟨hpos, hle, _⟩
  have hdet_ne := (massMatrixDet_pos (hle.trans_lt (by norm_num)) (Real.sqrt ε * Θ)).ne'
  have hrt_ne := (Real.sqrt_pos.mpr hpos).ne'
  have hacc : oscScaledPendulumAccel P ξ μ₁ μ₂ ω t V Θ Θd ε = ((-ε * (ξ * Θd) -
      (1 - ε * cw) * s ε) - c ε * (ε ^ 2 * Θd ^ 2 * s ε - ε * μV)) /
        massMatrixDet ε (Real.sqrt ε * Θ) := by
    rw [oscScaledPendulumAccel_def, decoupledPendulumAccel_def, oscNondimPendulum_def]; dsimp only
    rw [div_right_comm]; congr 1
    rw [sub_div, sub_div, mul_div_assoc (Real.cos _), sub_div, osc_damp_div_sqrt hpos,
      mul_pow, Real.sq_sqrt hpos.le]
    dsimp [s, c, cw, μV]; field_simp [hrt_ne]
  rw [show (oscScaledPendulumAccel P ξ μ₁ μ₂ ω t V Θ Θd ε + Θ) -
      ε * (P * Real.cos (ω * t) * Θ + (1 / 6) * Θ ^ 3 - Θ + μV - ξ * Θd) =
      oscScaledPendulumAccel P ξ μ₁ μ₂ ω t V Θ Θd ε - (-Θ + ε * B₁) by
    dsimp [B₁, cw]; ring, hacc]
  apply mul_right_cancel₀ hdet_ne
  rw [sub_mul, div_mul_cancel₀ _ hdet_ne, osc_det_cancel hdet_ne, massMatrixDet_def]
  have hid := osc_pendulum_alg_id (ε := ε) (cw := cw) (μV := μV) (ξΘd := ξ * Θd) (Θ := Θ)
    (Θd2 := Θd ^ 2) (show s ε = Θ - (1 / 6) * ε * Θ ^ 3 + ds ε by dsimp [ds, s₀]; ring)
    (show c ε = 1 - (1 / 2) * ε * Θ ^ 2 + dc ε by dsimp [dc, c₀]; ring)
  dsimp only [d2, d3, d4, B₁, μV, cw, s, c, s₀, c₀, ds, dc] at hid ⊢; exact hid
/-- Trajectory bridge for the oscillatory scaling under `0 < ε < 1`. -/
theorem nondimEOM_oscScaled_iff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (P ξ μ₁ μ₂ ω t V Θ Θd : ℝ) {x th : ℝ → ℝ}
    (hvx : deriv x t = Real.sqrt ε * V) (hth : th t = Real.sqrt ε * Θ)
    (hvth : deriv th t = Real.sqrt ε * Θd) :
    NondimEOM (oscNondimPendulum ε P ξ μ₁ μ₂ ω) x th t ↔
      IsTwiceDiffAt x t ∧ IsTwiceDiffAt th t ∧
      deriv (deriv x) t / Real.sqrt ε = oscScaledCapsuleAccel P ξ μ₁ μ₂ ω t V Θ Θd ε ∧
      deriv (deriv th) t / Real.sqrt ε = oscScaledPendulumAccel P ξ μ₁ μ₂ ω t V Θ Θd ε := by
  have hrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
  rw [nondimEOM_iff_decoupled (by simpa [oscNondimPendulum_def] using hε1),
    hvx, hth, hvth, oscScaledCapsuleAccel_def, oscScaledPendulumAccel_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (div_left_inj₀ hrt_ne).symm (div_left_inj₀ hrt_ne).symm
/-- Concrete dimensional system realizing the low-excitation Case 2 oscillatory regime. -/
def oscillatoryCase2Pendulum : CapsulePendulum where
  M := 99; m := 1; l := 1; g := 1; A₀ := 0.02; Ω := 2; lam₁ := 1; lam₂ := 2; c := 0.01
theorem oscillatoryCase2Pendulum_def : oscillatoryCase2Pendulum =
    { M := 99, m := 1, l := 1, g := 1, A₀ := 0.02, Ω := 2, lam₁ := 1, lam₂ := 2, c := 0.01 } :=
  by rfl
theorem oscillatoryCase2Pendulum_pos : 0 < oscillatoryCase2Pendulum.M ∧
    0 < oscillatoryCase2Pendulum.m ∧ 0 < oscillatoryCase2Pendulum.l ∧
    0 < oscillatoryCase2Pendulum.g ∧ 0 < oscillatoryCase2Pendulum.A₀ ∧
    0 < oscillatoryCase2Pendulum.Ω ∧ 0 < oscillatoryCase2Pendulum.lam₁ ∧
    oscillatoryCase2Pendulum.lam₁ < oscillatoryCase2Pendulum.lam₂ ∧
    0 < oscillatoryCase2Pendulum.c := by rw [oscillatoryCase2Pendulum_def]; norm_num
/-- Nondimensional image of `oscillatoryCase2Pendulum`. -/
theorem oscillatoryCase2_toNondim : oscillatoryCase2Pendulum.toNondim =
    { ε := 0.01, ω := 2, A := 0.08, ζ := 0.01, μ₁ := 0.01, μ₂ := 0.02 } := by
  rw [CapsulePendulum.toNondim_def, CapsulePendulum.naturalFreq_def, oscillatoryCase2Pendulum_def]
  ext <;> simp <;> norm_num
/-- Concrete dimensional system realizing the high-excitation rotatory resonance regime. -/
def rotatoryPendulum : CapsulePendulum where
  M := 99; m := 1; l := 1; g := 1; A₀ := 2; Ω := 2; lam₁ := 1; lam₂ := 2; c := 1
theorem rotatoryPendulum_def : rotatoryPendulum =
    { M := 99, m := 1, l := 1, g := 1, A₀ := 2, Ω := 2, lam₁ := 1, lam₂ := 2, c := 1 } := by rfl
theorem rotatoryPendulum_pos : 0 < rotatoryPendulum.M ∧
    0 < rotatoryPendulum.m ∧ 0 < rotatoryPendulum.l ∧ 0 < rotatoryPendulum.g ∧
    0 < rotatoryPendulum.A₀ ∧ 0 < rotatoryPendulum.Ω ∧
    0 < rotatoryPendulum.lam₁ ∧ rotatoryPendulum.lam₁ < rotatoryPendulum.lam₂ ∧
    0 < rotatoryPendulum.c := by rw [rotatoryPendulum_def]; norm_num
/-- Nondimensional image of `rotatoryPendulum`. -/
theorem rotatory_toNondim : rotatoryPendulum.toNondim =
    { ε := 0.01, ω := 2, A := 8, ζ := 1, μ₁ := 0.01, μ₂ := 0.02 } := by
  rw [CapsulePendulum.toNondim_def, CapsulePendulum.naturalFreq_def, rotatoryPendulum_def]
  ext <;> simp <;> norm_num
end DecoupledAndRegimes
end Papers.arxiv_2602_16277
end

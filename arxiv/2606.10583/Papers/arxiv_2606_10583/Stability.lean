module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishak Abassi, Nassim Ali Bouazzouni, Farah
   Ibelaiden, Nadir Farhi, "NOVA: Symbolic Regression Discovery of Interpretable Car-Following
   and Lane-Change Models with Driver Heterogeneity", arXiv:2606.10583 (v1),
   https://arxiv.org/abs/2606.10583v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10583.Models
public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.Complex.Norm

import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Asymptotic Stability and Newell–Bando String-Stability Cutoff of the NOVA Rank-4 Law

Formalizes Proposition 1 (`\label{sec:wave}`, lines 1236–1269) of Abassi, Bouazzouni,
Ibelaiden, and Farhi (`arXiv:2606.10583v1`):

1. **Equilibrium time headway**: setting $a = 0$ at $\Delta v = 0$ in the Rank-4 law
   $a = \beta_0 + \beta_1 \tanh(\Delta v) + \beta_2 \, \mathrm{THW}$ yields
   $\mathrm{THW}^* = -\beta_0 / \beta_2$ (`234 / 97 ≈ 2.412` s for the fitted parameters).
2. **Linearized feedback gains**: computing exact derivatives via
   `Real.hasDerivAt_tanh` and $\mathrm{sech}^2(0) = 1$ gives $c_1 = \beta_1$ and
   $c_2 = \beta_2 / v^*$ (together with the velocity-headway partial derivative $-\beta_2 g / v^2$).
3. **Local asymptotic stability**: via `ODE.forall_re_neg_of_quadratic_iff` and
   `ODE.forall_re_neg_of_charpoly_finTwo_iff` (`PaperLib.Analysis.ODE.PlanarStability`), every
   root of the characteristic polynomial $\lambda^2 + c_1 \lambda + c_2 = 0$ has strictly negative
   real part whenever $c_1 > 0$ and $c_2 > 0$, with two real negative roots
   $\lambda_1 \in (-1.2558, -1.2556)$ and $\lambda_2 \in (-0.0104, -0.0102)$ at the paper's
   parameters.
4. **Newell–Bando transfer function and string-stability cutoff**:
   for $H(s) = (c_1 s + c_2) / (s^2 + c_1 s + c_2)$ with $c_1, c_2 > 0$ and $\omega > 0$,
   $\|H(i\omega)\| \le 1 \iff \sqrt{2 c_2} \le \omega$, so perturbations of period
   $T = 2\pi / \omega > T_c = 2\pi / \sqrt{2 c_2} \approx 39.07$ s are string-unstable
   ($\|H(i \cdot 2\pi/90)\| \in (1.0064, 1.0066)$ at $T = 90$ s).

## Main declarations

- `equilibriumTHW`, `rank4Accel_eq_zero_iff`, `nova_equilibriumTHW_bounds`: equilibrium time
  headway and exact interval bounds for $(\beta_0, \beta_2) = (-0.468, 0.194)$.
- `sechSq`, `sechSq_zero`, `hasDerivAt_rank4Accel_leaderVel`, `hasDerivAt_rank4Accel_gap`,
  `hasDerivAt_rank4Accel_egoVel`, `nova_feedback_gains`: exact partial derivatives of `rank4Accel`
  and linearized feedback gains.
- `rank4StateMatrix`, `rank4_locally_asymptotically_stable`, `rank4_nova_real_roots_bounds`:
  Hurwitz stability of the linearized Rank-4 model and numerical root isolation.
- `newellBandoTransfer`, `normSq_newellBandoTransfer_I_mul`, `norm_newellBandoTransfer_le_one_iff`,
  `one_lt_norm_newellBandoTransfer_period`, `nova_cutoff_and_phantom_jam_bounds`,
  `proposition_1_rank4_stability`: Newell–Bando transfer function,
  exact frequency/period string-stability threshold, and complete Proposition 1.

## Source correspondence

- `main.tex` (v1), Section 4.10, Proposition 1
  and Eqs.–.

## Formalization Notes

See `Papers/arxiv_2606_10583/Errata.lean` and `README.md#formalization-notes` for the velocity
partial derivative
$-\beta_2 g^* / (v^*)^2 = -c_2 \mathrm{THW}^*$ omitted when passing from Eq.
to $\delta a_n = c_1 \delta(\Delta v_n) + c_2 \delta(\mathrm{gap}_n)$ in Proposition 1's proof.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_10583

/-! ### 1. Equilibrium Time Headway -/

/-- Equilibrium time headway $\mathrm{THW}^* = -\beta_0 / \beta_2$ obtained by setting
$a = 0$ at $\Delta v = 0$ in `rank4Accel`, guarded by $\beta_2 \ne 0$. -/
def equilibriumTHW (β₀ β₂ : ℝ) : ℝ := -β₀ / β₂

/-- Evaluation formula for `equilibriumTHW`. -/
@[simp] lemma equilibriumTHW_apply (β₀ β₂ : ℝ) :
    equilibriumTHW β₀ β₂ = -β₀ / β₂ := by
  unfold equilibriumTHW; rfl

/-- When $\beta_0 < 0$ and $\beta_2 > 0$, the equilibrium time headway is strictly positive. -/
theorem equilibriumTHW_pos {β₀ β₂ : ℝ} (hβ₀ : β₀ < 0) (hβ₂ : 0 < β₂) :
    0 < equilibriumTHW β₀ β₂ :=
  div_pos (neg_pos.mpr hβ₀) hβ₂

/-- At zero relative velocity $\Delta v = 0$ with $\beta_2 \ne 0$, the Rank-4 acceleration vanishes
if and only if $\mathrm{THW} = \mathrm{THW}^* = -\beta_0 / \beta_2$. -/
theorem rank4Accel_eq_zero_iff {β₀ β₁ β₂ v gap : ℝ} (hβ₂ : β₂ ≠ 0) :
    rank4Accel β₀ β₁ β₂ 0 v gap = 0 ↔ timeHeadway gap v = equilibriumTHW β₀ β₂ := by
  rw [rank4Accel_apply, timeHeadway_apply, equilibriumTHW_apply, Real.tanh_zero, mul_zero,
    add_zero]
  constructor
  · intro h
    have hmul : β₂ * (gap / v) = -β₀ := by linarith
    exact (eq_div_iff_mul_eq hβ₂).mpr (by linarith)
  · intro h
    rw [h, mul_div_cancel₀ _ hβ₂]
    ring

/-- For the fitted NOVA Rank-4 parameters $(\beta_0, \beta_2) = (-0.468, 0.194)$,
$\mathrm{THW}^* = 234 / 97 \in (2.41, 2.42)$ s. -/
theorem nova_equilibriumTHW_bounds :
    equilibriumTHW (-0.468) 0.194 = 234 / 97 ∧
      2.41 < equilibriumTHW (-0.468) 0.194 ∧ equilibriumTHW (-0.468) 0.194 < 2.42 := by
  rw [equilibriumTHW_apply]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ### 2. Exact Derivatives and Linearized Feedback Gains -/

/-- Hyperbolic secant squared $\mathrm{sech}^2(x) = 1 / \cosh^2(x)$ (`Section 4.10`). -/
def sechSq (x : ℝ) : ℝ := 1 / Real.cosh x ^ 2

/-- Evaluation formula for `sechSq`. -/
@[simp] lemma sechSq_apply (x : ℝ) : sechSq x = 1 / Real.cosh x ^ 2 := by
  unfold sechSq; rfl

/-- At $x = 0$, $\mathrm{sech}^2(0) = 1$. -/
theorem sechSq_zero : sechSq 0 = 1 := by
  simp [sechSq_apply]

/-- Derivative of `rank4Accel` with respect to leader velocity $v_l$ at equilibrium $v_l = v$
equals $c_1 = \beta_1 \, \mathrm{sech}^2(0) = \beta_1$. -/
theorem hasDerivAt_rank4Accel_leaderVel (β₀ β₁ β₂ v gap : ℝ) :
    HasDerivAt (fun vL ↦ rank4Accel β₀ β₁ β₂ (relativeVelocity vL v) v gap)
      (β₁ * sechSq 0) v := by
  have hrel : HasDerivAt (fun vL ↦ vL - v) 1 v := (hasDerivAt_id v).sub_const v
  have htanh : HasDerivAt (fun vL ↦ Real.tanh (vL - v)) (sechSq (v - v) * 1) v := by
    have hc := HasDerivAt.comp (h₂ := Real.tanh) (h := fun vL ↦ vL - v) v
      (Real.hasDerivAt_tanh (v - v)) hrel
    simpa [Function.comp_def, sechSq_apply] using hc
  have hmul := ((htanh.const_mul β₁).const_add β₀).add_const (β₂ * (gap / v))
  convert hmul using 1
  · ext vL; simp [rank4Accel_apply, relativeVelocity_apply]
  · simp

/-- Derivative of `rank4Accel` with respect to longitudinal gap $g$ equals
$c_2 = \beta_2 / v$. -/
theorem hasDerivAt_rank4Accel_gap (β₀ β₁ β₂ dv v gap : ℝ) :
    HasDerivAt (fun g ↦ rank4Accel β₀ β₁ β₂ dv v g) (β₂ / v) gap := by
  have hdiv : HasDerivAt (fun g ↦ g / v) (1 / v) gap := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id gap).mul_const v⁻¹
  have hmul := (hdiv.const_mul β₂).const_add (β₀ + β₁ * Real.tanh dv)
  convert hmul using 1
  · ext g; simp [rank4Accel_apply]
  · ring

/-- Exact derivative of `rank4Accel` with respect to ego velocity $v$ at equilibrium $v_l = v$
(guarded by $v \ne 0$):
$\frac{\partial a}{\partial v} = -\beta_1 \, \mathrm{sech}^2(0) - \beta_2 g / v^2$. -/
theorem hasDerivAt_rank4Accel_egoVel (β₀ β₁ β₂ : ℝ) {v : ℝ} (hv : v ≠ 0) (gap : ℝ) :
    HasDerivAt (fun vE ↦ rank4Accel β₀ β₁ β₂ (relativeVelocity v vE) vE gap)
      (-β₁ * sechSq 0 - β₂ * gap / v ^ 2) v := by
  have hrel : HasDerivAt (fun vE ↦ v - vE) (-1) v := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id v).neg.const_add v
  have htanh : HasDerivAt (fun vE ↦ Real.tanh (v - vE)) (sechSq (v - v) * (-1)) v := by
    have hc := HasDerivAt.comp (h₂ := Real.tanh) (h := fun vE ↦ v - vE) v
      (Real.hasDerivAt_tanh (v - v)) hrel
    simpa [Function.comp_def, sechSq_apply] using hc
  have hinv : HasDerivAt (fun vE ↦ vE⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv
  have hthw : HasDerivAt (fun vE ↦ gap / vE) (gap * -(v ^ 2)⁻¹) v := by
    simpa [div_eq_mul_inv] using hinv.const_mul gap
  have hsum := ((htanh.const_mul β₁).const_add β₀).add (hthw.const_mul β₂)
  convert hsum using 1
  · ext vE; simp [rank4Accel_apply, relativeVelocity_apply]
  · simp only [sub_self]
    ring

/-- Linearized feedback gains at the paper's equilibrium $v^* = 15$ m/s:
$c_1 = 1.266$ and $c_2 = 0.194 / 15 = 97 / 7500 \in (0.01293, 0.01294)$. -/
theorem nova_feedback_gains :
    1.266 * sechSq 0 = 1.266 ∧ (0.194 : ℝ) / 15 = 97 / 7500 ∧
      (0.01293 : ℝ) < 0.194 / 15 ∧ (0.194 : ℝ) / 15 < 0.01294 := by
  refine ⟨by simp, by norm_num, by norm_num, by norm_num⟩

/-! ### 3. Local Asymptotic Stability of the Linearized Rank-4 System -/

/-- Planar state matrix `[[0, -1], [c₂, -c₁]]` of the linearized car-following system
$\delta \dot{g}_n = -\delta v_n$, $\delta \dot{v}_n = c_2 \, \delta g_n - c_1 \, \delta v_n$. -/
def rank4StateMatrix (c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => c₂
    | 1, 1 => -c₁

/-- Trace and determinant of `rank4StateMatrix c₁ c₂`. -/
lemma trace_rank4StateMatrix (c₁ c₂ : ℝ) :
    (rank4StateMatrix c₁ c₂).trace = -c₁ := by
  simp [Matrix.trace_fin_two, rank4StateMatrix]

lemma det_rank4StateMatrix (c₁ c₂ : ℝ) :
    (rank4StateMatrix c₁ c₂).det = c₂ := by
  simp [Matrix.det_fin_two, rank4StateMatrix]

/-- **Local asymptotic stability** (`Proposition 1`, lines 1255–1257): for any positive
feedback gains $c_1 > 0$ and $c_2 > 0$, every complex root $\lambda \in \mathbb{C}$ of the
characteristic polynomial $\lambda^2 + c_1 \lambda + c_2 = 0$ (equivalently, every eigenvalue of
`rank4StateMatrix c₁ c₂`) satisfies $\mathrm{Re}(\lambda) < 0$. -/
theorem rank4_locally_asymptotically_stable {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∀ μ : ℂ, μ ^ 2 + (c₁ : ℂ) * μ + (c₂ : ℂ) = 0 → μ.re < 0) ∧
      (∀ μ : ℂ, ((rank4StateMatrix c₁ c₂).map Complex.ofReal).charpoly.eval μ = 0 →
        μ.re < 0) := by
  refine ⟨(ODE.forall_re_neg_of_quadratic_iff c₁ c₂).mpr ⟨hc₁, hc₂⟩, ?_⟩
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, trace_rank4StateMatrix, det_rank4StateMatrix]
  exact ⟨neg_lt_zero.mpr hc₁, hc₂⟩

/-- At the paper's parameters $(c_1, c_2) = (1.266, 97 / 7500)$, the characteristic quadratic
$\lambda^2 + c_1 \lambda + c_2 = 0$ has two distinct real negative roots
$\lambda_2 \in (-1.2558, -1.2556)$ and $\lambda_1 \in (-0.0104, -0.0102)$. -/
theorem rank4_nova_real_roots_bounds :
    ∃ r₁ r₂ : ℝ,
      r₁ ^ 2 + 1.266 * r₁ + (97 / 7500 : ℝ) = 0 ∧
      r₂ ^ 2 + 1.266 * r₂ + (97 / 7500 : ℝ) = 0 ∧
      -1.2558 < r₁ ∧ r₁ < -1.2556 ∧
      -0.0104 < r₂ ∧ r₂ < -0.0102 := by
  have hdisc_nn : (0 : ℝ) ≤ 1.266 ^ 2 - 4 * (97 / 7500) := by norm_num
  set s : ℝ := Real.sqrt (1.266 ^ 2 - 4 * (97 / 7500))
  have hs_sq : s ^ 2 = 1.266 ^ 2 - 4 * (97 / 7500) := Real.sq_sqrt hdisc_nn
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_lo : 1.2453 < s := by
    nlinarith [show (1.2453 : ℝ) ^ 2 < s ^ 2 by rw [hs_sq]; norm_num]
  have hs_hi : s < 1.2455 := by
    nlinarith [show s ^ 2 < (1.2455 : ℝ) ^ 2 by rw [hs_sq]; norm_num]
  refine ⟨(-1.266 - s) / 2, (-1.266 + s) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : ℝ) * hs_sq
  · linear_combination (1 / 4 : ℝ) * hs_sq
  · linarith
  · linarith
  · linarith
  · linarith

/-! ### 4. Newell–Bando Transfer Function and String-Stability Cutoff -/

/-- Newell–Bando car-following velocity transfer function:
$H(s) = (c_1 s + c_2) / (s^2 + c_1 s + c_2)$. -/
def newellBandoTransfer (c₁ c₂ : ℝ) (s : ℂ) : ℂ :=
  ((c₁ : ℂ) * s + (c₂ : ℂ)) / (s ^ 2 + (c₁ : ℂ) * s + (c₂ : ℂ))

/-- Evaluation formula for `newellBandoTransfer`. -/
lemma newellBandoTransfer_apply (c₁ c₂ : ℝ) (s : ℂ) :
    newellBandoTransfer c₁ c₂ s =
      ((c₁ : ℂ) * s + (c₂ : ℂ)) / (s ^ 2 + (c₁ : ℂ) * s + (c₂ : ℂ)) := by
  unfold newellBandoTransfer; rfl

/-- On the imaginary axis $s = i \omega$ with $c_1 > 0$ and $c_2 > 0$, the denominator
$(i\omega)^2 + c_1 (i\omega) + c_2$ is strictly positive in squared modulus. -/
lemma newellBandoTransfer_denom_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ω : ℝ) :
    0 < (c₂ - ω ^ 2) ^ 2 + c₁ ^ 2 * ω ^ 2 := by
  by_cases hω : ω = 0
  · subst hω
    have h0 : (c₂ - (0 : ℝ) ^ 2) ^ 2 + c₁ ^ 2 * 0 ^ 2 = c₂ ^ 2 := by ring
    rw [h0]
    positivity
  · have h1 : 0 ≤ (c₂ - ω ^ 2) ^ 2 := sq_nonneg _
    have h2 : 0 < c₁ ^ 2 * ω ^ 2 := mul_pos (sq_pos_of_pos hc₁) (sq_pos_of_ne_zero hω)
    linarith

/-- Exact squared-modulus identity along the imaginary axis $s = i\omega$:
$\|H(i\omega)\|^2 = (c_2^2 + c_1^2 \omega^2) / ((c_2 - \omega^2)^2 + c_1^2 \omega^2)$. -/
theorem normSq_newellBandoTransfer_I_mul (c₁ c₂ ω : ℝ) :
    ‖newellBandoTransfer c₁ c₂ (Complex.I * (ω : ℂ))‖ ^ 2 =
      (c₂ ^ 2 + c₁ ^ 2 * ω ^ 2) / ((c₂ - ω ^ 2) ^ 2 + c₁ ^ 2 * ω ^ 2) := by
  rw [newellBandoTransfer_apply, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
  have hnum : Complex.normSq ((c₁ : ℂ) * (Complex.I * (ω : ℂ)) + (c₂ : ℂ)) =
      c₂ ^ 2 + c₁ ^ 2 * ω ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hden : Complex.normSq ((Complex.I * (ω : ℂ)) ^ 2 +
      (c₁ : ℂ) * (Complex.I * (ω : ℂ)) + (c₂ : ℂ)) =
      (c₂ - ω ^ 2) ^ 2 + c₁ ^ 2 * ω ^ 2 := by
    simp [sq, Complex.normSq_apply]
    ring
  rw [hnum, hden]

/-- **String-stability frequency criterion** (`Proposition 1`, lines 1263–1265):
for $c_1 > 0$, $c_2 > 0$, and $\omega > 0$,
$\|H(i\omega)\| \le 1 \iff \omega \ge \omega_c = \sqrt{2 c_2}$. -/
theorem norm_newellBandoTransfer_le_one_iff {c₁ c₂ ω : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hω : 0 < ω) :
    ‖newellBandoTransfer c₁ c₂ (Complex.I * (ω : ℂ))‖ ≤ 1 ↔
      Real.sqrt (2 * c₂) ≤ ω := by
  have hnorm_nn : 0 ≤ ‖newellBandoTransfer c₁ c₂ (Complex.I * (ω : ℂ))‖ := norm_nonneg _
  have hden_pos : 0 < (c₂ - ω ^ 2) ^ 2 + c₁ ^ 2 * ω ^ 2 :=
    newellBandoTransfer_denom_pos hc₁ hc₂ ω
  have hsq_iff : ‖newellBandoTransfer c₁ c₂ (Complex.I * (ω : ℂ))‖ ≤ 1 ↔
      ‖newellBandoTransfer c₁ c₂ (Complex.I * (ω : ℂ))‖ ^ 2 ≤ 1 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq_iff, normSq_newellBandoTransfer_I_mul, div_le_one hden_pos]
  have hsq_exp : (c₂ - ω ^ 2) ^ 2 = c₂ ^ 2 - 2 * c₂ * ω ^ 2 + ω ^ 2 * ω ^ 2 := by ring
  have halg : c₂ ^ 2 + c₁ ^ 2 * ω ^ 2 ≤ (c₂ - ω ^ 2) ^ 2 + c₁ ^ 2 * ω ^ 2 ↔
      2 * c₂ ≤ ω ^ 2 := by
    constructor
    · intro h
      have h1 : 0 ≤ ω ^ 2 * (ω ^ 2 - 2 * c₂) := by linarith
      have h2 : 0 ≤ ω ^ 2 - 2 * c₂ := nonneg_of_mul_nonneg_right h1 (sq_pos_of_pos hω)
      linarith
    · intro h
      have h1 : 0 ≤ ω ^ 2 * (ω ^ 2 - 2 * c₂) :=
        mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr h)
      linarith
  rw [halg]
  constructor
  · intro h
    calc Real.sqrt (2 * c₂) ≤ Real.sqrt (ω ^ 2) := Real.sqrt_le_sqrt h
      _ = ω := Real.sqrt_sq hω.le
  · intro h
    calc 2 * c₂ = (Real.sqrt (2 * c₂)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ ω ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * c₂)]

/-- **String-instability period criterion** (`Proposition 1`, lines 1239–1240 & 1265):
for $c_1 > 0$, $c_2 > 0$, and $T > 0$, perturbations with period $T > T_c = 2\pi / \sqrt{2 c_2}$
satisfy $\|H(i \cdot 2\pi / T)\| > 1$. -/
theorem one_lt_norm_newellBandoTransfer_period {c₁ c₂ T : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hT : 0 < T) :
    2 * Real.pi / Real.sqrt (2 * c₂) < T →
      1 < ‖newellBandoTransfer c₁ c₂ (Complex.I * ((2 * Real.pi / T : ℝ) : ℂ))‖ := by
  intro hper
  have hwc_pos : 0 < Real.sqrt (2 * c₂) := Real.sqrt_pos.mpr (by positivity)
  have hω_pos : 0 < 2 * Real.pi / T := div_pos (by positivity) hT
  rw [← not_le, norm_newellBandoTransfer_le_one_iff hc₁ hc₂ hω_pos, not_le]
  rw [div_lt_iff₀ hwc_pos] at hper
  exact (div_lt_iff₀ hT).mpr (by linarith)

/-- Numerical cutoff and phantom-jam amplification bounds at the paper's parameters
$(c_1, c_2) = (1.266, 97 / 7500)$ (`Section 4.10`):
- $\omega_c = \sqrt{2 c_2} \in (0.1608, 0.1609)$ rad/s,
- $T_c = 2\pi / \omega_c \in (39.0, 39.1)$ s,
- At $T = 90$ s, $\|H(i \cdot 2\pi / 90)\| \in (1.0064, 1.0066)$. -/
theorem nova_cutoff_and_phantom_jam_bounds :
    let c₁ : ℝ := 1.266
    let c₂ : ℝ := 97 / 7500
    0.1608 < Real.sqrt (2 * c₂) ∧ Real.sqrt (2 * c₂) < 0.1609 ∧
      39.0 < 2 * Real.pi / Real.sqrt (2 * c₂) ∧ 2 * Real.pi / Real.sqrt (2 * c₂) < 39.1 ∧
      1.0064 < ‖newellBandoTransfer c₁ c₂ (Complex.I * ((2 * Real.pi / 90 : ℝ) : ℂ))‖ ∧
      ‖newellBandoTransfer c₁ c₂ (Complex.I * ((2 * Real.pi / 90 : ℝ) : ℂ))‖ < 1.0066 := by
  dsimp only
  have hwc_pos : (0 : ℝ) < Real.sqrt (2 * (97 / 7500)) := Real.sqrt_pos.mpr (by norm_num)
  have hwc_sq : (Real.sqrt (2 * (97 / 7500))) ^ 2 = 2 * (97 / 7500) :=
    Real.sq_sqrt (by norm_num)
  have hwc_lo : (0.1608 : ℝ) < Real.sqrt (2 * (97 / 7500)) := by
    nlinarith [show (0.1608 : ℝ) ^ 2 < (Real.sqrt (2 * (97 / 7500))) ^ 2 by rw [hwc_sq]; norm_num]
  have hwc_hi : Real.sqrt (2 * (97 / 7500)) < 0.1609 := by
    nlinarith [show (Real.sqrt (2 * (97 / 7500))) ^ 2 < (0.1609 : ℝ) ^ 2 by rw [hwc_sq]; norm_num]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hTc_lo : 39.0 < 2 * Real.pi / Real.sqrt (2 * (97 / 7500)) := by
    rw [lt_div_iff₀ hwc_pos]; nlinarith
  have hTc_hi : 2 * Real.pi / Real.sqrt (2 * (97 / 7500)) < 39.1 := by
    rw [div_lt_iff₀ hwc_pos]; nlinarith
  set ω : ℝ := 2 * Real.pi / 90
  have hω_lo : (0.069813 : ℝ) < ω := by dsimp [ω]; linarith
  have hω_hi : ω < 0.069814 := by dsimp [ω]; linarith
  have hω_sq_lo : (0.069813 : ℝ) ^ 2 < ω ^ 2 := by nlinarith
  have hω_sq_hi : ω ^ 2 < (0.069814 : ℝ) ^ 2 := by nlinarith
  have hH_sq := normSq_newellBandoTransfer_I_mul 1.266 (97 / 7500) ω
  have hden_pos : 0 < ((97 / 7500 : ℝ) - ω ^ 2) ^ 2 + 1.266 ^ 2 * ω ^ 2 :=
    newellBandoTransfer_denom_pos (by norm_num) (by norm_num) ω
  have hH_nn : 0 ≤ ‖newellBandoTransfer 1.266 (97 / 7500) (Complex.I * (ω : ℂ))‖ :=
    norm_nonneg _
  have hH_sq_lo : (1.0064 : ℝ) ^ 2 <
      ‖newellBandoTransfer 1.266 (97 / 7500) (Complex.I * (ω : ℂ))‖ ^ 2 := by
    rw [hH_sq, lt_div_iff₀ hden_pos]
    have h1 : ((97 / 7500 : ℝ) - ω ^ 2) ^ 2 =
        (97 / 7500 : ℝ) ^ 2 - 2 * (97 / 7500) * ω ^ 2 + (ω ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (ω ^ 2 - (0.069813 : ℝ) ^ 2)]
  have hH_sq_hi :
      ‖newellBandoTransfer 1.266 (97 / 7500) (Complex.I * (ω : ℂ))‖ ^ 2 < (1.0066 : ℝ) ^ 2 := by
    rw [hH_sq, div_lt_iff₀ hden_pos]
    have h1 : ((97 / 7500 : ℝ) - ω ^ 2) ^ 2 =
        (97 / 7500 : ℝ) ^ 2 - 2 * (97 / 7500) * ω ^ 2 + (ω ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg ((0.069814 : ℝ) ^ 2 - ω ^ 2)]
  refine ⟨hwc_lo, hwc_hi, hTc_lo, hTc_hi, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **Proposition 1 (`\label{sec:wave}`, lines 1236–1269)**:
For the NOVA Rank-4 car-following law
$a = \beta_0 + \beta_1 \tanh(\Delta v) + \beta_2 \, \mathrm{THW}$
with $\beta_0 < 0$, $\beta_1 > 0$, $\beta_2 > 0$, and equilibrium speed $v^* > 0$, setting
$c_1 = \beta_1$ and $c_2 = \beta_2 / v^*$:
1. The equilibrium time headway $\mathrm{THW}^* = -\beta_0 / \beta_2$ is strictly positive and
   satisfies `rank4Accel β₀ β₁ β₂ 0 v* (v* * THW*) = 0`.
2. The linearized system with gains $(c_1, c_2)$ is locally asymptotically stable: every root of
   $\lambda^2 + c_1 \lambda + c_2 = 0$ has $\mathrm{Re}(\lambda) < 0$.
3. The Newell–Bando transfer function $H(s) = (c_1 s + c_2)/(s^2 + c_1 s + c_2)$ is string-stable
   at frequency $\omega > 0$ iff $\omega \ge \sqrt{2 c_2}$, and string-unstable for periods
   $T > T_c = 2\pi / \sqrt{2 c_2}$ (with $T_c \in (39.0, 39.1)$ s at the fitted parameters). -/
theorem proposition_1_rank4_stability {β₀ β₁ β₂ vStar : ℝ}
    (hβ₀ : β₀ < 0) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hv : 0 < vStar) :
    let c₁ := β₁
    let c₂ := β₂ / vStar
    0 < equilibriumTHW β₀ β₂ ∧
      rank4Accel β₀ β₁ β₂ 0 vStar (vStar * equilibriumTHW β₀ β₂) = 0 ∧
      (∀ μ : ℂ, μ ^ 2 + (c₁ : ℂ) * μ + (c₂ : ℂ) = 0 → μ.re < 0) ∧
      (∀ ω : ℝ, 0 < ω →
        (‖newellBandoTransfer c₁ c₂ (Complex.I * (ω : ℂ))‖ ≤ 1 ↔ Real.sqrt (2 * c₂) ≤ ω)) ∧
      (∀ T : ℝ, 0 < T → 2 * Real.pi / Real.sqrt (2 * c₂) < T →
        1 < ‖newellBandoTransfer c₁ c₂ (Complex.I * ((2 * Real.pi / T : ℝ) : ℂ))‖) := by
  dsimp only
  have hc₂ : 0 < β₂ / vStar := div_pos hβ₂ hv
  refine ⟨equilibriumTHW_pos hβ₀ hβ₂, ?_, ?_, ?_, ?_⟩
  · rw [rank4Accel_eq_zero_iff hβ₂.ne', timeHeadway_apply, mul_div_cancel_left₀ _ hv.ne']
  · exact (rank4_locally_asymptotically_stable hβ₁ hc₂).1
  · intro ω hω
    exact norm_newellBandoTransfer_le_one_iff hβ₁ hc₂ hω
  · intro T hT hper
    exact one_lt_norm_newellBandoTransfer_period hβ₁ hc₂ hT hper

end Papers.arxiv_2606_10583

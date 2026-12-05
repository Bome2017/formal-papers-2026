module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Watkins, Gene Chen, "A Canonical
   Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System", arXiv:2609.14747 (v1),
   https://arxiv.org/abs/2609.14747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14747.RotatedHamiltonian
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `\pi/4`-Rotated Lotka-Volterra Lagrangian and Euler-Lagrange Equation

Formalizes the rotated Lagrangian $L_{\mathrm{LV}}''$ and its Euler-Lagrange equation (Eqs. 37–39)
in Section 5.3 of Dima Watkins and Gene Chen, *"A Canonical Lagrangian Formulation of the
Two-Dimensional Lotka-Volterra System"* (`arXiv:2609.14747v1`):
1. Inverted canonical momentum $p(q, \dot{q})$, rotated Lagrangian $L_{\mathrm{LV}}''$
   (Eq. 38, with linear potential denominator repaired to $\sqrt{2}$), and positivity of its
   velocity Hessian $2 / (\sqrt{2}\dot{q} + \alpha + \gamma)$.
2. Equivalence with the repaired second-order Euler-Lagrange equation with $\tanh$ damping
   coefficient (Eq. 39) along genuine Lotka-Volterra trajectories.
3. Explicit counterexamples documenting the denominator and factor discrepancies in Eqs. (38) and
   (39) of `arXiv:2609.14747v1`.

## Main declarations

- `Papers.«arxiv-2609.14747».lvRotatedMomentumOfVel` and
  `Papers.«arxiv-2609.14747».lvRotatedLagrangian`: inverted rotated momentum $p(q, \dot{q})$
  and rotated Lagrangian $L_{\mathrm{LV}}''$.
- `Papers.«arxiv-2609.14747».lvRotatedLagrangian_eq_legendreTransform`: exact Legendre-transform
  derivation of $L_{\mathrm{LV}}''$ from $H_{\mathrm{LV}}''$.
- `Papers.«arxiv-2609.14747».lvRotatedLagrangian_velocityHessian`: positive velocity Hessian
  $2 / (\sqrt{2}\dot{q} + \alpha + \gamma)$ of $L_{\mathrm{LV}}''$.
- `Papers.«arxiv-2609.14747».eulerLagrange1D_lvRotatedLagrangian_eq_zero_iff` and
  `Papers.«arxiv-2609.14747».rotated_eulerLagrange_of_isLVSolution`: equivalence with
  the rotated second-order equation of motion (Eq. 39) along positive Lotka-Volterra solutions.
- `Papers.«arxiv-2609.14747».erratum_eq34_legendre_counterexample` and
  `Papers.«arxiv-2609.14747».erratum_eq35_factor_counterexample`: counterexamples documenting the
  denominator/factor discrepancies in Eqs. (38) and (39) of the source preprint.

## Source correspondence

- `main.tex`, Section 5.3 (`Rotated-Coordinates Transformation`),
  Eqs. (37)–(39) (`\label{eq:lv-lagrangian-complicated-form}`,
  `\label{eq:lv-lagrangian-complicated-eoms}`).
- Note on Eq. (38): In `main.tex` (`\label{eq:lv-lagrangian-complicated-form}`, Eq. 38), the linear
  potential term in $L_{\mathrm{LV}}''$ is printed as $-q(\gamma - \alpha)/2$ instead of
  $-q(\gamma - \alpha)/\sqrt{2}$ when computed via the Legendre transform of Eq. (34).
  See `lvRotatedLagrangian_eq_legendreTransform` and `erratum_eq34_legendre_counterexample`.
- Note on Eq. (39): In `main.tex` (`\label{eq:lv-lagrangian-complicated-eoms}`, Eq. 39),
  propagating the denominator `2` of Eq. (38) yields `(\gamma - \alpha)/\sqrt{2}` instead of
  `(\gamma - \alpha)` inside the bracket, causing Eq. (39) to fail along genuine Lotka-Volterra
  trajectories when `\alpha \ne \gamma`. See `rotated_eulerLagrange_of_isLVSolution` and
  `erratum_eq35_factor_counterexample`.
-/

public section

namespace Papers.arxiv_2609_14747

noncomputable section

private def rotExpDenom (β δ q : ℝ) : ℝ :=
  δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2)

private def rotExpDenomDeriv (β δ q : ℝ) : ℝ :=
  1 / Real.sqrt 2 * (β * Real.exp (q / Real.sqrt 2) - δ * Real.exp (-q / Real.sqrt 2))

private lemma rotExpDenom_pos {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (q : ℝ) :
    0 < rotExpDenom β δ q :=
  add_pos (mul_pos hδ (Real.exp_pos _)) (mul_pos hβ (Real.exp_pos _))

private lemma hasDerivAt_rotExpDenom (β δ q : ℝ) :
    HasDerivAt (rotExpDenom β δ) (rotExpDenomDeriv β δ q) q := by
  have ha : HasDerivAt (fun y : ℝ ↦ -y / Real.sqrt 2) (-1 / Real.sqrt 2) q := by
    simpa using (hasDerivAt_id q).neg.div_const (Real.sqrt 2)
  have hb : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt 2) (1 / Real.sqrt 2) q := by
    simpa using (hasDerivAt_id q).div_const (Real.sqrt 2)
  have h1 := (ha.exp.const_mul δ).fun_add (hb.exp.const_mul β)
  change HasDerivAt (fun y : ℝ ↦ δ * Real.exp (-y / Real.sqrt 2) +
    β * Real.exp (y / Real.sqrt 2)) _ q
  convert h1 using 1
  dsimp only [rotExpDenomDeriv]
  ring

/-! ### Rotated Momentum, Lagrangian, Hessian, and Euler-Lagrange Equation (Eqs. 37–39) -/

/-- Inverted canonical momentum in rotated coordinates:
`p(q, \dot{q}) = \sqrt{2} \ln\bigl[(\alpha + \gamma + \sqrt{2}\dot{q}) /
(\delta e^{-q/\sqrt{2}} + \beta e^{q/\sqrt{2}})\bigr]`. -/
@[expose] def lvRotatedMomentumOfVel (α β γ δ q v : ℝ) : ℝ :=
  Real.sqrt 2 *
    Real.log ((α + γ + Real.sqrt 2 * v) /
      (δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2)))

theorem lvRotatedMomentumOfVel_def (α β γ δ q v : ℝ) :
    lvRotatedMomentumOfVel α β γ δ q v =
      Real.sqrt 2 *
        Real.log ((α + γ + Real.sqrt 2 * v) /
          (δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2))) :=
  rfl

/-- Evaluating `\partial H_{\mathrm{LV}}'' / \partial p` at `p = p(q, \dot{q})` recovers
`\dot{q}` whenever `\delta, \beta > 0` and `\alpha + \gamma + \sqrt{2}\dot{q} > 0`. -/
theorem lvRotatedMomentumOfVel_rightInverse {α β γ δ q v : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hv : 0 < α + γ + Real.sqrt 2 * v) :
    1 / Real.sqrt 2 *
      (δ * Real.exp ((lvRotatedMomentumOfVel α β γ δ q v - q) / Real.sqrt 2) +
        β * Real.exp ((lvRotatedMomentumOfVel α β γ δ q v + q) / Real.sqrt 2) - γ - α) = v := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hden := rotExpDenom_pos hβ hδ q
  have hp : Real.exp (lvRotatedMomentumOfVel α β γ δ q v / Real.sqrt 2) =
      (α + γ + Real.sqrt 2 * v) / rotExpDenom β δ q := by
    rw [lvRotatedMomentumOfVel_def, mul_div_cancel_left₀ _ h2]
    change Real.exp (Real.log ((α + γ + Real.sqrt 2 * v) / rotExpDenom β δ q)) = _
    rw [Real.exp_log (div_pos hv hden)]
  have he1 : Real.exp ((lvRotatedMomentumOfVel α β γ δ q v - q) / Real.sqrt 2) =
      Real.exp (lvRotatedMomentumOfVel α β γ δ q v / Real.sqrt 2) *
        Real.exp (-q / Real.sqrt 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp ((lvRotatedMomentumOfVel α β γ δ q v + q) / Real.sqrt 2) =
      Real.exp (lvRotatedMomentumOfVel α β γ δ q v / Real.sqrt 2) *
        Real.exp (q / Real.sqrt 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he1, he2, hp]
  dsimp only [rotExpDenom] at hden ⊢
  have hden0 : δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2) ≠ 0 := hden.ne'
  field_simp
  ring

/-- Rotated-coordinates Lagrangian `L_{\mathrm{LV}}''` (Legendre transform of `H_{\mathrm{LV}}''`,
Eq. 38 repaired from denominator `2` to `\sqrt{2}`):
`L_{\mathrm{LV}}''(q, \dot{q}) = (\sqrt{2}\dot{q} + \alpha + \gamma)\bigl(\ln[(\sqrt{2}\dot{q} +
\alpha + \gamma)/(\delta e^{-q/\sqrt{2}} + \beta e^{q/\sqrt{2}})] - 1\bigr) -
q(\gamma - \alpha)/\sqrt{2}`. -/
@[expose] def lvRotatedLagrangian (α β γ δ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (Real.sqrt 2 * z.1 + α + γ) *
      (Real.log ((Real.sqrt 2 * z.1 + α + γ) /
        (δ * Real.exp (-z.2.1 / Real.sqrt 2) + β * Real.exp (z.2.1 / Real.sqrt 2))) - 1) -
    z.2.1 * ((γ - α) / Real.sqrt 2)

theorem lvRotatedLagrangian_apply (α β γ δ v q t : ℝ) :
    lvRotatedLagrangian α β γ δ (v, q, t) =
      (Real.sqrt 2 * v + α + γ) *
          (Real.log ((Real.sqrt 2 * v + α + γ) /
            (δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2))) - 1) -
        q * ((γ - α) / Real.sqrt 2) :=
  rfl

/-- Exact Legendre-transform identity: `L_{\mathrm{LV}}''` coincides with the one-dimensional
Legendre transform of `H_{\mathrm{LV}}''` using `p(q, \dot{q})` whenever `\beta, \delta > 0`
and `\sqrt{2}\dot{q} + \alpha + \gamma > 0`. -/
theorem lvRotatedLagrangian_eq_legendreTransform {α β γ δ q v t : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hv : 0 < Real.sqrt 2 * v + α + γ) :
    lvRotatedLagrangian α β γ δ (v, q, t) =
      legendreTransform1D (lvRotatedHamiltonian α β γ δ)
        (fun w u ↦ lvRotatedMomentumOfVel α β γ δ w u) q v := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hden := rotExpDenom_pos hβ hδ q
  have hv' : 0 < α + γ + Real.sqrt 2 * v := by linarith
  have hp : Real.exp (lvRotatedMomentumOfVel α β γ δ q v / Real.sqrt 2) =
      (α + γ + Real.sqrt 2 * v) / rotExpDenom β δ q := by
    rw [lvRotatedMomentumOfVel_def, mul_div_cancel_left₀ _ h2]
    change Real.exp (Real.log ((α + γ + Real.sqrt 2 * v) / rotExpDenom β δ q)) = _
    rw [Real.exp_log (div_pos hv' hden)]
  have he1 : Real.exp ((lvRotatedMomentumOfVel α β γ δ q v - q) / Real.sqrt 2) =
      Real.exp (lvRotatedMomentumOfVel α β γ δ q v / Real.sqrt 2) *
        Real.exp (-q / Real.sqrt 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp ((lvRotatedMomentumOfVel α β γ δ q v + q) / Real.sqrt 2) =
      Real.exp (lvRotatedMomentumOfVel α β γ δ q v / Real.sqrt 2) *
        Real.exp (q / Real.sqrt 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [lvRotatedLagrangian_apply, legendreTransform1D_def, lvRotatedHamiltonian_def,
    he1, he2, hp, lvRotatedMomentumOfVel_def]
  have harg : α + γ + Real.sqrt 2 * v = Real.sqrt 2 * v + α + γ := by ring
  rw [harg]
  dsimp only [rotExpDenom] at hden ⊢
  have hden0 : δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2) ≠ 0 := hden.ne'
  field_simp
  ring

/-- Counterexample showing that the un-repaired Eq. (38) in `main.tex` (with linear
term `- q(\gamma - \alpha)/2` instead of `- q(\gamma - \alpha)/\sqrt{2}`) differs from the
Legendre transform of `H_{\mathrm{LV}}''` whenever `\alpha \ne \gamma` and `q \ne 0`. -/
theorem erratum_eq34_legendre_counterexample :
    ∃ (α β γ δ q v : ℝ), 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      0 < Real.sqrt 2 * v + α + γ ∧
      let L_unrepaired : ℝ :=
        (Real.sqrt 2 * v + α + γ) *
            (Real.log ((Real.sqrt 2 * v + α + γ) /
              (δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2))) - 1) -
          q * ((γ - α) / 2)
      L_unrepaired ≠
        legendreTransform1D (lvRotatedHamiltonian α β γ δ)
          (fun w u ↦ lvRotatedMomentumOfVel α β γ δ w u) q v := by
  refine ⟨1, 1, 2, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  dsimp only
  rw [← lvRotatedLagrangian_eq_legendreTransform (α := 1) (β := 1) (γ := 2) (δ := 1)
    (t := 0) (by norm_num) (by norm_num) (by norm_num), lvRotatedLagrangian_apply]
  intro h
  have hdiff : (1 : ℝ) * ((2 - 1) / Real.sqrt 2) = 1 * ((2 - 1) / 2) := by linarith
  have hsq2 : Real.sqrt 2 = 2 := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp at hdiff
    linarith
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hsq2] at h2sq
  norm_num at h2sq

/-- Velocity derivative `\partial L_{\mathrm{LV}}'' / \partial \dot{q} = p(q, \dot{q})`. -/
theorem lagrangianVelDeriv_lvRotatedLagrangian {α β γ δ v q t : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hv : 0 < Real.sqrt 2 * v + α + γ) :
    TauCeti.lagrangianVelDeriv (lvRotatedLagrangian α β γ δ) v q t =
      lvRotatedMomentumOfVel α β γ δ q v := by
  rw [TauCeti.lagrangianVelDeriv_def]
  have hden := rotExpDenom_pos hβ hδ q
  have hlin : HasDerivAt (fun w : ℝ ↦ Real.sqrt 2 * w + α + γ)
      (Real.sqrt 2 * 1 + 0 + 0) v :=
    (((hasDerivAt_id v).const_mul (Real.sqrt 2)).fun_add (hasDerivAt_const v α)).fun_add
      (hasDerivAt_const v γ)
  have hdiv := hlin.div_const (rotExpDenom β δ q)
  have hlog := (hdiv.log (div_pos hv hden).ne').fun_sub (hasDerivAt_const v 1)
  have h1 := (hlin.mul hlog).fun_sub (hasDerivAt_const v (q * ((γ - α) / Real.sqrt 2)))
  change deriv (fun w : ℝ ↦ (Real.sqrt 2 * w + α + γ) *
      (Real.log ((Real.sqrt 2 * w + α + γ) / rotExpDenom β δ q) - 1) -
    q * ((γ - α) / Real.sqrt 2)) v = _
  convert h1.deriv using 1
  rw [lvRotatedMomentumOfVel_def]
  have harg : α + γ + Real.sqrt 2 * v = Real.sqrt 2 * v + α + γ := by ring
  rw [harg]
  dsimp only [rotExpDenom] at hden ⊢
  have hv0 : Real.sqrt 2 * v + α + γ ≠ 0 := hv.ne'
  have hden0 : δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2) ≠ 0 := hden.ne'
  field_simp
  ring

/-- Non-vanishing velocity Hessian `\partial^2 L_{\mathrm{LV}}'' / \partial \dot{q}^2 =
2 / (\sqrt{2}\dot{q} + \alpha + \gamma)` confirming invertibility of the rotated Legendre
transform on `\sqrt{2}\dot{q} + \alpha + \gamma > 0`. -/
theorem lvRotatedLagrangian_velocityHessian {α β γ δ v q t : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hv : 0 < Real.sqrt 2 * v + α + γ) :
    deriv (fun w ↦ TauCeti.lagrangianVelDeriv (lvRotatedLagrangian α β γ δ) w q t) v =
      2 / (Real.sqrt 2 * v + α + γ) := by
  have hev : (fun w ↦ TauCeti.lagrangianVelDeriv (lvRotatedLagrangian α β γ δ) w q t) =ᶠ[nhds v]
      (fun w ↦ lvRotatedMomentumOfVel α β γ δ q w) := by
    have hopen : IsOpen {w : ℝ | 0 < Real.sqrt 2 * w + α + γ} :=
      isOpen_lt continuous_const
        ((continuous_const.mul continuous_id).fun_add continuous_const |>.fun_add continuous_const)
    filter_upwards [hopen.mem_nhds hv] with w hw
    exact lagrangianVelDeriv_lvRotatedLagrangian hβ hδ hw
  rw [hev.deriv_eq]
  have hden := rotExpDenom_pos hβ hδ q
  have hlin : HasDerivAt (fun w : ℝ ↦ α + γ + Real.sqrt 2 * w)
      (0 + 0 + Real.sqrt 2 * 1) v :=
    ((hasDerivAt_const v α).fun_add (hasDerivAt_const v γ)).fun_add
      ((hasDerivAt_id v).const_mul (Real.sqrt 2))
  have hv' : 0 < α + γ + Real.sqrt 2 * v := by linarith
  have hd : HasDerivAt (lvRotatedMomentumOfVel α β γ δ q)
      (Real.sqrt 2 * (((0 + 0 + Real.sqrt 2 * 1) / rotExpDenom β δ q) /
        ((α + γ + Real.sqrt 2 * v) / rotExpDenom β δ q))) v :=
    ((hlin.div_const (rotExpDenom β δ q)).log (div_pos hv' hden).ne').const_mul (Real.sqrt 2)
  rw [hd.deriv]
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2sq]
  have hden0 : rotExpDenom β δ q ≠ 0 := hden.ne'
  have hv0 : Real.sqrt 2 * v + α + γ ≠ 0 := hv.ne'
  have hv0' : α + γ + Real.sqrt 2 * v ≠ 0 := hv'.ne'
  field_simp
  ring_nf
  rw [h2pow3, h2sq]
  ring

/-- Hyperbolic-tangent identity
`\tanh(q/\sqrt{2} + \frac{1}{2}\ln(\beta/\delta)) =
(\beta e^{q/\sqrt{2}} - \delta e^{-q/\sqrt{2}}) /
(\beta e^{q/\sqrt{2}} + \delta e^{-q/\sqrt{2}})` for `\beta, \delta > 0`. -/
theorem tanh_rotated_shift_eq {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (q : ℝ) :
    Real.tanh (q / Real.sqrt 2 + 1 / 2 * Real.log (β / δ)) =
      (β * Real.exp (q / Real.sqrt 2) - δ * Real.exp (-q / Real.sqrt 2)) /
        (β * Real.exp (q / Real.sqrt 2) + δ * Real.exp (-q / Real.sqrt 2)) := by
  have hr : 0 < Real.sqrt (β / δ) := Real.sqrt_pos.mpr (div_pos hβ hδ)
  have hr_sq : Real.sqrt (β / δ) ^ 2 = β / δ := Real.sq_sqrt (div_pos hβ hδ).le
  have hlog2 : Real.log (β / δ) = 2 * Real.log (Real.sqrt (β / δ)) := by
    have h1 : Real.log (Real.sqrt (β / δ) ^ 2) = 2 * Real.log (Real.sqrt (β / δ)) := by
      rw [Real.log_pow]
      push_cast
      ring
    rwa [hr_sq] at h1
  have hlog : 1 / 2 * Real.log (β / δ) = Real.log (Real.sqrt (β / δ)) := by linarith
  have hexp_inv : (Real.exp (q / Real.sqrt 2))⁻¹ = Real.exp (-q / Real.sqrt 2) := by
    rw [← Real.exp_neg, neg_div]
  have hneg_log : Real.exp (-Real.log (Real.sqrt (β / δ))) = (Real.sqrt (β / δ))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hr]
  rw [hlog, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    Real.exp_add, Real.exp_log hr, neg_add, Real.exp_add, Real.exp_neg, hexp_inv,
    hneg_log]
  have hr0 : Real.sqrt (β / δ) ≠ 0 := hr.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have he1 : Real.exp (q / Real.sqrt 2) ≠ 0 := Real.exp_ne_zero _
  have he2 : Real.exp (-q / Real.sqrt 2) ≠ 0 := Real.exp_ne_zero _
  have hsum : β * Real.exp (q / Real.sqrt 2) + δ * Real.exp (-q / Real.sqrt 2) ≠ 0 :=
    (add_pos (mul_pos hβ (Real.exp_pos _)) (mul_pos hδ (Real.exp_pos _))).ne'
  have hsum2 : Real.exp (q / Real.sqrt 2) * Real.sqrt (β / δ) +
      Real.exp (-q / Real.sqrt 2) * (Real.sqrt (β / δ))⁻¹ ≠ 0 :=
    (add_pos (mul_pos (Real.exp_pos _) hr) (mul_pos (Real.exp_pos _) (inv_pos.mpr hr))).ne'
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [div_eq_div_iff hsum2 hsum]
  field_simp
  rw [hr_sq]
  field_simp

/-- Euler-Lagrange equation for the Legendre-faithful rotated Lagrangian `L_{\mathrm{LV}}''`
(repaired Eq. 39): for `\beta, \delta > 0` and `\sqrt{2}\dot{q}(t) + \alpha + \gamma > 0`, `q`
satisfies the Euler-Lagrange equation for `L_{\mathrm{LV}}''` if and only if
`\ddot{q} + \frac{1}{2}\bigl[(\gamma - \alpha) + (\alpha + \gamma)
\tanh(q/\sqrt{2} + \frac{1}{2}\ln(\beta/\delta))\bigr](\dot{q} +
(\alpha + \gamma)/\sqrt{2}) = 0`. -/
theorem eulerLagrange1D_lvRotatedLagrangian_eq_zero_iff {α β γ δ : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hv : 0 < Real.sqrt 2 * deriv q t + α + γ)
    (hdq : DifferentiableAt ℝ q t) (hcd : ContinuousAt (deriv q) t)
    (hdd : DifferentiableAt ℝ (deriv q) t) :
    TauCeti.eulerLagrange1D (lvRotatedLagrangian α β γ δ) q t = 0 ↔
      deriv (deriv q) t +
        1 / 2 *
          ((γ - α) +
            (α + γ) * Real.tanh (q t / Real.sqrt 2 + 1 / 2 * Real.log (β / δ))) *
          (deriv q t + (α + γ) / Real.sqrt 2) = 0 := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := h2pos.ne'
  have hD_pos := rotExpDenom_pos hβ hδ
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hmom_fun : TauCeti.lagrangianMomentum (lvRotatedLagrangian α β γ δ) q =
      fun s ↦ TauCeti.lagrangianVelDeriv (lvRotatedLagrangian α β γ δ) (deriv q s) (q s) s := by
    ext s
    exact TauCeti.lagrangianMomentum_def (lvRotatedLagrangian α β γ δ) q s
  rw [hmom_fun]
  have hev : (fun s ↦ TauCeti.lagrangianVelDeriv (lvRotatedLagrangian α β γ δ) (deriv q s) (q s) s)
      =ᶠ[nhds t] (fun s ↦ lvRotatedMomentumOfVel α β γ δ (q s) (deriv q s)) := by
    have hopen : IsOpen {w : ℝ | 0 < Real.sqrt 2 * w + α + γ} :=
      isOpen_lt continuous_const
        ((continuous_const.mul continuous_id).fun_add continuous_const |>.fun_add continuous_const)
    filter_upwards [hcd.eventually (hopen.mem_nhds hv)] with s hs
    exact lagrangianVelDeriv_lvRotatedLagrangian hβ hδ hs
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun s ↦ α + γ + Real.sqrt 2 * deriv q s)
      (Real.sqrt 2 * deriv (deriv q) t) t := by
    have h1 := (hasDerivAt_const t (α + γ)).fun_add (hdd.hasDerivAt.const_mul (Real.sqrt 2))
    convert h1 using 1
    ring
  have hden_comp : HasDerivAt (fun s ↦ rotExpDenom β δ (q s))
      (rotExpDenomDeriv β δ (q t) * deriv q t) t :=
    (hasDerivAt_rotExpDenom β δ (q t)).comp t hdq.hasDerivAt
  have hv_pos : 0 < (α + γ + Real.sqrt 2 * deriv q t) / rotExpDenom β δ (q t) :=
    div_pos (by linarith) (hD_pos (q t))
  have hmom_deriv : HasDerivAt (fun s ↦ lvRotatedMomentumOfVel α β γ δ (q s) (deriv q s))
      (Real.sqrt 2 *
        (((Real.sqrt 2 * deriv (deriv q) t) * rotExpDenom β δ (q t) -
            (α + γ + Real.sqrt 2 * deriv q t) * (rotExpDenomDeriv β δ (q t) * deriv q t)) /
          rotExpDenom β δ (q t) ^ 2) /
          ((α + γ + Real.sqrt 2 * deriv q t) / rotExpDenom β δ (q t))) t := by
    have h1 := ((hnum.div hden_comp (hD_pos (q t)).ne').log hv_pos.ne').const_mul (Real.sqrt 2)
    dsimp only [Pi.div_apply] at h1
    convert h1 using 1
    · rfl
    · ring
  have hpos_deriv : HasDerivAt
      (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) *
          (Real.log ((Real.sqrt 2 * deriv q t + α + γ) / rotExpDenom β δ x) - 1) -
        x * ((γ - α) / Real.sqrt 2))
      ((Real.sqrt 2 * deriv q t + α + γ) *
          ((-(Real.sqrt 2 * deriv q t + α + γ) * rotExpDenomDeriv β δ (q t) /
              rotExpDenom β δ (q t) ^ 2) /
            ((Real.sqrt 2 * deriv q t + α + γ) / rotExpDenom β δ (q t))) -
        1 * ((γ - α) / Real.sqrt 2)) (q t) := by
    have hq1 : HasDerivAt (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) / rotExpDenom β δ x)
        (-(Real.sqrt 2 * deriv q t + α + γ) * rotExpDenomDeriv β δ (q t) /
          rotExpDenom β δ (q t) ^ 2) (q t) := by
      have hinv := ((hasDerivAt_rotExpDenom β δ (q t)).inv (hD_pos (q t)).ne').const_mul
        (Real.sqrt 2 * deriv q t + α + γ)
      change HasDerivAt
        (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) * (rotExpDenom β δ x)⁻¹) _ (q t)
      convert hinv using 1
      ring
    have hq2 := (hq1.log (div_pos hv (hD_pos (q t))).ne').fun_sub (hasDerivAt_const (q t) 1)
    have h1 := (hq2.const_mul (Real.sqrt 2 * deriv q t + α + γ)).fun_sub
      ((hasDerivAt_id (q t)).mul_const ((γ - α) / Real.sqrt 2))
    dsimp only [id_eq] at h1
    convert h1 using 1
    ring
  change deriv (fun s ↦ lvRotatedMomentumOfVel α β γ δ (q s) (deriv q s)) t -
    deriv (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) *
        (Real.log ((Real.sqrt 2 * deriv q t + α + γ) / rotExpDenom β δ x) - 1) -
      x * ((γ - α) / Real.sqrt 2)) (q t) = 0 ↔ _
  rw [hmom_deriv.deriv, hpos_deriv.deriv, tanh_rotated_shift_eq hβ hδ (q t)]
  have hD0 : rotExpDenom β δ (q t) ≠ 0 := (hD_pos (q t)).ne'
  have hv0 : Real.sqrt 2 * deriv q t + α + γ ≠ 0 := hv.ne'
  have hv0' : α + γ + Real.sqrt 2 * deriv q t ≠ 0 := by linarith
  have hsum_comm : β * Real.exp (q t / Real.sqrt 2) + δ * Real.exp (-q t / Real.sqrt 2) =
      rotExpDenom β δ (q t) := by
    dsimp only [rotExpDenom]
    ring
  rw [hsum_comm]
  have hEL_simp :
      Real.sqrt 2 *
          (((Real.sqrt 2 * deriv (deriv q) t) * rotExpDenom β δ (q t) -
              (α + γ + Real.sqrt 2 * deriv q t) * (rotExpDenomDeriv β δ (q t) * deriv q t)) /
            rotExpDenom β δ (q t) ^ 2) /
            ((α + γ + Real.sqrt 2 * deriv q t) / rotExpDenom β δ (q t)) -
        ((Real.sqrt 2 * deriv q t + α + γ) *
            ((-(Real.sqrt 2 * deriv q t + α + γ) * rotExpDenomDeriv β δ (q t) /
                rotExpDenom β δ (q t) ^ 2) /
              ((Real.sqrt 2 * deriv q t + α + γ) / rotExpDenom β δ (q t))) -
          1 * ((γ - α) / Real.sqrt 2)) =
      (2 * deriv (deriv q) t +
        ((γ - α) +
          (α + γ) *
            ((β * Real.exp (q t / Real.sqrt 2) - δ * Real.exp (-q t / Real.sqrt 2)) /
              rotExpDenom β δ (q t))) *
          (deriv q t + (α + γ) / Real.sqrt 2)) /
        (Real.sqrt 2 * deriv q t + α + γ) := by
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2pow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2sq]
    have h2pow4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2sq]
      norm_num
    have h2pow5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, h2pow4]
    dsimp only [rotExpDenomDeriv]
    field_simp
    ring_nf
    rw [h2pow4, h2pow3, h2sq]
    ring
  rw [hEL_simp, div_eq_zero_iff]
  simp only [hv0, or_false]
  constructor <;> intro h <;> linarith

/-- Equivalence between positive Lotka-Volterra trajectories `(x, y)` in rotated coordinates
and the repaired Euler-Lagrange equation for `L_{\mathrm{LV}}''`, also showing as a corollary
that the printed Eq. (39) with `(\gamma - \alpha)/\sqrt{2}` fails along genuine LV trajectories
when `\alpha \ne \gamma`. -/
theorem rotated_eulerLagrange_of_isLVSolution {α β γ δ : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) {x y : ℝ → ℝ} {t : ℝ}
    (hx : 0 < x t) (hy : 0 < y t) (hcx : ContinuousAt x t) (hcy : ContinuousAt y t)
    (hsol : ∀ᶠ s in nhds t, IsLVSolution α β γ δ x y s) :
    let q : ℝ → ℝ := fun s ↦ (Real.log (y s) - Real.log (x s)) / Real.sqrt 2
    TauCeti.eulerLagrange1D (lvRotatedLagrangian α β γ δ) q t = 0 := by
  intro q
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := h2pos.ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsol_t : IsLVSolution α β γ δ x y t := hsol.self_of_nhds
  have hx_ev : ∀ᶠ s in nhds t, 0 < x s := hcx.eventually (Ioi_mem_nhds hx)
  have hy_ev : ∀ᶠ s in nhds t, 0 < y s := hcy.eventually (Ioi_mem_nhds hy)
  have hdq_ev : ∀ᶠ s in nhds t,
      HasDerivAt q ((δ * x s + β * y s - α - γ) / Real.sqrt 2) s := by
    filter_upwards [hsol, hx_ev, hy_ev] with s hs hxs hys
    have hlogx : HasDerivAt (fun u ↦ Real.log (x u)) ((α * x s - β * x s * y s) / x s) s :=
      hs.1.log hxs.ne'
    have hlogy : HasDerivAt (fun u ↦ Real.log (y u)) ((-γ * y s + δ * x s * y s) / y s) s :=
      hs.2.log hys.ne'
    have hsub := (hlogy.fun_sub hlogx).div_const (Real.sqrt 2)
    convert hsub using 1
    have hxs0 : x s ≠ 0 := hxs.ne'
    have hys0 : y s ≠ 0 := hys.ne'
    field_simp
    ring
  have hdq : DifferentiableAt ℝ q t := hdq_ev.self_of_nhds.differentiableAt
  have hqderiv_ev : deriv q =ᶠ[nhds t] fun s ↦ (δ * x s + β * y s - α - γ) / Real.sqrt 2 :=
    hdq_ev.mono fun _ h ↦ h.deriv
  have hcd : ContinuousAt (deriv q) t :=
    (((continuousAt_const.mul hcx).add (continuousAt_const.mul hcy)).sub continuousAt_const
      |>.sub continuousAt_const |>.div_const (Real.sqrt 2)).congr hqderiv_ev.symm
  have hdd_rhs : HasDerivAt (fun s ↦ (δ * x s + β * y s - α - γ) / Real.sqrt 2)
      ((δ * (α * x t - β * x t * y t) + β * (-γ * y t + δ * x t * y t) - 0 - 0) / Real.sqrt 2) t :=
    ((((hsol_t.1.const_mul δ).fun_add (hsol_t.2.const_mul β)).fun_sub
      (hasDerivAt_const t α)).fun_sub (hasDerivAt_const t γ)).div_const (Real.sqrt 2)
  have hdd_at : HasDerivAt (deriv q)
      ((δ * (α * x t - β * x t * y t) + β * (-γ * y t + δ * x t * y t) - 0 - 0) / Real.sqrt 2) t :=
    hdd_rhs.congr_of_eventuallyEq hqderiv_ev
  have hv : 0 < Real.sqrt 2 * deriv q t + α + γ := by
    rw [hdq_ev.self_of_nhds.deriv]
    have hmul : Real.sqrt 2 * ((δ * x t + β * y t - α - γ) / Real.sqrt 2) =
        δ * x t + β * y t - α - γ := by
      field_simp
    rw [hmul]
    linarith [mul_pos hδ hx, mul_pos hβ hy]
  rw [eulerLagrange1D_lvRotatedLagrangian_eq_zero_iff hβ hδ hv hdq hcd hdd_at.differentiableAt,
    hdq_ev.self_of_nhds.deriv, hdd_at.deriv]
  have hlog_eq : Real.log (y t / x t) = Real.sqrt 2 * q t := by
    dsimp only [q]
    rw [Real.log_div hy.ne' hx.ne']
    field_simp
  have hlog_half : q t / Real.sqrt 2 + 1 / 2 * Real.log (β / δ) =
      1 / 2 * Real.log ((β * y t) / (δ * x t)) := by
    have hx0 : x t ≠ 0 := hx.ne'
    have hy0 : y t ≠ 0 := hy.ne'
    have hβ0 : β ≠ 0 := hβ.ne'
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hdiv_eq : (β * y t) / (δ * x t) = (β / δ) * (y t / x t) := by ring
    rw [hdiv_eq, Real.log_mul (div_pos hβ hδ).ne' (div_pos hy hx).ne', hlog_eq]
    field_simp
    ring_nf
    rw [h2sq]
  have hpos_num : 0 < (β * y t) / (δ * x t) :=
    div_pos (mul_pos hβ hy) (mul_pos hδ hx)
  have hth : Real.tanh (q t / Real.sqrt 2 + 1 / 2 * Real.log (β / δ)) =
      (β * y t - δ * x t) / (β * y t + δ * x t) := by
    rw [hlog_half]
    have hr : 0 < Real.sqrt ((β * y t) / (δ * x t)) := Real.sqrt_pos.mpr hpos_num
    have hr_sq : Real.sqrt ((β * y t) / (δ * x t)) ^ 2 = (β * y t) / (δ * x t) :=
      Real.sq_sqrt hpos_num.le
    have hlog2 : 1 / 2 * Real.log ((β * y t) / (δ * x t)) =
        Real.log (Real.sqrt ((β * y t) / (δ * x t))) := by
      have h1 : Real.log (Real.sqrt ((β * y t) / (δ * x t)) ^ 2) =
          2 * Real.log (Real.sqrt ((β * y t) / (δ * x t))) := by
        rw [Real.log_pow]
        push_cast
        ring
      rw [hr_sq] at h1
      linarith
    rw [hlog2, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      Real.exp_log hr, Real.exp_neg, Real.exp_log hr]
    have hr0 : Real.sqrt ((β * y t) / (δ * x t)) ≠ 0 := hr.ne'
    have hsum1 : Real.sqrt ((β * y t) / (δ * x t)) + (Real.sqrt ((β * y t) / (δ * x t)))⁻¹ ≠ 0 :=
      (add_pos hr (inv_pos.mpr hr)).ne'
    have hsum2 : β * y t + δ * x t ≠ 0 := (add_pos (mul_pos hβ hy) (mul_pos hδ hx)).ne'
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_div_iff hsum1 hsum2]
    field_simp
    rw [hr_sq]
    field_simp
  rw [hth]
  have hsum2 : β * y t + δ * x t ≠ 0 := (add_pos (mul_pos hβ hy) (mul_pos hδ hx)).ne'
  field_simp
  ring

/-- Counterexample showing that the un-repaired Eq. (39) in `main.tex` (with
`(\gamma - \alpha)/\sqrt{2}` instead of `(\gamma - \alpha)`) fails along an exact rotated
Lotka-Volterra trajectory `q(t) = (\ln y(t) - \ln x(t))/\sqrt{2}` whenever `\alpha \ne \gamma`
(using local existence of a smooth LV trajectory at `\alpha = 1, \beta = 1, \gamma = 2,
\delta = 1, x(0) = 1, y(0) = 1`). -/
theorem erratum_eq35_factor_counterexample :
    ∃ (α β γ δ : ℝ) (x y : ℝ → ℝ) (t : ℝ),
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < x t ∧ 0 < y t ∧
      ContinuousAt x t ∧ ContinuousAt y t ∧
      (∀ᶠ s in nhds t, IsLVSolution α β γ δ x y s) ∧
      let q : ℝ → ℝ := fun s ↦ (Real.log (y s) - Real.log (x s)) / Real.sqrt 2
      deriv (deriv q) t +
        1 / 2 *
          ((γ - α) / Real.sqrt 2 +
            (α + γ) * Real.tanh (q t / Real.sqrt 2 + 1 / 2 * Real.log (β / δ))) *
          (deriv q t + (α + γ) / Real.sqrt 2) ≠ 0 := by
  have hvf : ContDiffAt ℝ 1 (lvVecField 1 1 2 1) (1, 1) := by
    have hf : ContDiff ℝ 1 (lvVecField 1 1 2 1) := by
      have heq : lvVecField 1 1 2 1 =
          fun z : ℝ × ℝ ↦ (1 * z.1 - 1 * z.1 * z.2, -2 * z.2 + 1 * z.1 * z.2) := by
        ext ⟨u, v⟩ <;> simp [lvVecField_apply]
      rw [heq]
      exact ((contDiff_const.mul contDiff_fst).sub
        ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).prodMk
        ((contDiff_const.mul contDiff_snd).add
          ((contDiff_const.mul contDiff_fst).mul contDiff_snd))
    exact hf.contDiffAt
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hvf
  have hPL0 := hPL 0
  obtain ⟨γsol, hγ0, hγode⟩ := hPL0.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self hr.le)
  let x : ℝ → ℝ := fun s ↦ (γsol s).1
  let y : ℝ → ℝ := fun s ↦ (γsol s).2
  have hIoo : Set.Ioo (0 - ε) (0 + ε) ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hsol_ev : ∀ᶠ s in nhds (0 : ℝ), IsLVSolution 1 1 2 1 x y s := by
    filter_upwards [hIoo] with s hs
    have hdwithin := hγode s ⟨hs.1.le, hs.2.le⟩
    have hd : HasDerivAt γsol (lvVecField 1 1 2 1 (γsol s)) s :=
      hdwithin.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h1 : HasDerivAt x (lvVecField 1 1 2 1 (γsol s)).1 s := hd.fst
    have h2 : HasDerivAt y (lvVecField 1 1 2 1 (γsol s)).2 s := hd.snd
    rw [lvVecField_apply] at h1 h2
    rw [isLVSolution_iff]
    exact ⟨h1, h2⟩
  have hsol_0 : IsLVSolution 1 1 2 1 x y 0 := hsol_ev.self_of_nhds
  have hx0_val : x 0 = 1 := congrArg Prod.fst hγ0
  have hy0_val : y 0 = 1 := congrArg Prod.snd hγ0
  have hx_pos : 0 < x 0 := by rw [hx0_val]; norm_num
  have hy_pos : 0 < y 0 := by rw [hy0_val]; norm_num
  have hcx : ContinuousAt x 0 := hsol_0.1.continuousAt
  have hcy : ContinuousAt y 0 := hsol_0.2.continuousAt
  refine ⟨1, 1, 2, 1, x, y, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    hx_pos, hy_pos, hcx, hcy, hsol_ev, ?_⟩
  intro q hbad
  have hEL := rotated_eulerLagrange_of_isLVSolution (α := 1) (β := 1) (γ := 2) (δ := 1)
    (by norm_num) (by norm_num) hx_pos hy_pos hcx hcy hsol_ev
  have hx_ev : ∀ᶠ s in nhds (0 : ℝ), 0 < x s := hcx.eventually (Ioi_mem_nhds hx_pos)
  have hy_ev : ∀ᶠ s in nhds (0 : ℝ), 0 < y s := hcy.eventually (Ioi_mem_nhds hy_pos)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := h2pos.ne'
  have hdq_ev : ∀ᶠ s in nhds (0 : ℝ),
      HasDerivAt q ((1 * x s + 1 * y s - 1 - 2) / Real.sqrt 2) s := by
    filter_upwards [hsol_ev, hx_ev, hy_ev] with s hs hxs hys
    have hlogx := hs.1.log hxs.ne'
    have hlogy := hs.2.log hys.ne'
    have hsub := (hlogy.fun_sub hlogx).div_const (Real.sqrt 2)
    convert hsub using 1
    have hxs0 : x s ≠ 0 := hxs.ne'
    have hys0 : y s ≠ 0 := hys.ne'
    field_simp
    ring
  have hdq : DifferentiableAt ℝ q 0 := hdq_ev.self_of_nhds.differentiableAt
  have hqderiv_ev : deriv q =ᶠ[nhds (0 : ℝ)] fun s ↦ (1 * x s + 1 * y s - 1 - 2) / Real.sqrt 2 :=
    hdq_ev.mono fun _ h ↦ h.deriv
  have hcd : ContinuousAt (deriv q) 0 :=
    (((continuousAt_const.mul hcx).add (continuousAt_const.mul hcy)).sub continuousAt_const
      |>.sub continuousAt_const |>.div_const (Real.sqrt 2)).congr hqderiv_ev.symm
  have hdd_rhs : HasDerivAt (fun s ↦ (1 * x s + 1 * y s - 1 - 2) / Real.sqrt 2)
      ((1 * (1 * x 0 - 1 * x 0 * y 0) + 1 * (-2 * y 0 + 1 * x 0 * y 0) - 0 - 0) / Real.sqrt 2) 0 :=
    ((((hsol_0.1.const_mul 1).fun_add (hsol_0.2.const_mul 1)).fun_sub
      (hasDerivAt_const 0 1)).fun_sub (hasDerivAt_const 0 2)).div_const (Real.sqrt 2)
  have hdd : DifferentiableAt ℝ (deriv q) 0 :=
    (hdd_rhs.congr_of_eventuallyEq hqderiv_ev).differentiableAt
  have hv : 0 < Real.sqrt 2 * deriv q 0 + 1 + 2 := by
    rw [hdq_ev.self_of_nhds.deriv, hx0_val, hy0_val]
    have hmul : Real.sqrt 2 * ((1 * 1 + 1 * 1 - 1 - 2 : ℝ) / Real.sqrt 2) = -1 := by
      field_simp
      ring
    rw [hmul]
    norm_num
  have hgood := (eulerLagrange1D_lvRotatedLagrangian_eq_zero_iff (α := 1) (β := 1) (γ := 2)
    (δ := 1) (by norm_num) (by norm_num) hv hdq hcd hdd).mp hEL
  have hvel0 : deriv q 0 + (1 + 2) / Real.sqrt 2 = 2 / Real.sqrt 2 := by
    rw [hdq_ev.self_of_nhds.deriv, hx0_val, hy0_val]
    ring
  have hdiff : ((2 - 1 : ℝ) - (2 - 1) / Real.sqrt 2) * (deriv q 0 + (1 + 2) / Real.sqrt 2) = 0 := by
    linarith
  rw [hvel0] at hdiff
  have h1 : (2 - 1 : ℝ) - (2 - 1) / Real.sqrt 2 = 0 := by
    rcases mul_eq_zero.mp hdiff with h | h
    · exact h
    · exfalso
      have : (2 : ℝ) / Real.sqrt 2 ≠ 0 := div_ne_zero (by norm_num) h2
      exact this h
  have hsq2 : Real.sqrt 2 = 1 := by
    field_simp at h1
    linarith
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hsq2] at h2sq
  norm_num at h2sq

/-- Joint non-vacuity and pipeline consistency theorem: on a genuine non-equilibrium Lotka-Volterra
trajectory (`\alpha = 1, \beta = 1, \gamma = 2, \delta = 1, x(0) = 2, y(0) = 2`), all positivity,
velocity-domain, Hamiltonian equivalence, 1-DOF Euler-Lagrange, Noether conservation, and
`\pi/4`-rotated Euler-Lagrange hypotheses hold simultaneously. -/
theorem joint_lv_trajectory_consistency_witness :
    ∃ (α β γ δ : ℝ) (x y : ℝ → ℝ) (t : ℝ),
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < x t ∧ 0 < y t ∧
      let q : ℝ → ℝ := fun s ↦ Real.log (y s)
      let p : ℝ → ℝ := fun s ↦ Real.log (x s)
      let q_rot : ℝ → ℝ := fun s ↦ (Real.log (y s) - Real.log (x s)) / Real.sqrt 2
      let p_rot : ℝ → ℝ := fun s ↦ (Real.log (x s) + Real.log (y s)) / Real.sqrt 2
      IsLVSolution α β γ δ x y t ∧
      IsLVHamiltonianSolution α β γ δ p q t ∧
      IsLVRotatedHamiltonianSolution α β γ δ p_rot q_rot t ∧
      0 < deriv q t + γ ∧
      0 < Real.sqrt 2 * deriv q_rot t + α + γ ∧
      TauCeti.eulerLagrange1D (lvLagrangian α β γ δ) q t = 0 ∧
      TauCeti.eulerLagrange1D (lvRotatedLagrangian α β γ δ) q_rot t = 0 ∧
      lvNoetherCharge α β γ δ (q t) (deriv q t) = lvHamiltonian α β γ δ (p t) (q t) ∧
      lvRotatedHamiltonian α β γ δ (p_rot t) (q_rot t) = lvInvariant α β γ δ (x t) (y t) := by
  have hvf : ContDiffAt ℝ 1 (lvVecField 1 1 2 1) (2, 2) := by
    have hf : ContDiff ℝ 1 (lvVecField 1 1 2 1) := by
      have heq : lvVecField 1 1 2 1 =
          fun z : ℝ × ℝ ↦ (1 * z.1 - 1 * z.1 * z.2, -2 * z.2 + 1 * z.1 * z.2) := by
        ext ⟨u, v⟩ <;> simp [lvVecField_apply]
      rw [heq]
      exact ((contDiff_const.mul contDiff_fst).sub
        ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).prodMk
        ((contDiff_const.mul contDiff_snd).add
          ((contDiff_const.mul contDiff_fst).mul contDiff_snd))
    exact hf.contDiffAt
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hvf
  obtain ⟨γsol, hγ0, hγode⟩ := (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self hr.le)
  let x : ℝ → ℝ := fun s ↦ (γsol s).1
  let y : ℝ → ℝ := fun s ↦ (γsol s).2
  have hIoo : Set.Ioo (0 - ε) (0 + ε) ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hsol_ev : ∀ᶠ s in nhds (0 : ℝ), IsLVSolution 1 1 2 1 x y s := by
    filter_upwards [hIoo] with s hs
    have hd := (hγode s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h1 : HasDerivAt x (lvVecField 1 1 2 1 (γsol s)).1 s := hd.fst
    have h2 : HasDerivAt y (lvVecField 1 1 2 1 (γsol s)).2 s := hd.snd
    rw [lvVecField_apply] at h1 h2
    rw [isLVSolution_iff]
    exact ⟨h1, h2⟩
  have hsol_0 := hsol_ev.self_of_nhds
  have hx0_val : x 0 = 2 := congrArg Prod.fst hγ0
  have hy0_val : y 0 = 2 := congrArg Prod.snd hγ0
  have hx_pos : 0 < x 0 := by rw [hx0_val]; norm_num
  have hy_pos : 0 < y 0 := by rw [hy0_val]; norm_num
  have hcx : ContinuousAt x 0 := hsol_0.1.continuousAt
  have hcy : ContinuousAt y 0 := hsol_0.2.continuousAt
  refine ⟨1, 1, 2, 1, x, y, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    hx_pos, hy_pos, ?_⟩
  dsimp only
  have hham := (isLVSolution_iff_isLVHamiltonianSolution hx_pos hy_pos hcx hcy).mp hsol_0
  have hrham := (isLVSolution_iff_isLVRotatedHamiltonianSolution hx_pos hy_pos hcx hcy).mp hsol_0
  have hdq_val : deriv (fun s ↦ Real.log (y s)) 0 = 1 * Real.exp (Real.log (x 0)) - 2 :=
    hham.1.deriv
  have hv1 : 0 < deriv (fun s ↦ Real.log (y s)) 0 + 2 := by
    rw [hdq_val, Real.exp_log hx_pos, hx0_val]
    norm_num
  have hx_ev : ∀ᶠ s in nhds (0 : ℝ), 0 < x s := hcx.eventually (Ioi_mem_nhds hx_pos)
  have hy_ev : ∀ᶠ s in nhds (0 : ℝ), 0 < y s := hcy.eventually (Ioi_mem_nhds hy_pos)
  have hdq_ev : ∀ᶠ s in nhds (0 : ℝ),
      HasDerivAt (fun u ↦ Real.log (y u)) ((-2 * y s + 1 * x s * y s) / y s) s := by
    filter_upwards [hsol_ev, hy_ev] with s hs hys
    exact hs.2.log hys.ne'
  have hqderiv_ev : deriv (fun u ↦ Real.log (y u)) =ᶠ[nhds (0 : ℝ)]
      fun s ↦ (-2 * y s + 1 * x s * y s) / y s :=
    hdq_ev.mono fun _ h ↦ h.deriv
  have hdq_c : ContinuousAt (deriv (fun u ↦ Real.log (y u))) 0 := by
    have hc_quot : ContinuousAt (fun s ↦ (-2 * y s + 1 * x s * y s) / y s) 0 :=
      (((continuousAt_const.mul hcy).add
        ((continuousAt_const.mul hcx).mul hcy)).div hcy hy_pos.ne')
    exact hc_quot.congr hqderiv_ev.symm
  have hdd_q : DifferentiableAt ℝ (deriv (fun u ↦ Real.log (y u))) 0 := by
    have hlog_eq : (fun s ↦ (-2 * y s + 1 * x s * y s) / y s) =ᶠ[nhds (0 : ℝ)]
        fun s ↦ 1 * x s - 2 := by
      filter_upwards [hy_ev] with s hys
      have hys0 : y s ≠ 0 := hys.ne'
      field_simp; ring
    have h_diff_rhs : DifferentiableAt ℝ (fun s ↦ 1 * x s - 2) 0 :=
      (hsol_0.1.differentiableAt.const_mul 1).sub_const 2
    exact h_diff_rhs.congr_of_eventuallyEq (hqderiv_ev.trans hlog_eq)
  have hm_eq : (fun s ↦ lvMomentumOfVel 2 1 (deriv (fun u ↦ Real.log (y u)) s)) =ᶠ[nhds (0 : ℝ)]
      fun s ↦ Real.log (x s) := by
    filter_upwards [hx_ev, hy_ev, hsol_ev] with s hxs hys hs
    have hd_s : deriv (fun u ↦ Real.log (y u)) s = (-2 * y s + 1 * x s * y s) / y s :=
      (hs.2.log hys.ne').deriv
    rw [lvMomentumOfVel_def, hd_s]
    have hys0 : y s ≠ 0 := hys.ne'
    have hsimp : ((-2 * y s + 1 * x s * y s) / y s + 2) / 1 = x s := by
      field_simp; ring
    rw [hsimp]
  have hham' : IsLVHamiltonianSolution 1 1 2 1
      (fun s ↦ lvMomentumOfVel 2 1 (deriv (fun u ↦ Real.log (y u)) s))
      (fun s ↦ Real.log (y s)) 0 := by
    refine ⟨?_, hham.2.congr_of_eventuallyEq hm_eq⟩
    convert hham.1 using 1
    rw [hm_eq.self_of_nhds]
  have hEL1 := (isLVHamiltonianSolution_iff_eulerLagrange (α := 1) (β := 1) (γ := 2) (δ := 1)
    (by norm_num) hv1 hham.1.differentiableAt hdq_c hdd_q).mp hham'
  have hEL_rot := rotated_eulerLagrange_of_isLVSolution (α := 1) (β := 1) (γ := 2) (δ := 1)
    (by norm_num) (by norm_num) hx_pos hy_pos hcx hcy hsol_ev
  have hv_rot : 0 < Real.sqrt 2 *
      deriv (fun s ↦ (Real.log (y s) - Real.log (x s)) / Real.sqrt 2) 0 + 1 + 2 := by
    rw [hrham.1.deriv]
    have hdiff_0 :
        ((Real.log (x 0) + Real.log (y 0)) / Real.sqrt 2 -
          (Real.log (y 0) - Real.log (x 0)) / Real.sqrt 2) / Real.sqrt 2 = Real.log (x 0) := by
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; rw [h2sq]; ring
    have hsum_0 :
        ((Real.log (x 0) + Real.log (y 0)) / Real.sqrt 2 +
          (Real.log (y 0) - Real.log (x 0)) / Real.sqrt 2) / Real.sqrt 2 = Real.log (y 0) := by
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; rw [h2sq]; ring
    rw [hdiff_0, hsum_0, Real.exp_log hx_pos, Real.exp_log hy_pos, hx0_val, hy0_val]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hmul : Real.sqrt 2 * (1 / Real.sqrt 2 * (1 * 2 + 1 * 2 - 2 - 1 : ℝ)) = 1 := by
      field_simp; ring
    rw [hmul]
    norm_num
  have hnoeth : lvNoetherCharge 1 1 2 1 (Real.log (y 0)) (deriv (fun s ↦ Real.log (y s)) 0) =
      lvHamiltonian 1 1 2 1 (Real.log (x 0)) (Real.log (y 0)) := by
    rw [lvNoetherCharge_eq_lvHamiltonian (by norm_num) hv1]
    have hmom0 : lvMomentumOfVel 2 1 (deriv (fun u ↦ Real.log (y u)) 0) = Real.log (x 0) :=
      hm_eq.self_of_nhds
    rw [hmom0]
  refine ⟨hsol_0, hham, hrham, hv1, hv_rot, hEL1, hEL_rot, hnoeth,
    lvRotatedHamiltonian_rotatedCoord hx_pos hy_pos⟩

end

end Papers.arxiv_2609_14747

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxfield Parson-Scherban, Kasra Fallah,
   Navid Rahbariasr, Bernard Steyaert, James Anderson, Matthias Preindl, "On the Unification of
   Optimal Current Reference Theory for Wound Rotor Synchronous Machines", arXiv:2604.17165
   (v1), https://arxiv.org/abs/2604.17165. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17165.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Launch Control and Forceful Fast Driving Regimes

Formalization of Section 3.2 (Stator Current Constrained Regime: Launch Control) and
Section 3.4 with Appendix B (Fully Constrained Regime: Forceful Fast Driving) of
Parson-Scherban et al., *On the Unification of Optimal Current Reference Theory for Wound
Rotor Synchronous Machines* (`arXiv:2604.17165v1`).

## Main declarations

- `cos_two_arctan`, `sin_two_arctan`: Weierstrass half-angle substitution identities
  $\cos(2\arctan t) = (1 - t^2)/(1 + t^2)$ and $\sin(2\arctan t) = 2t/(1 + t^2)$.
- `statorCircleCurrent`, `γ_launch`, `i_r_of_angle`: stator current circle parametrization
  $(i_d, i_q) = (i_{s,\mathrm{r}}\cos\theta, i_{s,\mathrm{r}}\sin\theta)$ and exact affine
  elimination of $i_r(\theta)$ from the torque constraint.
- `launchObjAngle`, `launchTrigNum`, `launchPoly`, `launch_stationary_weierstrass_iff`:
  univariate launch-control loss, degree-$\le 5$ trigonometric stationarity numerator, and
  degree-$\le 10$ Weierstrass stationarity polynomial.
- `forcefulTrigNum`, `forcefulPolyExact`, `forceful_feasible_weierstrass_iff`: exact
  degree-$\le 8$ Weierstrass polynomial characterizing joint torque, voltage, and stator
  current saturation in the forceful fast driving regime.
- `forcefulPolyAppB`, `appB_degree4_counterexample`: Appendix B's stated degree-4
  polynomial and a verified counterexample on a physically feasible WRSM operating point.
-/

public section
noncomputable section
open Matrix Polynomial
namespace Papers.arxiv_2604_17165

/-! ### Weierstrass Half-Angle Substitution Identities -/

private lemma one_add_sq_ne_zero (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity

/-- Weierstrass cosine identity $\cos(2\arctan t) = \frac{1 - t^2}{1 + t^2}$ (Section 3.2, 3.4). -/
theorem cos_two_arctan (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

/-- Weierstrass sine identity $\sin(2\arctan t) = \frac{2t}{1 + t^2}$ (Section 3.2, 3.4). -/
theorem sin_two_arctan (t : ℝ) :
    Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hmul : 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2)) =
      2 * t / (Real.sqrt (1 + t ^ 2)) ^ 2 := by ring
  rw [hmul, Real.sq_sqrt hpos.le]

/-- Nonvanishing of $\sin(2\arctan t)$ for $t \neq 0$ (Section 3.2, 3.4). -/
theorem sin_two_arctan_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Real.sin (2 * Real.arctan t) ≠ 0 := by
  rw [sin_two_arctan]
  exact div_ne_zero (mul_ne_zero two_ne_zero ht) (one_add_sq_ne_zero t)

/-! ### Stator Current Circle Parametrization and Torque Elimination -/

/-- Stator-circle current vector $i(\theta) = [i_r, i_{s,\mathrm{r}}\cos\theta,
i_{s,\mathrm{r}}\sin\theta]^\top$ on the boundary of (C3) (Section 3.2, 3.4). -/
def statorCircleCurrent (i_r i_sr θ : ℝ) : Fin 3 → ℝ :=
  ![i_r, i_sr * Real.cos θ, i_sr * Real.sin θ]
private lemma statorCircleCurrent_def_aux (i_r i_sr θ : ℝ) :
    statorCircleCurrent i_r i_sr θ = ![i_r, i_sr * Real.cos θ, i_sr * Real.sin θ] := rfl
theorem statorCircleCurrent_def (i_r i_sr θ : ℝ) :
    statorCircleCurrent i_r i_sr θ = ![i_r, i_sr * Real.cos θ, i_sr * Real.sin θ] :=
  statorCircleCurrent_def_aux _ _ _

@[simp] theorem statorCircleCurrent_zero (i_r i_sr θ : ℝ) :
    statorCircleCurrent i_r i_sr θ 0 = i_r := by rw [statorCircleCurrent_def]; rfl
@[simp] theorem statorCircleCurrent_one (i_r i_sr θ : ℝ) :
    statorCircleCurrent i_r i_sr θ 1 = i_sr * Real.cos θ := by rw [statorCircleCurrent_def]; rfl
@[simp] theorem statorCircleCurrent_two (i_r i_sr θ : ℝ) :
    statorCircleCurrent i_r i_sr θ 2 = i_sr * Real.sin θ := by rw [statorCircleCurrent_def]; rfl

/-- The stator-circle parametrization identically satisfies $i_d^2 + i_q^2 = i_{s,\mathrm{r}}^2$
(Section 3.2, 3.4). -/
theorem statorCircle_norm_sq (i_r i_sr θ : ℝ) :
    (statorCircleCurrent i_r i_sr θ 1) ^ 2 + (statorCircleCurrent i_r i_sr θ 2) ^ 2 =
      i_sr ^ 2 := by
  simp only [statorCircleCurrent_one, statorCircleCurrent_two]
  calc
    (i_sr * Real.cos θ) ^ 2 + (i_sr * Real.sin θ) ^ 2
        = i_sr ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = i_sr ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Stator-only torque contribution
$\gamma(\theta) = i_{s,\mathrm{r}}^2(L_{dq}(\sin^2\theta - \cos^2\theta) +
L_\delta\cos\theta\sin\theta) + i_{s,\mathrm{r}}(\psi_d\sin\theta - \psi_q\cos\theta)$
(Section 3.2). -/
def γ_launch (M : WRSMInductanceModel) (i_sr θ : ℝ) : ℝ :=
  i_sr ^ 2 * (M.L_dq * (Real.sin θ ^ 2 - Real.cos θ ^ 2) + M.L_δ * Real.cos θ * Real.sin θ) +
    i_sr * (M.ψ_d * Real.sin θ - M.ψ_q * Real.cos θ)
private lemma γ_launch_def_aux (M : WRSMInductanceModel) (i_sr θ : ℝ) :
    γ_launch M i_sr θ =
      i_sr ^ 2 * (M.L_dq * (Real.sin θ ^ 2 - Real.cos θ ^ 2) + M.L_δ * Real.cos θ * Real.sin θ) +
        i_sr * (M.ψ_d * Real.sin θ - M.ψ_q * Real.cos θ) := rfl
theorem γ_launch_def (M : WRSMInductanceModel) (i_sr θ : ℝ) :
    γ_launch M i_sr θ =
      i_sr ^ 2 * (M.L_dq * (Real.sin θ ^ 2 - Real.cos θ ^ 2) + M.L_δ * Real.cos θ * Real.sin θ) +
        i_sr * (M.ψ_d * Real.sin θ - M.ψ_q * Real.cos θ) :=
  γ_launch_def_aux _ _ _

/-- Unique rotor current $i_r(\theta) = (T_p - \gamma(\theta)) / (L_{rd} i_{s,\mathrm{r}}
\sin\theta)$ determined by the torque constraint along the stator circle (Section 3.2, 3.4). -/
def i_r_of_angle (P : WRSMParameters) (θ : ℝ) : ℝ :=
  (P.T_p - γ_launch P.toWRSMInductanceModel P.i_s_rated θ) /
    (P.L_rd * P.i_s_rated * Real.sin θ)
private lemma i_r_of_angle_def_aux (P : WRSMParameters) (θ : ℝ) :
    i_r_of_angle P θ =
      (P.T_p - γ_launch P.toWRSMInductanceModel P.i_s_rated θ) /
        (P.L_rd * P.i_s_rated * Real.sin θ) := rfl
theorem i_r_of_angle_def (P : WRSMParameters) (θ : ℝ) :
    i_r_of_angle P θ =
      (P.T_p - γ_launch P.toWRSMInductanceModel P.i_s_rated θ) /
        (P.L_rd * P.i_s_rated * Real.sin θ) :=
  i_r_of_angle_def_aux _ _

/-- Along the stator circle, the quadratic torque form is strictly affine in $i_r$ (its $i_r^2$
coefficient vanishes identically since $(Q_\tau)_{1,1} = 0$) (Section 3.2, 3.4). -/
theorem statorCircle_torque_eq (M : WRSMInductanceModel) (i_r i_sr θ : ℝ) :
    torqueQuad M (statorCircleCurrent i_r i_sr θ) =
      (M.L_rd * i_sr * Real.sin θ) * i_r + γ_launch M i_sr θ := by
  simp only [torqueQuad_def, γ_launch_def, WRSMInductanceModel.L_δ_def, dotProduct,
    Matrix.mulVec, Fin.sum_univ_three, Q_τ_apply, q_τ_apply, statorCircleCurrent_zero,
    statorCircleCurrent_one, statorCircleCurrent_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Whenever $L_{rd} i_{s,\mathrm{r}} \sin\theta \neq 0$, the torque equality $\tau_p = T_p$ along
the stator circle holds if and only if $i_r = i_r(\theta)$ (Section 3.2, 3.4). -/
theorem statorCircle_torque_iff (P : WRSMParameters) {θ : ℝ}
    (hθ : P.L_rd * P.i_s_rated * Real.sin θ ≠ 0) (i_r : ℝ) :
    torqueQuad P.toWRSMInductanceModel (statorCircleCurrent i_r P.i_s_rated θ) = P.T_p ↔
      i_r = i_r_of_angle P θ := by
  rw [statorCircle_torque_eq, i_r_of_angle_def]
  constructor
  · intro h
    have hsub : (P.L_rd * P.i_s_rated * Real.sin θ) * i_r =
        P.T_p - γ_launch P.toWRSMInductanceModel P.i_s_rated θ := by linarith
    exact eq_div_of_mul_eq hθ (by linarith)
  · rintro rfl
    rw [mul_div_cancel₀ _ hθ]
    ring

/-! ### Section 3.2: Stator Current Constrained Regime (Launch Control) -/

/-- Reduced quadratic electrical loss $\pi(i(\theta))$ along the stator current circle after
eliminating $i_r = i_r(\theta)$ (Section 3.2). -/
def launchObjAngle (P : WRSMParameters) (θ : ℝ) : ℝ :=
  reducedLoss P (statorCircleCurrent (i_r_of_angle P θ) P.i_s_rated θ)
private lemma launchObjAngle_def_aux (P : WRSMParameters) (θ : ℝ) :
    launchObjAngle P θ =
      reducedLoss P (statorCircleCurrent (i_r_of_angle P θ) P.i_s_rated θ) := rfl
theorem launchObjAngle_def (P : WRSMParameters) (θ : ℝ) :
    launchObjAngle P θ =
      reducedLoss P (statorCircleCurrent (i_r_of_angle P θ) P.i_s_rated θ) :=
  launchObjAngle_def_aux _ _

private def γ_launch_deriv (M : WRSMInductanceModel) (i_sr θ : ℝ) : ℝ :=
  i_sr ^ 2 * (M.L_dq * (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ -
      ((-Real.sin θ) * Real.cos θ + Real.cos θ * (-Real.sin θ))) +
      M.L_δ * ((-Real.sin θ) * Real.sin θ + Real.cos θ * Real.cos θ)) +
    i_sr * (M.ψ_d * Real.cos θ - M.ψ_q * (-Real.sin θ))

private lemma hasDerivAt_γ_launch (M : WRSMInductanceModel) (i_sr θ : ℝ) :
    HasDerivAt (γ_launch M i_sr) (γ_launch_deriv M i_sr θ) θ := by
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have h1 : HasDerivAt (fun x ↦ Real.sin x ^ 2 - Real.cos x ^ 2)
      (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ -
        ((-Real.sin θ) * Real.cos θ + Real.cos θ * (-Real.sin θ))) θ := by
    simpa only [sq] using (hs.fun_mul hs).fun_sub (hc.fun_mul hc)
  have h2 : HasDerivAt (fun x ↦ Real.cos x * Real.sin x)
      ((-Real.sin θ) * Real.sin θ + Real.cos θ * Real.cos θ) θ :=
    hc.fun_mul hs
  have h3 := (h1.const_mul M.L_dq).fun_add (h2.const_mul M.L_δ)
  have h4 := (hs.const_mul M.ψ_d).fun_sub (hc.const_mul M.ψ_q)
  have h5 := (h3.const_mul (i_sr ^ 2)).fun_add (h4.const_mul i_sr)
  have heq : γ_launch M i_sr = fun x ↦
      i_sr ^ 2 * (M.L_dq * (Real.sin x ^ 2 - Real.cos x ^ 2) +
        M.L_δ * (Real.cos x * Real.sin x)) +
      i_sr * (M.ψ_d * Real.sin x - M.ψ_q * Real.cos x) := by
    ext x; simp only [γ_launch_def]; ring
  rw [heq]
  exact h5

private def i_r_of_angle_deriv (P : WRSMParameters) (θ : ℝ) : ℝ :=
  ((0 - γ_launch_deriv P.toWRSMInductanceModel P.i_s_rated θ) *
      (P.L_rd * P.i_s_rated * Real.sin θ) -
    (P.T_p - γ_launch P.toWRSMInductanceModel P.i_s_rated θ) *
      (P.L_rd * P.i_s_rated * Real.cos θ)) /
    (P.L_rd * P.i_s_rated * Real.sin θ) ^ 2

private lemma hasDerivAt_i_r_of_angle (P : WRSMParameters) {θ : ℝ}
    (hθ : P.L_rd * P.i_s_rated * Real.sin θ ≠ 0) :
    HasDerivAt (i_r_of_angle P) (i_r_of_angle_deriv P θ) θ := by
  have hnum : HasDerivAt (fun x ↦ P.T_p - γ_launch P.toWRSMInductanceModel P.i_s_rated x)
      (0 - γ_launch_deriv P.toWRSMInductanceModel P.i_s_rated θ) θ :=
    (hasDerivAt_const θ P.T_p).fun_sub (hasDerivAt_γ_launch P.toWRSMInductanceModel P.i_s_rated θ)
  have hden : HasDerivAt (fun x ↦ P.L_rd * P.i_s_rated * Real.sin x)
      (P.L_rd * P.i_s_rated * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (P.L_rd * P.i_s_rated)
  have heq : i_r_of_angle P = fun x ↦
      (P.T_p - γ_launch P.toWRSMInductanceModel P.i_s_rated x) /
        (P.L_rd * P.i_s_rated * Real.sin x) := rfl
  rw [heq]
  exact hnum.fun_div hden hθ

private def launchObjAngle_deriv (P : WRSMParameters) (θ : ℝ) : ℝ :=
  let u := i_r_of_angle P θ
  let du := i_r_of_angle_deriv P θ
  let d := P.i_s_rated * Real.cos θ
  let dd := P.i_s_rated * (-Real.sin θ)
  let q := P.i_s_rated * Real.sin θ
  let dq := P.i_s_rated * Real.cos θ
  let R := R_eff P
  let r := r_eff P
  ((du * (R 0 0 * u + R 0 1 * d + R 0 2 * q) +
      u * (R 0 0 * du + R 0 1 * dd + R 0 2 * dq)) +
    (dd * (R 1 0 * u + R 1 1 * d + R 1 2 * q) +
      d * (R 1 0 * du + R 1 1 * dd + R 1 2 * dq)) +
    (dq * (R 2 0 * u + R 2 1 * d + R 2 2 * q) +
      q * (R 2 0 * du + R 2 1 * dd + R 2 2 * dq))) +
    (r 0 * du + r 1 * dd + r 2 * dq) + 0

private lemma hasDerivAt_launchObjAngle (P : WRSMParameters) {θ : ℝ}
    (hθ : P.L_rd * P.i_s_rated * Real.sin θ ≠ 0) :
    HasDerivAt (launchObjAngle P) (launchObjAngle_deriv P θ) θ := by
  have hu := hasDerivAt_i_r_of_angle P hθ
  have hd : HasDerivAt (fun x ↦ P.i_s_rated * Real.cos x) (P.i_s_rated * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul P.i_s_rated
  have hq : HasDerivAt (fun x ↦ P.i_s_rated * Real.sin x) (P.i_s_rated * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul P.i_s_rated
  let R := R_eff P
  let r := r_eff P
  have hr0 := ((hu.const_mul (R 0 0)).fun_add (hd.const_mul (R 0 1))).fun_add (hq.const_mul (R 0 2))
  have hr1 := ((hu.const_mul (R 1 0)).fun_add (hd.const_mul (R 1 1))).fun_add (hq.const_mul (R 1 2))
  have hr2 := ((hu.const_mul (R 2 0)).fun_add (hd.const_mul (R 2 1))).fun_add (hq.const_mul (R 2 2))
  have hquad := ((hu.fun_mul hr0).fun_add (hd.fun_mul hr1)).fun_add (hq.fun_mul hr2)
  have hlin := ((hu.const_mul (r 0)).fun_add (hd.const_mul (r 1))).fun_add (hq.const_mul (r 2))
  have htot := (hquad.fun_add hlin).fun_add (hasDerivAt_const θ (c_loss P))
  have heq : launchObjAngle P = fun x ↦
      (i_r_of_angle P x * (R 0 0 * i_r_of_angle P x + R 0 1 * (P.i_s_rated * Real.cos x) +
          R 0 2 * (P.i_s_rated * Real.sin x)) +
        (P.i_s_rated * Real.cos x) * (R 1 0 * i_r_of_angle P x +
          R 1 1 * (P.i_s_rated * Real.cos x) + R 1 2 * (P.i_s_rated * Real.sin x)) +
        (P.i_s_rated * Real.sin x) * (R 2 0 * i_r_of_angle P x +
          R 2 1 * (P.i_s_rated * Real.cos x) + R 2 2 * (P.i_s_rated * Real.sin x))) +
      (r 0 * i_r_of_angle P x + r 1 * (P.i_s_rated * Real.cos x) +
        r 2 * (P.i_s_rated * Real.sin x)) + c_loss P := by
    ext x
    simp only [launchObjAngle_def, reducedLoss_def, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, statorCircleCurrent_zero, statorCircleCurrent_one,
      statorCircleCurrent_two, R, r]
  rw [heq]
  exact htot

/-- Bivariate trigonometric polynomial of total degree at most $5$ in $(C, S) = (\cos\theta,
\sin\theta)$ obtained by clearing $(L_{rd} i_{s,\mathrm{r}})^2 \sin^3\theta$ from
$\frac{d}{d\theta}\pi(i(\theta))$ (Section 3.2). -/
def launchTrigNum (P : WRSMParameters) (C S : ℝ) : ℝ :=
  let R00 := R_eff P 0 0
  let R01s := R_eff P 0 1 + R_eff P 1 0
  let R02s := R_eff P 0 2 + R_eff P 2 0
  let R11 := R_eff P 1 1
  let R12s := R_eff P 1 2 + R_eff P 2 1
  let R22 := R_eff P 2 2
  let r0 := r_eff P 0
  let r1 := r_eff P 1
  let r2 := r_eff P 2
  let isr := P.i_s_rated
  (-2 * P.T_p * isr * P.ψ_q * R00) * S ^ 2 +
  (-isr ^ 2 * (-2 * P.L_d * P.T_p * R00 + 2 * P.L_q * P.T_p * R00 +
    P.L_rd * P.T_p * R01s + P.L_rd * P.ψ_q * r0 - 2 * P.ψ_d * P.ψ_q * R00)) * S ^ 3 +
  (isr ^ 3 * (P.L_d * P.L_rd * r0 - 2 * P.L_d * P.ψ_d * R00 + 2 * P.L_dq * P.ψ_q * R00 -
    P.L_q * P.L_rd * r0 + 2 * P.L_q * P.ψ_d * R00 - P.L_rd ^ 2 * r1 +
    P.L_rd * P.ψ_d * R01s - P.L_rd * P.ψ_q * R02s)) * S ^ 4 +
  (-isr ^ 4 * (2 * P.L_d * P.L_dq * R00 - P.L_d * P.L_rd * R02s -
    2 * P.L_dq * P.L_q * R00 - P.L_dq * P.L_rd * R01s +
    P.L_q * P.L_rd * R02s + P.L_rd ^ 2 * R12s)) * S ^ 5 +
  (-2 * P.T_p ^ 2 * R00) * C +
  (-P.T_p * isr * (P.L_rd * r0 - 2 * P.ψ_d * R00)) * C * S +
  (-2 * isr ^ 2 * R00 * (2 * P.L_dq * P.T_p + P.ψ_q ^ 2)) * C * S ^ 2 +
  (-isr ^ 3 * (-4 * P.L_d * P.ψ_q * R00 + 3 * P.L_dq * P.L_rd * r0 -
    6 * P.L_dq * P.ψ_d * R00 + 4 * P.L_q * P.ψ_q * R00 - P.L_rd ^ 2 * r2 +
    P.L_rd * P.ψ_d * R02s + 2 * P.L_rd * P.ψ_q * R01s)) * C * S ^ 3 +
  (-2 * isr ^ 4 * (P.L_d ^ 2 * R00 - 2 * P.L_d * P.L_q * R00 - P.L_d * P.L_rd * R01s -
    3 * P.L_dq ^ 2 * R00 + 2 * P.L_dq * P.L_rd * R02s + P.L_q ^ 2 * R00 +
    P.L_q * P.L_rd * R01s + P.L_rd ^ 2 * R11 - P.L_rd ^ 2 * R22)) * C * S ^ 4 +
  (-4 * P.T_p * isr * P.ψ_q * R00) * C ^ 2 +
  (-isr ^ 2 * (-2 * P.L_d * P.T_p * R00 + 2 * P.L_q * P.T_p * R00 +
    P.L_rd * P.T_p * R01s + P.L_rd * P.ψ_q * r0 - 2 * P.ψ_d * P.ψ_q * R00)) * C ^ 2 * S +
  (-6 * P.L_dq * isr ^ 3 * P.ψ_q * R00) * C ^ 2 * S ^ 2 +
  (isr ^ 4 * (8 * P.L_d * P.L_dq * R00 - P.L_d * P.L_rd * R02s -
    8 * P.L_dq * P.L_q * R00 - 4 * P.L_dq * P.L_rd * R01s +
    P.L_q * P.L_rd * R02s + P.L_rd ^ 2 * R12s)) * C ^ 2 * S ^ 3 +
  (-2 * isr ^ 2 * R00 * (2 * P.L_dq * P.T_p + P.ψ_q ^ 2)) * C ^ 3 +
  (-isr ^ 3 * (-2 * P.L_d * P.ψ_q * R00 + P.L_dq * P.L_rd * r0 - 2 * P.L_dq * P.ψ_d * R00 +
    2 * P.L_q * P.ψ_q * R00 + P.L_rd * P.ψ_q * R01s)) * C ^ 3 * S +
  (-4 * P.L_dq ^ 2 * isr ^ 4 * R00) * C ^ 3 * S ^ 2 +
  (-4 * P.L_dq * isr ^ 3 * P.ψ_q * R00) * C ^ 4 +
  (P.L_dq * isr ^ 4 * (2 * P.L_d * R00 - 2 * P.L_q * R00 - P.L_rd * R01s)) * C ^ 4 * S +
  (-2 * P.L_dq ^ 2 * isr ^ 4 * R00) * C ^ 5

/-- Clearing $(L_{rd} i_{s,\mathrm{r}})^2 \sin^3\theta$ from the stationarity derivative
$\frac{d}{d\theta}\pi(i(\theta))$ yields the degree-$\le 5$ trigonometric polynomial
`launchTrigNum` evaluated at $(\cos\theta, \sin\theta)$ (Section 3.2). -/
theorem launch_deriv_cleared (P : WRSMParameters) {θ : ℝ}
    (hθ : P.L_rd * P.i_s_rated * Real.sin θ ≠ 0) :
    (P.L_rd * P.i_s_rated) ^ 2 * Real.sin θ ^ 3 * deriv (launchObjAngle P) θ =
      launchTrigNum P (Real.cos θ) (Real.sin θ) := by
  have hLrd : P.L_rd ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hθ)
  have his : P.i_s_rated ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hθ)
  have hsin : Real.sin θ ≠ 0 := right_ne_zero_of_mul hθ
  rw [(hasDerivAt_launchObjAngle P hθ).deriv]
  simp only [launchObjAngle_deriv, i_r_of_angle_deriv, i_r_of_angle_def, γ_launch_deriv,
    γ_launch_def, WRSMInductanceModel.L_δ_def, launchTrigNum]
  field_simp [hLrd, his, hsin]
  ring

private noncomputable def poly10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℝ) : Polynomial ℝ :=
  C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 + C c5 * X ^ 5 +
    C c6 * X ^ 6 + C c7 * X ^ 7 + C c8 * X ^ 8 + C c9 * X ^ 9 + C c10 * X ^ 10

private lemma natDegree_poly10_le (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℝ) :
    (poly10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10).natDegree ≤ 10 := by
  unfold poly10
  repeat
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by simp)))
  exact (natDegree_C (c0 : ℝ)).le.trans (Nat.zero_le _)

/-- Degree-$\le 10$ univariate Weierstrass polynomial $\sum_{k=0}^{10} a_k t^k$ characterizing
stationarity in the stator-current-constrained launch control regime under $t = \tan(\theta/2)$
(Section 3.2). -/
def launchPoly (P : WRSMParameters) : Polynomial ℝ :=
  let R00 := R_eff P 0 0
  let R01s := R_eff P 0 1 + R_eff P 1 0
  let R02s := R_eff P 0 2 + R_eff P 2 0
  let R11 := R_eff P 1 1
  let R12s := R_eff P 1 2 + R_eff P 2 1
  let R22 := R_eff P 2 2
  let r0 := r_eff P 0
  let r1 := r_eff P 1
  let r2 := r_eff P 2
  let isr := P.i_s_rated
  let c0 := -2 * R00 * (P.L_dq * isr ^ 2 + P.T_p + isr * P.ψ_q) ^ 2
  let c1 := -2 * isr * (P.L_dq * isr ^ 2 + P.T_p + isr * P.ψ_q) *
    (-2 * P.L_d * isr * R00 + 2 * P.L_q * isr * R00 + P.L_rd * isr * R01s +
      P.L_rd * r0 - 2 * P.ψ_d * R00)
  let c2 := -6 * R00 * (P.L_dq * isr ^ 2 + P.T_p + isr * P.ψ_q) ^ 2
  let c3 := -4 * isr * (-12 * P.L_d * P.L_dq * isr ^ 3 * R00 +
    2 * P.L_d * P.L_rd * isr ^ 3 * R02s - 4 * P.L_d * P.T_p * isr * R00 -
    6 * P.L_d * isr ^ 2 * P.ψ_q * R00 + 12 * P.L_dq * P.L_q * isr ^ 3 * R00 +
    6 * P.L_dq * P.L_rd * isr ^ 3 * R01s + 5 * P.L_dq * P.L_rd * isr ^ 2 * r0 -
    10 * P.L_dq * isr ^ 2 * P.ψ_d * R00 - 2 * P.L_q * P.L_rd * isr ^ 3 * R02s +
    4 * P.L_q * P.T_p * isr * R00 + 6 * P.L_q * isr ^ 2 * P.ψ_q * R00 -
    2 * P.L_rd ^ 2 * isr ^ 3 * R12s - 2 * P.L_rd ^ 2 * isr ^ 2 * r2 +
    2 * P.L_rd * P.T_p * isr * R01s + P.L_rd * P.T_p * r0 +
    2 * P.L_rd * isr ^ 2 * P.ψ_d * R02s + 3 * P.L_rd * isr ^ 2 * P.ψ_q * R01s +
    2 * P.L_rd * isr * P.ψ_q * r0 - 2 * P.T_p * P.ψ_d * R00 - 4 * isr * P.ψ_d * P.ψ_q * R00)
  let c4 := 4 * (-8 * P.L_d ^ 2 * isr ^ 4 * R00 + 16 * P.L_d * P.L_q * isr ^ 4 * R00 +
    8 * P.L_d * P.L_rd * isr ^ 4 * R01s + 4 * P.L_d * P.L_rd * isr ^ 3 * r0 -
    8 * P.L_d * isr ^ 3 * P.ψ_d * R00 + 31 * P.L_dq ^ 2 * isr ^ 4 * R00 -
    16 * P.L_dq * P.L_rd * isr ^ 4 * R02s - 2 * P.L_dq * P.T_p * isr ^ 2 * R00 +
    12 * P.L_dq * isr ^ 3 * P.ψ_q * R00 - 8 * P.L_q ^ 2 * isr ^ 4 * R00 -
    8 * P.L_q * P.L_rd * isr ^ 4 * R01s - 4 * P.L_q * P.L_rd * isr ^ 3 * r0 +
    8 * P.L_q * isr ^ 3 * P.ψ_d * R00 - 8 * P.L_rd ^ 2 * isr ^ 4 * R11 +
    8 * P.L_rd ^ 2 * isr ^ 4 * R22 - 4 * P.L_rd ^ 2 * isr ^ 3 * r1 +
    4 * P.L_rd * isr ^ 3 * P.ψ_d * R01s - 4 * P.L_rd * isr ^ 3 * P.ψ_q * R02s -
    P.T_p ^ 2 * R00 - 4 * P.T_p * isr * P.ψ_q * R00 - isr ^ 2 * P.ψ_q ^ 2 * R00)
  let c5 := -12 * isr ^ 2 * (14 * P.L_d * P.L_dq * isr ^ 2 * R00 -
    4 * P.L_d * P.L_rd * isr ^ 2 * R02s - 2 * P.L_d * P.T_p * R00 -
    14 * P.L_dq * P.L_q * isr ^ 2 * R00 - 7 * P.L_dq * P.L_rd * isr ^ 2 * R01s +
    4 * P.L_q * P.L_rd * isr ^ 2 * R02s + 2 * P.L_q * P.T_p * R00 +
    4 * P.L_rd ^ 2 * isr ^ 2 * R12s + P.L_rd * P.T_p * R01s +
    P.L_rd * P.ψ_q * r0 - 2 * P.ψ_d * P.ψ_q * R00)
  let c6 := 4 * (8 * P.L_d ^ 2 * isr ^ 4 * R00 - 16 * P.L_d * P.L_q * isr ^ 4 * R00 -
    8 * P.L_d * P.L_rd * isr ^ 4 * R01s + 4 * P.L_d * P.L_rd * isr ^ 3 * r0 -
    8 * P.L_d * isr ^ 3 * P.ψ_d * R00 - 31 * P.L_dq ^ 2 * isr ^ 4 * R00 +
    16 * P.L_dq * P.L_rd * isr ^ 4 * R02s + 2 * P.L_dq * P.T_p * isr ^ 2 * R00 +
    12 * P.L_dq * isr ^ 3 * P.ψ_q * R00 + 8 * P.L_q ^ 2 * isr ^ 4 * R00 +
    8 * P.L_q * P.L_rd * isr ^ 4 * R01s - 4 * P.L_q * P.L_rd * isr ^ 3 * r0 +
    8 * P.L_q * isr ^ 3 * P.ψ_d * R00 + 8 * P.L_rd ^ 2 * isr ^ 4 * R11 -
    8 * P.L_rd ^ 2 * isr ^ 4 * R22 - 4 * P.L_rd ^ 2 * isr ^ 3 * r1 +
    4 * P.L_rd * isr ^ 3 * P.ψ_d * R01s - 4 * P.L_rd * isr ^ 3 * P.ψ_q * R02s +
    P.T_p ^ 2 * R00 - 4 * P.T_p * isr * P.ψ_q * R00 + isr ^ 2 * P.ψ_q ^ 2 * R00)
  let c7 := 4 * isr * (12 * P.L_d * P.L_dq * isr ^ 3 * R00 -
    2 * P.L_d * P.L_rd * isr ^ 3 * R02s + 4 * P.L_d * P.T_p * isr * R00 -
    6 * P.L_d * isr ^ 2 * P.ψ_q * R00 - 12 * P.L_dq * P.L_q * isr ^ 3 * R00 -
    6 * P.L_dq * P.L_rd * isr ^ 3 * R01s + 5 * P.L_dq * P.L_rd * isr ^ 2 * r0 -
    10 * P.L_dq * isr ^ 2 * P.ψ_d * R00 + 2 * P.L_q * P.L_rd * isr ^ 3 * R02s -
    4 * P.L_q * P.T_p * isr * R00 + 6 * P.L_q * isr ^ 2 * P.ψ_q * R00 +
    2 * P.L_rd ^ 2 * isr ^ 3 * R12s - 2 * P.L_rd ^ 2 * isr ^ 2 * r2 -
    2 * P.L_rd * P.T_p * isr * R01s + P.L_rd * P.T_p * r0 +
    2 * P.L_rd * isr ^ 2 * P.ψ_d * R02s + 3 * P.L_rd * isr ^ 2 * P.ψ_q * R01s -
    2 * P.L_rd * isr * P.ψ_q * r0 - 2 * P.T_p * P.ψ_d * R00 + 4 * isr * P.ψ_d * P.ψ_q * R00)
  let c8 := 6 * R00 * (P.L_dq * isr ^ 2 + P.T_p - isr * P.ψ_q) ^ 2
  let c9 := 2 * isr * (P.L_dq * isr ^ 2 + P.T_p - isr * P.ψ_q) *
    (2 * P.L_d * isr * R00 - 2 * P.L_q * isr * R00 - P.L_rd * isr * R01s +
      P.L_rd * r0 - 2 * P.ψ_d * R00)
  let c10 := 2 * R00 * (P.L_dq * isr ^ 2 + P.T_p - isr * P.ψ_q) ^ 2
  poly10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10

private lemma launchPoly_natDegree_le_aux (P : WRSMParameters) :
    (launchPoly P).natDegree ≤ 10 :=
  natDegree_poly10_le _ _ _ _ _ _ _ _ _ _ _

/-- The launch-control Weierstrass polynomial has degree at most $10$ (Section 3.2). -/
theorem launchPoly_natDegree_le (P : WRSMParameters) :
    (launchPoly P).natDegree ≤ 10 := launchPoly_natDegree_le_aux P

private lemma launch_weierstrass_rel_aux (P : WRSMParameters) (t : ℝ) :
    (launchPoly P).eval t =
      (1 + t ^ 2) ^ 5 * launchTrigNum P ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) := by
  simp only [launchPoly, poly10, launchTrigNum, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [one_add_sq_ne_zero t]
  ring
/-- Algebraic Weierstrass substitution identity connecting `launchPoly` and `launchTrigNum`
(Section 3.2). -/
theorem launch_weierstrass_rel (P : WRSMParameters) (t : ℝ) :
    (launchPoly P).eval t =
      (1 + t ^ 2) ^ 5 * launchTrigNum P ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) :=
  launch_weierstrass_rel_aux P t

/-- Stationarity equivalence in the launch control regime: for $t \neq 0$ and
$L_{rd} i_{s,\mathrm{r}} \neq 0$, $t$ is a root of the degree-$\le 10$ polynomial `launchPoly` if
and only if $\theta = 2\arctan t$ is a stationary point of $\pi(i(\theta))$ (Section 3.2). -/
theorem launch_stationary_weierstrass_iff (P : WRSMParameters) {t : ℝ}
    (ht : t ≠ 0) (hL : P.L_rd * P.i_s_rated ≠ 0) :
    (launchPoly P).eval t = 0 ↔ deriv (launchObjAngle P) (2 * Real.arctan t) = 0 := by
  have hsin : Real.sin (2 * Real.arctan t) ≠ 0 := sin_two_arctan_ne_zero ht
  have hθ : P.L_rd * P.i_s_rated * Real.sin (2 * Real.arctan t) ≠ 0 := mul_ne_zero hL hsin
  have hfac1 : (1 + t ^ 2) ^ 5 ≠ 0 := pow_ne_zero 5 (one_add_sq_ne_zero t)
  have hfac2 : (P.L_rd * P.i_s_rated) ^ 2 * Real.sin (2 * Real.arctan t) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hL) (pow_ne_zero 3 hsin)
  rw [launch_weierstrass_rel, ← cos_two_arctan t, ← sin_two_arctan t,
    ← launch_deriv_cleared P hθ, mul_eq_zero, mul_eq_zero]
  simp [hfac1, hfac2]

/-! ### Section 3.4 & Appendix B: Fully Constrained Regime (Forceful Fast Driving) -/

/-- Quadratic $i_r^2$-coefficient $a_2(\theta) = L_{rd}^2$ of the voltage constraint along the
stator circle (Section 3.4). -/
def voltageCircleA (M : WRSMInductanceModel) : ℝ :=
  M.L_rd ^ 2
private lemma voltageCircleA_def_aux (M : WRSMInductanceModel) :
    voltageCircleA M = M.L_rd ^ 2 := rfl
theorem voltageCircleA_def (M : WRSMInductanceModel) :
    voltageCircleA M = M.L_rd ^ 2 := voltageCircleA_def_aux _

/-- Linear $i_r$-coefficient $b_2(\theta)$ of the voltage constraint along the stator circle
(Section 3.4). -/
def voltageCircleB (M : WRSMInductanceModel) (i_sr θ : ℝ) : ℝ :=
  2 * M.L_rd * (M.L_d * i_sr * Real.cos θ + M.L_dq * i_sr * Real.sin θ + M.ψ_d)
private lemma voltageCircleB_def_aux (M : WRSMInductanceModel) (i_sr θ : ℝ) :
    voltageCircleB M i_sr θ =
      2 * M.L_rd * (M.L_d * i_sr * Real.cos θ + M.L_dq * i_sr * Real.sin θ + M.ψ_d) := rfl
theorem voltageCircleB_def (M : WRSMInductanceModel) (i_sr θ : ℝ) :
    voltageCircleB M i_sr θ =
      2 * M.L_rd * (M.L_d * i_sr * Real.cos θ + M.L_dq * i_sr * Real.sin θ + M.ψ_d) :=
  voltageCircleB_def_aux _ _ _

/-- Constant $i_r^0$-term $c_2(\theta)$ of the voltage constraint along the stator circle
(Section 3.4). -/
def voltageCircleC (P : WRSMParameters) (i_sr θ : ℝ) : ℝ :=
  (P.L_d * i_sr * Real.cos θ + P.L_dq * i_sr * Real.sin θ + P.ψ_d) ^ 2 +
    (P.L_dq * i_sr * Real.cos θ + P.L_q * i_sr * Real.sin θ + P.ψ_q) ^ 2 - (v_bar P) ^ 2
private lemma voltageCircleC_def_aux (P : WRSMParameters) (i_sr θ : ℝ) :
    voltageCircleC P i_sr θ =
      (P.L_d * i_sr * Real.cos θ + P.L_dq * i_sr * Real.sin θ + P.ψ_d) ^ 2 +
        (P.L_dq * i_sr * Real.cos θ + P.L_q * i_sr * Real.sin θ + P.ψ_q) ^ 2 -
        (v_bar P) ^ 2 := rfl
theorem voltageCircleC_def (P : WRSMParameters) (i_sr θ : ℝ) :
    voltageCircleC P i_sr θ =
      (P.L_d * i_sr * Real.cos θ + P.L_dq * i_sr * Real.sin θ + P.ψ_d) ^ 2 +
        (P.L_dq * i_sr * Real.cos θ + P.L_q * i_sr * Real.sin θ + P.ψ_q) ^ 2 -
        (v_bar P) ^ 2 :=
  voltageCircleC_def_aux _ _ _

/-- Along the stator circle, the field-weakening voltage quadratic is quadratic in $i_r$ with
coefficients `voltageCircleA`, `voltageCircleB`, `voltageCircleC` (Section 3.4). -/
theorem statorCircle_voltage_quad_in_ir (P : WRSMParameters) (i_r i_sr θ : ℝ) :
    voltageQuad P (statorCircleCurrent i_r i_sr θ) =
      voltageCircleA P.toWRSMInductanceModel * i_r ^ 2 +
        voltageCircleB P.toWRSMInductanceModel i_sr θ * i_r +
        voltageCircleC P i_sr θ := by
  rw [← norm_sq_flux_dq_sub_v_bar_sq]
  simp only [WRSMInductanceModel.fluxMap_one_coord, WRSMInductanceModel.fluxMap_two_coord,
    statorCircleCurrent_zero, statorCircleCurrent_one, statorCircleCurrent_two,
    voltageCircleA_def, voltageCircleB_def, voltageCircleC_def]
  ring

/-- Degree-$\le 4$ homogeneous bivariate trigonometric polynomial in $(C, S) = (\cos\theta,
\sin\theta)$ obtained by substituting $i_r = i_r(\theta)$ into the voltage constraint and clearing
$\omega^2 i_{s,\mathrm{r}}^2 \sin^2\theta$ (Section 3.4, Appendix B). -/
def forcefulTrigNum (P : WRSMParameters) (C S : ℝ) : ℝ :=
  let isr := P.i_s_rated
  let ω := P.ω
  (P.T_p ^ 2 * ω ^ 2) +
  (isr ^ 2 * (ω * P.ψ_q - P.v_max) * (ω * P.ψ_q + P.v_max)) * S ^ 2 +
  (2 * P.L_q * isr ^ 3 * ω ^ 2 * P.ψ_q) * S ^ 3 +
  (P.L_q ^ 2 * isr ^ 4 * ω ^ 2) * S ^ 4 +
  (2 * P.T_p * isr * ω ^ 2 * P.ψ_q) * C +
  (2 * P.L_q * P.T_p * isr ^ 2 * ω ^ 2) * C * S +
  (2 * P.L_dq * isr ^ 3 * ω ^ 2 * P.ψ_q) * C * S ^ 2 +
  (2 * P.L_dq * P.L_q * isr ^ 4 * ω ^ 2) * C * S ^ 3 +
  (isr ^ 2 * ω ^ 2 * (2 * P.L_dq * P.T_p + P.ψ_q ^ 2)) * C ^ 2 +
  (2 * P.L_q * isr ^ 3 * ω ^ 2 * P.ψ_q) * C ^ 2 * S +
  (isr ^ 4 * ω ^ 2 * (P.L_dq ^ 2 + P.L_q ^ 2)) * C ^ 2 * S ^ 2 +
  (2 * P.L_dq * isr ^ 3 * ω ^ 2 * P.ψ_q) * C ^ 3 +
  (2 * P.L_dq * P.L_q * isr ^ 4 * ω ^ 2) * C ^ 3 * S +
  (P.L_dq ^ 2 * isr ^ 4 * ω ^ 2) * C ^ 4

private lemma forceful_voltage_cleared_aux (P : WRSMParameters) {θ : ℝ}
    (hLrd : P.L_rd ≠ 0) (his : P.i_s_rated ≠ 0) (hsin : Real.sin θ ≠ 0) (hω : P.ω ≠ 0) :
    P.ω ^ 2 * (P.i_s_rated * Real.sin θ) ^ 2 *
      voltageQuad P (statorCircleCurrent (i_r_of_angle P θ) P.i_s_rated θ) =
      forcefulTrigNum P (Real.cos θ) (Real.sin θ) := by
  have hden : P.L_rd * P.i_s_rated * Real.sin θ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hLrd his) hsin
  have hω2 : P.ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rw [statorCircle_voltage_quad_in_ir]
  simp only [voltageCircleA_def, voltageCircleB_def, voltageCircleC_def, v_bar_def,
    i_r_of_angle_def, γ_launch_def, WRSMInductanceModel.L_δ_def, forcefulTrigNum, div_pow, sq_abs]
  field_simp [hden, hω2]
  ring

/-- Clearing $\omega^2 (i_{s,\mathrm{r}} \sin\theta)^2$ from the voltage quadratic at
$i_r = i_r(\theta)$ yields `forcefulTrigNum` evaluated at $(\cos\theta, \sin\theta)$
(Section 3.4). -/
theorem forceful_voltage_cleared (P : WRSMParameters) {θ : ℝ}
    (hLrd : P.L_rd ≠ 0) (his : P.i_s_rated ≠ 0) (hsin : Real.sin θ ≠ 0) (hω : P.ω ≠ 0) :
    P.ω ^ 2 * (P.i_s_rated * Real.sin θ) ^ 2 *
      voltageQuad P (statorCircleCurrent (i_r_of_angle P θ) P.i_s_rated θ) =
      forcefulTrigNum P (Real.cos θ) (Real.sin θ) :=
  forceful_voltage_cleared_aux P hLrd his hsin hω

private noncomputable def poly8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) : Polynomial ℝ :=
  C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 + C c5 * X ^ 5 +
    C c6 * X ^ 6 + C c7 * X ^ 7 + C c8 * X ^ 8
private lemma natDegree_poly8_le (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) :
    (poly8 c0 c1 c2 c3 c4 c5 c6 c7 c8).natDegree ≤ 8 := by
  unfold poly8
  repeat
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by simp)))
  exact (natDegree_C (c0 : ℝ)).le.trans (Nat.zero_le _)

/-- Exact degree-$\le 8$ univariate Weierstrass polynomial $\sum_{k=0}^8 c_k t^k$ obtained by
substituting $\cos\theta = (1 - t^2)/(1 + t^2)$, $\sin\theta = 2t/(1 + t^2)$ into the
eliminated voltage equation and multiplying by $(1 + t^2)^4$ (Section 3.4, Appendix B). -/
def forcefulPolyExact (P : WRSMParameters) : Polynomial ℝ :=
  let isr := P.i_s_rated
  let ω := P.ω
  let c0 := ω ^ 2 * (P.L_dq * isr ^ 2 + P.T_p + isr * P.ψ_q) ^ 2
  let c1 := 4 * P.L_q * isr ^ 2 * ω ^ 2 * (P.L_dq * isr ^ 2 + P.T_p + isr * P.ψ_q)
  let c2 := 4 * (P.L_dq * isr ^ 3 * ω ^ 2 * P.ψ_q + P.L_q ^ 2 * isr ^ 4 * ω ^ 2 +
    P.T_p ^ 2 * ω ^ 2 + P.T_p * isr * ω ^ 2 * P.ψ_q + isr ^ 2 * ω ^ 2 * P.ψ_q ^ 2 -
    isr ^ 2 * P.v_max ^ 2)
  let c3 := 4 * P.L_q * isr ^ 2 * ω ^ 2 * (P.L_dq * isr ^ 2 + P.T_p + 3 * isr * P.ψ_q)
  let c4 := -2 * (P.L_dq ^ 2 * isr ^ 4 * ω ^ 2 + 2 * P.L_dq * P.T_p * isr ^ 2 * ω ^ 2 -
    4 * P.L_q ^ 2 * isr ^ 4 * ω ^ 2 - 3 * P.T_p ^ 2 * ω ^ 2 -
    3 * isr ^ 2 * ω ^ 2 * P.ψ_q ^ 2 + 4 * isr ^ 2 * P.v_max ^ 2)
  let c5 := -4 * P.L_q * isr ^ 2 * ω ^ 2 * (P.L_dq * isr ^ 2 + P.T_p - 3 * isr * P.ψ_q)
  let c6 := -4 * (P.L_dq * isr ^ 3 * ω ^ 2 * P.ψ_q - P.L_q ^ 2 * isr ^ 4 * ω ^ 2 -
    P.T_p ^ 2 * ω ^ 2 + P.T_p * isr * ω ^ 2 * P.ψ_q - isr ^ 2 * ω ^ 2 * P.ψ_q ^ 2 +
    isr ^ 2 * P.v_max ^ 2)
  let c7 := -4 * P.L_q * isr ^ 2 * ω ^ 2 * (P.L_dq * isr ^ 2 + P.T_p - isr * P.ψ_q)
  let c8 := ω ^ 2 * (P.L_dq * isr ^ 2 + P.T_p - isr * P.ψ_q) ^ 2
  poly8 c0 c1 c2 c3 c4 c5 c6 c7 c8
private lemma forcefulPolyExact_natDegree_le_aux (P : WRSMParameters) :
    (forcefulPolyExact P).natDegree ≤ 8 := natDegree_poly8_le _ _ _ _ _ _ _ _ _
/-- The exact forceful-fast-driving Weierstrass polynomial has degree at most $8$
(Section 3.4, Appendix B). -/
theorem forcefulPolyExact_natDegree_le (P : WRSMParameters) :
    (forcefulPolyExact P).natDegree ≤ 8 := forcefulPolyExact_natDegree_le_aux P

private lemma forceful_weierstrass_rel_aux (P : WRSMParameters) (t : ℝ) :
    (forcefulPolyExact P).eval t =
      (1 + t ^ 2) ^ 4 * forcefulTrigNum P ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) := by
  simp only [forcefulPolyExact, poly8, forcefulTrigNum, eval_add, eval_mul, eval_pow, eval_C,
    eval_X]
  field_simp [one_add_sq_ne_zero t]
  ring
/-- Algebraic Weierstrass substitution identity connecting `forcefulPolyExact` and
`forcefulTrigNum` (Section 3.4, Appendix B). -/
theorem forceful_weierstrass_rel (P : WRSMParameters) (t : ℝ) :
    (forcefulPolyExact P).eval t =
      (1 + t ^ 2) ^ 4 * forcefulTrigNum P ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) :=
  forceful_weierstrass_rel_aux P t

/-- Exact characterization of forceful fast driving feasibility: for $t \neq 0$, $L_{rd} \neq 0$,
$i_{s,\mathrm{r}} \neq 0$, and $\omega \neq 0$, setting $\theta = 2\arctan t$ and
$i_r = i_r(\theta)$, the stator-circle current simultaneously satisfies the torque constraint
and voltage boundary constraint if and only if `forcefulPolyExact` vanishes at $t$
(Section 3.4, Appendix B). -/
theorem forceful_feasible_weierstrass_iff (P : WRSMParameters) {t : ℝ}
    (ht : t ≠ 0) (hLrd : P.L_rd ≠ 0) (his : P.i_s_rated ≠ 0) (hω : P.ω ≠ 0) :
    let θ := 2 * Real.arctan t
    let i_r := i_r_of_angle P θ
    (torqueQuad P.toWRSMInductanceModel (statorCircleCurrent i_r P.i_s_rated θ) = P.T_p ∧
      voltageQuad P (statorCircleCurrent i_r P.i_s_rated θ) = 0) ↔
      (forcefulPolyExact P).eval t = 0 := by
  dsimp only
  have hsin : Real.sin (2 * Real.arctan t) ≠ 0 := sin_two_arctan_ne_zero ht
  have hθ : P.L_rd * P.i_s_rated * Real.sin (2 * Real.arctan t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hLrd his) hsin
  have htorq : torqueQuad P.toWRSMInductanceModel
      (statorCircleCurrent (i_r_of_angle P (2 * Real.arctan t)) P.i_s_rated (2 * Real.arctan t)) =
      P.T_p :=
    (statorCircle_torque_iff P hθ _).mpr rfl
  have hfac1 : (1 + t ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 (one_add_sq_ne_zero t)
  have hfac2 : P.ω ^ 2 * (P.i_s_rated * Real.sin (2 * Real.arctan t)) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hω) (pow_ne_zero 2 (mul_ne_zero his hsin))
  rw [forceful_weierstrass_rel, ← cos_two_arctan t, ← sin_two_arctan t,
    ← forceful_voltage_cleared P hLrd his hsin hω, mul_eq_zero, mul_eq_zero]
  simp [htorq, hfac1, hfac2]

/-! ### Appendix B Degree-4 Polynomial and Counterexample -/

private noncomputable def poly4 (a0 a1 a2 a3 a4 : ℝ) : Polynomial ℝ :=
  C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4
private lemma natDegree_poly4_le (a0 a1 a2 a3 a4 : ℝ) :
    (poly4 a0 a1 a2 a3 a4).natDegree ≤ 4 := by
  unfold poly4
  repeat
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by simp)))
  exact (natDegree_C (a0 : ℝ)).le.trans (Nat.zero_le _)

/-- Degree-$\le 4$ polynomial $p(t) = a_0 + a_1 t + a_2 t^2 + a_3 t^3 + a_4 t^4$ stated in
Appendix B (`app:caseC`) for the forceful fast driving regime. -/
def forcefulPolyAppB (P : WRSMParameters) : Polynomial ℝ :=
  let isr := P.i_s_rated
  let ω := P.ω
  let a0 := P.L_rd ^ 2 * ω ^ 2 * (P.T_p + isr * P.ψ_q + P.L_dq * isr ^ 2) ^ 2
  let a1 := 4 * P.L_rd ^ 2 * P.L_q * ω ^ 2 * isr ^ 2 *
    (P.T_p + isr * P.ψ_q + P.L_dq * isr ^ 2)
  let a2 := 2 * P.L_rd ^ 2 * (ω ^ 2 * ((P.T_p - P.L_dq * isr ^ 2) ^ 2 +
    isr ^ 2 * P.ψ_q ^ 2 + 2 * (P.L_q ^ 2 - P.L_dq ^ 2) * isr ^ 4) -
    2 * isr ^ 2 * P.v_max ^ 2)
  let a3 := a1
  let a4 := P.L_rd ^ 2 * ω ^ 2 * (P.T_p - isr * P.ψ_q + P.L_dq * isr ^ 2) ^ 2
  poly4 a0 a1 a2 a3 a4
private lemma forcefulPolyAppB_natDegree_le_aux (P : WRSMParameters) :
    (forcefulPolyAppB P).natDegree ≤ 4 := natDegree_poly4_le _ _ _ _ _
/-- Appendix B's stated polynomial has degree at most $4$ (Appendix B). -/
theorem forcefulPolyAppB_natDegree_le (P : WRSMParameters) :
    (forcefulPolyAppB P).natDegree ≤ 4 := forcefulPolyAppB_natDegree_le_aux P

/-- Explicit non-degenerate WRSM parameters witnessing that Appendix B's degree-4 polynomial
omits higher-order $(1 + t^2)^4$ Weierstrass terms and fails to vanish at genuine feasible
operating points in the forceful fast driving regime (Appendix B). -/
def appBCounterexampleParams : WRSMParameters where
  L_r := 3; L_d := 4; L_q := 3; L_rd := 2; L_dq := 0
  ψ_r := 0; ψ_d := 0; ψ_q := 0
  R := Matrix.diagonal ![1, 1, 1]; G := Matrix.diagonal ![0, 1, 1]
  ω := 1; i_r_rated := 10; i_s_rated := 1; v_max := 5; T_p := 4

private lemma appB_counterexample_eval_ne :
    (forcefulPolyAppB appBCounterexampleParams).eval 1 ≠ 0 := by
  simp only [forcefulPolyAppB, poly4, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  norm_num [appBCounterexampleParams]

/-- Counterexample to Appendix B (`app:caseC`): on `appBCounterexampleParams`, the operating
point at $t = 1$ ($\theta = 2\arctan 1 = \pi/2$, $i = [2, 0, 1]^\top$, $\lambda = [6, 4, 3]^\top$)
is strictly feasible for $(\mathcal{P})$ with $R \succ 0$ and $G \succeq 0$, simultaneously
saturates the stator current limit (C3), voltage limit (C4), and torque constraint (C5), and
annihilates `forcefulPolyExact`, whereas `forcefulPolyAppB` evaluates to $384 \neq 0$. -/
theorem appB_degree4_counterexample :
    ∃ (P : WRSMParameters) (t : ℝ),
      0 < P.L_rd ∧ 0 < P.i_s_rated ∧ 0 < P.i_r_rated ∧
      0 < P.v_max ∧ 0 < P.ω ∧ 0 < P.T_p ∧
      P.R.PosDef ∧ P.G.PosSemidef ∧ t ≠ 0 ∧
      let θ := 2 * Real.arctan t
      let i := statorCircleCurrent (i_r_of_angle P θ) P.i_s_rated θ
      let lam := P.toWRSMInductanceModel.fluxMap i
      IsFeasible P i lam ∧
      (i 1) ^ 2 + (i 2) ^ 2 = P.i_s_rated ^ 2 ∧
      voltageQuad P i = 0 ∧
      torqueQuad P.toWRSMInductanceModel i = P.T_p ∧
      (forcefulPolyExact P).eval t = 0 ∧
      (forcefulPolyAppB P).eval t ≠ 0 := by
  refine ⟨appBCounterexampleParams, 1, by norm_num [appBCounterexampleParams],
    by norm_num [appBCounterexampleParams], by norm_num [appBCounterexampleParams],
    by norm_num [appBCounterexampleParams], by norm_num [appBCounterexampleParams],
    by norm_num [appBCounterexampleParams], ?_, ?_, one_ne_zero, ?_⟩
  · refine Matrix.PosDef.diagonal fun a ↦ ?_
    fin_cases a <;> norm_num [appBCounterexampleParams]
  · refine Matrix.PosSemidef.diagonal fun a ↦ ?_
    fin_cases a <;> norm_num [appBCounterexampleParams]
  · dsimp only
    have hcos : Real.cos (2 * Real.arctan 1) = 0 := by rw [cos_two_arctan]; norm_num
    have hsin : Real.sin (2 * Real.arctan 1) = 1 := by rw [sin_two_arctan]; norm_num
    have hir : i_r_of_angle appBCounterexampleParams (2 * Real.arctan 1) = 2 := by
      rw [i_r_of_angle_def, γ_launch_def, hcos, hsin]; norm_num [appBCounterexampleParams]
    have hθ : appBCounterexampleParams.L_rd * appBCounterexampleParams.i_s_rated *
        Real.sin (2 * Real.arctan 1) ≠ 0 := by rw [hsin]; norm_num [appBCounterexampleParams]
    have htorq : torqueQuad appBCounterexampleParams.toWRSMInductanceModel
        (statorCircleCurrent (i_r_of_angle appBCounterexampleParams (2 * Real.arctan 1))
          appBCounterexampleParams.i_s_rated (2 * Real.arctan 1)) =
        appBCounterexampleParams.T_p :=
      (statorCircle_torque_iff appBCounterexampleParams hθ _).mpr rfl
    have hvquad : voltageQuad appBCounterexampleParams
        (statorCircleCurrent (i_r_of_angle appBCounterexampleParams (2 * Real.arctan 1))
          appBCounterexampleParams.i_s_rated (2 * Real.arctan 1)) = 0 := by
      rw [statorCircle_voltage_quad_in_ir]
      simp only [voltageCircleA_def, voltageCircleB_def, voltageCircleC_def, v_bar_def,
        hir, hcos, hsin]
      norm_num [appBCounterexampleParams]
    have hexact : (forcefulPolyExact appBCounterexampleParams).eval 1 = 0 :=
      (forceful_feasible_weierstrass_iff appBCounterexampleParams one_ne_zero
        (by norm_num [appBCounterexampleParams]) (by norm_num [appBCounterexampleParams])
        (by norm_num [appBCounterexampleParams])).mp ⟨htorq, hvquad⟩
    rw [isFeasible_iff_sq appBCounterexampleParams
      (by norm_num [appBCounterexampleParams]) (by norm_num [appBCounterexampleParams])]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, rfl⟩, statorCircle_norm_sq _ _ _, hvquad, htorq, hexact,
      appB_counterexample_eval_ne⟩
    · simp only [statorCircleCurrent_zero, hir]; norm_num
    · simp only [statorCircleCurrent_zero, hir]; norm_num [appBCounterexampleParams]
    · exact (statorCircle_norm_sq _ _ _).le
    · rw [voltage_constraint_iff_quad appBCounterexampleParams
        (by norm_num [appBCounterexampleParams])]
      exact hvquad.le
    · rw [torque_eq_quad]; exact htorq

end Papers.arxiv_2604_17165

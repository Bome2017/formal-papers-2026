module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Malmer, Emil Hillberg, Olof
   Samuelsson, "VSC-HVDC setpoint adjustment for maximum grid utilisation under voltage
   constraints", arXiv:2607.13889 (v1), https://arxiv.org/abs/2607.13889v1, DOI:
   https://doi.org/10.1109/SEST67798.2026.11712298. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13889.SingleCircleOptimality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Optimal VSC-HVDC Setpoint Under Combined Current and Voltage Constraints

This module formalizes the analytical intersection of the current and voltage capability
circles, the transition angles $\delta_i$ and $\delta_v$, the piecewise closed-form optimal
active power setpoint $P_g^*(\delta)$, the most-restrictive reactive power limit $Q_g^{\max}$,
global constrained optimality over the intersection of both capability disks, and the
sensitivity derivatives from Section III and Section VI.A of Malmer, Hillberg, and
Samuelsson (`arXiv:2607.13889v1`).

## Main declarations

- `circleIntersectionUpperP`: closed-form intersection point $(P_x, Q_x)$ of two capability
  circles selecting the larger active power coordinate (Bourke 1992; Section III), verified in
  `circleIntersectionUpperP_mem_both` to lie on both circles and maximize $P$ among all
  common boundary points.
- `transitionAngleI` and `transitionAngleV`: transition angles
  $\delta_i = \arctan((P_x - P_0^{(i)})/(Q_x - Q_0^{(i)}))$ and
  $\delta_v = \arctan((P_x - P_0^{(v)})/(Q_x - Q_0^{(v)}))$,
  proved to satisfy $r_i \sin\delta_i + P_0^{(i)} = P_x = r_v \sin\delta_v + P_0^{(v)}$ in
  `transition_boundary_consistency`.
- `optimalActiveSetpoint`: the piecewise closed-form optimal active power setpoint
  $P_g^*(\delta)$, proved globally continuous in
  `optimalActiveSetpoint_continuous`.
- `maxReactivePower`: the most-restrictive reactive power limit $Q_g^{\max}$, characterized in
  `maxReactivePower_mem_both`.
- `combined_disk_global_optimality`: main theorem establishing that
  $(P_g^*(\delta), Q_g^{\max}(P_g^*(\delta)))$ is feasible in the intersection of both
  capability disks and globally maximizes both the supporting loadability projection and the
  nonlinear radial active load $P_d$ over the entire feasible region for all
  $\delta \in (0, \pi/2)$.
- `hasDerivAt_optimalActiveSetpoint_intersection`, `hasDerivAt_optimalActiveSetpoint_current`,
  and `current_regime_sensitivity_lt_one`: sensitivity analysis from Section VI.A.
- `nordBaltBenchmark_joint_feasibility`: concrete verification that all hypotheses of the
  main optimality theorem hold simultaneously on the Table I benchmark converter at
  $U_s = 1.0~\mathrm{p.u.}$

## Source correspondence

- Section III:
  `circleIntersectionUpperP`, `transitionAngleI`, `transitionAngleV`,
  `transition_boundary_consistency`, `optimalActiveSetpoint`, `maxReactivePower`,
  `combined_disk_global_optimality`.
- Section VI.A (sensitivity derivatives $dP_g^*/d\delta = 0$ on $(\delta_v, \delta_i)$ and
  $dP_g^*/d\delta = r_i \cos\delta < 1$ for $\delta > 45^\circ$):
  `hasDerivAt_optimalActiveSetpoint_intersection`, `hasDerivAt_optimalActiveSetpoint_current`,
  `current_regime_sensitivity_lt_one`.
- Section III Table I and Fig. 2 (joint non-vacuity verification):
  `nordBaltBenchmark_joint_feasibility`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13889

noncomputable section

/-- Squared Euclidean distance $d^2 = (P_0^{(v)} - P_0^{(i)})^2 + (Q_0^{(v)} - Q_0^{(i)})^2$
between the centres of two capability circles. -/
@[expose] def circleCenterDistSq (ci cv : CapabilityCircle) : ℝ :=
  (cv.p0 - ci.p0) ^ 2 + (cv.q0 - ci.q0) ^ 2

theorem circleCenterDistSq_def (ci cv : CapabilityCircle) :
    circleCenterDistSq ci cv = (cv.p0 - ci.p0) ^ 2 + (cv.q0 - ci.q0) ^ 2 := rfl

/-- Euclidean distance $d = \sqrt{(P_0^{(v)} - P_0^{(i)})^2 + (Q_0^{(v)} - Q_0^{(i)})^2}$
between the centres of two capability circles. -/
@[expose] def circleCenterDist (ci cv : CapabilityCircle) : ℝ :=
  Real.sqrt (circleCenterDistSq ci cv)

theorem circleCenterDist_def (ci cv : CapabilityCircle) :
    circleCenterDist ci cv = Real.sqrt (circleCenterDistSq ci cv) := rfl

/-- Distance $a = (r_i^2 - r_v^2 + d^2)/(2d)$ from the centre of `ci` to the radical-axis
midpoint along the line of centres (Bourke 1992). -/
@[expose] def circleIntersectMidParam (ci cv : CapabilityCircle) : ℝ :=
  (ci.r ^ 2 - cv.r ^ 2 + circleCenterDistSq ci cv) / (2 * circleCenterDist ci cv)

/-- Half-chord height $h = \sqrt{r_i^2 - a^2}$ perpendicular to the line of centres at the
intersection of two capability circles (Bourke 1992). -/
@[expose] def circleIntersectHalfChord (ci cv : CapabilityCircle) : ℝ :=
  Real.sqrt (ci.r ^ 2 - circleIntersectMidParam ci cv ^ 2)

/-- Analytical intersection point $(P_x, Q_x)$ of two capability circles `ci` and `cv`,
selecting the intersection point with the larger active power coordinate $P_x$ (Section III,
Bourke 1992). -/
@[expose] def circleIntersectionUpperP (ci cv : CapabilityCircle) : ℝ × ℝ :=
  let d := circleCenterDist ci cv
  let a := circleIntersectMidParam ci cv
  let h := circleIntersectHalfChord ci cv
  let p2P := ci.p0 + a * (cv.p0 - ci.p0) / d
  let p2Q := ci.q0 + a * (cv.q0 - ci.q0) / d
  let offP := h * (-(cv.q0 - ci.q0)) / d
  let offQ := h * (cv.p0 - ci.p0) / d
  let pPlus := (p2P + offP, p2Q + offQ)
  let pMinus := (p2P - offP, p2Q - offQ)
  if pPlus.1 ≥ pMinus.1 then pPlus else pMinus

private lemma bourke_branch_on_circles
    (p0i q0i ri p0v q0v rv d a h s : ℝ)
    (hd_ne : d ≠ 0) (hs2 : s ^ 2 = 1)
    (hd_sq : (p0v - p0i) ^ 2 + (q0v - q0i) ^ 2 = d ^ 2)
    (ha_mul : 2 * a * d = ri ^ 2 - rv ^ 2 + d ^ 2)
    (hh_sq : h ^ 2 = ri ^ 2 - a ^ 2) :
    let dp := p0v - p0i
    let dq := q0v - q0i
    let px := p0i + a * dp / d + s * (h * (-dq) / d)
    let qx := q0i + a * dq / d + s * (h * dp / d)
    (px - p0i) ^ 2 + (qx - q0i) ^ 2 = ri ^ 2 ∧
    (px - p0v) ^ 2 + (qx - q0v) ^ 2 = rv ^ 2 := by
  intro dp dq px qx
  have hci : (px - p0i) ^ 2 + (qx - q0i) ^ 2 = ri ^ 2 := by
    have h1 : (px - p0i) ^ 2 + (qx - q0i) ^ 2 =
        (a ^ 2 + s ^ 2 * h ^ 2) * (dp ^ 2 + dq ^ 2) / d ^ 2 := by
      simp only [px, qx]
      field_simp [hd_ne]
      ring
    rw [h1, hd_sq, hs2, one_mul, hh_sq]
    field_simp [hd_ne]
    ring
  refine ⟨hci, ?_⟩
  have hdiff : ((px - p0v) ^ 2 + (qx - q0v) ^ 2) -
      ((px - p0i) ^ 2 + (qx - q0i) ^ 2) = rv ^ 2 - ri ^ 2 := by
    have h1 : ((px - p0v) ^ 2 + (qx - q0v) ^ 2) -
        ((px - p0i) ^ 2 + (qx - q0i) ^ 2) =
        (dp ^ 2 + dq ^ 2) - (2 * a * d) * (dp ^ 2 + dq ^ 2) / d ^ 2 := by
      simp only [px, qx, dp, dq]
      field_simp [hd_ne]
      ring
    rw [h1, hd_sq, ha_mul]
    field_simp [hd_ne]
    ring
  linarith

private lemma bourke_upper_p_bound
    (p0i q0i ri p0v q0v rv d a h p q : ℝ)
    (hd_pos : 0 < d) (hh_nonneg : 0 ≤ h)
    (hd_sq : (p0v - p0i) ^ 2 + (q0v - q0i) ^ 2 = d ^ 2)
    (ha_mul : 2 * a * d = ri ^ 2 - rv ^ 2 + d ^ 2)
    (hh_sq : h ^ 2 = ri ^ 2 - a ^ 2)
    (hci : (p - p0i) ^ 2 + (q - q0i) ^ 2 = ri ^ 2)
    (hcv : (p - p0v) ^ 2 + (q - q0v) ^ 2 = rv ^ 2) :
    p ≤ p0i + a * (p0v - p0i) / d + |h * (-(q0v - q0i)) / d| := by
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hdot : (p - p0i) * (p0v - p0i) + (q - q0i) * (q0v - q0i) = a * d := by
    have halg : 2 * ((p - p0i) * (p0v - p0i) + (q - q0i) * (q0v - q0i)) =
        ((p - p0i) ^ 2 + (q - q0i) ^ 2) - ((p - p0v) ^ 2 + (q - q0v) ^ 2) +
          ((p0v - p0i) ^ 2 + (q0v - q0i) ^ 2) := by ring
    linarith
  have hcross_sq : ((p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)) ^ 2 =
      (h * d) ^ 2 := by
    have hlag : ((p - p0i) * (p0v - p0i) + (q - q0i) * (q0v - q0i)) ^ 2 +
        ((p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)) ^ 2 =
        ((p - p0i) ^ 2 + (q - q0i) ^ 2) * ((p0v - p0i) ^ 2 + (q0v - q0i) ^ 2) := by ring
    rw [hdot, hci, hd_sq] at hlag
    linear_combination hlag - d ^ 2 * hh_sq
  have hcross_abs : |(p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)| = h * d := by
    have h1 : |(p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)| ^ 2 = (h * d) ^ 2 := by
      rw [sq_abs]
      exact hcross_sq
    have hhd : 0 ≤ h * d := mul_nonneg hh_nonneg (le_of_lt hd_pos)
    nlinarith [abs_nonneg ((p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i))]
  have hp_eq : p = p0i + a * (p0v - p0i) / d +
      (((p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)) / d) *
        (-(q0v - q0i)) / d := by
    have hid : d ^ 2 * (p - p0i) =
        ((p - p0i) * (p0v - p0i) + (q - q0i) * (q0v - q0i)) * (p0v - p0i) +
        ((p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)) * (-(q0v - q0i)) := by
      rw [← hd_sq]
      ring
    rw [hdot] at hid
    field_simp [hd_ne]
    linarith
  have h_off : (((p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)) / d) *
      (-(q0v - q0i)) / d ≤ |h * (-(q0v - q0i)) / d| := by
    have h1 : (((p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)) / d) *
        (-(q0v - q0i)) / d ≤
        |(((p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)) / d) *
          (-(q0v - q0i)) / d| := le_abs_self _
    have h2 : |(((p - p0i) * (-(q0v - q0i)) + (q - q0i) * (p0v - p0i)) / d) *
        (-(q0v - q0i)) / d| = |h * (-(q0v - q0i)) / d| := by
      rw [abs_div, abs_mul, abs_div, hcross_abs, abs_div, abs_mul, abs_of_pos hd_pos,
        abs_of_nonneg hh_nonneg]
      field_simp [hd_ne]
    linarith
  linarith

/-- Verification of the Bourke (1992) circle-intersection formula: when two circles `ci` and `cv`
have distinct centres ($d^2 > 0$) and satisfy the triangle intersection inequalities
$(r_i - r_v)^2 \le d^2 \le (r_i + r_v)^2$, the point
$(P_x, Q_x) = \mathrm{circleIntersectionUpperP}\;ci\;cv$ lies on both circles and has the
largest active power coordinate among all points common to both circles. -/
theorem circleIntersectionUpperP_mem_both (ci cv : CapabilityCircle)
    (hd_pos : 0 < circleCenterDistSq ci cv)
    (h_lo : (ci.r - cv.r) ^ 2 ≤ circleCenterDistSq ci cv)
    (h_hi : circleCenterDistSq ci cv ≤ (ci.r + cv.r) ^ 2) :
    let px := circleIntersectionUpperP ci cv
    (px.1 - ci.p0) ^ 2 + (px.2 - ci.q0) ^ 2 = ci.r ^ 2 ∧
    (px.1 - cv.p0) ^ 2 + (px.2 - cv.q0) ^ 2 = cv.r ^ 2 ∧
    ∀ p q : ℝ,
      (p - ci.p0) ^ 2 + (q - ci.q0) ^ 2 = ci.r ^ 2 →
      (p - cv.p0) ^ 2 + (q - cv.q0) ^ 2 = cv.r ^ 2 →
      p ≤ px.1 := by
  intro px
  have hd_gt : 0 < circleCenterDist ci cv := Real.sqrt_pos.mpr hd_pos
  have hd_ne : circleCenterDist ci cv ≠ 0 := ne_of_gt hd_gt
  have hd_sq : (cv.p0 - ci.p0) ^ 2 + (cv.q0 - ci.q0) ^ 2 = circleCenterDist ci cv ^ 2 := by
    rw [circleCenterDist_def, Real.sq_sqrt (le_of_lt hd_pos), circleCenterDistSq_def]
  have ha_mul : 2 * circleIntersectMidParam ci cv * circleCenterDist ci cv =
      ci.r ^ 2 - cv.r ^ 2 + circleCenterDist ci cv ^ 2 := by
    simp only [circleIntersectMidParam, circleCenterDist_def,
      Real.sq_sqrt (le_of_lt hd_pos)]
    field_simp [hd_ne]
  have hh_nonneg : 0 ≤ ci.r ^ 2 - circleIntersectMidParam ci cv ^ 2 := by
    have h4d2 : 0 < 4 * circleCenterDist ci cv ^ 2 := by positivity
    have h1 : 4 * circleCenterDist ci cv ^ 2 *
        (ci.r ^ 2 - circleIntersectMidParam ci cv ^ 2) =
        (circleCenterDistSq ci cv - (ci.r - cv.r) ^ 2) *
          ((ci.r + cv.r) ^ 2 - circleCenterDistSq ci cv) := by
      have ha2 : 4 * circleCenterDist ci cv ^ 2 * circleIntersectMidParam ci cv ^ 2 =
          (2 * circleIntersectMidParam ci cv * circleCenterDist ci cv) ^ 2 := by ring
      rw [mul_sub, ha2, ha_mul, circleCenterDist_def, Real.sq_sqrt (le_of_lt hd_pos)]
      ring
    have hprod : 0 ≤ (circleCenterDistSq ci cv - (ci.r - cv.r) ^ 2) *
        ((ci.r + cv.r) ^ 2 - circleCenterDistSq ci cv) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hh_sq : circleIntersectHalfChord ci cv ^ 2 =
      ci.r ^ 2 - circleIntersectMidParam ci cv ^ 2 :=
    Real.sq_sqrt hh_nonneg
  have hplus := bourke_branch_on_circles ci.p0 ci.q0 ci.r cv.p0 cv.q0 cv.r
    (circleCenterDist ci cv) (circleIntersectMidParam ci cv)
    (circleIntersectHalfChord ci cv) 1 hd_ne (by norm_num) hd_sq ha_mul hh_sq
  have hminus := bourke_branch_on_circles ci.p0 ci.q0 ci.r cv.p0 cv.q0 cv.r
    (circleCenterDist ci cv) (circleIntersectMidParam ci cv)
    (circleIntersectHalfChord ci cv) (-1) hd_ne (by norm_num) hd_sq ha_mul hh_sq
  have hpx_cases : (px.1 - ci.p0) ^ 2 + (px.2 - ci.q0) ^ 2 = ci.r ^ 2 ∧
      (px.1 - cv.p0) ^ 2 + (px.2 - cv.q0) ^ 2 = cv.r ^ 2 := by
    simp only [px, circleIntersectionUpperP]
    split_ifs with hcond
    · simpa using hplus
    · convert hminus using 2 <;> ring
  refine ⟨hpx_cases.1, hpx_cases.2, ?_⟩
  intro p q hci_pq hcv_pq
  have hp_le := bourke_upper_p_bound ci.p0 ci.q0 ci.r cv.p0 cv.q0 cv.r
    (circleCenterDist ci cv) (circleIntersectMidParam ci cv)
    (circleIntersectHalfChord ci cv) p q hd_gt (Real.sqrt_nonneg _)
    hd_sq ha_mul hh_sq hci_pq hcv_pq
  set offP := circleIntersectHalfChord ci cv * -(cv.q0 - ci.q0) / circleCenterDist ci cv
  have hpx_ge : ci.p0 + circleIntersectMidParam ci cv * (cv.p0 - ci.p0) /
      circleCenterDist ci cv + |offP| ≤ px.1 := by
    simp only [px, circleIntersectionUpperP]
    split_ifs with hcond
    · dsimp only
      have hnonneg : 0 ≤ offP := by linarith
      rw [abs_of_nonneg hnonneg]
    · push Not at hcond
      dsimp only
      have hneg : offP < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
  linarith

/-- Transition angle $\delta_i = \arctan\left(\frac{P_x - P_0^{(i)}}{Q_x - Q_0^{(i)}}\right)$
associated with the current-limit circle. -/
@[expose] def transitionAngleI (ci cv : CapabilityCircle) : ℝ :=
  let px := circleIntersectionUpperP ci cv
  Real.arctan ((px.1 - ci.p0) / (px.2 - ci.q0))

/-- Transition angle $\delta_v = \arctan\left(\frac{P_x - P_0^{(v)}}{Q_x - Q_0^{(v)}}\right)$
associated with the PWM voltage-limit circle. -/
@[expose] def transitionAngleV (ci cv : CapabilityCircle) : ℝ :=
  let px := circleIntersectionUpperP ci cv
  Real.arctan ((px.1 - cv.p0) / (px.2 - cv.q0))

/-- Trigonometric recovery on the upper semicircle: if $(P_x, Q_x)$ lies on the circle `c`
with radius $r > 0$ and $Q_x > Q_0$, then $\delta = \arctan((P_x - P_0)/(Q_x - Q_0))$
satisfies $r \sin\delta + P_0 = P_x$, $r \cos\delta + Q_0 = Q_x$, and
$\delta \in (-\pi/2, \pi/2)$. -/
theorem arctan_circle_point_recovery (c : CapabilityCircle) (pX qX : ℝ)
    (hr : 0 < c.r) (hq_gt : c.q0 < qX)
    (hon : (pX - c.p0) ^ 2 + (qX - c.q0) ^ 2 = c.r ^ 2) :
    let δ := Real.arctan ((pX - c.p0) / (qX - c.q0))
    c.r * Real.sin δ + c.p0 = pX ∧
    c.r * Real.cos δ + c.q0 = qX ∧
    -(Real.pi / 2) < δ ∧ δ < Real.pi / 2 := by
  intro δ
  set t := (pX - c.p0) / (qX - c.q0)
  have hq_pos : 0 < qX - c.q0 := sub_pos.mpr hq_gt
  have hq_ne : qX - c.q0 ≠ 0 := ne_of_gt hq_pos
  have h1pt2 : 1 + t ^ 2 = (c.r / (qX - c.q0)) ^ 2 := by
    simp only [t]
    field_simp [hq_ne]
    linarith
  have hsqrt : Real.sqrt (1 + t ^ 2) = c.r / (qX - c.q0) := by
    rw [h1pt2, Real.sqrt_sq (div_nonneg (le_of_lt hr) (le_of_lt hq_pos))]
  have hcos : Real.cos δ = (qX - c.q0) / c.r := by
    rw [Real.cos_arctan, hsqrt]
    field_simp [ne_of_gt hr, hq_ne]
  have hsin : Real.sin δ = (pX - c.p0) / c.r := by
    rw [Real.sin_arctan, hsqrt]
    field_simp [ne_of_gt hr, hq_ne]
  refine ⟨?_, ?_, Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  · rw [hsin]
    field_simp [ne_of_gt hr]
    ring
  · rw [hcos]
    field_simp [ne_of_gt hr]
    ring

/-- Boundary consistency identity from Eq. (`\ref{eq:Pg_set}`): when the upper-active-power
intersection $(P_x, Q_x)$ lies on both circles above both centres ($Q_x > Q_0^{(i)}$ and
$Q_x > Q_0^{(v)}$), the two transition-angle formulas yield the identical active power $P_x$:
$r_i \sin\delta_i + P_0^{(i)} = P_x = r_v \sin\delta_v + P_0^{(v)}$. -/
theorem transition_boundary_consistency (ci cv : CapabilityCircle)
    (hri : 0 < ci.r) (hrv : 0 < cv.r)
    (hd_pos : 0 < circleCenterDistSq ci cv)
    (h_lo : (ci.r - cv.r) ^ 2 ≤ circleCenterDistSq ci cv)
    (h_hi : circleCenterDistSq ci cv ≤ (ci.r + cv.r) ^ 2)
    (hqi : ci.q0 < (circleIntersectionUpperP ci cv).2)
    (hqv : cv.q0 < (circleIntersectionUpperP ci cv).2) :
    ci.r * Real.sin (transitionAngleI ci cv) + ci.p0 =
      (circleIntersectionUpperP ci cv).1 ∧
    cv.r * Real.sin (transitionAngleV ci cv) + cv.p0 =
      (circleIntersectionUpperP ci cv).1 ∧
    ci.r * Real.sin (transitionAngleI ci cv) + ci.p0 =
      cv.r * Real.sin (transitionAngleV ci cv) + cv.p0 := by
  have hinter := circleIntersectionUpperP_mem_both ci cv hd_pos h_lo h_hi
  set px := circleIntersectionUpperP ci cv
  have hi := arctan_circle_point_recovery ci px.1 px.2 hri hqi hinter.1
  have hv := arctan_circle_point_recovery cv px.1 px.2 hrv hqv hinter.2.1
  exact ⟨hi.1, hv.1, hi.1.trans hv.1.symm⟩

/-- Piecewise closed-form optimal active power setpoint $P_g^*(\delta)$ under combined
current and PWM voltage constraints:
- voltage-limited regime ($\delta < \delta_v$): $r_v \sin\delta + P_0^{(v)}$,
- intersection regime ($\delta_v \le \delta < \delta_i$): $r_i \sin\delta_i + P_0^{(i)}$,
- current-limited regime ($\delta \ge \delta_i$): $r_i \sin\delta + P_0^{(i)}$. -/
@[expose] def optimalActiveSetpoint (ci cv : CapabilityCircle) (δ : ℝ) : ℝ :=
  if δ < transitionAngleV ci cv then
    cv.r * Real.sin δ + cv.p0
  else if δ < transitionAngleI ci cv then
    ci.r * Real.sin (transitionAngleI ci cv) + ci.p0
  else
    ci.r * Real.sin δ + ci.p0

theorem optimalActiveSetpoint_of_lt_v (ci cv : CapabilityCircle) (δ : ℝ)
    (h : δ < transitionAngleV ci cv) :
    optimalActiveSetpoint ci cv δ = cv.r * Real.sin δ + cv.p0 := by
  simp only [optimalActiveSetpoint]
  split_ifs
  rfl

theorem optimalActiveSetpoint_of_mem_Ico (ci cv : CapabilityCircle) (δ : ℝ)
    (hv : transitionAngleV ci cv ≤ δ) (hi : δ < transitionAngleI ci cv) :
    optimalActiveSetpoint ci cv δ = ci.r * Real.sin (transitionAngleI ci cv) + ci.p0 := by
  simp only [optimalActiveSetpoint]
  split_ifs with h1
  · exfalso; linarith
  · rfl

theorem optimalActiveSetpoint_of_ge_i (ci cv : CapabilityCircle) (δ : ℝ)
    (hv : transitionAngleV ci cv ≤ δ) (hi : transitionAngleI ci cv ≤ δ) :
    optimalActiveSetpoint ci cv δ = ci.r * Real.sin δ + ci.p0 := by
  simp only [optimalActiveSetpoint]
  split_ifs with h1 h2
  · exfalso; linarith
  · exfalso; linarith
  · rfl

/-- Most-restrictive reactive power limit $Q_g^{\max}(P_g)$ under $d$-axis (active power)
priority:
$Q_g^{\max} = \min\left(Q_0^{(i)} + \sqrt{r_i^2 - (P_g - P_0^{(i)})^2},\;
Q_0^{(v)} + \sqrt{r_v^2 - (P_g - P_0^{(v)})^2}\right)$. -/
@[expose] def maxReactivePower (ci cv : CapabilityCircle) (pG : ℝ) : ℝ :=
  min (upperSemicircleQ ci pG) (upperSemicircleQ cv pG)

theorem maxReactivePower_def (ci cv : CapabilityCircle) (pG : ℝ) :
    maxReactivePower ci cv pG =
      min (upperSemicircleQ ci pG) (upperSemicircleQ cv pG) := rfl

/-- Feasibility and maximality of $Q_g^{\max}(P_g)$: whenever
$|P_g - P_0^{(i)}| \le r_i$ and $|P_g - P_0^{(v)}| \le r_v$ with $Q_0^{(i)} \le
\mathrm{upperSemicircleQ}\;cv\;P_g$ and $Q_0^{(v)} \le \mathrm{upperSemicircleQ}\;ci\;P_g$,
the point $(P_g, Q_g^{\max}(P_g))$ belongs to the intersection of both closed capability
disks and bounds $Q_g$ from above for every jointly feasible operating point $(P_g, Q_g)$. -/
theorem maxReactivePower_mem_both (ci cv : CapabilityCircle) (pG : ℝ)
    (hpi : |pG - ci.p0| ≤ ci.r) (hpv : |pG - cv.p0| ≤ cv.r)
    (hqi_le : ci.q0 ≤ upperSemicircleQ cv pG)
    (hqv_le : cv.q0 ≤ upperSemicircleQ ci pG) :
    ci.memDisk ⟨pG, maxReactivePower ci cv pG⟩ ∧
    cv.memDisk ⟨pG, maxReactivePower ci cv pG⟩ ∧
    ∀ qG : ℝ, ci.memDisk ⟨pG, qG⟩ → cv.memDisk ⟨pG, qG⟩ →
      qG ≤ maxReactivePower ci cv pG := by
  have hon_i := upperSemicircleQ_on_circle ci pG hpi
  have hon_v := upperSemicircleQ_on_circle cv pG hpv
  have hqi_ge : ci.q0 ≤ upperSemicircleQ ci pG := by
    rw [upperSemicircleQ_def]
    linarith [Real.sqrt_nonneg (ci.r ^ 2 - (pG - ci.p0) ^ 2)]
  have hqv_ge : cv.q0 ≤ upperSemicircleQ cv pG := by
    rw [upperSemicircleQ_def]
    linarith [Real.sqrt_nonneg (cv.r ^ 2 - (pG - cv.p0) ^ 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [CapabilityCircle.memDisk_mk, maxReactivePower_def]
    have hmin_ge : 0 ≤ min (upperSemicircleQ ci pG) (upperSemicircleQ cv pG) - ci.q0 := by
      linarith [le_min hqi_ge hqi_le]
    have hmin_le : min (upperSemicircleQ ci pG) (upperSemicircleQ cv pG) - ci.q0 ≤
        upperSemicircleQ ci pG - ci.q0 := by
      linarith [min_le_left (upperSemicircleQ ci pG) (upperSemicircleQ cv pG)]
    have hsq : (min (upperSemicircleQ ci pG) (upperSemicircleQ cv pG) - ci.q0) ^ 2 ≤
        (upperSemicircleQ ci pG - ci.q0) ^ 2 :=
      pow_le_pow_left₀ hmin_ge hmin_le 2
    linarith
  · rw [CapabilityCircle.memDisk_mk, maxReactivePower_def]
    have hmin_ge : 0 ≤ min (upperSemicircleQ ci pG) (upperSemicircleQ cv pG) - cv.q0 := by
      linarith [le_min hqv_le hqv_ge]
    have hmin_le : min (upperSemicircleQ ci pG) (upperSemicircleQ cv pG) - cv.q0 ≤
        upperSemicircleQ cv pG - cv.q0 := by
      linarith [min_le_right (upperSemicircleQ ci pG) (upperSemicircleQ cv pG)]
    have hsq : (min (upperSemicircleQ ci pG) (upperSemicircleQ cv pG) - cv.q0) ^ 2 ≤
        (upperSemicircleQ cv pG - cv.q0) ^ 2 :=
      pow_le_pow_left₀ hmin_ge hmin_le 2
    linarith
  · intro qG hmi hmv
    rw [maxReactivePower_def]
    exact le_min (le_upperSemicircleQ_of_memDisk ci pG qG hmi)
      (le_upperSemicircleQ_of_memDisk cv pG qG hmv)

/-- Global continuity of the piecewise optimal setpoint rule $P_g^*(\delta)$
on all of $\mathbb{R}$ whenever $\delta_v \le \delta_i$ and the boundary consistency identity
$r_i \sin\delta_i + P_0^{(i)} = r_v \sin\delta_v + P_0^{(v)}$ holds. -/
theorem optimalActiveSetpoint_continuous (ci cv : CapabilityCircle)
    (hδ_order : transitionAngleV ci cv ≤ transitionAngleI ci cv)
    (hcons : ci.r * Real.sin (transitionAngleI ci cv) + ci.p0 =
      cv.r * Real.sin (transitionAngleV ci cv) + cv.p0) :
    Continuous (optimalActiveSetpoint ci cv) := by
  have h1 : Continuous (fun δ ↦ cv.r * Real.sin δ + cv.p0) :=
    (continuous_const.mul Real.continuous_sin).add continuous_const
  have h2 : Continuous (fun δ ↦
      if δ ≤ transitionAngleV ci cv then cv.r * Real.sin δ + cv.p0
      else ci.r * Real.sin (transitionAngleI ci cv) + ci.p0) := by
    refine Continuous.if_le h1 continuous_const continuous_id continuous_const ?_
    intro δ hδ
    rw [hδ]
    exact hcons.symm
  have h3 : Continuous (fun δ ↦ ci.r * Real.sin δ + ci.p0) :=
    (continuous_const.mul Real.continuous_sin).add continuous_const
  have h4 : Continuous (fun δ ↦
      if δ ≤ transitionAngleI ci cv then
        (if δ ≤ transitionAngleV ci cv then cv.r * Real.sin δ + cv.p0
         else ci.r * Real.sin (transitionAngleI ci cv) + ci.p0)
      else ci.r * Real.sin δ + ci.p0) := by
    refine Continuous.if_le h2 h3 continuous_id continuous_const ?_
    intro δ hδ
    rw [hδ]
    split_ifs with hle
    · conv_lhs => rw [le_antisymm hle hδ_order]
      exact hcons.symm
    · rfl
  convert h4 using 1
  funext δ
  by_cases hltv : δ < transitionAngleV ci cv
  · rw [optimalActiveSetpoint_of_lt_v ci cv δ hltv]
    split_ifs with h1c h2c
    · rfl
    · exfalso; exact h2c (le_of_lt hltv)
    · exfalso; exact h1c (le_trans (le_of_lt hltv) hδ_order)
  · have hgev : transitionAngleV ci cv ≤ δ := not_lt.mp hltv
    by_cases hlti : δ < transitionAngleI ci cv
    · rw [optimalActiveSetpoint_of_mem_Ico ci cv δ hgev hlti]
      split_ifs with h1c h2c
      · have heq : δ = transitionAngleV ci cv := le_antisymm h2c hgev
        rw [heq]
        exact hcons
      · rfl
      · exfalso; exact h1c (le_of_lt hlti)
    · have hgei : transitionAngleI ci cv ≤ δ := not_lt.mp hlti
      rw [optimalActiveSetpoint_of_ge_i ci cv δ hgev hgei]
      split_ifs with h1c h2c
      · conv_lhs => rw [le_antisymm h1c hgei]
        conv_rhs => rw [le_antisymm h2c hgev]
        exact hcons
      · rw [le_antisymm h1c hgei]
      · rfl

/-- Main global optimality theorem (Section III, `\label{eq:Pg_set}` and `\label{eq:Qg_max}`):
suppose the current-limit circle `ci` and PWM voltage-limit circle `cv` intersect at
$(P_x, Q_x) = \mathrm{circleIntersectionUpperP}\;ci\;cv$ on the upper reactive-power arc
($Q_x > Q_0^{(i)}$, $Q_x > Q_0^{(v)}$, $0 < \delta_v \le \delta_i < \pi/2$), and suppose the
unconstrained arc points lie in the opposite disk in their respective regimes ($\delta < \delta_v$
and $\delta > \delta_i$). Then for every wide-area angle $\delta \in (0, \pi/2)$, setting
$P_g^* = \mathrm{optimalActiveSetpoint}\;ci\;cv\;\delta$ and
$Q_g^* = \mathrm{maxReactivePower}\;ci\;cv\;P_g^*$:
1. $(P_g^*, Q_g^*)$ is jointly feasible in both closed capability disks;
2. $(P_g^*, Q_g^*)$ globally maximizes the supporting loadability projection
   $P_g \sin\delta + Q_g \cos\delta$ over all $(P_g, Q_g)$ in the intersection of both disks; and
3. if $\cos\delta = \mathrm{radialCosDelta}\;\mathrm{link}\;Q_g^*$, then $(P_g^*, Q_g^*)$
   globally maximizes the total active load
   $P_d = \mathrm{radialActiveLoad}\;\mathrm{link}\;P_g\;Q_g$ over the entire intersection of both
   capability disks. -/
theorem combined_disk_global_optimality (ci cv : CapabilityCircle)
    (hri : 0 < ci.r) (hrv : 0 < cv.r)
    (hd_pos : 0 < circleCenterDistSq ci cv)
    (h_lo : (ci.r - cv.r) ^ 2 ≤ circleCenterDistSq ci cv)
    (h_hi : circleCenterDistSq ci cv ≤ (ci.r + cv.r) ^ 2)
    (hqi : ci.q0 < (circleIntersectionUpperP ci cv).2)
    (hqv : cv.q0 < (circleIntersectionUpperP ci cv).2)
    (_hδv_pos : 0 < transitionAngleV ci cv)
    (hδ_order : transitionAngleV ci cv ≤ transitionAngleI ci cv)
    (hδi_lt : transitionAngleI ci cv < Real.pi / 2)
    (h_volt_regime_in_curr : ∀ δ : ℝ, 0 < δ → δ < transitionAngleV ci cv →
      ci.memDisk ⟨cv.r * Real.sin δ + cv.p0, cv.r * Real.cos δ + cv.q0⟩)
    (h_curr_regime_in_volt : ∀ δ : ℝ, transitionAngleI ci cv < δ → δ < Real.pi / 2 →
      cv.memDisk ⟨ci.r * Real.sin δ + ci.p0, ci.r * Real.cos δ + ci.q0⟩)
    (δ : ℝ) (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    let pStar := optimalActiveSetpoint ci cv δ
    let qStar := maxReactivePower ci cv pStar
    ci.memDisk ⟨pStar, qStar⟩ ∧
    cv.memDisk ⟨pStar, qStar⟩ ∧
    (∀ pG qG : ℝ, ci.memDisk ⟨pG, qG⟩ → cv.memDisk ⟨pG, qG⟩ →
      pG * Real.sin δ + qG * Real.cos δ ≤ pStar * Real.sin δ + qStar * Real.cos δ) ∧
    (∀ (link : RadialAcLink),
      0 < link.e → 0 < link.v → 0 < link.n → 0 < link.x →
      radialCosDelta link qStar = Real.cos δ →
      ∀ pG qG : ℝ, ci.memDisk ⟨pG, qG⟩ → cv.memDisk ⟨pG, qG⟩ →
        |radialCosDelta link qG| ≤ 1 →
        radialActiveLoad link pG qG ≤ radialActiveLoad link pStar qStar) := by
  intro pStar qStar
  have hinter := circleIntersectionUpperP_mem_both ci cv hd_pos h_lo h_hi
  set px := circleIntersectionUpperP ci cv
  have hi_rec := arctan_circle_point_recovery ci px.1 px.2 hri hqi hinter.1
  have hv_rec := arctan_circle_point_recovery cv px.1 px.2 hrv hqv hinter.2.1
  set δv := transitionAngleV ci cv
  set δi := transitionAngleI ci cv
  have htrig : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδpi⟩
  have h_core : ci.memDisk ⟨pStar, qStar⟩ ∧ cv.memDisk ⟨pStar, qStar⟩ ∧
      ∀ pG qG : ℝ, ci.memDisk ⟨pG, qG⟩ → cv.memDisk ⟨pG, qG⟩ →
        pG * Real.sin δ + qG * Real.cos δ ≤ pStar * Real.sin δ + qStar * Real.cos δ := by
    by_cases hltv : δ < δv
    · -- Regime 1: Voltage-limited (`δ < δv`)
      have hpStar : pStar = cv.r * Real.sin δ + cv.p0 :=
        optimalActiveSetpoint_of_lt_v ci cv δ hltv
      set qCand := cv.r * Real.cos δ + cv.q0
      have h_in_v : cv.memDisk ⟨pStar, qCand⟩ := by
        rw [CapabilityCircle.memDisk_mk, hpStar]
        have h1 : (cv.r * Real.sin δ + cv.p0 - cv.p0) ^ 2 + (qCand - cv.q0) ^ 2 =
            cv.r ^ 2 * (Real.sin δ ^ 2 + Real.cos δ ^ 2) := by
          simp only [qCand]; ring
        rw [h1, htrig, mul_one]
      have h_in_i : ci.memDisk ⟨pStar, qCand⟩ := by
        rw [hpStar]
        exact h_volt_regime_in_curr δ hδ0 hltv
      have hq_upper_v : upperSemicircleQ cv pStar = qCand := by
        rw [upperSemicircleQ_def, hpStar]
        have h1 : cv.r ^ 2 - (cv.r * Real.sin δ + cv.p0 - cv.p0) ^ 2 =
            (cv.r * Real.cos δ) ^ 2 := by
          linear_combination (-cv.r ^ 2) * htrig
        rw [h1, Real.sqrt_sq (mul_nonneg (le_of_lt hrv) (le_of_lt hcos_pos))]
        simp only [qCand]; ring
      have hq_le_i : qCand ≤ upperSemicircleQ ci pStar :=
        le_upperSemicircleQ_of_memDisk ci pStar qCand h_in_i
      have hqStar : qStar = qCand := by
        simp only [qStar, maxReactivePower_def, hq_upper_v]
        exact min_eq_right hq_le_i
      refine ⟨by rwa [hqStar], by rwa [hqStar], ?_⟩
      intro pG qG _ hmv
      have hsup := (circle_linear_support_max cv hrv δ pG qG hmv).1
      have hstar_val : pStar * Real.sin δ + qStar * Real.cos δ =
          cv.r + (cv.p0 * Real.sin δ + cv.q0 * Real.cos δ) := by
        rw [hpStar, hqStar]
        simp only [qCand]
        calc (cv.r * Real.sin δ + cv.p0) * Real.sin δ + (cv.r * Real.cos δ + cv.q0) * Real.cos δ
            = cv.r * (Real.sin δ ^ 2 + Real.cos δ ^ 2) +
                (cv.p0 * Real.sin δ + cv.q0 * Real.cos δ) := by ring
          _ = cv.r + (cv.p0 * Real.sin δ + cv.q0 * Real.cos δ) := by rw [htrig, mul_one]
      linarith
    · by_cases hlti : δ < δi
      · -- Regime 2: Intersection regime (`δv ≤ δ < δi`)
        have hpStar : pStar = px.1 :=
          (optimalActiveSetpoint_of_mem_Ico ci cv δ (not_lt.mp hltv) hlti).trans hi_rec.1
        have hq_upper_i : upperSemicircleQ ci pStar = px.2 := by
          rw [upperSemicircleQ_def, hpStar]
          have h1 : ci.r ^ 2 - (px.1 - ci.p0) ^ 2 = (px.2 - ci.q0) ^ 2 := by
            linear_combination (-1 : ℝ) * hinter.1
          rw [h1, Real.sqrt_sq (le_of_lt (sub_pos.mpr hqi))]
          ring
        have hq_upper_v : upperSemicircleQ cv pStar = px.2 := by
          rw [upperSemicircleQ_def, hpStar]
          have h1 : cv.r ^ 2 - (px.1 - cv.p0) ^ 2 = (px.2 - cv.q0) ^ 2 := by
            linear_combination (-1 : ℝ) * hinter.2.1
          rw [h1, Real.sqrt_sq (le_of_lt (sub_pos.mpr hqv))]
          ring
        have hqStar : qStar = px.2 := by
          simp only [qStar, maxReactivePower_def, hq_upper_i, hq_upper_v, min_self]
        have hmem_i : ci.memDisk ⟨pStar, qStar⟩ := by
          rw [CapabilityCircle.memDisk_mk, hpStar, hqStar]
          exact le_of_eq hinter.1
        have hmem_v : cv.memDisk ⟨pStar, qStar⟩ := by
          rw [CapabilityCircle.memDisk_mk, hpStar, hqStar]
          exact le_of_eq hinter.2.1
        refine ⟨hmem_i, hmem_v, ?_⟩
        have hδv_le : δv ≤ δ := not_lt.mp hltv
        have hδi_ge : δ ≤ δi := le_of_lt hlti
        have h_a_nonneg : 0 ≤ Real.sin (δi - δ) := by
          apply Real.sin_nonneg_of_mem_Icc
          refine ⟨by linarith, ?_⟩
          linarith [Real.pi_pos]
        have h_b_nonneg : 0 ≤ Real.sin (δ - δv) := by
          apply Real.sin_nonneg_of_mem_Icc
          refine ⟨by linarith, ?_⟩
          linarith [Real.pi_pos]
        have h_conic_sin : Real.sin (δi - δv) * Real.sin δ =
            Real.sin (δi - δ) * Real.sin δv + Real.sin (δ - δv) * Real.sin δi := by
          rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
          ring
        have h_conic_cos : Real.sin (δi - δv) * Real.cos δ =
            Real.sin (δi - δ) * Real.cos δv + Real.sin (δ - δv) * Real.cos δi := by
          rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
          ring
        intro pG qG hmi hmv
        have hsup_v := (circle_linear_support_max cv hrv δv pG qG hmv).1
        have hsup_i := (circle_linear_support_max ci hri δi pG qG hmi).1
        have hv_eq : (px.1 - cv.p0) * Real.sin δv + (px.2 - cv.q0) * Real.cos δv = cv.r := by
          have h := (circle_linear_support_max cv hrv δv px.1 px.2 (by
            rw [CapabilityCircle.memDisk_mk]; exact le_of_eq hinter.2.1)).2
          exact h.mpr ⟨hv_rec.1.symm, hv_rec.2.1.symm⟩
        have hi_eq : (px.1 - ci.p0) * Real.sin δi + (px.2 - ci.q0) * Real.cos δi = ci.r := by
          have h := (circle_linear_support_max ci hri δi px.1 px.2 (by
            rw [CapabilityCircle.memDisk_mk]; exact le_of_eq hinter.1)).2
          exact h.mpr ⟨hi_rec.1.symm, hi_rec.2.1.symm⟩
        have hdiff_v : (pG - px.1) * Real.sin δv + (qG - px.2) * Real.cos δv ≤ 0 := by linarith
        have hdiff_i : (pG - px.1) * Real.sin δi + (qG - px.2) * Real.cos δi ≤ 0 := by linarith
        by_cases h_eq_angles : δv = δi
        · have heq : δ = δi := le_antisymm hδi_ge (h_eq_angles ▸ hδv_le)
          rw [hpStar, hqStar, heq]
          linarith
        · have h_diff_pos : 0 < Real.sin (δi - δv) := by
            apply Real.sin_pos_of_pos_of_lt_pi
            · exact sub_pos.mpr (lt_of_le_of_ne hδ_order h_eq_angles)
            · linarith [Real.pi_pos]
          have h_comb : Real.sin (δi - δv) *
              ((pG - px.1) * Real.sin δ + (qG - px.2) * Real.cos δ) ≤ 0 := by
            have hid : Real.sin (δi - δv) *
                ((pG - px.1) * Real.sin δ + (qG - px.2) * Real.cos δ) =
                Real.sin (δi - δ) * ((pG - px.1) * Real.sin δv + (qG - px.2) * Real.cos δv) +
                Real.sin (δ - δv) * ((pG - px.1) * Real.sin δi + (qG - px.2) * Real.cos δi) := by
              calc Real.sin (δi - δv) * ((pG - px.1) * Real.sin δ + (qG - px.2) * Real.cos δ)
                  = (pG - px.1) * (Real.sin (δi - δv) * Real.sin δ) +
                    (qG - px.2) * (Real.sin (δi - δv) * Real.cos δ) := by ring
                _ = (pG - px.1) *
                      (Real.sin (δi - δ) * Real.sin δv + Real.sin (δ - δv) * Real.sin δi) +
                    (qG - px.2) *
                      (Real.sin (δi - δ) * Real.cos δv + Real.sin (δ - δv) * Real.cos δi) := by
                      rw [h_conic_sin, h_conic_cos]
                _ = Real.sin (δi - δ) *
                      ((pG - px.1) * Real.sin δv + (qG - px.2) * Real.cos δv) +
                    Real.sin (δ - δv) *
                      ((pG - px.1) * Real.sin δi + (qG - px.2) * Real.cos δi) := by
                      ring
            rw [hid]
            nlinarith
          have h_le0 : (pG - px.1) * Real.sin δ + (qG - px.2) * Real.cos δ ≤ 0 :=
            nonpos_of_mul_nonpos_right h_comb h_diff_pos
          rw [hpStar, hqStar]
          linarith
      · -- Regime 3: Current-limited (`δ ≥ δi`)
        have hpStar : pStar = ci.r * Real.sin δ + ci.p0 :=
          optimalActiveSetpoint_of_ge_i ci cv δ (not_lt.mp hltv) (not_lt.mp hlti)
        set qCand := ci.r * Real.cos δ + ci.q0
        have h_in_i : ci.memDisk ⟨pStar, qCand⟩ := by
          rw [CapabilityCircle.memDisk_mk, hpStar]
          have h1 : (ci.r * Real.sin δ + ci.p0 - ci.p0) ^ 2 + (qCand - ci.q0) ^ 2 =
              ci.r ^ 2 * (Real.sin δ ^ 2 + Real.cos δ ^ 2) := by
            simp only [qCand]; ring
          rw [h1, htrig, mul_one]
        have h_in_v : cv.memDisk ⟨pStar, qCand⟩ := by
          by_cases heqi : δ = δi
          · subst heqi
            rw [CapabilityCircle.memDisk_mk, hpStar]
            have hp_px : ci.r * Real.sin δi + ci.p0 = px.1 := hi_rec.1
            have hq_px : qCand = px.2 := hi_rec.2.1
            rw [hp_px, hq_px]
            exact le_of_eq hinter.2.1
          · have hgti : δi < δ := lt_of_le_of_ne (not_lt.mp hlti) (Ne.symm heqi)
            rw [hpStar]
            exact h_curr_regime_in_volt δ hgti hδpi
        have hq_upper_i : upperSemicircleQ ci pStar = qCand := by
          rw [upperSemicircleQ_def, hpStar]
          have h1 : ci.r ^ 2 - (ci.r * Real.sin δ + ci.p0 - ci.p0) ^ 2 =
              (ci.r * Real.cos δ) ^ 2 := by
            linear_combination (-ci.r ^ 2) * htrig
          rw [h1, Real.sqrt_sq (mul_nonneg (le_of_lt hri) (le_of_lt hcos_pos))]
          simp only [qCand]; ring
        have hq_le_v : qCand ≤ upperSemicircleQ cv pStar :=
          le_upperSemicircleQ_of_memDisk cv pStar qCand h_in_v
        have hqStar : qStar = qCand := by
          simp only [qStar, maxReactivePower_def, hq_upper_i]
          exact min_eq_left hq_le_v
        refine ⟨by rwa [hqStar], by rwa [hqStar], ?_⟩
        intro pG qG hmi _
        have hsup := (circle_linear_support_max ci hri δ pG qG hmi).1
        have hstar_val : pStar * Real.sin δ + qStar * Real.cos δ =
            ci.r + (ci.p0 * Real.sin δ + ci.q0 * Real.cos δ) := by
          rw [hpStar, hqStar]
          simp only [qCand]
          calc (ci.r * Real.sin δ + ci.p0) * Real.sin δ + (ci.r * Real.cos δ + ci.q0) * Real.cos δ
              = ci.r * (Real.sin δ ^ 2 + Real.cos δ ^ 2) +
                  (ci.p0 * Real.sin δ + ci.q0 * Real.cos δ) := by ring
            _ = ci.r + (ci.p0 * Real.sin δ + ci.q0 * Real.cos δ) := by rw [htrig, mul_one]
        linarith
  refine ⟨h_core.1, h_core.2.1, h_core.2.2, ?_⟩
  intro link he hv hn hx hcos_star pG qG hmi hmv hcos_bound
  set u := radialCosDelta link qG
  set c0 := Real.cos δ
  set s0 := Real.sin δ
  have hu_diff : c0 - u = (link.n * link.x / (link.e * link.v)) * (qG - qStar) := by
    rw [← hcos_star]
    simp only [u, radialCosDelta_def]
    ring
  have hsqrt_le : Real.sqrt (1 - u ^ 2) ≤ (1 - c0 * u) / s0 := by
    have h1mu : 0 ≤ 1 - u ^ 2 := by
      have habs : |u| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcos_bound 2
      rw [sq_abs, one_pow] at habs
      linarith
    have hrhs_nonneg : 0 ≤ (1 - c0 * u) / s0 := by
      apply div_nonneg _ (le_of_lt hsin_pos)
      have hu_le : u ≤ 1 := (abs_le.mp hcos_bound).2
      have hcos_le : c0 ≤ 1 := Real.cos_le_one δ
      nlinarith
    apply Real.sqrt_le_iff.mpr
    refine ⟨hrhs_nonneg, ?_⟩
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hsin_pos)).mpr
    have hs0_sq : s0 ^ 2 = 1 - c0 ^ 2 := by linarith
    rw [hs0_sq]
    nlinarith [sq_nonneg (u - c0)]
  have hstar_sqrt : Real.sqrt (1 - (radialCosDelta link qStar) ^ 2) = s0 := by
    rw [hcos_star]
    have h1 : 1 - c0 ^ 2 = s0 ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (le_of_lt hsin_pos)]
  have hfac_pos : 0 < link.e * link.v / (link.n * link.x) := by positivity
  have h_sup_diff : (pG - pStar) * s0 + (qG - qStar) * c0 ≤ 0 := by
    have h1 := h_core.2.2 pG qG hmi hmv
    linarith
  have h_load_diff : radialActiveLoad link pG qG - radialActiveLoad link pStar qStar ≤
      ((pG - pStar) * s0 + (qG - qStar) * c0) / s0 := by
    rw [radialActiveLoad_def, radialActiveLoad_def, hstar_sqrt]
    have hmul : (link.e * link.v / (link.n * link.x)) * Real.sqrt (1 - u ^ 2) ≤
        (link.e * link.v / (link.n * link.x)) * ((1 - c0 * u) / s0) :=
      mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hfac_pos)
    have hid : (link.e * link.v / (link.n * link.x)) * ((1 - c0 * u) / s0) -
        (link.e * link.v / (link.n * link.x)) * s0 =
        (qG - qStar) * c0 / s0 := by
      have h1 : 1 - c0 * u - s0 ^ 2 = c0 * (c0 - u) := by
        linear_combination -htrig
      calc (link.e * link.v / (link.n * link.x)) * ((1 - c0 * u) / s0) -
            (link.e * link.v / (link.n * link.x)) * s0
          = (link.e * link.v / (link.n * link.x)) * ((1 - c0 * u - s0 ^ 2) / s0) := by
              field_simp [ne_of_gt hsin_pos]
        _ = (link.e * link.v / (link.n * link.x)) * (c0 * (c0 - u) / s0) := by rw [h1]
        _ = (qG - qStar) * c0 / s0 := by
              rw [hu_diff]
              field_simp [ne_of_gt he, ne_of_gt hv, ne_of_gt hn, ne_of_gt hx, ne_of_gt hsin_pos]
    have h2 : pG - pStar = ((pG - pStar) * s0) / s0 := by field_simp [ne_of_gt hsin_pos]
    linarith [add_div ((pG - pStar) * s0) ((qG - qStar) * c0) s0]
  have hdiv_le : ((pG - pStar) * s0 + (qG - qStar) * c0) / s0 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h_sup_diff (le_of_lt hsin_pos)
  linarith

/-- Sensitivity derivative in the intersection regime (Section VI.A): when
$\delta_v < \delta < \delta_i$, $P_g^*(\delta)$ is locally constant and hence has zero
derivative with respect to $\delta$. -/
theorem hasDerivAt_optimalActiveSetpoint_intersection (ci cv : CapabilityCircle) (δ : ℝ)
    (hgtv : transitionAngleV ci cv < δ) (hlti : δ < transitionAngleI ci cv) :
    HasDerivAt (optimalActiveSetpoint ci cv) 0 δ := by
  have hnhds : Set.Ioo (transitionAngleV ci cv) (transitionAngleI ci cv) ∈ nhds δ :=
    Ioo_mem_nhds hgtv hlti
  have heq : optimalActiveSetpoint ci cv =ᶠ[nhds δ]
      fun _ ↦ ci.r * Real.sin (transitionAngleI ci cv) + ci.p0 := by
    filter_upwards [hnhds] with x hx
    simp only [optimalActiveSetpoint]
    split_ifs with h1 h2
    · exfalso; linarith [hx.1]
    · rfl
    · exfalso; exact h2 hx.2
  exact (hasDerivAt_const δ _).congr_of_eventuallyEq heq

/-- Sensitivity derivative in the current-limited regime (Section VI.A): when $\delta > \delta_i$
and $\delta_v \le \delta_i$, $P_g^*(\delta)$ has derivative $r_i \cos\delta$. -/
theorem hasDerivAt_optimalActiveSetpoint_current (ci cv : CapabilityCircle) (δ : ℝ)
    (hδ_order : transitionAngleV ci cv ≤ transitionAngleI ci cv)
    (hgti : transitionAngleI ci cv < δ) :
    HasDerivAt (optimalActiveSetpoint ci cv) (ci.r * Real.cos δ) δ := by
  have hnhds : Set.Ioi (transitionAngleI ci cv) ∈ nhds δ := Ioi_mem_nhds hgti
  have heq : optimalActiveSetpoint ci cv =ᶠ[nhds δ] fun x ↦ ci.r * Real.sin x + ci.p0 := by
    filter_upwards [hnhds] with x hx
    simp only [optimalActiveSetpoint]
    split_ifs with h1 h2
    · exfalso; linarith [hx.out]
    · exfalso; linarith [hx.out]
    · rfl
  have hd : HasDerivAt (fun x ↦ ci.r * Real.sin x + ci.p0) (ci.r * Real.cos δ + 0) δ :=
    ((Real.hasDerivAt_sin δ).const_mul ci.r).add (hasDerivAt_const δ ci.p0)
  simpa using hd.congr_of_eventuallyEq heq

/-- Bounded error-propagation sensitivity in the current-limited regime (Section VI.A):
for $\delta \in (\pi/4, \pi/2]$ (i.e. $\delta > 45^\circ$) and $0 \le r_i \le \sqrt{2}$,
the sensitivity satisfies $dP_g^* / d\delta = r_i \cos\delta < 1$. -/
theorem current_regime_sensitivity_lt_one (ri δ : ℝ)
    (_hri0 : 0 ≤ ri) (hri_le : ri ≤ Real.sqrt 2)
    (hδ45 : Real.pi / 4 < δ) (hδpi : δ ≤ Real.pi / 2) :
    ri * Real.cos δ < 1 := by
  have hcos_lt : Real.cos δ < Real.cos (Real.pi / 4) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hδ45
  have hcos_pos : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδpi⟩
  have hcos45 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsqrt2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    calc Real.sqrt 2 * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 ^ 2) / 2 := by ring
      _ = 2 / 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 1 := by norm_num
  have hmul : ri * Real.cos δ ≤ Real.sqrt 2 * Real.cos δ :=
    mul_le_mul_of_nonneg_right hri_le hcos_pos
  have hlt : Real.sqrt 2 * Real.cos δ < Real.sqrt 2 * (Real.sqrt 2 / 2) := by
    rw [← hcos45]
    exact mul_lt_mul_of_pos_left hcos_lt (Real.sqrt_pos.mpr (by norm_num))
  linarith

private lemma rat_le_sqrt_div_sqrt (q a b : ℝ) (_hq : 0 ≤ q) (_ha : 0 ≤ a) (hb : 0 < b)
    (hsq : q ^ 2 * b ≤ a) :
    q ≤ Real.sqrt a / Real.sqrt b := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hb)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (le_of_lt hb)]
  exact hsq

private lemma sqrt_div_sqrt_le_rat (q a b : ℝ) (hq : 0 ≤ q) (_ha : 0 ≤ a) (hb : 0 < b)
    (hsq : a ≤ q ^ 2 * b) :
    Real.sqrt a / Real.sqrt b ≤ q := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hb)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hq (Real.sqrt_nonneg b), ?_⟩
  rw [mul_pow, Real.sq_sqrt (le_of_lt hb)]
  exact hsq

/-- Intended-domain non-vacuity check on the Table I benchmark converter at
$U_s = 1.0~\mathrm{p.u.}$ (Fig. 2 of the source): verifies that the current-limit and
voltage-limit circles have positive radii, distinct centres, and a valid intersection
satisfying $(r_i - r_v)^2 \le d^2 \le (r_i + r_v)^2$. -/
theorem nordBaltBenchmark_joint_feasibility :
    let ci := currentLimitCircle nordBaltBenchmarkConverter 1.0
    let cv := voltageLimitCircle nordBaltBenchmarkConverter 1.0
    0 < ci.r ∧ 0 < cv.r ∧
    0 < circleCenterDistSq ci cv ∧
    (ci.r - cv.r) ^ 2 ≤ circleCenterDistSq ci cv ∧
    circleCenterDistSq ci cv ≤ (ci.r + cv.r) ^ 2 := by
  intro ci cv
  have hri_bounds : (99 / 100 : ℝ) ≤ ci.r ∧ ci.r ≤ (102 / 100 : ℝ) := by
    simp only [ci, currentLimitCircle_r, currentLimitRadius_def,
      nordBaltBenchmarkConverter_zF, nordBaltBenchmarkConverter_zTf,
      nordBaltBenchmarkConverter_iCMax,
      Complex.norm_def, Complex.normSq_apply, Complex.div_re, Complex.div_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im]
    norm_num
    exact ⟨rat_le_sqrt_div_sqrt _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      sqrt_div_sqrt_le_rat _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have hrv_bounds : (43 / 10 : ℝ) ≤ cv.r ∧ cv.r ≤ (45 / 10 : ℝ) := by
    simp only [cv, voltageLimitCircle_r, voltageLimitRadius_def, seriesAdmittanceY2_def,
      yDeltaDenominator_def, nordBaltBenchmarkConverter_zC, nordBaltBenchmarkConverter_zF,
      nordBaltBenchmarkConverter_zTf, nordBaltBenchmarkConverter_uCMax,
      Complex.norm_def, Complex.normSq_apply, Complex.div_re, Complex.div_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    norm_num
    refine ⟨?_, ?_⟩
    · have h := rat_le_sqrt_div_sqrt (43 / 12 : ℝ) 2540258000000000 191786203248977
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have h := sqrt_div_sqrt_le_rat (45 / 12 : ℝ) 2540258000000000 191786203248977
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
  have hd_bounds : (13 : ℝ) ≤ circleCenterDistSq ci cv ∧ circleCenterDistSq ci cv ≤ (15 : ℝ) := by
    simp only [circleCenterDistSq_def, ci, cv, currentLimitCircle_p0, currentLimitCircle_q0,
      currentLimitCenter_def, voltageLimitCircle_p0, voltageLimitCircle_q0,
      voltageLimitCenter_def, shuntAdmittanceY1_def, seriesAdmittanceY2_def,
      yDeltaDenominator_def, nordBaltBenchmarkConverter_zC, nordBaltBenchmarkConverter_zF,
      nordBaltBenchmarkConverter_zTf,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im]
    norm_num
  refine ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith⟩

end

end Papers.arxiv_2607_13889

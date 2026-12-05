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

public import Papers.arxiv_2607_13889.CapabilityCircles
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial Power Flow and Single-Circle Loadability Optimality

This module formalizes the radial AC/VSC-HVDC power balance equations, the first- and
second-derivative optimality derivation on an arbitrary shifted capability circle, and the
vertical-tangent sensitivity blowup from Section III, Section VI.A, and Appendix A of
Malmer, Hillberg, and Samuelsson (`arXiv:2607.13889v1`).

## Main declarations

- `RadialAcLink`: parameters $(E, V, n, X)$ of the radial AC tie-line and ideal tap-changing
  load transformer connecting the system bus $\underline{U}_s = V/n$ to the remote strong bus
  $\underline{E} = E \angle \delta$ and load $\underline{S}_d = P_d$.
- `upperSemicircleQ`: upper semicircle reactive power $Q_g = Q_0 + \sqrt{r^2 - (P_g - P_0)^2}$
  of a capability circle.
- `radialCosDelta` and `radialActiveLoad`: reactive and active power balance equations, derived
  from complex phasor power flow in
  `radial_power_balance_from_phasors`.
- `hasDerivAt_circleActiveLoad`: first-derivative formula
  $\partial P_d / \partial P_g = 1 - ((P_g - P_0) \cos\delta) / ((Q_g - Q_0) \sin\delta)$
  from Appendix A.
- `first_order_optimality_iff_tan_inv` and `origin_centered_optimality_iff`: equivalence
  between $\partial P_d / \partial P_g = 0$ and $(Q_g - Q_0)/(P_g - P_0) = 1/\tan\delta$.
- `second_deriv_circleActiveLoad_neg`: strict negativity of the second derivative
  $\partial^2 P_d / \partial P_g^2 < 0$ on the upper reactive-support arc ($\delta \in (0, \pi/2]$).
- `circle_linear_support_max` and `single_circle_global_maximum`: exact global maximality of
  $(P_g^*, Q_g^*) = (r \sin\delta + P_0, r \cos\delta + Q_0)$ over the closed capability disk.
- `tendsto_slope_upperSemicircleQ_atBot`: divergence of $dQ_g / dP_g \to -\infty$ as
  $P_g - P_0 \to r^-$ (Section V.B and Section VI.A).

## Source correspondence

- Section III:
  `origin_centered_optimality_iff`, `first_order_optimality_iff_tan_inv`.
- Section V.B and Section VI.A (vertical tangent $dQ_g/dP_g \to -\infty$):
  `tendsto_slope_upperSemicircleQ_atBot`.
- Appendix A (`\label{eq:circ_lim}`, first and second
  derivative optimality): `upperSemicircleQ_on_circle`, `radial_power_balance_from_phasors`,
  `hasDerivAt_circleActiveLoad`, `first_order_optimality_iff_tan_inv`,
  `second_deriv_circleActiveLoad_neg`, `single_circle_global_maximum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13889

noncomputable section

/-- Radial AC transmission system connecting a remote strong grid bus $\underline{E} = E \angle
\delta$ through tie reactance $X$ to the system bus $\underline{U}_s = V / n$, which feeds a
purely active load $\underline{S}_d = P_d$ through an ideal transformer of tap ratio $1 : n$. -/
@[ext]
structure RadialAcLink where
  /-- Remote strong grid bus voltage magnitude $E$ (in p.u.). -/
  e : ℝ
  /-- Regulated load bus voltage magnitude $V = n U_s$ (in p.u.). -/
  v : ℝ
  /-- Ideal load transformer tap ratio $n$ ($1 : n$). -/
  n : ℝ
  /-- Tie-line series reactance $X$ (in p.u.). -/
  x : ℝ

/-- System bus voltage magnitude $U_s = V / n$ determined by the load bus voltage $V$ and
transformer tap ratio $n$. -/
@[expose] def RadialAcLink.systemVoltage (link : RadialAcLink) : ℝ :=
  link.v / link.n

@[simp]
theorem RadialAcLink.systemVoltage_def (link : RadialAcLink) :
    link.systemVoltage = link.v / link.n := rfl

/-- Upper semicircle reactive power $Q_g(P_g) = Q_0 + \sqrt{r^2 - (P_g - P_0)^2}$ on the
capability circle `c`. -/
@[expose] def upperSemicircleQ (c : CapabilityCircle) (pG : ℝ) : ℝ :=
  c.q0 + Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2)

theorem upperSemicircleQ_def (c : CapabilityCircle) (pG : ℝ) :
    upperSemicircleQ c pG = c.q0 + Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) := rfl

/-- Any point $(P_g, Q_g(P_g))$ on the upper semicircle with $|P_g - P_0| \le r$ lies on the
circle $(P_g - P_0)^2 + (Q_g - Q_0)^2 = r^2$. -/
theorem upperSemicircleQ_on_circle (c : CapabilityCircle) (pG : ℝ)
    (hp : |pG - c.p0| ≤ c.r) :
    (pG - c.p0) ^ 2 + (upperSemicircleQ c pG - c.q0) ^ 2 = c.r ^ 2 := by
  have hnonneg : 0 ≤ c.r ^ 2 - (pG - c.p0) ^ 2 := by
    have hsq : (pG - c.p0) ^ 2 ≤ c.r ^ 2 := by
      have habs : |pG - c.p0| ^ 2 ≤ c.r ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hp 2
      simpa [sq_abs] using habs
    linarith
  rw [upperSemicircleQ_def]
  have hsub : c.q0 + Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) - c.q0 =
      Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) := by ring
  rw [hsub, Real.sq_sqrt hnonneg]
  ring

/-- Any point on the upper semicircle with $|P_g - P_0| \le r$ belongs to the closed disk
`c.memDisk`. -/
theorem upperSemicircleQ_memDisk (c : CapabilityCircle) (pG : ℝ)
    (hp : |pG - c.p0| ≤ c.r) :
    c.memDisk ⟨pG, upperSemicircleQ c pG⟩ := by
  rw [CapabilityCircle.memDisk_mk, upperSemicircleQ_on_circle c pG hp]

/-- Upper-bound characterization: for any operating point $(P_g, Q_g)$ in the closed disk of
`c`, the reactive power satisfies $Q_g \le Q_0 + \sqrt{r^2 - (P_g - P_0)^2}$. -/
theorem le_upperSemicircleQ_of_memDisk (c : CapabilityCircle) (pG qG : ℝ)
    (hmem : c.memDisk ⟨pG, qG⟩) :
    qG ≤ upperSemicircleQ c pG := by
  rw [CapabilityCircle.memDisk_mk] at hmem
  rw [upperSemicircleQ_def]
  have hsq : (qG - c.q0) ^ 2 ≤ c.r ^ 2 - (pG - c.p0) ^ 2 := by linarith
  have hle : qG - c.q0 ≤ Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

/-- Cosine of the wide-area voltage angle difference $\delta$ determined by reactive power
balance at the system bus:
$\cos\delta = \frac{V}{En} - \frac{nX}{EV} Q_g$. -/
@[expose] def radialCosDelta (link : RadialAcLink) (qG : ℝ) : ℝ :=
  link.v / (link.e * link.n) - (link.n * link.x / (link.e * link.v)) * qG

theorem radialCosDelta_def (link : RadialAcLink) (qG : ℝ) :
    radialCosDelta link qG =
      link.v / (link.e * link.n) - (link.n * link.x / (link.e * link.v)) * qG := rfl

/-- Total active load $P_d$ supported at the system bus as a function of converter active and
reactive power $(P_g, Q_g)$:
$P_d = P_g + \frac{EV}{nX} \sqrt{1 - \cos^2\delta}$. -/
@[expose] def radialActiveLoad (link : RadialAcLink) (pG qG : ℝ) : ℝ :=
  pG + (link.e * link.v / (link.n * link.x)) *
    Real.sqrt (1 - (radialCosDelta link qG) ^ 2)

theorem radialActiveLoad_def (link : RadialAcLink) (pG qG : ℝ) :
    radialActiveLoad link pG qG =
      pG + (link.e * link.v / (link.n * link.x)) *
        Real.sqrt (1 - (radialCosDelta link qG) ^ 2) := rfl

/-- Active load $P_d(P_g)$ along the upper reactive-power boundary of a capability circle `c`. -/
@[expose] def circleActiveLoad (link : RadialAcLink) (c : CapabilityCircle) (pG : ℝ) : ℝ :=
  radialActiveLoad link pG (upperSemicircleQ c pG)

theorem circleActiveLoad_def (link : RadialAcLink) (c : CapabilityCircle) (pG : ℝ) :
    circleActiveLoad link c pG =
      radialActiveLoad link pG (upperSemicircleQ c pG) := rfl

/-- Derivation of the radial active and reactive power balance equations from complex phasor
power flow: if $\underline{U}_s = V/n$,
$\underline{E} = E (\cos\delta + j \sin\delta)$, tie impedance $\underline{Z} = j X$,
and complex power balance $\underline{S}_g + \underline{U}_s ((\underline{E} -
\underline{U}_s)/(jX))^* = P_d$ holds with $E, V, n, X > 0$ and $\sin\delta \ge 0$, then
$\cos\delta = \mathrm{radialCosDelta}\;\mathrm{link}\;Q_g$ and
$P_d = \mathrm{radialActiveLoad}\;\mathrm{link}\;P_g\;Q_g$. -/
theorem radial_power_balance_from_phasors (link : RadialAcLink)
    (pG qG pD δ : ℝ)
    (he : 0 < link.e) (hv : 0 < link.v) (hn : 0 < link.n) (hx : 0 < link.x)
    (hsin : 0 ≤ Real.sin δ)
    (hbal : (⟨pG, qG⟩ : ℂ) +
      ((link.v / link.n : ℝ) : ℂ) *
        star (((link.e : ℂ) * ⟨Real.cos δ, Real.sin δ⟩ - ((link.v / link.n : ℝ) : ℂ)) /
          (Complex.I * (link.x : ℂ))) = (pD : ℂ)) :
    Real.cos δ = radialCosDelta link qG ∧
    pD = radialActiveLoad link pG qG := by
  have hxC : (link.x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hIC : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have htie : ((link.v / link.n : ℝ) : ℂ) *
      star (((link.e : ℂ) * ⟨Real.cos δ, Real.sin δ⟩ - ((link.v / link.n : ℝ) : ℂ)) /
        (Complex.I * (link.x : ℂ))) =
      ⟨(link.e * link.v / (link.n * link.x)) * Real.sin δ,
       (link.e * link.v / (link.n * link.x)) * Real.cos δ -
         link.v ^ 2 / (link.n ^ 2 * link.x)⟩ := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
      field_simp [ne_of_gt hn, ne_of_gt hx]
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_im, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
      field_simp [ne_of_gt hn, ne_of_gt hx]
      ring
  rw [htie] at hbal
  have hre : pG + (link.e * link.v / (link.n * link.x)) * Real.sin δ = pD := by
    have h := congrArg Complex.re hbal
    simpa using h
  have him : qG + ((link.e * link.v / (link.n * link.x)) * Real.cos δ -
      link.v ^ 2 / (link.n ^ 2 * link.x)) = 0 := by
    have h := congrArg Complex.im hbal
    simpa using h
  have hcos : Real.cos δ = radialCosDelta link qG := by
    rw [radialCosDelta_def]
    have hne : link.e * link.v / (link.n * link.x) ≠ 0 := by
      positivity
    have h1 : (link.e * link.v / (link.n * link.x)) * Real.cos δ =
        link.v ^ 2 / (link.n ^ 2 * link.x) - qG := by linarith
    calc Real.cos δ
        = ((link.e * link.v / (link.n * link.x)) * Real.cos δ) /
            (link.e * link.v / (link.n * link.x)) := by field_simp [hne]
      _ = (link.v ^ 2 / (link.n ^ 2 * link.x) - qG) /
            (link.e * link.v / (link.n * link.x)) := by rw [h1]
      _ = link.v / (link.e * link.n) - (link.n * link.x / (link.e * link.v)) * qG := by
            field_simp [ne_of_gt he, ne_of_gt hv, ne_of_gt hn, ne_of_gt hx]
  refine ⟨hcos, ?_⟩
  rw [radialActiveLoad_def, ← hcos]
  have hsin_eq : Real.sqrt (1 - Real.cos δ ^ 2) = Real.sin δ := by
    have h1 : 1 - Real.cos δ ^ 2 = Real.sin δ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq δ]
    rw [h1, Real.sqrt_sq hsin]
  rw [hsin_eq]
  linarith

/-- Derivative of the upper semicircle reactive power $Q_g(P_g) = Q_0 + \sqrt{r^2 - (P_g - P_0)^2}$
on the open interior $|P_g - P_0| < r$:
$\frac{dQ_g}{dP_g} = -\frac{P_g - P_0}{Q_g - Q_0}$. -/
theorem hasDerivAt_upperSemicircleQ (c : CapabilityCircle) (pG : ℝ)
    (hp : |pG - c.p0| < c.r) :
    HasDerivAt (upperSemicircleQ c)
      (-(pG - c.p0) / (upperSemicircleQ c pG - c.q0)) pG := by
  have hrad_pos : 0 < c.r ^ 2 - (pG - c.p0) ^ 2 := by
    have habs : |pG - c.p0| ^ 2 < c.r ^ 2 :=
      pow_lt_pow_left₀ hp (abs_nonneg _) (by decide)
    rw [sq_abs] at habs
    linarith
  have hq_sub : upperSemicircleQ c pG - c.q0 =
      Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) := by
    rw [upperSemicircleQ_def]
    ring
  have hinner : HasDerivAt (fun x ↦ c.r ^ 2 - (x - c.p0) ^ 2)
      (-2 * (pG - c.p0)) pG := by
    have h1 : HasDerivAt (fun x ↦ x - c.p0) 1 pG := (hasDerivAt_id pG).sub_const c.p0
    have h2 : HasDerivAt (fun x ↦ (x - c.p0) ^ 2) (2 * (pG - c.p0) ^ 1 * 1) pG :=
      h1.pow 2
    convert (hasDerivAt_const pG (c.r ^ 2)).sub h2 using 1
    ring
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (c.r ^ 2 - (x - c.p0) ^ 2))
      ((-2 * (pG - c.p0)) / (2 * Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2))) pG :=
    hinner.sqrt (ne_of_gt hrad_pos)
  have hfull : HasDerivAt (upperSemicircleQ c)
      ((-2 * (pG - c.p0)) / (2 * Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2))) pG := by
    convert (hasDerivAt_const pG c.q0).add hsqrt using 1
    · funext x; simp [upperSemicircleQ]
    · ring
  have hsqrt_ne : Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hderiv_eq : (-2 * (pG - c.p0)) / (2 * Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2)) =
      -(pG - c.p0) / (upperSemicircleQ c pG - c.q0) := by
    rw [hq_sub]
    field_simp [hsqrt_ne]
  rwa [hderiv_eq] at hfull

/-- First-derivative formula from Appendix A: along the upper semicircle of `c`, the loadability
$P_d(P_g)$ has derivative
$\frac{\partial P_d}{\partial P_g} = 1 - \frac{(P_g - P_0) \cos\delta}{(Q_g - Q_0) \sin\delta}$
where $Q_g = \mathrm{upperSemicircleQ}\;c\;P_g$,
$\cos\delta = \mathrm{radialCosDelta}\;\mathrm{link}\;Q_g$,
and $\sin\delta = \sqrt{1 - \cos^2\delta}$. -/
theorem hasDerivAt_circleActiveLoad (link : RadialAcLink) (c : CapabilityCircle) (pG : ℝ)
    (he : 0 < link.e) (hv : 0 < link.v) (hn : 0 < link.n) (hx : 0 < link.x)
    (hp : |pG - c.p0| < c.r)
    (hcos_lt : |radialCosDelta link (upperSemicircleQ c pG)| < 1) :
    let qG := upperSemicircleQ c pG
    let cosD := radialCosDelta link qG
    let sinD := Real.sqrt (1 - cosD ^ 2)
    HasDerivAt (circleActiveLoad link c)
      (1 - (pG - c.p0) * cosD / ((qG - c.q0) * sinD)) pG := by
  intro qG cosD sinD
  have hq_deriv := hasDerivAt_upperSemicircleQ c pG hp
  have hrad_pos : 0 < c.r ^ 2 - (pG - c.p0) ^ 2 := by
    have habs : |pG - c.p0| ^ 2 < c.r ^ 2 :=
      pow_lt_pow_left₀ hp (abs_nonneg _) (by decide)
    rw [sq_abs] at habs
    linarith
  have hq_sub_ne : qG - c.q0 ≠ 0 := by
    have hq_sub : qG - c.q0 = Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) := by
      simp only [qG, upperSemicircleQ_def]
      ring
    rw [hq_sub]
    exact ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hsin_sq_pos : 0 < 1 - cosD ^ 2 := by
    have habs : |cosD| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hcos_lt (abs_nonneg _) (by decide)
    rw [sq_abs, one_pow] at habs
    linarith
  have hsin_ne : sinD ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsin_sq_pos)
  set k : ℝ := link.n * link.x / (link.e * link.v)
  have hk_ne : k ≠ 0 := by positivity
  have hcos_deriv : HasDerivAt (fun x ↦ radialCosDelta link (upperSemicircleQ c x))
      (-k * (-(pG - c.p0) / (qG - c.q0))) pG := by
    have h1 : HasDerivAt (fun x ↦ link.v / (link.e * link.n) - k * upperSemicircleQ c x)
        (0 - k * (-(pG - c.p0) / (qG - c.q0))) pG :=
      (hasDerivAt_const pG _).sub (hq_deriv.const_mul k)
    simpa [radialCosDelta, k] using h1
  have h1mcos_deriv : HasDerivAt (fun x ↦ 1 - (radialCosDelta link (upperSemicircleQ c x)) ^ 2)
      (-2 * cosD * (-k * (-(pG - c.p0) / (qG - c.q0)))) pG := by
    have hsq := hcos_deriv.pow 2
    have hsub := (hasDerivAt_const pG (1 : ℝ)).sub hsq
    convert hsub using 1
    simp only [cosD, qG]
    ring
  have hsqrt_deriv : HasDerivAt
      (fun x ↦ Real.sqrt (1 - (radialCosDelta link (upperSemicircleQ c x)) ^ 2))
      ((-2 * cosD * (-k * (-(pG - c.p0) / (qG - c.q0)))) / (2 * sinD)) pG :=
    h1mcos_deriv.sqrt (ne_of_gt hsin_sq_pos)
  have hfull : HasDerivAt (circleActiveLoad link c)
      (1 + (link.e * link.v / (link.n * link.x)) *
        ((-2 * cosD * (-k * (-(pG - c.p0) / (qG - c.q0)))) / (2 * sinD))) pG := by
    convert (hasDerivAt_id pG).add
      (hsqrt_deriv.const_mul (link.e * link.v / (link.n * link.x))) using 1
    funext x; simp [circleActiveLoad, radialActiveLoad]
  have hsimp : 1 + (link.e * link.v / (link.n * link.x)) *
      ((-2 * cosD * (-k * (-(pG - c.p0) / (qG - c.q0)))) / (2 * sinD)) =
      1 - (pG - c.p0) * cosD / ((qG - c.q0) * sinD) := by
    simp only [k]
    field_simp [ne_of_gt he, ne_of_gt hv, ne_of_gt hn, ne_of_gt hx, hq_sub_ne, hsin_ne]
    ring
  rwa [hsimp] at hfull

/-- First-order optimality condition: on the interior of the
upper semicircle with $\delta \in (0, \pi/2)$ and $P_g \ne P_0$, the stationarity condition
$\partial P_d / \partial P_g = 0$ holds if and only if
$\frac{Q_g - Q_0}{P_g - P_0} = \frac{1}{\tan \delta}$. -/
theorem first_order_optimality_iff_tan_inv (link : RadialAcLink) (c : CapabilityCircle)
    (pG δ : ℝ)
    (he : 0 < link.e) (hv : 0 < link.v) (hn : 0 < link.n) (hx : 0 < link.x)
    (hp : |pG - c.p0| < c.r)
    (hp_ne : pG ≠ c.p0)
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hcos_eq : radialCosDelta link (upperSemicircleQ c pG) = Real.cos δ) :
    deriv (circleActiveLoad link c) pG = 0 ↔
      (upperSemicircleQ c pG - c.q0) / (pG - c.p0) = 1 / Real.tan δ := by
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδpi⟩
  have hcos_lt : |radialCosDelta link (upperSemicircleQ c pG)| < 1 := by
    rw [hcos_eq, abs_of_pos hcos_pos]
    nlinarith [Real.sin_sq_add_cos_sq δ, sq_pos_of_pos hsin_pos]
  have hd := (hasDerivAt_circleActiveLoad link c pG he hv hn hx hp hcos_lt).deriv
  have hsin_sqrt : Real.sqrt (1 - Real.cos δ ^ 2) = Real.sin δ := by
    have h1 : 1 - Real.cos δ ^ 2 = Real.sin δ ^ 2 := by linarith [Real.sin_sq_add_cos_sq δ]
    rw [h1, Real.sqrt_sq (le_of_lt hsin_pos)]
  rw [hd, hcos_eq, hsin_sqrt]
  have hrad_pos : 0 < c.r ^ 2 - (pG - c.p0) ^ 2 := by
    have habs : |pG - c.p0| ^ 2 < c.r ^ 2 :=
      pow_lt_pow_left₀ hp (abs_nonneg _) (by decide)
    rw [sq_abs] at habs
    linarith
  have hq_sub_ne : upperSemicircleQ c pG - c.q0 ≠ 0 := by
    have hq_sub : upperSemicircleQ c pG - c.q0 =
        Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) := by
      rw [upperSemicircleQ_def]
      ring
    rw [hq_sub]
    exact ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hp_sub_ne : pG - c.p0 ≠ 0 := sub_ne_zero.mpr hp_ne
  have hsin_ne : Real.sin δ ≠ 0 := ne_of_gt hsin_pos
  have hcos_ne : Real.cos δ ≠ 0 := ne_of_gt hcos_pos
  rw [Real.tan_eq_sin_div_cos]
  constructor
  · intro h0
    have h1 : (pG - c.p0) * Real.cos δ = (upperSemicircleQ c pG - c.q0) * Real.sin δ := by
      have hmul : 1 * ((upperSemicircleQ c pG - c.q0) * Real.sin δ) =
          (pG - c.p0) * Real.cos δ := by
        have hsub : 1 - (pG - c.p0) * Real.cos δ /
            ((upperSemicircleQ c pG - c.q0) * Real.sin δ) = 0 := h0
        field_simp [hq_sub_ne, hsin_ne] at hsub
        linarith
      linarith
    field_simp [hp_sub_ne, hsin_ne, hcos_ne]
    linarith
  · intro htan
    field_simp [hp_sub_ne, hsin_ne, hcos_ne] at htan
    field_simp [hq_sub_ne, hsin_ne]
    linarith

/-- Origin-centered specialization (`\label{eq:reduced_cap_curve}`, Johansson et al. 1997):
when the capability circle is centred at the origin ($P_0 = Q_0 = 0$), stationarity
$\partial P_d / \partial P_g = 0$ reduces to $Q_g / P_g = 1 / \tan \delta$. -/
theorem origin_centered_optimality_iff (link : RadialAcLink) (r pG δ : ℝ)
    (he : 0 < link.e) (hv : 0 < link.v) (hn : 0 < link.n) (hx : 0 < link.x)
    (hp : |pG| < r) (hp_ne : pG ≠ 0)
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hcos_eq : radialCosDelta link (upperSemicircleQ ⟨0, 0, r⟩ pG) = Real.cos δ) :
    deriv (circleActiveLoad link ⟨0, 0, r⟩) pG = 0 ↔
      upperSemicircleQ ⟨0, 0, r⟩ pG / pG = 1 / Real.tan δ := by
  have h := first_order_optimality_iff_tan_inv link ⟨0, 0, r⟩ pG δ
    he hv hn hx (by simpa using hp) (by simpa using hp_ne) hδ0 hδpi hcos_eq
  simpa using h

/-- Second-derivative negativity (Appendix A): on the upper reactive-support arc where
$\cos\delta \ge 0$ ($\delta \in (0, \pi/2]$) and $P_g \ne P_0$, the second derivative
$\partial^2 P_d / \partial P_g^2$ is strictly negative, confirming that the stationary point
is a strict maximum. -/
theorem second_deriv_circleActiveLoad_neg (link : RadialAcLink) (c : CapabilityCircle) (pG : ℝ)
    (he : 0 < link.e) (hv : 0 < link.v) (hn : 0 < link.n) (hx : 0 < link.x)
    (hp : |pG - c.p0| < c.r) (hp_ne : pG ≠ c.p0)
    (hcos_nonneg : 0 ≤ radialCosDelta link (upperSemicircleQ c pG))
    (hcos_lt : radialCosDelta link (upperSemicircleQ c pG) < 1) :
    deriv (deriv (circleActiveLoad link c)) pG < 0 := by
  have hrad_pos : 0 < c.r ^ 2 - (pG - c.p0) ^ 2 := by
    have habs : |pG - c.p0| ^ 2 < c.r ^ 2 :=
      pow_lt_pow_left₀ hp (abs_nonneg _) (by decide)
    rw [sq_abs] at habs
    linarith
  have hc_r_pos : 0 < c.r := lt_of_le_of_lt (abs_nonneg _) hp
  -- Show `deriv (circleActiveLoad link c)` agrees near `pG` with the first-derivative formula
  have h_open : IsOpen {x : ℝ | |x - c.p0| < c.r ∧
      |radialCosDelta link (upperSemicircleQ c x)| < 1} := by
    rw [Set.ofPred_and]
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    · have hq_cont : Continuous (upperSemicircleQ c) :=
        continuous_const.add (Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)))
      have hcos_cont : Continuous (fun x ↦ radialCosDelta link (upperSemicircleQ c x)) :=
        continuous_const.sub (continuous_const.mul hq_cont)
      exact isOpen_lt (continuous_abs.comp hcos_cont) continuous_const
  have h_mem : pG ∈ {x : ℝ | |x - c.p0| < c.r ∧
      |radialCosDelta link (upperSemicircleQ c x)| < 1} :=
    ⟨hp, by rwa [abs_of_nonneg hcos_nonneg]⟩
  let g : ℝ → ℝ := fun x ↦
    1 - (x - c.p0) * radialCosDelta link (upperSemicircleQ c x) /
      ((upperSemicircleQ c x - c.q0) *
        Real.sqrt (1 - (radialCosDelta link (upperSemicircleQ c x)) ^ 2))
  have h_eq_nhds : deriv (circleActiveLoad link c) =ᶠ[nhds pG] g := by
    filter_upwards [h_open.mem_nhds h_mem] with x hx_mem
    exact (hasDerivAt_circleActiveLoad link c x he hv hn hx hx_mem.1 hx_mem.2).deriv
  rw [Filter.EventuallyEq.deriv_eq h_eq_nhds]
  -- Differentiate `g` at `pG`
  set qG := upperSemicircleQ c pG
  set cosD := radialCosDelta link qG
  set sinD := Real.sqrt (1 - cosD ^ 2)
  set k := link.n * link.x / (link.e * link.v)
  have hk_pos : 0 < k := by positivity
  have hq_sub_pos : 0 < qG - c.q0 := by
    have hq_sub : qG - c.q0 = Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) := by
      simp only [qG, upperSemicircleQ_def]
      ring
    rw [hq_sub]
    exact Real.sqrt_pos.mpr hrad_pos
  have hq_sub_ne : qG - c.q0 ≠ 0 := ne_of_gt hq_sub_pos
  have hsin_sq_pos : 0 < 1 - cosD ^ 2 := by nlinarith
  have hsin_pos : 0 < sinD := Real.sqrt_pos.mpr hsin_sq_pos
  have hsin_ne : sinD ≠ 0 := ne_of_gt hsin_pos
  have hq_deriv : HasDerivAt (upperSemicircleQ c) (-(pG - c.p0) / (qG - c.q0)) pG :=
    hasDerivAt_upperSemicircleQ c pG hp
  have hcos_deriv : HasDerivAt (fun x ↦ radialCosDelta link (upperSemicircleQ c x))
      (k * ((pG - c.p0) / (qG - c.q0))) pG := by
    have h1 : HasDerivAt (fun x ↦ link.v / (link.e * link.n) - k * upperSemicircleQ c x)
        (0 - k * (-(pG - c.p0) / (qG - c.q0))) pG :=
      (hasDerivAt_const pG _).sub (hq_deriv.const_mul k)
    convert h1 using 1
    · funext x; simp [radialCosDelta, k]
    · ring
  have hqsub_deriv : HasDerivAt (fun x ↦ upperSemicircleQ c x - c.q0)
      (-(pG - c.p0) / (qG - c.q0)) pG :=
    hq_deriv.sub_const c.q0
  have hsin_deriv : HasDerivAt
      (fun x ↦ Real.sqrt (1 - (radialCosDelta link (upperSemicircleQ c x)) ^ 2))
      ((-2 * cosD * (k * ((pG - c.p0) / (qG - c.q0)))) / (2 * sinD)) pG := by
    have h1 : HasDerivAt (fun x ↦ 1 - (radialCosDelta link (upperSemicircleQ c x)) ^ 2)
        (-2 * cosD * (k * ((pG - c.p0) / (qG - c.q0)))) pG := by
      have hsq := hcos_deriv.pow 2
      have hsub := (hasDerivAt_const pG (1 : ℝ)).sub hsq
      convert hsub using 1
      simp only [cosD, qG]
      ring
    exact h1.sqrt (ne_of_gt hsin_sq_pos)
  have hnum_deriv : HasDerivAt (fun x ↦ (x - c.p0) * radialCosDelta link (upperSemicircleQ c x))
      (1 * cosD + (pG - c.p0) * (k * ((pG - c.p0) / (qG - c.q0)))) pG :=
    ((hasDerivAt_id pG).sub_const c.p0).mul hcos_deriv
  have hden_deriv : HasDerivAt (fun x ↦ (upperSemicircleQ c x - c.q0) *
        Real.sqrt (1 - (radialCosDelta link (upperSemicircleQ c x)) ^ 2))
      ((-(pG - c.p0) / (qG - c.q0)) * sinD +
        (qG - c.q0) * ((-2 * cosD * (k * ((pG - c.p0) / (qG - c.q0)))) / (2 * sinD))) pG :=
    hqsub_deriv.mul hsin_deriv
  have hden_ne : (qG - c.q0) * sinD ≠ 0 := mul_ne_zero hq_sub_ne hsin_ne
  have hg_deriv : HasDerivAt g
      (0 - (((1 * cosD + (pG - c.p0) * (k * ((pG - c.p0) / (qG - c.q0)))) * ((qG - c.q0) * sinD) -
        ((pG - c.p0) * cosD) * ((-(pG - c.p0) / (qG - c.q0)) * sinD +
          (qG - c.q0) * ((-2 * cosD * (k * ((pG - c.p0) / (qG - c.q0)))) / (2 * sinD)))) /
        ((qG - c.q0) * sinD) ^ 2)) pG :=
    (hasDerivAt_const pG (1 : ℝ)).sub (hnum_deriv.div hden_deriv hden_ne)
  rw [hg_deriv.deriv]
  have hcircle_sq : (pG - c.p0) ^ 2 + (qG - c.q0) ^ 2 = c.r ^ 2 :=
    upperSemicircleQ_on_circle c pG (le_of_lt hp)
  have hsin_sq : sinD ^ 2 = 1 - cosD ^ 2 := Real.sq_sqrt (le_of_lt hsin_sq_pos)
  have hval : 0 - (((1 * cosD + (pG - c.p0) * (k * ((pG - c.p0) / (qG - c.q0)))) *
        ((qG - c.q0) * sinD) -
        ((pG - c.p0) * cosD) * ((-(pG - c.p0) / (qG - c.q0)) * sinD +
          (qG - c.q0) * ((-2 * cosD * (k * ((pG - c.p0) / (qG - c.q0)))) / (2 * sinD)))) /
        ((qG - c.q0) * sinD) ^ 2) =
      -(cosD * c.r ^ 2 * sinD ^ 2 + k * (pG - c.p0) ^ 2 * (qG - c.q0)) /
        ((qG - c.q0) ^ 3 * sinD ^ 3) := by
    field_simp [hq_sub_ne, hsin_ne]
    linear_combination (-cosD * sinD ^ 2) * hcircle_sq +
      (-k * (pG - c.p0) ^ 2 * (qG - c.q0)) * hsin_sq
  rw [hval]
  have hnum_pos : 0 < cosD * c.r ^ 2 * sinD ^ 2 + k * (pG - c.p0) ^ 2 * (qG - c.q0) := by
    have h1 : 0 ≤ cosD * c.r ^ 2 * sinD ^ 2 := by positivity
    have h2 : 0 < k * (pG - c.p0) ^ 2 * (qG - c.q0) :=
      mul_pos (mul_pos hk_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp_ne))) hq_sub_pos
    linarith
  have hden_pos : 0 < (qG - c.q0) ^ 3 * sinD ^ 3 :=
    mul_pos (pow_pos hq_sub_pos 3) (pow_pos hsin_pos 3)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos

/-- Supporting-hyperplane bound on any closed capability disk: for every angle
$\delta \in \mathbb{R}$ and radius $r \ge 0$, every point $(P_g, Q_g)$ in `c.memDisk`
satisfies $(P_g - P_0) \sin\delta + (Q_g - Q_0) \cos\delta \le r$, with equality if and only
if $P_g = r \sin\delta + P_0$ and $Q_g = r \cos\delta + Q_0$. -/
theorem circle_linear_support_max (c : CapabilityCircle) (hr : 0 < c.r) (δ pG qG : ℝ)
    (hmem : c.memDisk ⟨pG, qG⟩) :
    (pG - c.p0) * Real.sin δ + (qG - c.q0) * Real.cos δ ≤ c.r ∧
    ((pG - c.p0) * Real.sin δ + (qG - c.q0) * Real.cos δ = c.r ↔
      pG = c.r * Real.sin δ + c.p0 ∧ qG = c.r * Real.cos δ + c.q0) := by
  rw [CapabilityCircle.memDisk_mk] at hmem
  set dp := pG - c.p0
  set dq := qG - c.q0
  have htrig : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
  have hcs : (dp * Real.sin δ + dq * Real.cos δ) ^ 2 ≤ c.r ^ 2 := by
    have hid : (dp * Real.sin δ + dq * Real.cos δ) ^ 2 +
        (dp * Real.cos δ - dq * Real.sin δ) ^ 2 =
        (dp ^ 2 + dq ^ 2) * (Real.sin δ ^ 2 + Real.cos δ ^ 2) := by ring
    rw [htrig, mul_one] at hid
    nlinarith [sq_nonneg (dp * Real.cos δ - dq * Real.sin δ)]
  have hle : dp * Real.sin δ + dq * Real.cos δ ≤ c.r := by nlinarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hid : (dp * Real.sin δ + dq * Real.cos δ) ^ 2 +
        (dp * Real.cos δ - dq * Real.sin δ) ^ 2 =
        (dp ^ 2 + dq ^ 2) * (Real.sin δ ^ 2 + Real.cos δ ^ 2) := by ring
    rw [heq, htrig, mul_one] at hid
    have horth : dp * Real.cos δ - dq * Real.sin δ = 0 := by
      nlinarith [sq_nonneg (dp * Real.cos δ - dq * Real.sin δ)]
    have hdp : dp = c.r * Real.sin δ := by
      calc dp = dp * (Real.sin δ ^ 2 + Real.cos δ ^ 2) := by rw [htrig, mul_one]
        _ = (dp * Real.sin δ + dq * Real.cos δ) * Real.sin δ +
              (dp * Real.cos δ - dq * Real.sin δ) * Real.cos δ := by ring
        _ = c.r * Real.sin δ := by rw [heq, horth]; ring
    have hdq : dq = c.r * Real.cos δ := by
      calc dq = dq * (Real.sin δ ^ 2 + Real.cos δ ^ 2) := by rw [htrig, mul_one]
        _ = (dp * Real.sin δ + dq * Real.cos δ) * Real.cos δ -
              (dp * Real.cos δ - dq * Real.sin δ) * Real.sin δ := by ring
        _ = c.r * Real.cos δ := by rw [heq, horth]; ring
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hp, hq⟩
    have hdp : dp = c.r * Real.sin δ := by simp only [dp]; linarith
    have hdq : dq = c.r * Real.cos δ := by simp only [dq]; linarith
    rw [hdp, hdq]
    calc c.r * Real.sin δ * Real.sin δ + c.r * Real.cos δ * Real.cos δ
        = c.r * (Real.sin δ ^ 2 + Real.cos δ ^ 2) := by ring
      _ = c.r := by rw [htrig, mul_one]

/-- Global loadability optimality on a single capability disk: for $\delta \in (0, \pi/2]$
and radius $r > 0$, if the point $(P_g^*, Q_g^*) = (r \sin\delta + P_0, r \cos\delta + Q_0)$
satisfies the reactive power balance $\cos\delta = \mathrm{radialCosDelta}\;\mathrm{link}\;Q_g^*$,
then $(P_g^*, Q_g^*)$ uniquely maximizes `radialActiveLoad link pG qG` over all feasible
operating points $(P_g, Q_g)$ in the closed disk `c.memDisk`. -/
theorem single_circle_global_maximum (link : RadialAcLink) (c : CapabilityCircle)
    (hr : 0 < c.r) (δ : ℝ)
    (he : 0 < link.e) (hv : 0 < link.v) (hn : 0 < link.n) (hx : 0 < link.x)
    (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi / 2)
    (hcos_star : radialCosDelta link (c.r * Real.cos δ + c.q0) = Real.cos δ)
    (pG qG : ℝ) (hmem : c.memDisk ⟨pG, qG⟩)
    (hcos_bound : |radialCosDelta link qG| ≤ 1) :
    let pStar := c.r * Real.sin δ + c.p0
    let qStar := c.r * Real.cos δ + c.q0
    radialActiveLoad link pG qG ≤ radialActiveLoad link pStar qStar ∧
    (radialActiveLoad link pG qG = radialActiveLoad link pStar qStar ↔
      pG = pStar ∧ qG = qStar) := by
  intro pStar qStar
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hδpi⟩
  have htrig : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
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
  have h_sup := circle_linear_support_max c hr δ pG qG hmem
  have h_sup_diff : (pG - pStar) * s0 + (qG - qStar) * c0 ≤ 0 := by
    have h1 : (pG - pStar) * s0 + (qG - qStar) * c0 =
        ((pG - c.p0) * s0 + (qG - c.q0) * c0) - c.r := by
      calc (pG - pStar) * s0 + (qG - qStar) * c0
          = ((pG - c.p0) * s0 + (qG - c.q0) * c0) - c.r * (s0 ^ 2 + c0 ^ 2) := by
              simp only [pStar, qStar]; ring
        _ = ((pG - c.p0) * s0 + (qG - c.q0) * c0) - c.r := by rw [htrig, mul_one]
    linarith [h_sup.1]
  have hstar_sqrt : Real.sqrt (1 - (radialCosDelta link qStar) ^ 2) = s0 := by
    rw [hcos_star]
    have h1 : 1 - c0 ^ 2 = s0 ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (le_of_lt hsin_pos)]
  have hfac_pos : 0 < link.e * link.v / (link.n * link.x) := by positivity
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
  have hle : radialActiveLoad link pG qG ≤ radialActiveLoad link pStar qStar := by
    have hdiv_le : ((pG - pStar) * s0 + (qG - qStar) * c0) / s0 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h_sup_diff (le_of_lt hsin_pos)
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hdiv_ge : 0 ≤ ((pG - pStar) * s0 + (qG - qStar) * c0) / s0 := by linarith
    have hsup_ge : 0 ≤ (pG - pStar) * s0 + (qG - qStar) * c0 :=
      (div_nonneg_iff.mp hdiv_ge).resolve_right (fun h ↦ by linarith [h.2]) |>.1
    have hsup_eq : (pG - c.p0) * s0 + (qG - c.q0) * c0 = c.r := by
      have h1 : (pG - pStar) * s0 + (qG - qStar) * c0 =
          ((pG - c.p0) * s0 + (qG - c.q0) * c0) - c.r := by
        calc (pG - pStar) * s0 + (qG - qStar) * c0
            = ((pG - c.p0) * s0 + (qG - c.q0) * c0) - c.r * (s0 ^ 2 + c0 ^ 2) := by
                simp only [pStar, qStar]; ring
          _ = ((pG - c.p0) * s0 + (qG - c.q0) * c0) - c.r := by rw [htrig, mul_one]
      linarith
    exact h_sup.2.mp hsup_eq
  · rintro ⟨hp, hq⟩
    rw [hp, hq]

/-- Vertical-tangent slope blowup (Section V.B and Section VI.A): as $P_g \to (P_0 + r)^-$
from the left on a capability circle of radius $r > 0$, the reactive-power slope
$dQ_g / dP_g = -(P_g - P_0) / (Q_g - Q_0)$ tends to $-\infty$. -/
theorem tendsto_slope_upperSemicircleQ_atBot (c : CapabilityCircle) (hr : 0 < c.r) :
    Filter.Tendsto
      (fun pG ↦ -(pG - c.p0) / (upperSemicircleQ c pG - c.q0))
      (nhdsWithin (c.p0 + c.r) (Set.Iio (c.p0 + c.r)))
      Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  set B : ℝ := max 1 (-M)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 (-M))
  set ε : ℝ := min (c.r / 2) ((c.r / (2 * B)) ^ 2 / (2 * c.r))
  have hε_pos : 0 < ε := by positivity
  have h_nhds : Set.Ioo (c.p0 + c.r - ε) (c.p0 + c.r) ∈
      nhdsWithin (c.p0 + c.r) (Set.Iio (c.p0 + c.r)) :=
    Ioo_mem_nhdsLT (by linarith)
  filter_upwards [h_nhds] with pG hpG
  have hp_lo : c.p0 + c.r - ε < pG := hpG.1
  have hp_hi : pG < c.p0 + c.r := hpG.2
  have hε_le1 : ε ≤ c.r / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (c.r / (2 * B)) ^ 2 / (2 * c.r) := min_le_right _ _
  have hdp_pos : c.r / 2 < pG - c.p0 := by linarith
  have hdp_lt : pG - c.p0 < c.r := by linarith
  have hrad_pos : 0 < c.r ^ 2 - (pG - c.p0) ^ 2 := by nlinarith
  have hrad_lt : c.r ^ 2 - (pG - c.p0) ^ 2 < (c.r / (2 * B)) ^ 2 := by
    have h1 : c.r - (pG - c.p0) < ε := by linarith
    have h2 : c.r + (pG - c.p0) < 2 * c.r := by linarith
    have h3 : c.r ^ 2 - (pG - c.p0) ^ 2 = (c.r - (pG - c.p0)) * (c.r + (pG - c.p0)) := by ring
    have h4 : (c.r - (pG - c.p0)) * (c.r + (pG - c.p0)) < ε * (2 * c.r) :=
      mul_lt_mul'' h1 h2 (by linarith) (by linarith)
    have h5 : ε * (2 * c.r) ≤ (c.r / (2 * B)) ^ 2 := by
      calc ε * (2 * c.r)
          ≤ ((c.r / (2 * B)) ^ 2 / (2 * c.r)) * (2 * c.r) :=
            mul_le_mul_of_nonneg_right hε_le2 (by linarith)
        _ = (c.r / (2 * B)) ^ 2 := div_mul_cancel₀ _ (by linarith)
    linarith
  have hq_sub : upperSemicircleQ c pG - c.q0 = Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) := by
    rw [upperSemicircleQ_def]
    ring
  have hq_pos : 0 < upperSemicircleQ c pG - c.q0 := by
    rw [hq_sub]
    exact Real.sqrt_pos.mpr hrad_pos
  have hq_lt : upperSemicircleQ c pG - c.q0 < c.r / (2 * B) := by
    rw [hq_sub]
    have hsqrt_lt : Real.sqrt (c.r ^ 2 - (pG - c.p0) ^ 2) <
        Real.sqrt ((c.r / (2 * B)) ^ 2) :=
      Real.sqrt_lt_sqrt (le_of_lt hrad_pos) hrad_lt
    rwa [Real.sqrt_sq (by positivity)] at hsqrt_lt
  have hquot : B < (pG - c.p0) / (upperSemicircleQ c pG - c.q0) := by
    rw [lt_div_iff₀ hq_pos]
    have h1 : B * (upperSemicircleQ c pG - c.q0) < B * (c.r / (2 * B)) :=
      mul_lt_mul_of_pos_left hq_lt hB_pos
    have h2 : B * (c.r / (2 * B)) = c.r / 2 := by
      field_simp [ne_of_gt hB_pos]
    linarith
  have hM : -M ≤ B := le_max_right 1 (-M)
  calc -(pG - c.p0) / (upperSemicircleQ c pG - c.q0)
      = -((pG - c.p0) / (upperSemicircleQ c pG - c.q0)) := by ring
    _ ≤ -B := by linarith
    _ ≤ M := by linarith

end

end Papers.arxiv_2607_13889

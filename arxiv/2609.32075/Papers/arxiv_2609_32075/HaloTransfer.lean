module

public import Papers.arxiv_2609_32075.AttitudeAndOrbit

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fixed-Time $L_2$-to-$L_2$ Halo-Orbit Transfer and End-to-End Benchmark Instantiation

Formalization of Subsection 4.3 of Abhijeet, Tarun Hejmadi, and Suman Chakravorty,
*An Efficient iLQR Algorithm for Optimal Control with Bounded States and Inputs: Application to
Spacecraft Maneuvers* (`arXiv:2609.32075`), together with end-to-end Box-iLQR instantiation across
all three spacecraft optimal-control problems:

1. **Earth--Moon CR3BP Dynamics and Jacobi Integral (`\label{subsec:cr3bp_halo_transfer}`,
   lines 896–960)**: Primary distances $d_1, d_2$, effective potential $\Omega(x, y, z)$, exact
   analytical partial derivatives $(\Omega_x, \Omega_y, \Omega_z)$ away from the primaries,
   controlled 6-state CR3BP equations of motion with box bounds $|u_i| \le 0.05 / \sqrt{3}$, and
   the Jacobi integral balance $\dot{C}_J = -2\dot{\mathbf{r}}\cdot\mathbf{u}$ and zero-thrust
   conservation $\dot{C}_J = 0$.
2. **Smooth 3D Minimum-$\Delta v$ Running Cost (`\eqref{eq:cr3bp_smooth_fuel_cost}`,
   lines 962–988)**: $\ell(\mathbf{u}) = 100(\sqrt{u_x^2 + u_y^2 + u_z^2 + \alpha^2} - \alpha)$
   ($\alpha = 10^{-6}$), exact Fréchet derivative, exact second-order directional derivative and
   strict positive-definiteness of its Hessian everywhere on $\mathbb{R}^3$ via Lagrange's
   cross-product identity, uniform $100\alpha$-approximation to $100\|\mathbf{u}\|_2$, continuous
   Bolza objective with $Q_f = 50 \times 10^4 \mathrm{diag}(10^4, 10^4, 10^4, 1, 1, 1)$,
   dimensional terminal residuals (`(30)`, `(31)`), and noisy-control projected feedback `(33)`.
3. **End-to-End Benchmark Instantiation**: Strict interior feasibility of the control boxes and
   strict positive-definiteness of the barrier-augmented control Hessians across the spacecraft
   attitude, planar orbit-transfer, and CR3BP Halo-transfer benchmarks.

## Main declarations

- `Papers.arxiv_2609_32075.cr3bpDist1`, `Papers.arxiv_2609_32075.cr3bpDist2`,
  `Papers.arxiv_2609_32075.cr3bpPotential`,
  `Papers.arxiv_2609_32075.hasDerivAt_cr3bpPotential_x`,
  `Papers.arxiv_2609_32075.hasDerivAt_cr3bpPotential_y`,
  `Papers.arxiv_2609_32075.hasDerivAt_cr3bpPotential_z`,
  `Papers.arxiv_2609_32075.cr3bpDynamics`,
  `Papers.arxiv_2609_32075.cr3bpJacobiIntegral`,
  `Papers.arxiv_2609_32075.hasDerivAt_cr3bpJacobiIntegral`,
  `Papers.arxiv_2609_32075.cr3bpJacobiIntegral_const_of_zero_control`: CR3BP potential,
  dynamics, and Jacobi integral conservation.
- `Papers.arxiv_2609_32075.cr3bpSmoothFuelCost`,
  `Papers.arxiv_2609_32075.hasFDerivAt_cr3bpSmoothFuelCost`,
  `Papers.arxiv_2609_32075.hasDerivAt_cr3bpSmoothFuelCost_second_directional`,
  `Papers.arxiv_2609_32075.cr3bpSmoothFuelCost_second_directional_pos`,
  `Papers.arxiv_2609_32075.abs_sub_cr3bpSmoothFuelCost_bounds`,
  `Papers.arxiv_2609_32075.cr3bpContinuousObjective`,
  `Papers.arxiv_2609_32075.cr3bpNoisyClosedLoopControl`: smooth 3D minimum-$\Delta v$ cost,
  continuous Bolza objective, and noisy projected feedback.
- `Papers.arxiv_2609_32075.attitude_control_strict_feasible`,
  `Papers.arxiv_2609_32075.orbit_control_strict_feasible`,
  `Papers.arxiv_2609_32075.cr3bp_control_strict_feasible`,
  `Papers.arxiv_2609_32075.all_benchmarks_barrier_hess_posDef`: joint non-vacuity and
  positive-definiteness across all three spacecraft benchmarks.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.32075`):
- Subsection 4.3 (`\label{subsec:cr3bp_halo_transfer}`, lines 896–1143):
  `cr3bpFinalTime`, `cr3bpControlBound`, `cr3bpControlMin`, `cr3bpControlMax`, `cr3bpFuelAlpha`,
  `cr3bpTerminalWeightDiag`, `cr3bpTerminalWeightMatrix`, `posDef_cr3bpTerminalWeightMatrix`,
  `cr3bpDist1`, `cr3bpDist2`, `cr3bpPotential`, `cr3bpPotentialDx`, `cr3bpPotentialDy`,
  `cr3bpPotentialDz`, `hasDerivAt_cr3bpPotential_x`, `hasDerivAt_cr3bpPotential_y`,
  `hasDerivAt_cr3bpPotential_z`, `cr3bpDynamics`, `cr3bpJacobiIntegral`,
  `hasDerivAt_cr3bpJacobiIntegral`, `cr3bpJacobiIntegral_const_of_zero_control`,
  `cr3bpSmoothFuelCost`, `cr3bpSmoothFuelCost_zero`, `cr3bpSmoothFuelCost_nonneg`,
  `hasFDerivAt_cr3bpSmoothFuelCost`, `hasDerivAt_cr3bpSmoothFuelCost_second_directional`,
  `cr3bpSmoothFuelCost_second_directional_pos`, `abs_sub_cr3bpSmoothFuelCost_bounds`,
  `cr3bpContinuousObjective`, `cr3bpResidual120`, `cr3bpResidualFinal`,
  `cr3bpNoisyClosedLoopControl`, `cr3bpNoisyClosedLoopControl_mem_boxSet`.
- Cross-benchmark Box-iLQR instantiation: `attitude_control_strict_feasible`,
  `orbit_control_strict_feasible`, `cr3bp_control_strict_feasible`,
  `all_benchmarks_barrier_hess_posDef`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2609_32075

/-! ### 1. Subsection 4.3: Earth--Moon CR3BP Potential, Dynamics, and Jacobi Integral -/

section CR3BPHaloTransfer

/-- Fixed transfer duration $t_f = 13.0789122308~\mathrm{TU}$ (line 901). -/
def cr3bpFinalTime : ℝ := 13.0789122308

/-- Componentwise control bound $0.05 / \sqrt{3}~\mathrm{LU}/\mathrm{TU}^2$
(`\eqref{eq:cr3bp_control_bounds}`, line 951). -/
def cr3bpControlBound : ℝ := 0.05 / Real.sqrt 3

/-- Lower CR3BP control bound $-0.05 / \sqrt{3}$ (`\eqref{eq:cr3bp_control_bounds}`). -/
def cr3bpControlMin : Fin 3 → ℝ := fun _ ↦ -cr3bpControlBound

/-- Upper CR3BP control bound $+0.05 / \sqrt{3}$ (`\eqref{eq:cr3bp_control_bounds}`). -/
def cr3bpControlMax : Fin 3 → ℝ := fun _ ↦ cr3bpControlBound

/-- Smoothing parameter $\alpha = 10^{-6}$ in `\eqref{eq:cr3bp_smooth_fuel_cost}` (line 969). -/
def cr3bpFuelAlpha : ℝ := 1 / 1000000

/-- Diagonal entries of terminal weight matrix
$Q_f = 50 \times 10^4 \mathrm{diag}(10^4, 10^4, 10^4, 1, 1, 1)$ (line 984). -/
def cr3bpTerminalWeightDiag : Fin 6 → ℝ
  | 0 => 50 * 10 ^ 4 * 10 ^ 4
  | 1 => 50 * 10 ^ 4 * 10 ^ 4
  | 2 => 50 * 10 ^ 4 * 10 ^ 4
  | 3 => 50 * 10 ^ 4
  | 4 => 50 * 10 ^ 4
  | 5 => 50 * 10 ^ 4

/-- Terminal quadratic penalty matrix $Q_f$ (line 984). -/
def cr3bpTerminalWeightMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal cr3bpTerminalWeightDiag

/-- Positive definiteness of $Q_f$. -/
theorem posDef_cr3bpTerminalWeightMatrix : cr3bpTerminalWeightMatrix.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num [cr3bpTerminalWeightDiag]

/-- Distance $d_1 = \sqrt{(x + \mu)^2 + y^2 + z^2}$ to the primary body at $(-\mu, 0, 0)$
(line 944). -/
def cr3bpDist1 (μ x y z : ℝ) : ℝ :=
  Real.sqrt ((x + μ) ^ 2 + y ^ 2 + z ^ 2)

/-- Distance $d_2 = \sqrt{(x - 1 + \mu)^2 + y^2 + z^2}$ to the secondary body at $(1 - \mu, 0, 0)$
(line 946). -/
def cr3bpDist2 (μ x y z : ℝ) : ℝ :=
  Real.sqrt ((x - 1 + μ) ^ 2 + y ^ 2 + z ^ 2)

/-- CR3BP effective potential
$\Omega(x, y, z) = \frac{1 - \mu}{d_1} + \frac{\mu}{d_2} + \frac{1}{2}(x^2 + y^2)$ (line 934). -/
def cr3bpPotential (μ x y z : ℝ) : ℝ :=
  (1 - μ) / cr3bpDist1 μ x y z + μ / cr3bpDist2 μ x y z + (1 / 2 : ℝ) * (x ^ 2 + y ^ 2)

/-- Analytical partial derivative $\frac{\partial \Omega}{\partial x}$ (line 923). -/
def cr3bpPotentialDx (μ x y z : ℝ) : ℝ :=
  x - (1 - μ) * (x + μ) / cr3bpDist1 μ x y z ^ 3 - μ * (x - 1 + μ) / cr3bpDist2 μ x y z ^ 3

/-- Analytical partial derivative $\frac{\partial \Omega}{\partial y}$ (line 926). -/
def cr3bpPotentialDy (μ x y z : ℝ) : ℝ :=
  y - (1 - μ) * y / cr3bpDist1 μ x y z ^ 3 - μ * y / cr3bpDist2 μ x y z ^ 3

/-- Analytical partial derivative $\frac{\partial \Omega}{\partial z}$ (line 929). -/
def cr3bpPotentialDz (μ x y z : ℝ) : ℝ :=
  -(1 - μ) * z / cr3bpDist1 μ x y z ^ 3 - μ * z / cr3bpDist2 μ x y z ^ 3

private lemma hasDerivAt_inv_sqrt_quad {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) (hf_pos : 0 < f t) :
    HasDerivAt (fun s ↦ (Real.sqrt (f s))⁻¹) (-f' / (2 * Real.sqrt (f t) ^ 3)) t := by
  have hsq_ne : Real.sqrt (f t) ≠ 0 := Real.sqrt_ne_zero'.mpr hf_pos
  have hsqrt := HasDerivAt.sqrt hf hf_pos.ne'
  convert hsqrt.inv hsq_ne using 1
  have hsq : Real.sqrt (f t) ^ 2 = f t := Real.sq_sqrt hf_pos.le
  field_simp [hsq_ne]

private lemma quad1_pos_of_dist1_pos {μ x y z : ℝ} (hd1 : 0 < cr3bpDist1 μ x y z) :
    0 < (x + μ) ^ 2 + y ^ 2 + z ^ 2 := by
  by_contra h; push Not at h
  have : cr3bpDist1 μ x y z = 0 := Real.sqrt_eq_zero_of_nonpos h
  linarith

private lemma quad2_pos_of_dist2_pos {μ x y z : ℝ} (hd2 : 0 < cr3bpDist2 μ x y z) :
    0 < (x - 1 + μ) ^ 2 + y ^ 2 + z ^ 2 := by
  by_contra h; push Not at h
  have : cr3bpDist2 μ x y z = 0 := Real.sqrt_eq_zero_of_nonpos h
  linarith

/-- Exact partial derivative $\frac{\partial \Omega}{\partial x}$ away from both primaries
($d_1 > 0$, $d_2 > 0$). -/
theorem hasDerivAt_cr3bpPotential_x {μ x y z : ℝ}
    (hd1 : 0 < cr3bpDist1 μ x y z) (hd2 : 0 < cr3bpDist2 μ x y z) :
    HasDerivAt (fun s ↦ cr3bpPotential μ s y z) (cr3bpPotentialDx μ x y z) x := by
  have hq1 := quad1_pos_of_dist1_pos hd1
  have hq2 := quad2_pos_of_dist2_pos hd2
  have hd1_f : HasDerivAt (fun s ↦ (s + μ) ^ 2 + y ^ 2 + z ^ 2) (2 * (x + μ)) x := by
    have h1 : HasDerivAt (fun s ↦ s + μ) 1 x := (hasDerivAt_id x).add_const μ
    simpa using ((h1.fun_pow 2).add_const (y ^ 2)).add_const (z ^ 2)
  have hd2_f : HasDerivAt (fun s ↦ (s - 1 + μ) ^ 2 + y ^ 2 + z ^ 2) (2 * (x - 1 + μ)) x := by
    have h1 : HasDerivAt (fun s ↦ s - 1 + μ) 1 x := ((hasDerivAt_id x).sub_const 1).add_const μ
    simpa using ((h1.fun_pow 2).add_const (y ^ 2)).add_const (z ^ 2)
  have ht1 := (hasDerivAt_inv_sqrt_quad hd1_f hq1).const_mul (1 - μ)
  have ht2 := (hasDerivAt_inv_sqrt_quad hd2_f hq2).const_mul μ
  have ht3 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (s ^ 2 + y ^ 2)) x x := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).fun_pow 2).add_const (y ^ 2)
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ring
  convert (ht1.fun_add ht2).fun_add ht3 using 1
  · ext s
    simp [cr3bpPotential, cr3bpDist1, cr3bpDist2, div_eq_mul_inv]
  · simp only [cr3bpPotentialDx, cr3bpDist1, cr3bpDist2]
    ring

/-- Exact partial derivative $\frac{\partial \Omega}{\partial y}$ away from both primaries
($d_1 > 0$, $d_2 > 0$). -/
theorem hasDerivAt_cr3bpPotential_y {μ x y z : ℝ}
    (hd1 : 0 < cr3bpDist1 μ x y z) (hd2 : 0 < cr3bpDist2 μ x y z) :
    HasDerivAt (fun s ↦ cr3bpPotential μ x s z) (cr3bpPotentialDy μ x y z) y := by
  have hq1 := quad1_pos_of_dist1_pos hd1
  have hq2 := quad2_pos_of_dist2_pos hd2
  have hd1_f : HasDerivAt (fun s ↦ (x + μ) ^ 2 + s ^ 2 + z ^ 2) (2 * y) y := by
    simpa using (((hasDerivAt_id y).fun_pow 2).const_add ((x + μ) ^ 2)).add_const (z ^ 2)
  have hd2_f : HasDerivAt (fun s ↦ (x - 1 + μ) ^ 2 + s ^ 2 + z ^ 2) (2 * y) y := by
    simpa using (((hasDerivAt_id y).fun_pow 2).const_add ((x - 1 + μ) ^ 2)).add_const (z ^ 2)
  have ht1 := (hasDerivAt_inv_sqrt_quad hd1_f hq1).const_mul (1 - μ)
  have ht2 := (hasDerivAt_inv_sqrt_quad hd2_f hq2).const_mul μ
  have ht3 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (x ^ 2 + s ^ 2)) y y := by
    have hsq : HasDerivAt (fun s : ℝ ↦ x ^ 2 + s ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id y).fun_pow 2).const_add (x ^ 2)
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ring
  convert (ht1.fun_add ht2).fun_add ht3 using 1
  · ext s
    simp [cr3bpPotential, cr3bpDist1, cr3bpDist2, div_eq_mul_inv]
  · simp only [cr3bpPotentialDy, cr3bpDist1, cr3bpDist2]
    ring

/-- Exact partial derivative $\frac{\partial \Omega}{\partial z}$ away from both primaries
($d_1 > 0$, $d_2 > 0$). -/
theorem hasDerivAt_cr3bpPotential_z {μ x y z : ℝ}
    (hd1 : 0 < cr3bpDist1 μ x y z) (hd2 : 0 < cr3bpDist2 μ x y z) :
    HasDerivAt (fun s ↦ cr3bpPotential μ x y s) (cr3bpPotentialDz μ x y z) z := by
  have hq1 := quad1_pos_of_dist1_pos hd1
  have hq2 := quad2_pos_of_dist2_pos hd2
  have hd1_f : HasDerivAt (fun s ↦ (x + μ) ^ 2 + y ^ 2 + s ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id z).fun_pow 2).const_add ((x + μ) ^ 2 + y ^ 2)
  have hd2_f : HasDerivAt (fun s ↦ (x - 1 + μ) ^ 2 + y ^ 2 + s ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id z).fun_pow 2).const_add ((x - 1 + μ) ^ 2 + y ^ 2)
  have ht1 := (hasDerivAt_inv_sqrt_quad hd1_f hq1).const_mul (1 - μ)
  have ht2 := (hasDerivAt_inv_sqrt_quad hd2_f hq2).const_mul μ
  convert (ht1.fun_add ht2).add_const ((1 / 2 : ℝ) * (x ^ 2 + y ^ 2)) using 1
  · ext s
    simp [cr3bpPotential, cr3bpDist1, cr3bpDist2, div_eq_mul_inv]
  · simp only [cr3bpPotentialDz, cr3bpDist1, cr3bpDist2]
    ring

/-- Controlled 6-state Earth--Moon CR3BP dynamics
$\ddot{x} - 2\dot{y} = \Omega_x + u_x$, $\ddot{y} + 2\dot{x} = \Omega_y + u_y$,
$\ddot{z} = \Omega_z + u_z$ (lines 920–930). -/
def cr3bpDynamics (μ : ℝ) (x : Fin 6 → ℝ) (u : Fin 3 → ℝ) : Fin 6 → ℝ
  | 0 => x 3
  | 1 => x 4
  | 2 => x 5
  | 3 => 2 * x 4 + cr3bpPotentialDx μ (x 0) (x 1) (x 2) + u 0
  | 4 => -2 * x 3 + cr3bpPotentialDy μ (x 0) (x 1) (x 2) + u 1
  | 5 => cr3bpPotentialDz μ (x 0) (x 1) (x 2) + u 2

/-- Jacobi integral $C_J(\mathbf{x}) = 2\Omega(x, y, z) - (\dot{x}^2 + \dot{y}^2 + \dot{z}^2)$.
-/
def cr3bpJacobiIntegral (μ : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  2 * cr3bpPotential μ (x 0) (x 1) (x 2) - (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)

/-- **Jacobi integral work-energy balance.** Along any differentiable trajectory satisfying the
controlled CR3BP equations away from both primaries ($d_1 > 0$, $d_2 > 0$),
$$\frac{d}{dt} C_J(\mathbf{x}(t)) = -2 \left(\dot{x}(t) u_x(t) + \dot{y}(t) u_y(t) +
\dot{z}(t) u_z(t)\right).$$ -/
theorem hasDerivAt_cr3bpJacobiIntegral {μ : ℝ} {x : ℝ → Fin 6 → ℝ} {u : ℝ → Fin 3 → ℝ}
    {t : ℝ} (hd1 : 0 < cr3bpDist1 μ (x t 0) (x t 1) (x t 2))
    (hd2 : 0 < cr3bpDist2 μ (x t 0) (x t 1) (x t 2))
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (cr3bpDynamics μ (x t) (u t) i) t) :
    HasDerivAt (fun s ↦ cr3bpJacobiIntegral μ (x s))
      (-2 * (x t 3 * u t 0 + x t 4 * u t 1 + x t 5 * u t 2)) t := by
  have hq1 := quad1_pos_of_dist1_pos hd1
  have hq2 := quad2_pos_of_dist2_pos hd2
  have hx0 : HasDerivAt (fun s ↦ x s 0) (x t 3) t := hx 0
  have hx1 : HasDerivAt (fun s ↦ x s 1) (x t 4) t := hx 1
  have hx2 : HasDerivAt (fun s ↦ x s 2) (x t 5) t := hx 2
  have hd1_s : HasDerivAt (fun s ↦ (x s 0 + μ) ^ 2 + x s 1 ^ 2 + x s 2 ^ 2)
      (2 * (x t 0 + μ) * x t 3 + 2 * x t 1 * x t 4 + 2 * x t 2 * x t 5) t := by
    have a := ((hx0.add_const μ).fun_pow 2)
    have b := (hx1.fun_pow 2)
    have c := (hx2.fun_pow 2)
    simpa using (a.fun_add b).fun_add c
  have hd2_s : HasDerivAt (fun s ↦ (x s 0 - 1 + μ) ^ 2 + x s 1 ^ 2 + x s 2 ^ 2)
      (2 * (x t 0 - 1 + μ) * x t 3 + 2 * x t 1 * x t 4 + 2 * x t 2 * x t 5) t := by
    have a := (((hx0.sub_const 1).add_const μ).fun_pow 2)
    have b := (hx1.fun_pow 2)
    have c := (hx2.fun_pow 2)
    simpa using (a.fun_add b).fun_add c
  have hp1 := (hasDerivAt_inv_sqrt_quad hd1_s hq1).const_mul (1 - μ)
  have hp2 := (hasDerivAt_inv_sqrt_quad hd2_s hq2).const_mul μ
  have hp3 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (x s 0 ^ 2 + x s 1 ^ 2))
      ((1 / 2 : ℝ) * (2 * x t 0 * x t 3 + 2 * x t 1 * x t 4)) t := by
    simpa using ((hx0.fun_pow 2).fun_add (hx1.fun_pow 2)).const_mul (1 / 2 : ℝ)
  have hkin : HasDerivAt (fun s ↦ x s 3 ^ 2 + x s 4 ^ 2 + x s 5 ^ 2)
      (2 * x t 3 * cr3bpDynamics μ (x t) (u t) 3 +
        2 * x t 4 * cr3bpDynamics μ (x t) (u t) 4 +
        2 * x t 5 * cr3bpDynamics μ (x t) (u t) 5) t := by
    simpa using (((hx 3).fun_pow 2).fun_add ((hx 4).fun_pow 2)).fun_add ((hx 5).fun_pow 2)
  have hpot := ((hp1.fun_add hp2).fun_add hp3).const_mul 2
  convert hpot.fun_sub hkin using 1
  · ext s
    simp [cr3bpJacobiIntegral, cr3bpPotential, cr3bpDist1, cr3bpDist2, div_eq_mul_inv]
  · simp only [cr3bpDynamics, cr3bpPotentialDx, cr3bpPotentialDy, cr3bpPotentialDz,
      cr3bpDist1, cr3bpDist2]
    ring

/-- **Zero-thrust Jacobi integral conservation.** When $\mathbf{u}(t) = \mathbf{0}$, the Jacobi
integral $C_J(\mathbf{x}(t))$ has zero time derivative along CR3BP trajectories. -/
theorem cr3bpJacobiIntegral_const_of_zero_control {μ : ℝ} {x : ℝ → Fin 6 → ℝ}
    {t : ℝ} (hd1 : 0 < cr3bpDist1 μ (x t 0) (x t 1) (x t 2))
    (hd2 : 0 < cr3bpDist2 μ (x t 0) (x t 1) (x t 2))
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (cr3bpDynamics μ (x t) 0 i) t) :
    HasDerivAt (fun s ↦ cr3bpJacobiIntegral μ (x s)) 0 t := by
  have h := hasDerivAt_cr3bpJacobiIntegral (u := fun _ ↦ 0) hd1 hd2 hx
  simpa using h

/-! ### 2. Smooth 3D Minimum-$\Delta v$ Cost, Bolza Objective, and Noisy Feedback -/

/-- Smooth 3D minimum-$\Delta v$ running cost
$\ell(\mathbf{u}) = 100\left(\sqrt{u_x^2 + u_y^2 + u_z^2 + \alpha^2} - \alpha\right)$
(`\eqref{eq:cr3bp_smooth_fuel_cost}`, line 963). -/
def cr3bpSmoothFuelCost (α : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  100 * (Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) - α)

@[simp, grind =]
theorem cr3bpSmoothFuelCost_zero (α : ℝ) (hα : 0 ≤ α) :
    cr3bpSmoothFuelCost α 0 = 0 := by
  unfold cr3bpSmoothFuelCost
  simp [Real.sqrt_sq hα]

theorem cr3bpSmoothFuelCost_nonneg (α : ℝ) (hα : 0 ≤ α) (u : Fin 3 → ℝ) :
    0 ≤ cr3bpSmoothFuelCost α u := by
  unfold cr3bpSmoothFuelCost
  have h1 : α ≤ Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) := by
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα).symm
      _ ≤ Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  linarith

/-- Exact Fréchet derivative of `cr3bpSmoothFuelCost α` at any $\mathbf{u} \in \mathbb{R}^3$
for $\alpha > 0$ (line 972). -/
theorem hasFDerivAt_cr3bpSmoothFuelCost {α : ℝ} (hα : 0 < α) (u : Fin 3 → ℝ) :
    HasFDerivAt (cr3bpSmoothFuelCost α)
      ((100 / Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2)) •
        (u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
         u 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
         u 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2))
      u := by
  let p (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2 := by positivity
  have hsq_ne : Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hpos
  have h0 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 0 ^ 2) ((2 * u 0) • p 0) u := by
    convert (p 0).hasFDerivAt.pow 2 using 1
    · ext w; simp [p]
    · simp [p]
  have h1 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 1 ^ 2) ((2 * u 1) • p 1) u := by
    convert (p 1).hasFDerivAt.pow 2 using 1
    · ext w; simp [p]
    · simp [p]
  have h2 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 2 ^ 2) ((2 * u 2) • p 2) u := by
    convert (p 2).hasFDerivAt.pow 2 using 1
    · ext w; simp [p]
    · simp [p]
  have hquad : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + α ^ 2)
      ((2 * u 0) • p 0 + (2 * u 1) • p 1 + (2 * u 2) • p 2) u := by
    convert ((h0.add h1).add h2).add_const (α ^ 2) using 1
  have hsqrt := ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt u hquad).sub_const α
  have hmul := hsqrt.const_smul (100 : ℝ)
  convert hmul using 1
  · ext w; simp [cr3bpSmoothFuelCost, smul_eq_mul]
  · ext h
    simp only [p, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp [hsq_ne]

/-- Exact second-order directional derivative of `cr3bpSmoothFuelCost α` along
$\mathbf{h} \in \mathbb{R}^3$ for $\alpha > 0$:
$$\frac{d^2}{dt^2}\Big|_{t=0} \ell(\mathbf{u} + t\mathbf{h}) =
\frac{100\left((\|\mathbf{u}\|_2^2 + \alpha^2)\|\mathbf{h}\|_2^2 -
(\mathbf{u}\cdot\mathbf{h})^2\right)}{\left(\|\mathbf{u}\|_2^2 + \alpha^2\right)^{3/2}}.$$ -/
theorem hasDerivAt_cr3bpSmoothFuelCost_second_directional {α : ℝ} (hα : 0 < α)
    (u h : Fin 3 → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        100 * ((u + t • h) ⬝ᵥ h) /
          Real.sqrt ((u + t • h) 0 ^ 2 + (u + t • h) 1 ^ 2 + (u + t • h) 2 ^ 2 + α ^ 2))
      (100 * ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) -
          (u ⬝ᵥ h) ^ 2) /
        Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) ^ 3)
      0 := by
  have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2 := by positivity
  have hsq_ne : Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hpos
  have hnum : HasDerivAt (fun t : ℝ ↦ 100 * (u ⬝ᵥ h + t * (h ⬝ᵥ h)))
      (100 * (h ⬝ᵥ h)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h ⬝ᵥ h)).const_add (u ⬝ᵥ h)).const_mul 100
  have hquad : HasDerivAt
      (fun t : ℝ ↦
        (u 0 + t * h 0) ^ 2 + (u 1 + t * h 1) ^ 2 + (u 2 + t * h 2) ^ 2 + α ^ 2)
      (2 * (u ⬝ᵥ h)) 0 := by
    have d0 : HasDerivAt (fun t : ℝ ↦ (u 0 + t * h 0) ^ 2) (2 * u 0 * h 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h 0)).const_add (u 0)).fun_pow 2
    have d1 : HasDerivAt (fun t : ℝ ↦ (u 1 + t * h 1) ^ 2) (2 * u 1 * h 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h 1)).const_add (u 1)).fun_pow 2
    have d2 : HasDerivAt (fun t : ℝ ↦ (u 2 + t * h 2) ^ 2) (2 * u 2 * h 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h 2)).const_add (u 2)).fun_pow 2
    convert ((d0.fun_add d1).fun_add d2).add_const (α ^ 2) using 1
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have hden := HasDerivAt.sqrt hquad (by simpa using hpos.ne')
  have hdiv := hnum.fun_div hden (by simpa using hsq_ne)
  convert hdiv using 1
  · ext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_dotProduct, smul_dotProduct]
  · simp only [zero_mul, add_zero, dotProduct, Fin.sum_univ_three]
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hpos.le]
    ring

/-- **Strict positive-definiteness of the Hessian of $\ell(\mathbf{u})$ everywhere on
$\mathbb{R}^3$.** For every $\alpha > 0$, $\mathbf{u} \in \mathbb{R}^3$, and nonzero direction
$\mathbf{h} \ne \mathbf{0}$, the second directional derivative of `cr3bpSmoothFuelCost α` is
strictly positive. -/
theorem cr3bpSmoothFuelCost_second_directional_pos {α : ℝ} (hα : 0 < α)
    (u h : Fin 3 → ℝ) (hh : h ≠ 0) :
    0 < 100 * ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) -
        (u ⬝ᵥ h) ^ 2) /
      Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) ^ 3 := by
  have hh_sq : 0 < h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : h 0 = 0 := by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]
    have h1 : h 1 = 0 := by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]
    have h2 : h 2 = 0 := by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]
    apply hh; ext i; fin_cases i <;> assumption
  have hlagrange :
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) - (u ⬝ᵥ h) ^ 2 =
      α ^ 2 * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) +
        ((u 0 * h 1 - u 1 * h 0) ^ 2 + (u 1 * h 2 - u 2 * h 1) ^ 2 +
          (u 2 * h 0 - u 0 * h 2) ^ 2) := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have hnum_pos : 0 < 100 * ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) *
      (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) - (u ⬝ᵥ h) ^ 2) := by
    rw [hlagrange]
    have ha : 0 < α ^ 2 * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) := mul_pos (sq_pos_of_pos hα) hh_sq
    have hb : 0 ≤ (u 0 * h 1 - u 1 * h 0) ^ 2 + (u 1 * h 2 - u 2 * h 1) ^ 2 +
        (u 2 * h 0 - u 0 * h 2) ^ 2 := by positivity
    linarith
  have hden_pos : 0 < Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) ^ 3 :=
    pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
  exact div_pos hnum_pos hden_pos

/-- **Uniform $100\alpha$-approximation to $100\|\mathbf{u}\|_2$ (line 972).** For every
$\alpha \ge 0$ and $\mathbf{u} \in \mathbb{R}^3$,
$$0 \le 100\sqrt{u_x^2 + u_y^2 + u_z^2} - \ell(\mathbf{u}) \le 100\alpha.$$ -/
theorem abs_sub_cr3bpSmoothFuelCost_bounds {α : ℝ} (hα : 0 ≤ α) (u : Fin 3 → ℝ) :
    0 ≤ 100 * Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - cr3bpSmoothFuelCost α u ∧
      100 * Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - cr3bpSmoothFuelCost α u ≤ 100 * α := by
  set r := Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hbounds := abs_sub_smoothFuel1D_bounds hα r
  have habs : |r| = r := abs_of_nonneg hr
  have hsq : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
  have heq : smoothFuel1D α r = Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + α ^ 2) - α := by
    rw [smoothFuel1D_def, hsq]
  rw [habs, heq] at hbounds
  unfold cr3bpSmoothFuelCost
  exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩

/-- Continuous-time CR3BP Bolza objective
$J = \frac{1}{2}(\mathbf{x}(t_f) - \mathbf{x}_f)^\top Q_f (\mathbf{x}(t_f) - \mathbf{x}_f) +
\int_0^{t_f} \ell(\mathbf{u}(t))\,dt$ (line 974). -/
def cr3bpContinuousObjective (xFinal : Fin 6 → ℝ) (α tf : ℝ)
    (x : ℝ → Fin 6 → ℝ) (u : ℝ → Fin 3 → ℝ) : ℝ :=
  continuousOCPObjective
    (fun xT ↦ (1 / 2 : ℝ) * ((xT - xFinal) ⬝ᵥ (cr3bpTerminalWeightMatrix *ᵥ (xT - xFinal))))
    (fun _ uk ↦ cr3bpSmoothFuelCost α uk) x u tf

/-- Dimensional terminal residual $\mathbf{e}_{f,120}$ at iteration 120 ($\sigma = 0.0401$)
(`(30)`, line 1078). -/
def cr3bpResidual120 : Fin 6 → ℝ
  | 0 => 13.3345
  | 1 => 4.5538
  | 2 => 2.6976
  | 3 => -0.1365
  | 4 => 0.2022
  | 5 => -0.0222

/-- Dimensional terminal residual $\mathbf{e}_{f,\mathrm{final}}$ at iteration 172
($\sigma = 4.945 \times 10^{-6}$) (`(31)`, line 1097). -/
def cr3bpResidualFinal : Fin 6 → ℝ
  | 0 => 12.7258
  | 1 => 4.4417
  | 2 => 2.4579
  | 3 => -0.1353
  | 4 => 0.1866
  | 5 => -0.0213

/-- Noisy-control projected feedback controller
$\mathbf{u}_k^{\mathrm{cl}} = \Pi_{\mathcal{U}}[\tilde{\mathbf{u}}_k +
\mathbf{K}_k(\mathbf{x}_k^{\mathrm{noisy}} - \bar{\mathbf{x}}_k)]$ (`(33)`, line 1134). -/
def cr3bpNoisyClosedLoopControl (uTilde : Fin 3 → ℝ) (xNom xNoisy : Fin 6 → ℝ)
    (K : Matrix (Fin 3) (Fin 6) ℝ) : Fin 3 → ℝ :=
  closedLoopFeedbackControl cr3bpControlMin cr3bpControlMax uTilde xNom K xNoisy

/-- Unconditional admissibility of `cr3bpNoisyClosedLoopControl` in
$[-0.05/\sqrt{3}, +0.05/\sqrt{3}]^3$. -/
theorem cr3bpNoisyClosedLoopControl_mem_boxSet (uTilde : Fin 3 → ℝ) (xNom xNoisy : Fin 6 → ℝ)
    (K : Matrix (Fin 3) (Fin 6) ℝ) :
    cr3bpNoisyClosedLoopControl uTilde xNom xNoisy K ∈
      boxSet cr3bpControlMin cr3bpControlMax := by
  refine closedLoopFeedbackControl_mem_boxSet (fun j ↦ ?_) uTilde xNom K xNoisy
  have hpos : 0 < cr3bpControlBound := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  simp only [cr3bpControlMin, cr3bpControlMax]
  linarith

end CR3BPHaloTransfer

/-! ### 3. End-to-End Instantiation and Joint Non-Vacuity Across All Three Benchmarks -/

section BenchmarkInstantiation

/-- **Strict interior feasibility of the attitude control box** $[-10^{-3}, 10^{-3}]^3$
witnessed by $\mathbf{u} = \mathbf{0}$. -/
theorem attitude_control_strict_feasible :
    (0 : Fin 3 → ℝ) ∈ strictBoxSet attitudeTorqueMin attitudeTorqueMax := by
  intro j
  simp only [Pi.zero_apply, attitudeTorqueMin_apply, attitudeTorqueMax_apply]
  constructor <;> norm_num

/-- **Strict interior feasibility of the planar orbit-transfer control box**
$[0, 1] \times [-\pi/3, \pi/3]$ witnessed by $(s, \gamma) = (1/2, 0)$. -/
theorem orbit_control_strict_feasible :
    (fun j : Fin 2 ↦ match j with | 0 => (1 / 2 : ℝ) | 1 => 0) ∈
      strictBoxSet orbitControlMin orbitControlMax := by
  intro j
  fin_cases j
  · simp only [orbitControlMin_apply, orbitControlMax_apply]
    constructor <;> norm_num
  · simp only [orbitControlMin_apply, orbitControlMax_apply]
    constructor <;> linarith [Real.pi_pos]

/-- **Strict interior feasibility of the CR3BP Halo-transfer control box**
$[-0.05/\sqrt{3}, 0.05/\sqrt{3}]^3$ witnessed by $\mathbf{u} = \mathbf{0}$. -/
theorem cr3bp_control_strict_feasible :
    (0 : Fin 3 → ℝ) ∈ strictBoxSet cr3bpControlMin cr3bpControlMax := by
  have hpos : 0 < cr3bpControlBound := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  intro j
  simp only [Pi.zero_apply, cr3bpControlMin, cr3bpControlMax]
  exact ⟨neg_lt_zero.mpr hpos, hpos⟩

/-- **End-to-end Box-iLQR Hessian positive-definiteness across all three benchmarks.**
For any positive barrier parameters $\boldsymbol{\sigma} > 0$, the full-index barrier control
Hessian $\boldsymbol{\omega}_{\mathbf{uu}}$ is strictly positive definite on the non-empty
strict control box interior of each spacecraft optimal-control problem, ensuring strict
descent of Box-iLQR (`expectedCostReduction_neg`). -/
theorem all_benchmarks_barrier_hess_posDef :
    (∃ u ∈ strictBoxSet attitudeTorqueMin attitudeTorqueMax,
      ∀ σ : Fin 3 → ℝ, (∀ j, 0 < σ j) →
        (runningBarrierHessUU Finset.univ attitudeTorqueMin attitudeTorqueMax σ u).PosDef) ∧
    (∃ u ∈ strictBoxSet orbitControlMin orbitControlMax,
      ∀ σ : Fin 2 → ℝ, (∀ j, 0 < σ j) →
        (runningBarrierHessUU Finset.univ orbitControlMin orbitControlMax σ u).PosDef) ∧
    (∃ u ∈ strictBoxSet cr3bpControlMin cr3bpControlMax,
      ∀ σ : Fin 3 → ℝ, (∀ j, 0 < σ j) →
        (runningBarrierHessUU Finset.univ cr3bpControlMin cr3bpControlMax σ u).PosDef) :=
  ⟨⟨0, attitude_control_strict_feasible,
      fun _ hσ ↦ posDef_runningBarrierHessUU_of_univ hσ attitude_control_strict_feasible⟩,
   ⟨fun j ↦ match j with | 0 => 1 / 2 | 1 => 0, orbit_control_strict_feasible,
      fun _ hσ ↦ posDef_runningBarrierHessUU_of_univ hσ orbit_control_strict_feasible⟩,
   ⟨0, cr3bp_control_strict_feasible,
      fun _ hσ ↦ posDef_runningBarrierHessUU_of_univ hσ cr3bp_control_strict_feasible⟩⟩

end BenchmarkInstantiation

end Papers.arxiv_2609_32075

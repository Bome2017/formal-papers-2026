module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrian A. Yasintus, Xiaofeng Wu, "Adaptive
   Node Distribution via Probability Density Functions for Birkhoff Pseudospectral Trajectory
   Optimisation", arXiv:2610.12827, https://arxiv.org/abs/2610.12827. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2610_12827.ClosestApproach

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Receding-Horizon Terminal Model Predictive Control Baseline

This module formalizes the receding-horizon terminal Model Predictive Control (MPC) collision
avoidance baseline and its soft keep-out / terminal-alignment formulation from Yasintus and Wu
(`arXiv:2610.12827`).

## Main declarations

* `Papers.arxiv_2610_12827.clampedHorizon`, `Papers.arxiv_2610_12827.mpcStepSize`, and
  `Papers.arxiv_2610_12827.mpcGridNode`: clamped prediction horizon
  $\min(T_p, t_{\mathrm{replan}} - t)$ preventing horizon overrun past the fixed manoeuvre time,
  horizon step length $T_p / N_{\mathrm{mpc}}$, and uniform finite-horizon time grid
  $t_k = t_{\mathrm{init}} + k (T_p / N_{\mathrm{mpc}})$ for
  $k \in \{0, \ldots, N_{\mathrm{mpc}}\}$.
* `Papers.arxiv_2610_12827.mpcFuelCost`, `Papers.arxiv_2610_12827.mpcZohControl`,
  `Papers.arxiv_2610_12827.fuelCost_eq_mpcFuelCost_of_eq_on_Ioo`, and
  `Papers.arxiv_2610_12827.fuelCost_mpcZohControl`: discrete $N_{\mathrm{mpc}}$-step $L^1$ fuel
  expenditure, zero-order-hold (ZOH) continuous control reconstruction, and exact equivalence with
  the continuous-time `fuelCost` integral over $[t_{\mathrm{init}}, t_{\mathrm{init}} + T_p]$.
* `Papers.arxiv_2610_12827.softKeepOutKernel`, `Papers.arxiv_2610_12827.mpcSoftKeepOutCost`,
  `Papers.arxiv_2610_12827.hasFDerivAt_softKeepOutKernel`, and
  `Papers.arxiv_2610_12827.contDiff_one_softKeepOutKernel`: smooth quartic-radial soft keep-out
  penalty $[\max(0, \rho_{\mathrm{KO}}^2 - \|\mathbf{r} - \mathbf{r}_d\|^2)]^2$ over the
  $N_{\mathrm{mpc}} + 1$ state nodes, zero/positivity characterizations, global Fréchet derivative,
  and $C^1$ regularity on $\mathbb{R}^3$.
* `Papers.arxiv_2610_12827.mpcTerminalCost`, `Papers.arxiv_2610_12827.mpcObjective`, and
  `Papers.arxiv_2610_12827.mpcObjective_intrusion_and_terminal_bounds`: scaled terminal position
  penalty, full per-solve MPC objective functional, reduction to pure fuel cost on feasible
  keep-out/terminal trajectories, and quantitative intrusion and terminal-miss bounds in terms of
  $\alpha_{\mathrm{KO}}$ and $\alpha_k$.
* `Papers.arxiv_2610_12827.IsMpcHorizonFeasible`,
  `Papers.arxiv_2610_12827.mpcStep_integral_iff_euler`,
  `Papers.arxiv_2610_12827.mpcRollout`, `Papers.arxiv_2610_12827.mpc_state_rollout_unique`, and
  `Papers.arxiv_2610_12827.mpcFirstControl`: finite-horizon MPC constraint set, equivalence of
  the integral dynamics step with explicit ZOH/Euler rollout, rollout uniqueness, terminal velocity
  alignment consequences, receding-horizon first-control extraction, and a concrete non-degenerate
  three-dimensional LEO spacecraft witness (`leoMpcTrajectory_feasible`).

## Source correspondence

* Clamped prediction horizon, discretization $N_{\mathrm{mpc}} = T_p / T_s$, and receding-horizon
  first-control execution: `main.tex`, Section 3.3 (lines 602--605, 619).
* Per-instance receding-horizon terminal MPC optimization problem (fuel cost, soft keep-out
  penalty, scaled terminal cost, ZOH step dynamics, thrust ceiling, initial state, and terminal
  velocity alignment): `main.tex`, Section 3.3, `\label{eq:opt_mpc}` (lines 606--620).
* Horizon sweep and LEO collision-avoidance comparison parameters ($T_s = 25\,\mathrm{s}$,
  $\rho_{\mathrm{KO}} = 300\,\mathrm{km}$): `main.tex`, Section 3.3 (lines 621--660).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12827

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

/-! ### Clamped prediction horizon, step size, and finite-horizon time grid -/

/-- Clamped MPC prediction horizon $\min(T_p, t_{\mathrm{replan}} - t)$ at current time $t$,
preventing the prediction window from extending past the fixed terminal manoeuvre time
$t_{\mathrm{replan}}$. -/
noncomputable def clampedHorizon (tReplan Tp t : ℝ) : ℝ :=
  min Tp (tReplan - t)

theorem clampedHorizon_def (tReplan Tp t : ℝ) :
    clampedHorizon tReplan Tp t = min Tp (tReplan - t) := rfl

@[simp, grind =]
theorem clampedHorizon_apply (tReplan Tp t : ℝ) :
    clampedHorizon tReplan Tp t = min Tp (tReplan - t) := rfl

/-- Before the clamping threshold ($t + T_p \le t_{\mathrm{replan}}$), the prediction horizon equals
the nominal horizon $T_p$. -/
theorem clampedHorizon_eq_of_add_le {tReplan Tp t : ℝ} (h : t + Tp ≤ tReplan) :
    clampedHorizon tReplan Tp t = Tp :=
  min_eq_left (by linarith)

/-- Once the remaining manoeuvre time is at most $T_p$ ($t_{\mathrm{replan}} \le t + T_p$), the
clamped horizon equals the remaining time-to-go $t_{\mathrm{replan}} - t$. -/
theorem clampedHorizon_eq_sub_of_le_add {tReplan Tp t : ℝ} (h : tReplan ≤ t + Tp) :
    clampedHorizon tReplan Tp t = tReplan - t :=
  min_eq_right (by linarith)

/-- Adding the clamped prediction horizon to the current time $t$ never exceeds
$t_{\mathrm{replan}}$. -/
theorem add_clampedHorizon_le (tReplan Tp t : ℝ) :
    t + clampedHorizon tReplan Tp t ≤ tReplan := by
  have hle : clampedHorizon tReplan Tp t ≤ tReplan - t := min_le_right Tp (tReplan - t)
  linarith

/-- The clamped prediction horizon never exceeds the nominal horizon $T_p$. -/
theorem clampedHorizon_le (tReplan Tp t : ℝ) :
    clampedHorizon tReplan Tp t ≤ Tp :=
  min_le_left Tp (tReplan - t)

/-- For $0 \le T_p$ and $t \le t_{\mathrm{replan}}$, the clamped prediction horizon is
nonnegative. -/
theorem clampedHorizon_nonneg {tReplan Tp t : ℝ} (hTp : 0 ≤ Tp) (ht : t ≤ tReplan) :
    0 ≤ clampedHorizon tReplan Tp t :=
  le_min hTp (sub_nonneg.mpr ht)

/-- Strictly prior to $t_{\mathrm{replan}}$ with $T_p > 0$, the clamped prediction horizon is
strictly positive. -/
theorem clampedHorizon_pos {tReplan Tp t : ℝ} (hTp : 0 < Tp) (ht : t < tReplan) :
    0 < clampedHorizon tReplan Tp t :=
  lt_min hTp (sub_pos.mpr ht)

/-- At the terminal manoeuvre time $t = t_{\mathrm{replan}}$ with $0 \le T_p$, the clamped horizon
vanishes. -/
theorem clampedHorizon_at_terminal {tReplan Tp : ℝ} (hTp : 0 ≤ Tp) :
    clampedHorizon tReplan Tp tReplan = 0 := by
  rw [clampedHorizon_def, sub_self, min_eq_right hTp]

/-- The clamped prediction horizon is antitone (monotonically non-increasing) as current time $t$
advances toward $t_{\mathrm{replan}}$. -/
theorem antitone_clampedHorizon (tReplan Tp : ℝ) :
    Antitone (clampedHorizon tReplan Tp) := by
  intro t₁ t₂ ht
  exact min_le_min_left Tp (sub_le_sub_left ht tReplan)

/-- Discretization step length $\Delta t = T_p / N_{\mathrm{mpc}}$ of an MPC prediction horizon
partitioned into $N_{\mathrm{mpc}}$ control intervals. -/
noncomputable def mpcStepSize (Tp : ℝ) (Nmpc : ℕ) : ℝ :=
  Tp / (Nmpc : ℝ)

theorem mpcStepSize_def (Tp : ℝ) (Nmpc : ℕ) :
    mpcStepSize Tp Nmpc = Tp / (Nmpc : ℝ) := rfl

@[simp, grind =]
theorem mpcStepSize_apply (Tp : ℝ) (Nmpc : ℕ) :
    mpcStepSize Tp Nmpc = Tp / (Nmpc : ℝ) := rfl

/-- `mpcStepSize` is nonnegative whenever $0 \le T_p$. -/
theorem mpcStepSize_nonneg {Tp : ℝ} (hTp : 0 ≤ Tp) (Nmpc : ℕ) :
    0 ≤ mpcStepSize Tp Nmpc :=
  div_nonneg hTp (Nat.cast_nonneg Nmpc)

/-- `mpcStepSize` is strictly positive whenever $T_p > 0$ and $N_{\mathrm{mpc}} > 0$. -/
theorem mpcStepSize_pos {Tp : ℝ} {Nmpc : ℕ} (hTp : 0 < Tp) (hN : 0 < Nmpc) :
    0 < mpcStepSize Tp Nmpc :=
  div_pos hTp (Nat.cast_pos.mpr hN)

/-- Multiplying `mpcStepSize Tp Nmpc` by $N_{\mathrm{mpc}} > 0$ recovers the horizon $T_p$. -/
theorem natCast_mul_mpcStepSize (Tp : ℝ) {Nmpc : ℕ} (hN : 0 < Nmpc) :
    (Nmpc : ℝ) * mpcStepSize Tp Nmpc = Tp := by
  have hN_ne : (Nmpc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mpcStepSize_def, mul_div_cancel₀ Tp hN_ne]

/-- Under nominal horizon sizing $T_p = N_{\mathrm{mpc}} T_s$ with $N_{\mathrm{mpc}} > 0$, the MPC
discretization step equals the sampling period $T_s$. -/
theorem mpcStepSize_eq_sampling {Tp Ts : ℝ} {Nmpc : ℕ}
    (hN : 0 < Nmpc) (hTp : Tp = (Nmpc : ℝ) * Ts) :
    mpcStepSize Tp Nmpc = Ts := by
  have hN_ne : (Nmpc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mpcStepSize_def, hTp, mul_div_cancel_left₀ Ts hN_ne]

/-- When the nominal horizon $N_{\mathrm{mpc}} T_s$ is clamped near $t_{\mathrm{replan}}$, the
resulting MPC step length never exceeds the nominal sampling step $T_s$. -/
theorem mpcStepSize_clamped_le (tReplan Ts t : ℝ) {Nmpc : ℕ} (hN : 0 < Nmpc) :
    mpcStepSize (clampedHorizon tReplan ((Nmpc : ℝ) * Ts) t) Nmpc ≤ Ts := by
  have hN_pos : (0 : ℝ) < Nmpc := Nat.cast_pos.mpr hN
  rw [mpcStepSize_def, div_le_iff₀ hN_pos, mul_comm Ts (Nmpc : ℝ)]
  exact clampedHorizon_le tReplan ((Nmpc : ℝ) * Ts) t

/-- Uniform finite-horizon MPC node time
$t_k = t_{\mathrm{init}} + k\,(T_p / N_{\mathrm{mpc}})$ for $k \in \{0, \ldots, N_{\mathrm{mpc}}\}$,
indexing the $N_{\mathrm{mpc}} + 1$ state nodes across a single solve. -/
noncomputable def mpcGridNode (tInit Tp : ℝ) (Nmpc : ℕ) (k : Fin (Nmpc + 1)) : ℝ :=
  tInit + (k : ℝ) * mpcStepSize Tp Nmpc

theorem mpcGridNode_def (tInit Tp : ℝ) (Nmpc : ℕ) (k : Fin (Nmpc + 1)) :
    mpcGridNode tInit Tp Nmpc k = tInit + (k : ℝ) * mpcStepSize Tp Nmpc := rfl

@[simp]
theorem mpcGridNode_zero (tInit Tp : ℝ) (Nmpc : ℕ) :
    mpcGridNode tInit Tp Nmpc 0 = tInit := by
  simp [mpcGridNode]

/-- For $N_{\mathrm{mpc}} > 0$, the terminal grid node `Fin.last Nmpc` lies at
$t_{\mathrm{init}} + T_p$. -/
theorem mpcGridNode_last (tInit Tp : ℝ) {Nmpc : ℕ} (hN : 0 < Nmpc) :
    mpcGridNode tInit Tp Nmpc (Fin.last Nmpc) = tInit + Tp := by
  rw [mpcGridNode_def, Fin.val_last, natCast_mul_mpcStepSize Tp hN]

/-- Adjacent MPC grid nodes are separated by exactly one step `mpcStepSize Tp Nmpc`. -/
theorem mpcGridNode_succ_sub_castSucc (tInit Tp : ℝ) (Nmpc : ℕ) (k : Fin Nmpc) :
    mpcGridNode tInit Tp Nmpc k.succ - mpcGridNode tInit Tp Nmpc k.castSucc =
      mpcStepSize Tp Nmpc := by
  rw [mpcGridNode_def, mpcGridNode_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- `mpcGridNode` is monotone whenever $0 \le T_p$. -/
theorem monotone_mpcGridNode (tInit : ℝ) {Tp : ℝ} (hTp : 0 ≤ Tp) (Nmpc : ℕ) :
    Monotone (mpcGridNode tInit Tp Nmpc) := by
  intro i j hij
  rw [mpcGridNode_def, mpcGridNode_def]
  have hij_cast : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_le.mpr hij
  linarith [mul_le_mul_of_nonneg_right hij_cast (mpcStepSize_nonneg hTp Nmpc)]

/-- `mpcGridNode` is strictly monotone whenever $T_p > 0$ and $N_{\mathrm{mpc}} > 0$. -/
theorem strictMono_mpcGridNode (tInit : ℝ) {Tp : ℝ} {Nmpc : ℕ}
    (hTp : 0 < Tp) (hN : 0 < Nmpc) :
    StrictMono (mpcGridNode tInit Tp Nmpc) := by
  intro i j hij
  rw [mpcGridNode_def, mpcGridNode_def]
  have hij_cast : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
  linarith [mul_lt_mul_of_pos_right hij_cast (mpcStepSize_pos hTp hN)]

/-- Every MPC grid node lies in $[t_{\mathrm{init}}, t_{\mathrm{init}} + T_p]$ when $0 \le T_p$ and
$N_{\mathrm{mpc}} > 0$. -/
theorem mpcGridNode_mem_Icc (tInit : ℝ) {Tp : ℝ} {Nmpc : ℕ}
    (hTp : 0 ≤ Tp) (hN : 0 < Nmpc) (k : Fin (Nmpc + 1)) :
    mpcGridNode tInit Tp Nmpc k ∈ Icc tInit (tInit + Tp) := by
  refine ⟨?_, ?_⟩
  · simpa only [mpcGridNode_zero] using monotone_mpcGridNode tInit hTp Nmpc (Fin.zero_le k)
  · rw [← mpcGridNode_last tInit Tp hN]
    exact monotone_mpcGridNode tInit hTp Nmpc (Fin.le_last k)

/-! ### Discrete MPC fuel cost and continuous zero-order-hold bridge -/

/-- Discrete finite-horizon MPC fuel expenditure
$\sum_{k=0}^{N_{\mathrm{mpc}}-1} (T_p / N_{\mathrm{mpc}})\,\|\mathbf{u}_k\|$ summed over the
$N_{\mathrm{mpc}}$ control steps. -/
noncomputable def mpcFuelCost (Tp : ℝ) (Nmpc : ℕ) (u : Fin Nmpc → Vec3) : ℝ :=
  ∑ k : Fin Nmpc, (Tp / (Nmpc : ℝ)) * ‖u k‖

theorem mpcFuelCost_def (Tp : ℝ) (Nmpc : ℕ) (u : Fin Nmpc → Vec3) :
    mpcFuelCost Tp Nmpc u = ∑ k : Fin Nmpc, (Tp / (Nmpc : ℝ)) * ‖u k‖ := rfl

/-- Factoring the constant step size out of `mpcFuelCost`. -/
theorem mpcFuelCost_eq_stepSize_mul_sum (Tp : ℝ) (Nmpc : ℕ) (u : Fin Nmpc → Vec3) :
    mpcFuelCost Tp Nmpc u = mpcStepSize Tp Nmpc * ∑ k : Fin Nmpc, ‖u k‖ := by
  rw [mpcFuelCost_def, mpcStepSize_def, Finset.mul_sum]

/-- `mpcFuelCost` is nonnegative whenever $0 \le T_p$. -/
theorem mpcFuelCost_nonneg {Tp : ℝ} (hTp : 0 ≤ Tp) (Nmpc : ℕ) (u : Fin Nmpc → Vec3) :
    0 ≤ mpcFuelCost Tp Nmpc u :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg hTp (Nat.cast_nonneg Nmpc)) (norm_nonneg (u k))

@[simp, grind =]
theorem mpcFuelCost_zero (Tp : ℝ) (Nmpc : ℕ) :
    mpcFuelCost Tp Nmpc (fun _ ↦ 0) = 0 := by
  simp [mpcFuelCost]

/-- Pointwise thrust bound $\|\mathbf{u}_k\| \le u_{\max}$ across $N_{\mathrm{mpc}} > 0$ steps
bounds the horizon fuel cost by $u_{\max} T_p$. -/
theorem mpcFuelCost_le_uMax_mul {Tp uMax : ℝ} {Nmpc : ℕ} {u : Fin Nmpc → Vec3}
    (hTp : 0 ≤ Tp) (hN : 0 < Nmpc) (hu : ∀ k : Fin Nmpc, ‖u k‖ ≤ uMax) :
    mpcFuelCost Tp Nmpc u ≤ uMax * Tp := by
  have hstep : 0 ≤ Tp / (Nmpc : ℝ) := div_nonneg hTp (Nat.cast_nonneg Nmpc)
  have hN_ne : (Nmpc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    mpcFuelCost Tp Nmpc u = ∑ k : Fin Nmpc, (Tp / (Nmpc : ℝ)) * ‖u k‖ := rfl
    _ ≤ ∑ _k : Fin Nmpc, (Tp / (Nmpc : ℝ)) * uMax :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hu k) hstep
    _ = (Nmpc : ℝ) * ((Tp / (Nmpc : ℝ)) * uMax) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = uMax * Tp := by
      field_simp [hN_ne]

/-- Zero-order-hold (ZOH) continuous-time thrust profile reconstructed from a discrete control
sequence $\mathbf{u} : \mathrm{Fin}\,N_{\mathrm{mpc}} \to \mathbb{R}^3$, taking the constant value
$\mathbf{u}_k$ on each half-open step $[t_k, t_{k+1})$ and $\mathbf{0}$ outside
$[t_{\mathrm{init}}, t_{\mathrm{init}} + T_p)$. -/
noncomputable def mpcZohControl (tInit Tp : ℝ) (Nmpc : ℕ) (u : Fin Nmpc → Vec3) (t : ℝ) : Vec3 :=
  ∑ k : Fin Nmpc,
    (Ico (mpcGridNode tInit Tp Nmpc k.castSucc) (mpcGridNode tInit Tp Nmpc k.succ)).indicator
      (fun _ ↦ u k) t

theorem mpcZohControl_def (tInit Tp : ℝ) (Nmpc : ℕ) (u : Fin Nmpc → Vec3) (t : ℝ) :
    mpcZohControl tInit Tp Nmpc u t =
      ∑ k : Fin Nmpc,
        (Ico (mpcGridNode tInit Tp Nmpc k.castSucc) (mpcGridNode tInit Tp Nmpc k.succ)).indicator
          (fun _ ↦ u k) t := rfl

/-- On the $k$-th half-open horizon subinterval $[t_k, t_{k+1})$ (for $T_p > 0$ and
$N_{\mathrm{mpc}} > 0$), `mpcZohControl` equals $\mathbf{u}_k$. -/
theorem mpcZohControl_eq_of_mem_Ico {tInit Tp t : ℝ} {Nmpc : ℕ}
    (hTp : 0 < Tp) (hN : 0 < Nmpc) (u : Fin Nmpc → Vec3) (k : Fin Nmpc)
    (ht : t ∈ Ico (mpcGridNode tInit Tp Nmpc k.castSucc) (mpcGridNode tInit Tp Nmpc k.succ)) :
    mpcZohControl tInit Tp Nmpc u t = u k := by
  have hmono := strictMono_mpcGridNode tInit hTp hN
  rw [mpcZohControl_def, Finset.sum_eq_single k]
  · exact indicator_of_mem ht _
  · intro j _ hjk
    apply indicator_of_notMem
    intro htj
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hj_le_k : j.succ ≤ k.castSucc := hlt
      have hnode_le : mpcGridNode tInit Tp Nmpc j.succ ≤ mpcGridNode tInit Tp Nmpc k.castSucc :=
        hmono.monotone hj_le_k
      linarith [htj.2, ht.1]
    · have hk_le_j : k.succ ≤ j.castSucc := hgt
      have hnode_le : mpcGridNode tInit Tp Nmpc k.succ ≤ mpcGridNode tInit Tp Nmpc j.castSucc :=
        hmono.monotone hk_le_j
      linarith [ht.2, htj.1]
  · intro hk_absurd
    exact False.elim (hk_absurd (Finset.mem_univ k))

/-- Pointwise thrust bound transfers from the discrete sequence `u` to `mpcZohControl` at all times
$t \in \mathbb{R}$. -/
theorem norm_mpcZohControl_le {tInit Tp uMax : ℝ} {Nmpc : ℕ} {u : Fin Nmpc → Vec3}
    (hTp : 0 < Tp) (hN : 0 < Nmpc) (huMax : 0 ≤ uMax)
    (hu : ∀ k : Fin Nmpc, ‖u k‖ ≤ uMax) (t : ℝ) :
    ‖mpcZohControl tInit Tp Nmpc u t‖ ≤ uMax := by
  classical
  by_cases hmem :
      ∃ k : Fin Nmpc,
        t ∈ Ico (mpcGridNode tInit Tp Nmpc k.castSucc) (mpcGridNode tInit Tp Nmpc k.succ)
  · obtain ⟨k, hk⟩ := hmem
    rw [mpcZohControl_eq_of_mem_Ico hTp hN u k hk]
    exact hu k
  · push Not at hmem
    have hzero : mpcZohControl tInit Tp Nmpc u t = 0 := by
      rw [mpcZohControl_def]
      exact Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (hmem k) _
    rw [hzero, norm_zero]
    exact huMax

/-- Exact continuous-to-discrete ZOH fuel-cost bridge: if $T_p > 0$, $N_{\mathrm{mpc}} > 0$, and a
continuous-time control profile $\mathbf{u}_{\mathrm{cont}} : \mathbb{R} \to \mathbb{R}^3$ takes the
constant value $\mathbf{u}_k$ on every open horizon step $(t_k, t_{k+1})$, then its continuous
$L^1$ `fuelCost` over $[t_{\mathrm{init}}, t_{\mathrm{init}} + T_p]$ equals
`mpcFuelCost Tp Nmpc u`. -/
theorem fuelCost_eq_mpcFuelCost_of_eq_on_Ioo
    {tInit Tp : ℝ} {Nmpc : ℕ} {uCont : ℝ → Vec3} {u : Fin Nmpc → Vec3}
    (hTp : 0 < Tp) (hN : 0 < Nmpc)
    (hu : ∀ k : Fin Nmpc,
      ∀ t ∈ Ioo (mpcGridNode tInit Tp Nmpc k.castSucc) (mpcGridNode tInit Tp Nmpc k.succ),
        uCont t = u k) :
    fuelCost tInit (tInit + Tp) uCont = mpcFuelCost Tp Nmpc u := by
  set a : ℕ → ℝ := fun i ↦ tInit + (i : ℝ) * mpcStepSize Tp Nmpc
  have ha0 : a 0 = tInit := by simp [a]
  have haN : a Nmpc = tInit + Tp := by
    change tInit + (Nmpc : ℝ) * mpcStepSize Tp Nmpc = tInit + Tp
    rw [natCast_mul_mpcStepSize Tp hN]
  have ha_le : ∀ i : ℕ, a i ≤ a (i + 1) := by
    intro i
    change tInit + (i : ℝ) * mpcStepSize Tp Nmpc ≤
      tInit + ((i + 1 : ℕ) : ℝ) * mpcStepSize Tp Nmpc
    have hstep : 0 ≤ mpcStepSize Tp Nmpc := mpcStepSize_nonneg hTp.le Nmpc
    rw [Nat.cast_add, Nat.cast_one, add_one_mul]
    linarith
  have ha_sub : ∀ i : ℕ, a (i + 1) - a i = Tp / (Nmpc : ℝ) := by
    intro i
    change (tInit + ((i + 1 : ℕ) : ℝ) * mpcStepSize Tp Nmpc) -
      (tInit + (i : ℝ) * mpcStepSize Tp Nmpc) = Tp / (Nmpc : ℝ)
    rw [Nat.cast_add, Nat.cast_one, mpcStepSize_def]
    ring
  have heq_Ioo : ∀ k : Fin Nmpc,
      EqOn (fun _ : ℝ ↦ ‖u k‖) (fun t : ℝ ↦ ‖uCont t‖) (Ioo (a k) (a (k + 1))) := by
    intro k t ht
    have ht' : t ∈ Ioo (mpcGridNode tInit Tp Nmpc k.castSucc)
        (mpcGridNode tInit Tp Nmpc k.succ) := ht
    dsimp only
    rw [hu k t ht']
  have hint : ∀ i < Nmpc, IntervalIntegrable (fun t ↦ ‖uCont t‖) volume (a i) (a (i + 1)) := by
    intro i hi
    let k : Fin Nmpc := ⟨i, hi⟩
    have huIoo : EqOn (fun _ : ℝ ↦ ‖u k‖) (fun t : ℝ ↦ ‖uCont t‖) (uIoo (a i) (a (i + 1))) := by
      rw [uIoo_of_le (ha_le i)]
      exact heq_Ioo k
    exact (intervalIntegrable_const (c := ‖u k‖)).congr_uIoo huIoo
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) hint
  rw [ha0, haN, ← fuelCost_def] at hsum
  rw [← hsum, mpcFuelCost_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr :
      (∫ t in a k..a (k + 1), ‖uCont t‖) = ∫ _t in a k..a (k + 1), ‖u k‖ :=
    intervalIntegral.integral_congr_Ioo_of_le (ha_le k) fun t ht ↦ (heq_Ioo k ht).symm
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, ha_sub k]

/-- The continuous-time `fuelCost` of `mpcZohControl` over $[t_{\mathrm{init}},
t_{\mathrm{init}} + T_p]$ equals the discrete `mpcFuelCost`. -/
theorem fuelCost_mpcZohControl {tInit Tp : ℝ} {Nmpc : ℕ}
    (hTp : 0 < Tp) (hN : 0 < Nmpc) (u : Fin Nmpc → Vec3) :
    fuelCost tInit (tInit + Tp) (mpcZohControl tInit Tp Nmpc u) = mpcFuelCost Tp Nmpc u :=
  fuelCost_eq_mpcFuelCost_of_eq_on_Ioo hTp hN fun k _ ht ↦
    mpcZohControl_eq_of_mem_Ico hTp hN u k (Ioo_subset_Ico_self ht)

/-! ### Smooth soft keep-out penalty and $C^1$ Fréchet differentiability -/

/-- Smooth quartic-radial soft keep-out kernel
$[\max(0, \rho_{\mathrm{KO}}^2 - \|\mathbf{r} - \mathbf{r}_d\|^2)]^2$ penalizing spacecraft
intrusion inside radius $\rho_{\mathrm{KO}}$ around a debris position $\mathbf{r}_d$. -/
noncomputable def softKeepOutKernel (ρKO : ℝ) (r rd : Vec3) : ℝ :=
  (max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2)) ^ 2

theorem softKeepOutKernel_def (ρKO : ℝ) (r rd : Vec3) :
    softKeepOutKernel ρKO r rd = (max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2)) ^ 2 := rfl

@[grind =]
theorem softKeepOutKernel_apply (ρKO : ℝ) (r rd : Vec3) :
    softKeepOutKernel ρKO r rd = (max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2)) ^ 2 := rfl

/-- Symmetry of `softKeepOutKernel` in spacecraft and debris positions. -/
theorem softKeepOutKernel_comm (ρKO : ℝ) (r rd : Vec3) :
    softKeepOutKernel ρKO r rd = softKeepOutKernel ρKO rd r := by
  rw [softKeepOutKernel_def, softKeepOutKernel_def, norm_sub_rev]

/-- `softKeepOutKernel` is globally nonnegative. -/
theorem softKeepOutKernel_nonneg (ρKO : ℝ) (r rd : Vec3) :
    0 ≤ softKeepOutKernel ρKO r rd :=
  sq_nonneg _

/-- For $\rho_{\mathrm{KO}} \ge 0$, `softKeepOutKernel ρKO r rd` vanishes if and only if the
separation distance satisfies the keep-out clearance $\|\mathbf{r} - \mathbf{r}_d\| \ge
\rho_{\mathrm{KO}}$. -/
theorem softKeepOutKernel_eq_zero_iff {ρKO : ℝ} (hρ : 0 ≤ ρKO) (r rd : Vec3) :
    softKeepOutKernel ρKO r rd = 0 ↔ ρKO ≤ ‖r - rd‖ := by
  rw [softKeepOutKernel_def, sq_eq_zero_iff]
  have hmax : max (0 : ℝ) (ρKO ^ 2 - ‖r - rd‖ ^ 2) = 0 ↔ ρKO ^ 2 - ‖r - rd‖ ^ 2 ≤ 0 := by
    constructor
    · intro h0
      have hle := le_max_right (0 : ℝ) (ρKO ^ 2 - ‖r - rd‖ ^ 2)
      rwa [h0] at hle
    · exact max_eq_left
  rw [hmax, sub_nonpos, sq_le_sq₀ hρ (norm_nonneg (r - rd))]

/-- For $\rho_{\mathrm{KO}} \ge 0$, `softKeepOutKernel ρKO r rd` is strictly positive if and only
if the spacecraft intrudes strictly inside the keep-out sphere
($\|\mathbf{r} - \mathbf{r}_d\| < \rho_{\mathrm{KO}}$). -/
theorem softKeepOutKernel_pos_iff {ρKO : ℝ} (hρ : 0 ≤ ρKO) (r rd : Vec3) :
    0 < softKeepOutKernel ρKO r rd ↔ ‖r - rd‖ < ρKO := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hge
    exact hpos.ne' ((softKeepOutKernel_eq_zero_iff hρ r rd).mpr hge)
  · refine lt_of_le_of_ne (softKeepOutKernel_nonneg ρKO r rd) fun h0 ↦ ?_
    exact not_le_of_gt hlt ((softKeepOutKernel_eq_zero_iff hρ r rd).mp h0.symm)

/-- Horizon-summed soft keep-out penalty
$\alpha_{\mathrm{KO}} \sum_{k=0}^{N_{\mathrm{mpc}}}
[\max(0, \rho_{\mathrm{KO}}^2 - \|\mathbf{r}_k - \mathbf{r}_{d,k}\|^2)]^2$ evaluated over all
$N_{\mathrm{mpc}} + 1$ state nodes. -/
noncomputable def mpcSoftKeepOutCost (αKO ρKO : ℝ) {Nmpc : ℕ}
    (r rd : Fin (Nmpc + 1) → Vec3) : ℝ :=
  αKO * ∑ k : Fin (Nmpc + 1), softKeepOutKernel ρKO (r k) (rd k)

theorem mpcSoftKeepOutCost_def (αKO ρKO : ℝ) {Nmpc : ℕ}
    (r rd : Fin (Nmpc + 1) → Vec3) :
    mpcSoftKeepOutCost αKO ρKO r rd =
      αKO * ∑ k : Fin (Nmpc + 1), softKeepOutKernel ρKO (r k) (rd k) := rfl

/-- `mpcSoftKeepOutCost` is nonnegative whenever $\alpha_{\mathrm{KO}} \ge 0$. -/
theorem mpcSoftKeepOutCost_nonneg {αKO : ℝ} (hα : 0 ≤ αKO) (ρKO : ℝ) {Nmpc : ℕ}
    (r rd : Fin (Nmpc + 1) → Vec3) :
    0 ≤ mpcSoftKeepOutCost αKO ρKO r rd :=
  mul_nonneg hα (Finset.sum_nonneg fun k _ ↦ softKeepOutKernel_nonneg ρKO (r k) (rd k))

/-- For $\alpha_{\mathrm{KO}} > 0$ and $\rho_{\mathrm{KO}} \ge 0$, `mpcSoftKeepOutCost` vanishes if
and only if every state node satisfies $\|\mathbf{r}_k - \mathbf{r}_{d,k}\| \ge
\rho_{\mathrm{KO}}$. -/
theorem mpcSoftKeepOutCost_eq_zero_iff {αKO ρKO : ℝ} (hα : 0 < αKO) (hρ : 0 ≤ ρKO) {Nmpc : ℕ}
    (r rd : Fin (Nmpc + 1) → Vec3) :
    mpcSoftKeepOutCost αKO ρKO r rd = 0 ↔ ∀ k : Fin (Nmpc + 1), ρKO ≤ ‖r k - rd k‖ := by
  rw [mpcSoftKeepOutCost_def, mul_eq_zero, or_iff_right hα.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ softKeepOutKernel_nonneg ρKO (r k) (rd k))]
  simp only [Finset.mem_univ, forall_true_left, softKeepOutKernel_eq_zero_iff hρ]

/-- For $\alpha_{\mathrm{KO}} > 0$ and $\rho_{\mathrm{KO}} \ge 0$, `mpcSoftKeepOutCost` is strictly
positive if and only if at least one state node intrudes strictly inside the keep-out sphere. -/
theorem mpcSoftKeepOutCost_pos_iff {αKO ρKO : ℝ} (hα : 0 < αKO) (hρ : 0 ≤ ρKO) {Nmpc : ℕ}
    (r rd : Fin (Nmpc + 1) → Vec3) :
    0 < mpcSoftKeepOutCost αKO ρKO r rd ↔ ∃ k : Fin (Nmpc + 1), ‖r k - rd k‖ < ρKO := by
  refine ⟨fun hpos ↦ ?_, fun hex ↦ ?_⟩
  · by_contra! hge
    exact hpos.ne' ((mpcSoftKeepOutCost_eq_zero_iff hα hρ r rd).mpr hge)
  · refine lt_of_le_of_ne (mpcSoftKeepOutCost_nonneg hα.le ρKO r rd) fun h0 ↦ ?_
    obtain ⟨k, hk⟩ := hex
    exact not_le_of_gt hk (((mpcSoftKeepOutCost_eq_zero_iff hα hρ r rd).mp h0.symm) k)

/-- Auxiliary squared positive-part map $s \mapsto (\max(0, s))^2$ on $\mathbb{R}$. -/
private def sqPos (s : ℝ) : ℝ :=
  (max 0 s) ^ 2

/-- Global differentiability of $s \mapsto (\max(0, s))^2$ on $\mathbb{R}$ with continuous
derivative $2 \max(0, s)$, including across the hinge $s = 0$. -/
private theorem hasDerivAt_sqPos (s : ℝ) :
    HasDerivAt sqPos (2 * max 0 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have heq : sqPos =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      have hx_le : x ≤ 0 := hx.le
      simp [sqPos, max_eq_left hx_le]
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * max 0 s) s := by
      rw [max_eq_left hs.le, mul_zero]
      exact hasDerivAt_const s 0
    exact hd.congr_of_eventuallyEq heq
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hzero : sqPos 0 = 0 := by simp [sqPos]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • (sqPos (0 + t) - sqPos 0)‖ ≤ |t| := by
      intro t
      rw [zero_add, hzero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht : t = 0
      · simp [ht, sqPos]
      · have hmax_le : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
        have hsq_le : sqPos t ≤ |t| ^ 2 :=
          pow_le_pow_left₀ (le_max_left 0 t) hmax_le 2
        have hpos : 0 < |t| := abs_pos.mpr ht
        have hnonneg : 0 ≤ sqPos t := sq_nonneg (max 0 t)
        rw [abs_of_nonneg hnonneg]
        calc
          |t|⁻¹ * sqPos t ≤ |t|⁻¹ * |t| ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hpos.le)
          _ = |t| := by field_simp [hpos.ne']
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (sqPos (0 + t) - sqPos 0)) (𝓝 0) (𝓝 0) :=
      squeeze_zero_norm hbound (continuous_abs.tendsto' 0 0 abs_zero)
    exact htend.mono_left nhdsWithin_le_nhds
  · have heq : sqPos =ᶠ[𝓝 s] fun x : ℝ ↦ x ^ 2 := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      have hx_nonneg : 0 ≤ x := hx.le
      simp [sqPos, max_eq_right hx_nonneg]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * max 0 s) s := by
      rw [max_eq_right hs.le]
      simpa using hasDerivAt_pow 2 s
    exact hd.congr_of_eventuallyEq heq

/-- Global Fréchet derivative of `softKeepOutKernel ρKO · rd` at every position $\mathbf{r} \in
\mathbb{R}^3$: the derivative is the continuous linear functional
$\mathbf{h} \mapsto -4 \max(0, \rho_{\mathrm{KO}}^2 - \|\mathbf{r} - \mathbf{r}_d\|^2)\,
\langle \mathbf{r} - \mathbf{r}_d, \mathbf{h} \rangle$. -/
theorem hasFDerivAt_softKeepOutKernel (ρKO : ℝ) (rd r : Vec3) :
    HasFDerivAt (fun r' : Vec3 ↦ softKeepOutKernel ρKO r' rd)
      ((-4 * max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2)) • innerSL ℝ (r - rd)) r := by
  have hsub : HasFDerivAt (fun r' : Vec3 ↦ r' - rd) (ContinuousLinearMap.id ℝ Vec3) r :=
    (hasFDerivAt_id (𝕜 := ℝ) r).sub_const rd
  have hnorm :
      HasFDerivAt (fun r' : Vec3 ↦ ‖r' - rd‖ ^ 2) ((2 : ℝ) • innerSL ℝ (r - rd)) r := by
    have hn := hsub.norm_sq
    convert hn using 1
    ext h
    simp [two_smul]
  have hinner :
      HasFDerivAt (fun r' : Vec3 ↦ ρKO ^ 2 - ‖r' - rd‖ ^ 2)
        (-((2 : ℝ) • innerSL ℝ (r - rd))) r := by
    simpa using hnorm.const_sub (ρKO ^ 2)
  have hcomp :
      HasFDerivAt (sqPos ∘ fun r' : Vec3 ↦ ρKO ^ 2 - ‖r' - rd‖ ^ 2)
        ((2 * max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2)) • (-((2 : ℝ) • innerSL ℝ (r - rd)))) r :=
    HasDerivAt.comp_hasFDerivAt r (hasDerivAt_sqPos (ρKO ^ 2 - ‖r - rd‖ ^ 2)) hinner
  convert hcomp using 1
  · rfl
  · ext h
    change (-4 * max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2)) * ⟪r - rd, h⟫ =
      (2 * max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2)) * (-(2 * ⟪r - rd, h⟫))
    ring

/-- Evaluation of the Fréchet derivative of `softKeepOutKernel` on a perturbation vector
$\mathbf{h} \in \mathbb{R}^3$. -/
@[simp]
theorem fderiv_softKeepOutKernel_apply (ρKO : ℝ) (rd r h : Vec3) :
    fderiv ℝ (fun r' : Vec3 ↦ softKeepOutKernel ρKO r' rd) r h =
      -4 * max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2) * ⟪r - rd, h⟫ := by
  rw [(hasFDerivAt_softKeepOutKernel ρKO rd r).fderiv]
  rfl

/-- On and outside the keep-out boundary ($\|\mathbf{r} - \mathbf{r}_d\| \ge \rho_{\mathrm{KO}}$
with $\rho_{\mathrm{KO}} \ge 0$), the Fréchet derivative of `softKeepOutKernel` vanishes
identically. -/
theorem fderiv_softKeepOutKernel_eq_zero_of_keepOut {ρKO : ℝ} {r rd : Vec3}
    (hρ : 0 ≤ ρKO) (hsep : ρKO ≤ ‖r - rd‖) :
    fderiv ℝ (fun r' : Vec3 ↦ softKeepOutKernel ρKO r' rd) r = 0 := by
  ext h
  have hsq : ρKO ^ 2 - ‖r - rd‖ ^ 2 ≤ 0 :=
    sub_nonpos.mpr (pow_le_pow_left₀ hρ hsep 2)
  rw [fderiv_softKeepOutKernel_apply, max_eq_left hsq]
  simp

/-- Global $C^1$ smoothness of `softKeepOutKernel ρKO · rd` on $\mathbb{R}^3$, ensuring continuous
first derivatives across the keep-out sphere $\|\mathbf{r} - \mathbf{r}_d\| = \rho_{\mathrm{KO}}$
for interior-point NLP solvers. -/
theorem contDiff_one_softKeepOutKernel (ρKO : ℝ) (rd : Vec3) :
    ContDiff ℝ 1 (fun r : Vec3 ↦ softKeepOutKernel ρKO r rd) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun r ↦ (hasFDerivAt_softKeepOutKernel ρKO rd r).differentiableAt, ?_⟩
  have hfderiv :
      fderiv ℝ (fun r : Vec3 ↦ softKeepOutKernel ρKO r rd) =
        fun r : Vec3 ↦ (-4 * max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2)) • innerSL ℝ (r - rd) := by
    funext r
    exact (hasFDerivAt_softKeepOutKernel ρKO rd r).fderiv
  rw [hfderiv]
  have hscalar : Continuous fun r : Vec3 ↦ -4 * max 0 (ρKO ^ 2 - ‖r - rd‖ ^ 2) :=
    continuous_const.mul <|
      continuous_const.max <|
        continuous_const.sub ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2)
  have hclm : Continuous fun r : Vec3 ↦ innerSL ℝ (r - rd) :=
    (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
  exact hscalar.smul hclm

/-! ### Scaled terminal position cost and full MPC objective functional -/

/-- Scaled quadratic terminal position penalty
$\alpha_k \|\mathbf{r}_{N_{\mathrm{mpc}}+1} - \mathbf{r}_{\mathrm{target}}\|^2$ at the end of the
prediction horizon. -/
noncomputable def mpcTerminalCost (αTerm : ℝ) (rTerm rTarget : Vec3) : ℝ :=
  αTerm * ‖rTerm - rTarget‖ ^ 2

theorem mpcTerminalCost_def (αTerm : ℝ) (rTerm rTarget : Vec3) :
    mpcTerminalCost αTerm rTerm rTarget = αTerm * ‖rTerm - rTarget‖ ^ 2 := rfl

@[simp, grind =]
theorem mpcTerminalCost_self (αTerm : ℝ) (r : Vec3) :
    mpcTerminalCost αTerm r r = 0 := by
  simp [mpcTerminalCost]

/-- `mpcTerminalCost` is nonnegative whenever $\alpha_{\mathrm{term}} \ge 0$. -/
theorem mpcTerminalCost_nonneg {αTerm : ℝ} (hα : 0 ≤ αTerm) (rTerm rTarget : Vec3) :
    0 ≤ mpcTerminalCost αTerm rTerm rTarget :=
  mul_nonneg hα (sq_nonneg _)

/-- For $\alpha_{\mathrm{term}} > 0$, `mpcTerminalCost` vanishes if and only if the terminal
position matches $\mathbf{r}_{\mathrm{target}}$. -/
theorem mpcTerminalCost_eq_zero_iff {αTerm : ℝ} (hα : 0 < αTerm) (rTerm rTarget : Vec3) :
    mpcTerminalCost αTerm rTerm rTarget = 0 ↔ rTerm = rTarget := by
  rw [mpcTerminalCost_def, mul_eq_zero, or_iff_right hα.ne', sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

/-- Monotonicity of `mpcTerminalCost` in the terminal penalty weight $\alpha_k$, capturing the
progressive prioritization of target convergence as $\alpha_k$ increases near
$t_{\mathrm{replan}}$. -/
theorem mpcTerminalCost_mono_weight {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (rTerm rTarget : Vec3) :
    mpcTerminalCost α₁ rTerm rTarget ≤ mpcTerminalCost α₂ rTerm rTarget :=
  mul_le_mul_of_nonneg_right hα (sq_nonneg _)

/-- Full per-instance MPC objective functional combining the $N_{\mathrm{mpc}}$-step fuel cost, the
$(N_{\mathrm{mpc}} + 1)$-node soft keep-out penalty, and the scaled terminal position penalty at
`Fin.last Nmpc`. -/
noncomputable def mpcObjective (Tp αKO ρKO αTerm : ℝ) (Nmpc : ℕ) (rTarget : Vec3)
    (x : Fin (Nmpc + 1) → SpacecraftState) (rd : Fin (Nmpc + 1) → Vec3)
    (u : Fin Nmpc → Vec3) : ℝ :=
  mpcFuelCost Tp Nmpc u + mpcSoftKeepOutCost αKO ρKO (fun k ↦ (x k).pos) rd +
    mpcTerminalCost αTerm (x (Fin.last Nmpc)).pos rTarget

theorem mpcObjective_def (Tp αKO ρKO αTerm : ℝ) (Nmpc : ℕ) (rTarget : Vec3)
    (x : Fin (Nmpc + 1) → SpacecraftState) (rd : Fin (Nmpc + 1) → Vec3)
    (u : Fin Nmpc → Vec3) :
    mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u =
      mpcFuelCost Tp Nmpc u + mpcSoftKeepOutCost αKO ρKO (fun k ↦ (x k).pos) rd +
        mpcTerminalCost αTerm (x (Fin.last Nmpc)).pos rTarget := rfl

/-- `mpcObjective` is nonnegative whenever $0 \le T_p$, $0 \le \alpha_{\mathrm{KO}}$, and
$0 \le \alpha_{\mathrm{term}}$. -/
theorem mpcObjective_nonneg {Tp αKO αTerm : ℝ}
    (hTp : 0 ≤ Tp) (hαKO : 0 ≤ αKO) (hαTerm : 0 ≤ αTerm)
    (ρKO : ℝ) (Nmpc : ℕ) (rTarget : Vec3)
    (x : Fin (Nmpc + 1) → SpacecraftState) (rd : Fin (Nmpc + 1) → Vec3)
    (u : Fin Nmpc → Vec3) :
    0 ≤ mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u :=
  add_nonneg
    (add_nonneg (mpcFuelCost_nonneg hTp Nmpc u)
      (mpcSoftKeepOutCost_nonneg hαKO ρKO (fun k ↦ (x k).pos) rd))
    (mpcTerminalCost_nonneg hαTerm (x (Fin.last Nmpc)).pos rTarget)

/-- Monotonicity of `mpcObjective` with respect to the terminal weight $\alpha_k$. -/
theorem mpcObjective_mono_terminal_weight {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (Tp αKO ρKO : ℝ) (Nmpc : ℕ) (rTarget : Vec3)
    (x : Fin (Nmpc + 1) → SpacecraftState) (rd : Fin (Nmpc + 1) → Vec3)
    (u : Fin Nmpc → Vec3) :
    mpcObjective Tp αKO ρKO α₁ Nmpc rTarget x rd u ≤
      mpcObjective Tp αKO ρKO α₂ Nmpc rTarget x rd u := by
  rw [mpcObjective_def, mpcObjective_def]
  linarith [mpcTerminalCost_mono_weight hα (x (Fin.last Nmpc)).pos rTarget]

/-- When every state node respects the keep-out clearance $\|\mathbf{r}_k - \mathbf{r}_{d,k}\| \ge
\rho_{\mathrm{KO}}$ ($\rho_{\mathrm{KO}} \ge 0$) and the terminal position reaches
$\mathbf{r}_{\mathrm{target}}$, `mpcObjective` reduces identically to `mpcFuelCost`. -/
theorem mpcObjective_eq_mpcFuelCost_of_feasible_keepOut_terminal
    {Tp αKO ρKO αTerm : ℝ} {Nmpc : ℕ} {rTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {rd : Fin (Nmpc + 1) → Vec3}
    {u : Fin Nmpc → Vec3}
    (hρ : 0 ≤ ρKO)
    (hKO : ∀ k : Fin (Nmpc + 1), ρKO ≤ ‖(x k).pos - rd k‖)
    (hterm : (x (Fin.last Nmpc)).pos = rTarget) :
    mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u = mpcFuelCost Tp Nmpc u := by
  have hsum : ∑ k : Fin (Nmpc + 1), softKeepOutKernel ρKO (x k).pos (rd k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ (softKeepOutKernel_eq_zero_iff hρ (x k).pos (rd k)).mpr (hKO k)
  rw [mpcObjective_def, mpcSoftKeepOutCost_def, hsum, mul_zero, hterm, mpcTerminalCost_self,
    add_zero, add_zero]

/-- Quantitative squared keep-out intrusion bound: for $0 \le T_p$, $\alpha_{\mathrm{KO}} > 0$, and
$0 \le \alpha_{\mathrm{term}}$, at every state node $k$ the squared keep-out deficit satisfies
$\rho_{\mathrm{KO}}^2 - \|\mathbf{r}_k - \mathbf{r}_{d,k}\|^2 \le \sqrt{J / \alpha_{\mathrm{KO}}}$.
-/
theorem sq_keepOut_intrusion_le_of_mpcObjective
    {Tp αKO ρKO αTerm : ℝ} {Nmpc : ℕ} {rTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {rd : Fin (Nmpc + 1) → Vec3}
    {u : Fin Nmpc → Vec3}
    (hTp : 0 ≤ Tp) (hαKO : 0 < αKO) (hαTerm : 0 ≤ αTerm) (k : Fin (Nmpc + 1)) :
    ρKO ^ 2 - ‖(x k).pos - rd k‖ ^ 2 ≤
      Real.sqrt (mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αKO) := by
  have hsingle :
      softKeepOutKernel ρKO (x k).pos (rd k) ≤
        ∑ j : Fin (Nmpc + 1), softKeepOutKernel ρKO (x j).pos (rd j) :=
    Finset.single_le_sum (fun j _ ↦ softKeepOutKernel_nonneg ρKO (x j).pos (rd j))
      (Finset.mem_univ k)
  have hmul :
      αKO * softKeepOutKernel ρKO (x k).pos (rd k) ≤
        mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u := by
    calc
      αKO * softKeepOutKernel ρKO (x k).pos (rd k)
        ≤ mpcSoftKeepOutCost αKO ρKO (fun j ↦ (x j).pos) rd :=
          mul_le_mul_of_nonneg_left hsingle hαKO.le
      _ ≤ mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u := by
          rw [mpcObjective_def]
          linarith [mpcFuelCost_nonneg hTp Nmpc u,
            mpcTerminalCost_nonneg hαTerm (x (Fin.last Nmpc)).pos rTarget]
  have hdiv :
      (max 0 (ρKO ^ 2 - ‖(x k).pos - rd k‖ ^ 2)) ^ 2 ≤
        mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αKO := by
    rw [le_div_iff₀ hαKO, mul_comm]
    exact hmul
  have hmax :
      max 0 (ρKO ^ 2 - ‖(x k).pos - rd k‖ ^ 2) ≤
        Real.sqrt (mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αKO) := by
    rw [← Real.sqrt_sq (le_max_left 0 _)]
    exact Real.sqrt_le_sqrt hdiv
  exact (le_max_right 0 _).trans hmax

/-- Quantitative radial keep-out intrusion bound: for $0 \le T_p$, $\alpha_{\mathrm{KO}} > 0$,
$0 \le \alpha_{\mathrm{term}}$, and $\rho_{\mathrm{KO}} > 0$, the radial intrusion at every state
node $k$ satisfies
$\rho_{\mathrm{KO}} - \|\mathbf{r}_k - \mathbf{r}_{d,k}\| \le
\sqrt{J / \alpha_{\mathrm{KO}}} / \rho_{\mathrm{KO}}$. -/
theorem keepOut_intrusion_le_of_mpcObjective
    {Tp αKO ρKO αTerm : ℝ} {Nmpc : ℕ} {rTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {rd : Fin (Nmpc + 1) → Vec3}
    {u : Fin Nmpc → Vec3}
    (hTp : 0 ≤ Tp) (hαKO : 0 < αKO) (hαTerm : 0 ≤ αTerm) (hρKO : 0 < ρKO)
    (k : Fin (Nmpc + 1)) :
    ρKO - ‖(x k).pos - rd k‖ ≤
      Real.sqrt (mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αKO) / ρKO := by
  rcases le_or_gt ρKO ‖(x k).pos - rd k‖ with hsafe | hintr
  · have hnonpos : ρKO - ‖(x k).pos - rd k‖ ≤ 0 := sub_nonpos.mpr hsafe
    exact hnonpos.trans (div_nonneg (Real.sqrt_nonneg _) hρKO.le)
  · have hsq := sq_keepOut_intrusion_le_of_mpcObjective (ρKO := ρKO) (rTarget := rTarget)
      (x := x) (rd := rd) (u := u) hTp hαKO hαTerm k
    have hdiff_pos : 0 < ρKO - ‖(x k).pos - rd k‖ := sub_pos.mpr hintr
    have hsum_ge : ρKO ≤ ρKO + ‖(x k).pos - rd k‖ :=
      le_add_of_nonneg_right (norm_nonneg _)
    rw [le_div_iff₀ hρKO]
    calc
      (ρKO - ‖(x k).pos - rd k‖) * ρKO
        ≤ (ρKO - ‖(x k).pos - rd k‖) * (ρKO + ‖(x k).pos - rd k‖) :=
          mul_le_mul_of_nonneg_left hsum_ge hdiff_pos.le
      _ = ρKO ^ 2 - ‖(x k).pos - rd k‖ ^ 2 := by ring
      _ ≤ Real.sqrt (mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αKO) := hsq

/-- Quantitative terminal-miss bound: for $0 \le T_p$, $0 \le \alpha_{\mathrm{KO}}$, and
$\alpha_{\mathrm{term}} > 0$, the terminal position residual satisfies
$\|\mathbf{r}_{N_{\mathrm{mpc}}+1} - \mathbf{r}_{\mathrm{target}}\| \le
\sqrt{J / \alpha_{\mathrm{term}}}$. -/
theorem terminal_miss_le_of_mpcObjective
    {Tp αKO ρKO αTerm : ℝ} {Nmpc : ℕ} {rTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {rd : Fin (Nmpc + 1) → Vec3}
    {u : Fin Nmpc → Vec3}
    (hTp : 0 ≤ Tp) (hαKO : 0 ≤ αKO) (hαTerm : 0 < αTerm) :
    ‖(x (Fin.last Nmpc)).pos - rTarget‖ ≤
      Real.sqrt (mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αTerm) := by
  have hterm_le :
      αTerm * ‖(x (Fin.last Nmpc)).pos - rTarget‖ ^ 2 ≤
        mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u := by
    rw [mpcObjective_def, ← mpcTerminalCost_def]
    linarith [mpcFuelCost_nonneg hTp Nmpc u,
      mpcSoftKeepOutCost_nonneg hαKO ρKO (fun k ↦ (x k).pos) rd]
  have hdiv :
      ‖(x (Fin.last Nmpc)).pos - rTarget‖ ^ 2 ≤
        mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αTerm := by
    rw [le_div_iff₀ hαTerm, mul_comm]
    exact hterm_le
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hdiv

/-- Combined soft-penalty keep-out intrusion and terminal-miss bounds controlled by the total MPC
objective value $J$ and tuning weights $\alpha_{\mathrm{KO}}, \alpha_{\mathrm{term}} > 0$. -/
theorem mpcObjective_intrusion_and_terminal_bounds
    {Tp αKO ρKO αTerm : ℝ} {Nmpc : ℕ} {rTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {rd : Fin (Nmpc + 1) → Vec3}
    {u : Fin Nmpc → Vec3}
    (hTp : 0 ≤ Tp) (hαKO : 0 < αKO) (hαTerm : 0 < αTerm) (hρKO : 0 < ρKO) :
    (∀ k : Fin (Nmpc + 1),
      ρKO ^ 2 - ‖(x k).pos - rd k‖ ^ 2 ≤
        Real.sqrt (mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αKO)) ∧
      (∀ k : Fin (Nmpc + 1),
        ρKO - ‖(x k).pos - rd k‖ ≤
          Real.sqrt (mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αKO) / ρKO) ∧
      ‖(x (Fin.last Nmpc)).pos - rTarget‖ ≤
        Real.sqrt (mpcObjective Tp αKO ρKO αTerm Nmpc rTarget x rd u / αTerm) :=
  ⟨sq_keepOut_intrusion_le_of_mpcObjective hTp hαKO hαTerm.le,
    keepOut_intrusion_le_of_mpcObjective hTp hαKO hαTerm.le hρKO,
    terminal_miss_le_of_mpcObjective hTp hαKO.le hαTerm⟩

/-! ### MPC horizon feasibility constraints, Euler rollout equivalence, and uniqueness -/

/-- Feasibility constraints for a single finite-horizon MPC replanning solve over
$[t_{\mathrm{init}}, t_{\mathrm{init}} + T_p]$ with $N_{\mathrm{mpc}}$ steps: positive horizon and
step count, avoidance of the central gravitational singularity at stepped states, step-integral
propagation $\mathbf{x}_{k+1} = \mathbf{x}_k + \int_{t_k}^{t_{k+1}} f(\mathbf{x}_k,
\mathbf{u}_k)\,\mathrm{d}t$, thrust saturation bound $\|\mathbf{u}_k\| \le u_{\max}$, initial state
assignment $\mathbf{x}_0$, and strict terminal velocity alignment
$\mathbf{v}_{N_{\mathrm{mpc}}}^\top \mathbf{v}_{\mathrm{target}} > 0$. -/
structure IsMpcHorizonFeasible (μ uMax tInit Tp : ℝ) (Nmpc : ℕ)
    (x0 : SpacecraftState) (vTarget : Vec3)
    (x : Fin (Nmpc + 1) → SpacecraftState) (u : Fin Nmpc → Vec3) : Prop where
  /-- Strictly positive prediction horizon $T_p > 0$. -/
  horizon_pos : 0 < Tp
  /-- Strictly positive number of discretization steps $N_{\mathrm{mpc}} > 0$. -/
  steps_pos : 0 < Nmpc
  /-- Non-zero central-body radius at every propagated state node $k \in \{0, \ldots,
  N_{\mathrm{mpc}} - 1\}$. -/
  pos_ne_zero : ∀ k : Fin Nmpc, (x k.castSucc).pos ≠ 0
  /-- Position step-integral dynamics $\mathbf{r}_{k+1} = \mathbf{r}_k +
  \int_{t_k}^{t_{k+1}} \mathbf{v}_k\,\mathrm{d}t$. -/
  step_pos_eq :
    ∀ k : Fin Nmpc,
      (x k.succ).pos =
        (x k.castSucc).pos +
          ∫ _t in mpcGridNode tInit Tp Nmpc k.castSucc..mpcGridNode tInit Tp Nmpc k.succ,
            (x k.castSucc).vel
  /-- Velocity step-integral dynamics $\mathbf{v}_{k+1} = \mathbf{v}_k +
  \int_{t_k}^{t_{k+1}} f_{\mathbf{v}}(\mathbf{r}_k, \mathbf{u}_k)\,\mathrm{d}t$. -/
  step_vel_eq :
    ∀ k : Fin Nmpc,
      (x k.succ).vel =
        (x k.castSucc).vel +
          ∫ _t in mpcGridNode tInit Tp Nmpc k.castSucc..mpcGridNode tInit Tp Nmpc k.succ,
            twoBodyAccel μ (x k.castSucc).pos (u k)
  /-- Pointwise control magnitude bound $\|\mathbf{u}_k\| \le u_{\max}$. -/
  control_le : ∀ k : Fin Nmpc, ‖u k‖ ≤ uMax
  /-- Initial state condition $\mathbf{x}_0 = \mathbf{x}_{\mathrm{init}}$. -/
  init_eq : x 0 = x0
  /-- Strict terminal velocity alignment $\langle \mathbf{v}_{N_{\mathrm{mpc}}},
  \mathbf{v}_{\mathrm{target}} \rangle > 0$ preventing anti-aligned phasing solutions. -/
  terminal_vel_align : 0 < inner ℝ (x (Fin.last Nmpc)).vel vTarget

/-- Equivalence between the MPC step-integral dynamics over $[t_k, t_{k+1}]$ (with frozen step
integrand $f(\mathbf{x}_k, \mathbf{u}_k)$) and explicit ZOH/forward-Euler state propagation
$\mathbf{x}_{k+1} = \mathbf{x}_k + \Delta t\,f(\mathbf{x}_k, \mathbf{u}_k)$. -/
theorem mpcStep_integral_iff_euler (μ tInit Tp : ℝ) (Nmpc : ℕ)
    (x : Fin (Nmpc + 1) → SpacecraftState) (u : Fin Nmpc → Vec3) :
    ((∀ k : Fin Nmpc,
        (x k.succ).pos =
          (x k.castSucc).pos +
            ∫ _t in mpcGridNode tInit Tp Nmpc k.castSucc..mpcGridNode tInit Tp Nmpc k.succ,
              (x k.castSucc).vel) ∧
      (∀ k : Fin Nmpc,
        (x k.succ).vel =
          (x k.castSucc).vel +
            ∫ _t in mpcGridNode tInit Tp Nmpc k.castSucc..mpcGridNode tInit Tp Nmpc k.succ,
              twoBodyAccel μ (x k.castSucc).pos (u k))) ↔
      ∀ k : Fin Nmpc,
        x k.succ = x k.castSucc + mpcStepSize Tp Nmpc • flybyDynamics μ (x k.castSucc) (u k) := by
  constructor
  · rintro ⟨hpos, hvel⟩ k
    ext i
    · have hp := hpos k
      rw [intervalIntegral.integral_const, mpcGridNode_succ_sub_castSucc] at hp
      simp [hp]
    · have hv := hvel k
      rw [intervalIntegral.integral_const, mpcGridNode_succ_sub_castSucc] at hv
      simp [hv]
  · intro heuler
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [intervalIntegral.integral_const, mpcGridNode_succ_sub_castSucc, heuler k]
      rfl
    · rw [intervalIntegral.integral_const, mpcGridNode_succ_sub_castSucc, heuler k]
      rfl

/-- Every feasible MPC horizon trajectory satisfies the explicit Euler/ZOH state recursion
$\mathbf{x}_{k+1} = \mathbf{x}_k + \Delta t\,f(\mathbf{x}_k, \mathbf{u}_k)$. -/
theorem IsMpcHorizonFeasible.step_eq
    {μ uMax tInit Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState} {vTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (h : IsMpcHorizonFeasible μ uMax tInit Tp Nmpc x0 vTarget x u) (k : Fin Nmpc) :
    x k.succ = x k.castSucc + mpcStepSize Tp Nmpc • flybyDynamics μ (x k.castSucc) (u k) :=
  (mpcStep_integral_iff_euler μ tInit Tp Nmpc x u).mp ⟨h.step_pos_eq, h.step_vel_eq⟩ k

/-- Constructor for `IsMpcHorizonFeasible` directly from the explicit Euler/ZOH recursion. -/
theorem IsMpcHorizonFeasible.of_euler_step
    {μ uMax tInit Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState} {vTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (hTp : 0 < Tp) (hN : 0 < Nmpc)
    (hpos_ne : ∀ k : Fin Nmpc, (x k.castSucc).pos ≠ 0)
    (heuler : ∀ k : Fin Nmpc,
      x k.succ = x k.castSucc + mpcStepSize Tp Nmpc • flybyDynamics μ (x k.castSucc) (u k))
    (hctrl : ∀ k : Fin Nmpc, ‖u k‖ ≤ uMax)
    (hinit : x 0 = x0)
    (halign : 0 < inner ℝ (x (Fin.last Nmpc)).vel vTarget) :
    IsMpcHorizonFeasible μ uMax tInit Tp Nmpc x0 vTarget x u := by
  obtain ⟨hstep_pos, hstep_vel⟩ := (mpcStep_integral_iff_euler μ tInit Tp Nmpc x u).mpr heuler
  exact
    { horizon_pos := hTp
      steps_pos := hN
      pos_ne_zero := hpos_ne
      step_pos_eq := hstep_pos
      step_vel_eq := hstep_vel
      control_le := hctrl
      init_eq := hinit
      terminal_vel_align := halign }

/-- Canonical recursive state rollout $\mathbf{x}_0 = \mathbf{x}_{\mathrm{init}}$,
$\mathbf{x}_{k+1} = \mathbf{x}_k + \Delta t\,f(\mathbf{x}_k, \mathbf{u}_k)$ determined by an MPC
control sequence $\mathbf{u}$. -/
noncomputable def mpcRollout (μ Tp : ℝ) (Nmpc : ℕ) (x0 : SpacecraftState)
    (u : Fin Nmpc → Vec3) : Fin (Nmpc + 1) → SpacecraftState :=
  Fin.induction x0 fun k xk ↦ xk + mpcStepSize Tp Nmpc • flybyDynamics μ xk (u k)

@[simp, grind =]
theorem mpcRollout_zero (μ Tp : ℝ) (Nmpc : ℕ) (x0 : SpacecraftState) (u : Fin Nmpc → Vec3) :
    mpcRollout μ Tp Nmpc x0 u 0 = x0 :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem mpcRollout_succ (μ Tp : ℝ) (Nmpc : ℕ) (x0 : SpacecraftState) (u : Fin Nmpc → Vec3)
    (k : Fin Nmpc) :
    mpcRollout μ Tp Nmpc x0 u k.succ =
      mpcRollout μ Tp Nmpc x0 u k.castSucc +
        mpcStepSize Tp Nmpc • flybyDynamics μ (mpcRollout μ Tp Nmpc x0 u k.castSucc) (u k) :=
  Fin.induction_succ _ _ k

/-- Uniqueness of Euler/ZOH state rollout: any two state sequences starting at `x0` and satisfying
the same Euler step recursion for `(μ, Tp, Nmpc, u)` are identical. -/
theorem mpc_state_rollout_unique_of_euler {μ Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState}
    {x₁ x₂ : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (hinit₁ : x₁ 0 = x0) (hinit₂ : x₂ 0 = x0)
    (hstep₁ : ∀ k : Fin Nmpc,
      x₁ k.succ = x₁ k.castSucc + mpcStepSize Tp Nmpc • flybyDynamics μ (x₁ k.castSucc) (u k))
    (hstep₂ : ∀ k : Fin Nmpc,
      x₂ k.succ = x₂ k.castSucc + mpcStepSize Tp Nmpc • flybyDynamics μ (x₂ k.castSucc) (u k)) :
    x₁ = x₂ := by
  funext k
  induction k using Fin.induction with
  | zero => exact hinit₁.trans hinit₂.symm
  | succ j ih => rw [hstep₁ j, hstep₂ j, ih]

/-- Uniqueness of the MPC step-integral state rollout for fixed `(μ, tInit, Tp, Nmpc, x0, u)`. -/
theorem mpc_state_rollout_unique {μ tInit Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState}
    {x₁ x₂ : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (hinit₁ : x₁ 0 = x0) (hinit₂ : x₂ 0 = x0)
    (hpos₁ : ∀ k : Fin Nmpc,
      (x₁ k.succ).pos =
        (x₁ k.castSucc).pos +
          ∫ _t in mpcGridNode tInit Tp Nmpc k.castSucc..mpcGridNode tInit Tp Nmpc k.succ,
            (x₁ k.castSucc).vel)
    (hvel₁ : ∀ k : Fin Nmpc,
      (x₁ k.succ).vel =
        (x₁ k.castSucc).vel +
          ∫ _t in mpcGridNode tInit Tp Nmpc k.castSucc..mpcGridNode tInit Tp Nmpc k.succ,
            twoBodyAccel μ (x₁ k.castSucc).pos (u k))
    (hpos₂ : ∀ k : Fin Nmpc,
      (x₂ k.succ).pos =
        (x₂ k.castSucc).pos +
          ∫ _t in mpcGridNode tInit Tp Nmpc k.castSucc..mpcGridNode tInit Tp Nmpc k.succ,
            (x₂ k.castSucc).vel)
    (hvel₂ : ∀ k : Fin Nmpc,
      (x₂ k.succ).vel =
        (x₂ k.castSucc).vel +
          ∫ _t in mpcGridNode tInit Tp Nmpc k.castSucc..mpcGridNode tInit Tp Nmpc k.succ,
            twoBodyAccel μ (x₂ k.castSucc).pos (u k)) :
    x₁ = x₂ :=
  mpc_state_rollout_unique_of_euler hinit₁ hinit₂
    ((mpcStep_integral_iff_euler μ tInit Tp Nmpc x₁ u).mp ⟨hpos₁, hvel₁⟩)
    ((mpcStep_integral_iff_euler μ tInit Tp Nmpc x₂ u).mp ⟨hpos₂, hvel₂⟩)

/-- Every feasible state trajectory coincides with `mpcRollout μ Tp Nmpc x0 u`. -/
theorem IsMpcHorizonFeasible.eq_mpcRollout
    {μ uMax tInit Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState} {vTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (h : IsMpcHorizonFeasible μ uMax tInit Tp Nmpc x0 vTarget x u) :
    x = mpcRollout μ Tp Nmpc x0 u :=
  mpc_state_rollout_unique_of_euler h.init_eq (mpcRollout_zero μ Tp Nmpc x0 u) h.step_eq
    (mpcRollout_succ μ Tp Nmpc x0 u)

/-! ### Terminal velocity alignment consequences and receding-horizon first control -/

/-- Any feasible MPC horizon instance has nonnegative thrust ceiling $u_{\max} \ge 0$. -/
theorem IsMpcHorizonFeasible.uMax_nonneg
    {μ uMax tInit Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState} {vTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (h : IsMpcHorizonFeasible μ uMax tInit Tp Nmpc x0 vTarget x u) :
    0 ≤ uMax :=
  (norm_nonneg (u ⟨0, h.steps_pos⟩)).trans (h.control_le ⟨0, h.steps_pos⟩)

/-- Any feasible MPC horizon trajectory has non-zero terminal spacecraft velocity
$\mathbf{v}_{N_{\mathrm{mpc}}} \neq \mathbf{0}$. -/
theorem IsMpcHorizonFeasible.terminal_vel_ne_zero
    {μ uMax tInit Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState} {vTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (h : IsMpcHorizonFeasible μ uMax tInit Tp Nmpc x0 vTarget x u) :
    (x (Fin.last Nmpc)).vel ≠ 0 := by
  intro hzero
  have halign := h.terminal_vel_align
  rw [hzero, inner_zero_left] at halign
  exact lt_irrefl 0 halign

/-- Any feasible MPC horizon instance has non-zero reference target velocity
$\mathbf{v}_{\mathrm{target}} \neq \mathbf{0}$. -/
theorem IsMpcHorizonFeasible.vTarget_ne_zero
    {μ uMax tInit Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState} {vTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (h : IsMpcHorizonFeasible μ uMax tInit Tp Nmpc x0 vTarget x u) :
    vTarget ≠ 0 := by
  intro hzero
  have halign := h.terminal_vel_align
  rw [hzero, inner_zero_right] at halign
  exact lt_irrefl 0 halign

/-- Strict acute-angle velocity inequality: under `IsMpcHorizonFeasible`, the squared terminal
velocity residual $\|\mathbf{v}_{N_{\mathrm{mpc}}} - \mathbf{v}_{\mathrm{target}}\|^2$ is strictly
smaller than the orthogonal threshold $\|\mathbf{v}_{N_{\mathrm{mpc}}}\|^2 +
\|\mathbf{v}_{\mathrm{target}}\|^2$. -/
theorem IsMpcHorizonFeasible.norm_terminal_vel_sub_sq_lt
    {μ uMax tInit Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState} {vTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (h : IsMpcHorizonFeasible μ uMax tInit Tp Nmpc x0 vTarget x u) :
    ‖(x (Fin.last Nmpc)).vel - vTarget‖ ^ 2 <
      ‖(x (Fin.last Nmpc)).vel‖ ^ 2 + ‖vTarget‖ ^ 2 := by
  rw [norm_sub_sq_real]
  linarith [h.terminal_vel_align]

/-- Under `IsMpcHorizonFeasible`, the terminal spacecraft velocity is strictly closer to
$\mathbf{v}_{\mathrm{target}}$ than to the retrograde vector $-\mathbf{v}_{\mathrm{target}}$. -/
theorem IsMpcHorizonFeasible.norm_terminal_vel_sub_lt_add
    {μ uMax tInit Tp : ℝ} {Nmpc : ℕ} {x0 : SpacecraftState} {vTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (h : IsMpcHorizonFeasible μ uMax tInit Tp Nmpc x0 vTarget x u) :
    ‖(x (Fin.last Nmpc)).vel - vTarget‖ < ‖(x (Fin.last Nmpc)).vel + vTarget‖ := by
  have hsq : ‖(x (Fin.last Nmpc)).vel - vTarget‖ ^ 2 <
      ‖(x (Fin.last Nmpc)).vel + vTarget‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    linarith [h.terminal_vel_align]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- Receding-horizon first-control extraction: at each replanning instance, only the initial solved
control input $\mathbf{u}_0$ is applied before shifting the horizon forward. -/
def mpcFirstControl {Nmpc : ℕ} [NeZero Nmpc] (u : Fin Nmpc → Vec3) : Vec3 :=
  u 0

theorem mpcFirstControl_def {Nmpc : ℕ} [NeZero Nmpc] (u : Fin Nmpc → Vec3) :
    mpcFirstControl u = u 0 := rfl

@[simp, grind =]
theorem mpcFirstControl_apply {Nmpc : ℕ} [NeZero Nmpc] (u : Fin Nmpc → Vec3) :
    mpcFirstControl u = u 0 := rfl

/-- The receding-horizon applied control `mpcFirstControl u` respects the thrust bound $u_{\max}$
for every feasible MPC horizon solution. -/
theorem norm_mpcFirstControl_le
    {μ uMax tInit Tp : ℝ} {Nmpc : ℕ} [NeZero Nmpc]
    {x0 : SpacecraftState} {vTarget : Vec3}
    {x : Fin (Nmpc + 1) → SpacecraftState} {u : Fin Nmpc → Vec3}
    (h : IsMpcHorizonFeasible μ uMax tInit Tp Nmpc x0 vTarget x u) :
    ‖mpcFirstControl u‖ ≤ uMax :=
  h.control_le 0

/-- At the start of the prediction horizon $t = t_{\mathrm{init}}$ (with $T_p > 0$), the ZOH
control profile evaluates to `mpcFirstControl u`. -/
theorem mpcZohControl_at_init {tInit Tp : ℝ} {Nmpc : ℕ} [NeZero Nmpc]
    (hTp : 0 < Tp) (u : Fin Nmpc → Vec3) :
    mpcZohControl tInit Tp Nmpc u tInit = mpcFirstControl u := by
  have hN : 0 < Nmpc := NeZero.pos Nmpc
  have hmem :
      tInit ∈
        Ico (mpcGridNode tInit Tp Nmpc (0 : Fin Nmpc).castSucc)
          (mpcGridNode tInit Tp Nmpc (0 : Fin Nmpc).succ) := by
    have h0 : (0 : Fin Nmpc).castSucc = 0 := rfl
    have hlt :
        mpcGridNode tInit Tp Nmpc (0 : Fin Nmpc).castSucc <
          mpcGridNode tInit Tp Nmpc (0 : Fin Nmpc).succ :=
      strictMono_mpcGridNode tInit hTp hN (Fin.castSucc_lt_succ (i := 0))
    rw [h0, mpcGridNode_zero] at hlt ⊢
    exact ⟨le_rfl, hlt⟩
  exact mpcZohControl_eq_of_mem_Ico hTp hN u 0 hmem

/-! ### Non-degenerate three-dimensional LEO spacecraft MPC horizon witness -/

/-- Helper constructor for genuine three-dimensional Euclidean vectors $(x, y, z) \in
\mathbb{R}^3$. -/
private noncomputable def vec3Mk (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
private theorem vec3Mk_zero (x y z : ℝ) : vec3Mk x y z 0 = x := rfl

@[simp]
private theorem vec3Mk_one (x y z : ℝ) : vec3Mk x y z 1 = y := rfl

@[simp]
private theorem vec3Mk_two (x y z : ℝ) : vec3Mk x y z 2 = z := rfl

private theorem norm_vec3Mk_sq (x y z : ℝ) :
    ‖vec3Mk x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [vec3Mk]

/-- Initial 3D LEO position $\mathbf{r}_0 = (5200, 3600, 3000)\,\mathrm{km}$ at orbital radius
$\|\mathbf{r}_0\| = 7000\,\mathrm{km}$ ($622\,\mathrm{km}$ altitude). -/
noncomputable def leoMpcInitPos : Vec3 :=
  WithLp.toLp 2 ![5200, 3600, 3000]

/-- Initial 3D LEO velocity $\mathbf{v}_0 = (-1.28, -4.8, 4.8)\,\mathrm{km/s}$ ($\|\mathbf{v}_0\|
\approx 6.91\,\mathrm{km/s}$), propagating over $T_s = 25\,\mathrm{s}$ to
$\mathbf{r}_1 = (5168, 3480, 3120)\,\mathrm{km}$ of exact norm $6968\,\mathrm{km}$. -/
noncomputable def leoMpcInitVel : Vec3 :=
  WithLp.toLp 2 ![-32 / 25, -24 / 5, 24 / 5]

/-- Initial 6D LEO spacecraft state for the two-step ($N_{\mathrm{mpc}} = 2$,
$T_p = 50\,\mathrm{s}$, $T_s = 25\,\mathrm{s}$) MPC witness. -/
noncomputable def leoMpcInitState : SpacecraftState :=
  ⟨leoMpcInitPos, leoMpcInitVel⟩

/-- Reference 3D LEO target velocity $\mathbf{v}_{\mathrm{target}} = (-1, -5, 5)\,\mathrm{km/s}$. -/
noncomputable def leoMpcTargetVel : Vec3 :=
  WithLp.toLp 2 ![-1, -5, 5]

/-- Two-step 3D active thrust sequence $\mathbf{u} : \mathrm{Fin}\,2 \to \mathbb{R}^3$ bounded by
$u_{\max} = 0.01\,\mathrm{km/s^2}$. -/
noncomputable def leoMpcControl : Fin 2 → Vec3 :=
  ![WithLp.toLp 2 ![1 / 1000, 2 / 1000, -1 / 1000],
    WithLp.toLp 2 ![0, 1 / 1000, 1 / 1000]]

/-- Propagated 3-node ($N_{\mathrm{mpc}} + 1 = 3$) LEO spacecraft trajectory under Earth's
gravitational parameter $\mu = 398600\,\mathrm{km^3/s^2}$ and horizon $T_p = 50\,\mathrm{s}$. -/
noncomputable def leoMpcTrajectory : Fin 3 → SpacecraftState :=
  mpcRollout 398600 50 2 leoMpcInitState leoMpcControl

/-- Well-separated 3D debris trajectory at $500\,\mathrm{km} > \rho_{\mathrm{KO}} =
300\,\mathrm{km}$ clearance from `leoMpcTrajectory` across all three horizon nodes. -/
noncomputable def leoSeparatedDebris (k : Fin 3) : Vec3 :=
  (leoMpcTrajectory k).pos - WithLp.toLp 2 ![300, 400, 0]

/-- Intruding 3D debris trajectory entering inside $\rho_{\mathrm{KO}} = 300\,\mathrm{km}$ at the
midpoint node $k = 1$ (separation $200\,\mathrm{km} < 300\,\mathrm{km}$) while remaining clear
($500\,\mathrm{km}$) at $k = 0$ and $k = 2$. -/
noncomputable def leoIntrudingDebris : Fin 3 → Vec3 :=
  ![(leoMpcTrajectory 0).pos - WithLp.toLp 2 ![300, 400, 0],
    (leoMpcTrajectory 1).pos - WithLp.toLp 2 ![120, 160, 0],
    (leoMpcTrajectory 2).pos - WithLp.toLp 2 ![300, 400, 0]]

private theorem norm_leoMpcInitPos : ‖leoMpcInitPos‖ = 7000 := by
  have hsq : ‖leoMpcInitPos‖ ^ 2 = (7000 : ℝ) ^ 2 := by
    change ‖vec3Mk 5200 3600 3000‖ ^ 2 = (7000 : ℝ) ^ 2
    rw [norm_vec3Mk_sq]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]

private theorem leoMpcTrajectory_one_pos :
    (leoMpcTrajectory 1).pos = WithLp.toLp 2 ![5168, 3480, 3120] := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [h1, leoMpcTrajectory, mpcRollout_succ]
  ext i
  fin_cases i <;>
    simp [leoMpcInitState, leoMpcInitPos, leoMpcInitVel] <;>
    norm_num

private theorem norm_leoMpcTrajectory_one_pos :
    ‖(leoMpcTrajectory 1).pos‖ = 6968 := by
  rw [leoMpcTrajectory_one_pos]
  have hsq : ‖vec3Mk 5168 3480 3120‖ ^ 2 = (6968 : ℝ) ^ 2 := by
    rw [norm_vec3Mk_sq]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _)]
  change Real.sqrt (‖vec3Mk 5168 3480 3120‖ ^ 2) = 6968
  rw [hsq, Real.sqrt_sq (by norm_num)]

/-- Concrete non-degenerate three-dimensional LEO witness: with $\mu = 398600\,\mathrm{km^3/s^2}$,
$u_{\max} = 0.01\,\mathrm{km/s^2}$, $T_p = 50\,\mathrm{s}$, $T_s = 25\,\mathrm{s}$,
$N_{\mathrm{mpc}} = 2$, and $\rho_{\mathrm{KO}} = 300\,\mathrm{km}$, `leoMpcTrajectory` and
`leoMpcControl` satisfy `IsMpcHorizonFeasible`, exhibit genuine three-dimensional initial position
and velocity, incur zero soft keep-out penalty against `leoSeparatedDebris`, and incur strictly
positive soft keep-out penalty $2.5 \times 10^9\,\alpha_{\mathrm{KO}} > 0$ against
`leoIntrudingDebris`. -/
theorem leoMpcTrajectory_feasible (tInit : ℝ) {αKO : ℝ} (hαKO : 0 < αKO) :
    mpcStepSize 50 2 = 25 ∧
      IsMpcHorizonFeasible 398600 (1 / 100) tInit 50 2 leoMpcInitState leoMpcTargetVel
        leoMpcTrajectory leoMpcControl ∧
      (∀ i : Fin 3, leoMpcInitPos i ≠ 0 ∧ leoMpcInitVel i ≠ 0) ∧
      mpcSoftKeepOutCost αKO 300 (fun k ↦ (leoMpcTrajectory k).pos) leoSeparatedDebris = 0 ∧
      0 < mpcSoftKeepOutCost αKO 300 (fun k ↦ (leoMpcTrajectory k).pos) leoIntrudingDebris := by
  have hstep25 : mpcStepSize 50 2 = 25 := by
    rw [mpcStepSize_def]
    norm_num
  have hpos_ne : ∀ k : Fin 2, (leoMpcTrajectory k.castSucc).pos ≠ 0 := by
    intro k
    fin_cases k
    · intro h0
      dsimp at h0
      have hn : ‖leoMpcInitPos‖ = 0 := by
        change ‖(leoMpcTrajectory 0).pos‖ = 0
        rw [h0, norm_zero]
      linarith [norm_leoMpcInitPos]
    · intro h1
      dsimp at h1
      have hn : ‖(leoMpcTrajectory 1).pos‖ = 0 := by
        rw [h1, norm_zero]
      linarith [norm_leoMpcTrajectory_one_pos]
  have hctrl : ∀ k : Fin 2, ‖leoMpcControl k‖ ≤ 1 / 100 := by
    intro k
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    apply Real.sqrt_le_sqrt
    fin_cases k
    · change ‖vec3Mk (1 / 1000) (2 / 1000) (-1 / 1000)‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2
      rw [norm_vec3Mk_sq]
      norm_num
    · change ‖vec3Mk 0 (1 / 1000) (1 / 1000)‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2
      rw [norm_vec3Mk_sq]
      norm_num
  have hvel1 :
      (leoMpcTrajectory 1).vel =
        leoMpcInitVel + (25 : ℝ) • twoBodyAccel 398600 leoMpcInitPos (leoMpcControl 0) := by
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    rw [h1, leoMpcTrajectory, mpcRollout_succ, hc0, mpcRollout_zero, hstep25]
    rfl
  have hvel2 :
      (leoMpcTrajectory (Fin.last 2)).vel =
        (leoMpcTrajectory 1).vel +
          (25 : ℝ) • twoBodyAccel 398600 (leoMpcTrajectory 1).pos (leoMpcControl 1) := by
    have h2 : Fin.last 2 = (1 : Fin 2).succ := rfl
    have hc : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    rw [h2, leoMpcTrajectory, mpcRollout_succ, hc, hstep25]
    rfl
  have halign : 0 < inner ℝ (leoMpcTrajectory (Fin.last 2)).vel leoMpcTargetVel := by
    rw [hvel2, hvel1, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, twoBodyAccel_apply,
      norm_leoMpcInitPos, norm_leoMpcTrajectory_one_pos, RCLike.inner_apply, conj_trivial]
    simp only [leoMpcTrajectory_one_pos, leoMpcInitPos, leoMpcInitVel, leoMpcControl,
      leoMpcTargetVel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hfeas :
      IsMpcHorizonFeasible 398600 (1 / 100) tInit 50 2 leoMpcInitState leoMpcTargetVel
        leoMpcTrajectory leoMpcControl :=
    IsMpcHorizonFeasible.of_euler_step (by norm_num) (by decide) hpos_ne
      (mpcRollout_succ 398600 50 2 leoMpcInitState leoMpcControl) hctrl
      (mpcRollout_zero 398600 50 2 leoMpcInitState leoMpcControl) halign
  have h3d : ∀ i : Fin 3, leoMpcInitPos i ≠ 0 ∧ leoMpcInitVel i ≠ 0 := by
    intro i
    fin_cases i <;> simp [leoMpcInitPos, leoMpcInitVel]
  have hsep_zero :
      mpcSoftKeepOutCost αKO 300 (fun k ↦ (leoMpcTrajectory k).pos) leoSeparatedDebris = 0 := by
    rw [mpcSoftKeepOutCost_eq_zero_iff hαKO (by norm_num)]
    intro k
    have hdiff : (leoMpcTrajectory k).pos - leoSeparatedDebris k = vec3Mk 300 400 0 := by
      simp [leoSeparatedDebris, vec3Mk]
    rw [hdiff, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 300),
      ← Real.sqrt_sq (norm_nonneg _), norm_vec3Mk_sq]
    apply Real.sqrt_le_sqrt
    norm_num
  have hint_pos :
      0 < mpcSoftKeepOutCost αKO 300 (fun k ↦ (leoMpcTrajectory k).pos) leoIntrudingDebris := by
    rw [mpcSoftKeepOutCost_pos_iff hαKO (by norm_num)]
    refine ⟨1, ?_⟩
    have hdiff : (leoMpcTrajectory 1).pos - leoIntrudingDebris 1 = vec3Mk 120 160 0 := by
      simp [leoIntrudingDebris, vec3Mk]
    have hsq : ‖vec3Mk 120 160 0‖ ^ 2 < (300 : ℝ) ^ 2 := by
      rw [norm_vec3Mk_sq]
      norm_num
    rw [hdiff]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  exact ⟨hstep25, hfeas, h3d, hsep_zero, hint_pos⟩

end Papers.arxiv_2610_12827

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hooman Fatoorehchi, Majid Roohi, Rasmus
   Kold, Matthias Ehrhardt, Andreas Basse-O'Connor, Sebastian Nis Bay Villadsen, Philip L.
   Fosbøl, "Graph-Convolutional Reinforcement Learning for Finite-Time Stabilization of a
   Chaotic Chua Circuit via Unified Flexible Terminal Sliding-Mode Control", arXiv:2610.35613
   (v1), https://arxiv.org/abs/2610.35613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35613.ChuaCircuit

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# UFT-SMC Sliding Surface, Exponent Switching, and Finite-Time Sliding Dynamics

This module formalizes the Unified Flexible Terminal Sliding-Mode Control (UFT-SMC) sliding
surface, its state-dependent exponent-switching nonlinearity, its almost-everywhere derivative, and
the finite-time convergence and global Filippov existence theory of the equivalent sliding dynamics
from `paper.tex` (arXiv:2610.35613v1, Sections 3.2, 4, 4.3, and 6.1)
under standard Lean axioms:

1. **State-dependent power nonlinearity $\Psi_r(s)$ and exponent switching**: `statePower`, exact
   agreement with $|s|^{r + \mathrm{sgn}(s)}$ for $r > 0$, regime bounds $r + 1 > 2$ and
   $r - 1 \in (0, 1)$ for $r \in (1, 2)$, positivity away from zero, and global continuity on
   $\mathbb{R}$ confirming the absence of negative-power singularities near the origin.
2. **Admissible UFT-SMC parameter bundle and optimized benchmark**: `UftSmcParams`, uniform upper
   denominator bound $\bar{\mu} = \max_i (\mu_i + 1) > 2$, positivity and upper bounds on
   $\nu + \mu_i$ for $\nu \in \mathrm{Sgn}(x_i)$, and the GCN-optimized parameter vector
   `sectionSixParams` with $\gamma_3 \le \gamma_6$.
3. **Integral terminal sliding surface and equivalent sliding manifold dynamics**:
   `slidingRateMag`, `slidingIntegrand`, `slidingSurface`, absolute continuity and
   almost-everywhere time derivative along absolutely continuous state trajectories, single-valued
   equivalent sliding vector field `equivSlidingField`, Filippov convexification
   `equivSlidingFilippovSet`, and derivation of the equivalent sliding dynamics on $\{s_i = 0\}$.
4. **Finite-time convergence on the sliding manifold and global solution existence**:
   $\ell^1$ Lyapunov functional `stateLyapunovV1`, finite-time convergence to the origin with
   settling bound $t_0 + \bar{\mu} V_1(t_0)^{1 - \omega} / (\gamma_1 (1 - \omega))$ in both
   Filippov and single-valued forms, channelwise settling bound
   $t_s + (\mu_i + 1) |x_i(t_s)|^{1 - \omega} / (\gamma_1 (1 - \omega))$, and global forward
   existence of absolutely continuous sliding trajectories from arbitrary initial states.

## Main declarations

- `Papers.arxiv_2610_35613.statePower`,
  `Papers.arxiv_2610_35613.statePower_eq_abs_rpow_add_scalarSgn`,
  `Papers.arxiv_2610_35613.two_lt_add_one_of_one_lt`,
  `Papers.arxiv_2610_35613.sub_one_mem_Ioo_of_mem_Ioo`,
  `Papers.arxiv_2610_35613.continuous_statePower`
- `Papers.arxiv_2610_35613.UftSmcParams`,
  `Papers.arxiv_2610_35613.UftSmcParams.muBar`,
  `Papers.arxiv_2610_35613.sectionSixParams`,
  `Papers.arxiv_2610_35613.sectionSixParams_gamma3_le_gamma6`
- `Papers.arxiv_2610_35613.UftSmcParams.slidingRateMag`,
  `Papers.arxiv_2610_35613.UftSmcParams.slidingIntegrand`,
  `Papers.arxiv_2610_35613.UftSmcParams.slidingSurface`,
  `Papers.arxiv_2610_35613.UftSmcParams.isAbsolutelyContinuousOn_slidingSurface`,
  `Papers.arxiv_2610_35613.UftSmcParams.ae_deriv_slidingSurface`
- `Papers.arxiv_2610_35613.UftSmcParams.equivSlidingField`,
  `Papers.arxiv_2610_35613.UftSmcParams.equivSlidingFilippovSet`,
  `Papers.arxiv_2610_35613.UftSmcParams.ae_deriv_eq_equivSlidingField_on_manifold`
- `Papers.arxiv_2610_35613.stateLyapunovV1`,
  `Papers.arxiv_2610_35613.UftSmcParams.finite_time_origin_of_equivSlidingFilippov`,
  `Papers.arxiv_2610_35613.UftSmcParams.finite_time_origin_of_equivSlidingDynamics`,
  `Papers.arxiv_2610_35613.UftSmcParams.finite_time_origin_of_slidingSurface_eq_zero`,
  `Papers.arxiv_2610_35613.UftSmcParams.channel_finite_time_zero_of_equivSlidingFilippov`,
  `Papers.arxiv_2610_35613.UftSmcParams.channel_finite_time_zero_of_equivSlidingDynamics`,
  `Papers.arxiv_2610_35613.UftSmcParams.exists_equivSliding_trajectory`

## Source correspondence

- Section 3.2 (`\eqref{SS}`, `\eqref{sdot}`, `\eqref{SD}`, `\eqref{lya1}`,
  `\eqref{31}`, Remark 1): `UftSmcParams`, `slidingRateMag`, `slidingIntegrand`, `slidingSurface`,
  `ae_deriv_slidingSurface`, `equivSlidingField`, `equivSlidingFilippovSet`,
  `ae_deriv_eq_equivSlidingField_on_manifold`, `stateLyapunovV1`,
  `finite_time_origin_of_equivSlidingFilippov`, `finite_time_origin_of_equivSlidingDynamics`,
  `finite_time_origin_of_slidingSurface_eq_zero`, `exists_equivSliding_trajectory`.
- Section 4 (`\eqref{eq:Psi_q}`) and Section 4.3 (componentwise sliding settling bound):
  `statePower`, `statePower_eq_abs_rpow_add_scalarSgn`, `continuous_statePower`,
  `channel_finite_time_zero_of_equivSlidingFilippov`,
  `channel_finite_time_zero_of_equivSlidingDynamics`.
- Section 6.1 (GCN-optimized UFT-SMC simulation parameters): `sectionSixParams`,
  `sectionSixParams_gamma3_le_gamma6`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2610_35613

/-! ## 1. State-Dependent Power Nonlinearity and Exponent Switching -/

/-- State-dependent power nonlinearity $\Psi_r(s)$ switching smoothly at zero between $|s|^{r + 1}$
for $s > 0$, $0$ at $s = 0$, and $|s|^{r - 1}$ for $s < 0$. -/
noncomputable def statePower (r s : ℝ) : ℝ :=
  if 0 < s then |s| ^ (r + 1) else if s < 0 then |s| ^ (r - 1) else 0

/-- Definitional formula for `statePower`. -/
theorem statePower_def (r s : ℝ) :
    statePower r s = if 0 < s then |s| ^ (r + 1) else if s < 0 then |s| ^ (r - 1) else 0 := by rfl

/-- `statePower` vanishes at zero for every exponent parameter `r`. -/
@[simp, grind =]
theorem statePower_zero (r : ℝ) : statePower r 0 = 0 := by
  simp [statePower_def]

/-- Positive-branch evaluation `statePower r s = |s| ^ (r + 1)` when `0 < s`. -/
theorem statePower_of_pos (r : ℝ) {s : ℝ} (hs : 0 < s) :
    statePower r s = |s| ^ (r + 1) := by
  rw [statePower_def, ite_eq_left hs]

/-- Negative-branch evaluation `statePower r s = |s| ^ (r - 1)` when `s < 0`. -/
theorem statePower_of_neg (r : ℝ) {s : ℝ} (hs : s < 0) :
    statePower r s = |s| ^ (r - 1) := by
  rw [statePower_def, ite_eq_right (not_lt.mpr hs.le), ite_eq_left hs]

/-- Whenever `0 < r`, `statePower r s` coincides everywhere on `ℝ` (including at `s = 0`) with the
state-dependent power `|s| ^ (r + ODE.scalarSgn s)`. -/
@[simp, grind =]
theorem statePower_eq_abs_rpow_add_scalarSgn {r : ℝ} (hr : 0 < r) (s : ℝ) :
    statePower r s = |s| ^ (r + ODE.scalarSgn s) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [statePower_of_neg r hs, ODE.scalarSgn_of_neg hs, ← sub_eq_add_neg]
  · rw [statePower_zero, abs_zero, ODE.scalarSgn_zero, add_zero, Real.zero_rpow hr.ne']
  · rw [statePower_of_pos r hs, ODE.scalarSgn_of_pos hs]

/-- Upper exponent regime: if `1 < r`, then the positive-branch exponent satisfies `2 < r + 1`. -/
theorem two_lt_add_one_of_one_lt {r : ℝ} (hr : 1 < r) : 2 < r + 1 := by
  linarith

/-- Lower exponent regime: if `r ∈ Set.Ioo 1 2`, then the negative-branch exponent satisfies
`r - 1 ∈ Set.Ioo 0 1`. -/
theorem sub_one_mem_Ioo_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo 1 2) :
    r - 1 ∈ Set.Ioo 0 1 :=
  ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- `statePower r s` is nonnegative for all `r, s : ℝ`. -/
theorem statePower_nonneg (r s : ℝ) : 0 ≤ statePower r s := by
  rw [statePower_def]
  split_ifs
  · exact Real.rpow_nonneg (abs_nonneg s) (r + 1)
  · exact Real.rpow_nonneg (abs_nonneg s) (r - 1)
  · exact le_rfl

/-- `statePower r s` is strictly positive whenever `s ≠ 0`. -/
theorem statePower_pos_of_ne_zero (r : ℝ) {s : ℝ} (hs : s ≠ 0) :
    0 < statePower r s := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · rw [statePower_of_neg r hneg]
    exact Real.rpow_pos_of_pos (abs_pos.mpr hs) (r - 1)
  · rw [statePower_of_pos r hpos]
    exact Real.rpow_pos_of_pos (abs_pos.mpr hs) (r + 1)

/-- `statePower r s` vanishes if and only if `s = 0`. -/
@[simp, grind =]
theorem statePower_eq_zero_iff (r s : ℝ) : statePower r s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ statePower_zero r⟩
  by_contra hs
  exact (statePower_pos_of_ne_zero r hs).ne' h

/-- Explicit upper bound `statePower r s ≤ R ^ (r + 1) + R ^ (r - 1)` when `1 ≤ r` and
`|s| ≤ R`. -/
theorem statePower_le_of_abs_le {r s R : ℝ} (hr : 1 ≤ r) (hs : |s| ≤ R) :
    statePower r s ≤ R ^ (r + 1) + R ^ (r - 1) := by
  have hR : 0 ≤ R := (abs_nonneg s).trans hs
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · rw [statePower_of_neg r hneg]
    have h1 : |s| ^ (r - 1) ≤ R ^ (r - 1) :=
      Real.rpow_le_rpow (abs_nonneg s) hs (by linarith)
    linarith [Real.rpow_nonneg hR (r + 1)]
  · rw [statePower_zero]
    exact add_nonneg (Real.rpow_nonneg hR (r + 1)) (Real.rpow_nonneg hR (r - 1))
  · rw [statePower_of_pos r hpos]
    have h1 : |s| ^ (r + 1) ≤ R ^ (r + 1) :=
      Real.rpow_le_rpow (abs_nonneg s) hs (by linarith)
    linarith [Real.rpow_nonneg hR (r - 1)]

/-- For `1 < r`, `statePower r` is globally continuous on `ℝ`, confirming the absence of
negative-power singularities at the origin. -/
theorem continuous_statePower {r : ℝ} (hr : 1 < r) : Continuous (statePower r) := by
  rw [← continuousOn_univ]
  have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ici 0 := by
    ext s; simp
  rw [hunion]
  have hneg_cont : ContinuousOn (fun s : ℝ ↦ |s| ^ (r - 1)) (Set.Iic 0) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  have hpos_cont : ContinuousOn (fun s : ℝ ↦ |s| ^ (r + 1)) (Set.Ici 0) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  refine ContinuousOn.union_of_isClosed (hneg_cont.congr fun s hs ↦ ?_)
    (hpos_cont.congr fun s hs ↦ ?_) isClosed_Iic isClosed_Ici
  · rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hlt
    · simp [Real.zero_rpow (show r - 1 ≠ 0 by linarith)]
    · exact statePower_of_neg r hlt
  · rcases eq_or_lt_of_le (mem_Ici.mp hs) with hzero | hgt
    · subst hzero; simp [Real.zero_rpow (show r + 1 ≠ 0 by linarith)]
    · exact statePower_of_pos r hgt

/-! ## 2. UFT-SMC Design Parameters and Optimized Benchmark -/

/-- Admissible design parameters of the Unified Flexible Terminal Sliding-Mode Controller
(UFT-SMC), comprising fractional exponents `omega, beta ∈ (0, 1)`, state-dependent base exponents
`p, q ∈ (1, 2)`, positive surface/reaching gains `gamma1`–`gamma6`, and channel weights
`mu i > 1`. -/
@[ext]
structure UftSmcParams where
  /-- Sublinear state-convergence exponent $\omega \in (0, 1)$. -/
  omega : ℝ
  /-- State-dependent surface base exponent $p \in (1, 2)$. -/
  p : ℝ
  /-- Sublinear reaching exponent $\beta \in (0, 1)$. -/
  beta : ℝ
  /-- State-dependent reaching base exponent $q \in (1, 2)$. -/
  q : ℝ
  /-- Sublinear sliding-surface gain $\gamma_1 > 0$. -/
  gamma1 : ℝ
  /-- Variable-exponent sliding-surface gain $\gamma_2 > 0$. -/
  gamma2 : ℝ
  /-- Discontinuous sliding-surface gain $\gamma_3 > 0$. -/
  gamma3 : ℝ
  /-- Sublinear reaching gain $\gamma_4 > 0$. -/
  gamma4 : ℝ
  /-- Variable-exponent reaching gain $\gamma_5 > 0$. -/
  gamma5 : ℝ
  /-- Robust discontinuous reaching gain $\gamma_6 > 0$. -/
  gamma6 : ℝ
  /-- Channelwise linear sliding-surface weights $\mu_i > 1$ for $i \in \{0, 1, 2\}$. -/
  mu : Fin 3 → ℝ
  /-- Strict positivity $0 < \omega$. -/
  omega_pos : 0 < omega
  /-- Upper fractional bound $\omega < 1$. -/
  omega_lt_one : omega < 1
  /-- Lower switching bound $1 < p$. -/
  one_lt_p : 1 < p
  /-- Upper switching bound $p < 2$. -/
  p_lt_two : p < 2
  /-- Strict positivity $0 < \beta$. -/
  beta_pos : 0 < beta
  /-- Upper fractional bound $\beta < 1$. -/
  beta_lt_one : beta < 1
  /-- Lower switching bound $1 < q$. -/
  one_lt_q : 1 < q
  /-- Upper switching bound $q < 2$. -/
  q_lt_two : q < 2
  /-- Strict positivity $0 < \gamma_1$. -/
  gamma1_pos : 0 < gamma1
  /-- Strict positivity $0 < \gamma_2$. -/
  gamma2_pos : 0 < gamma2
  /-- Strict positivity $0 < \gamma_3$. -/
  gamma3_pos : 0 < gamma3
  /-- Strict positivity $0 < \gamma_4$. -/
  gamma4_pos : 0 < gamma4
  /-- Strict positivity $0 < \gamma_5$. -/
  gamma5_pos : 0 < gamma5
  /-- Strict positivity $0 < \gamma_6$. -/
  gamma6_pos : 0 < gamma6
  /-- Channelwise dominance $1 < \mu_i$ ensuring nonsingular sliding denominators. -/
  one_lt_mu : ∀ i, 1 < mu i

namespace UftSmcParams

/-- Strict positivity `0 < P.p`. -/
theorem p_pos (P : UftSmcParams) : 0 < P.p :=
  zero_lt_one.trans P.one_lt_p

/-- Strict positivity `0 < P.q`. -/
theorem q_pos (P : UftSmcParams) : 0 < P.q :=
  zero_lt_one.trans P.one_lt_q

/-- Interval membership `P.p ∈ Set.Ioo 1 2`. -/
theorem p_mem_Ioo (P : UftSmcParams) : P.p ∈ Set.Ioo 1 2 :=
  ⟨P.one_lt_p, P.p_lt_two⟩

/-- Interval membership `P.q ∈ Set.Ioo 1 2`. -/
theorem q_mem_Ioo (P : UftSmcParams) : P.q ∈ Set.Ioo 1 2 :=
  ⟨P.one_lt_q, P.q_lt_two⟩

/-- Strict positivity `0 < 1 - P.omega`. -/
theorem one_sub_omega_pos (P : UftSmcParams) : 0 < 1 - P.omega :=
  sub_pos.mpr P.omega_lt_one

/-- Strict positivity `0 < 1 - P.beta`. -/
theorem one_sub_beta_pos (P : UftSmcParams) : 0 < 1 - P.beta :=
  sub_pos.mpr P.beta_lt_one

/-- Strict positivity `0 < P.mu i` for each channel `i`. -/
theorem mu_pos (P : UftSmcParams) (i : Fin 3) : 0 < P.mu i :=
  zero_lt_one.trans (P.one_lt_mu i)

/-- Strict positivity `0 < P.mu i - 1` of the lower sliding-denominator margin. -/
theorem mu_sub_one_pos (P : UftSmcParams) (i : Fin 3) : 0 < P.mu i - 1 :=
  sub_pos.mpr (P.one_lt_mu i)

/-- Uniform upper sliding-denominator constant $\bar{\mu} = \max_{i} (\mu_i + 1)$. -/
def muBar (P : UftSmcParams) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ P.mu i + 1)

/-- Definitional formula for `muBar`. -/
theorem muBar_def (P : UftSmcParams) :
    P.muBar = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ P.mu i + 1) := by rfl

/-- Each channel bound `P.mu i + 1` is at most `P.muBar`. -/
theorem mu_add_one_le_muBar (P : UftSmcParams) (i : Fin 3) :
    P.mu i + 1 ≤ P.muBar :=
  Finset.le_sup' (fun j ↦ P.mu j + 1) (Finset.mem_univ i)

/-- Lower bound `P.mu i - 1 ≤ ν + P.mu i` for every Filippov sign selection
`ν ∈ ODE.setValuedSgn xi`. -/
theorem mu_sub_one_le_add_of_mem_setValuedSgn (P : UftSmcParams) (i : Fin 3) {xi ν : ℝ}
    (hν : ν ∈ ODE.setValuedSgn xi) :
    P.mu i - 1 ≤ ν + P.mu i := by
  have h1 := (abs_le.mp (ODE.mem_setValuedSgn_iff.mp hν).1).1
  linarith

/-- Strict positivity `0 < ν + P.mu i` for every `ν ∈ ODE.setValuedSgn xi`. -/
theorem add_mu_pos_of_mem_setValuedSgn (P : UftSmcParams) (i : Fin 3) {xi ν : ℝ}
    (hν : ν ∈ ODE.setValuedSgn xi) :
    0 < ν + P.mu i :=
  (P.mu_sub_one_pos i).trans_le (P.mu_sub_one_le_add_of_mem_setValuedSgn i hν)

/-- Channelwise upper bound `ν + P.mu i ≤ P.mu i + 1` for every `ν ∈ ODE.setValuedSgn xi`. -/
theorem add_mu_le_mu_add_one_of_mem_setValuedSgn (P : UftSmcParams) (i : Fin 3) {xi ν : ℝ}
    (hν : ν ∈ ODE.setValuedSgn xi) :
    ν + P.mu i ≤ P.mu i + 1 := by
  have h2 := (abs_le.mp (ODE.mem_setValuedSgn_iff.mp hν).1).2
  linarith

/-- Uniform upper bound `ν + P.mu i ≤ P.muBar` for every `ν ∈ ODE.setValuedSgn xi`. -/
theorem add_mu_le_muBar_of_mem_setValuedSgn (P : UftSmcParams) (i : Fin 3) {xi ν : ℝ}
    (hν : ν ∈ ODE.setValuedSgn xi) :
    ν + P.mu i ≤ P.muBar :=
  (P.add_mu_le_mu_add_one_of_mem_setValuedSgn i hν).trans (P.mu_add_one_le_muBar i)

/-- Strict positivity `0 < ODE.scalarSgn xi + P.mu i` of the single-valued sliding denominator. -/
theorem scalarSgn_add_mu_pos (P : UftSmcParams) (i : Fin 3) (xi : ℝ) :
    0 < ODE.scalarSgn xi + P.mu i :=
  P.add_mu_pos_of_mem_setValuedSgn i (ODE.scalarSgn_mem_setValuedSgn xi)

/-- Channelwise upper bound `ODE.scalarSgn xi + P.mu i ≤ P.mu i + 1`. -/
theorem scalarSgn_add_mu_le_mu_add_one (P : UftSmcParams) (i : Fin 3) (xi : ℝ) :
    ODE.scalarSgn xi + P.mu i ≤ P.mu i + 1 :=
  P.add_mu_le_mu_add_one_of_mem_setValuedSgn i (ODE.scalarSgn_mem_setValuedSgn xi)

/-- Uniform upper bound `ODE.scalarSgn xi + P.mu i ≤ P.muBar`. -/
theorem scalarSgn_add_mu_le_muBar (P : UftSmcParams) (i : Fin 3) (xi : ℝ) :
    ODE.scalarSgn xi + P.mu i ≤ P.muBar :=
  P.add_mu_le_muBar_of_mem_setValuedSgn i (ODE.scalarSgn_mem_setValuedSgn xi)

/-- Since `1 < P.mu i` for each channel, `2 < P.muBar`. -/
theorem two_lt_muBar (P : UftSmcParams) : 2 < P.muBar :=
  (by linarith [P.one_lt_mu 0] : 2 < P.mu 0 + 1).trans_le (P.mu_add_one_le_muBar 0)

/-- Strict positivity `0 < P.muBar`. -/
theorem muBar_pos (P : UftSmcParams) : 0 < P.muBar := by
  linarith [P.two_lt_muBar]

end UftSmcParams

/-- GCN-actor-critic optimized UFT-SMC benchmark parameter set for the chaotic Chua circuit
($\omega = \beta = 0.8$, $p = 1.65$, $q = 1.87$, $\gamma_1 = 2.43$, $\gamma_2 = 1.9$,
$\gamma_3 = 2.46$, $\gamma_4 = 1.72$, $\gamma_5 = 3.11$, $\gamma_6 = 2.77$, and
$\mu_1 = \mu_2 = \mu_3 = 1.4$). -/
noncomputable def sectionSixParams : UftSmcParams where
  omega := 4 / 5
  p := 33 / 20
  beta := 4 / 5
  q := 187 / 100
  gamma1 := 243 / 100
  gamma2 := 19 / 10
  gamma3 := 246 / 100
  gamma4 := 172 / 100
  gamma5 := 311 / 100
  gamma6 := 277 / 100
  mu := ![7 / 5, 7 / 5, 7 / 5]
  omega_pos := by norm_num
  omega_lt_one := by norm_num
  one_lt_p := by norm_num
  p_lt_two := by norm_num
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  one_lt_q := by norm_num
  q_lt_two := by norm_num
  gamma1_pos := by norm_num
  gamma2_pos := by norm_num
  gamma3_pos := by norm_num
  gamma4_pos := by norm_num
  gamma5_pos := by norm_num
  gamma6_pos := by norm_num
  one_lt_mu := fun i ↦ by fin_cases i <;> norm_num

/-- Definitional formula for `sectionSixParams`. -/
theorem sectionSixParams_def :
    sectionSixParams =
      { omega := 4 / 5, p := 33 / 20, beta := 4 / 5, q := 187 / 100,
        gamma1 := 243 / 100, gamma2 := 19 / 10, gamma3 := 246 / 100,
        gamma4 := 172 / 100, gamma5 := 311 / 100, gamma6 := 277 / 100,
        mu := ![7 / 5, 7 / 5, 7 / 5],
        omega_pos := by norm_num, omega_lt_one := by norm_num,
        one_lt_p := by norm_num, p_lt_two := by norm_num,
        beta_pos := by norm_num, beta_lt_one := by norm_num,
        one_lt_q := by norm_num, q_lt_two := by norm_num,
        gamma1_pos := by norm_num, gamma2_pos := by norm_num, gamma3_pos := by norm_num,
        gamma4_pos := by norm_num, gamma5_pos := by norm_num, gamma6_pos := by norm_num,
        one_lt_mu := fun i ↦ by fin_cases i <;> norm_num } := by rfl

/-- Exponent `omega` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_omega : sectionSixParams.omega = 4 / 5 := by rfl

/-- Exponent `p` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_p : sectionSixParams.p = 33 / 20 := by rfl

/-- Exponent `beta` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_beta : sectionSixParams.beta = 4 / 5 := by rfl

/-- Exponent `q` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_q : sectionSixParams.q = 187 / 100 := by rfl

/-- Gain `gamma1` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_gamma1 : sectionSixParams.gamma1 = 243 / 100 := by rfl

/-- Gain `gamma2` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_gamma2 : sectionSixParams.gamma2 = 19 / 10 := by rfl

/-- Gain `gamma3` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_gamma3 : sectionSixParams.gamma3 = 246 / 100 := by rfl

/-- Gain `gamma4` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_gamma4 : sectionSixParams.gamma4 = 172 / 100 := by rfl

/-- Gain `gamma5` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_gamma5 : sectionSixParams.gamma5 = 311 / 100 := by rfl

/-- Gain `gamma6` of `sectionSixParams`. -/
@[simp, grind =]
theorem sectionSixParams_gamma6 : sectionSixParams.gamma6 = 277 / 100 := by rfl

/-- Weight vector `mu` of `sectionSixParams`. -/
theorem sectionSixParams_mu : sectionSixParams.mu = ![7 / 5, 7 / 5, 7 / 5] := by rfl

/-- Channelwise weight `sectionSixParams.mu i = 7 / 5`. -/
@[simp, grind =]
theorem sectionSixParams_mu_apply (i : Fin 3) : sectionSixParams.mu i = 7 / 5 := by
  fin_cases i <;> rfl

/-- Uniform upper denominator constant `sectionSixParams.muBar = 12 / 5`. -/
@[simp, grind =]
theorem sectionSixParams_muBar : sectionSixParams.muBar = 12 / 5 := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · simp; norm_num
  · exact (by simp; norm_num : (12 / 5 : ℝ) ≤ sectionSixParams.mu 0 + 1).trans
      (sectionSixParams.mu_add_one_le_muBar 0)

/-- The optimized benchmark gains satisfy `sectionSixParams.gamma3 ≤ sectionSixParams.gamma6`. -/
theorem sectionSixParams_gamma3_le_gamma6 :
    sectionSixParams.gamma3 ≤ sectionSixParams.gamma6 := by
  simp; norm_num

/-! ## 3. Integral Terminal Sliding Surface and Equivalent Sliding Dynamics -/

/-- Helper: Borel measurability of `ODE.scalarSgn`. -/
private theorem measurable_scalarSgn : Measurable ODE.scalarSgn := by
  rw [funext ODE.scalarSgn_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

namespace UftSmcParams

/-- Positive nonlinear rate magnitude
$\gamma_1 |\xi|^\omega + \gamma_2 |\xi|^{p + \mathrm{sgn}(\xi)} + \gamma_3$ governing the integral
sliding surface. -/
noncomputable def slidingRateMag (P : UftSmcParams) (xi : ℝ) : ℝ :=
  P.gamma1 * |xi| ^ P.omega + P.gamma2 * |xi| ^ (P.p + ODE.scalarSgn xi) + P.gamma3

/-- Definitional formula for `slidingRateMag`. -/
theorem slidingRateMag_def (P : UftSmcParams) (xi : ℝ) :
    P.slidingRateMag xi =
      P.gamma1 * |xi| ^ P.omega + P.gamma2 * |xi| ^ (P.p + ODE.scalarSgn xi) + P.gamma3 := by rfl

/-- Representation of `slidingRateMag` via the singularity-free nonlinearity `statePower P.p`. -/
theorem slidingRateMag_eq_statePower (P : UftSmcParams) (xi : ℝ) :
    P.slidingRateMag xi =
      P.gamma1 * |xi| ^ P.omega + P.gamma2 * statePower P.p xi + P.gamma3 := by
  rw [slidingRateMag_def, statePower_eq_abs_rpow_add_scalarSgn P.p_pos]

/-- Evaluation of `slidingRateMag` at zero equals `P.gamma3`. -/
@[simp, grind =]
theorem slidingRateMag_zero (P : UftSmcParams) : P.slidingRateMag 0 = P.gamma3 := by
  rw [slidingRateMag_eq_statePower, abs_zero, Real.zero_rpow P.omega_pos.ne', statePower_zero]
  ring

/-- Global continuity of `P.slidingRateMag` on `ℝ`. -/
theorem continuous_slidingRateMag (P : UftSmcParams) : Continuous P.slidingRateMag := by
  rw [funext P.slidingRateMag_eq_statePower]
  exact ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr P.omega_pos.le)).add
    (continuous_const.mul (continuous_statePower P.one_lt_p))).add continuous_const

/-- Lower bound `P.gamma3 ≤ P.slidingRateMag xi` for all `xi : ℝ`. -/
theorem gamma3_le_slidingRateMag (P : UftSmcParams) (xi : ℝ) :
    P.gamma3 ≤ P.slidingRateMag xi := by
  rw [slidingRateMag_def]
  have h1 : 0 ≤ P.gamma1 * |xi| ^ P.omega :=
    mul_nonneg P.gamma1_pos.le (Real.rpow_nonneg (abs_nonneg xi) P.omega)
  have h2 : 0 ≤ P.gamma2 * |xi| ^ (P.p + ODE.scalarSgn xi) :=
    mul_nonneg P.gamma2_pos.le (Real.rpow_nonneg (abs_nonneg xi) _)
  linarith

/-- Lower fractional-power bound `P.gamma1 * |xi| ^ P.omega ≤ P.slidingRateMag xi`. -/
theorem gamma1_mul_rpow_le_slidingRateMag (P : UftSmcParams) (xi : ℝ) :
    P.gamma1 * |xi| ^ P.omega ≤ P.slidingRateMag xi := by
  rw [slidingRateMag_def]
  have h2 : 0 ≤ P.gamma2 * |xi| ^ (P.p + ODE.scalarSgn xi) :=
    mul_nonneg P.gamma2_pos.le (Real.rpow_nonneg (abs_nonneg xi) _)
  linarith [P.gamma3_pos]

/-- Strict positivity `0 < P.slidingRateMag xi` for all `xi : ℝ`. -/
theorem slidingRateMag_pos (P : UftSmcParams) (xi : ℝ) : 0 < P.slidingRateMag xi :=
  P.gamma3_pos.trans_le (P.gamma3_le_slidingRateMag xi)

/-- Explicit upper bound on `P.slidingRateMag xi` over compact symmetric intervals `|xi| ≤ R`. -/
theorem slidingRateMag_le_of_abs_le (P : UftSmcParams) {xi R : ℝ} (hxi : |xi| ≤ R) :
    P.slidingRateMag xi ≤
      P.gamma1 * R ^ P.omega + P.gamma2 * (R ^ (P.p + 1) + R ^ (P.p - 1)) + P.gamma3 := by
  rw [slidingRateMag_eq_statePower]
  have h1 : |xi| ^ P.omega ≤ R ^ P.omega :=
    Real.rpow_le_rpow (abs_nonneg xi) hxi P.omega_pos.le
  have h2 : statePower P.p xi ≤ R ^ (P.p + 1) + R ^ (P.p - 1) :=
    statePower_le_of_abs_le P.one_lt_p.le hxi
  nlinarith [P.gamma1_pos, P.gamma2_pos]

/-- Signed integrand
$\bigl(\gamma_1 |\xi|^\omega + \gamma_2 |\xi|^{p + \mathrm{sgn}(\xi)} + \gamma_3\bigr)
\mathrm{sgn}(\xi)$ inside the integral sliding surface. -/
noncomputable def slidingIntegrand (P : UftSmcParams) (xi : ℝ) : ℝ :=
  P.slidingRateMag xi * ODE.scalarSgn xi

/-- Definitional formula for `slidingIntegrand`. -/
theorem slidingIntegrand_def (P : UftSmcParams) (xi : ℝ) :
    P.slidingIntegrand xi = P.slidingRateMag xi * ODE.scalarSgn xi := by rfl

/-- `slidingIntegrand` vanishes at zero. -/
@[simp, grind =]
theorem slidingIntegrand_zero (P : UftSmcParams) : P.slidingIntegrand 0 = 0 := by
  simp [slidingIntegrand_def]

/-- Positive-branch evaluation of `slidingIntegrand`. -/
theorem slidingIntegrand_of_pos (P : UftSmcParams) {xi : ℝ} (hxi : 0 < xi) :
    P.slidingIntegrand xi = P.slidingRateMag xi := by
  rw [slidingIntegrand_def, ODE.scalarSgn_of_pos hxi, mul_one]

/-- Negative-branch evaluation of `slidingIntegrand`. -/
theorem slidingIntegrand_of_neg (P : UftSmcParams) {xi : ℝ} (hxi : xi < 0) :
    P.slidingIntegrand xi = -P.slidingRateMag xi := by
  rw [slidingIntegrand_def, ODE.scalarSgn_of_neg hxi, mul_neg_one]

/-- Borel measurability of `P.slidingIntegrand`. -/
theorem measurable_slidingIntegrand (P : UftSmcParams) : Measurable P.slidingIntegrand :=
  P.continuous_slidingRateMag.measurable.mul measurable_scalarSgn

/-- Sign-pairing identity for `P.slidingIntegrand`: multiplying by `ODE.scalarSgn xi` recovers
`P.slidingRateMag xi` away from `xi = 0` and `0` at `xi = 0`. -/
theorem mul_slidingIntegrand_eq (P : UftSmcParams) (xi : ℝ) :
    ODE.scalarSgn xi * P.slidingIntegrand xi =
      if xi = 0 then 0 else P.slidingRateMag xi := by
  rcases lt_trichotomy xi 0 with hneg | rfl | hpos
  · rw [ite_eq_right hneg.ne, ODE.scalarSgn_of_neg hneg, P.slidingIntegrand_of_neg hneg]; ring
  · simp
  · rw [ite_eq_right hpos.ne', ODE.scalarSgn_of_pos hpos, P.slidingIntegrand_of_pos hpos, one_mul]

/-- Pointwise magnitude bound `|P.slidingIntegrand xi| ≤ P.slidingRateMag xi`. -/
theorem abs_slidingIntegrand_le_slidingRateMag (P : UftSmcParams) (xi : ℝ) :
    |P.slidingIntegrand xi| ≤ P.slidingRateMag xi := by
  rw [slidingIntegrand_def, abs_mul, abs_of_pos (P.slidingRateMag_pos xi)]
  exact mul_le_of_le_one_right (P.slidingRateMag_pos xi).le (ODE.abs_scalarSgn_le_one xi)

/-- Explicit uniform magnitude bound on `P.slidingIntegrand xi` over `|xi| ≤ R`. -/
theorem abs_slidingIntegrand_le_of_abs_le (P : UftSmcParams) {xi R : ℝ} (hxi : |xi| ≤ R) :
    |P.slidingIntegrand xi| ≤
      P.gamma1 * R ^ P.omega + P.gamma2 * (R ^ (P.p + 1) + R ^ (P.p - 1)) + P.gamma3 :=
  (P.abs_slidingIntegrand_le_slidingRateMag xi).trans (P.slidingRateMag_le_of_abs_le hxi)

/-- Composing `P.slidingIntegrand` with any curve continuous on `Set.uIcc a b` produces an
interval-integrable function on `a..b`. -/
theorem intervalIntegrable_slidingIntegrand_comp (P : UftSmcParams) {z : ℝ → ℝ} {a b : ℝ}
    (hz : ContinuousOn z (Set.uIcc a b)) :
    IntervalIntegrable (fun τ ↦ P.slidingIntegrand (z τ)) volume a b := by
  obtain ⟨R, hR⟩ := isCompact_uIcc.bddAbove_image (continuous_abs.comp_continuousOn hz)
  let M : ℝ := P.gamma1 * R ^ P.omega + P.gamma2 * (R ^ (P.p + 1) + R ^ (P.p - 1)) + P.gamma3
  have hmeas : AEStronglyMeasurable (fun τ ↦ P.slidingIntegrand (z τ))
      (volume.restrict (Set.uIcc a b)) :=
    (P.measurable_slidingIntegrand.comp_aemeasurable
      (hz.aemeasurable measurableSet_uIcc)).aestronglyMeasurable
  have hint_uIcc : IntegrableOn (fun τ ↦ P.slidingIntegrand (z τ)) (Set.uIcc a b) volume := by
    have hfin : volume (Set.uIcc a b) ≠ ⊤ := CompactIccSpace.isCompact_Icc.measure_lt_top.ne
    refine (integrableOn_const (C := M) (hs := hfin)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with τ hτ
    rw [Real.norm_eq_abs]
    exact P.abs_slidingIntegrand_le_of_abs_le (hR ⟨τ, hτ, rfl⟩)
  exact intervalIntegrable_iff.mpr (hint_uIcc.mono_set Set.uIoc_subset_uIcc)

/-- Coordinatewise integral terminal sliding surface
$s_i(t) = |x_i(t)| + \mu_i x_i(t) + \int_0^t \mathrm{slidingIntegrand}(x_i(\tau))\,d\tau$. -/
noncomputable def slidingSurface (P : UftSmcParams)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) : ℝ :=
  |x t i| + P.mu i * x t i + ∫ τ in (0 : ℝ)..t, P.slidingIntegrand (x τ i)

/-- Definitional formula for `slidingSurface`. -/
theorem slidingSurface_def (P : UftSmcParams)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    P.slidingSurface x i t =
      |x t i| + P.mu i * x t i + ∫ τ in (0 : ℝ)..t, P.slidingIntegrand (x τ i) := by rfl

/-- Initial value `P.slidingSurface x i 0 = |x 0 i| + P.mu i * x 0 i` at `t = 0`. -/
@[simp, grind =]
theorem slidingSurface_zero_time (P : UftSmcParams)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    P.slidingSurface x i 0 = |x 0 i| + P.mu i * x 0 i := by
  simp [slidingSurface_def]

/-- If channel `x · i` is absolutely continuous on `[0, b]` and `0 ≤ a ≤ b`, then the sliding
variable `P.slidingSurface x i` is absolutely continuous on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_slidingSurface (P : UftSmcParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin 3} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hxi : ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 b) :
    ODE.IsAbsolutelyContinuousOn (P.slidingSurface x i) a b := by
  have hb : 0 ≤ b := ha.trans hab
  have habs : ODE.IsAbsolutelyContinuousOn (fun τ ↦ |x τ i|) 0 b :=
    isAbsolutelyContinuousOn_abs hb hxi
  have hlin : ODE.IsAbsolutelyContinuousOn (fun τ ↦ P.mu i * x τ i) 0 b :=
    ODE.isAbsolutelyContinuousOn_smul (P.mu i) hxi
  have hv_int : IntervalIntegrable (fun τ ↦ P.slidingIntegrand (x τ i)) volume 0 b :=
    P.intervalIntegrable_slidingIntegrand_comp (by rw [uIcc_of_le hb]; exact hxi.continuousOn hb)
  have hint_ac : ODE.IsAbsolutelyContinuousOn
      (fun t ↦ ∫ τ in (0 : ℝ)..t, P.slidingIntegrand (x τ i)) 0 b :=
    ⟨fun τ ↦ P.slidingIntegrand (x τ i), hv_int, fun t _ ↦ by simp⟩
  exact (ODE.isAbsolutelyContinuousOn_add (ODE.isAbsolutelyContinuousOn_add habs hlin)
    hint_ac).mono ha hab le_rfl

/-- Almost-everywhere `HasDerivAt` formula for `P.slidingSurface x i` on `Set.Icc a b`
(`0 ≤ a ≤ b`) along an absolutely continuous state channel `x · i`. -/
theorem ae_hasDerivAt_slidingSurface (P : UftSmcParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin 3} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hxi : ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 b) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      HasDerivAt (P.slidingSurface x i)
        ((ODE.scalarSgn (x t i) + P.mu i) * deriv (fun τ ↦ x τ i) t +
          P.slidingIntegrand (x t i)) t := by
  have hb : 0 ≤ b := ha.trans hab
  have hv_int : IntervalIntegrable (fun τ ↦ P.slidingIntegrand (x τ i)) volume 0 b :=
    P.intervalIntegrable_slidingIntegrand_comp (by rw [uIcc_of_le hb]; exact hxi.continuousOn hb)
  have hae_int : ∀ᵐ t ∂volume.restrict (Set.Icc 0 b),
      HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, P.slidingIntegrand (x τ i))
        (P.slidingIntegrand (x t i)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hv_int.ae_hasDerivAt_integral] with t ht htmem
    exact ht (uIcc_of_le hb ▸ htmem) 0 left_mem_uIcc
  have hae_0b : ∀ᵐ t ∂volume.restrict (Set.Icc 0 b),
      HasDerivAt (P.slidingSurface x i)
        ((ODE.scalarSgn (x t i) + P.mu i) * deriv (fun τ ↦ x τ i) t +
          P.slidingIntegrand (x t i)) t := by
    filter_upwards [hxi.ae_hasDerivAt_deriv hb, ae_deriv_abs_eq_scalarSgn_mul hb hxi, hae_int]
      with t hd_xi ⟨_, hd_abs, _⟩ hd_int
    exact ((hd_abs.add (hd_xi.const_mul (P.mu i))).add hd_int).congr_deriv (by ring)
  exact ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ha le_rfl) hae_0b

/-- Almost-everywhere time-derivative formula for `P.slidingSurface x i` on `Set.Icc a b`
(`0 ≤ a ≤ b`) along an absolutely continuous state channel `x · i`:
`deriv (P.slidingSurface x i) t = (ODE.scalarSgn (x t i) + P.mu i) * deriv (x · i) t +
P.slidingIntegrand (x t i)`. -/
theorem ae_deriv_slidingSurface (P : UftSmcParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin 3} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hxi : ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 b) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      deriv (P.slidingSurface x i) t =
        (ODE.scalarSgn (x t i) + P.mu i) * deriv (fun τ ↦ x τ i) t +
          P.slidingIntegrand (x t i) := by
  filter_upwards [P.ae_hasDerivAt_slidingSurface ha hab hxi] with t hdt
  exact hdt.deriv

/-- Single-valued equivalent sliding vector field
$-\mathrm{slidingIntegrand}(\xi) / (\mathrm{sgn}(\xi) + \mu_i)$ governing channel $i$ on the
sliding manifold $s_i = 0$. -/
noncomputable def equivSlidingField (P : UftSmcParams) (i : Fin 3) (xi : ℝ) : ℝ :=
  -P.slidingIntegrand xi / (ODE.scalarSgn xi + P.mu i)

/-- Definitional formula for `equivSlidingField`. -/
theorem equivSlidingField_def (P : UftSmcParams) (i : Fin 3) (xi : ℝ) :
    P.equivSlidingField i xi = -P.slidingIntegrand xi / (ODE.scalarSgn xi + P.mu i) := by rfl

/-- `equivSlidingField` vanishes at the equilibrium `xi = 0`. -/
@[simp, grind =]
theorem equivSlidingField_zero (P : UftSmcParams) (i : Fin 3) :
    P.equivSlidingField i 0 = 0 := by
  simp [equivSlidingField_def]

/-- Positive-branch evaluation of `equivSlidingField`. -/
theorem equivSlidingField_of_pos (P : UftSmcParams) (i : Fin 3) {xi : ℝ} (hxi : 0 < xi) :
    P.equivSlidingField i xi = -P.slidingRateMag xi / (1 + P.mu i) := by
  rw [equivSlidingField_def, P.slidingIntegrand_of_pos hxi, ODE.scalarSgn_of_pos hxi]

/-- Negative-branch evaluation of `equivSlidingField`. -/
theorem equivSlidingField_of_neg (P : UftSmcParams) (i : Fin 3) {xi : ℝ} (hxi : xi < 0) :
    P.equivSlidingField i xi = P.slidingRateMag xi / (-1 + P.mu i) := by
  rw [equivSlidingField_def, P.slidingIntegrand_of_neg hxi, ODE.scalarSgn_of_neg hxi, neg_neg]

/-- Filippov set-valued regularization of the equivalent sliding vector field on channel `i`:
$\{ -(\mathrm{slidingRateMag}(\xi)\,\nu) / (\nu + \mu_i) \mid \nu \in \mathrm{Sgn}(\xi) \}$. -/
noncomputable def equivSlidingFilippovSet (P : UftSmcParams) (i : Fin 3) (xi : ℝ) : Set ℝ :=
  {v | ∃ ν ∈ ODE.setValuedSgn xi, v = -(P.slidingRateMag xi * ν) / (ν + P.mu i)}

/-- Definitional formula for `equivSlidingFilippovSet`. -/
theorem equivSlidingFilippovSet_def (P : UftSmcParams) (i : Fin 3) (xi : ℝ) :
    P.equivSlidingFilippovSet i xi =
      {v | ∃ ν ∈ ODE.setValuedSgn xi, v = -(P.slidingRateMag xi * ν) / (ν + P.mu i)} := by rfl

/-- Membership characterization for `equivSlidingFilippovSet`. -/
@[simp, grind =]
theorem mem_equivSlidingFilippovSet_iff {P : UftSmcParams} {i : Fin 3} {xi v : ℝ} :
    v ∈ P.equivSlidingFilippovSet i xi ↔
      ∃ ν ∈ ODE.setValuedSgn xi, v = -(P.slidingRateMag xi * ν) / (ν + P.mu i) :=
  Iff.rfl

/-- The single-valued vector field `P.equivSlidingField i xi` is a canonical selection of
`P.equivSlidingFilippovSet i xi`. -/
theorem equivSlidingField_mem_equivSlidingFilippovSet (P : UftSmcParams) (i : Fin 3) (xi : ℝ) :
    P.equivSlidingField i xi ∈ P.equivSlidingFilippovSet i xi :=
  ⟨ODE.scalarSgn xi, ODE.scalarSgn_mem_setValuedSgn xi, rfl⟩

/-- Zero belongs to `P.equivSlidingFilippovSet i 0` (witnessed by $\nu = 0 \in [-1, 1]$). -/
theorem zero_mem_equivSlidingFilippovSet_zero (P : UftSmcParams) (i : Fin 3) :
    (0 : ℝ) ∈ P.equivSlidingFilippovSet i 0 := by
  simpa using P.equivSlidingField_mem_equivSlidingFilippovSet i 0

/-- Away from `xi = 0`, the Filippov set `P.equivSlidingFilippovSet i xi` collapses to the
singleton `{P.equivSlidingField i xi}`. -/
theorem equivSlidingFilippovSet_of_ne_zero (P : UftSmcParams) (i : Fin 3) {xi : ℝ}
    (hxi : xi ≠ 0) :
    P.equivSlidingFilippovSet i xi = {P.equivSlidingField i xi} := by
  have hsgn : ODE.setValuedSgn xi = {ODE.scalarSgn xi} := by
    rcases lt_or_gt_of_ne hxi with hneg | hpos
    · rw [ODE.setValuedSgn_of_neg hneg, ODE.scalarSgn_of_neg hneg]
    · rw [ODE.setValuedSgn_of_pos hpos, ODE.scalarSgn_of_pos hpos]
  ext v
  simp [equivSlidingFilippovSet_def, equivSlidingField_def, slidingIntegrand_def, hsgn]

/-- Along any scalar absolutely continuous curve `xi` on `[a, b]` (`a ≤ b`), almost-everywhere
membership in `P.equivSlidingFilippovSet i (xi t)` is equivalent to the single-valued differential
equation `deriv xi t = P.equivSlidingField i (xi t)` almost everywhere, because Stampacchia's
lemma forces `deriv xi t = 0 = P.equivSlidingField i 0` almost everywhere on `{t | xi t = 0}`. -/
theorem ae_deriv_mem_equivSlidingFilippovSet_iff (P : UftSmcParams) (i : Fin 3)
    {xi : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hxi : ODE.IsAbsolutelyContinuousOn xi a b) :
    (∀ᵐ t ∂volume.restrict (Set.Icc a b), deriv xi t ∈ P.equivSlidingFilippovSet i (xi t)) ↔
      (∀ᵐ t ∂volume.restrict (Set.Icc a b), deriv xi t = P.equivSlidingField i (xi t)) := by
  refine ⟨fun hmem ↦ ?_, fun heq ↦ ?_⟩
  · filter_upwards [ae_deriv_abs_eq_scalarSgn_mul hab hxi, hmem] with t ⟨hzero, _, _⟩ ht
    by_cases h0 : xi t = 0
    · rw [h0, (hzero h0).1, P.equivSlidingField_zero]
    · rwa [P.equivSlidingFilippovSet_of_ne_zero i h0, Set.mem_singleton_iff] at ht
  · filter_upwards [heq] with t ht
    rw [ht]
    exact P.equivSlidingField_mem_equivSlidingFilippovSet i (xi t)

/-- **Equivalent sliding dynamics on the sliding manifold**: if `0 ≤ ts`, `x · i` is locally
absolutely continuous on `[0, ∞)`, and `P.slidingSurface x i t = 0` for all `t ≥ ts`, then on
every `[ts, T]` (`T > ts`), `deriv (fun τ ↦ x τ i) t = P.equivSlidingField i (x t i)` almost
everywhere. -/
theorem ae_deriv_eq_equivSlidingField_on_manifold (P : UftSmcParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin 3} {ts : ℝ}
    (hts : 0 ≤ ts)
    (hxi_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T)
    (hsurf : ∀ t ≥ ts, P.slidingSurface x i t = 0)
    {T : ℝ} (hT : ts < T) :
    ∀ᵐ t ∂volume.restrict (Set.Icc ts T),
      deriv (fun τ ↦ x τ i) t = P.equivSlidingField i (x t i) := by
  have hT_pos : 0 < T := hts.trans_lt hT
  have hae_ts : ∀ᵐ t : ℝ, t ≠ ts := by simp [ae_iff, measure_singleton]
  have hae_T : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_ts,
    ae_restrict_of_ae hae_T, P.ae_deriv_slidingSurface hts hT.le (hxi_ac T hT_pos)]
    with t ht hne_ts hne_T hds
  have ht_oo : t ∈ Set.Ioo ts T := ⟨lt_of_le_of_ne ht.1 hne_ts.symm, lt_of_le_of_ne ht.2 hne_T⟩
  have hev_zero : P.slidingSurface x i =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with u hu
    exact hsurf u hu.1.le
  have hds0 : deriv (P.slidingSurface x i) t = 0 := by
    rw [hev_zero.deriv_eq, deriv_const]
  rw [hds0] at hds
  have hden_ne : ODE.scalarSgn (x t i) + P.mu i ≠ 0 :=
    (P.scalarSgn_add_mu_pos i (x t i)).ne'
  rw [equivSlidingField_def, eq_div_iff hden_ne]
  linarith

end UftSmcParams

/-! ## 4. Finite-Time Convergence of Equivalent Sliding Dynamics and Global Existence -/

/-- $\ell^1$ state Lyapunov candidate $V_1(x) = \sum_{i = 1}^3 |x_i|$ on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def stateLyapunovV1 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, |x i|

/-- Definitional formula for `stateLyapunovV1`. -/
theorem stateLyapunovV1_def (x : EuclideanSpace ℝ (Fin 3)) :
    stateLyapunovV1 x = ∑ i : Fin 3, |x i| := by rfl

/-- `stateLyapunovV1` vanishes at the origin. -/
@[simp, grind =]
theorem stateLyapunovV1_zero : stateLyapunovV1 0 = 0 := by
  simp [stateLyapunovV1_def]

/-- `stateLyapunovV1` is nonnegative everywhere. -/
theorem stateLyapunovV1_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ stateLyapunovV1 x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-- Coordinate bound `|x i| ≤ stateLyapunovV1 x`. -/
theorem abs_apply_le_stateLyapunovV1 (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |x i| ≤ stateLyapunovV1 x :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

/-- Positive definiteness: `stateLyapunovV1 x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem stateLyapunovV1_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    stateLyapunovV1 x = 0 ↔ x = 0 := by
  rw [stateLyapunovV1_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)]
  exact ⟨fun h ↦ by ext i; exact abs_eq_zero.mp (h i (Finset.mem_univ i)),
    by rintro rfl _ _; simp⟩

/-- Strict positivity characterization `0 < stateLyapunovV1 x ↔ x ≠ 0`. -/
theorem stateLyapunovV1_pos_iff (x : EuclideanSpace ℝ (Fin 3)) :
    0 < stateLyapunovV1 x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ h0 ↦ hne (h0 ▸ stateLyapunovV1_zero).symm,
    fun hne ↦ ⟨stateLyapunovV1_nonneg x, fun h0 ↦ hne ((stateLyapunovV1_eq_zero_iff x).mp h0.symm)⟩⟩

/-- Coordinatewise characterization of `ODE.IsAbsolutelyContinuousOn` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isAbsolutelyContinuousOn_euclidean_iff {x : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ} :
    ODE.IsAbsolutelyContinuousOn x a b ↔
      ∀ i : Fin 3, ODE.IsAbsolutelyContinuousOn (fun t ↦ x t i) a b := by
  refine ⟨fun ⟨v, hv, hrep⟩ i ↦ ?_, fun hcoord ↦ ?_⟩
  · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
    refine ⟨fun t ↦ v t i, ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩, fun t ht ↦ ?_⟩
    have h1 := congrArg L (hrep t ht)
    change x t i = x a i + L (∫ s in a..t, v s) at h1
    have hab : a ≤ b := ht.1.trans ht.2
    have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2
    rwa [← L.intervalIntegral_comp_comm (hv.mono_set hsub)] at h1
  · let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    have hterm : ∀ i : Fin 3, ODE.IsAbsolutelyContinuousOn (fun t ↦ x t i • e i) a b := fun i ↦ by
      obtain ⟨vi, hvi, hrepi⟩ := hcoord i
      refine ⟨fun s ↦ vi s • e i, ⟨hvi.1.smul_const (e i), hvi.2.smul_const (e i)⟩, fun t ht ↦ ?_⟩
      have hti : x t i = x a i + ∫ s in a..t, vi s := hrepi t ht
      dsimp only
      rw [hti, add_smul, intervalIntegral.integral_smul_const]
    have hsum : ODE.IsAbsolutelyContinuousOn
        (fun t ↦ (x t 0 • e 0 + x t 1 • e 1) + x t 2 • e 2) a b :=
      ODE.isAbsolutelyContinuousOn_add
        (ODE.isAbsolutelyContinuousOn_add (hterm 0) (hterm 1)) (hterm 2)
    have hfun : (fun t ↦ (x t 0 • e 0 + x t 1 • e 1) + x t 2 • e 2) = x := by
      ext t j
      fin_cases j <;> simp [e]
    rwa [hfun] at hsum

/-- If every coordinate `x · i` is absolutely continuous on `[a, b]` (`a ≤ b`), then
`t ↦ stateLyapunovV1 (x t)` is absolutely continuous on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_stateLyapunovV1 {x : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hab : a ≤ b) (hx : ∀ i, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ stateLyapunovV1 (x t)) a b := by
  have hfun : (fun t ↦ stateLyapunovV1 (x t)) =
      fun t ↦ (|x t 0| + |x t 1|) + |x t 2| := by
    ext t; simp [stateLyapunovV1_def, Fin.sum_univ_three, add_assoc]
  rw [hfun]
  exact ODE.isAbsolutelyContinuousOn_add
    (ODE.isAbsolutelyContinuousOn_add
      (isAbsolutelyContinuousOn_abs hab (hx 0))
      (isAbsolutelyContinuousOn_abs hab (hx 1)))
    (isAbsolutelyContinuousOn_abs hab (hx 2))

namespace UftSmcParams

/-- Helper: single-channel almost-everywhere absolute-value dissipation along
`P.equivSlidingFilippovSet i`. -/
private theorem ae_hasDerivAt_abs_le_of_equivSlidingFilippov (P : UftSmcParams) (i : Fin 3)
    {xi : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hxi_ac : ODE.IsAbsolutelyContinuousOn xi a b)
    (hxi_inc : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      deriv xi t ∈ P.equivSlidingFilippovSet i (xi t)) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      HasDerivAt (fun τ ↦ |xi τ|) (ODE.scalarSgn (xi t) * deriv xi t) t ∧
        ODE.scalarSgn (xi t) * deriv xi t ≤
          -(P.gamma1 / (P.mu i + 1)) * |xi t| ^ P.omega := by
  have hae_eq := (P.ae_deriv_mem_equivSlidingFilippovSet_iff i hab hxi_ac).mp hxi_inc
  filter_upwards [ae_deriv_abs_eq_scalarSgn_mul hab hxi_ac, hae_eq] with t ⟨_, hd_abs, _⟩ hode
  refine ⟨hd_abs, ?_⟩
  by_cases h0 : xi t = 0
  · simp [h0, Real.zero_rpow P.omega_pos.ne']
  · have hmul_eq : ODE.scalarSgn (xi t) * P.equivSlidingField i (xi t) =
        -(ODE.scalarSgn (xi t) * P.slidingIntegrand (xi t)) /
          (ODE.scalarSgn (xi t) + P.mu i) := by
      rw [equivSlidingField_def]; ring
    rw [hode, hmul_eq, P.mul_slidingIntegrand_eq, ite_eq_right h0, neg_div]
    have hmu1_pos : 0 < P.mu i + 1 := by linarith [P.one_lt_mu i]
    have hden_le : P.slidingRateMag (xi t) / (P.mu i + 1) ≤
        P.slidingRateMag (xi t) / (ODE.scalarSgn (xi t) + P.mu i) :=
      div_le_div_of_nonneg_left (P.slidingRateMag_pos (xi t)).le
        (P.scalarSgn_add_mu_pos i (xi t)) (P.scalarSgn_add_mu_le_mu_add_one i (xi t))
    have hnum_le : P.gamma1 * |xi t| ^ P.omega / (P.mu i + 1) ≤
        P.slidingRateMag (xi t) / (P.mu i + 1) :=
      div_le_div_of_nonneg_right (P.gamma1_mul_rpow_le_slidingRateMag (xi t)) hmu1_pos.le
    have hrew : -(P.gamma1 / (P.mu i + 1)) * |xi t| ^ P.omega =
        -(P.gamma1 * |xi t| ^ P.omega / (P.mu i + 1)) := by ring
    rw [hrew]
    linarith

/-- **Channelwise finite-time convergence on the sliding manifold (Filippov form)**: if scalar
channel `xi : ℝ → ℝ` is locally absolutely continuous from `ts` and satisfies
`deriv xi t ∈ P.equivSlidingFilippovSet i (xi t)` almost everywhere, then `xi` reaches `0` at
`hittingTimeZero ts (fun t ↦ |xi t|) ≤ ts + (P.mu i + 1) * |xi ts| ^ (1 - P.omega) /
(P.gamma1 * (1 - P.omega))` and remains identically `0` thereafter. -/
theorem channel_finite_time_zero_of_equivSlidingFilippov (P : UftSmcParams) {i : Fin 3}
    {xi : ℝ → ℝ} {ts : ℝ}
    (hxi_ac : ∀ T > ts, ODE.IsAbsolutelyContinuousOn xi ts T)
    (hxi_inc : ∀ T > ts, ∀ᵐ t ∂volume.restrict (Set.Icc ts T),
      deriv xi t ∈ P.equivSlidingFilippovSet i (xi t)) :
    (∀ T > ts, ∀ᵐ t ∂volume.restrict (Set.Icc ts T),
        deriv (fun τ ↦ |xi τ|) t ≤ -(P.gamma1 / (P.mu i + 1)) * |xi t| ^ P.omega) ∧
      {t : ℝ | ts ≤ t ∧ xi t = 0}.Nonempty ∧
      ts ≤ hittingTimeZero ts (fun t ↦ |xi t|) ∧
      hittingTimeZero ts (fun t ↦ |xi t|) ≤
        ts + (P.mu i + 1) * |xi ts| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ∧
      (∀ t ≥ hittingTimeZero ts (fun t ↦ |xi t|), xi t = 0) ∧
      (∀ t ≥ ts + (P.mu i + 1) * |xi ts| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)),
        xi t = 0) := by
  have hmu1_pos : 0 < P.mu i + 1 := by linarith [P.one_lt_mu i]
  have hq_pos : 0 < P.gamma1 / (P.mu i + 1) := div_pos P.gamma1_pos hmu1_pos
  have hae_V : ∀ T > ts, ∀ᵐ t ∂volume.restrict (Set.Icc ts T),
      deriv (fun τ ↦ |xi τ|) t ≤ -(P.gamma1 / (P.mu i + 1)) * |xi t| ^ P.omega := fun T hT ↦ by
    filter_upwards [P.ae_hasDerivAt_abs_le_of_equivSlidingFilippov i hT.le
      (hxi_ac T hT) (hxi_inc T hT)] with t ⟨hd, hle⟩
    rwa [hd.deriv]
  obtain ⟨_, _, hne, hge, hle, _, hstay_hit, hstay_bd⟩ :=
    finite_time_zero_of_ac_deriv_le (V := fun t ↦ |xi t|) hq_pos P.omega_pos P.omega_lt_one
      (fun t _ ↦ abs_nonneg (xi t))
      (fun T hT ↦ isAbsolutelyContinuousOn_abs hT.le (hxi_ac T hT))
      (fun T hT ↦ (hae_V T hT).mono fun _ h _ ↦ h)
  have hbound_eq : finiteTimeSettlingBound ts |xi ts| (P.gamma1 / (P.mu i + 1)) P.omega =
      ts + (P.mu i + 1) * |xi ts| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) := by
    rw [finiteTimeSettlingBound_def]
    have hg1 : P.gamma1 ≠ 0 := P.gamma1_pos.ne'
    have hm1 : P.mu i + 1 ≠ 0 := hmu1_pos.ne'
    have hw1 : 1 - P.omega ≠ 0 := P.one_sub_omega_pos.ne'
    field_simp [hg1, hm1, hw1]
  rw [hbound_eq] at hle hstay_bd
  obtain ⟨τ0, hτ0_ge, hτ0_abs⟩ := hne
  exact ⟨hae_V, ⟨τ0, hτ0_ge, abs_eq_zero.mp hτ0_abs⟩, hge, hle,
    fun t ht ↦ abs_eq_zero.mp (hstay_hit t ht),
    fun t ht ↦ abs_eq_zero.mp (hstay_bd t ht)⟩

/-- **Channelwise finite-time convergence on the sliding manifold (single-valued form)**: if scalar
channel `xi : ℝ → ℝ` is locally absolutely continuous from `ts` and satisfies
`deriv xi t = P.equivSlidingField i (xi t)` almost everywhere, then `xi` reaches `0` no later than
`ts + (P.mu i + 1) * |xi ts| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega))` and stays `0`
thereafter. -/
theorem channel_finite_time_zero_of_equivSlidingDynamics (P : UftSmcParams) {i : Fin 3}
    {xi : ℝ → ℝ} {ts : ℝ}
    (hxi_ac : ∀ T > ts, ODE.IsAbsolutelyContinuousOn xi ts T)
    (hxi_ode : ∀ T > ts, ∀ᵐ t ∂volume.restrict (Set.Icc ts T),
      deriv xi t = P.equivSlidingField i (xi t)) :
    (∀ T > ts, ∀ᵐ t ∂volume.restrict (Set.Icc ts T),
        deriv (fun τ ↦ |xi τ|) t ≤ -(P.gamma1 / (P.mu i + 1)) * |xi t| ^ P.omega) ∧
      {t : ℝ | ts ≤ t ∧ xi t = 0}.Nonempty ∧
      ts ≤ hittingTimeZero ts (fun t ↦ |xi t|) ∧
      hittingTimeZero ts (fun t ↦ |xi t|) ≤
        ts + (P.mu i + 1) * |xi ts| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ∧
      (∀ t ≥ hittingTimeZero ts (fun t ↦ |xi t|), xi t = 0) ∧
      (∀ t ≥ ts + (P.mu i + 1) * |xi ts| ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)),
        xi t = 0) :=
  P.channel_finite_time_zero_of_equivSlidingFilippov hxi_ac fun T hT ↦
    (P.ae_deriv_mem_equivSlidingFilippovSet_iff i hT.le (hxi_ac T hT)).mpr (hxi_ode T hT)

/-- **Finite-time convergence of the equivalent sliding dynamics (Filippov form)**: if every
coordinate `x · i` is locally absolutely continuous from `t0` and solves
`deriv (fun τ ↦ x τ i) t ∈ P.equivSlidingFilippovSet i (x t i)` almost everywhere, then
`V1 t := stateLyapunovV1 (x t)` satisfies
`deriv V1 t ≤ -(P.gamma1 / P.muBar) * (V1 t) ^ P.omega` almost everywhere, and `x t` reaches the
origin in finite time with settling instant at most
`t0 + P.muBar * (V1 t0) ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega))` and remains at the origin
for all subsequent times. -/
theorem finite_time_origin_of_equivSlidingFilippov (P : UftSmcParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t0 : ℝ}
    (hx_ac : ∀ i, ∀ T > t0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) t0 T)
    (hx_inc : ∀ i, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ x τ i) t ∈ P.equivSlidingFilippovSet i (x t i)) :
    (∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
        0 < stateLyapunovV1 (x t) →
          deriv (fun τ ↦ stateLyapunovV1 (x τ)) t ≤
            -(P.gamma1 / P.muBar) * (stateLyapunovV1 (x t)) ^ P.omega) ∧
      {t : ℝ | t0 ≤ t ∧ x t = 0}.Nonempty ∧
      t0 ≤ hittingTimeZero t0 (fun t ↦ stateLyapunovV1 (x t)) ∧
      hittingTimeZero t0 (fun t ↦ stateLyapunovV1 (x t)) ≤
        t0 + P.muBar * (stateLyapunovV1 (x t0)) ^ (1 - P.omega) /
          (P.gamma1 * (1 - P.omega)) ∧
      (∀ t ≥ hittingTimeZero t0 (fun t ↦ stateLyapunovV1 (x t)), x t = 0) ∧
      (∀ t ≥ t0 + P.muBar * (stateLyapunovV1 (x t0)) ^ (1 - P.omega) /
          (P.gamma1 * (1 - P.omega)), x t = 0) := by
  let V1 : ℝ → ℝ := fun t ↦ stateLyapunovV1 (x t)
  have hq_pos : 0 < P.gamma1 / P.muBar := div_pos P.gamma1_pos P.muBar_pos
  have hV1_ac : ∀ T > t0, ODE.IsAbsolutelyContinuousOn V1 t0 T := fun T hT ↦
    isAbsolutelyContinuousOn_stateLyapunovV1 hT.le fun i ↦ hx_ac i T hT
  have hderiv_V1 : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      0 < V1 t → deriv V1 t ≤ -(P.gamma1 / P.muBar) * (V1 t) ^ P.omega := by
    intro T hT
    have h0 := P.ae_hasDerivAt_abs_le_of_equivSlidingFilippov 0 hT.le (hx_ac 0 T hT) (hx_inc 0 T hT)
    have h1 := P.ae_hasDerivAt_abs_le_of_equivSlidingFilippov 1 hT.le (hx_ac 1 T hT) (hx_inc 1 T hT)
    have h2 := P.ae_hasDerivAt_abs_le_of_equivSlidingFilippov 2 hT.le (hx_ac 2 T hT) (hx_inc 2 T hT)
    filter_upwards [h0, h1, h2] with t ht0 ht1 ht2 _
    have hall : ∀ i : Fin 3,
        HasDerivAt (fun τ ↦ |x τ i|) (ODE.scalarSgn (x t i) * deriv (fun τ ↦ x τ i) t) t ∧
          ODE.scalarSgn (x t i) * deriv (fun τ ↦ x τ i) t ≤
            -(P.gamma1 / P.muBar) * |x t i| ^ P.omega := fun i ↦ by
      have hi : HasDerivAt (fun τ ↦ |x τ i|) (ODE.scalarSgn (x t i) * deriv (fun τ ↦ x τ i) t) t ∧
          ODE.scalarSgn (x t i) * deriv (fun τ ↦ x τ i) t ≤
            -(P.gamma1 / (P.mu i + 1)) * |x t i| ^ P.omega := by
        fin_cases i
        · exact ht0
        · exact ht1
        · exact ht2
      refine ⟨hi.1, hi.2.trans ?_⟩
      have hmu_div : P.gamma1 / P.muBar ≤ P.gamma1 / (P.mu i + 1) :=
        div_le_div_of_nonneg_left P.gamma1_pos.le (by linarith [P.one_lt_mu i])
          (P.mu_add_one_le_muBar i)
      have hrp_nn : 0 ≤ |x t i| ^ P.omega := Real.rpow_nonneg (abs_nonneg (x t i)) P.omega
      nlinarith
    have hV1_eq : V1 = fun τ ↦ (|x τ 0| + |x τ 1|) + |x τ 2| := by
      ext τ; simp [V1, stateLyapunovV1_def, Fin.sum_univ_three, add_assoc]
    have hd_sum : HasDerivAt V1
        (∑ i : Fin 3, ODE.scalarSgn (x t i) * deriv (fun τ ↦ x τ i) t) t := by
      rw [hV1_eq, Fin.sum_univ_three]
      exact (((hall 0).1.add (hall 1).1).add (hall 2).1).congr_deriv (by ring)
    rw [hd_sum.deriv]
    have hsum_le : ∑ i : Fin 3, ODE.scalarSgn (x t i) * deriv (fun τ ↦ x τ i) t ≤
        -(P.gamma1 / P.muBar) * ∑ i : Fin 3, |x t i| ^ P.omega := by
      calc ∑ i : Fin 3, ODE.scalarSgn (x t i) * deriv (fun τ ↦ x τ i) t
          ≤ ∑ i : Fin 3, -(P.gamma1 / P.muBar) * |x t i| ^ P.omega :=
            Finset.sum_le_sum fun i _ ↦ (hall i).2
        _ = -(P.gamma1 / P.muBar) * ∑ i : Fin 3, |x t i| ^ P.omega := by
            rw [← Finset.mul_sum]
    have hrpow_sub : (V1 t) ^ P.omega ≤ ∑ i : Fin 3, |x t i| ^ P.omega :=
      rpow_sum_le_sum_rpow (fun i ↦ abs_nonneg (x t i)) P.omega_pos P.omega_lt_one.le
    linarith [mul_le_mul_of_nonpos_left hrpow_sub (neg_nonpos.mpr hq_pos.le)]
  obtain ⟨_, _, hne, hge, hle, _, hstay_hit, hstay_bd⟩ :=
    finite_time_zero_of_ac_deriv_le hq_pos P.omega_pos P.omega_lt_one
      (fun t _ ↦ stateLyapunovV1_nonneg (x t)) hV1_ac hderiv_V1
  have hbound_eq : finiteTimeSettlingBound t0 (V1 t0) (P.gamma1 / P.muBar) P.omega =
      t0 + P.muBar * (V1 t0) ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) := by
    rw [finiteTimeSettlingBound_def]
    have hg1 : P.gamma1 ≠ 0 := P.gamma1_pos.ne'
    have hmb : P.muBar ≠ 0 := P.muBar_pos.ne'
    have hw1 : 1 - P.omega ≠ 0 := P.one_sub_omega_pos.ne'
    field_simp [hg1, hmb, hw1]
  rw [hbound_eq] at hle hstay_bd
  obtain ⟨τ0, hτ0_ge, hτ0_V⟩ := hne
  exact ⟨hderiv_V1, ⟨τ0, hτ0_ge, (stateLyapunovV1_eq_zero_iff (x τ0)).mp hτ0_V⟩,
    hge, hle,
    fun t ht ↦ (stateLyapunovV1_eq_zero_iff (x t)).mp (hstay_hit t ht),
    fun t ht ↦ (stateLyapunovV1_eq_zero_iff (x t)).mp (hstay_bd t ht)⟩

/-- **Finite-time convergence of the equivalent sliding dynamics (single-valued form)**: if every
coordinate `x · i` is locally absolutely continuous from `t0` and solves
`deriv (fun τ ↦ x τ i) t = P.equivSlidingField i (x t i)` almost everywhere, then `x t` converges
to the origin in finite time before
`t0 + P.muBar * (stateLyapunovV1 (x t0)) ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega))`. -/
theorem finite_time_origin_of_equivSlidingDynamics (P : UftSmcParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t0 : ℝ}
    (hx_ac : ∀ i, ∀ T > t0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) t0 T)
    (hx_ode : ∀ i, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      deriv (fun τ ↦ x τ i) t = P.equivSlidingField i (x t i)) :
    (∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
        0 < stateLyapunovV1 (x t) →
          deriv (fun τ ↦ stateLyapunovV1 (x τ)) t ≤
            -(P.gamma1 / P.muBar) * (stateLyapunovV1 (x t)) ^ P.omega) ∧
      {t : ℝ | t0 ≤ t ∧ x t = 0}.Nonempty ∧
      t0 ≤ hittingTimeZero t0 (fun t ↦ stateLyapunovV1 (x t)) ∧
      hittingTimeZero t0 (fun t ↦ stateLyapunovV1 (x t)) ≤
        t0 + P.muBar * (stateLyapunovV1 (x t0)) ^ (1 - P.omega) /
          (P.gamma1 * (1 - P.omega)) ∧
      (∀ t ≥ hittingTimeZero t0 (fun t ↦ stateLyapunovV1 (x t)), x t = 0) ∧
      (∀ t ≥ t0 + P.muBar * (stateLyapunovV1 (x t0)) ^ (1 - P.omega) /
          (P.gamma1 * (1 - P.omega)), x t = 0) :=
  P.finite_time_origin_of_equivSlidingFilippov hx_ac fun i T hT ↦
    (P.ae_deriv_mem_equivSlidingFilippovSet_iff i hT.le (hx_ac i T hT)).mpr (hx_ode i T hT)

/-- **Finite-time state convergence on the sliding manifold**: once `P.slidingSurface x i t = 0`
holds for every channel `i` and all `t ≥ ts` (`0 ≤ ts`) along a locally absolutely continuous
trajectory `x`, the states converge to the origin in finite time no later than
`ts + P.muBar * (stateLyapunovV1 (x ts)) ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega))`. -/
theorem finite_time_origin_of_slidingSurface_eq_zero (P : UftSmcParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ts : ℝ}
    (hts : 0 ≤ ts)
    (hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T)
    (hsurf : ∀ i, ∀ t ≥ ts, P.slidingSurface x i t = 0) :
    (∀ T > ts, ∀ᵐ t ∂volume.restrict (Set.Icc ts T),
        0 < stateLyapunovV1 (x t) →
          deriv (fun τ ↦ stateLyapunovV1 (x τ)) t ≤
            -(P.gamma1 / P.muBar) * (stateLyapunovV1 (x t)) ^ P.omega) ∧
      {t : ℝ | ts ≤ t ∧ x t = 0}.Nonempty ∧
      ts ≤ hittingTimeZero ts (fun t ↦ stateLyapunovV1 (x t)) ∧
      hittingTimeZero ts (fun t ↦ stateLyapunovV1 (x t)) ≤
        ts + P.muBar * (stateLyapunovV1 (x ts)) ^ (1 - P.omega) /
          (P.gamma1 * (1 - P.omega)) ∧
      (∀ t ≥ hittingTimeZero ts (fun t ↦ stateLyapunovV1 (x t)), x t = 0) ∧
      (∀ t ≥ ts + P.muBar * (stateLyapunovV1 (x ts)) ^ (1 - P.omega) /
          (P.gamma1 * (1 - P.omega)), x t = 0) :=
  P.finite_time_origin_of_equivSlidingDynamics
    (fun i T hT ↦ (hx_ac i T (hts.trans_lt hT)).mono hts hT.le le_rfl)
    (fun i _ hT ↦ P.ae_deriv_eq_equivSlidingField_on_manifold hts (hx_ac i) (hsurf i) hT)

/-- Helper: every preconnected subset of `ℝ` is convex. -/
private theorem convex_of_isPreconnected_real {s : Set ℝ} (hs : IsPreconnected s) :
    Convex ℝ s := by
  intro x hx y hy a b ha hb hab
  change a * x + b * y ∈ s
  rcases le_total x y with hxy | hyx
  · exact hs.ordConnected.out hx hy
      ⟨by calc x = (a + b) * x := by rw [hab, one_mul]
            _ = a * x + b * x := add_mul a b x
            _ ≤ a * x + b * y := by gcongr,
       by calc a * x + b * y ≤ a * y + b * y := by gcongr
            _ = (a + b) * y := (add_mul a b y).symm
            _ = y := by rw [hab, one_mul]⟩
  · exact hs.ordConnected.out hy hx
      ⟨by calc y = (a + b) * y := by rw [hab, one_mul]
            _ = a * y + b * y := add_mul a b y
            _ ≤ a * x + b * y := by gcongr,
       by calc a * x + b * y ≤ a * x + b * x := by gcongr
            _ = (a + b) * x := (add_mul a b x).symm
            _ = x := by rw [hab, one_mul]⟩

/-- Helper: `ODE.setValuedSgn y` is preconnected for every `y : ℝ`. -/
private theorem isPreconnected_setValuedSgn (y : ℝ) : IsPreconnected (ODE.setValuedSgn y) := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · rw [ODE.setValuedSgn_of_neg hneg]; exact isPreconnected_singleton
  · rw [ODE.setValuedSgn_zero]; exact isPreconnected_Icc
  · rw [ODE.setValuedSgn_of_pos hpos]; exact isPreconnected_singleton

/-- Global forward existence of a scalar absolutely continuous solution for channel `i` of the
equivalent sliding dynamics starting from any `y0 : ℝ` at `t0 : ℝ`. -/
theorem exists_channel_equivSliding_trajectory (P : UftSmcParams) (i : Fin 3) (t0 y0 : ℝ) :
    ∃ yi : ℝ → ℝ, yi t0 = y0 ∧
      (∀ T > t0, ODE.IsAbsolutelyContinuousOn yi t0 T) ∧
      (∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
        deriv yi t = P.equivSlidingField i (yi t)) := by
  let R : ℝ := |y0| + 1
  have hR_pos : 0 < R := by positivity
  let clampR : ℝ → ℝ := fun y ↦ max (-R) (min y R)
  have hclamp_cont : Continuous clampR :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_abs : ∀ y, |clampR y| ≤ R := fun y ↦
    abs_le.mpr ⟨le_max_left (-R) (min y R), max_le (by linarith) (min_le_right y R)⟩
  have hclamp_eq : ∀ {y : ℝ}, |y| ≤ R → clampR y = y := fun {y} hy ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hy
    simp [clampR, min_eq_left hhi, max_eq_right hlo]
  let mR : ℝ → ℝ := fun y ↦ P.slidingRateMag (clampR y)
  have hmR_cont : Continuous mR := P.continuous_slidingRateMag.comp hclamp_cont
  have hmR_pos : ∀ y, 0 < mR y := fun y ↦ P.slidingRateMag_pos (clampR y)
  let M0 : ℝ := P.gamma1 * R ^ P.omega + P.gamma2 * (R ^ (P.p + 1) + R ^ (P.p - 1)) + P.gamma3
  have hmR_le : ∀ y, mR y ≤ M0 := fun y ↦ P.slidingRateMag_le_of_abs_le (hclamp_abs y)
  have hM0_pos : 0 < M0 := (hmR_pos 0).trans_le (hmR_le 0)
  let B : ℝ := M0 / (P.mu i - 1)
  have hB_nonneg : 0 ≤ B := div_nonneg hM0_pos.le (P.mu_sub_one_pos i).le
  let Ki : ℝ → Set ℝ := fun y ↦
    (fun ν ↦ -(mR y * ν) / (ν + P.mu i)) '' ODE.setValuedSgn y
  have hKi_bdd : ∀ y : ℝ, ∀ w ∈ Ki y, ‖w‖ ≤ B := by
    rintro y _ ⟨ν, hν, rfl⟩
    have hν_abs : |ν| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hν).1
    have hden_pos : 0 < ν + P.mu i := P.add_mu_pos_of_mem_setValuedSgn i hν
    have hden_ge : P.mu i - 1 ≤ ν + P.mu i := P.mu_sub_one_le_add_of_mem_setValuedSgn i hν
    have hnum_le : mR y * |ν| ≤ M0 :=
      (mul_le_of_le_one_right (hmR_pos y).le hν_abs).trans (hmR_le y)
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (hmR_pos y), abs_of_pos hden_pos]
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
      (div_le_div_of_nonneg_left hM0_pos.le (P.mu_sub_one_pos i) hden_ge)
  have hKi_marchaud : ODE.IsMarchaudMap Ki := by
    rw [ODE.isMarchaudMap_iff]
    refine ⟨fun y ↦ ⟨_, ⟨ODE.scalarSgn y, ODE.scalarSgn_mem_setValuedSgn y, rfl⟩⟩,
      fun y ↦ ?_, ?_, ?_⟩
    · refine convex_of_isPreconnected_real ((isPreconnected_setValuedSgn y).image _ ?_)
      exact ((continuousOn_const.mul continuousOn_id).neg).div
        (continuousOn_id.add continuousOn_const)
        fun ν hν ↦ (P.add_mu_pos_of_mem_setValuedSgn i hν).ne'
    · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
      rintro p q hp hlim
      have hx : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) :=
        continuous_fst.continuousAt.tendsto.comp hlim
      have hv : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) :=
        continuous_snd.continuousAt.tendsto.comp hlim
      choose ν hν hφ using fun n ↦ hp n
      have hball : ∀ n, ν n ∈ closedBall (0 : ℝ) 1 := fun n ↦ by
        simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
          (ODE.mem_setValuedSgn_iff.mp (hν n)).1
      obtain ⟨ν0, _, φ, hφ_mono, hν_lim⟩ := (isCompact_closedBall (0 : ℝ) 1).tendsto_subseq hball
      have hν0_mem : ν0 ∈ ODE.setValuedSgn q.1 :=
        ODE.isMarchaudMap_setValuedSgn.hasClosedGraph.mem_of_tendsto
          (hx.comp hφ_mono.tendsto_atTop) hν_lim fun k ↦ hν (φ k)
      have hval_lim : Tendsto (fun k ↦ (p (φ k)).2) atTop
          (𝓝 (-(mR q.1 * ν0) / (ν0 + P.mu i))) := by
        have hnum : Tendsto (fun k ↦ -(mR (p (φ k)).1 * ν (φ k))) atTop (𝓝 (-(mR q.1 * ν0))) :=
          ((hmR_cont.continuousAt.tendsto.comp (hx.comp hφ_mono.tendsto_atTop)).mul hν_lim).neg
        have hden : Tendsto (fun k ↦ ν (φ k) + P.mu i) atTop (𝓝 (ν0 + P.mu i)) :=
          hν_lim.add tendsto_const_nhds
        have hdiv := hnum.div hden (P.add_mu_pos_of_mem_setValuedSgn i hν0_mem).ne'
        exact hdiv.congr fun k ↦ hφ (φ k)
      exact ⟨ν0, hν0_mem, tendsto_nhds_unique hval_lim (hv.comp hφ_mono.tendsto_atTop)⟩
    · rw [ODE.isLocallyBoundedSetValued_iff]
      exact fun _ ↦ ⟨Set.univ, univ_mem, B, fun y _ w hw ↦ hKi_bdd y w hw⟩
  obtain ⟨yi, hyi_init, hsol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud
    (0 : ℝ →L[ℝ] ℝ) hKi_marchaud hB_nonneg hKi_bdd (g := fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩) y0
  have hyi_ac : ∀ T > t0, ODE.IsAbsolutelyContinuousOn yi t0 T := fun T hT ↦
    hsol.isAbsolutelyContinuousOn hT.le
  have hyi_Ki : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv yi t ∈ Ki (yi t) := by
    intro T hT
    filter_upwards [hsol.ae_hasDerivAt_mem hT.le] with t ⟨_, w, hw, heq⟩
    simp only [zero_apply, add_zero, zero_add] at heq
    exact heq ▸ hw
  have hyi_le_R : ∀ T > t0, ∀ t ∈ Set.Icc t0 T, |yi t| ≤ R := by
    intro T hT t ht
    have habs_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ |yi s|) t0 T :=
      isAbsolutelyContinuousOn_abs hT.le (hyi_ac T hT)
    have habs_nonpos : ∀ᵐ s ∂volume.restrict (Set.Icc t0 T),
        deriv (fun τ ↦ |yi τ|) s ≤ 0 := by
      filter_upwards [ae_deriv_abs_eq_scalarSgn_mul hT.le (hyi_ac T hT), hyi_Ki T hT]
        with s ⟨_, _, hd_eq⟩ ⟨ν, hν, hv_eq⟩
      dsimp only at hv_eq
      rw [hd_eq, ← hv_eq]
      rcases lt_trichotomy (yi s) 0 with hneg | hzero | hpos
      · rw [ODE.setValuedSgn_of_neg hneg, Set.mem_singleton_iff] at hν; subst hν
        rw [ODE.scalarSgn_of_neg hneg]
        have hpos_q : 0 < mR (yi s) / (-1 + P.mu i) :=
          div_pos (hmR_pos (yi s)) (by linarith [P.one_lt_mu i])
        linarith [show (-1 : ℝ) * (-(mR (yi s) * -1) / (-1 + P.mu i)) =
          -(mR (yi s) / (-1 + P.mu i)) by ring]
      · simp [hzero]
      · rw [ODE.setValuedSgn_of_pos hpos, Set.mem_singleton_iff] at hν; subst hν
        rw [ODE.scalarSgn_of_pos hpos, one_mul, mul_one, neg_div]
        exact neg_nonpos.mpr
          (div_nonneg (hmR_pos (yi s)).le (by linarith [P.one_lt_mu i]))
    have hmono := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht.1
      (habs_ac.mono le_rfl ht.1 ht.2)
      (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) habs_nonpos)
    calc |yi t| ≤ |yi t0| := hmono
      _ = |y0| := by rw [hyi_init]
      _ ≤ R := by dsimp [R]; linarith
  refine ⟨yi, hyi_init, hyi_ac, fun T hT ↦ ?_⟩
  refine (P.ae_deriv_mem_equivSlidingFilippovSet_iff i hT.le (hyi_ac T hT)).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hyi_Ki T hT] with t ht ⟨ν, hν, hv_eq⟩
  refine ⟨ν, hν, ?_⟩
  dsimp only at hv_eq
  rw [← hv_eq]
  congr 2
  dsimp only [mR]
  rw [hclamp_eq (hyi_le_R T hT t ht)]

/-- **Global forward existence of equivalent sliding trajectories**: for every admissible parameter
bundle `P : UftSmcParams`, initial time `t0 : ℝ`, and initial state
`x0 : EuclideanSpace ℝ (Fin 3)`, there exists a globally defined forward trajectory
`x : ℝ → EuclideanSpace ℝ (Fin 3)` starting at `x t0 = x0` that is locally absolutely continuous on
`[t0, ∞)` (both in `EuclideanSpace ℝ (Fin 3)` and coordinatewise) and satisfies the equivalent
sliding differential equation `deriv (fun τ ↦ x τ i) t = P.equivSlidingField i (x t i)` almost
everywhere on `[t0, T]` for every `T > t0` and every channel `i : Fin 3`. -/
theorem exists_equivSliding_trajectory (P : UftSmcParams) (t0 : ℝ)
    (x0 : EuclideanSpace ℝ (Fin 3)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      x t0 = x0 ∧
      (∀ T > t0, ODE.IsAbsolutelyContinuousOn x t0 T) ∧
      (∀ i, ∀ T > t0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) t0 T) ∧
      (∀ i, ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
        deriv (fun τ ↦ x τ i) t = P.equivSlidingField i (x t i)) := by
  choose yi hyi_init hyi_ac hyi_ode using
    fun i : Fin 3 ↦ P.exists_channel_equivSliding_trajectory i t0 (x0 i)
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 (fun i ↦ yi i t)
  refine ⟨x, ?_, fun T hT ↦ isAbsolutelyContinuousOn_euclidean_iff.mpr fun i ↦ hyi_ac i T hT,
    fun i T hT ↦ hyi_ac i T hT, fun i T hT ↦ hyi_ode i T hT⟩
  ext i
  exact hyi_init i

end UftSmcParams

export UftSmcParams (
  muBar muBar_def mu_add_one_le_muBar mu_sub_one_pos
  mu_sub_one_le_add_of_mem_setValuedSgn add_mu_pos_of_mem_setValuedSgn
  add_mu_le_mu_add_one_of_mem_setValuedSgn add_mu_le_muBar_of_mem_setValuedSgn
  scalarSgn_add_mu_pos scalarSgn_add_mu_le_mu_add_one scalarSgn_add_mu_le_muBar
  two_lt_muBar muBar_pos
  slidingRateMag slidingRateMag_def slidingRateMag_eq_statePower slidingRateMag_zero
  continuous_slidingRateMag gamma3_le_slidingRateMag gamma1_mul_rpow_le_slidingRateMag
  slidingRateMag_pos slidingRateMag_le_of_abs_le
  slidingIntegrand slidingIntegrand_def slidingIntegrand_zero
  slidingIntegrand_of_pos slidingIntegrand_of_neg measurable_slidingIntegrand
  mul_slidingIntegrand_eq abs_slidingIntegrand_le_slidingRateMag
  abs_slidingIntegrand_le_of_abs_le intervalIntegrable_slidingIntegrand_comp
  slidingSurface slidingSurface_def slidingSurface_zero_time
  isAbsolutelyContinuousOn_slidingSurface ae_hasDerivAt_slidingSurface ae_deriv_slidingSurface
  equivSlidingField equivSlidingField_def equivSlidingField_zero
  equivSlidingField_of_pos equivSlidingField_of_neg
  equivSlidingFilippovSet equivSlidingFilippovSet_def mem_equivSlidingFilippovSet_iff
  equivSlidingField_mem_equivSlidingFilippovSet zero_mem_equivSlidingFilippovSet_zero
  equivSlidingFilippovSet_of_ne_zero ae_deriv_mem_equivSlidingFilippovSet_iff
  ae_deriv_eq_equivSlidingField_on_manifold
  channel_finite_time_zero_of_equivSlidingFilippov
  channel_finite_time_zero_of_equivSlidingDynamics
  finite_time_origin_of_equivSlidingFilippov
  finite_time_origin_of_equivSlidingDynamics
  finite_time_origin_of_slidingSurface_eq_zero
  exists_channel_equivSliding_trajectory
  exists_equivSliding_trajectory
)

end Papers.arxiv_2610_35613

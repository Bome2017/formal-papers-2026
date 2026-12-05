module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cavalagli, Alberto Bemporad, Mario
   Zanon, "Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted
   N-Player Linear Quadratic Games", arXiv:2606.13087 (v1), https://arxiv.org/abs/2606.13087.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Problem Statement and First-Order Characterization of Scalar Discounted LQ Games

This module formalizes the discrete-time scalar discounted $N$-player linear-quadratic (LQ) game
model, closed-loop value functions in `ℝ≥0∞`, feedback Nash equilibria (FNE), stable FNE, and
the polynomial first-order characterization of best responses:

1. **Game model and closed-loop rollout**: `DiscountedLQGame` packages the state parameter $a$,
   discount factor $\gamma \in (0, 1]$, and player cost weights $\sigma_i, r_i > 0$. Open-loop
   trajectories (`openLoopTrajectory`) and linear state-feedback rollouts (`feedbackRollout`) are
   defined via `Dynamics.stateRollout`, with aggregate feedback gains `policySum`,
   `otherPolicySum`, and `closedLoopGain`.
2. **Extended-real value function and convergence**: `stageCost`, `infiniteHorizonCost`, and
   `valueFun` represent player costs in `ℝ≥0∞`, establishing exact convergence to the rational
   closed form when $|a_{\mathrm{cl}}(k)| < 1 / \sqrt{\gamma}$ and divergence to $\top$ for
   nonzero initial states when $|a_{\mathrm{cl}}(k)| \ge 1 / \sqrt{\gamma}$.
3. **Equilibria and first-order characterization**: `IsFNE` (bridged to
   `GameTheory.IsNashEquilibrium` on `OrderDual ℝ≥0∞`), `IsStableFNE`, the derivative identity
   `hasDerivAt_realValueFun`, the global completion-of-squares identity `value_num_diff_eq`, the
   first-order characterizations of FNE and stable FNE via `bestResponseFOC`, and nonvanishing of
   equilibrium policies and closed-loop gain when $N > 0$ and $a \ne 0$.

## Main declarations

- `DiscountedLQGame`: parameter structure for scalar discounted $N$-player LQ games.
- `openLoopTrajectory`, `feedbackRollout`, `policySum`, `otherPolicySum`, `closedLoopGain`:
  system trajectories and aggregate linear feedback gains.
- `stageCost`, `infiniteHorizonCost`, `valueFun`: stage costs, extended-real infinite-horizon
  costs, and closed-loop value functions.
- `mul_closedLoopGain_sq_lt_one_iff`, `valueFun_eq_of_abs_lt`, `valueFun_zero_state`,
  `valueFun_eq_top_of_le_abs`, `valueFun_lt_top_iff`: geometric-series convergence and divergence.
- `IsFNE`, `IsStableFNE`, `isFNE_iff_forall_isNashEquilibrium`,
  `abs_closedLoopGain_lt_inv_sqrt_of_isFNE`: feedback Nash equilibria and closed-loop stability.
- `bestResponseFOC`, `hasDerivAt_realValueFun`, `value_num_diff_eq`,
  `isFNE_iff_forall_bestResponseFOC_of_abs_lt`, `isStableFNE_of_abs_lt_of_bestResponseFOC`,
  `isStableFNE_iff_forall_bestResponseFOC_and_abs_lt`, `ne_zero_of_isFNE_of_a_ne_zero`,
  `closedLoopGain_ne_zero_of_isFNE_of_a_ne_zero`: first-order equilibrium characterization and
  nonvanishing properties.

## Source correspondence

Anchored to Section 2 of
`LQ_N_player.tex` (`arXiv:2606.13087v1`):

- Eq. (`\ref{eq:LQ}`): `DiscountedLQGame`, `openLoopTrajectory`, `openLoopTrajectory_succ`.
- Eq. (`\ref{eq:cost_j}`): `stageCost`, `infiniteHorizonCost`.
- Closed-loop rollout and Eq. (`\ref{eq:value_function_0}`): `policySum`, `otherPolicySum`,
  `closedLoopGain`, `feedbackRollout`, `feedbackRollout_eq_pow`,
  `openLoopTrajectory_feedback_eq`, `valueFun`, `infiniteHorizonCost_feedback_eq_valueFun`,
  `mul_closedLoopGain_sq_lt_one_iff`, `valueFun_eq_of_abs_lt`, `valueFun_eq_top_of_le_abs`,
  `valueFun_lt_top_iff`.
- Definition (`\ref{def:stable_fne}`), Eq. (`\ref{eq:stability_oc}`): `IsFNE`, `IsStableFNE`,
  `isFNE_iff_forall_isNashEquilibrium`, `abs_closedLoopGain_lt_inv_sqrt_of_isFNE`.
- Proposition (`\ref{prop:problem_statement}`), Eqs. (`\ref{eq:stable_FNE_sys}`),
  (`\ref{eq:best_response}`), (`\ref{eq:value_function}`), (`\ref{eq:NEC}`): `bestResponseFOC`,
  `hasDerivAt_realValueFun`, `value_num_diff_eq`,
  `isFNE_iff_forall_bestResponseFOC_of_abs_lt`, `isStableFNE_of_abs_lt_of_bestResponseFOC`,
  `isStableFNE_iff_forall_bestResponseFOC_and_abs_lt`.
- Nonvanishing FNE policies and closed-loop gain for $a \ne 0$:
  `closedLoopGain_ne_zero_of_isFNE_of_a_ne_zero`, `ne_zero_of_isFNE_of_a_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open PaperLib

namespace Papers.arxiv_2606_13087

/-! ### Game parameters -/

/-- Parameters of a scalar discounted $N$-player linear-quadratic game with state dynamics
$x_{t+1} = a x_t + \sum_{i=1}^N u_{i,t}$, discount factor $\gamma \in (0, 1]$, and strictly
positive player cost weights $\sigma_i, r_i > 0$. -/
@[ext]
structure DiscountedLQGame (N : ℕ) where
  /-- Scalar open-loop state transition coefficient $a \in \mathbb{R}$. -/
  a : ℝ
  /-- Discount factor $\gamma \in (0, 1]$. -/
  γ : ℝ
  /-- Strict positivity of the discount factor: $0 < \gamma$. -/
  γ_pos : 0 < γ
  /-- Upper bound on the discount factor: $\gamma \le 1$. -/
  γ_le_one : γ ≤ 1
  /-- State quadratic cost weights $\sigma_i > 0$ for each player $i \in \mathrm{Fin}\ N$. -/
  σ : Fin N → ℝ
  /-- Strict positivity of the state cost weights: $\forall i,\, 0 < \sigma_i$. -/
  σ_pos : ∀ i, 0 < σ i
  /-- Stage cost scaling weights $r_i > 0$ for each player $i \in \mathrm{Fin}\ N$. -/
  r : Fin N → ℝ
  /-- Strict positivity of the stage cost scaling weights: $\forall i,\, 0 < r_i$. -/
  r_pos : ∀ i, 0 < r i

namespace DiscountedLQGame

variable {N : ℕ}

/-- The discount factor `G.γ` is nonzero. -/
lemma γ_ne_zero (G : DiscountedLQGame N) : G.γ ≠ 0 :=
  G.γ_pos.ne'

/-- Each player's state weight `G.σ i` is nonzero. -/
lemma σ_ne_zero (G : DiscountedLQGame N) (i : Fin N) : G.σ i ≠ 0 :=
  (G.σ_pos i).ne'

/-- Each player's stage scaling weight `G.r i` is nonzero. -/
lemma r_ne_zero (G : DiscountedLQGame N) (i : Fin N) : G.r i ≠ 0 :=
  (G.r_pos i).ne'

/-- The square root `√G.γ` is strictly positive. -/
lemma sqrt_γ_pos (G : DiscountedLQGame N) : 0 < √G.γ :=
  Real.sqrt_pos.mpr G.γ_pos

/-- The square root `√G.γ` is nonzero. -/
lemma sqrt_γ_ne_zero (G : DiscountedLQGame N) : √G.γ ≠ 0 :=
  G.sqrt_γ_pos.ne'

/-- Because $0 < \gamma \le 1$, the convergence threshold satisfies $1 \le 1 / \sqrt{\gamma}$. -/
lemma one_le_inv_sqrt_γ (G : DiscountedLQGame N) : 1 ≤ 1 / √G.γ :=
  (one_le_div G.sqrt_γ_pos).mpr (Real.sqrt_le_one.mpr G.γ_le_one)

end DiscountedLQGame

/-! ### Policy aggregates and trajectories -/

section PolicySums

/-- Aggregate feedback gain $S = \sum_{i=1}^N k_i$ of a linear feedback profile `k : Fin N → ℝ`. -/
def policySum {N : ℕ} (k : Fin N → ℝ) : ℝ :=
  ∑ i, k i

/-- Definitional identity for `policySum`. -/
theorem policySum_def {N : ℕ} (k : Fin N → ℝ) :
    policySum k = ∑ i, k i :=
  rfl

/-- For zero players, `policySum` vanishes identically. -/
@[simp]
lemma policySum_zero (k : Fin 0 → ℝ) :
    policySum k = 0 := by
  simp [policySum_def]

/-- Sum of opponents' feedback gains $S_{-i} = \sum_{j \ne i} k_j$ relative to player `i`. -/
def otherPolicySum {N : ℕ} (k : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, k j

/-- Definitional identity for `otherPolicySum`. -/
theorem otherPolicySum_def {N : ℕ} (k : Fin N → ℝ) (i : Fin N) :
    otherPolicySum k i = ∑ j ∈ Finset.univ.erase i, k j :=
  rfl

/-- Decomposition of the aggregate feedback gain into player `i`'s gain and `otherPolicySum k i`:
`policySum k = k i + otherPolicySum k i`. -/
theorem policySum_eq_add_otherPolicySum {N : ℕ} (k : Fin N → ℝ) (i : Fin N) :
    policySum k = k i + otherPolicySum k i :=
  (Finset.add_sum_erase Finset.univ k (Finset.mem_univ i)).symm

/-- Unilateral updates to player `i`'s gain leave `otherPolicySum k i` unchanged. -/
@[simp]
lemma otherPolicySum_update_self {N : ℕ} (k : Fin N → ℝ) (i : Fin N) (ki : ℝ) :
    otherPolicySum (Function.update k i ki) i = otherPolicySum k i := by
  rw [otherPolicySum_def, otherPolicySum_def]
  exact Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) ki k

/-- Aggregate feedback gain under a unilateral deviation `Function.update k i ki` equals
`ki + otherPolicySum k i`. -/
theorem policySum_update_eq {N : ℕ} (k : Fin N → ℝ) (i : Fin N) (ki : ℝ) :
    policySum (Function.update k i ki) = ki + otherPolicySum k i := by
  rw [policySum_eq_add_otherPolicySum (Function.update k i ki) i, Function.update_self,
    otherPolicySum_update_self]

end PolicySums

namespace DiscountedLQGame

variable {N : ℕ}

/-- Open-loop scalar state trajectory starting at `x₀` under player control sequence
`u : ℕ → Fin N → ℝ`, evolving via `x (t + 1) = G.a * x t + ∑ i, u t i`. -/
def openLoopTrajectory (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ) : ℕ → ℝ :=
  Dynamics.stateRollout (fun _ x ut ↦ G.a * x + ∑ i, ut i) x₀ u

/-- Definitional identity for `DiscountedLQGame.openLoopTrajectory`. -/
theorem openLoopTrajectory_def (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ) :
    G.openLoopTrajectory x₀ u =
      Dynamics.stateRollout (fun _ x ut ↦ G.a * x + ∑ i, ut i) x₀ u :=
  rfl

/-- At time `0`, `DiscountedLQGame.openLoopTrajectory` equals the initial state `x₀`. -/
@[simp, grind =]
lemma openLoopTrajectory_zero (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ) :
    G.openLoopTrajectory x₀ u 0 = x₀ :=
  rfl

/-- One-step state transition equation for `DiscountedLQGame.openLoopTrajectory`. -/
@[simp, grind =]
lemma openLoopTrajectory_succ (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ) (t : ℕ) :
    G.openLoopTrajectory x₀ u (t + 1) = G.a * G.openLoopTrajectory x₀ u t + ∑ i, u t i :=
  rfl

/-- Closed-loop scalar state transition coefficient $a_{\mathrm{cl}}(k) = a + \sum_{i=1}^N k_i$. -/
def closedLoopGain (G : DiscountedLQGame N) (k : Fin N → ℝ) : ℝ :=
  G.a + policySum k

/-- Definitional identity for `DiscountedLQGame.closedLoopGain`. -/
theorem closedLoopGain_def (G : DiscountedLQGame N) (k : Fin N → ℝ) :
    G.closedLoopGain k = G.a + policySum k :=
  rfl

/-- For zero players, `closedLoopGain` reduces to the open-loop coefficient `G.a`. -/
@[simp]
lemma closedLoopGain_zero_players (G : DiscountedLQGame 0) (k : Fin 0 → ℝ) :
    G.closedLoopGain k = G.a := by
  simp [closedLoopGain_def]

/-- Decomposition of `closedLoopGain` isolating player `i`'s feedback gain:
`G.closedLoopGain k = G.a + k i + otherPolicySum k i`. -/
theorem closedLoopGain_eq_add_otherPolicySum (G : DiscountedLQGame N) (k : Fin N → ℝ) (i : Fin N) :
    G.closedLoopGain k = G.a + k i + otherPolicySum k i := by
  rw [closedLoopGain_def, policySum_eq_add_otherPolicySum k i, add_assoc]

/-- Closed-loop gain under a unilateral deviation `Function.update k i ki`. -/
theorem closedLoopGain_update_eq (G : DiscountedLQGame N) (k : Fin N → ℝ) (i : Fin N) (ki : ℝ) :
    G.closedLoopGain (Function.update k i ki) = G.a + ki + otherPolicySum k i := by
  rw [closedLoopGain_def, policySum_update_eq, ← add_assoc]

/-- Closed-loop scalar state trajectory starting at `x₀` under linear state-feedback profile `k`,
evolving via `x (t + 1) = G.closedLoopGain k * x t`. -/
def feedbackRollout (G : DiscountedLQGame N) (k : Fin N → ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  Dynamics.stateRollout (fun _ x (_ : Unit) ↦ G.closedLoopGain k * x) x₀ (fun _ ↦ ())

/-- Definitional identity for `DiscountedLQGame.feedbackRollout`. -/
theorem feedbackRollout_def (G : DiscountedLQGame N) (k : Fin N → ℝ) (x₀ : ℝ) :
    G.feedbackRollout k x₀ =
      Dynamics.stateRollout (fun _ x (_ : Unit) ↦ G.closedLoopGain k * x) x₀ (fun _ ↦ ()) :=
  rfl

/-- At time `0`, `DiscountedLQGame.feedbackRollout` equals the initial state `x₀`. -/
@[simp, grind =]
lemma feedbackRollout_zero (G : DiscountedLQGame N) (k : Fin N → ℝ) (x₀ : ℝ) :
    G.feedbackRollout k x₀ 0 = x₀ :=
  rfl

/-- One-step transition equation for `DiscountedLQGame.feedbackRollout`. -/
@[simp, grind =]
lemma feedbackRollout_succ (G : DiscountedLQGame N) (k : Fin N → ℝ) (x₀ : ℝ) (t : ℕ) :
    G.feedbackRollout k x₀ (t + 1) = G.closedLoopGain k * G.feedbackRollout k x₀ t :=
  rfl

/-- Explicit power formula $x_t = a_{\mathrm{cl}}(k)^t x_0$ for the closed-loop rollout. -/
theorem feedbackRollout_eq_pow (G : DiscountedLQGame N) (k : Fin N → ℝ) (x₀ : ℝ) (t : ℕ) :
    G.feedbackRollout k x₀ t = (G.closedLoopGain k) ^ t * x₀ := by
  induction t with
  | zero => simp
  | succ t ih => rw [feedbackRollout_succ, ih, pow_succ', mul_assoc]

/-- Open-loop rollout under linear feedback controls $u_{i,t} = k_i x_t$ coincides with
`DiscountedLQGame.feedbackRollout`. -/
theorem openLoopTrajectory_feedback_eq (G : DiscountedLQGame N) (k : Fin N → ℝ) (x₀ : ℝ) :
    G.openLoopTrajectory x₀ (fun t i ↦ k i * G.feedbackRollout k x₀ t) =
      G.feedbackRollout k x₀ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [openLoopTrajectory_succ, ih, feedbackRollout_succ, closedLoopGain_def, policySum_def,
      ← Finset.sum_mul, add_mul]

/-- Pointwise evaluation of `openLoopTrajectory_feedback_eq`. -/
@[simp]
lemma openLoopTrajectory_feedback_apply (G : DiscountedLQGame N) (k : Fin N → ℝ) (x₀ : ℝ)
    (t : ℕ) :
    G.openLoopTrajectory x₀ (fun s i ↦ k i * G.feedbackRollout k x₀ s) t =
      G.feedbackRollout k x₀ t :=
  congr_fun (G.openLoopTrajectory_feedback_eq k x₀) t

/-! ### Stage cost, infinite-horizon cost, and closed-loop value function -/

/-- Discounted quadratic stage cost $\gamma^t r_i (\sigma_i x_t^2 + u_{i,t}^2)$ for player `i`
at time step `t` along open-loop control sequence `u`. -/
def stageCost (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ) (i : Fin N) (t : ℕ) : ℝ :=
  G.γ ^ t * G.r i * (G.σ i * (G.openLoopTrajectory x₀ u t) ^ 2 + (u t i) ^ 2)

/-- Definitional identity for `DiscountedLQGame.stageCost`. -/
theorem stageCost_def (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ) (i : Fin N)
    (t : ℕ) :
    G.stageCost x₀ u i t =
      G.γ ^ t * G.r i * (G.σ i * (G.openLoopTrajectory x₀ u t) ^ 2 + (u t i) ^ 2) :=
  rfl

/-- At time `0`, `DiscountedLQGame.stageCost` reduces to
`G.r i * (G.σ i * x₀ ^ 2 + (u 0 i) ^ 2)`. -/
@[simp]
lemma stageCost_zero_time (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ) (i : Fin N) :
    G.stageCost x₀ u i 0 = G.r i * (G.σ i * x₀ ^ 2 + (u 0 i) ^ 2) := by
  simp [stageCost_def]

/-- Every stage cost `G.stageCost x₀ u i t` is nonnegative. -/
theorem stageCost_nonneg (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ) (i : Fin N)
    (t : ℕ) :
    0 ≤ G.stageCost x₀ u i t := by
  rw [stageCost_def]
  refine mul_nonneg (mul_nonneg (pow_nonneg G.γ_pos.le t) (G.r_pos i).le) ?_
  exact add_nonneg (mul_nonneg (G.σ_pos i).le (sq_nonneg _)) (sq_nonneg _)

/-- Stage cost along linear feedback controls $u_{j,t} = k_j x_t$ simplifies to
$x_0^2 r_i (\sigma_i + k_i^2) (\gamma a_{\mathrm{cl}}(k)^2)^t$. -/
theorem stageCost_feedback_eq (G : DiscountedLQGame N) (x₀ : ℝ) (k : Fin N → ℝ) (i : Fin N)
    (t : ℕ) :
    G.stageCost x₀ (fun s j ↦ k j * G.feedbackRollout k x₀ s) i t =
      x₀ ^ 2 * G.r i * (G.σ i + (k i) ^ 2) * (G.γ * (G.closedLoopGain k) ^ 2) ^ t := by
  rw [stageCost_def, openLoopTrajectory_feedback_apply, feedbackRollout_eq_pow]
  ring

/-- Infinite-horizon discounted quadratic cost $J_i(x_0, u) \in \mathbb{R}_{\ge 0}^\infty$ for
player `i` along an open-loop control sequence `u`. -/
def infiniteHorizonCost (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ)
    (i : Fin N) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (G.stageCost x₀ u i t)

/-- Definitional identity for `DiscountedLQGame.infiniteHorizonCost`. -/
theorem infiniteHorizonCost_def (G : DiscountedLQGame N) (x₀ : ℝ) (u : ℕ → Fin N → ℝ)
    (i : Fin N) :
    G.infiniteHorizonCost x₀ u i = ∑' t : ℕ, ENNReal.ofReal (G.stageCost x₀ u i t) :=
  rfl

/-- Starting from $x_0 = 0$ with identically zero control, the infinite-horizon cost vanishes. -/
@[simp]
lemma infiniteHorizonCost_zero (G : DiscountedLQGame N) (i : Fin N) :
    G.infiniteHorizonCost 0 0 i = 0 := by
  have htraj : ∀ t : ℕ, G.openLoopTrajectory 0 0 t = 0 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => simp [ih]
  simp [infiniteHorizonCost_def, stageCost_def, htraj]

/-- Closed-loop value function $V_i(x_0; k) \in \mathbb{R}_{\ge 0}^\infty$ for player `i`
under linear state-feedback profile `k : Fin N → ℝ`. -/
def valueFun (G : DiscountedLQGame N) (x₀ : ℝ) (i : Fin N) (k : Fin N → ℝ) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal
    (x₀ ^ 2 * G.r i * (G.σ i + (k i) ^ 2) * (G.γ * (G.closedLoopGain k) ^ 2) ^ t)

/-- Definitional identity for `DiscountedLQGame.valueFun`. -/
theorem valueFun_def (G : DiscountedLQGame N) (x₀ : ℝ) (i : Fin N) (k : Fin N → ℝ) :
    G.valueFun x₀ i k =
      ∑' t : ℕ, ENNReal.ofReal
        (x₀ ^ 2 * G.r i * (G.σ i + (k i) ^ 2) * (G.γ * (G.closedLoopGain k) ^ 2) ^ t) :=
  rfl

/-- The infinite-horizon cost of the linear feedback rollout equals `DiscountedLQGame.valueFun`. -/
theorem infiniteHorizonCost_feedback_eq_valueFun (G : DiscountedLQGame N) (x₀ : ℝ)
    (i : Fin N) (k : Fin N → ℝ) :
    G.infiniteHorizonCost x₀ (fun t j ↦ k j * G.feedbackRollout k x₀ t) i =
      G.valueFun x₀ i k := by
  simp only [infiniteHorizonCost_def, valueFun_def, stageCost_feedback_eq]

/-- Geometric ratio condition $\gamma a_{\mathrm{cl}}(k)^2 < 1$ holds if and only if
$|a_{\mathrm{cl}}(k)| < 1 / \sqrt{\gamma}$. -/
theorem mul_closedLoopGain_sq_lt_one_iff (G : DiscountedLQGame N) (k : Fin N → ℝ) :
    G.γ * (G.closedLoopGain k) ^ 2 < 1 ↔ |G.closedLoopGain k| < 1 / √G.γ := by
  have hprod : 0 ≤ √G.γ * |G.closedLoopGain k| := mul_nonneg G.sqrt_γ_pos.le (abs_nonneg _)
  have hsq : G.γ * (G.closedLoopGain k) ^ 2 = (√G.γ * |G.closedLoopGain k|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt G.γ_pos.le, sq_abs]
  rw [hsq, lt_div_iff₀' G.sqrt_γ_pos, ← one_pow 2, sq_lt_sq, abs_of_nonneg hprod, abs_one,
    one_pow]

/-- Closed-form evaluation of `DiscountedLQGame.valueFun` when
$|a_{\mathrm{cl}}(k)| < 1 / \sqrt{\gamma}$. -/
theorem valueFun_eq_of_abs_lt (G : DiscountedLQGame N) (x₀ : ℝ) (i : Fin N) (k : Fin N → ℝ)
    (h : |G.closedLoopGain k| < 1 / √G.γ) :
    G.valueFun x₀ i k =
      ENNReal.ofReal
        (x₀ ^ 2 * G.r i * (G.σ i + (k i) ^ 2) / (1 - G.γ * (G.closedLoopGain k) ^ 2)) := by
  rw [valueFun_def]
  set c : ℝ := x₀ ^ 2 * G.r i * (G.σ i + (k i) ^ 2)
  set q : ℝ := G.γ * (G.closedLoopGain k) ^ 2
  have hc : 0 ≤ c :=
    mul_nonneg (mul_nonneg (sq_nonneg x₀) (G.r_pos i).le) (add_nonneg (G.σ_pos i).le (sq_nonneg _))
  have hq0 : 0 ≤ q := mul_nonneg G.γ_pos.le (sq_nonneg _)
  have hq1 : q < 1 := (G.mul_closedLoopGain_sq_lt_one_iff k).mpr h
  have hnonneg : ∀ t : ℕ, 0 ≤ c * q ^ t := fun t ↦ mul_nonneg hc (pow_nonneg hq0 t)
  have hsum : HasSum (fun t : ℕ ↦ c * q ^ t) (c / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left c
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq]

/-- Starting from $x_0 = 0$, the closed-loop value function vanishes identically. -/
@[simp]
lemma valueFun_zero_state (G : DiscountedLQGame N) (i : Fin N) (k : Fin N → ℝ) :
    G.valueFun 0 i k = 0 := by
  simp [valueFun_def]

/-- For a nonzero initial state $x_0 \ne 0$, if $|a_{\mathrm{cl}}(k)| \ge 1 / \sqrt{\gamma}$,
then `G.valueFun x₀ i k = ⊤`. -/
theorem valueFun_eq_top_of_le_abs (G : DiscountedLQGame N) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (i : Fin N)
    (k : Fin N → ℝ) (h : 1 / √G.γ ≤ |G.closedLoopGain k|) :
    G.valueFun x₀ i k = ⊤ := by
  rw [valueFun_def]
  set c : ℝ := x₀ ^ 2 * G.r i * (G.σ i + (k i) ^ 2)
  set q : ℝ := G.γ * (G.closedLoopGain k) ^ 2
  have hc_pos : 0 < c := by
    refine mul_pos (mul_pos (sq_pos_of_ne_zero hx₀) (G.r_pos i)) ?_
    exact add_pos_of_pos_of_nonneg (G.σ_pos i) (sq_nonneg _)
  have hq_ge : 1 ≤ q := by
    by_contra! hlt
    exact h.not_gt ((G.mul_closedLoopGain_sq_lt_one_iff k).mp hlt)
  have hterm : (fun _ : ℕ ↦ ENNReal.ofReal c) ≤ fun t : ℕ ↦ ENNReal.ofReal (c * q ^ t) :=
    fun t ↦ ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hq_ge))
  have htop : ∑' _ : ℕ, ENNReal.ofReal c = ⊤ := by
    simp [ENNReal.tsum_const, (ENNReal.ofReal_pos.mpr hc_pos).ne']
  exact top_le_iff.mp (htop ▸ tsum_le_tsum hterm)

/-- For $x_0 \ne 0$, the closed-loop value function is finite if and only if
$|a_{\mathrm{cl}}(k)| < 1 / \sqrt{\gamma}$. -/
theorem valueFun_lt_top_iff (G : DiscountedLQGame N) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (i : Fin N)
    (k : Fin N → ℝ) :
    G.valueFun x₀ i k < ⊤ ↔ |G.closedLoopGain k| < 1 / √G.γ := by
  refine ⟨fun hlt ↦ ?_, fun habs ↦ ?_⟩
  · by_contra! hle
    exact hlt.ne (G.valueFun_eq_top_of_le_abs hx₀ i k hle)
  · rw [G.valueFun_eq_of_abs_lt x₀ i k habs]
    exact ENNReal.ofReal_lt_top

/-! ### Feedback Nash equilibria and closed-loop stability -/

/-- A linear feedback profile `kStar : Fin N → ℝ` is a feedback Nash equilibrium (FNE) if for
every initial state `x₀ : ℝ`, every player `i : Fin N`, and every unilateral deviation `ki : ℝ`,
`G.valueFun x₀ i kStar ≤ G.valueFun x₀ i (Function.update kStar i ki)`. -/
def IsFNE (G : DiscountedLQGame N) (kStar : Fin N → ℝ) : Prop :=
  ∀ (x₀ : ℝ) (i : Fin N) (ki : ℝ),
    G.valueFun x₀ i kStar ≤ G.valueFun x₀ i (Function.update kStar i ki)

/-- Definitional identity for `DiscountedLQGame.IsFNE`. -/
theorem isFNE_def (G : DiscountedLQGame N) (kStar : Fin N → ℝ) :
    G.IsFNE kStar =
      (∀ (x₀ : ℝ) (i : Fin N) (ki : ℝ),
        G.valueFun x₀ i kStar ≤ G.valueFun x₀ i (Function.update kStar i ki)) :=
  rfl

/-- Logical characterization of `DiscountedLQGame.IsFNE`. -/
@[simp, grind =]
theorem isFNE_iff (G : DiscountedLQGame N) (kStar : Fin N → ℝ) :
    G.IsFNE kStar ↔
      ∀ (x₀ : ℝ) (i : Fin N) (ki : ℝ),
        G.valueFun x₀ i kStar ≤ G.valueFun x₀ i (Function.update kStar i ki) :=
  Iff.rfl

/-- Bridge between `DiscountedLQGame.IsFNE` and `GameTheory.IsNashEquilibrium` for the
order-dual cost game across all initial states `x₀ : ℝ`. -/
theorem isFNE_iff_forall_isNashEquilibrium (G : DiscountedLQGame N) (kStar : Fin N → ℝ) :
    G.IsFNE kStar ↔
      ∀ x₀ : ℝ,
        GameTheory.IsNashEquilibrium (fun i k ↦ OrderDual.toDual (G.valueFun x₀ i k)) kStar := by
  simp only [isFNE_iff, GameTheory.isNashEquilibrium_iff, OrderDual.toDual_le_toDual]

/-- A feedback Nash equilibrium `kStar` is a stable FNE if in addition the induced closed-loop
dynamics are Schur-stable: $|a_{\mathrm{cl}}(k^\star)| < 1$. -/
def IsStableFNE (G : DiscountedLQGame N) (kStar : Fin N → ℝ) : Prop :=
  G.IsFNE kStar ∧ |G.closedLoopGain kStar| < 1

/-- Definitional identity for `DiscountedLQGame.IsStableFNE`. -/
theorem isStableFNE_def (G : DiscountedLQGame N) (kStar : Fin N → ℝ) :
    G.IsStableFNE kStar = (G.IsFNE kStar ∧ |G.closedLoopGain kStar| < 1) :=
  rfl

/-- Logical characterization of `DiscountedLQGame.IsStableFNE`. -/
@[simp, grind =]
theorem isStableFNE_iff (G : DiscountedLQGame N) (kStar : Fin N → ℝ) :
    G.IsStableFNE kStar ↔ G.IsFNE kStar ∧ |G.closedLoopGain kStar| < 1 :=
  Iff.rfl

/-- When $N > 0$, every feedback Nash equilibrium `kStar` yields finite closed-loop cost, and
therefore satisfies $|a_{\mathrm{cl}}(k^\star)| < 1 / \sqrt{\gamma}$. -/
theorem abs_closedLoopGain_lt_inv_sqrt_of_isFNE (hN : 0 < N) (G : DiscountedLQGame N)
    (kStar : Fin N → ℝ) (hfne : G.IsFNE kStar) :
    |G.closedLoopGain kStar| < 1 / √G.γ := by
  let i : Fin N := ⟨0, hN⟩
  let ki : ℝ := -G.a - otherPolicySum kStar i
  have hgain : G.closedLoopGain (Function.update kStar i ki) = 0 := by
    rw [closedLoopGain_update_eq]
    dsimp [ki]
    ring
  have habs : |G.closedLoopGain (Function.update kStar i ki)| < 1 / √G.γ := by
    rw [hgain, abs_zero]
    exact div_pos one_pos G.sqrt_γ_pos
  have hlt_top : G.valueFun 1 i (Function.update kStar i ki) < ⊤ :=
    (G.valueFun_lt_top_iff one_ne_zero i _).mpr habs
  exact (G.valueFun_lt_top_iff one_ne_zero i kStar).mp ((hfne 1 i ki).trans_lt hlt_top)

/-! ### Best-response first-order conditions and polynomial characterization -/

/-- Best-response first-order optimality polynomial $f_i(k_i, k_{-i})$ for player `i`, given by
$-\gamma k_i^2 (a + S_{-i}) + \gamma \sigma_i (a + S_{-i}) -
k_i (\gamma (a + S_{-i})^2 - \gamma \sigma_i - 1)$. -/
def bestResponseFOC (G : DiscountedLQGame N) (i : Fin N) (k : Fin N → ℝ) : ℝ :=
  -G.γ * (k i) ^ 2 * (G.a + otherPolicySum k i) +
    G.γ * G.σ i * (G.a + otherPolicySum k i) -
    k i * (G.γ * (G.a + otherPolicySum k i) ^ 2 - G.γ * G.σ i - 1)

/-- Definitional identity for `DiscountedLQGame.bestResponseFOC`. -/
theorem bestResponseFOC_def (G : DiscountedLQGame N) (i : Fin N) (k : Fin N → ℝ) :
    G.bestResponseFOC i k =
      -G.γ * (k i) ^ 2 * (G.a + otherPolicySum k i) +
        G.γ * G.σ i * (G.a + otherPolicySum k i) -
        k i * (G.γ * (G.a + otherPolicySum k i) ^ 2 - G.γ * G.σ i - 1) :=
  rfl

/-- At the zero feedback policy `0`, `DiscountedLQGame.bestResponseFOC` evaluates to
`G.γ * G.σ i * G.a`. -/
@[simp]
lemma bestResponseFOC_zero_policy (G : DiscountedLQGame N) (i : Fin N) :
    G.bestResponseFOC i 0 = G.γ * G.σ i * G.a := by
  simp [bestResponseFOC_def, otherPolicySum_def]

/-- Closed-loop gain form of `DiscountedLQGame.bestResponseFOC`:
$f_i(k_i, k_{-i}) = \gamma a_{\mathrm{cl}}(k) (\sigma_i + k_i^2) +
k_i (1 - \gamma a_{\mathrm{cl}}(k)^2)$. -/
theorem bestResponseFOC_eq_closedLoopGain (G : DiscountedLQGame N) (i : Fin N) (k : Fin N → ℝ) :
    G.bestResponseFOC i k =
      G.γ * G.closedLoopGain k * (G.σ i + (k i) ^ 2) +
        k i * (1 - G.γ * (G.closedLoopGain k) ^ 2) := by
  rw [bestResponseFOC_def, G.closedLoopGain_eq_add_otherPolicySum k i]
  ring

/-- Derivative of player `i`'s rational closed-loop value function with respect to unilateral
policy variations around `k i` in the convergence regime
$|a_{\mathrm{cl}}(k)| < 1 / \sqrt{\gamma}$. -/
theorem hasDerivAt_realValueFun (G : DiscountedLQGame N) (x₀ : ℝ) (i : Fin N) (k : Fin N → ℝ)
    (h : |G.closedLoopGain k| < 1 / √G.γ) :
    HasDerivAt
      (fun ki ↦
        x₀ ^ 2 * G.r i * (G.σ i + ki ^ 2) /
          (1 - G.γ * (G.closedLoopGain (Function.update k i ki)) ^ 2))
      (2 * x₀ ^ 2 * G.r i * G.bestResponseFOC i k /
        (1 - G.γ * (G.closedLoopGain k) ^ 2) ^ 2)
      (k i) := by
  have hfun :
      (fun ki ↦
        x₀ ^ 2 * G.r i * (G.σ i + ki ^ 2) /
          (1 - G.γ * (G.closedLoopGain (Function.update k i ki)) ^ 2)) =
      (fun ki ↦
        x₀ ^ 2 * G.r i * (G.σ i + ki ^ 2) /
          (1 - G.γ * (G.a + ki + otherPolicySum k i) ^ 2)) := by
    funext ki
    rw [closedLoopGain_update_eq]
  rw [hfun]
  have hu :
      HasDerivAt (fun ki ↦ x₀ ^ 2 * G.r i * (G.σ i + ki ^ 2))
        (x₀ ^ 2 * G.r i * (2 * k i)) (k i) := by
    have hsq : HasDerivAt (fun ki : ℝ ↦ ki ^ 2) (2 * k i) (k i) := by
      simpa using (hasDerivAt_pow 2 (k i))
    exact (hsq.const_add (G.σ i)).const_mul (x₀ ^ 2 * G.r i)
  have hv :
      HasDerivAt (fun ki ↦ 1 - G.γ * (G.a + ki + otherPolicySum k i) ^ 2)
        (-2 * G.γ * G.closedLoopGain k) (k i) := by
    have hlin : HasDerivAt (fun ki ↦ G.a + ki + otherPolicySum k i) 1 (k i) :=
      ((hasDerivAt_id (k i)).const_add G.a).add_const (otherPolicySum k i)
    have hlin_sq :
        HasDerivAt (fun ki ↦ (G.a + ki + otherPolicySum k i) ^ 2)
          (2 * G.closedLoopGain k) (k i) := by
      refine (hlin.pow 2).congr_deriv ?_
      rw [G.closedLoopGain_eq_add_otherPolicySum k i]
      ring
    refine (hlin_sq.const_mul G.γ |>.const_sub 1).congr_deriv ?_
    ring
  have hv_ne : 1 - G.γ * (G.a + k i + otherPolicySum k i) ^ 2 ≠ 0 := by
    rw [← G.closedLoopGain_eq_add_otherPolicySum k i]
    exact sub_ne_zero.mpr ((G.mul_closedLoopGain_sq_lt_one_iff k).mpr h).ne'
  refine (hu.div hv hv_ne).congr_deriv ?_
  rw [← G.closedLoopGain_eq_add_otherPolicySum k i, bestResponseFOC_eq_closedLoopGain]
  ring

/-- Exact polynomial completion-of-squares identity governing unilateral cost differences:
for $c = a + S_{-i}$,
$(\sigma_i + k_i'^2)(1 - \gamma(c + k_i)^2) - (\sigma_i + k_i^2)(1 - \gamma(c + k_i')^2)$ equals
$2(k_i' - k_i) f_i(k_i, k_{-i}) +
(k_i' - k_i)^2 ((1 - \gamma a_{\mathrm{cl}}(k)^2) + \gamma(\sigma_i + k_i^2))$. -/
theorem value_num_diff_eq (G : DiscountedLQGame N) (i : Fin N) (k : Fin N → ℝ) (ki : ℝ) :
    let c := G.a + otherPolicySum k i
    (G.σ i + ki ^ 2) * (1 - G.γ * (c + k i) ^ 2) -
        (G.σ i + (k i) ^ 2) * (1 - G.γ * (c + ki) ^ 2) =
      2 * (ki - k i) * G.bestResponseFOC i k +
        (ki - k i) ^ 2 *
          ((1 - G.γ * (G.closedLoopGain k) ^ 2) + G.γ * (G.σ i + (k i) ^ 2)) := by
  intro c
  rw [bestResponseFOC_def, G.closedLoopGain_eq_add_otherPolicySum k i]
  dsimp only [c]
  ring

/-- In the convergence regime $|a_{\mathrm{cl}}(k)| < 1 / \sqrt{\gamma}$, `k` is a feedback Nash
equilibrium if and only if `G.bestResponseFOC i k = 0` for every player `i`. -/
theorem isFNE_iff_forall_bestResponseFOC_of_abs_lt (G : DiscountedLQGame N) (k : Fin N → ℝ)
    (h : |G.closedLoopGain k| < 1 / √G.γ) :
    G.IsFNE k ↔ ∀ i, G.bestResponseFOC i k = 0 := by
  refine ⟨fun hfne i ↦ ?_, fun hfoc x₀ i ki ↦ ?_⟩
  · let g : ℝ → ℝ := fun ki ↦
      1 ^ 2 * G.r i * (G.σ i + ki ^ 2) /
        (1 - G.γ * (G.closedLoopGain (Function.update k i ki)) ^ 2)
    have hcont : Continuous (fun ki ↦ G.γ * (G.closedLoopGain (Function.update k i ki)) ^ 2) := by
      have hfun :
          (fun ki ↦ G.γ * (G.closedLoopGain (Function.update k i ki)) ^ 2) =
          (fun ki ↦ G.γ * (G.a + ki + otherPolicySum k i) ^ 2) := by
        funext ki
        rw [closedLoopGain_update_eq]
      rw [hfun]
      fun_prop
    have hlt0 : G.γ * (G.closedLoopGain (Function.update k i (k i))) ^ 2 < 1 := by
      rw [Function.update_eq_self]
      exact (G.mul_closedLoopGain_sq_lt_one_iff k).mpr h
    have hev :
        ∀ᶠ ki in nhds (k i), G.γ * (G.closedLoopGain (Function.update k i ki)) ^ 2 < 1 :=
      (isOpen_lt hcont continuous_const).mem_nhds hlt0
    have hmin : IsLocalMin g (k i) := by
      refine hev.mono fun ki hki ↦ ?_
      have habs_ki : |G.closedLoopGain (Function.update k i ki)| < 1 / √G.γ :=
        (G.mul_closedLoopGain_sq_lt_one_iff (Function.update k i ki)).mp hki
      have hg_nonneg : 0 ≤ g ki := by
        dsimp [g]
        refine div_nonneg ?_ (sub_nonneg.mpr hki.le)
        exact mul_nonneg (mul_nonneg (sq_nonneg 1) (G.r_pos i).le)
          (add_nonneg (G.σ_pos i).le (sq_nonneg ki))
      have hgk :
          g (k i) =
            1 ^ 2 * G.r i * (G.σ i + (k i) ^ 2) / (1 - G.γ * (G.closedLoopGain k) ^ 2) := by
        simp [g]
      have hval := hfne 1 i ki
      rw [G.valueFun_eq_of_abs_lt 1 i k h,
        G.valueFun_eq_of_abs_lt 1 i (Function.update k i ki) habs_ki,
        Function.update_self, ← hgk] at hval
      exact (ENNReal.ofReal_le_ofReal_iff hg_nonneg).mp hval
    have hderiv0 := hmin.hasDerivAt_eq_zero (G.hasDerivAt_realValueFun 1 i k h)
    have hden_ne : (1 - G.γ * (G.closedLoopGain k) ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.mpr ((G.mul_closedLoopGain_sq_lt_one_iff k).mpr h).ne')
    have hnum0 : 2 * 1 ^ 2 * G.r i * G.bestResponseFOC i k = 0 :=
      (div_eq_zero_iff.mp hderiv0).resolve_right hden_ne
    rcases mul_eq_zero.mp hnum0 with hpre | hfoc_i
    · rcases mul_eq_zero.mp hpre with h2 | hr
      · norm_num at h2
      · exact absurd hr (G.r_ne_zero i)
    · exact hfoc_i
  · by_cases hx₀ : x₀ = 0
    · subst hx₀
      simp only [valueFun_zero_state, zero_le]
    · rcases le_or_gt (1 / √G.γ) |G.closedLoopGain (Function.update k i ki)| with hle | habs'
      · rw [G.valueFun_eq_top_of_le_abs hx₀ i (Function.update k i ki) hle]
        exact le_top
      · rw [G.valueFun_eq_of_abs_lt x₀ i k h,
          G.valueFun_eq_of_abs_lt x₀ i (Function.update k i ki) habs',
          Function.update_self]
        refine ENNReal.ofReal_le_ofReal ?_
        set d₁ : ℝ := 1 - G.γ * (G.closedLoopGain k) ^ 2
        set d₂ : ℝ := 1 - G.γ * (G.closedLoopGain (Function.update k i ki)) ^ 2
        have hd₁ : 0 < d₁ := sub_pos.mpr ((G.mul_closedLoopGain_sq_lt_one_iff k).mpr h)
        have hd₂ : 0 < d₂ :=
          sub_pos.mpr ((G.mul_closedLoopGain_sq_lt_one_iff (Function.update k i ki)).mpr habs')
        rw [div_le_div_iff₀ hd₁ hd₂, ← sub_nonneg]
        have hdiff :
            x₀ ^ 2 * G.r i * (G.σ i + ki ^ 2) * d₁ -
              x₀ ^ 2 * G.r i * (G.σ i + (k i) ^ 2) * d₂ =
            x₀ ^ 2 * G.r i *
              ((ki - k i) ^ 2 * (d₁ + G.γ * (G.σ i + (k i) ^ 2))) := by
          have hid := G.value_num_diff_eq i k ki
          dsimp only at hid
          rw [hfoc i, mul_zero, zero_add] at hid
          have hd₁' : d₁ = 1 - G.γ * (G.a + otherPolicySum k i + k i) ^ 2 := by
            dsimp [d₁]
            rw [G.closedLoopGain_eq_add_otherPolicySum k i, add_right_comm]
          have hd₂' : d₂ = 1 - G.γ * (G.a + otherPolicySum k i + ki) ^ 2 := by
            dsimp [d₂]
            rw [closedLoopGain_update_eq, add_right_comm]
          calc
            x₀ ^ 2 * G.r i * (G.σ i + ki ^ 2) * d₁ -
                x₀ ^ 2 * G.r i * (G.σ i + (k i) ^ 2) * d₂
              = x₀ ^ 2 * G.r i *
                  ((G.σ i + ki ^ 2) * d₁ - (G.σ i + (k i) ^ 2) * d₂) := by ring
            _ = x₀ ^ 2 * G.r i *
                  ((ki - k i) ^ 2 * (d₁ + G.γ * (G.σ i + (k i) ^ 2))) := by
                rw [hd₁', hd₂', hid, ← hd₁']
        rw [hdiff]
        refine mul_nonneg (mul_nonneg (sq_nonneg x₀) (G.r_pos i).le) ?_
        refine mul_nonneg (sq_nonneg _) ?_
        exact add_nonneg hd₁.le
          (mul_nonneg G.γ_pos.le (add_nonneg (G.σ_pos i).le (sq_nonneg _)))

/-- Sufficient polynomial characterization of a stable FNE under the convergence condition
$|a_{\mathrm{cl}}(k)| < 1 / \sqrt{\gamma}$. -/
theorem isStableFNE_of_abs_lt_of_bestResponseFOC (G : DiscountedLQGame N) (k : Fin N → ℝ)
    (habs_conv : |G.closedLoopGain k| < 1 / √G.γ)
    (hfoc : ∀ i, G.bestResponseFOC i k = 0)
    (habs_stab : |G.closedLoopGain k| < 1) :
    G.IsStableFNE k :=
  ⟨(G.isFNE_iff_forall_bestResponseFOC_of_abs_lt k habs_conv).mpr hfoc, habs_stab⟩

/-- Exact polynomial characterization of `DiscountedLQGame.IsStableFNE`: `k` is a stable FNE if
and only if `G.bestResponseFOC i k = 0` for all `i` and $|a_{\mathrm{cl}}(k)| < 1$. -/
theorem isStableFNE_iff_forall_bestResponseFOC_and_abs_lt (G : DiscountedLQGame N)
    (k : Fin N → ℝ) :
    G.IsStableFNE k ↔ (∀ i, G.bestResponseFOC i k = 0) ∧ |G.closedLoopGain k| < 1 := by
  rw [isStableFNE_iff]
  refine ⟨fun ⟨hfne, hstab⟩ ↦ ?_, fun ⟨hfoc, hstab⟩ ↦ ?_⟩
  · have hconv : |G.closedLoopGain k| < 1 / √G.γ := hstab.trans_le G.one_le_inv_sqrt_γ
    exact ⟨(G.isFNE_iff_forall_bestResponseFOC_of_abs_lt k hconv).mp hfne, hstab⟩
  · have hconv : |G.closedLoopGain k| < 1 / √G.γ := hstab.trans_le G.one_le_inv_sqrt_γ
    exact ⟨(G.isFNE_iff_forall_bestResponseFOC_of_abs_lt k hconv).mpr hfoc, hstab⟩

/-- When $N > 0$ and $a \ne 0$, no feedback Nash equilibrium can yield a zero closed-loop gain
$a_{\mathrm{cl}}(k^\star) = 0$. -/
theorem closedLoopGain_ne_zero_of_isFNE_of_a_ne_zero (hN : 0 < N) (G : DiscountedLQGame N)
    (ha : G.a ≠ 0) (kStar : Fin N → ℝ) (hfne : G.IsFNE kStar) :
    G.closedLoopGain kStar ≠ 0 := by
  intro hgain
  have hconv := abs_closedLoopGain_lt_inv_sqrt_of_isFNE hN G kStar hfne
  have hfoc := (G.isFNE_iff_forall_bestResponseFOC_of_abs_lt kStar hconv).mp hfne
  have hk0 : ∀ j : Fin N, kStar j = 0 := by
    intro j
    have hj := hfoc j
    rw [bestResponseFOC_eq_closedLoopGain, hgain] at hj
    simpa using hj
  have hsum0 : policySum kStar = 0 := by
    rw [policySum_def]
    exact Finset.sum_eq_zero fun j _ ↦ hk0 j
  apply ha
  calc
    G.a = G.closedLoopGain kStar - policySum kStar := by rw [closedLoopGain_def]; ring
    _ = 0 := by rw [hgain, hsum0, sub_zero]

/-- When $N > 0$ and $a \ne 0$, every component $k^\star_i$ of a feedback Nash equilibrium is
nonzero. -/
theorem ne_zero_of_isFNE_of_a_ne_zero (hN : 0 < N) (G : DiscountedLQGame N) (ha : G.a ≠ 0)
    (kStar : Fin N → ℝ) (hfne : G.IsFNE kStar) :
    ∀ i, kStar i ≠ 0 := by
  intro i hki
  have hconv := abs_closedLoopGain_lt_inv_sqrt_of_isFNE hN G kStar hfne
  have hfoc := (G.isFNE_iff_forall_bestResponseFOC_of_abs_lt kStar hconv).mp hfne i
  rw [bestResponseFOC_def, hki] at hfoc
  have hother : G.a + otherPolicySum kStar i = 0 := by
    have hmul : G.γ * G.σ i * (G.a + otherPolicySum kStar i) = 0 := by
      linear_combination hfoc
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero G.γ_ne_zero (G.σ_ne_zero i))
  apply G.closedLoopGain_ne_zero_of_isFNE_of_a_ne_zero hN ha kStar hfne
  rw [G.closedLoopGain_eq_add_otherPolicySum kStar i, hki, add_zero, hother]

end DiscountedLQGame

export DiscountedLQGame (γ_ne_zero σ_ne_zero r_ne_zero sqrt_γ_pos sqrt_γ_ne_zero one_le_inv_sqrt_γ
  openLoopTrajectory openLoopTrajectory_def openLoopTrajectory_zero openLoopTrajectory_succ
  closedLoopGain closedLoopGain_def closedLoopGain_zero_players
  closedLoopGain_eq_add_otherPolicySum closedLoopGain_update_eq
  feedbackRollout feedbackRollout_def feedbackRollout_zero feedbackRollout_succ
  feedbackRollout_eq_pow openLoopTrajectory_feedback_eq openLoopTrajectory_feedback_apply
  stageCost stageCost_def stageCost_zero_time stageCost_nonneg stageCost_feedback_eq
  infiniteHorizonCost infiniteHorizonCost_def infiniteHorizonCost_zero
  valueFun valueFun_def infiniteHorizonCost_feedback_eq_valueFun
  mul_closedLoopGain_sq_lt_one_iff valueFun_eq_of_abs_lt valueFun_zero_state
  valueFun_eq_top_of_le_abs valueFun_lt_top_iff
  IsFNE isFNE_def isFNE_iff isFNE_iff_forall_isNashEquilibrium
  IsStableFNE isStableFNE_def isStableFNE_iff abs_closedLoopGain_lt_inv_sqrt_of_isFNE
  bestResponseFOC bestResponseFOC_def bestResponseFOC_zero_policy bestResponseFOC_eq_closedLoopGain
  hasDerivAt_realValueFun value_num_diff_eq
  isFNE_iff_forall_bestResponseFOC_of_abs_lt isStableFNE_of_abs_lt_of_bestResponseFOC
  isStableFNE_iff_forall_bestResponseFOC_and_abs_lt
  closedLoopGain_ne_zero_of_isFNE_of_a_ne_zero ne_zero_of_isFNE_of_a_ne_zero)

/-! ### Non-vacuity and separation witnesses -/

section BenchmarkWitness

private def benchmarkTwoPlayerGame : DiscountedLQGame 2 where
  a := 2
  γ := 1 / 2
  γ_pos := by norm_num
  γ_le_one := by norm_num
  σ := ![1, 2]
  σ_pos := fun i ↦ by fin_cases i <;> norm_num
  r := ![1, 3]
  r_pos := fun i ↦ by fin_cases i <;> norm_num

private def benchmarkStableFNEGame : DiscountedLQGame 2 where
  a := 5 / 2
  γ := 1 / 2
  γ_pos := by norm_num
  γ_le_one := by norm_num
  σ := ![5 / 2, 5 / 2]
  σ_pos := fun i ↦ by fin_cases i <;> norm_num
  r := ![1, 2]
  r_pos := fun i ↦ by fin_cases i <;> norm_num

private def benchmarkUnstableFNEGame : DiscountedLQGame 2 where
  a := 5
  γ := 1 / 4
  γ_pos := by norm_num
  γ_le_one := by norm_num
  σ := ![2, 2]
  σ_pos := fun i ↦ by fin_cases i <;> norm_num
  r := ![1, 2]
  r_pos := fun i ↦ by fin_cases i <;> norm_num

/-- Non-vacuity witness confirming the existence of non-degenerate two-player discounted LQ games
with $a \ne 0$ and heterogeneous player weights. -/
theorem exists_nondegenerate_discountedLQGame :
    ∃ G : DiscountedLQGame 2, G.a ≠ 0 ∧ G.σ 0 ≠ G.σ 1 :=
  ⟨benchmarkTwoPlayerGame, by norm_num [benchmarkTwoPlayerGame]⟩

/-- Non-vacuity witness exhibiting a two-player discounted LQ game with $a \ne 0$ and an explicit
stable feedback Nash equilibrium $k^\star = (-1, -1)$ with closed-loop gain $1 / 2$. -/
theorem exists_stableFNE_witness :
    ∃ (G : DiscountedLQGame 2) (k : Fin 2 → ℝ), G.a ≠ 0 ∧ G.IsStableFNE k := by
  refine ⟨benchmarkStableFNEGame, fun _ ↦ -1, by norm_num [benchmarkStableFNEGame], ?_⟩
  rw [isStableFNE_iff_forall_bestResponseFOC_and_abs_lt]
  have hgain : benchmarkStableFNEGame.closedLoopGain (fun _ ↦ -1) = 1 / 2 := by
    simp [closedLoopGain_def, policySum_def, benchmarkStableFNEGame]
    norm_num
  refine ⟨fun i ↦ ?_, by rw [hgain]; norm_num⟩
  rw [bestResponseFOC_eq_closedLoopGain, hgain]
  fin_cases i <;> simp [benchmarkStableFNEGame] <;> norm_num

/-- Separation witness showing that for $\gamma < 1$, a two-player discounted LQ game can admit
a finite-cost feedback Nash equilibrium that fails Schur stability (`IsFNE` without
`IsStableFNE`). -/
theorem exists_fne_not_isStableFNE_witness :
    ∃ (G : DiscountedLQGame 2) (k : Fin 2 → ℝ), G.a ≠ 0 ∧ G.IsFNE k ∧ ¬ G.IsStableFNE k := by
  refine ⟨benchmarkUnstableFNEGame, fun _ ↦ -2, by norm_num [benchmarkUnstableFNEGame], ?_⟩
  have hgain : benchmarkUnstableFNEGame.closedLoopGain (fun _ ↦ -2) = 1 := by
    simp [closedLoopGain_def, policySum_def, benchmarkUnstableFNEGame]
    norm_num
  have habs_conv : |benchmarkUnstableFNEGame.closedLoopGain (fun _ ↦ -2)| <
      1 / √benchmarkUnstableFNEGame.γ := by
    rw [hgain, abs_one]
    simp only [benchmarkUnstableFNEGame, one_div, Real.sqrt_inv, inv_inv]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨(benchmarkUnstableFNEGame.isFNE_iff_forall_bestResponseFOC_of_abs_lt _ habs_conv).mpr
    fun i ↦ ?_, fun hstab ↦ ?_⟩
  · rw [bestResponseFOC_eq_closedLoopGain, hgain]
    fin_cases i <;> simp [benchmarkUnstableFNEGame] <;> norm_num
  · have hlt := hstab.2
    rw [hgain, abs_one] at hlt
    exact lt_irrefl 1 hlt

end BenchmarkWitness

end Papers.arxiv_2606_13087

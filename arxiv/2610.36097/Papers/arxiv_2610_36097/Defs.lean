module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LpStrongConvexity
public import PaperLib.Optimization.VariationalAnalysis.ConjugateMoreauEnvelope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Geometry, Protocol, Regulariser, and Tuning Definitions

Canonical shared definitions for the formalization of Jack J. Mayo,
*Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*
(`arXiv:2610.36097v1`):

- **Dual exponents, $\ell_p$ balls, support function, and local geometry** (`dualExp`,
  `primalNorm`, `lpBall`, `supportFun`, `ftlSelect`, `supportBregman`, `bregmanDiv`,
  `scalarBregman`, `transverseProj`, `supportHessian`).
- **Online linear optimisation protocol and slack** (`negCumLoss`, `cumLossNorm`, `slack`,
  `shiftedLoss`, `fixedShiftedLossSum`, `shiftedLossSum`, `regretVs`, `regret`, `ftlSeq`,
  `ftlRegret`, `widthProfile`).
- **Bounded regularisers, shifted-loss stability, and radial/quadratic potentials**
  (`potential`, `IsBoundedRegulariser`, `IsShiftedLossStable`, `radialProfile`, `regF1`,
  `regF2`, `capF2`, `regBQ`, `potBQ`, `scalarPsi`, `radialPot`, `radialAction`).
- **Stability constants and one-clock regularisation schedule** (`tildeKappa`, `etaBar`,
  `tThresh`, `Mp`, `barKappa`, `mp`, `dStar`, `epsP`, `beta2`, `beta1`, `actionOf`).

Note on indexing: rounds `1, …, T` in the paper are 0-indexed as `t = 0, …, T - 1` so that
`negCumLoss θ t` is the cumulative state before round `t` (`Y_0 = 0` and
`Y (t + 1) = Y t - θ t`).
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Exponents, $\ell_p$ Balls, Support Function, and Local Geometry -/

section GeometryDefs

/-- Dual Hölder exponent $r = p / (p - 1)$ for $p > 1$. -/
def dualExp (p : ℝ) : ℝ := p / (p - 1)

/-- Function-level unfolding of `dualExp`. -/
theorem dualExp_def : dualExp = fun p : ℝ ↦ p / (p - 1) := by rfl

/-- Pointwise unfolding of `dualExp`. -/
theorem dualExp_apply (p : ℝ) : dualExp p = p / (p - 1) := by rfl

/-- At `p = 2`, the dual exponent is `2`. -/
@[simp]
theorem dualExp_two : dualExp 2 = 2 := by norm_num [dualExp_apply]

/-- For `1 < p`, `p` and `dualExp p` are Hölder conjugate exponents. -/
theorem dualExp_holderConjugate {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (dualExp p) := by
  refine Real.holderConjugate_iff.2 ⟨hp, ?_⟩
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.2 hp.ne'
  rw [dualExp_apply]
  field_simp
  ring

/-- For `2 ≤ p`, the dual exponent satisfies `1 < dualExp p` and `dualExp p ≤ 2`. -/
theorem one_lt_dualExp_le_two {p : ℝ} (hp : 2 ≤ p) :
    1 < dualExp p ∧ dualExp p ≤ 2 := by
  have hp1 : 0 < p - 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [dualExp_apply, one_lt_div hp1]; linarith
  · rw [dualExp_apply, div_le_iff₀ hp1]; linarith

/-- The primal $\ell_p$ norm $\norm{x}_p$ on `EuclideanSpace ℝ (Fin d)`. -/
def primalNorm {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Convex.lpVecNorm p x.ofLp

/-- Function-level unfolding of `primalNorm`. -/
theorem primalNorm_def {d : ℕ} (p : ℝ) :
    primalNorm (d := d) p = fun x ↦ Convex.lpVecNorm p x.ofLp := by rfl

/-- Pointwise unfolding of `primalNorm`. -/
theorem primalNorm_apply {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    primalNorm p x = Convex.lpVecNorm p x.ofLp := by rfl

/-- Unit $\ell_p$ ball $\mathcal K = B_p^d = \{x \in \mathbb R^d : \norm{x}_p \le 1\}$. -/
def lpBall (d : ℕ) (p : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | primalNorm p x ≤ 1}

/-- Membership characterization for `lpBall d p`. -/
@[simp]
theorem mem_lpBall_iff {d : ℕ} {p : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ lpBall d p ↔ primalNorm p x ≤ 1 := by rfl

/-- Support function $h(y) = \norm{y}_r$ of $B_p^d$. -/
def supportFun {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Convex.lpVecNorm (dualExp p) y.ofLp

/-- Function-level unfolding of `supportFun`. -/
theorem supportFun_def {d : ℕ} (p : ℝ) :
    supportFun (d := d) p = fun y ↦ Convex.lpVecNorm (dualExp p) y.ofLp := by rfl

/-- Pointwise unfolding of `supportFun`. -/
theorem supportFun_apply {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    supportFun p y = Convex.lpVecNorm (dualExp p) y.ofLp := by rfl

/-- Selected subgradient $f(y) \in \partial h(y)$ (`0` at `y = 0`). -/
def ftlSelect {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Convex.lpVecNormGrad (dualExp p) y.ofLp)

/-- Function-level unfolding of `ftlSelect`. -/
theorem ftlSelect_def {d : ℕ} (p : ℝ) :
    ftlSelect (d := d) p = fun y ↦ WithLp.toLp 2 (Convex.lpVecNormGrad (dualExp p) y.ofLp) := by
  rfl

/-- Pointwise unfolding of `ftlSelect`. -/
theorem ftlSelect_apply {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ftlSelect p y = WithLp.toLp 2 (Convex.lpVecNormGrad (dualExp p) y.ofLp) := by rfl

/-- Support Bregman divergence $D_h(a, b) = h(a) - \langle f(b), a \rangle$. -/
def supportBregman {d : ℕ} (p : ℝ) (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  supportFun p a - ⟪ftlSelect p b, a⟫_ℝ

/-- Pointwise unfolding of `supportBregman`. -/
theorem supportBregman_apply {d : ℕ} (p : ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    supportBregman p a b = supportFun p a - ⟪ftlSelect p b, a⟫_ℝ := by rfl

/-- Euclidean/Hilbert Bregman divergence $D_G(a, b) = G(a) - G(b) - \langle \nabla G(b), a - b
\rangle$. -/
def bregmanDiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : H → ℝ) (a b : H) : ℝ :=
  G a - G b - ⟪gradient G b, a - b⟫_ℝ

/-- Pointwise unfolding of `bregmanDiv`. -/
theorem bregmanDiv_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : H → ℝ) (a b : H) :
    bregmanDiv G a b = G a - G b - ⟪gradient G b, a - b⟫_ℝ := by rfl

/-- Scalar Bregman divergence $D_\psi(a, b) = \psi(a) - \psi(b) - \psi'(b)(a - b)$. -/
def scalarBregman (ψ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ψ a - ψ b - deriv ψ b * (a - b)

/-- Pointwise unfolding of `scalarBregman`. -/
theorem scalarBregman_apply (ψ : ℝ → ℝ) (a b : ℝ) :
    scalarBregman ψ a b = ψ a - ψ b - deriv ψ b * (a - b) := by rfl

/-- Oblique transverse projection $\Pi_a z = z - \frac{\langle f(a), z \rangle}{h(a)} a$. -/
def transverseProj {d : ℕ} (p : ℝ) (a z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  z - (⟪ftlSelect p a, z⟫_ℝ / supportFun p a) • a

/-- Pointwise unfolding of `transverseProj`. -/
theorem transverseProj_apply {d : ℕ} (p : ℝ) (a z : EuclideanSpace ℝ (Fin d)) :
    transverseProj p a z = z - (⟪ftlSelect p a, z⟫_ℝ / supportFun p a) • a := by rfl

/-- Hessian matrix $\nabla^2 h(a)$ of the support function at $a$. -/
def supportHessian {d : ℕ} (p : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  let r := dualExp p
  let ha := supportFun p a
  let g := ftlSelect p a
  ((r - 1) / ha) •
    (Matrix.diagonal (fun i ↦ |a.ofLp i / ha| ^ (r - 2)) -
      Matrix.vecMulVec g.ofLp g.ofLp)

/-- Pointwise unfolding of `supportHessian`. -/
theorem supportHessian_def {d : ℕ} (p : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    supportHessian p a =
      ((dualExp p - 1) / supportFun p a) •
        (Matrix.diagonal (fun i ↦ |a.ofLp i / supportFun p a| ^ (dualExp p - 2)) -
          Matrix.vecMulVec (ftlSelect p a).ofLp (ftlSelect p a).ofLp) := by rfl

end GeometryDefs

/-! ### 2. Online Protocol Quantities, Shifted Loss, Regret, and Width Profile -/

section ProtocolDefs

/-- Negative cumulative loss $Y_t = -\sum_{i < t} \theta_i$. -/
def negCumLoss {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  - ∑ i ∈ Finset.range t, θ i

/-- Pointwise unfolding of `negCumLoss`. -/
theorem negCumLoss_apply {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    negCumLoss θ t = - ∑ i ∈ Finset.range t, θ i := by rfl

/-- At `t = 0`, `negCumLoss θ 0 = 0`. -/
@[simp]
theorem negCumLoss_zero {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    negCumLoss θ 0 = 0 := by simp [negCumLoss_apply]

/-- Step update `negCumLoss θ (t + 1) = negCumLoss θ t - θ t`. -/
@[simp]
theorem negCumLoss_succ {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    negCumLoss θ (t + 1) = negCumLoss θ t - θ t := by
  simp [negCumLoss_apply, Finset.sum_range_succ, sub_eq_add_neg]
  abel

/-- Cumulative loss norm $H_t = \sum_{i < t} h(\theta_i)$. -/
def cumLossNorm {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, supportFun p (θ i)

/-- Pointwise unfolding of `cumLossNorm`. -/
theorem cumLossNorm_apply {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    cumLossNorm p θ t = ∑ i ∈ Finset.range t, supportFun p (θ i) := by rfl

/-- At `t = 0`, `cumLossNorm p θ 0 = 0`. -/
@[simp]
theorem cumLossNorm_zero {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    cumLossNorm p θ 0 = 0 := by simp [cumLossNorm_apply]

/-- Step update for `cumLossNorm`. -/
@[simp]
theorem cumLossNorm_succ {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    cumLossNorm p θ (t + 1) = cumLossNorm p θ t + supportFun p (θ t) := by
  simp [cumLossNorm_apply, Finset.sum_range_succ]

/-- Cancellation slack $\Delta_t = H_t - h(Y_t)$. -/
def slack {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  cumLossNorm p θ t - supportFun p (negCumLoss θ t)

/-- Pointwise unfolding of `slack`. -/
theorem slack_apply {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    slack p θ t = cumLossNorm p θ t - supportFun p (negCumLoss θ t) := by rfl

/-- Shifted loss $\ell^+(x, \theta) = h(\theta) + \langle x, \theta \rangle$. -/
def shiftedLoss {d : ℕ} (p : ℝ) (x θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  supportFun p θ + ⟪x, θ⟫_ℝ

/-- Pointwise unfolding of `shiftedLoss`. -/
theorem shiftedLoss_apply {d : ℕ} (p : ℝ) (x θ : EuclideanSpace ℝ (Fin d)) :
    shiftedLoss p x θ = supportFun p θ + ⟪x, θ⟫_ℝ := by rfl

/-- Fixed-action cumulative shifted loss $\Delta_t(x) = \sum_{i < t} \ell^+(x, \theta_i)$. -/
def fixedShiftedLossSum {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, shiftedLoss p x (θ i)

/-- Pointwise unfolding of `fixedShiftedLossSum`. -/
theorem fixedShiftedLossSum_apply {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    fixedShiftedLossSum p x θ t = ∑ i ∈ Finset.range t, shiftedLoss p x (θ i) := by rfl

/-- Learner cumulative shifted loss $S_t = \sum_{i < t} \ell^+(x_i, \theta_i)$. -/
def shiftedLossSum {d : ℕ} (p : ℝ) (x θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, shiftedLoss p (x i) (θ i)

/-- Pointwise unfolding of `shiftedLossSum`. -/
theorem shiftedLossSum_apply {d : ℕ} (p : ℝ)
    (x θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    shiftedLossSum p x θ t = ∑ i ∈ Finset.range t, shiftedLoss p (x i) (θ i) := by rfl

/-- Regret against a fixed comparator $u$: $\Reg_T(u) = \sum_{t < T} \langle x_t - u, \theta_t
\rangle$. -/
def regretVs {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ⟪x t - u, θ t⟫_ℝ

/-- Pointwise unfolding of `regretVs`. -/
theorem regretVs_apply {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    regretVs x u θ T = ∑ t ∈ Finset.range T, ⟪x t - u, θ t⟫_ℝ := by rfl

/-- Regret against the best fixed action in $B_p^d$:
$\Reg_T = \sum_{t < T} \langle x_t, \theta_t \rangle + h(Y_T)$. -/
def regret {d : ℕ} (p : ℝ) (x θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, ⟪x t, θ t⟫_ℝ) + supportFun p (negCumLoss θ T)

/-- Pointwise unfolding of `regret`. -/
theorem regret_apply {d : ℕ} (p : ℝ) (x θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    regret p x θ T = (∑ t ∈ Finset.range T, ⟪x t, θ t⟫_ℝ) + supportFun p (negCumLoss θ T) := by
  rfl

/-- Exact decomposition `S_t = Δ_t + Reg_t`. -/
theorem shiftedLossSum_eq_slack_add_regret {d : ℕ} (p : ℝ)
    (x θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    shiftedLossSum p x θ t = slack p θ t + regret p x θ t := by
  simp only [shiftedLossSum_apply, shiftedLoss_apply, Finset.sum_add_distrib,
    slack_apply, cumLossNorm_apply, regret_apply]
  ring

/-- Follow-the-leader (FTL) action sequence $x_t = f(Y_t)$. -/
def ftlSeq {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ftlSelect p (negCumLoss θ t)

/-- Pointwise unfolding of `ftlSeq`. -/
theorem ftlSeq_apply {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ftlSeq p θ t = ftlSelect p (negCumLoss θ t) := by rfl

/-- Regret of follow-the-leader $\Reg_T^{\mathrm{FTL}}$. -/
def ftlRegret {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  regret p (ftlSeq p θ) θ T

/-- Pointwise unfolding of `ftlRegret`. -/
theorem ftlRegret_apply {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ftlRegret p θ T = regret p (ftlSeq p θ) θ T := by rfl

/-- Regret profile $W_p(n, d) = \min\{n^{1/r}, d^{1/2 - 1/p} \sqrt{n}\}$. -/
def widthProfile (p n : ℝ) (d : ℕ) : ℝ :=
  min (n ^ (1 / dualExp p)) ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt n)

/-- Pointwise unfolding of `widthProfile`. -/
theorem widthProfile_apply (p n : ℝ) (d : ℕ) :
    widthProfile p n d =
      min (n ^ (1 / dualExp p)) ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt n) := by rfl

end ProtocolDefs

/-! ### 3. Bounded Regularisers, Stability, and Radial/Quadratic Potentials -/

section RegulariserDefs

/-- Fenchel conjugate potential $\Phi_\beta(y) = (\beta F)^*(y)$ as a real-valued function. -/
def potential {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EReal) (β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun x ↦ (β : EReal) * F x) y).toReal

/-- Function-level unfolding of `potential`. -/
theorem potential_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EReal) (β : ℝ) :
    potential F β = fun y ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ (β : EReal) * F x) y).toReal := by rfl

/-- Pointwise unfolding of `potential`. -/
theorem potential_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EReal) (β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    potential F β y = (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ (β : EReal) * F x) y).toReal := by rfl

/-- A bounded regulariser on `K` with cap `C`: proper, nonnegative, convex, l.s.c., finite
exactly on `K`, `F 0 = 0`, `F ≤ C` on `K`, and `(β F)^*` everywhere differentiable for `β > 0`.
-/
def IsBoundedRegulariser {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  (∀ x, (0 : EReal) ≤ F x) ∧
    VariationalAnalysis.IsGammaZero F ∧
    (∀ x, F x ≠ ⊤ ↔ x ∈ K) ∧
    F 0 = 0 ∧
    (∀ x ∈ K, F x ≤ (C : EReal)) ∧
    (∀ β : ℝ, 0 < β → Differentiable ℝ (potential F β))

/-- Unfolding of `IsBoundedRegulariser`. -/
theorem isBoundedRegulariser_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EReal) :
    IsBoundedRegulariser K C F ↔
      (∀ x, (0 : EReal) ≤ F x) ∧
        VariationalAnalysis.IsGammaZero F ∧
        (∀ x, F x ≠ ⊤ ↔ x ∈ K) ∧
        F 0 = 0 ∧
        (∀ x ∈ K, F x ≤ (C : EReal)) ∧
        (∀ β : ℝ, 0 < β → Differentiable ℝ (potential F β)) := by rfl

/-- Definition `def:stability`: `F` is `(rbar, kappa)`-shifted-loss stable when for every `β > 0`
and `y, θ`, `D_{Φ_β}(y - θ, y) ≤ κ (h(θ) / β)^{rbar - 1} ℓ^+(∇Φ_β(y), θ)`. -/
def IsShiftedLossStable {d : ℕ} (p rbar kappa : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  ∀ β : ℝ, 0 < β → ∀ y θ : EuclideanSpace ℝ (Fin d),
    bregmanDiv (potential F β) (y - θ) y ≤
      kappa * (supportFun p θ / β) ^ (rbar - 1) *
        shiftedLoss p (gradient (potential F β) y) θ

/-- Unfolding of `IsShiftedLossStable`. -/
theorem isShiftedLossStable_def {d : ℕ} (p rbar kappa : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EReal) :
    IsShiftedLossStable p rbar kappa F ↔
      ∀ β : ℝ, 0 < β → ∀ y θ : EuclideanSpace ℝ (Fin d),
        bregmanDiv (potential F β) (y - θ) y ≤
          kappa * (supportFun p θ / β) ^ (rbar - 1) *
            shiftedLoss p (gradient (potential F β) y) θ := by rfl

/-- Scalar radial profile $g(\rho) = \rho + (1 - \rho)\log(1 - \rho)$ for $\rho < 1$, extended by
$g(1) = 1$. -/
def radialProfile (ρ : ℝ) : ℝ :=
  if ρ < 1 then ρ + (1 - ρ) * Real.log (1 - ρ) else 1

/-- Pointwise unfolding of `radialProfile`. -/
theorem radialProfile_apply (ρ : ℝ) :
    radialProfile ρ = if ρ < 1 then ρ + (1 - ρ) * Real.log (1 - ρ) else 1 := by rfl

/-- At `ρ = 0`, `radialProfile 0 = 0`. -/
@[simp]
theorem radialProfile_zero : radialProfile 0 = 0 := by simp [radialProfile_apply]

/-- At `ρ = 1`, `radialProfile 1 = 1`. -/
@[simp]
theorem radialProfile_one : radialProfile 1 = 1 := by simp [radialProfile_apply]

/-- Radial regulariser $F_1(x) = g(\norm{x}_p)$ on $B_p^d$ and $+\infty$ outside. -/
def regF1 {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  if primalNorm p x ≤ 1 then (radialProfile (primalNorm p x) : EReal) else ⊤

/-- Pointwise unfolding of `regF1`. -/
theorem regF1_apply {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regF1 p x =
      if primalNorm p x ≤ 1 then (radialProfile (primalNorm p x) : EReal) else ⊤ := by rfl

/-- Quadratic-augmented regulariser $F_2(x) = F_1(x) + \frac12 \norm{x}_2^2$. -/
def regF2 {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  VariationalAnalysis.quadAugment (regF1 p) 1 x

/-- Pointwise unfolding of `regF2`. -/
theorem regF2_apply {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regF2 p x = VariationalAnalysis.quadAugment (regF1 p) 1 x := by rfl

/-- Cap $\bar F_2 = 1 + d^{1 - 2/p} / 2$ of $F_2$ on $B_p^d$. -/
def capF2 (d : ℕ) (p : ℝ) : ℝ :=
  1 + (d : ℝ) ^ (1 - 2 / p) / 2

/-- Pointwise unfolding of `capF2`. -/
theorem capF2_apply (d : ℕ) (p : ℝ) :
    capF2 d p = 1 + (d : ℝ) ^ (1 - 2 / p) / 2 := by rfl

/-- Combined two-parameter regulariser $F^{b, q} = b F_1 + \frac{q}{2}\norm{\cdot}_2^2$. -/
def regBQ {d : ℕ} (p b q : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  VariationalAnalysis.quadAugment (fun z ↦ (b : EReal) * regF1 p z) q x

/-- Pointwise unfolding of `regBQ`. -/
theorem regBQ_apply {d : ℕ} (p b q : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regBQ p b q x = VariationalAnalysis.quadAugment (fun z ↦ (b : EReal) * regF1 p z) q x := by
  rfl

/-- Conjugate potential $\Phi^{b, q} = (F^{b, q})^*$. -/
def potBQ {d : ℕ} (p b q : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (regBQ p b q) y).toReal

/-- Function-level unfolding of `potBQ`. -/
theorem potBQ_def {d : ℕ} (p b q : ℝ) :
    potBQ (d := d) p b q = fun y ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (regBQ p b q) y).toReal := by
  rfl

/-- Pointwise unfolding of `potBQ`. -/
theorem potBQ_apply {d : ℕ} (p b q : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    potBQ p b q y =
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (regBQ p b q) y).toReal := by
  rfl

/-- Exponential radial scalar potential $\psi_\beta(R) = R + \beta e^{-R/\beta} - \beta$. -/
def scalarPsi (β R : ℝ) : ℝ :=
  R + β * Real.exp (-R / β) - β

/-- Pointwise unfolding of `scalarPsi`. -/
theorem scalarPsi_apply (β R : ℝ) :
    scalarPsi β R = R + β * Real.exp (-R / β) - β := by rfl

/-- Explicit radial potential $(\beta F_1)^*(y) = \psi_\beta(h(y))$. -/
def radialPot {d : ℕ} (p β : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scalarPsi β (supportFun p y)

/-- Pointwise unfolding of `radialPot`. -/
theorem radialPot_apply {d : ℕ} (p β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    radialPot p β y = scalarPsi β (supportFun p y) := by rfl

/-- Explicit radial FTRL action $(1 - e^{-h(y)/\beta}) f(y)$. -/
def radialAction {d : ℕ} (p β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - Real.exp (-supportFun p y / β)) • ftlSelect p y

/-- Pointwise unfolding of `radialAction`. -/
theorem radialAction_apply {d : ℕ} (p β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    radialAction p β y = (1 - Real.exp (-supportFun p y / β)) • ftlSelect p y := by rfl

end RegulariserDefs

/-! ### 4. Stability Constants and One-Clock Tuning Schedule -/

section TuningDefs

/-- Uniform quadratic stability constant $\widetilde\kappa_p = (p + \sqrt{p^2 - 1})/2$. -/
def tildeKappa (p : ℝ) : ℝ :=
  (p + Real.sqrt (p ^ 2 - 1)) / 2

/-- Pointwise unfolding of `tildeKappa`. -/
theorem tildeKappa_apply (p : ℝ) :
    tildeKappa p = (p + Real.sqrt (p ^ 2 - 1)) / 2 := by rfl

/-- Boundary cutoff $\bar\eta_p = (\log p) / p$. -/
def etaBar (p : ℝ) : ℝ := Real.log p / p

/-- Pointwise unfolding of `etaBar`. -/
theorem etaBar_apply (p : ℝ) : etaBar p = Real.log p / p := by rfl

/-- Coordinate threshold $t_p = \min\{1/2, 2/p\}$. -/
def tThresh (p : ℝ) : ℝ := min (1 / 2) (2 / p)

/-- Pointwise unfolding of `tThresh`. -/
theorem tThresh_apply (p : ℝ) : tThresh p = min (1 / 2) (2 / p) := by rfl

/-- Scalar diagonal-comparison bound $M_p$ from Appendix `app:quad`. -/
def Mp (p : ℝ) : ℝ :=
  let r := dualExp p
  let nu := 1 / (p - 1)
  let tp := tThresh p
  max ((1 - tp) ^ 2 / Convex.lpPowerBregman r 1 tp)
    (2 / (nu * (1 + (p - 1) * Real.log (1 / etaBar p) * tp ^ (2 - r))))

/-- Pointwise unfolding of `Mp`. -/
theorem Mp_def (p : ℝ) :
    Mp p = max ((1 - tThresh p) ^ 2 / Convex.lpPowerBregman (dualExp p) 1 (tThresh p))
      (2 / ((1 / (p - 1)) *
        (1 + (p - 1) * Real.log (1 / etaBar p) * tThresh p ^ (2 - dualExp p)))) := by rfl

/-- Sharp quadratic stability constant $\bar\kappa_p$ of Theorem `thm:quadratic-log`. -/
def barKappa (p : ℝ) : ℝ :=
  min (tildeKappa p) ((1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p)))

/-- Pointwise unfolding of `barKappa`. -/
theorem barKappa_def (p : ℝ) :
    barKappa p =
      min (tildeKappa p) ((1 / 2) * max (etaBar p)⁻¹ (9 + Mp p / (1 - etaBar p))) := by rfl

/-- Crossover multiplier $m_p = \bar\kappa_p^{\min\{1, p - 2\}}$. -/
def mp (p : ℝ) : ℝ := barKappa p ^ min 1 (p - 2)

/-- Pointwise unfolding of `mp`. -/
theorem mp_apply (p : ℝ) : mp p = barKappa p ^ min 1 (p - 2) := by rfl

/-- Crossover threshold $d_* = d\,\bar\kappa_p^{p\min\{1, 1/(p-2)\}}$ (where at $p=2$,
$1/(p-2) = \infty$ gives $\min\{1, \infty\} = 1$, i.e. $d \bar\kappa_p^p$). -/
def dStar (d : ℕ) (p : ℝ) : ℝ :=
  if p ≤ 3 then (d : ℝ) * barKappa p ^ p else (d : ℝ) * barKappa p ^ (p / (p - 2))

/-- Pointwise unfolding of `dStar`. -/
theorem dStar_apply (d : ℕ) (p : ℝ) :
    dStar d p =
      if p ≤ 3 then (d : ℝ) * barKappa p ^ p else (d : ℝ) * barKappa p ^ (p / (p - 2)) := by rfl

/-- Radial scale $\varepsilon_p = \min\{1, 1/\log p\}$. -/
def epsP (p : ℝ) : ℝ := min 1 (1 / Real.log p)

/-- Pointwise unfolding of `epsP`. -/
theorem epsP_apply (p : ℝ) : epsP p = min 1 (1 / Real.log p) := by rfl

/-- Quadratic temperature $\beta_2(u)$ tuned at cumulative shifted loss `u`. -/
def beta2 (d : ℕ) (p u : ℝ) : ℝ :=
  if dStar d p ≤ u then Real.sqrt (mp p * (u + 2) / capF2 d p) else 0

/-- Pointwise unfolding of `beta2`. -/
theorem beta2_apply (d : ℕ) (p u : ℝ) :
    beta2 d p u =
      if dStar d p ≤ u then Real.sqrt (mp p * (u + 2) / capF2 d p) else 0 := by rfl

/-- Radial temperature $\beta_1(u)$ tuned at cumulative shifted loss `u`. -/
def beta1 (d : ℕ) (p u : ℝ) : ℝ :=
  if u < dStar d p then epsP p * (u + 2) ^ (1 / dualExp p) else beta2 d p u

/-- Pointwise unfolding of `beta1`. -/
theorem beta1_apply (d : ℕ) (p u : ℝ) :
    beta1 d p u =
      if u < dStar d p then epsP p * (u + 2) ^ (1 / dualExp p) else beta2 d p u := by rfl

/-- Regularised action $x(u, y) = \nabla \Phi^{\beta_1(u), \beta_2(u)}(y)$. -/
def actionOf {d : ℕ} (p u : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (potBQ p (beta1 d p u) (beta2 d p u)) y

/-- Pointwise unfolding of `actionOf`. -/
theorem actionOf_apply {d : ℕ} (p u : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    actionOf p u y = gradient (potBQ p (beta1 d p u) (beta2 d p u)) y := by rfl

end TuningDefs

end Papers.arxiv_2610_36097

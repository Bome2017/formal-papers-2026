module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangyan Liao, Chenglei Yu, Yuchen Yang,
   Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu, "Path Integral Value Matching for
   Linear Quadratic Stochastic Optimal Control", arXiv:2608.10777 (v1),
   https://arxiv.org/abs/2608.10777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2608_10777.BaseRecursion
public import Papers.arxiv_2608_10777.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence Analysis of Recursive Path-Integral Bootstrapping

This module formalizes the recursive path-integral value-iteration scheme (`eq:value_iteration`)
and proves its exponential Banach-space contraction and pointwise/uniform value convergence
(Theorem 3.3 and Appendix B) for `arXiv:2608.10777v1` under standard Lean axioms. It also
instantiates the Feller bootstrapping predicate on multidimensional Wiener space
`MultiWienerSpace (Fin d)` via dominated convergence, covering unbounded quadratic LQ-SOC costs.

## Main declarations

* `Papers.arxiv_2608_10777.SpaceTimeUnit`, `unitTerminalTime`, `toNNRealUnit`,
  `clampedHorizonUnit`, `terminalPinnedSet`: space-time domain `ℝ^d × [0, 1]` and complete subspace
  of bounded continuous functions pinned to `exp(-g(x))` at `t = 1`.
* `Papers.arxiv_2608_10777.pinnedTransformed`, `bootstrappingExpectationOp`,
  `valueIterationStep`: terminal-pinned transformed value `φ̃`, Bochner-integral operator `𝒯_ε`,
  and logarithmic value-iteration update `V_k(x, t)`.
* `Papers.arxiv_2608_10777.exp_neg_segmentWork_le`, `abs_bootstrappingExpectationOp_sub_le`:
  discounting bound `exp(-f_inf * ε)` and uniform `L^∞` contraction inequality.
* `Papers.arxiv_2608_10777.IsFellerBootstrapping`, `bootstrappingContraction`,
  `contractingWith_bootstrappingContraction`, `bootstrappingFixedPoint`: Feller semigroup hypothesis
  and Banach fixed-point contraction on `terminalPinnedSet prob.g`.
* `Papers.arxiv_2608_10777.coleHopfTransform_eq_bootstrappingExpectationOp_of_isHJBSolution`,
  `isFixedPt_coleHopfBoundedContinuous_of_isHJBSolution`,
  `tendsto_valueIteration_of_bootstrapping`, `tendstoUniformly_valueIteration_of_bootstrapping`:
  Proposition 3.1 fixed-point bridge from `IsHJBSolution prob V`, pointwise convergence
  `V_k(x, t) → V(x, t)`, and uniform convergence on `ℝ^d × [0, 1]`.
* `Papers.arxiv_2608_10777.wienerShiftedTrajectory`, `isFellerBootstrapping_multiWiener`,
  `isFellerBootstrapping_quadratic_multiWiener`: concrete multidimensional Brownian instantiation.

## Source correspondence

* `chapters/3_method.tex`: recursive bootstrapping rule and Theorem 3.3.
* `chapters/5_appendix.tex`: Banach contraction proof on
  terminal-pinned `C_b(ℝ^d × [0, 1])`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction

namespace Papers.arxiv_2608_10777

/-! ### Section 1: Canonical Space-Time Domain and Terminal-Pinned Subspace -/

/-- Canonical space-time domain `ℝ^d × [0, 1]` for bounded continuous value transformations. -/
abbrev SpaceTimeUnit (d : ℕ) := EuclideanSpace ℝ (Fin d) × Set.Icc (0 : ℝ) 1

/-- Terminal time `1 ∈ [0, 1]` as an element of `Set.Icc (0 : ℝ) 1`. -/
def unitTerminalTime : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

/-- Function-level unfolding of `unitTerminalTime`. -/
theorem unitTerminalTime_def : unitTerminalTime = ⟨(1 : ℝ), zero_le_one, le_rfl⟩ := by rfl

/-- Underlying real value of `unitTerminalTime` is `1`. -/
@[simp, grind =] theorem val_unitTerminalTime : (unitTerminalTime : ℝ) = 1 := by rfl

/-- Conversion of `t ∈ Set.Icc (0 : ℝ) 1` to `ℝ≥0`. -/
def toNNRealUnit (t : Set.Icc (0 : ℝ) 1) : ℝ≥0 := ⟨t.1, t.2.1⟩

/-- Function-level unfolding of `toNNRealUnit`. -/
theorem toNNRealUnit_def : toNNRealUnit = fun t : Set.Icc (0 : ℝ) 1 ↦ ⟨t.1, t.2.1⟩ := by rfl

/-- Real coercion of `toNNRealUnit t` recovers `t.1`. -/
@[simp, grind =] theorem coe_toNNRealUnit (t : Set.Icc (0 : ℝ) 1) :
    (toNNRealUnit t : ℝ) = t.1 := by rfl

/-- `toNNRealUnit` never exceeds `1`. -/
theorem toNNRealUnit_le_one (t : Set.Icc (0 : ℝ) 1) : toNNRealUnit t ≤ 1 :=
  NNReal.coe_le_coe.mp t.2.2

/-- `toNNRealUnit` maps `unitTerminalTime` to `1`. -/
@[simp] theorem toNNRealUnit_unitTerminalTime : toNNRealUnit unitTerminalTime = 1 := by
  ext; simp

/-- Continuity of `toNNRealUnit`. -/
theorem continuous_toNNRealUnit : Continuous toNNRealUnit :=
  continuous_induced_rng.mpr continuous_subtype_val

/-- Clamped lookahead horizon `min 1 (t + ε)` valued in `Set.Icc (0 : ℝ) 1`. -/
def clampedHorizonUnit (t : Set.Icc (0 : ℝ) 1) (ε : ℝ≥0) : Set.Icc (0 : ℝ) 1 :=
  ⟨(clampedHorizon (toNNRealUnit t) ε : ℝ), (clampedHorizon (toNNRealUnit t) ε).coe_nonneg,
    NNReal.coe_le_coe.mpr (clampedHorizon_le_one (toNNRealUnit t) ε)⟩

/-- Function-level unfolding of `clampedHorizonUnit`. -/
theorem clampedHorizonUnit_def : clampedHorizonUnit = fun t ε ↦
    ⟨(clampedHorizon (toNNRealUnit t) ε : ℝ), (clampedHorizon (toNNRealUnit t) ε).coe_nonneg,
      NNReal.coe_le_coe.mpr (clampedHorizon_le_one (toNNRealUnit t) ε)⟩ := by rfl

/-- Underlying real coordinate of `clampedHorizonUnit t ε`. -/
@[simp, grind =] theorem val_clampedHorizonUnit (t : Set.Icc (0 : ℝ) 1) (ε : ℝ≥0) :
    (clampedHorizonUnit t ε : ℝ) = (clampedHorizon (toNNRealUnit t) ε : ℝ) := by rfl

/-- At `unitTerminalTime`, `clampedHorizonUnit` stays at `unitTerminalTime`. -/
@[simp] theorem clampedHorizonUnit_unitTerminalTime (ε : ℝ≥0) :
    clampedHorizonUnit unitTerminalTime ε = unitTerminalTime := by
  ext; simp

/-- Continuity of `t ↦ clampedHorizonUnit t ε`. -/
theorem continuous_clampedHorizonUnit (ε : ℝ≥0) : Continuous (fun t ↦ clampedHorizonUnit t ε) := by
  refine continuous_induced_rng.mpr ?_
  simp_rw [Function.comp_def, val_clampedHorizonUnit, clampedHorizon_apply]
  exact NNReal.continuous_coe.comp
    (continuous_const.min (continuous_toNNRealUnit.add continuous_const))

section TerminalPinnedSubspace

variable {d : ℕ}

/-- Subset of bounded continuous functions on `ℝ^d × [0, 1]` satisfying the terminal boundary
condition `φ(x, 1) = exp(-g(x))`. -/
def terminalPinnedSet (g : EuclideanSpace ℝ (Fin d) → ℝ) : Set (SpaceTimeUnit d →ᵇ ℝ) :=
  {φ | ∀ x, φ (x, unitTerminalTime) = Real.exp (-g x)}

/-- Function-level unfolding of `terminalPinnedSet`. -/
theorem terminalPinnedSet_def (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    terminalPinnedSet g = {φ | ∀ x, φ (x, unitTerminalTime) = Real.exp (-g x)} := by rfl

/-- Membership characterization for `terminalPinnedSet`. -/
@[simp, grind =] theorem mem_terminalPinnedSet_iff (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : SpaceTimeUnit d →ᵇ ℝ) :
    φ ∈ terminalPinnedSet g ↔ ∀ x, φ (x, unitTerminalTime) = Real.exp (-g x) := by rfl

/-- `terminalPinnedSet g` is closed in `(SpaceTimeUnit d →ᵇ ℝ)` under the supremum norm. -/
theorem isClosed_terminalPinnedSet (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClosed (terminalPinnedSet g) := by
  have heq : terminalPinnedSet g = ⋂ x : EuclideanSpace ℝ (Fin d),
      {φ : SpaceTimeUnit d →ᵇ ℝ | φ (x, unitTerminalTime) = Real.exp (-g x)} := by
    ext φ; simp [terminalPinnedSet]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_eq
    ((BoundedContinuousFunction.evalCLM ℝ (x, unitTerminalTime)).continuous) continuous_const

/-- Completeness of `terminalPinnedSet g` as a closed subspace of the Banach space `C_b`. -/
theorem completeSpace_terminalPinnedSet (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    CompleteSpace (terminalPinnedSet g) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_terminalPinnedSet g).isComplete

/-- Bounded continuous Cole–Hopf lift `(x, t) ↦ exp(-V(x, t))` of a continuous value function `V`
bounded below by `V_inf` on `ℝ^d × [0, 1]`. -/
def coleHopfBoundedContinuous (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hV_cont : Continuous (Function.uncurry V)) (V_inf : ℝ)
    (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t) : SpaceTimeUnit d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : SpaceTimeUnit d ↦ Real.exp (-V p.1 p.2.1))
    (Real.continuous_exp.comp <| continuous_neg.comp <|
      hV_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (Real.exp (-V_inf))
    (fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (neg_le_neg (hV_lb p.1 p.2.1 p.2.2)))

/-- Function-level coercion unfolding of `coleHopfBoundedContinuous`. -/
theorem coleHopfBoundedContinuous_def (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hV_cont : Continuous (Function.uncurry V)) (V_inf : ℝ)
    (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t) :
    (coleHopfBoundedContinuous V hV_cont V_inf hV_lb : SpaceTimeUnit d → ℝ) =
      fun p ↦ Real.exp (-V p.1 p.2.1) :=
  BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _

/-- Pointwise evaluation of `coleHopfBoundedContinuous`. -/
@[simp, grind =] theorem coleHopfBoundedContinuous_apply (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hV_cont : Continuous (Function.uncurry V)) (V_inf : ℝ)
    (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t) (p : SpaceTimeUnit d) :
    coleHopfBoundedContinuous V hV_cont V_inf hV_lb p = Real.exp (-V p.1 p.2.1) :=
  congr_fun (coleHopfBoundedContinuous_def V hV_cont V_inf hV_lb) p

/-- If `V(x, 1) = g(x)`, then `coleHopfBoundedContinuous V` lies in `terminalPinnedSet g`. -/
theorem mem_terminalPinnedSet_coleHopfBoundedContinuous {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (hV_cont : Continuous (Function.uncurry V))
    (V_inf : ℝ) (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t)
    (hV_term : ∀ x, V x 1 = g x) :
    coleHopfBoundedContinuous V hV_cont V_inf hV_lb ∈ terminalPinnedSet g := by
  intro x; simp [hV_term x]

/-- `terminalPinnedSet g` is nonempty whenever `g` is continuous and bounded below. -/
theorem nonempty_terminalPinnedSet_of_bddBelow {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) {g_inf : ℝ} (hg_lb : ∀ x, g_inf ≤ g x) :
    (terminalPinnedSet g).Nonempty :=
  ⟨coleHopfBoundedContinuous (fun x _ ↦ g x) (hg_cont.comp continuous_fst) g_inf
      (fun x _ _ ↦ hg_lb x),
    mem_terminalPinnedSet_coleHopfBoundedContinuous _ _ _ _ fun _ ↦ rfl⟩

/-- `terminalPinnedSet g` is nonempty when `g` is continuous and bounded (`|g x| ≤ M`). -/
theorem nonempty_terminalPinnedSet_of_bounded {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) {M : ℝ} (hg_bdd : ∀ x, |g x| ≤ M) :
    (terminalPinnedSet g).Nonempty :=
  nonempty_terminalPinnedSet_of_bddBelow hg_cont fun x ↦ neg_le_of_abs_le (hg_bdd x)

end TerminalPinnedSubspace

local instance instCompleteSpaceTerminalPinnedSet {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    CompleteSpace (terminalPinnedSet g) := completeSpace_terminalPinnedSet g

/-! ### Section 2: Recursive Path-Integral Expectation Operator and Value-Iteration Step -/

section BootstrappingOperators

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Terminal-pinned transformed function `φ̃(x, s) = φ(x, s)` if `s < 1`, else `exp(-g(x))`
(Appendix B, equation for `𝒯 φ`). -/
def pinnedTransformed (g : EuclideanSpace ℝ (Fin d) → ℝ) (φ : SpaceTimeUnit d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : Set.Icc (0 : ℝ) 1) : ℝ :=
  if s.1 < 1 then φ (x, s) else Real.exp (-g x)

/-- Function-level unfolding of `pinnedTransformed`. -/
theorem pinnedTransformed_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (φ : SpaceTimeUnit d → ℝ) :
    pinnedTransformed g φ = fun x s ↦ if s.1 < 1 then φ (x, s) else Real.exp (-g x) := by rfl

/-- Pointwise evaluation of `pinnedTransformed`. -/
@[simp, grind =] theorem pinnedTransformed_apply (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : SpaceTimeUnit d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : Set.Icc (0 : ℝ) 1) :
    pinnedTransformed g φ x s = if s.1 < 1 then φ (x, s) else Real.exp (-g x) := by rfl

/-- For `φ ∈ terminalPinnedSet g`, `pinnedTransformed g φ x s` agrees with `φ (x, s)` everywhere
on `ℝ^d × [0, 1]` without any boundary jump at `s = 1`. -/
theorem pinnedTransformed_eq_of_mem_terminalPinnedSet {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : SpaceTimeUnit d →ᵇ ℝ} (hφ : φ ∈ terminalPinnedSet g)
    (x : EuclideanSpace ℝ (Fin d)) (s : Set.Icc (0 : ℝ) 1) :
    pinnedTransformed g φ x s = φ (x, s) := by
  rw [pinnedTransformed_apply]
  split_ifs with hs
  · rfl
  · have hs1 : s = unitTerminalTime := Subtype.ext (le_antisymm s.2.2 (not_lt.mp hs))
    rw [hs1, hφ x]

/-- Boundary cancellation `φ̃(x, s) - ψ̃(x, s) = 0` whenever `¬ s.1 < 1` (i.e. `s = 1`). -/
theorem pinnedTransformed_sub_of_not_lt {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (φ ψ : SpaceTimeUnit d → ℝ) (x : EuclideanSpace ℝ (Fin d)) {s : Set.Icc (0 : ℝ) 1}
    (hs : ¬ s.1 < 1) : pinnedTransformed g φ x s - pinnedTransformed g ψ x s = 0 := by
  simp [pinnedTransformed, hs]

/-- Boundary cancellation at `unitTerminalTime`: `φ̃(x, 1) - ψ̃(x, 1) = 0`. -/
theorem pinnedTransformed_sub_at_one (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ ψ : SpaceTimeUnit d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pinnedTransformed g φ x unitTerminalTime - pinnedTransformed g ψ x unitTerminalTime = 0 := by
  simp

/-- Compatibility between `pinnedTransformed` on `exp(-V)` and `exp(-pinnedValue g V)`. -/
theorem pinnedTransformed_coleHopf (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (s : Set.Icc (0 : ℝ) 1) :
    pinnedTransformed g (fun p ↦ Real.exp (-V p.1 p.2.1)) x s =
      Real.exp (-pinnedValue g V x s.1) := by
  rw [pinnedTransformed_apply, pinnedValue_apply]
  split_ifs <;> rfl

/-- Raw recursive path-integral expectation operator `𝒯_ε`:
`(𝒯_ε φ)(x, t) = 𝔼_{ℙ^0_{x, t}}[φ̃(X_s, s) exp(-∫_t^s f(X_r, r) dr)]` with `s = min(1, t + ε)`. -/
def bootstrappingExpectationOp (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (φ : SpaceTimeUnit d → ℝ) (p : SpaceTimeUnit d) : ℝ :=
  ∫ ω, pinnedTransformed prob.g φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω)
      (clampedHorizonUnit p.2 ε) *
    Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
      (clampedHorizon (toNNRealUnit p.2) ε) ω) ∂(P_xt p.1 p.2)

/-- Function-level unfolding of `bootstrappingExpectationOp`. -/
theorem bootstrappingExpectationOp_def (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (φ : SpaceTimeUnit d → ℝ) :
    bootstrappingExpectationOp prob P_xt X_xt ε φ = fun p ↦
      ∫ ω, pinnedTransformed prob.g φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω)
          (clampedHorizonUnit p.2 ε) *
        Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
          (clampedHorizon (toNNRealUnit p.2) ε) ω) ∂(P_xt p.1 p.2) := by rfl

/-- Pointwise evaluation of `bootstrappingExpectationOp`. -/
@[simp, grind =] theorem bootstrappingExpectationOp_apply (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (φ : SpaceTimeUnit d → ℝ) (p : SpaceTimeUnit d) :
    bootstrappingExpectationOp prob P_xt X_xt ε φ p =
      ∫ ω, pinnedTransformed prob.g φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω)
          (clampedHorizonUnit p.2 ε) *
        Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
          (clampedHorizon (toNNRealUnit p.2) ε) ω) ∂(P_xt p.1 p.2) := by rfl

/-- Logarithmic value-iteration step (`eq:value_iteration`):
`V_{k}(x, t) = -log 𝔼_{ℙ^0_{x, t}}[exp(-Ṽ_{k-1}(X_s, s)) exp(-∫_t^s f(X_r, r) dr)]`. -/
def valueIterationStep (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  -Real.log (bootstrappingExpectationOp prob P_xt X_xt ε
    (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t))

/-- Function-level unfolding of `valueIterationStep`. -/
theorem valueIterationStep_def (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    valueIterationStep prob P_xt X_xt ε V = fun x t ↦
      -Real.log (bootstrappingExpectationOp prob P_xt X_xt ε
        (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t)) := by rfl

/-- Pointwise evaluation of `valueIterationStep`. -/
@[simp, grind =] theorem valueIterationStep_apply (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1) :
    valueIterationStep prob P_xt X_xt ε V x t =
      -Real.log (bootstrappingExpectationOp prob P_xt X_xt ε
        (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t)) := by rfl

/-! ### Section 3: Discounting Bounds and `L^∞` Contraction Inequality -/

/-- When `0 ≤ f` on `[0, 1]`, the short-horizon discounting factor `exp(-segmentWork)` lies in
`(0, 1]` for every path `ω`. -/
theorem exp_neg_segmentWork_le_one (prob : LQOptimalControl d m)
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1) (ε : ℝ≥0) (ω : Ω) :
    Real.exp (-segmentWork prob X (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε) ω) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos, segmentWork_apply]
  refine setIntegral_nonneg measurableSet_Ioc fun r hr ↦ hf_nn (X r ω) (r : ℝ) ⟨r.coe_nonneg, ?_⟩
  exact NNReal.coe_le_coe.mpr (hr.2.trans (clampedHorizon_le_one (toNNRealUnit t) ε))

/-- Under `f(x, r) ≥ f_inf` on `[0, 1]` and `t + ε ≤ 1`, pathwise integrability yields
`exp(-segmentWork prob X t (clampedHorizon t ε) ω) ≤ exp(-f_inf * ε)`. -/
theorem exp_neg_segmentWork_le (prob : LQOptimalControl d m) {f_inf : ℝ}
    (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {t ε : ℝ≥0} (htε : t + ε ≤ 1) {ω : Ω}
    (hint : IntegrableOn (fun r ↦ prob.f (X r ω) (r : ℝ))
      (Set.Ioc t (clampedHorizon t ε)) nnvolume) :
    Real.exp (-segmentWork prob X t (clampedHorizon t ε) ω) ≤ Real.exp (-f_inf * (ε : ℝ)) := by
  have hclamp : clampedHorizon t ε = t + ε := by simp [clampedHorizon_apply, min_eq_right htε]
  rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, segmentWork_apply, hclamp]
  rw [hclamp] at hint
  have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ f_inf) (Set.Ioc t (t + ε)) nnvolume := by
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t (t + ε))) :=
      isFiniteMeasure_restrict.mpr (by simp [nnvolume_Ioc])
    exact integrable_const f_inf
  have hconst_val : ∫ _ in Set.Ioc t (t + ε), f_inf ∂nnvolume = f_inf * (ε : ℝ) := by
    rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral le_self_add (fun _ ↦ f_inf),
      intervalIntegral.integral_const, NNReal.coe_add, add_sub_cancel_left, smul_eq_mul, mul_comm]
  rw [← hconst_val]
  refine setIntegral_mono_on hconst_int hint measurableSet_Ioc fun r hr ↦ ?_
  exact hf_lb (X r ω) (r : ℝ) ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr (hr.2.trans htε)⟩

/-- Private helper: integrability on `P_xt p.1 p.2` of `φ(X_s, s) * exp(-segmentWork)` for any
bounded continuous `φ` when `0 ≤ f` on `[0, 1]`. -/
private lemma integrable_bootstrappingIntegrand (prob : LQOptimalControl d m)
    {P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω}
    {X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ≥0} (hP : ∀ x t, IsProbabilityMeasure (P_xt x t))
    (hX_meas : ∀ x t, AEStronglyMeasurable
      (fun ω ↦ X_xt x t (clampedHorizon (toNNRealUnit t) ε) ω) (P_xt x t))
    (hW_meas : ∀ x t, AEStronglyMeasurable
      (segmentWork prob (X_xt x t) (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε))
      (P_xt x t))
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r)
    (φ : SpaceTimeUnit d →ᵇ ℝ) (p : SpaceTimeUnit d) :
    Integrable (fun ω ↦
      φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε) *
        Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
          (clampedHorizon (toNNRealUnit p.2) ε) ω)) (P_xt p.1 p.2) := by
  have := hP p.1 p.2
  have hm1 : AEStronglyMeasurable (fun ω ↦
      φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε))
      (P_xt p.1 p.2) :=
    φ.continuous.comp_aestronglyMeasurable ((hX_meas p.1 p.2).prodMk aestronglyMeasurable_const)
  have hm2 : AEStronglyMeasurable (fun ω ↦ Real.exp
      (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
        (clampedHorizon (toNNRealUnit p.2) ε) ω)) (P_xt p.1 p.2) :=
    Real.continuous_exp.comp_aestronglyMeasurable (hW_meas p.1 p.2).neg
  refine Integrable.of_bound (hm1.mul hm2) ‖φ‖ (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := φ.norm_coe_le_norm
    (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε)
  rw [Real.norm_eq_abs] at h1
  have h2 := exp_neg_segmentWork_le_one prob hf_nn (X_xt p.1 p.2) p.2 ε ω
  calc |φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε)| *
        Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
          (clampedHorizon (toNNRealUnit p.2) ε) ω)
      ≤ ‖φ‖ * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (norm_nonneg φ)
    _ = ‖φ‖ := mul_one _

/-- **Uniform `L^∞` Contraction Bound (`abs_bootstrappingExpectationOp_sub_le`, Appendix B)**:
under `f(x, r) ≥ f_inf ≥ 0`, for any `φ, ψ ∈ C_b(ℝ^d × [0, 1])` and `p ∈ ℝ^d × [0, 1]`,
`|𝒯_ε φ(p) - 𝒯_ε ψ(p)| ≤ exp(-f_inf * ε) ‖φ - ψ‖`. -/
theorem abs_bootstrappingExpectationOp_sub_le (prob : LQOptimalControl d m)
    {P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω}
    {X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ≥0} (hP : ∀ x t, IsProbabilityMeasure (P_xt x t))
    (hX_meas : ∀ x t, AEStronglyMeasurable
      (fun ω ↦ X_xt x t (clampedHorizon (toNNRealUnit t) ε) ω) (P_xt x t))
    (hW_meas : ∀ x t, AEStronglyMeasurable
      (segmentWork prob (X_xt x t) (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε))
      (P_xt x t))
    (hf_path : ∀ x t, ∀ᵐ ω ∂(P_xt x t), IntegrableOn (fun r ↦ prob.f (X_xt x t r ω) (r : ℝ))
      (Set.Ioc (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε)) nnvolume)
    {f_inf : ℝ} (hf_nn : 0 ≤ f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    (φ ψ : SpaceTimeUnit d →ᵇ ℝ) (p : SpaceTimeUnit d) :
    |bootstrappingExpectationOp prob P_xt X_xt ε φ p -
        bootstrappingExpectationOp prob P_xt X_xt ε ψ p| ≤
      Real.exp (-f_inf * (ε : ℝ)) * ‖φ - ψ‖ := by
  have := hP p.1 p.2
  have hf_nonneg : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r :=
    fun x r hr ↦ hf_nn.trans (hf_lb x r hr)
  rw [bootstrappingExpectationOp_apply, bootstrappingExpectationOp_apply]
  by_cases hs : (clampedHorizonUnit p.2 ε).1 < 1
  · have htε : toNNRealUnit p.2 + ε ≤ 1 := by
      have hs' : clampedHorizon (toNNRealUnit p.2) ε < 1 := NNReal.coe_lt_coe.mp hs
      by_contra hnot
      have h1 : (1 : ℝ≥0) ≤ toNNRealUnit p.2 + ε := le_of_not_ge hnot
      simp [clampedHorizon_apply, min_eq_left h1] at hs'
    simp only [pinnedTransformed_apply, hs, ↓reduceIte]
    have hint_φ := integrable_bootstrappingIntegrand prob hP hX_meas hW_meas hf_nonneg φ p
    have hint_ψ := integrable_bootstrappingIntegrand prob hP hX_meas hW_meas hf_nonneg ψ p
    rw [← integral_sub hint_φ hint_ψ, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hconst : ∫ _ : Ω, Real.exp (-f_inf * (ε : ℝ)) * ‖φ - ψ‖ ∂(P_xt p.1 p.2) =
        Real.exp (-f_inf * (ε : ℝ)) * ‖φ - ψ‖ := by simp
    rw [← hconst]
    refine integral_mono_ae (hint_φ.sub hint_ψ).norm (integrable_const _) ?_
    filter_upwards [hf_path p.1 p.2] with ω hω
    rw [ ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    have hdiff : |φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω,
          clampedHorizonUnit p.2 ε) -
        ψ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε)| ≤
        ‖φ - ψ‖ := by
      simpa [Real.norm_eq_abs] using (φ - ψ).norm_coe_le_norm
        (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε)
    exact mul_le_mul (exp_neg_segmentWork_le prob hf_lb (X_xt p.1 p.2) htε hω) hdiff
      (abs_nonneg _) (Real.exp_pos _).le
  · simp only [pinnedTransformed_apply, hs, ↓reduceIte, sub_self, abs_zero]
    positivity

/-! ### Section 4: Feller Semigroup Condition and Bundled Banach Contraction -/

/-- Feller regularity and measurability/integrability conditions on the uncontrolled Markovian
diffusion family `(P_xt, X_xt)` ensuring `𝒯_ε` preserves `terminalPinnedSet prob.g`
(Assumptions A3 and pathwise integrability of Theorem 3.3 / Appendix B). -/
def IsFellerBootstrapping (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) : Prop :=
  (∀ x t, IsProbabilityMeasure (P_xt x t)) ∧
  (∀ x, X_xt x unitTerminalTime 1 =ᵐ[P_xt x unitTerminalTime] fun _ ↦ x) ∧
  (∀ x t, AEStronglyMeasurable
    (fun ω ↦ X_xt x t (clampedHorizon (toNNRealUnit t) ε) ω) (P_xt x t)) ∧
  (∀ x t, AEStronglyMeasurable
    (segmentWork prob (X_xt x t) (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε))
    (P_xt x t)) ∧
  (∀ x t, ∀ᵐ ω ∂(P_xt x t), IntegrableOn (fun r ↦ prob.f (X_xt x t r ω) (r : ℝ))
    (Set.Ioc (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε)) nnvolume) ∧
  (∀ φ : SpaceTimeUnit d →ᵇ ℝ, Continuous (fun p : SpaceTimeUnit d ↦
    ∫ ω, φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε) *
      Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
        (clampedHorizon (toNNRealUnit p.2) ε) ω) ∂(P_xt p.1 p.2)))

/-- Definitional unfolding of `IsFellerBootstrapping`. -/
@[simp, grind =] theorem isFellerBootstrapping_iff (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) : IsFellerBootstrapping prob P_xt X_xt ε ↔
      (∀ x t, IsProbabilityMeasure (P_xt x t)) ∧
      (∀ x, X_xt x unitTerminalTime 1 =ᵐ[P_xt x unitTerminalTime] fun _ ↦ x) ∧
      (∀ x t, AEStronglyMeasurable
        (fun ω ↦ X_xt x t (clampedHorizon (toNNRealUnit t) ε) ω) (P_xt x t)) ∧
      (∀ x t, AEStronglyMeasurable
        (segmentWork prob (X_xt x t) (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε))
        (P_xt x t)) ∧
      (∀ x t, ∀ᵐ ω ∂(P_xt x t), IntegrableOn (fun r ↦ prob.f (X_xt x t r ω) (r : ℝ))
        (Set.Ioc (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε)) nnvolume) ∧
      (∀ φ : SpaceTimeUnit d →ᵇ ℝ, Continuous (fun p : SpaceTimeUnit d ↦
        ∫ ω, φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε) *
          Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
            (clampedHorizon (toNNRealUnit p.2) ε) ω) ∂(P_xt p.1 p.2))) := by rfl

/-- Nonnegative discounting factor `γ = exp(-f_inf * ε) ∈ ℝ≥0`. -/
def bootstrappingDiscountFactor (f_inf : ℝ) (ε : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp (-f_inf * (ε : ℝ)), (Real.exp_pos _).le⟩

/-- Function-level unfolding of `bootstrappingDiscountFactor`. -/
theorem bootstrappingDiscountFactor_def (f_inf : ℝ) (ε : ℝ≥0) :
    bootstrappingDiscountFactor f_inf ε = ⟨Real.exp (-f_inf * (ε : ℝ)), (Real.exp_pos _).le⟩ := by
  rfl

/-- Real coercion of `bootstrappingDiscountFactor`. -/
@[simp, grind =] theorem coe_bootstrappingDiscountFactor (f_inf : ℝ) (ε : ℝ≥0) :
    (bootstrappingDiscountFactor f_inf ε : ℝ) = Real.exp (-f_inf * (ε : ℝ)) := by rfl

/-- When `0 < f_inf` and `0 < ε`, the contraction factor satisfies `exp(-f_inf * ε) < 1`. -/
theorem bootstrappingDiscountFactor_lt_one {f_inf : ℝ} {ε : ℝ≥0} (hf : 0 < f_inf) (hε : 0 < ε) :
    bootstrappingDiscountFactor f_inf ε < 1 := by
  rw [← NNReal.coe_lt_coe, coe_bootstrappingDiscountFactor, NNReal.coe_one, Real.exp_lt_one_iff]
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  nlinarith

/-- Private helper: on `terminalPinnedSet prob.g`, `bootstrappingExpectationOp` agrees with the
jump-free Feller integral. -/
private lemma bootstrappingExpectationOp_eq_fellerIntegral (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) {φ : SpaceTimeUnit d →ᵇ ℝ} (hφ : φ ∈ terminalPinnedSet prob.g)
    (p : SpaceTimeUnit d) :
    bootstrappingExpectationOp prob P_xt X_xt ε φ p =
      ∫ ω, φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε) *
        Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
          (clampedHorizon (toNNRealUnit p.2) ε) ω) ∂(P_xt p.1 p.2) := by
  rw [bootstrappingExpectationOp_apply]
  congr 1; ext ω
  rw [pinnedTransformed_eq_of_mem_terminalPinnedSet hφ]

/-- Bundled recursive path-integral operator `𝒯_ε : terminalPinnedSet prob.g →
terminalPinnedSet prob.g` under `IsFellerBootstrapping` and `0 ≤ f` on `[0, 1]`. -/
def bootstrappingContraction (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r)
    (φ : terminalPinnedSet prob.g) : terminalPinnedSet prob.g :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (bootstrappingExpectationOp prob P_xt X_xt ε (φ : SpaceTimeUnit d →ᵇ ℝ))
      (by
        have heq : bootstrappingExpectationOp prob P_xt X_xt ε (φ : SpaceTimeUnit d →ᵇ ℝ) =
            fun p ↦ ∫ ω, (φ : SpaceTimeUnit d →ᵇ ℝ)
              (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε) *
              Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
                (clampedHorizon (toNNRealUnit p.2) ε) ω) ∂(P_xt p.1 p.2) :=
          funext (bootstrappingExpectationOp_eq_fellerIntegral prob P_xt X_xt ε φ.2)
        rw [heq]; exact hFeller.2.2.2.2.2 φ.1)
      ‖(φ : SpaceTimeUnit d →ᵇ ℝ)‖
      (fun p ↦ by
        have := hFeller.1 p.1 p.2
        rw [bootstrappingExpectationOp_eq_fellerIntegral prob P_xt X_xt ε φ.2 p]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hconst : ∫ _ : Ω, ‖(φ : SpaceTimeUnit d →ᵇ ℝ)‖ ∂(P_xt p.1 p.2) =
            ‖(φ : SpaceTimeUnit d →ᵇ ℝ)‖ := by simp
        rw [← hconst]
        have hint := integrable_bootstrappingIntegrand prob hFeller.1 hFeller.2.2.1
          hFeller.2.2.2.1 hf_nn φ.1 p
        refine integral_mono hint.norm (integrable_const _) fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := (φ : SpaceTimeUnit d →ᵇ ℝ).norm_coe_le_norm
          (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε)
        rw [Real.norm_eq_abs] at h1
        have h2 := exp_neg_segmentWork_le_one prob hf_nn (X_xt p.1 p.2) p.2 ε ω
        calc |(φ : SpaceTimeUnit d →ᵇ ℝ)
              (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω, clampedHorizonUnit p.2 ε)| *
              Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
                (clampedHorizon (toNNRealUnit p.2) ε) ω)
            ≤ ‖(φ : SpaceTimeUnit d →ᵇ ℝ)‖ * 1 :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (norm_nonneg _)
          _ = ‖(φ : SpaceTimeUnit d →ᵇ ℝ)‖ := mul_one _),
    fun x ↦ by
      have := hFeller.1 x unitTerminalTime
      change BoundedContinuousFunction.ofNormedAddCommGroup _ _ _ _ (x, unitTerminalTime) =
        Real.exp (-prob.g x)
      rw [congr_fun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _)
        (x, unitTerminalTime),
        bootstrappingExpectationOp_eq_fellerIntegral prob P_xt X_xt ε φ.2 (x, unitTerminalTime)]
      have hclamp : clampedHorizon 1 ε = 1 := by simp
      simp only [clampedHorizonUnit_unitTerminalTime, toNNRealUnit_unitTerminalTime, hclamp,
        segmentWork_self, neg_zero, Real.exp_zero, mul_one]
      have hae : (fun ω ↦ (φ : SpaceTimeUnit d →ᵇ ℝ)
          (X_xt x unitTerminalTime 1 ω, unitTerminalTime)) =ᵐ[P_xt x unitTerminalTime]
          fun _ ↦ Real.exp (-prob.g x) := by
        filter_upwards [hFeller.2.1 x] with ω hω
        rw [hω, φ.2 x]
      rw [integral_congr_ae hae]; simp⟩

/-- Function-level unfolding of `bootstrappingContraction` at a point `p : SpaceTimeUnit d`. -/
theorem bootstrappingContraction_def (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r)
    (φ : terminalPinnedSet prob.g) :
    ((bootstrappingContraction prob P_xt X_xt ε hFeller hf_nn φ : SpaceTimeUnit d →ᵇ ℝ) :
        SpaceTimeUnit d → ℝ) =
      bootstrappingExpectationOp prob P_xt X_xt ε (φ : SpaceTimeUnit d →ᵇ ℝ) := by
  simp only [bootstrappingContraction, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Pointwise evaluation of `bootstrappingContraction`. -/
@[simp, grind =] theorem bootstrappingContraction_apply (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r)
    (φ : terminalPinnedSet prob.g) (p : SpaceTimeUnit d) :
    (bootstrappingContraction prob P_xt X_xt ε hFeller hf_nn φ : SpaceTimeUnit d →ᵇ ℝ) p =
      bootstrappingExpectationOp prob P_xt X_xt ε (φ : SpaceTimeUnit d →ᵇ ℝ) p :=
  congr_fun (bootstrappingContraction_def prob P_xt X_xt ε hFeller hf_nn φ) p

/-- Strict positivity of `bootstrappingExpectationOp` on strictly positive elements of
`terminalPinnedSet prob.g`. -/
theorem bootstrappingExpectationOp_pos_of_pos (prob : LQOptimalControl d m)
    {P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω}
    {X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ≥0} (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r)
    {φ : SpaceTimeUnit d →ᵇ ℝ} (hφ : φ ∈ terminalPinnedSet prob.g)
    (hφ_pos : ∀ p, 0 < φ p) (p : SpaceTimeUnit d) :
    0 < bootstrappingExpectationOp prob P_xt X_xt ε φ p := by
  have := hFeller.1 p.1 p.2
  rw [bootstrappingExpectationOp_eq_fellerIntegral prob P_xt X_xt ε hφ p]
  have hint := integrable_bootstrappingIntegrand prob hFeller.1 hFeller.2.2.1
    hFeller.2.2.2.1 hf_nn φ p
  have hpos_all : ∀ ω, 0 < φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω,
      clampedHorizonUnit p.2 ε) * Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
        (clampedHorizon (toNNRealUnit p.2) ε) ω) :=
    fun ω ↦ mul_pos (hφ_pos _) (Real.exp_pos _)
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos_all ω).le) hint]
  have hsupp : Function.support (fun ω ↦ φ (X_xt p.1 p.2 (clampedHorizon (toNNRealUnit p.2) ε) ω,
      clampedHorizonUnit p.2 ε) * Real.exp (-segmentWork prob (X_xt p.1 p.2) (toNNRealUnit p.2)
        (clampedHorizon (toNNRealUnit p.2) ε) ω)) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (hpos_all ω).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- **Banach Contraction Theorem for `bootstrappingContraction` (Appendix B)**:
for `0 < f_inf` with `f(x, r) ≥ f_inf` on `[0, 1]` and `0 < ε`, `bootstrappingContraction` is a
strict contraction on `terminalPinnedSet prob.g` with rate `exp(-f_inf * ε) < 1`. -/
theorem contractingWith_bootstrappingContraction (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {ε : ℝ≥0} (hε : 0 < ε) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    {f_inf : ℝ} (hf_pos : 0 < f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r) :
    ContractingWith (bootstrappingDiscountFactor f_inf ε)
      (bootstrappingContraction prob P_xt X_xt ε hFeller
        (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr))) := by
  refine ⟨bootstrappingDiscountFactor_lt_one hf_pos hε, LipschitzWith.of_dist_le_mul fun φ ψ ↦ ?_⟩
  change dist (bootstrappingContraction prob P_xt X_xt ε hFeller _ φ : SpaceTimeUnit d →ᵇ ℝ)
      (bootstrappingContraction prob P_xt X_xt ε hFeller _ ψ : SpaceTimeUnit d →ᵇ ℝ) ≤
    (bootstrappingDiscountFactor f_inf ε : ℝ) *
      dist (φ : SpaceTimeUnit d →ᵇ ℝ) (ψ : SpaceTimeUnit d →ᵇ ℝ)
  rw [dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
  intro p
  rw [sub_apply, bootstrappingContraction_apply,
    bootstrappingContraction_apply, Real.norm_eq_abs, coe_bootstrappingDiscountFactor]
  exact abs_bootstrappingExpectationOp_sub_le prob hFeller.1 hFeller.2.2.1 hFeller.2.2.2.1
    hFeller.2.2.2.2.1 hf_pos.le hf_lb φ.1 ψ.1 p

end BootstrappingOperators

/-! ### Section 5: Fixed-Point Uniqueness and Theorem 3.3 Convergence -/

section ConvergenceTheorems

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Unique Banach fixed point `Z* ∈ terminalPinnedSet prob.g` of `bootstrappingContraction` when
`terminalPinnedSet prob.g` is nonempty. -/
def bootstrappingFixedPoint (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {ε : ℝ≥0} (hε : 0 < ε) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    {f_inf : ℝ} (hf_pos : 0 < f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    [Nonempty (terminalPinnedSet prob.g)] : terminalPinnedSet prob.g :=
  ContractingWith.fixedPoint
    (bootstrappingContraction prob P_xt X_xt ε hFeller
      (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)))
    (contractingWith_bootstrappingContraction prob P_xt X_xt hε hFeller hf_pos hf_lb)

/-- `bootstrappingFixedPoint` is a fixed point of `bootstrappingContraction`. -/
theorem bootstrappingFixedPoint_isFixedPt (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {ε : ℝ≥0} (hε : 0 < ε) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    {f_inf : ℝ} (hf_pos : 0 < f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    [Nonempty (terminalPinnedSet prob.g)] :
    bootstrappingContraction prob P_xt X_xt ε hFeller
      (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr))
      (bootstrappingFixedPoint prob P_xt X_xt hε hFeller hf_pos hf_lb) =
      bootstrappingFixedPoint prob P_xt X_xt hε hFeller hf_pos hf_lb :=
  (contractingWith_bootstrappingContraction prob P_xt X_xt hε hFeller
    hf_pos hf_lb).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point in `terminalPinnedSet prob.g`: any two fixed points of
`bootstrappingContraction` are equal. -/
theorem bootstrappingContraction_fixedPoint_unique (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {ε : ℝ≥0} (hε : 0 < ε) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    {f_inf : ℝ} (hf_pos : 0 < f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    {Z₁ Z₂ : terminalPinnedSet prob.g}
    (hZ₁ : bootstrappingContraction prob P_xt X_xt ε hFeller
      (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)) Z₁ = Z₁)
    (hZ₂ : bootstrappingContraction prob P_xt X_xt ε hFeller
      (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)) Z₂ = Z₂) : Z₁ = Z₂ :=
  (contractingWith_bootstrappingContraction prob P_xt X_xt hε hFeller
    hf_pos hf_lb).fixedPoint_unique' hZ₁ hZ₂

/-- Exponential `L^∞` convergence of any `bootstrappingContraction`-recursion `Z_{k+1} = 𝒯_ε Z_k`
to any fixed point `Z_star ∈ terminalPinnedSet prob.g`. -/
theorem norm_sub_le_and_tendsto_of_bootstrappingContraction (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {ε : ℝ≥0} (hε : 0 < ε) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    {f_inf : ℝ} (hf_pos : 0 < f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    {Z_star : terminalPinnedSet prob.g}
    (hZ_star : bootstrappingContraction prob P_xt X_xt ε hFeller
      (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)) Z_star = Z_star)
    (Z_seq : ℕ → terminalPinnedSet prob.g)
    (hZ_rec : ∀ k, Z_seq (k + 1) = bootstrappingContraction prob P_xt X_xt ε hFeller
      (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)) (Z_seq k)) :
    (∀ k : ℕ, ‖(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) - (Z_star : SpaceTimeUnit d →ᵇ ℝ)‖ ≤
      (Real.exp (-f_inf * (ε : ℝ))) ^ k *
        ‖(Z_seq 0 : SpaceTimeUnit d →ᵇ ℝ) - (Z_star : SpaceTimeUnit d →ᵇ ℝ)‖) ∧
    Tendsto Z_seq atTop (𝓝 Z_star) := by
  have hcontr := contractingWith_bootstrappingContraction prob P_xt X_xt hε hFeller hf_pos hf_lb
  have : Nonempty (terminalPinnedSet prob.g) := ⟨Z_star⟩
  have hfp : Z_star = hcontr.fixedPoint _ := hcontr.fixedPoint_unique hZ_star
  have hiter : ∀ k, Z_seq k = (bootstrappingContraction prob P_xt X_xt ε hFeller
      (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)))^[k] (Z_seq 0) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih, hZ_rec k]
  refine ⟨fun k ↦ ?_, ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      have hd := hcontr.dist_le_mul (Z_seq k) Z_star
      rw [← hZ_rec k, hZ_star] at hd
      change dist (Z_seq (k + 1) : SpaceTimeUnit d →ᵇ ℝ) (Z_star : SpaceTimeUnit d →ᵇ ℝ) ≤
        (bootstrappingDiscountFactor f_inf ε : ℝ) *
          dist (Z_seq k : SpaceTimeUnit d →ᵇ ℝ) (Z_star : SpaceTimeUnit d →ᵇ ℝ) at hd
      rw [dist_eq_norm, dist_eq_norm, coe_bootstrappingDiscountFactor] at hd
      calc ‖(Z_seq (k + 1) : SpaceTimeUnit d →ᵇ ℝ) - (Z_star : SpaceTimeUnit d →ᵇ ℝ)‖
          ≤ Real.exp (-f_inf * (ε : ℝ)) *
              ‖(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) - (Z_star : SpaceTimeUnit d →ᵇ ℝ)‖ := hd
        _ ≤ Real.exp (-f_inf * (ε : ℝ)) * ((Real.exp (-f_inf * (ε : ℝ))) ^ k *
              ‖(Z_seq 0 : SpaceTimeUnit d →ᵇ ℝ) - (Z_star : SpaceTimeUnit d →ᵇ ℝ)‖) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = (Real.exp (-f_inf * (ε : ℝ))) ^ (k + 1) *
              ‖(Z_seq 0 : SpaceTimeUnit d →ᵇ ℝ) - (Z_star : SpaceTimeUnit d →ᵇ ℝ)‖ := by ring
  · rw [funext hiter, hfp]
    exact hcontr.tendsto_iterate_fixedPoint (Z_seq 0)

/-- **Proposition 3.1 to Fixed-Point Equation Bridge**:
under `hV : IsHJBSolution prob V` with lower bound `V_inf ≤ V` on `ℝ^d × [0, 1]`, bounded
optimal control `‖u*(x, τ)‖² ≤ κ`, continuous running cost `prob.f`, and a post-`t` uncontrolled
diffusion realization `(ℱ_xt x t, B0_xt x t, P_xt x t, X_xt x t)` starting deterministically at
`X_xt x t t =ᵐ x`, the Cole–Hopf transform `exp(-V)` satisfies the bootstrapping fixed-point
identity `(𝒯_ε exp(-V))(x, t) = exp(-V(x, t))` for all `(x, t) ∈ ℝ^d × [0, 1]`. -/
theorem coleHopfTransform_eq_bootstrappingExpectationOp_of_isHJBSolution
    (prob : LQOptimalControl d m)
    {P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω}
    {ℱ_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Filtration ℝ≥0 mΩ}
    {B0_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Fin m → ℝ≥0 → Ω → ℝ}
    {X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (ε : ℝ≥0)
    (hB0 : ∀ x t, IsFilteredIndepPreBrownian (ℱ_xt x t) (B0_xt x t) (P_xt x t))
    (hX0 : ∀ x t, IsControlledDiffusionFrom prob (toNNRealUnit t) (hB0 x t) 0 (X_xt x t))
    (hinit : ∀ x t, X_xt x t (toNNRealUnit t) =ᵐ[P_xt x t] fun _ ↦ x)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (hf_cont : Continuous (Function.uncurry prob.f))
    (hf_path : ∀ x t, ∀ᵐ ω ∂(P_xt x t),
      IntegrableOn (fun τ ↦ prob.f (X_xt x t τ ω) (τ : ℝ)) (Set.Ioc (toNNRealUnit t) 1) nnvolume)
    {κ V_inf : ℝ}
    (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t)
    (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1) :
    coleHopfTransform V x t.1 =
      bootstrappingExpectationOp prob P_xt X_xt ε (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t) := by
  have := (hB0 x t).isProbabilityMeasure
  let s : ℝ≥0 := clampedHorizon (toNNRealUnit t) ε
  have hts : toNNRealUnit t ≤ s := by
    simp only [s, clampedHorizon_apply, le_min_iff]
    exact ⟨toNNRealUnit_le_one t, le_self_add⟩
  have hs1 : s ≤ 1 := clampedHorizon_le_one (toNNRealUnit t) ε
  have hVt_lb : ∀ y, V_inf ≤ V y ((toNNRealUnit t : ℝ≥0) : ℝ) := fun y ↦ hV_lb y t.1 t.2
  have hVs_lb : ∀ y, V_inf ≤ V y (s : ℝ) :=
    fun y ↦ hV_lb y (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs1⟩
  have hrec := coleHopfTransform_eq_condExp_base_recursion_bddBelow (hX0 x t) hV hf_cont le_rfl hts
    hs1 (hf_path x t) hu_opt_bd hVt_lb hVs_lb
  have hV_init : (fun ω ↦ coleHopfTransform V (X_xt x t (toNNRealUnit t) ω)
        ((toNNRealUnit t : ℝ≥0) : ℝ)) =ᵐ[P_xt x t]
      fun _ ↦ coleHopfTransform V x t.1 :=
    (hinit x t).mono fun ω hω ↦ by dsimp only; rw [hω, coe_toNNRealUnit]
  have hpin_eq :
      (fun ω ↦ Real.exp (-V (X_xt x t s ω) (s : ℝ) -
        segmentWork prob (X_xt x t) (toNNRealUnit t) s ω)) =
      fun ω ↦ pinnedTransformed prob.g (fun p ↦ Real.exp (-V p.1 p.2.1))
          (X_xt x t (clampedHorizon (toNNRealUnit t) ε) ω) (clampedHorizonUnit t ε) *
        Real.exp (-segmentWork prob (X_xt x t) (toNNRealUnit t)
          (clampedHorizon (toNNRealUnit t) ε) ω) := by
    ext ω
    have hp := pinnedTransformed_coleHopf prob.g V (X_xt x t s ω) (clampedHorizonUnit t ε)
    have hps : pinnedValue prob.g V (X_xt x t s ω) (s : ℝ) = V (X_xt x t s ω) (s : ℝ) := by
      rw [pinnedValue_apply]
      split_ifs with hlt
      · rfl
      · have hs_eq : (s : ℝ) = 1 :=
          le_antisymm (NNReal.coe_le_coe.mpr hs1) (not_lt.mp hlt)
        rw [hs_eq, hV.terminal]
    change Real.exp (-V (X_xt x t s ω) (s : ℝ) -
        segmentWork prob (X_xt x t) (toNNRealUnit t) s ω) =
      pinnedTransformed prob.g (fun p ↦ Real.exp (-V p.1 p.2.1))
          (X_xt x t s ω) (clampedHorizonUnit t ε) *
        Real.exp (-segmentWork prob (X_xt x t) (toNNRealUnit t) s ω)
    rw [hp, val_clampedHorizonUnit, hps, ← Real.exp_add, sub_eq_add_neg]
  calc coleHopfTransform V x t.1
      = ∫ _, coleHopfTransform V x t.1 ∂(P_xt x t) := by simp
    _ = ∫ ω, coleHopfTransform V (X_xt x t (toNNRealUnit t) ω)
          ((toNNRealUnit t : ℝ≥0) : ℝ) ∂(P_xt x t) :=
        integral_congr_ae hV_init.symm
    _ = ∫ ω, (P_xt x t)[fun ω' ↦ Real.exp (-V (X_xt x t s ω') (s : ℝ) -
          segmentWork prob (X_xt x t) (toNNRealUnit t) s ω') | (ℱ_xt x t) (toNNRealUnit t)] ω
          ∂(P_xt x t) :=
        integral_congr_ae hrec
    _ = ∫ ω, Real.exp (-V (X_xt x t s ω) (s : ℝ) -
          segmentWork prob (X_xt x t) (toNNRealUnit t) s ω) ∂(P_xt x t) :=
        integral_condExp ((ℱ_xt x t).le (toNNRealUnit t))
    _ = bootstrappingExpectationOp prob P_xt X_xt ε (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t) := by
        rw [bootstrappingExpectationOp_apply, hpin_eq]

/-- Private helper: if a continuous value function `V` bounded below by `V_inf` satisfies
`V(x, 1) = g(x)` and the recursive path-integral identity `exp(-V(x, t)) = (𝒯_ε exp(-V))(x, t)`
for `t < 1`, then its Cole–Hopf lift is a fixed point of `bootstrappingContraction`. -/
private theorem isFixedPt_coleHopfBoundedContinuous (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV_cont : Continuous (Function.uncurry V))
    {V_inf : ℝ} (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t)
    (hV_term : ∀ x, V x 1 = prob.g x)
    (hV_rec : ∀ x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      coleHopfTransform V x t.1 =
        bootstrappingExpectationOp prob P_xt X_xt ε (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t)) :
    let Z_V : terminalPinnedSet prob.g :=
      ⟨coleHopfBoundedContinuous V hV_cont V_inf hV_lb,
        mem_terminalPinnedSet_coleHopfBoundedContinuous V hV_cont V_inf hV_lb hV_term⟩
    bootstrappingContraction prob P_xt X_xt ε hFeller hf_nn Z_V = Z_V := by
  intro Z_V
  ext ⟨x, t⟩
  by_cases ht : t.1 < 1
  · rw [bootstrappingContraction_apply, coleHopfBoundedContinuous_def, ← hV_rec x t ht]
    simp
  · obtain rfl : t = unitTerminalTime := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
    rw [(bootstrappingContraction prob P_xt X_xt ε hFeller hf_nn Z_V).2 x, Z_V.2 x]

/-- Cole–Hopf lift of an HJB solution `IsHJBSolution prob V` bounded below on `ℝ^d × [0, 1]`
is a fixed point of `bootstrappingContraction`. -/
theorem isFixedPt_coleHopfBoundedContinuous_of_isHJBSolution (prob : LQOptimalControl d m)
    {P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω}
    {ℱ_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Filtration ℝ≥0 mΩ}
    {B0_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Fin m → ℝ≥0 → Ω → ℝ}
    {X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (ε : ℝ≥0) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    (hf_cont : Continuous (Function.uncurry prob.f))
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r)
    (hB0 : ∀ x t, IsFilteredIndepPreBrownian (ℱ_xt x t) (B0_xt x t) (P_xt x t))
    (hX0 : ∀ x t, IsControlledDiffusionFrom prob (toNNRealUnit t) (hB0 x t) 0 (X_xt x t))
    (hinit : ∀ x t, X_xt x t (toNNRealUnit t) =ᵐ[P_xt x t] fun _ ↦ x)
    (hf_path : ∀ x t, ∀ᵐ ω ∂(P_xt x t),
      IntegrableOn (fun τ ↦ prob.f (X_xt x t τ ω) (τ : ℝ)) (Set.Ioc (toNNRealUnit t) 1) nnvolume)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {κ V_inf : ℝ}
    (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t) :
    let Z_V : terminalPinnedSet prob.g :=
      ⟨coleHopfBoundedContinuous V (hV.isSpaceTimeC12.continuous.comp continuous_swap) V_inf hV_lb,
        mem_terminalPinnedSet_coleHopfBoundedContinuous V
          (hV.isSpaceTimeC12.continuous.comp continuous_swap) V_inf hV_lb hV.terminal⟩
    bootstrappingContraction prob P_xt X_xt ε hFeller hf_nn Z_V = Z_V :=
  isFixedPt_coleHopfBoundedContinuous prob P_xt X_xt ε hFeller hf_nn
    (hV.isSpaceTimeC12.continuous.comp continuous_swap) hV_lb hV.terminal
    (fun x t _ ↦ coleHopfTransform_eq_bootstrappingExpectationOp_of_isHJBSolution prob ε hB0 hX0
      hinit hV hf_cont hf_path hu_opt_bd hV_lb x t)

/-- Private Banach contraction convergence helper for a continuous value function satisfying the
fixed-point equation `hV_rec`. -/
private theorem tendsto_valueIteration_of_transformed (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {ε : ℝ≥0} (hε : 0 < ε) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    {f_inf : ℝ} (hf_pos : 0 < f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV_cont : Continuous (Function.uncurry V))
    {V_inf : ℝ} (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t)
    (hV_term : ∀ x, V x 1 = prob.g x)
    (hV_rec : ∀ x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      coleHopfTransform V x t.1 =
        bootstrappingExpectationOp prob P_xt X_xt ε (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t))
    (V_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Z_seq : ℕ → terminalPinnedSet prob.g)
    (hZ_eq : ∀ k (p : SpaceTimeUnit d),
      (Z_seq k : SpaceTimeUnit d →ᵇ ℝ) p = Real.exp (-V_seq k p.1 p.2.1))
    (hV_seq_step : ∀ k x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      V_seq (k + 1) x t.1 = valueIterationStep prob P_xt X_xt ε (V_seq k) x t) :
    let Z_V : terminalPinnedSet prob.g :=
      ⟨coleHopfBoundedContinuous V hV_cont V_inf hV_lb,
        mem_terminalPinnedSet_coleHopfBoundedContinuous V hV_cont V_inf hV_lb hV_term⟩
    (∀ k : ℕ, ‖(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) - (Z_V : SpaceTimeUnit d →ᵇ ℝ)‖ ≤
      (Real.exp (-f_inf * (ε : ℝ))) ^ k *
        ‖(Z_seq 0 : SpaceTimeUnit d →ᵇ ℝ) - (Z_V : SpaceTimeUnit d →ᵇ ℝ)‖) ∧
    Tendsto Z_seq atTop (𝓝 Z_V) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : Set.Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ V_seq k x t.1) atTop (𝓝 (V x t.1))) := by
  intro Z_V
  have hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r :=
    fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)
  have hZ_V_fix := isFixedPt_coleHopfBoundedContinuous prob P_xt X_xt ε hFeller hf_nn hV_cont
    hV_lb hV_term hV_rec
  have hZ_rec : ∀ k, Z_seq (k + 1) =
      bootstrappingContraction prob P_xt X_xt ε hFeller hf_nn (Z_seq k) := by
    intro k; ext ⟨x, t⟩
    by_cases ht : t.1 < 1
    · rw [hZ_eq (k + 1) (x, t), hV_seq_step k x t ht, valueIterationStep_apply, neg_neg,
        bootstrappingContraction_apply]
      have hfn : ((Z_seq k : SpaceTimeUnit d →ᵇ ℝ) : SpaceTimeUnit d → ℝ) =
          fun p ↦ Real.exp (-V_seq k p.1 p.2.1) := funext (hZ_eq k)
      rw [← hfn, Real.exp_log (bootstrappingExpectationOp_pos_of_pos prob hFeller hf_nn
        (Z_seq k).2 (fun p ↦ hZ_eq k p ▸ Real.exp_pos _) (x, t))]
    · obtain rfl : t = unitTerminalTime := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      rw [(Z_seq (k + 1)).2 x, (bootstrappingContraction prob P_xt X_xt ε hFeller hf_nn
        (Z_seq k)).2 x]
  obtain ⟨hbound, htend⟩ := norm_sub_le_and_tendsto_of_bootstrappingContraction prob P_xt X_xt hε
    hFeller hf_pos hf_lb hZ_V_fix Z_seq hZ_rec
  refine ⟨hbound, htend, fun x t ↦ ?_⟩
  have heval : Tendsto (fun k ↦ (Z_seq k : SpaceTimeUnit d →ᵇ ℝ) (x, t)) atTop
      (𝓝 ((Z_V : SpaceTimeUnit d →ᵇ ℝ) (x, t))) :=
    ((BoundedContinuousFunction.evalCLM ℝ (x, t)).continuous.comp continuous_subtype_val).tendsto
      Z_V |>.comp htend
  have hZ_V_val : (Z_V : SpaceTimeUnit d →ᵇ ℝ) (x, t) = Real.exp (-V x t.1) := by simp [Z_V]
  rw [hZ_V_val] at heval
  have hlog : Tendsto (fun k ↦ -Real.log ((Z_seq k : SpaceTimeUnit d →ᵇ ℝ) (x, t))) atTop
      (𝓝 (-Real.log (Real.exp (-V x t.1)))) :=
    ((Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp heval).neg
  simpa [hZ_eq _ (x, t)] using hlog

/-- Private helper: given an initial continuous bounded-below function `V_seq 0` pinned to `prob.g`
at `t = 1` and a sequence `V_seq` satisfying `eq:value_iteration`, its Cole–Hopf transforms lift
inductively to iterates `Z_seq : ℕ → terminalPinnedSet prob.g`. -/
private lemma exists_transformedIterates_of_bootstrapping (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℝ≥0) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r)
    (V_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hV0_cont : Continuous (Function.uncurry (V_seq 0)))
    {V0_inf : ℝ} (hV0_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V0_inf ≤ V_seq 0 x t)
    (hV_seq_term : ∀ k x, V_seq k x 1 = prob.g x)
    (hV_seq_step : ∀ k x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      V_seq (k + 1) x t.1 = valueIterationStep prob P_xt X_xt ε (V_seq k) x t) :
    ∃ Z_seq : ℕ → terminalPinnedSet prob.g,
      ∀ k (p : SpaceTimeUnit d),
        (Z_seq k : SpaceTimeUnit d →ᵇ ℝ) p = Real.exp (-V_seq k p.1 p.2.1) := by
  let Z₀ : terminalPinnedSet prob.g :=
    ⟨coleHopfBoundedContinuous (V_seq 0) hV0_cont V0_inf hV0_lb,
      mem_terminalPinnedSet_coleHopfBoundedContinuous (V_seq 0) hV0_cont V0_inf hV0_lb
        (hV_seq_term 0)⟩
  let T := bootstrappingContraction prob P_xt X_xt ε hFeller hf_nn
  refine ⟨fun k ↦ T^[k] Z₀, fun k ↦ ?_⟩
  induction k with
  | zero => intro p; simp [Z₀]
  | succ k ih =>
    intro ⟨x, t⟩
    dsimp only
    rw [Function.iterate_succ_apply' T k Z₀]
    by_cases ht : t.1 < 1
    · rw [bootstrappingContraction_apply, hV_seq_step k x t ht, valueIterationStep_apply, neg_neg]
      have hfn : (((T^[k] Z₀ : terminalPinnedSet prob.g) : SpaceTimeUnit d →ᵇ ℝ) :
          SpaceTimeUnit d → ℝ) = fun p ↦ Real.exp (-V_seq k p.1 p.2.1) := funext ih
      rw [← hfn, Real.exp_log (bootstrappingExpectationOp_pos_of_pos prob hFeller hf_nn
        (T^[k] Z₀).2 (fun p ↦ ih p ▸ Real.exp_pos _) (x, t))]
    · obtain rfl : t = unitTerminalTime := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      rw [(T (T^[k] Z₀)).2 x, val_unitTerminalTime, hV_seq_term (k + 1) x]

/-- **Theorem 3.3 (`tendsto_valueIteration_of_bootstrapping`, `chapters/3_method.tex` L64–75)**:
suppose `V` solves the HJB PDE (`IsHJBSolution prob V`) with lower bound `V_inf ≤ V` and
bounded optimal control `‖u*‖² ≤ κ`, `prob.f` is continuous and bounded below by `f_inf > 0`, and
`(ℱ_xt, B0_xt, P_xt, X_xt)` realizes the post-`t` uncontrolled diffusion starting at
`X_xt x t t =ᵐ x` and satisfying `IsFellerBootstrapping prob P_xt X_xt ε`. Then Proposition 3.1
implies `exp(-V)` is the unique fixed point of `𝒯_ε`, and for any initial continuous bounded-below
function `V_seq 0` pinned to `prob.g` at `t = 1`, the recursive value-iteration sequence
`V_seq (k + 1)` converges exponentially in Cole–Hopf `L^∞`-norm and pointwise `V_seq k x t → V x t`
for all `x ∈ ℝ^d`, `t ∈ [0, 1]`. -/
theorem tendsto_valueIteration_of_bootstrapping (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    {ℱ_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Filtration ℝ≥0 mΩ}
    {B0_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Fin m → ℝ≥0 → Ω → ℝ}
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {ε : ℝ≥0} (hε : 0 < ε) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    (hf_cont : Continuous (Function.uncurry prob.f))
    {f_inf : ℝ} (hf_pos : 0 < f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    (hB0 : ∀ x t, IsFilteredIndepPreBrownian (ℱ_xt x t) (B0_xt x t) (P_xt x t))
    (hX0 : ∀ x t, IsControlledDiffusionFrom prob (toNNRealUnit t) (hB0 x t) 0 (X_xt x t))
    (hinit : ∀ x t, X_xt x t (toNNRealUnit t) =ᵐ[P_xt x t] fun _ ↦ x)
    (hf_path : ∀ x t, ∀ᵐ ω ∂(P_xt x t),
      IntegrableOn (fun τ ↦ prob.f (X_xt x t τ ω) (τ : ℝ)) (Set.Ioc (toNNRealUnit t) 1) nnvolume)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {κ V_inf : ℝ}
    (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t)
    (V_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hV0_cont : Continuous (Function.uncurry (V_seq 0)))
    {V0_inf : ℝ} (hV0_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V0_inf ≤ V_seq 0 x t)
    (hV_seq_term : ∀ k x, V_seq k x 1 = prob.g x)
    (hV_seq_step : ∀ k x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      V_seq (k + 1) x t.1 = valueIterationStep prob P_xt X_xt ε (V_seq k) x t) :
    ∀ x : EuclideanSpace ℝ (Fin d), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ V_seq k x t) atTop (𝓝 (V x t)) := by
  obtain ⟨Z_seq, hZ_eq⟩ := exists_transformedIterates_of_bootstrapping prob P_xt X_xt ε hFeller
    (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)) V_seq hV0_cont hV0_lb hV_seq_term hV_seq_step
  have hV_rec : ∀ x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      coleHopfTransform V x t.1 =
        bootstrappingExpectationOp prob P_xt X_xt ε (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t) :=
    fun x t _ ↦ coleHopfTransform_eq_bootstrappingExpectationOp_of_isHJBSolution prob ε hB0 hX0
      hinit hV hf_cont hf_path hu_opt_bd hV_lb x t
  have hmain := tendsto_valueIteration_of_transformed prob P_xt X_xt hε hFeller hf_pos hf_lb
    (hV.isSpaceTimeC12.continuous.comp continuous_swap) hV_lb hV.terminal hV_rec V_seq Z_seq hZ_eq
    hV_seq_step
  exact fun x t ht ↦ hmain.2.2 x ⟨t, ht⟩

/-- Private helper: elementary Lipschitz inequality `|log a - log b| ≤ |a - b| / c` for `c > 0` and
`c ≤ a, c ≤ b`. -/
private lemma abs_log_sub_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have ha0 : 0 < a := hc.trans_le ha
  have hb0 : 0 < b := hc.trans_le hb
  rw [abs_sub_le_iff]
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne', div_sub_one hb0.ne'] at h1
    calc Real.log a - Real.log b ≤ (a - b) / b := h1
      _ ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb0.le
      _ ≤ |a - b| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hb
  · have h2 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne', div_sub_one ha0.ne'] at h2
    calc Real.log b - Real.log a ≤ (b - a) / a := h2
      _ ≤ |b - a| / a := div_le_div_of_nonneg_right (le_abs_self _) ha0.le
      _ = |a - b| / a := by rw [abs_sub_comm]
      _ ≤ |a - b| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc ha

/-- Private uniform convergence helper when `V` is bounded above and satisfies `hV_rec`. -/
private theorem tendstoUniformly_valueIteration_of_bddAbove (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {ε : ℝ≥0} (hε : 0 < ε) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    {f_inf : ℝ} (hf_pos : 0 < f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV_cont : Continuous (Function.uncurry V))
    {V_inf V_sup : ℝ} (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t)
    (hV_ub : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V x t ≤ V_sup)
    (hV_term : ∀ x, V x 1 = prob.g x)
    (hV_rec : ∀ x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      coleHopfTransform V x t.1 =
        bootstrappingExpectationOp prob P_xt X_xt ε (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t))
    (V_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Z_seq : ℕ → terminalPinnedSet prob.g)
    (hZ_eq : ∀ k (p : SpaceTimeUnit d),
      (Z_seq k : SpaceTimeUnit d →ᵇ ℝ) p = Real.exp (-V_seq k p.1 p.2.1))
    (hV_seq_step : ∀ k x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      V_seq (k + 1) x t.1 = valueIterationStep prob P_xt X_xt ε (V_seq k) x t) :
    TendstoUniformly (fun k (p : SpaceTimeUnit d) ↦ V_seq k p.1 p.2.1)
      (fun p : SpaceTimeUnit d ↦ V p.1 p.2.1) atTop := by
  let Z_V : terminalPinnedSet prob.g :=
    ⟨coleHopfBoundedContinuous V hV_cont V_inf hV_lb,
      mem_terminalPinnedSet_coleHopfBoundedContinuous V hV_cont V_inf hV_lb hV_term⟩
  have hmain := tendsto_valueIteration_of_transformed prob P_xt X_xt hε hFeller hf_pos hf_lb
    hV_cont hV_lb hV_term hV_rec V_seq Z_seq hZ_eq hV_seq_step
  have hnorm_zero : Tendsto
      (fun k ↦ ‖(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) - (Z_V : SpaceTimeUnit d →ᵇ ℝ)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (continuous_subtype_val.tendsto Z_V |>.comp hmain.2.1)
  let δ := Real.exp (-V_sup)
  have hδ_pos : 0 < δ := Real.exp_pos _
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  have h1 : ∀ᶠ k in atTop,
      ‖(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) - (Z_V : SpaceTimeUnit d →ᵇ ℝ)‖ < δ / 2 :=
    hnorm_zero.eventually (Iio_mem_nhds (half_pos hδ_pos))
  have h2 : ∀ᶠ k in atTop,
      ‖(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) - (Z_V : SpaceTimeUnit d →ᵇ ℝ)‖ < η * (δ / 2) :=
    hnorm_zero.eventually (Iio_mem_nhds (mul_pos hη (half_pos hδ_pos)))
  filter_upwards [h1, h2] with k hk1 hk2 p
  have hZp_diff : |(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) p - (Z_V : SpaceTimeUnit d →ᵇ ℝ) p| ≤
      ‖(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) - (Z_V : SpaceTimeUnit d →ᵇ ℝ)‖ := by
    simpa [Real.norm_eq_abs] using ((Z_seq k : SpaceTimeUnit d →ᵇ ℝ) - Z_V.1).norm_coe_le_norm p
  have hZV_ge : δ ≤ (Z_V : SpaceTimeUnit d →ᵇ ℝ) p := by
    simp only [Z_V, coleHopfBoundedContinuous_apply, δ, Real.exp_le_exp, neg_le_neg_iff]
    exact hV_ub p.1 p.2.1 p.2.2
  have hZk_ge : δ / 2 ≤ (Z_seq k : SpaceTimeUnit d →ᵇ ℝ) p := by
    have := abs_le.mp (hZp_diff.trans hk1.le); linarith
  have hlog_lip := abs_log_sub_log_le (half_pos hδ_pos) hZk_ge (by linarith : δ / 2 ≤ Z_V.1 p)
  have hV_diff : dist (V p.1 p.2.1) (V_seq k p.1 p.2.1) =
      |Real.log ((Z_seq k : SpaceTimeUnit d →ᵇ ℝ) p) -
        Real.log ((Z_V : SpaceTimeUnit d →ᵇ ℝ) p)| := by
    simp only [Real.dist_eq, hZ_eq k p, Z_V, coleHopfBoundedContinuous_apply, Real.log_exp]
    congr 1; ring
  rw [hV_diff]
  calc |Real.log ((Z_seq k : SpaceTimeUnit d →ᵇ ℝ) p) - Real.log ((Z_V : SpaceTimeUnit d →ᵇ ℝ) p)|
      ≤ |(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) p - (Z_V : SpaceTimeUnit d →ᵇ ℝ) p| / (δ / 2) := hlog_lip
    _ ≤ ‖(Z_seq k : SpaceTimeUnit d →ᵇ ℝ) - (Z_V : SpaceTimeUnit d →ᵇ ℝ)‖ / (δ / 2) :=
        div_le_div_of_nonneg_right hZp_diff (half_pos hδ_pos).le
    _ < (η * (δ / 2)) / (δ / 2) := div_lt_div_of_pos_right hk2 (half_pos hδ_pos)
    _ = η := mul_div_cancel_right₀ η (half_pos hδ_pos).ne'

/-- **Uniform Value-Iteration Convergence (Theorem 3.3)**: assuming `V` solves the HJB PDE
(`IsHJBSolution prob V`) with `V_inf ≤ V ≤ V_sup` on `ℝ^d × [0, 1]` and bounded optimal control,
`(ℱ_xt, B0_xt, P_xt, X_xt)` realizes the post-`t` uncontrolled Feller diffusion, and `V_seq 0` is
continuous, bounded below, and pinned to `prob.g` at `t = 1`, the bootstrapping sequence `V_seq`
converges uniformly on `SpaceTimeUnit d` to `V`. -/
theorem tendstoUniformly_valueIteration_of_bootstrapping (prob : LQOptimalControl d m)
    (P_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Measure Ω)
    {ℱ_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Filtration ℝ≥0 mΩ}
    {B0_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → Fin m → ℝ≥0 → Ω → ℝ}
    (X_xt : EuclideanSpace ℝ (Fin d) → Set.Icc (0 : ℝ) 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {ε : ℝ≥0} (hε : 0 < ε) (hFeller : IsFellerBootstrapping prob P_xt X_xt ε)
    (hf_cont : Continuous (Function.uncurry prob.f))
    {f_inf : ℝ} (hf_pos : 0 < f_inf) (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    (hB0 : ∀ x t, IsFilteredIndepPreBrownian (ℱ_xt x t) (B0_xt x t) (P_xt x t))
    (hX0 : ∀ x t, IsControlledDiffusionFrom prob (toNNRealUnit t) (hB0 x t) 0 (X_xt x t))
    (hinit : ∀ x t, X_xt x t (toNNRealUnit t) =ᵐ[P_xt x t] fun _ ↦ x)
    (hf_path : ∀ x t, ∀ᵐ ω ∂(P_xt x t),
      IntegrableOn (fun τ ↦ prob.f (X_xt x t τ ω) (τ : ℝ)) (Set.Ioc (toNNRealUnit t) 1) nnvolume)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {κ V_inf V_sup : ℝ}
    (hu_opt_bd : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖optimalControl prob.σ V x τ‖ ^ 2 ≤ κ)
    (hV_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V_inf ≤ V x t)
    (hV_ub : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V x t ≤ V_sup)
    (V_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hV0_cont : Continuous (Function.uncurry (V_seq 0)))
    {V0_inf : ℝ} (hV0_lb : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, V0_inf ≤ V_seq 0 x t)
    (hV_seq_term : ∀ k x, V_seq k x 1 = prob.g x)
    (hV_seq_step : ∀ k x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      V_seq (k + 1) x t.1 = valueIterationStep prob P_xt X_xt ε (V_seq k) x t) :
    TendstoUniformly (fun k (p : SpaceTimeUnit d) ↦ V_seq k p.1 p.2.1)
      (fun p : SpaceTimeUnit d ↦ V p.1 p.2.1) atTop := by
  obtain ⟨Z_seq, hZ_eq⟩ := exists_transformedIterates_of_bootstrapping prob P_xt X_xt ε hFeller
    (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)) V_seq hV0_cont hV0_lb hV_seq_term hV_seq_step
  have hV_rec : ∀ x (t : Set.Icc (0 : ℝ) 1), t.1 < 1 →
      coleHopfTransform V x t.1 =
        bootstrappingExpectationOp prob P_xt X_xt ε (fun p ↦ Real.exp (-V p.1 p.2.1)) (x, t) :=
    fun x t _ ↦ coleHopfTransform_eq_bootstrappingExpectationOp_of_isHJBSolution prob ε hB0 hX0
      hinit hV hf_cont hf_path hu_opt_bd hV_lb x t
  exact tendstoUniformly_valueIteration_of_bddAbove prob P_xt X_xt hε hFeller hf_pos hf_lb
    (hV.isSpaceTimeC12.continuous.comp continuous_swap) hV_lb hV_ub hV.terminal hV_rec V_seq Z_seq
    hZ_eq hV_seq_step

end ConvergenceTheorems

/-! ### Section 6: Concrete Instantiation on Multidimensional Wiener Space -/

section WienerInstantiation

/-- Standard `d`-dimensional Brownian trajectory on `MultiWienerSpace (Fin d)` initialized at
`x ∈ ℝ^d` at time `t ∈ [0, 1]`: `X^{x, t}_r(ω) = x + (W_{max(r, t)}(ω) - W_t(ω))`. -/
def wienerShiftedTrajectory (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1)
    (r : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + WithLp.toLp 2 (fun i ↦
    multiWienerCoord i (max r (toNNRealUnit t)) ω - multiWienerCoord i (toNNRealUnit t) ω)

/-- Function-level unfolding of `wienerShiftedTrajectory`. -/
theorem wienerShiftedTrajectory_def (d : ℕ) : wienerShiftedTrajectory d = fun x t r ω ↦
    x + WithLp.toLp 2 (fun i ↦
      multiWienerCoord i (max r (toNNRealUnit t)) ω - multiWienerCoord i (toNNRealUnit t) ω) := by
  rfl

/-- Coordinate evaluation of `wienerShiftedTrajectory`. -/
@[simp, grind =] theorem wienerShiftedTrajectory_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (t : Set.Icc (0 : ℝ) 1) (r : ℝ≥0) (ω : MultiWienerSpace (Fin d)) (i : Fin d) :
    wienerShiftedTrajectory d x t r ω i =
      x i + (multiWienerCoord i (max r (toNNRealUnit t)) ω -
        multiWienerCoord i (toNNRealUnit t) ω) := by rfl

/-- At `r = toNNRealUnit t`, `wienerShiftedTrajectory d x t r ω = x` everywhere. -/
@[simp] theorem wienerShiftedTrajectory_at_start (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (t : Set.Icc (0 : ℝ) 1) (ω : MultiWienerSpace (Fin d)) :
    wienerShiftedTrajectory d x t (toNNRealUnit t) ω = x := by
  ext i; simp

/-- Private helper: measurability in `ω` of `wienerShiftedTrajectory d x t r`. -/
private lemma measurable_wienerShiftedTrajectory (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (t : Set.Icc (0 : ℝ) 1) (r : ℝ≥0) :
    Measurable (wienerShiftedTrajectory d x t r) := by
  have hm_coord (i : Fin d) (u : ℝ≥0) : Measurable (multiWienerCoord i u) :=
    (adapted_multiWienerCoord i u).mono ((multiWienerFiltration (Fin d)).le u) le_rfl
  have hm_vec : Measurable (fun ω : MultiWienerSpace (Fin d) ↦ fun i : Fin d ↦
      multiWienerCoord i (max r (toNNRealUnit t)) ω - multiWienerCoord i (toNNRealUnit t) ω) :=
    measurable_pi_iff.mpr fun i ↦ (hm_coord i _).sub (hm_coord i _)
  exact measurable_const.add
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp hm_vec)

/-- Private helper: joint continuity in `((x, t), r)` of `wienerShiftedTrajectory` for fixed `ω`. -/
private lemma continuous_wienerShiftedTrajectory_path (d : ℕ) (ω : MultiWienerSpace (Fin d)) :
    Continuous (fun q : SpaceTimeUnit d × ℝ≥0 ↦ wienerShiftedTrajectory d q.1.1 q.1.2 q.2 ω) := by
  refine (continuous_fst.comp continuous_fst).add
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <| continuous_pi fun i ↦ ?_)
  have hc := continuous_multiWienerCoord i ω
  have ht : Continuous (fun q : SpaceTimeUnit d × ℝ≥0 ↦ toNNRealUnit q.1.2) :=
    continuous_toNNRealUnit.comp (continuous_snd.comp continuous_fst)
  exact (hc.comp (continuous_snd.max ht)).sub (hc.comp ht)

/-- Private helper: pathwise continuity of `q ↦ segmentWork` on `MultiWienerSpace (Fin d)` for
fixed `ω` when `prob.f` is jointly continuous. -/
private lemma continuous_segmentWork_wiener_path {d m : ℕ} (prob : LQOptimalControl d m)
    (hf_cont : Continuous (Function.uncurry prob.f)) (ε : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
    Continuous (fun p : SpaceTimeUnit d ↦ segmentWork prob (wienerShiftedTrajectory d p.1 p.2)
      (toNNRealUnit p.2) (clampedHorizon (toNNRealUnit p.2) ε) ω) := by
  rw [continuous_iff_seqContinuous]
  intro p_seq p hp
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Icc (0 : ℝ≥0) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [nnvolume_Icc])
  let g_qr : SpaceTimeUnit d × ℝ≥0 → ℝ :=
    fun q ↦ prob.f (wienerShiftedTrajectory d q.1.1 q.1.2 q.2 ω) (q.2 : ℝ)
  have hg_cont : Continuous g_qr :=
    hf_cont.comp ((continuous_wienerShiftedTrajectory_path d ω).prodMk
      (NNReal.continuous_coe.comp continuous_snd))
  obtain ⟨M, hM⟩ := (hp.isCompact_insert_range.prod (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)))
    |>.exists_bound_of_continuousOn hg_cont.continuousOn
  have hseg_eq (q : SpaceTimeUnit d) :
      segmentWork prob (wienerShiftedTrajectory d q.1 q.2)
        (toNNRealUnit q.2) (clampedHorizon (toNNRealUnit q.2) ε) ω =
      ∫ r in Set.Icc (0 : ℝ≥0) 1,
        (Set.Ioc (toNNRealUnit q.2) (clampedHorizon (toNNRealUnit q.2) ε)).indicator
          (fun r ↦ g_qr (q, r)) r ∂nnvolume := by
    have hsub : Set.Ioc (toNNRealUnit q.2) (clampedHorizon (toNNRealUnit q.2) ε) ⊆ Set.Icc 0 1 :=
      fun r hr ↦ ⟨bot_le, hr.2.trans (clampedHorizon_le_one _ _)⟩
    symm
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
      segmentWork_apply]
  simp_rw [hseg_eq]
  have ht_tend : Tendsto (fun n ↦ toNNRealUnit (p_seq n).2) atTop (𝓝 (toNNRealUnit p.2)) :=
    (continuous_toNNRealUnit.comp continuous_snd).tendsto p |>.comp hp
  have hs_tend : Tendsto (fun n ↦ clampedHorizon (toNNRealUnit (p_seq n).2) ε) atTop
      (𝓝 (clampedHorizon (toNNRealUnit p.2) ε)) := by
    simp_rw [clampedHorizon_apply]
    exact ((continuous_const.min (continuous_id.add continuous_const)).tendsto
      (toNNRealUnit p.2)).comp ht_tend
  have hsing (a : ℝ≥0) : ∀ᵐ r ∂(nnvolume.restrict (Set.Icc (0 : ℝ≥0) 1)), r ≠ a := by
    refine ae_restrict_of_ae (ae_iff.mpr ?_)
    have heq : {r : ℝ≥0 | ¬ r ≠ a} = Set.Icc a a := by ext r; simp
    rw [heq, nnvolume_Icc]; simp
  have hae_neq : ∀ᵐ r ∂(nnvolume.restrict (Set.Icc (0 : ℝ≥0) 1)),
      r ≠ toNNRealUnit p.2 ∧ r ≠ clampedHorizon (toNNRealUnit p.2) ε :=
    (hsing _).and (hsing _)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((hg_cont.comp ((continuous_const (y := p_seq n)).prodMk
      continuous_id)).measurable.indicator measurableSet_Ioc).aestronglyMeasurable)
    (integrable_const M)
    (fun n ↦ (ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ ?_)
    (hae_neq.mono fun r ⟨hrt, hrs⟩ ↦ ?_)
  · by_cases hmem : r ∈ Set.Ioc (toNNRealUnit (p_seq n).2)
        (clampedHorizon (toNNRealUnit (p_seq n).2) ε)
    · rw [Set.indicator_of_mem hmem]
      exact hM (p_seq n, r) ⟨Set.mem_insert_of_mem _ ⟨n, rfl⟩, hr⟩
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact (norm_nonneg _).trans (hM (p, 0) ⟨Set.mem_insert _ _, left_mem_Icc.mpr zero_le_one⟩)
  · have hg_lim : Tendsto (fun n ↦ g_qr (p_seq n, r)) atTop (𝓝 (g_qr (p, r))) :=
      (hg_cont.tendsto (p, r)).comp (hp.prodMk_nhds tendsto_const_nhds)
    by_cases hmem : r ∈ Set.Ioc (toNNRealUnit p.2) (clampedHorizon (toNNRealUnit p.2) ε)
    · have hrs_lt : r < clampedHorizon (toNNRealUnit p.2) ε := lt_of_le_of_ne hmem.2 hrs
      rw [Set.indicator_of_mem hmem]
      refine hg_lim.congr' ?_
      filter_upwards [ht_tend.eventually (Iio_mem_nhds hmem.1),
        hs_tend.eventually (Ioi_mem_nhds hrs_lt)] with n h1 h2
      have hn_mem : r ∈ Set.Ioc (toNNRealUnit (p_seq n).2)
          (clampedHorizon (toNNRealUnit (p_seq n).2) ε) := ⟨h1, le_of_lt h2⟩
      rw [Set.indicator_of_mem hn_mem]
    · rw [Set.indicator_of_notMem hmem]
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne hrt with hlt | hgt
      · filter_upwards [ht_tend.eventually (Ioi_mem_nhds hlt)] with n hn
        have hn_not : r ∉ Set.Ioc (toNNRealUnit (p_seq n).2)
            (clampedHorizon (toNNRealUnit (p_seq n).2) ε) := fun h ↦ not_lt_of_gt h.1 hn
        rw [Set.indicator_of_notMem hn_not]
      · have hs_lt : clampedHorizon (toNNRealUnit p.2) ε < r :=
          not_le.mp fun hle ↦ hmem ⟨hgt, hle⟩
        filter_upwards [hs_tend.eventually (Iio_mem_nhds hs_lt)] with n hn
        have hn_not : r ∉ Set.Ioc (toNNRealUnit (p_seq n).2)
            (clampedHorizon (toNNRealUnit (p_seq n).2) ε) := fun h ↦ not_le_of_gt hn h.2
        rw [Set.indicator_of_notMem hn_not]

/-- **Concrete Intended-Domain Instantiation (`isFellerBootstrapping_multiWiener`)**:
for any dimension `d : ℕ`, continuous running cost `prob.f` satisfying `0 ≤ prob.f x r` on
`ℝ^d × [0, 1]`, and step `ε : ℝ≥0`, standard `d`-dimensional Brownian motion on
`MultiWienerSpace (Fin d)` satisfies `IsFellerBootstrapping` (including unbounded quadratic costs
such as `f(x, t) = f_inf + ‖x‖^2`). -/
theorem isFellerBootstrapping_multiWiener {d m : ℕ} (prob : LQOptimalControl d m)
    (hf_cont : Continuous (Function.uncurry prob.f))
    (hf_nn : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ prob.f x r) (ε : ℝ≥0) :
    IsFellerBootstrapping prob (fun _ _ ↦ multiWienerMeasure (Fin d))
      (wienerShiftedTrajectory d) ε := by
  have hpath_cont (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1)
      (ω : MultiWienerSpace (Fin d)) :
      Continuous (fun r : ℝ≥0 ↦ prob.f (wienerShiftedTrajectory d x t r ω) (r : ℝ)) := by
    have hq : Continuous (fun r : ℝ≥0 ↦ ((x, t), r)) :=
      (continuous_const (y := (x, t))).prodMk continuous_id
    exact hf_cont.comp (((continuous_wienerShiftedTrajectory_path d ω).comp hq).prodMk
      NNReal.continuous_coe)
  have hW_sm (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) 1) :
      StronglyMeasurable (segmentWork prob (wienerShiftedTrajectory d x t)
        (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε)) := by
    have hfin : IsFiniteMeasure
        (nnvolume.restrict (Set.Ioc (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε))) :=
      isFiniteMeasure_restrict.mpr (by simp [nnvolume_Ioc])
    have hcar : Measurable (Function.uncurry fun (ω : MultiWienerSpace (Fin d)) (r : ℝ≥0) ↦
        prob.f (wienerShiftedTrajectory d x t r ω) (r : ℝ)) := by
      have hswap : Measurable (Function.uncurry fun (r : ℝ≥0) (ω : MultiWienerSpace (Fin d)) ↦
          prob.f (wienerShiftedTrajectory d x t r ω) (r : ℝ)) :=
        measurable_uncurry_of_continuous_of_measurable (hpath_cont x t)
          (fun r ↦ hf_cont.measurable.comp
            ((measurable_wienerShiftedTrajectory d x t r).prodMk measurable_const))
      exact hswap.comp measurable_swap
    rw [funext fun ω ↦ segmentWork_apply prob (wienerShiftedTrajectory d x t)
      (toNNRealUnit t) (clampedHorizon (toNNRealUnit t) ε) ω]
    exact hcar.stronglyMeasurable.integral_prod_right
  refine ⟨fun _ _ ↦ inferInstance,
    fun x ↦ .of_forall fun ω ↦ by
      simpa using wienerShiftedTrajectory_at_start d x unitTerminalTime ω,
    fun x t ↦ (measurable_wienerShiftedTrajectory d x t _).aestronglyMeasurable,
    fun x t ↦ (hW_sm x t).aestronglyMeasurable,
    fun x t ↦ .of_forall fun ω ↦
      ((hpath_cont x t ω).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self,
    fun φ ↦ ?_⟩
  rw [continuous_iff_seqContinuous]
  intro p_seq p hp
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
    (fun n ↦ (integrable_bootstrappingIntegrand prob
      (P_xt := fun _ _ ↦ multiWienerMeasure (Fin d))
      (fun _ _ ↦ inferInstance)
      (fun x t ↦ (measurable_wienerShiftedTrajectory d x t _).aestronglyMeasurable)
      (fun x t ↦ (hW_sm x t).aestronglyMeasurable) hf_nn φ (p_seq n)).aestronglyMeasurable)
    (integrable_const ‖φ‖)
    (fun n ↦ .of_forall fun ω ↦ ?_)
    (.of_forall fun ω ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := φ.norm_coe_le_norm (wienerShiftedTrajectory d (p_seq n).1 (p_seq n).2
      (clampedHorizon (toNNRealUnit (p_seq n).2) ε) ω, clampedHorizonUnit (p_seq n).2 ε)
    rw [Real.norm_eq_abs] at h1
    calc |φ (wienerShiftedTrajectory d (p_seq n).1 (p_seq n).2
            (clampedHorizon (toNNRealUnit (p_seq n).2) ε) ω, clampedHorizonUnit (p_seq n).2 ε)| *
          Real.exp (-segmentWork prob (wienerShiftedTrajectory d (p_seq n).1 (p_seq n).2)
            (toNNRealUnit (p_seq n).2) (clampedHorizon (toNNRealUnit (p_seq n).2) ε) ω)
        ≤ ‖φ‖ * 1 := mul_le_mul h1
            (exp_neg_segmentWork_le_one prob hf_nn _ (p_seq n).2 ε ω)
            (Real.exp_pos _).le (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  · have hclamp_cont : Continuous (fun q : SpaceTimeUnit d ↦
        clampedHorizon (toNNRealUnit q.2) ε) := by
      simp_rw [clampedHorizon_apply]
      exact continuous_const.min
        ((continuous_toNNRealUnit.comp continuous_snd).add continuous_const)
    have hX_cont : Continuous (fun q : SpaceTimeUnit d ↦
        (wienerShiftedTrajectory d q.1 q.2 (clampedHorizon (toNNRealUnit q.2) ε) ω,
          clampedHorizonUnit q.2 ε)) :=
      ((continuous_wienerShiftedTrajectory_path d ω).comp
        (continuous_id.prodMk hclamp_cont)).prodMk
        ((continuous_clampedHorizonUnit ε).comp continuous_snd)
    have h1 := (φ.continuous.comp hX_cont).tendsto p |>.comp hp
    have h2 := (Real.continuous_exp.comp (continuous_neg.comp
      (continuous_segmentWork_wiener_path prob hf_cont ε ω))).tendsto p |>.comp hp
    exact h1.mul h2

/-- Concrete non-vacuity specialization on `MultiWienerSpace (Fin d)` (`1 ≤ d`): a quadratic
LQ-SOC problem with running cost `f(x, t) = f_inf + ‖x‖^2` (`0 < f_inf`) and bounded continuous
terminal cost `g` jointly satisfies `IsFellerBootstrapping`, `Nonempty (terminalPinnedSet g)`, and
strict Banach contraction (`ContractingWith`) for every step `0 < ε`. -/
theorem isFellerBootstrapping_quadratic_multiWiener {d : ℕ} (hd : 1 ≤ d) {f_inf : ℝ}
    (hf_pos : 0 < f_inf) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hg_bdd : ∀ x, |g x| ≤ M) {ε : ℝ≥0} (hε : 0 < ε) :
    let prob : LQOptimalControl d d :=
      { b := 0
        σ := fun _ ↦ 1
        f := fun x _ ↦ f_inf + ‖x‖ ^ 2
        g := g }
    ∃ hFeller : IsFellerBootstrapping prob (fun _ _ ↦ multiWienerMeasure (Fin d))
        (wienerShiftedTrajectory d) ε,
      (∃ x : EuclideanSpace ℝ (Fin d), f_inf < prob.f x 0) ∧
      (terminalPinnedSet prob.g).Nonempty ∧
      ContractingWith (bootstrappingDiscountFactor f_inf ε)
        (bootstrappingContraction prob (fun _ _ ↦ multiWienerMeasure (Fin d))
          (wienerShiftedTrajectory d) ε hFeller
          (fun x _ _ ↦ add_nonneg hf_pos.le (sq_nonneg ‖x‖))) := by
  intro prob
  have hf_cont : Continuous (Function.uncurry prob.f) :=
    continuous_const.add ((continuous_norm.pow 2).comp continuous_fst)
  have hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r :=
    fun x _ _ ↦ le_add_of_nonneg_right (sq_nonneg ‖x‖)
  have hFeller := isFellerBootstrapping_multiWiener prob hf_cont
    (fun x r hr ↦ hf_pos.le.trans (hf_lb x r hr)) ε
  have hx : ∃ x : EuclideanSpace ℝ (Fin d), f_inf < prob.f x 0 := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), ?_⟩
    simp [prob, PiLp.norm_single]
  exact ⟨hFeller, hx, nonempty_terminalPinnedSet_of_bounded hg_cont hg_bdd,
    contractingWith_bootstrappingContraction prob _ _ hε hFeller hf_pos hf_lb⟩

end WienerInstantiation

end Papers.arxiv_2608_10777
end

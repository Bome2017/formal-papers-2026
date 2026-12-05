module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Misra, Marc Vuffray, Anatoly
   Zlotnik, Aleksandr M. Rudkevich, "General Revenue Adequacy Conditions for Energy Transport
   Networks", arXiv:2605.21620, https://arxiv.org/abs/2605.21620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# General Commodity Market Model and Revenue Adequacy

Formalization of the general commodity transport market model, Karush–Kuhn–Tucker optimality
formulation, star-shapedness conditions, repaired revenue adequacy theorem, and counterexample to
the unamended formulation from Section 2 of Misra, Vuffray, Zlotnik, and Rudkevich
(`arXiv:2605.21620`).

## Main declarations

1. **System and market feasible sets**: `systemFeasibleSet`, `projectedFeasibleSet`,
   `marketFeasibleSet`, with `_def` and `mem_*_iff` simp/grind lemmas.
2. **Transport market nonlinear program and KKT formulation**: `TransportMarket`,
   `TransportMarket.toNonlinearProgram`, `TransportMarket.IsPrimalFeasible`,
   `TransportMarket.IsLocalOptimal`, `TransportMarket.IsKKTPoint`,
   `TransportMarket.isKKTPoint_iff_nonlinearProgram`, and
   `TransportMarket.exists_isKKTPoint_of_isLocalOptimal_hasMFCQ`.
3. **Net revenue and revenue adequacy**: `netRevenue`, `netRevenue_eq_neg_inner`,
   `IsRevenueAdequate`.
4. **Constraint qualification and star-shapedness conditions**: `SatisfiesStrictSystemMFCQ`,
   `SatisfiesSystemMFCQ`, `IsLocallyStarShaped`, `IsGloballyStarShaped`, and
   `IsGloballyStarShaped.isLocallyStarShaped`.
5. **Repaired revenue adequacy theorem and counterexample**: `HasShrinkageFeasibleDirection`,
   `IsLiftedLocallyStarShaped`, `IsLiftedLocallyStarShaped.hasShrinkageFeasibleDirection`,
   `revenueAdequate_of_isKKTPoint_hasShrinkageFeasibleDirection`,
   `revenueAdequate_of_isKKTPoint_isLiftedLocallyStarShaped`,
   `revenueAdequate_of_isLocalOptimal_hasMFCQ_isLiftedLocallyStarShaped`, and
   `theorem1_counterexample`.

## Source correspondence

Anchored to `main.tex` (`\label{sec:model}`):
- `\label{sec:flow_network}`: `\eqref{eq:feas_set}` (`systemFeasibleSet`), line 226
  (`projectedFeasibleSet`), `\eqref{eq:market_set}` (`marketFeasibleSet`),
  `\eqref{eq:min_cost_formulation}`–`\eqref{eq:min_cost_set_formulation}`
  (`TransportMarket`, `TransportMarket.toNonlinearProgram`, `TransportMarket.IsPrimalFeasible`,
  `TransportMarket.IsLocalOptimal`).
- `\label{sec:rev_ad_general}`: `\eqref{eq:revenue}` (`netRevenue`, `IsRevenueAdequate`),
  `\label{con:cq_condition}` (`SatisfiesStrictSystemMFCQ`, `SatisfiesSystemMFCQ`),
  `\label{con:local_condition}` (`IsLocallyStarShaped`),
  `\label{con:global_condition}` (`IsGloballyStarShaped`),
  `\label{eq:condition2_to_1}` (`IsGloballyStarShaped.isLocallyStarShaped`),
  `\eqref{eq:thm1_lagrangian}`–`\eqref{eq:partial_y}` (`TransportMarket.IsKKTPoint`),
  `\label{thm:revenue_adequacy_general}` (`HasShrinkageFeasibleDirection`,
  `IsLiftedLocallyStarShaped`, `revenueAdequate_of_isKKTPoint_hasShrinkageFeasibleDirection`,
  `revenueAdequate_of_isKKTPoint_isLiftedLocallyStarShaped`,
  `revenueAdequate_of_isLocalOptimal_hasMFCQ_isLiftedLocallyStarShaped`,
  `theorem1_counterexample`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2605_21620

/-! ### 1. System and Market Feasible Sets -/

section FeasibleSets

/-- System feasible set `S = {(x, y) | H x y = 0 ∧ G x y ≤ 0}` for physical equality and
inequality constraints. -/
def systemFeasibleSet {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ) :
    Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) :=
  {p | (∀ j, H p.1 p.2 j = 0) ∧ (∀ i, G p.1 p.2 i ≤ 0)}

/-- Definitional unfolding of `systemFeasibleSet`. -/
theorem systemFeasibleSet_def {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ) :
    systemFeasibleSet H G = {p | (∀ j, H p.1 p.2 j = 0) ∧ (∀ i, G p.1 p.2 i ≤ 0)} := rfl

@[simp, grind =]
theorem mem_systemFeasibleSet_iff {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)} :
    (x, y) ∈ systemFeasibleSet H G ↔ (∀ j, H x y j = 0) ∧ (∀ i, G x y i ≤ 0) := Iff.rfl

/-- Projection `S_x = {x | ∃ y, (x, y) ∈ S}` of the system feasible set onto the market-exposed
variables `x`. -/
def projectedFeasibleSet {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  Prod.fst '' systemFeasibleSet H G

/-- Definitional unfolding of `projectedFeasibleSet`. -/
theorem projectedFeasibleSet_def {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ) :
    projectedFeasibleSet H G = Prod.fst '' systemFeasibleSet H G := rfl

@[simp, grind =]
theorem mem_projectedFeasibleSet_iff {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ projectedFeasibleSet H G ↔ ∃ y, (x, y) ∈ systemFeasibleSet H G := by
  simp [projectedFeasibleSet]

/-- Allowable set of market outcomes `M = {(q, x) | x = q - d ∧ qMin ≤ q ≤ qMax}`. -/
def marketFeasibleSet {N : ℕ} (d qMin qMax : EuclideanSpace ℝ (Fin N)) :
    Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  {p | p.2 = p.1 - d ∧ ∀ k, qMin k ≤ p.1 k ∧ p.1 k ≤ qMax k}

/-- Definitional unfolding of `marketFeasibleSet`. -/
theorem marketFeasibleSet_def {N : ℕ} (d qMin qMax : EuclideanSpace ℝ (Fin N)) :
    marketFeasibleSet d qMin qMax =
      {p | p.2 = p.1 - d ∧ ∀ k, qMin k ≤ p.1 k ∧ p.1 k ≤ qMax k} := rfl

@[simp, grind =]
theorem mem_marketFeasibleSet_iff {N : ℕ} (d qMin qMax q x : EuclideanSpace ℝ (Fin N)) :
    (q, x) ∈ marketFeasibleSet d qMin qMax ↔
      x = q - d ∧ ∀ k, qMin k ≤ q k ∧ q k ≤ qMax k := Iff.rfl

end FeasibleSets

/-! ### 2. Transport Market Optimization and KKT Conditions -/

section MarketOptimization

/-- Abstract commodity transport market with `N` market participants, `N_y` internal system state
and control variables, `N_h` physical equality constraints, and `N_g` physical inequality
constraints (`ineqCon x y i ≤ 0`). -/
@[ext]
structure TransportMarket (N N_y N_h N_g : ℕ) where
  /-- Economic cost function `c(q)` of supplied/consumed quantities `q`. -/
  cost : EuclideanSpace ℝ (Fin N) → ℝ
  /-- Fixed commodity outflows `d` not determined by the market. -/
  demand : EuclideanSpace ℝ (Fin N)
  /-- Minimum nomination bounds `qMin` on traded quantities `q`. -/
  qMin : EuclideanSpace ℝ (Fin N)
  /-- Maximum nomination bounds `qMax` on traded quantities `q`. -/
  qMax : EuclideanSpace ℝ (Fin N)
  /-- Physical equality constraint functions `H(x, y) = 0`. -/
  eqCon : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ
  /-- Physical inequality constraint functions `G(x, y) ≤ 0`. -/
  ineqCon : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ

namespace TransportMarket

/-- Embedding of a `TransportMarket` into `Optimization.NonlinearProgram` over `(q, x, y)` with
`0 ≤ ineqCon` sign convention. -/
def toNonlinearProgram {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g) :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
      (Fin N ⊕ Fin N_h) (Fin N ⊕ Fin N ⊕ Fin N_g) where
  obj p := M.cost p.1
  eqCon := Sum.elim
    (fun k p ↦ p.2.1 k - p.1 k + M.demand k)
    (fun j p ↦ M.eqCon p.2.1 p.2.2 j)
  ineqCon := Sum.elim
    (fun k p ↦ p.1 k - M.qMin k)
    (Sum.elim
      (fun k p ↦ M.qMax k - p.1 k)
      (fun i p ↦ -M.ineqCon p.2.1 p.2.2 i))

/-- Definitional unfolding of `TransportMarket.toNonlinearProgram`. -/
theorem toNonlinearProgram_def {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g) :
    M.toNonlinearProgram =
      { obj := fun p ↦ M.cost p.1
        eqCon := Sum.elim
          (fun k p ↦ p.2.1 k - p.1 k + M.demand k)
          (fun j p ↦ M.eqCon p.2.1 p.2.2 j)
        ineqCon := Sum.elim
          (fun k p ↦ p.1 k - M.qMin k)
          (Sum.elim
            (fun k p ↦ M.qMax k - p.1 k)
            (fun i p ↦ -M.ineqCon p.2.1 p.2.2 i)) } := rfl

@[simp]
theorem toNonlinearProgram_obj {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) :
    M.toNonlinearProgram.obj p = M.cost p.1 := rfl

@[simp]
theorem toNonlinearProgram_eqCon {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g) :
    M.toNonlinearProgram.eqCon =
      Sum.elim
        (fun k p ↦ p.2.1 k - p.1 k + M.demand k)
        (fun j p ↦ M.eqCon p.2.1 p.2.2 j) := rfl

@[simp]
theorem toNonlinearProgram_ineqCon {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g) :
    M.toNonlinearProgram.ineqCon =
      Sum.elim
        (fun k p ↦ p.1 k - M.qMin k)
        (Sum.elim
          (fun k p ↦ M.qMax k - p.1 k)
          (fun i p ↦ -M.ineqCon p.2.1 p.2.2 i)) := rfl

/-- Primal feasibility of `(q, x, y)` in `M`: `(q, x) ∈ marketFeasibleSet` and
`(x, y) ∈ systemFeasibleSet`. -/
def IsPrimalFeasible {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) : Prop :=
  (q, x) ∈ marketFeasibleSet M.demand M.qMin M.qMax ∧ (x, y) ∈ systemFeasibleSet M.eqCon M.ineqCon

/-- Definitional unfolding of `TransportMarket.IsPrimalFeasible`. -/
theorem isPrimalFeasible_def {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) :
    M.IsPrimalFeasible q x y =
      ((q, x) ∈ marketFeasibleSet M.demand M.qMin M.qMax ∧
        (x, y) ∈ systemFeasibleSet M.eqCon M.ineqCon) := rfl

@[simp, grind =]
theorem isPrimalFeasible_iff {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) :
    M.IsPrimalFeasible q x y ↔
      (q, x) ∈ marketFeasibleSet M.demand M.qMin M.qMax ∧
        (x, y) ∈ systemFeasibleSet M.eqCon M.ineqCon := Iff.rfl

/-- Equivalence between primal feasibility in `M` and feasibility in `M.toNonlinearProgram`. -/
theorem isPrimalFeasible_iff_nonlinearProgram {N N_y N_h N_g : ℕ}
    (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) :
    M.IsPrimalFeasible q x y ↔ M.toNonlinearProgram.IsFeasible (q, x, y) := by
  simp only [isPrimalFeasible_iff, mem_marketFeasibleSet_iff, mem_systemFeasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff, toNonlinearProgram]
  constructor
  · rintro ⟨⟨hx, hq⟩, hH, hG⟩
    refine ⟨?_, ?_⟩
    · rintro (k | j)
      · have hxk : x k = q k - M.demand k := by rw [hx]; rfl
        simp [hxk]
      · exact hH j
    · rintro (k | (k | i))
      · simp [(hq k).1]
      · simp [(hq k).2]
      · simp [hG i]
  · rintro ⟨heq, hineq⟩
    refine ⟨⟨?_, fun k ↦ ⟨?_, ?_⟩⟩, fun j ↦ ?_, fun i ↦ ?_⟩
    · ext k
      have hk := heq (Sum.inl k)
      simp only [Sum.elim_inl] at hk
      change x k = q k - M.demand k
      linarith
    · have hk := hineq (Sum.inl k)
      simp only [Sum.elim_inl] at hk
      linarith
    · have hk := hineq (Sum.inr (Sum.inl k))
      simp only [Sum.elim_inr, Sum.elim_inl] at hk
      linarith
    · exact heq (Sum.inr j)
    · have hi := hineq (Sum.inr (Sum.inr i))
      simp only [Sum.elim_inr, Sum.elim_inr] at hi
      linarith

/-- Local optimality of `(q, x, y)` for `M`: primal feasibility together with a local minimum of
`M.cost q` on `M.toNonlinearProgram.feasibleSet`. -/
def IsLocalOptimal {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) : Prop :=
  M.IsPrimalFeasible q x y ∧
    IsLocalMinOn M.toNonlinearProgram.obj M.toNonlinearProgram.feasibleSet (q, x, y)

/-- Definitional unfolding of `TransportMarket.IsLocalOptimal`. -/
theorem isLocalOptimal_def {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) :
    M.IsLocalOptimal q x y =
      (M.IsPrimalFeasible q x y ∧
        IsLocalMinOn M.toNonlinearProgram.obj M.toNonlinearProgram.feasibleSet (q, x, y)) := rfl

@[simp, grind =]
theorem isLocalOptimal_iff {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) :
    M.IsLocalOptimal q x y ↔
      M.IsPrimalFeasible q x y ∧
        IsLocalMinOn M.toNonlinearProgram.obj M.toNonlinearProgram.feasibleSet (q, x, y) := Iff.rfl

/-- Primal-dual Karush–Kuhn–Tucker (KKT) conditions for `M` at primal variables `(q, x, y)` and
dual variables `(μLow, μHigh, lam, νIneq, νEq)`. -/
def IsKKTPoint {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y))
    (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin N_g → ℝ) (νEq : Fin N_h → ℝ) : Prop :=
  M.IsPrimalFeasible q x y ∧
  (∀ k, 0 ≤ μLow k) ∧ (∀ k, 0 ≤ μHigh k) ∧ (∀ i, 0 ≤ νIneq i) ∧
  (∀ k, μLow k * (M.qMin k - q k) = 0) ∧
  (∀ k, μHigh k * (q k - M.qMax k) = 0) ∧
  (∀ i, νIneq i * M.ineqCon x y i = 0) ∧
  (fderiv ℝ M.cost q - (∑ k, μLow k • EuclideanSpace.proj (𝕜 := ℝ) k) +
    (∑ k, μHigh k • EuclideanSpace.proj (𝕜 := ℝ) k) -
    (∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) = 0) ∧
  ((∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) +
    (∑ i, νIneq i • fderiv ℝ (fun x' ↦ M.ineqCon x' y i) x) +
    (∑ j, νEq j • fderiv ℝ (fun x' ↦ M.eqCon x' y j) x) = 0) ∧
  ((∑ i, νIneq i • fderiv ℝ (fun y' ↦ M.ineqCon x y' i) y) +
    (∑ j, νEq j • fderiv ℝ (fun y' ↦ M.eqCon x y' j) y) = 0)

/-- Definitional unfolding of `TransportMarket.IsKKTPoint`. -/
theorem isKKTPoint_def {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y))
    (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin N_g → ℝ) (νEq : Fin N_h → ℝ) :
    M.IsKKTPoint q x y μLow μHigh lam νIneq νEq =
      (M.IsPrimalFeasible q x y ∧
      (∀ k, 0 ≤ μLow k) ∧ (∀ k, 0 ≤ μHigh k) ∧ (∀ i, 0 ≤ νIneq i) ∧
      (∀ k, μLow k * (M.qMin k - q k) = 0) ∧
      (∀ k, μHigh k * (q k - M.qMax k) = 0) ∧
      (∀ i, νIneq i * M.ineqCon x y i = 0) ∧
      (fderiv ℝ M.cost q - (∑ k, μLow k • EuclideanSpace.proj (𝕜 := ℝ) k) +
        (∑ k, μHigh k • EuclideanSpace.proj (𝕜 := ℝ) k) -
        (∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) = 0) ∧
      ((∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) +
        (∑ i, νIneq i • fderiv ℝ (fun x' ↦ M.ineqCon x' y i) x) +
        (∑ j, νEq j • fderiv ℝ (fun x' ↦ M.eqCon x' y j) x) = 0) ∧
      ((∑ i, νIneq i • fderiv ℝ (fun y' ↦ M.ineqCon x y' i) y) +
        (∑ j, νEq j • fderiv ℝ (fun y' ↦ M.eqCon x y' j) y) = 0)) := rfl

@[simp, grind =]
theorem isKKTPoint_iff {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y))
    (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin N_g → ℝ) (νEq : Fin N_h → ℝ) :
    M.IsKKTPoint q x y μLow μHigh lam νIneq νEq ↔
      M.IsPrimalFeasible q x y ∧
      (∀ k, 0 ≤ μLow k) ∧ (∀ k, 0 ≤ μHigh k) ∧ (∀ i, 0 ≤ νIneq i) ∧
      (∀ k, μLow k * (M.qMin k - q k) = 0) ∧
      (∀ k, μHigh k * (q k - M.qMax k) = 0) ∧
      (∀ i, νIneq i * M.ineqCon x y i = 0) ∧
      (fderiv ℝ M.cost q - (∑ k, μLow k • EuclideanSpace.proj (𝕜 := ℝ) k) +
        (∑ k, μHigh k • EuclideanSpace.proj (𝕜 := ℝ) k) -
        (∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) = 0) ∧
      ((∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) +
        (∑ i, νIneq i • fderiv ℝ (fun x' ↦ M.ineqCon x' y i) x) +
        (∑ j, νEq j • fderiv ℝ (fun x' ↦ M.eqCon x' y j) x) = 0) ∧
      ((∑ i, νIneq i • fderiv ℝ (fun y' ↦ M.ineqCon x y' i) y) +
        (∑ j, νEq j • fderiv ℝ (fun y' ↦ M.eqCon x y' j) y) = 0) := Iff.rfl

private lemma fderiv_prod_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × F → ℝ} {x : E} {y : F}
    (hf : DifferentiableAt ℝ f (x, y)) (dx : E) (dy : F) :
    fderiv ℝ f (x, y) (dx, dy) =
      fderiv ℝ (fun x' ↦ f (x', y)) x dx + fderiv ℝ (fun y' ↦ f (x, y')) y dy := by
  have h1 : HasFDerivAt (fun x' ↦ f (x', y))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have h2 : HasFDerivAt (fun y' ↦ f (x, y'))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ E F)) y :=
    hf.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add]
  change fderiv ℝ f (x, y) (dx, dy) = fderiv ℝ f (x, y) ((dx, 0) + (0, dy))
  rw [Prod.mk_add_mk, add_zero, zero_add]

private lemma fderiv_market_obj {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)}
    (hCost : DifferentiableAt ℝ M.cost q) (dq dx : EuclideanSpace ℝ (Fin N))
    (dy : EuclideanSpace ℝ (Fin N_y)) :
    fderiv ℝ M.toNonlinearProgram.obj (q, x, y) (dq, dx, dy) = fderiv ℝ M.cost q dq := by
  let fstQ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
  have h : HasFDerivAt M.toNonlinearProgram.obj ((fderiv ℝ M.cost q).comp fstQ) (q, x, y) :=
    hCost.hasFDerivAt.comp (q, x, y) fstQ.hasFDerivAt
  rw [h.fderiv]; rfl

private lemma fderiv_market_eqCon_inl {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) (k : Fin N)
    (dq dx : EuclideanSpace ℝ (Fin N)) (dy : EuclideanSpace ℝ (Fin N_y)) :
    fderiv ℝ (M.toNonlinearProgram.eqCon (Sum.inl k)) (q, x, y) (dq, dx, dy) =
      dx k - dq k := by
  let fstQ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
  let sndXY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
  let fstX := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N_y))
  let L : StrongDual ℝ
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fstX.comp sndXY)) -
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)
  have h : HasFDerivAt (M.toNonlinearProgram.eqCon (Sum.inl k)) L (q, x, y) := by
    simpa [toNonlinearProgram, L, fstQ, sndXY, fstX, sub_add_eq_add_sub] using
      L.hasFDerivAt.add_const (M.demand k)
  rw [h.fderiv]; rfl

private lemma fderiv_market_eqCon_inr {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)} (j : Fin N_h)
    (hEq : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.eqCon p.1 p.2 j)
      (x, y))
    (dq dx : EuclideanSpace ℝ (Fin N)) (dy : EuclideanSpace ℝ (Fin N_y)) :
    fderiv ℝ (M.toNonlinearProgram.eqCon (Sum.inr j)) (q, x, y) (dq, dx, dy) =
      fderiv ℝ (fun x' ↦ M.eqCon x' y j) x dx + fderiv ℝ (fun y' ↦ M.eqCon x y' j) y dy := by
  let sndXY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
  have h := hEq.hasFDerivAt.comp (q, x, y) sndXY.hasFDerivAt
  have heq : M.toNonlinearProgram.eqCon (Sum.inr j) =
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.eqCon p.1 p.2 j) ∘
        sndXY := rfl
  rw [heq, h.fderiv, ContinuousLinearMap.comp_apply]
  exact fderiv_prod_apply hEq dx dy

private lemma fderiv_market_ineqCon_inl {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) (k : Fin N)
    (dq dx : EuclideanSpace ℝ (Fin N)) (dy : EuclideanSpace ℝ (Fin N_y)) :
    fderiv ℝ (M.toNonlinearProgram.ineqCon (Sum.inl k)) (q, x, y) (dq, dx, dy) = dq k := by
  let fstQ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
  let L : StrongDual ℝ
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ
  have h : HasFDerivAt (M.toNonlinearProgram.ineqCon (Sum.inl k)) L (q, x, y) := by
    simpa [toNonlinearProgram, L, fstQ] using L.hasFDerivAt.sub_const (M.qMin k)
  rw [h.fderiv]; rfl

private lemma fderiv_market_ineqCon_inr_inl {N N_y N_h N_g : ℕ}
    (M : TransportMarket N N_y N_h N_g)
    (q x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) (k : Fin N)
    (dq dx : EuclideanSpace ℝ (Fin N)) (dy : EuclideanSpace ℝ (Fin N_y)) :
    fderiv ℝ (M.toNonlinearProgram.ineqCon (Sum.inr (Sum.inl k))) (q, x, y) (dq, dx, dy) =
      -dq k := by
  let fstQ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
  let L : StrongDual ℝ
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) :=
    -((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)
  have h : HasFDerivAt (M.toNonlinearProgram.ineqCon (Sum.inr (Sum.inl k))) L (q, x, y) := by
    simpa [toNonlinearProgram, L, fstQ, sub_eq_add_neg] using L.hasFDerivAt.const_add (M.qMax k)
  rw [h.fderiv]; rfl

private lemma fderiv_market_ineqCon_inr_inr {N N_y N_h N_g : ℕ}
    (M : TransportMarket N N_y N_h N_g)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)} (i : Fin N_g)
    (hIneq : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.ineqCon p.1 p.2 i)
      (x, y))
    (dq dx : EuclideanSpace ℝ (Fin N)) (dy : EuclideanSpace ℝ (Fin N_y)) :
    fderiv ℝ (M.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr i))) (q, x, y) (dq, dx, dy) =
      -(fderiv ℝ (fun x' ↦ M.ineqCon x' y i) x dx +
        fderiv ℝ (fun y' ↦ M.ineqCon x y' i) y dy) := by
  let sndXY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
  have h : HasFDerivAt (M.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr i)))
      (-((fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.ineqCon p.1 p.2 i)
        (x, y)).comp sndXY)) (q, x, y) :=
    (hIneq.hasFDerivAt.comp (q, x, y) sndXY.hasFDerivAt).neg
  rw [h.fderiv, neg_apply, ContinuousLinearMap.comp_apply]
  exact congr_arg Neg.neg (fderiv_prod_apply hIneq dx dy)

/-- Equivalence between `M.IsKKTPoint` and `M.toNonlinearProgram.IsKKTPoint` under
differentiability of the objective and constraints. -/
theorem isKKTPoint_iff_nonlinearProgram {N N_y N_h N_g : ℕ}
    (M : TransportMarket N N_y N_h N_g)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)}
    (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin N_g → ℝ) (νEq : Fin N_h → ℝ)
    (hCost : DifferentiableAt ℝ M.cost q)
    (hEq : ∀ j, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.eqCon p.1 p.2 j)
      (x, y))
    (hIneq : ∀ i, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.ineqCon p.1 p.2 i)
      (x, y)) :
    M.IsKKTPoint q x y μLow μHigh lam νIneq νEq ↔
      M.toNonlinearProgram.IsKKTPoint (q, x, y)
        (Sum.elim (-lam) (-νEq)) (Sum.elim μLow (Sum.elim μHigh νIneq)) := by
  let P := M.toNonlinearProgram
  let μP : Fin N ⊕ Fin N_h → ℝ := Sum.elim (-lam) (-νEq)
  let νP : Fin N ⊕ Fin N ⊕ Fin N_g → ℝ := Sum.elim μLow (Sum.elim μHigh νIneq)
  have hdual : (∀ j, 0 ≤ νP j) ↔
      (∀ k, 0 ≤ μLow k) ∧ (∀ k, 0 ≤ μHigh k) ∧ (∀ i, 0 ≤ νIneq i) := by
    simp [νP]
  have hcomp : (∀ j, νP j * P.ineqCon j (q, x, y) = 0) ↔
      (∀ k, μLow k * (M.qMin k - q k) = 0) ∧
      (∀ k, μHigh k * (q k - M.qMax k) = 0) ∧
      (∀ i, νIneq i * M.ineqCon x y i = 0) := by
    simp only [νP, P, toNonlinearProgram, Sum.forall, Sum.elim_inl, Sum.elim_inr]
    refine and_congr (forall_congr' fun k ↦ ?_)
      (and_congr (forall_congr' fun k ↦ ?_) (forall_congr' fun i ↦ ?_)) <;>
    · constructor <;> intro h <;> linarith
  let Lq : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
    fderiv ℝ M.cost q - (∑ k, μLow k • EuclideanSpace.proj (𝕜 := ℝ) k) +
      (∑ k, μHigh k • EuclideanSpace.proj (𝕜 := ℝ) k) -
      (∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k)
  let Lx : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
    (∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) +
      (∑ i, νIneq i • fderiv ℝ (fun x' ↦ M.ineqCon x' y i) x) +
      (∑ j, νEq j • fderiv ℝ (fun x' ↦ M.eqCon x' y j) x)
  let Ly : StrongDual ℝ (EuclideanSpace ℝ (Fin N_y)) :=
    (∑ i, νIneq i • fderiv ℝ (fun y' ↦ M.ineqCon x y' i) y) +
      (∑ j, νEq j • fderiv ℝ (fun y' ↦ M.eqCon x y' j) y)
  let LP : StrongDual ℝ
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) :=
    fderiv ℝ P.obj (q, x, y) - (∑ i, μP i • fderiv ℝ (P.eqCon i) (q, x, y)) -
      (∑ j, νP j • fderiv ℝ (P.ineqCon j) (q, x, y))
  have hLP_eval : ∀ dq dx dy, LP (dq, dx, dy) = Lq dq + Lx dx + Ly dy := by
    intro dq dx dy
    simp only [LP, Lq, Lx, Ly, sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul]
    rw [fderiv_market_obj M hCost, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [μP, νP, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    have heq1 : ∑ k : Fin N, -lam k * fderiv ℝ (P.eqCon (Sum.inl k)) (q, x, y) (dq, dx, dy) =
        (∑ k : Fin N, lam k * dq k) - (∑ k : Fin N, lam k * dx k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [fderiv_market_eqCon_inl]; ring
    have heq2 : ∑ j : Fin N_h, -νEq j * fderiv ℝ (P.eqCon (Sum.inr j)) (q, x, y) (dq, dx, dy) =
        -(∑ j : Fin N_h, νEq j * fderiv ℝ (fun x' ↦ M.eqCon x' y j) x dx) -
          (∑ j : Fin N_h, νEq j * fderiv ℝ (fun y' ↦ M.eqCon x y' j) y dy) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [fderiv_market_eqCon_inr M j (hEq j)]; ring
    have hineq1 : ∑ k : Fin N, μLow k * fderiv ℝ (P.ineqCon (Sum.inl k)) (q, x, y) (dq, dx, dy) =
        ∑ k : Fin N, μLow k * dq k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [fderiv_market_ineqCon_inl]
    have hineq2 : ∑ k : Fin N,
        μHigh k * fderiv ℝ (P.ineqCon (Sum.inr (Sum.inl k))) (q, x, y) (dq, dx, dy) =
        -(∑ k : Fin N, μHigh k * dq k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [fderiv_market_ineqCon_inr_inl]; ring
    have hineq3 : ∑ i : Fin N_g,
        νIneq i * fderiv ℝ (P.ineqCon (Sum.inr (Sum.inr i))) (q, x, y) (dq, dx, dy) =
        -(∑ i : Fin N_g, νIneq i * fderiv ℝ (fun x' ↦ M.ineqCon x' y i) x dx) -
          (∑ i : Fin N_g, νIneq i * fderiv ℝ (fun y' ↦ M.ineqCon x y' i) y dy) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [fderiv_market_ineqCon_inr_inr M i (hIneq i)]; ring
    rw [heq1, heq2, hineq1, hineq2, hineq3]
    have hproj : ∀ (v : EuclideanSpace ℝ (Fin N)) (k : Fin N),
        (EuclideanSpace.proj (𝕜 := ℝ) k) v = v k := fun _ _ ↦ rfl
    simp_rw [hproj]
    ring
  have hstat : (Lq = 0 ∧ Lx = 0 ∧ Ly = 0) ↔ LP = 0 := by
    constructor
    · rintro ⟨hq, hx, hy⟩
      refine ContinuousLinearMap.ext fun ⟨dq, dx, dy⟩ ↦ ?_
      simp [hLP_eval, hq, hx, hy]
    · intro hP
      refine ⟨?_, ?_, ?_⟩
      · refine ContinuousLinearMap.ext fun dq ↦ ?_
        have h := congr_arg (fun φ ↦ φ (dq, 0, 0)) hP
        simpa [hLP_eval] using h
      · refine ContinuousLinearMap.ext fun dx ↦ ?_
        have h := congr_arg (fun φ ↦ φ (0, dx, 0)) hP
        simpa [hLP_eval] using h
      · refine ContinuousLinearMap.ext fun dy ↦ ?_
        have h := congr_arg (fun φ ↦ φ (0, 0, dy)) hP
        simpa [hLP_eval] using h
  rw [isKKTPoint_iff, Optimization.NonlinearProgram.isKKTPoint_iff,
    isPrimalFeasible_iff_nonlinearProgram]
  change M.toNonlinearProgram.IsFeasible (q, x, y) ∧
      (∀ k, 0 ≤ μLow k) ∧ (∀ k, 0 ≤ μHigh k) ∧ (∀ i, 0 ≤ νIneq i) ∧
      (∀ k, μLow k * (M.qMin k - q k) = 0) ∧
      (∀ k, μHigh k * (q k - M.qMax k) = 0) ∧
      (∀ i, νIneq i * M.ineqCon x y i = 0) ∧
      (Lq = 0 ∧ Lx = 0 ∧ Ly = 0) ↔
    P.IsFeasible (q, x, y) ∧ (∀ j, 0 ≤ νP j) ∧
      (∀ j, νP j * P.ineqCon j (q, x, y) = 0) ∧ LP = 0
  tauto

/-- Karush–Kuhn–Tucker necessity for `TransportMarket` at a local optimum under MFCQ. -/
theorem exists_isKKTPoint_of_isLocalOptimal_hasMFCQ {N N_y N_h N_g : ℕ}
    (M : TransportMarket N N_y N_h N_g)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)}
    (hopt : M.IsLocalOptimal q x y)
    (hCost : DifferentiableAt ℝ M.cost q)
    (hEq : ∀ j, HasStrictFDerivAt
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.eqCon p.1 p.2 j)
      (fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.eqCon p.1 p.2 j)
        (x, y))
      (x, y))
    (hIneq : ∀ i, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.ineqCon p.1 p.2 i)
      (x, y))
    (hmfcq : M.toNonlinearProgram.HasMFCQ (q, x, y)) :
    ∃ (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin N_g → ℝ) (νEq : Fin N_h → ℝ),
      M.IsKKTPoint q x y μLow μHigh lam νIneq νEq := by
  let fstQ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
  let sndXY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y))
  let fstX := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N_y))
  have hxP : M.toNonlinearProgram.IsFeasible (q, x, y) :=
    (M.isPrimalFeasible_iff_nonlinearProgram q x y).1 hopt.1
  have heq_obj : M.toNonlinearProgram.obj = M.cost ∘ fstQ := rfl
  have hObjP : DifferentiableAt ℝ M.toNonlinearProgram.obj (q, x, y) := by
    rw [heq_obj]; exact hCost.comp (q, x, y) fstQ.differentiableAt
  have hEqP : ∀ i : Fin N ⊕ Fin N_h,
      HasStrictFDerivAt (M.toNonlinearProgram.eqCon i)
        (fderiv ℝ (M.toNonlinearProgram.eqCon i) (q, x, y)) (q, x, y) := by
    rintro (k | j)
    · let L : StrongDual ℝ
          (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fstX.comp sndXY)) -
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)
      have hL : HasStrictFDerivAt (M.toNonlinearProgram.eqCon (Sum.inl k)) L (q, x, y) := by
        simpa [toNonlinearProgram, L, fstQ, sndXY, fstX, sub_add_eq_add_sub] using
          L.hasStrictFDerivAt.add_const (M.demand k)
      rwa [hL.hasFDerivAt.fderiv]
    · have heq_j : M.toNonlinearProgram.eqCon (Sum.inr j) =
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦
            M.eqCon p.1 p.2 j) ∘ sndXY := rfl
      have hj : HasStrictFDerivAt (M.toNonlinearProgram.eqCon (Sum.inr j))
          ((fderiv ℝ
            (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦
              M.eqCon p.1 p.2 j)
            (x, y)).comp sndXY) (q, x, y) := by
        rw [heq_j]; exact (hEq j).comp (q, x, y) sndXY.hasStrictFDerivAt
      rwa [hj.hasFDerivAt.fderiv]
  have hIneqP : ∀ j : Fin N ⊕ Fin N ⊕ Fin N_g,
      DifferentiableAt ℝ (M.toNonlinearProgram.ineqCon j) (q, x, y) := by
    rintro (k | (k | i))
    · have heq_k : M.toNonlinearProgram.ineqCon (Sum.inl k) =
          fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) k ∘ fstQ) p - M.qMin k := rfl
      rw [heq_k]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp (q, x, y)
        fstQ.differentiableAt).sub_const (M.qMin k)
    · have heq_k : M.toNonlinearProgram.ineqCon (Sum.inr (Sum.inl k)) =
          fun p ↦ M.qMax k - (EuclideanSpace.proj (𝕜 := ℝ) k ∘ fstQ) p := rfl
      rw [heq_k]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp (q, x, y)
        fstQ.differentiableAt).const_sub (M.qMax k))
    · have heq_i : M.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr i)) =
          fun p ↦ -((fun p' : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦
            M.ineqCon p'.1 p'.2 i) ∘ sndXY) p := rfl
      rw [heq_i]
      exact ((hIneq i).comp (q, x, y) sndXY.differentiableAt).neg
  obtain ⟨μP, νP, hkktP⟩ :=
    M.toNonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ
      hxP hopt.2 hObjP hEqP hIneqP hmfcq
  let μLow : Fin N → ℝ := fun k ↦ νP (Sum.inl k)
  let μHigh : Fin N → ℝ := fun k ↦ νP (Sum.inr (Sum.inl k))
  let lam : Fin N → ℝ := fun k ↦ -μP (Sum.inl k)
  let νIneq : Fin N_g → ℝ := fun i ↦ νP (Sum.inr (Sum.inr i))
  let νEq : Fin N_h → ℝ := fun j ↦ -μP (Sum.inr j)
  have hμ_eq : Sum.elim (-lam) (-νEq) = μP := by
    ext (k | j) <;> simp [lam, νEq]
  have hν_eq : Sum.elim μLow (Sum.elim μHigh νIneq) = νP := by
    ext (k | (k | i)) <;> rfl
  refine ⟨μLow, μHigh, lam, νIneq, νEq,
    (M.isKKTPoint_iff_nonlinearProgram μLow μHigh lam νIneq νEq
      hCost (fun j ↦ (hEq j).differentiableAt) hIneq).2 ?_⟩
  rwa [hμ_eq, hν_eq]

end TransportMarket

end MarketOptimization

/-! ### 3. Net Revenue and Revenue Adequacy -/

section RevenueAdequacy

/-- Net revenue `R = ⟪lam, d - q⟫_ℝ` collected by the system operator under locational prices
`lam`. -/
noncomputable def netRevenue {N : ℕ} (lam d q : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪lam, d - q⟫_ℝ

/-- Definitional unfolding of `netRevenue`. -/
theorem netRevenue_def {N : ℕ} (lam d q : EuclideanSpace ℝ (Fin N)) :
    netRevenue lam d q = ⟪lam, d - q⟫_ℝ := rfl

/-- Under the conservation law `x = q - d`, net revenue equals `-⟪lam, x⟫_ℝ`. -/
theorem netRevenue_eq_neg_inner {N : ℕ} {lam d q x : EuclideanSpace ℝ (Fin N)}
    (hx : x = q - d) : netRevenue lam d q = -⟪lam, x⟫_ℝ := by
  rw [netRevenue_def, hx, ← neg_sub d q, inner_neg_right, neg_neg]

/-- Revenue adequacy predicate `0 ≤ netRevenue lam d q`. -/
def IsRevenueAdequate {N : ℕ} (lam d q : EuclideanSpace ℝ (Fin N)) : Prop :=
  0 ≤ netRevenue lam d q

/-- Definitional unfolding of `IsRevenueAdequate`. -/
theorem isRevenueAdequate_def {N : ℕ} (lam d q : EuclideanSpace ℝ (Fin N)) :
    IsRevenueAdequate lam d q = (0 ≤ netRevenue lam d q) := rfl

@[simp, grind =]
theorem isRevenueAdequate_iff {N : ℕ} (lam d q : EuclideanSpace ℝ (Fin N)) :
    IsRevenueAdequate lam d q ↔ 0 ≤ netRevenue lam d q := Iff.rfl

end RevenueAdequacy

/-! ### 4. Constraint Qualification and Star-Shapedness Conditions -/

section Conditions

/-- Strict system Mangasarian–Fromovitz constraint qualification: linear independence of equality
constraint derivatives at `(x, y)` together with a direction `δ` annihilating all equality
derivatives and strictly negative on all inequality constraint derivatives. -/
def SatisfiesStrictSystemMFCQ {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) : Prop :=
  LinearIndependent ℝ
    (fun j : Fin N_h ↦
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
        (x, y)) ∧
  ∃ δ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y),
    (∀ i : Fin N_g,
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
        (x, y) δ < 0) ∧
    (∀ j : Fin N_h,
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
        (x, y) δ = 0)

/-- Active-set system Mangasarian–Fromovitz constraint qualification: linear independence of
equality constraint derivatives at `(x, y)` together with a direction `δ` annihilating equality
derivatives and strictly negative on active inequality constraints `G x y i = 0`. -/
def SatisfiesSystemMFCQ {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) : Prop :=
  LinearIndependent ℝ
    (fun j : Fin N_h ↦
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
        (x, y)) ∧
  ∃ δ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y),
    (∀ i : Fin N_g, G x y i = 0 →
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
        (x, y) δ < 0) ∧
    (∀ j : Fin N_h,
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
        (x, y) δ = 0)

/-- Strict system MFCQ implies active-set system MFCQ. -/
theorem SatisfiesStrictSystemMFCQ.satisfiesSystemMFCQ {N N_y N_h N_g : ℕ}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)}
    (h : SatisfiesStrictSystemMFCQ H G x y) : SatisfiesSystemMFCQ H G x y :=
  ⟨h.1, h.2.imp fun _ hδ ↦ ⟨fun i _ ↦ hδ.1 i, hδ.2⟩⟩

/-- Local star-shapedness of `projectedFeasibleSet H G` at `(x, y) ∈ systemFeasibleSet H G`. -/
def IsLocallyStarShaped {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) : Prop :=
  (x, y) ∈ systemFeasibleSet H G ∧
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ s : ℝ, 1 - ε ≤ s → s ≤ 1 → s • x ∈ projectedFeasibleSet H G

/-- Global star-shapedness of `projectedFeasibleSet H G` with respect to the origin `0`. -/
def IsGloballyStarShaped {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ) : Prop :=
  StarConvex ℝ (0 : EuclideanSpace ℝ (Fin N)) (projectedFeasibleSet H G)

/-- Definitional unfolding of `IsGloballyStarShaped`. -/
theorem isGloballyStarShaped_def {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ) :
    IsGloballyStarShaped H G =
      StarConvex ℝ (0 : EuclideanSpace ℝ (Fin N)) (projectedFeasibleSet H G) := rfl

/-- Equivalent ray-scaling characterization of `IsGloballyStarShaped`. -/
theorem isGloballyStarShaped_iff {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ) :
    IsGloballyStarShaped H G ↔
      ∀ x ∈ projectedFeasibleSet H G, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        s • x ∈ projectedFeasibleSet H G := by
  simp only [IsGloballyStarShaped, starConvex_zero_iff]

/-- Global star-shapedness of `projectedFeasibleSet` implies local star-shapedness at every
system-feasible point `(x, y)`. -/
theorem IsGloballyStarShaped.isLocallyStarShaped {N N_y N_h N_g : ℕ}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ}
    (hgss : IsGloballyStarShaped H G)
    {x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)}
    (hfeas : (x, y) ∈ systemFeasibleSet H G) : IsLocallyStarShaped H G x y := by
  refine ⟨hfeas, 1 / 2, by norm_num, by norm_num, fun s hs0 hs1 ↦ ?_⟩
  exact (isGloballyStarShaped_iff H G).1 hgss x
    ((mem_projectedFeasibleSet_iff H G).2 ⟨y, hfeas⟩) s (by linarith) hs1

end Conditions

/-! ### 5. Repaired Revenue Adequacy Theorem and Counterexample -/

section RevenueAdequacyTheorem

/-- Existence of a linearized feasible shrinkage direction `(-x, δ_y)` for `systemFeasibleSet` at
`(x, y)`. -/
def HasShrinkageFeasibleDirection {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) : Prop :=
  ∃ δ_y : EuclideanSpace ℝ (Fin N_y),
    (∀ j : Fin N_h,
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
        (x, y) (-x, δ_y) = 0) ∧
    (∀ i : Fin N_g, G x y i = 0 →
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
        (x, y) (-x, δ_y) ≤ 0)

/-- Lifted local star-shapedness at `(x, y) ∈ systemFeasibleSet H G`: existence of a feasible
lift `(s • x, γ s) ∈ systemFeasibleSet H G` on `[1 - ε, 1]` with `γ 1 = y` that is left
differentiable at `1`. -/
def IsLiftedLocallyStarShaped {N N_y N_h N_g : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N_y)) : Prop :=
  (x, y) ∈ systemFeasibleSet H G ∧
  ∃ (ε : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin N_y)),
    0 < ε ∧ ε < 1 ∧ γ 1 = y ∧
    (∀ s : ℝ, 1 - ε ≤ s → s ≤ 1 → (s • x, γ s) ∈ systemFeasibleSet H G) ∧
    DifferentiableWithinAt ℝ γ (Set.Iic 1) 1

/-- Differentiable lifted local star-shapedness implies existence of a shrinkage feasible
direction `(-x, δ_y)` in the linearized feasible cone of `systemFeasibleSet`. -/
theorem IsLiftedLocallyStarShaped.hasShrinkageFeasibleDirection {N N_y N_h N_g : ℕ}
    {H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_h → ℝ}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N_y) → Fin N_g → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)}
    (hlss : IsLiftedLocallyStarShaped H G x y)
    (hH : ∀ j : Fin N_h, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j) (x, y))
    (hG : ∀ i : Fin N_g, G x y i = 0 → DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i) (x, y)) :
    HasShrinkageFeasibleDirection H G x y := by
  rcases hlss with ⟨_, ε, γ, hε0, _, hγ1, hfeas, hγdiff⟩
  let v_y : EuclideanSpace ℝ (Fin N_y) := derivWithin γ (Set.Iic 1) 1
  refine ⟨-v_y, ?_, ?_⟩
  · intro j
    let φ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) := fun s ↦ (s • x, γ s)
    have hφ1 : φ 1 = (x, y) := by simp [φ, hγ1]
    have hx_deriv : HasDerivWithinAt (fun s : ℝ ↦ s • x) x (Set.Iic 1) 1 :=
      (ContinuousLinearMap.smulRight (1 : StrongDual ℝ ℝ) x).hasFDerivWithinAt
    have hφ_deriv : HasDerivWithinAt φ (x, v_y) (Set.Iic 1) 1 :=
      hx_deriv.prodMk hγdiff.hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun s ↦ H (s • x) (γ s) j)
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
          (x, y) (x, v_y))
        (Set.Iic 1) 1 := by
      have hHd : HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
          (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
            (x, y))
          (φ 1) := by
        rw [hφ1]; exact (hH j).hasFDerivAt
      have hcomp_fderiv := hHd.hasFDerivWithinAt.comp 1 hφ_deriv (Set.mapsTo_univ φ (Set.Iic 1))
      have hderiv_eq :
          fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
              (x, y) ∘SL ContinuousLinearMap.toSpanSingleton ℝ (x, v_y) =
            ContinuousLinearMap.toSpanSingleton ℝ
              (fderiv ℝ
                (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
                (x, y) (x, v_y)) := by
        ext; simp
      rw [hderiv_eq] at hcomp_fderiv
      exact hcomp_fderiv
    have hev0 : (fun s ↦ H (s • x) (γ s) j) =ᶠ[𝓝[≤] (1 : ℝ)] (fun _ ↦ (0 : ℝ)) := by
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Ioo_mem_nhds (by linarith : 1 - ε < 1) (by linarith : (1 : ℝ) < 1 + ε)]
        with s hs hs1
      exact (hfeas s hs.1.le hs1).1 j
    have h1eq : H ((1 : ℝ) • x) (γ 1) j = 0 := (hfeas 1 (by linarith) le_rfl).1 j
    have hderiv0 : derivWithin (fun s ↦ H (s • x) (γ s) j) (Set.Iic 1) 1 = 0 :=
      (hev0.derivWithin_eq h1eq).trans (by simp)
    have hpos : fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ H p.1 p.2 j)
        (x, y) (x, v_y) = 0 := by
      rw [← hcomp.derivWithin (uniqueDiffWithinAt_Iic 1), hderiv0]
    have hneg : (-x, -v_y) = -((x, v_y) :
        EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) := rfl
    rw [hneg, map_neg, hpos, neg_zero]
  · intro i hi
    let φ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) := fun s ↦ (s • x, γ s)
    have hφ1 : φ 1 = (x, y) := by simp [φ, hγ1]
    have hx_deriv : HasDerivWithinAt (fun s : ℝ ↦ s • x) x (Set.Iic 1) 1 :=
      (ContinuousLinearMap.smulRight (1 : StrongDual ℝ ℝ) x).hasFDerivWithinAt
    have hφ_deriv : HasDerivWithinAt φ (x, v_y) (Set.Iic 1) 1 :=
      hx_deriv.prodMk hγdiff.hasDerivWithinAt
    let ψ : ℝ → ℝ := fun s ↦ G (s • x) (γ s) i
    have hcomp : HasDerivWithinAt ψ
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
          (x, y) (x, v_y))
        (Set.Iic 1) 1 := by
      have hGd : HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
          (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
            (x, y))
          (φ 1) := by
        rw [hφ1]; exact (hG i hi).hasFDerivAt
      have hcomp_fderiv := hGd.hasFDerivWithinAt.comp 1 hφ_deriv (Set.mapsTo_univ φ (Set.Iic 1))
      have hderiv_eq :
          fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
              (x, y) ∘SL ContinuousLinearMap.toSpanSingleton ℝ (x, v_y) =
            ContinuousLinearMap.toSpanSingleton ℝ
              (fderiv ℝ
                (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
                (x, y) (x, v_y)) := by
        ext; simp
      rw [hderiv_eq] at hcomp_fderiv
      exact hcomp_fderiv
    have hslope_tend : Tendsto (fun s : ℝ ↦ (ψ s - ψ 1) / (s - 1))
        (𝓝[<] (1 : ℝ))
        (𝓝 (fderiv ℝ
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
          (x, y) (x, v_y))) := by
      have hsub : Iio (1 : ℝ) ⊆ Set.Iic 1 \ {(1 : ℝ)} := fun s hs ↦ ⟨hs.le, hs.ne⟩
      have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 hcomp).mono_left (nhdsWithin_mono 1 hsub)
      exact h1.congr' (Eventually.of_forall fun s ↦ by simp [slope_def_field, ψ])
    have hslope_nonneg : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ (ψ s - ψ 1) / (s - 1) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioo_mem_nhds (by linarith : 1 - ε < 1) (by linarith : (1 : ℝ) < 1 + ε)]
        with s hs (hs1 : s < 1)
      have hψs : ψ s ≤ 0 := (hfeas s hs.1.le hs1.le).2 i
      have hψ1 : ψ 1 = 0 := by simpa [ψ, hγ1] using hi
      have hnum : ψ s - ψ 1 ≤ 0 := by linarith
      have hden : s - 1 < 0 := sub_neg.2 hs1
      exact div_nonneg_of_nonpos hnum hden.le
    have hpos : 0 ≤ fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ G p.1 p.2 i)
        (x, y) (x, v_y) := ge_of_tendsto hslope_tend hslope_nonneg
    have hneg : (-x, -v_y) = -((x, v_y) :
        EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y)) := rfl
    rw [hneg, map_neg]
    linarith

/-- Revenue adequacy at any KKT point admitting a shrinkage feasible direction `(-x, δ_y)`. -/
theorem revenueAdequate_of_isKKTPoint_hasShrinkageFeasibleDirection {N N_y N_h N_g : ℕ}
    (M : TransportMarket N N_y N_h N_g)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)}
    {μLow μHigh lam : Fin N → ℝ} {νIneq : Fin N_g → ℝ} {νEq : Fin N_h → ℝ}
    (hkkt : M.IsKKTPoint q x y μLow μHigh lam νIneq νEq)
    (hEqDiff : ∀ j : Fin N_h, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.eqCon p.1 p.2 j)
      (x, y))
    (hIneqDiff : ∀ i : Fin N_g, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.ineqCon p.1 p.2 i)
      (x, y))
    (hdir : HasShrinkageFeasibleDirection M.eqCon M.ineqCon x y) :
    IsRevenueAdequate (WithLp.toLp 2 lam) M.demand q := by
  rcases hkkt with ⟨⟨⟨hx, _⟩, _⟩, _, _, hνnn, _, _, hcompG, _, hstat_x, hstat_y⟩
  rcases hdir with ⟨δ_y, hHdir, hGdir⟩
  have hrev : netRevenue (WithLp.toLp 2 lam) M.demand q =
      -∑ i : Fin N_g, νIneq i *
        fderiv ℝ
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.ineqCon p.1 p.2 i)
          (x, y) (-x, δ_y) := by
    rw [netRevenue_eq_neg_inner hx]
    have hinner : ⟪WithLp.toLp 2 lam, x⟫_ℝ = ∑ k : Fin N, lam k * x k := by
      simp [PiLp.inner_apply, mul_comm]
    have hpx := congr_arg (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) ↦ φ x) hstat_x
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hpx
    have hproj : ∀ k : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) k) x = x k := fun _ ↦ rfl
    simp_rw [hproj] at hpx
    have hpy := congr_arg (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin N_y)) ↦ φ δ_y) hstat_y
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hpy
    have hH_swap : ∀ j : Fin N_h,
        fderiv ℝ (fun x' ↦ M.eqCon x' y j) x x = fderiv ℝ (fun y' ↦ M.eqCon x y' j) y δ_y := by
      intro j
      have hj := hHdir j
      rw [TransportMarket.fderiv_prod_apply (hEqDiff j), map_neg] at hj
      linarith
    have hsumH : ∑ j : Fin N_h, νEq j * fderiv ℝ (fun x' ↦ M.eqCon x' y j) x x =
        ∑ j : Fin N_h, νEq j * fderiv ℝ (fun y' ↦ M.eqCon x y' j) y δ_y :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hH_swap j]
    have hsumG : ∑ i : Fin N_g, νIneq i *
        fderiv ℝ
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.ineqCon p.1 p.2 i)
          (x, y) (-x, δ_y) =
        ∑ i : Fin N_g, (-(νIneq i * fderiv ℝ (fun x' ↦ M.ineqCon x' y i) x x) +
          νIneq i * fderiv ℝ (fun y' ↦ M.ineqCon x y' i) y δ_y) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [TransportMarket.fderiv_prod_apply (hIneqDiff i), map_neg]; ring
    rw [hinner, hsumG, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linarith
  rw [isRevenueAdequate_iff, hrev, neg_nonneg]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  by_cases hi : M.ineqCon x y i = 0
  · exact mul_nonpos_of_nonneg_of_nonpos (hνnn i) (hGdir i hi)
  · rw [(mul_eq_zero.1 (hcompG i)).resolve_right hi, zero_mul]

/-- Revenue adequacy at any KKT point satisfying `IsLiftedLocallyStarShaped`. -/
theorem revenueAdequate_of_isKKTPoint_isLiftedLocallyStarShaped {N N_y N_h N_g : ℕ}
    (M : TransportMarket N N_y N_h N_g)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)}
    {μLow μHigh lam : Fin N → ℝ} {νIneq : Fin N_g → ℝ} {νEq : Fin N_h → ℝ}
    (hkkt : M.IsKKTPoint q x y μLow μHigh lam νIneq νEq)
    (hEqDiff : ∀ j : Fin N_h, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.eqCon p.1 p.2 j)
      (x, y))
    (hIneqDiff : ∀ i : Fin N_g, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.ineqCon p.1 p.2 i)
      (x, y))
    (hlss : IsLiftedLocallyStarShaped M.eqCon M.ineqCon x y) :
    IsRevenueAdequate (WithLp.toLp 2 lam) M.demand q :=
  revenueAdequate_of_isKKTPoint_hasShrinkageFeasibleDirection M hkkt hEqDiff hIneqDiff
    (hlss.hasShrinkageFeasibleDirection hEqDiff fun i _ ↦ hIneqDiff i)

/-- **Repaired Revenue Adequacy Theorem**: at any local optimum `(q, x, y)` of `M` satisfying
MFCQ (`M.toNonlinearProgram.HasMFCQ (q, x, y)`), smoothness, and lifted local star-shapedness
(`IsLiftedLocallyStarShaped`), there exist KKT multipliers whose locational prices `lam` are
revenue adequate. -/
theorem revenueAdequate_of_isLocalOptimal_hasMFCQ_isLiftedLocallyStarShaped
    {N N_y N_h N_g : ℕ} (M : TransportMarket N N_y N_h N_g)
    {q x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin N_y)}
    (hopt : M.IsLocalOptimal q x y)
    (hCost : DifferentiableAt ℝ M.cost q)
    (hEq : ∀ j : Fin N_h, HasStrictFDerivAt
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.eqCon p.1 p.2 j)
      (fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.eqCon p.1 p.2 j)
        (x, y))
      (x, y))
    (hIneq : ∀ i : Fin N_g, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N_y) ↦ M.ineqCon p.1 p.2 i)
      (x, y))
    (hmfcq : M.toNonlinearProgram.HasMFCQ (q, x, y))
    (hlss : IsLiftedLocallyStarShaped M.eqCon M.ineqCon x y) :
    ∃ (μLow μHigh lam : Fin N → ℝ) (νIneq : Fin N_g → ℝ) (νEq : Fin N_h → ℝ),
      M.IsKKTPoint q x y μLow μHigh lam νIneq νEq ∧
      IsRevenueAdequate (WithLp.toLp 2 lam) M.demand q := by
  obtain ⟨μLow, μHigh, lam, νIneq, νEq, hkkt⟩ :=
    M.exists_isKKTPoint_of_isLocalOptimal_hasMFCQ hopt hCost hEq hIneq hmfcq
  exact ⟨μLow, μHigh, lam, νIneq, νEq, hkkt,
    revenueAdequate_of_isKKTPoint_isLiftedLocallyStarShaped M hkkt
      (fun j ↦ (hEq j).differentiableAt) hIneq hlss⟩

private noncomputable abbrev vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

private lemma vec1_apply (a : ℝ) (k : Fin 1) : vec1 a k = a := rfl

private noncomputable def counterexampleMarket : TransportMarket 1 1 1 1 where
  cost q := q 0
  demand := 0
  qMin := vec1 (-10)
  qMax := vec1 10
  eqCon x y _ := (y 0) ^ 2 - x 0 + 1 + (y 0) ^ 3
  ineqCon _ y _ := y 0 - 1

/-- Counterexample showing that projected global (and hence local) star-shapedness of
`projectedFeasibleSet` together with MFCQ and KKT optimality does not suffice for revenue
adequacy without a differentiable lift of the shrinkage ray. -/
theorem theorem1_counterexample :
    ∃ (M : TransportMarket 1 1 1 1)
      (q x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1))
      (μLow μHigh lam : Fin 1 → ℝ) (νIneq : Fin 1 → ℝ) (νEq : Fin 1 → ℝ),
      M.IsLocalOptimal q x y ∧
      M.IsKKTPoint q x y μLow μHigh lam νIneq νEq ∧
      SatisfiesStrictSystemMFCQ M.eqCon M.ineqCon x y ∧
      M.toNonlinearProgram.HasMFCQ (q, x, y) ∧
      IsGloballyStarShaped M.eqCon M.ineqCon ∧
      IsLocallyStarShaped M.eqCon M.ineqCon x y ∧
      netRevenue (WithLp.toLp 2 lam) M.demand q = -1 ∧
      ¬ IsRevenueAdequate (WithLp.toLp 2 lam) M.demand q := by
  let M := counterexampleMarket
  let qStar : EuclideanSpace ℝ (Fin 1) := vec1 1
  let xStar : EuclideanSpace ℝ (Fin 1) := vec1 1
  let yStar : EuclideanSpace ℝ (Fin 1) := 0
  let μLow : Fin 1 → ℝ := fun _ ↦ 0
  let μHigh : Fin 1 → ℝ := fun _ ↦ 0
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  let νIneq : Fin 1 → ℝ := fun _ ↦ 0
  let νEq : Fin 1 → ℝ := fun _ ↦ 1
  have hfeas : M.IsPrimalFeasible qStar xStar yStar := by
    refine ⟨⟨?_, fun k ↦ ?_⟩, fun j ↦ ?_, fun i ↦ ?_⟩
    · ext k; fin_cases k; simp [M, counterexampleMarket, qStar, xStar]
    · fin_cases k; norm_num [M, counterexampleMarket, qStar]
    · fin_cases j; norm_num [M, counterexampleMarket, xStar, yStar]
    · fin_cases i; norm_num [M, counterexampleMarket, yStar]
  have hmin : IsLocalMinOn M.toNonlinearProgram.obj M.toNonlinearProgram.feasibleSet
      (qStar, xStar, yStar) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.eventually_of_mem
      (Metric.ball_mem_nhds (qStar, xStar, yStar) (by norm_num : (0 : ℝ) < 1 / 2))
      fun p hp hpFeas ↦ ?_
    rcases p with ⟨q, x, y⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hp
    have hy0 : |y 0| < 1 / 2 := by
      have h1 : ‖y - yStar‖ < 1 / 2 := by simpa [dist_eq_norm] using hp.2.2
      have h2 : |y 0 - yStar 0| ≤ ‖y - yStar‖ := PiLp.norm_apply_le (y - yStar) 0
      have hyStar0 : yStar 0 = 0 := rfl
      rw [hyStar0, sub_zero] at h2
      linarith
    have hy1 : 0 < 1 + y 0 := by linarith [(abs_lt.1 hy0).1]
    have hxq : x 0 = q 0 := by
      have h := hpFeas.1 (Sum.inl 0)
      change x 0 - q 0 + M.demand 0 = 0 at h
      have hd0 : M.demand 0 = 0 := rfl
      linarith
    have heq0 : (y 0) ^ 2 - x 0 + 1 + (y 0) ^ 3 = 0 := hpFeas.1 (Sum.inr 0)
    have hq_val : q 0 = 1 + (y 0) ^ 2 * (1 + y 0) := by linarith
    change qStar 0 ≤ q 0
    have hqStar0 : qStar 0 = 1 := rfl
    nlinarith [sq_nonneg (y 0)]
  have hopt : M.IsLocalOptimal qStar xStar yStar := ⟨hfeas, hmin⟩
  have hCost_deriv : fderiv ℝ M.cost qStar = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.fderiv
  have hEq_x_deriv : fderiv ℝ (fun x' ↦ M.eqCon x' yStar 0) xStar =
      -(EuclideanSpace.proj (𝕜 := ℝ) 0) := by
    have hraw := (((hasFDerivAt_const ((0 : ℝ) ^ 2) xStar).sub
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt).add_const 1).add_const ((0 : ℝ) ^ 3)
    have hderiv_eq : (0 - EuclideanSpace.proj (𝕜 := ℝ) 0 :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) = -(EuclideanSpace.proj (𝕜 := ℝ) 0) :=
      zero_sub _
    have h : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦ M.eqCon x' yStar 0)
        (-(EuclideanSpace.proj (𝕜 := ℝ) 0)) xStar := by
      rw [← hderiv_eq]
      exact hraw
    exact h.fderiv
  have hEq_y_deriv : fderiv ℝ (fun y' ↦ M.eqCon xStar y' 0) yStar = 0 := by
    have hp0 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ y' 0)
        (EuclideanSpace.proj (𝕜 := ℝ) 0) yStar :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    have hraw := (((hp0.pow 2).sub_const (xStar 0)).add_const 1).add (hp0.pow 3)
    have hy0 : yStar 0 = 0 := rfl
    have hderiv_eq :
        ((2 • yStar 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (3 • yStar 0 ^ (3 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 :
          StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) = 0 := by
      rw [hy0]; simp
    have h : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ M.eqCon xStar y' 0)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) yStar := by
      rw [← hderiv_eq]
      exact hraw
    exact h.fderiv
  have hIneq_x_deriv : fderiv ℝ (fun x' ↦ M.ineqCon x' yStar 0) xStar = 0 :=
    (hasFDerivAt_const (yStar 0 - 1) xStar).fderiv
  have hIneq_y_deriv : fderiv ℝ (fun y' ↦ M.ineqCon xStar y' 0) yStar =
      EuclideanSpace.proj (𝕜 := ℝ) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.sub_const 1).fderiv
  have hkkt : M.IsKKTPoint qStar xStar yStar μLow μHigh lam νIneq νEq := by
    refine ⟨hfeas, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun _ ↦ by simp [μLow], fun _ ↦ by simp [μHigh], fun _ ↦ by simp [νIneq], ?_, ?_, ?_⟩
    · simp [hCost_deriv, μLow, μHigh, lam]
    · simp [lam, νIneq, νEq, hEq_x_deriv]
    · simp [νIneq, νEq, hEq_y_deriv]
  let fst1 := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let snd1 := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let proj1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).comp fst1
  let proj2 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).comp snd1
  have hEq_joint_has : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ M.eqCon p.1 p.2 0)
      (-proj1) (xStar, yStar) := by
    have hp1 : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0)
        proj1 (xStar, yStar) := proj1.hasFDerivAt
    have hp2 : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0)
        proj2 (xStar, yStar) := proj2.hasFDerivAt
    have hraw := (((hp2.pow 2).sub hp1).add_const 1).add (hp2.pow 3)
    have hy0 : yStar 0 = 0 := rfl
    have hderiv_eq :
        ((2 • yStar 0 ^ (2 - 1)) • proj2 - proj1 +
          (3 • yStar 0 ^ (3 - 1)) • proj2 :
          StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) = -proj1 := by
      rw [hy0]; simp
    rw [← hderiv_eq]
    exact hraw
  have hEq_joint : fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ M.eqCon p.1 p.2 0)
      (xStar, yStar) = -proj1 := hEq_joint_has.fderiv
  have hIneq_joint : fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ M.ineqCon p.1 p.2 0)
      (xStar, yStar) = proj2 :=
    (proj2.hasFDerivAt.sub_const 1).fderiv
  have hsysMFCQ : SatisfiesStrictSystemMFCQ M.eqCon M.ineqCon xStar yStar := by
    refine ⟨Fintype.linearIndependent_iff.2 fun c hc j ↦ ?_, (0, vec1 (-1)), ?_, ?_⟩
    · obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
      have h0 := congr_arg (fun φ ↦ φ (vec1 1, 0)) hc
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        smul_apply, smul_eq_mul, hEq_joint, neg_apply, zero_apply] at h0
      have hproj1 : proj1 (vec1 1, 0) = 1 := rfl
      rw [hproj1] at h0
      linarith
    · intro i
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
      rw [hIneq_joint]
      change (-1 : ℝ) < 0
      norm_num
    · intro j
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
      rw [hEq_joint]
      change -(0 : ℝ) = 0
      norm_num
  have hmfcqP : M.toNonlinearProgram.HasMFCQ (qStar, xStar, yStar) := by
    refine ⟨Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_, (0, 0, 0), ?_, ?_⟩
    · have h0 := congr_arg (fun φ ↦ φ (vec1 1, 0, 0)) hc
      have h1 := congr_arg (fun φ ↦ φ (0, vec1 1, 0)) hc
      have hf_inl : fderiv ℝ (M.toNonlinearProgram.eqCon (Sum.inl 0))
          (qStar, xStar, yStar) (vec1 1, 0, 0) = -1 := by
        rw [TransportMarket.fderiv_market_eqCon_inl]; simp
      let sndTot := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      have hSnd : HasFDerivAt
          ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ M.eqCon p.1 p.2 0) ∘
            sndTot)
          ((-proj1).comp sndTot)
          (qStar, xStar, yStar) :=
        hEq_joint_has.comp (qStar, xStar, yStar) sndTot.hasFDerivAt
      have heq_inr : M.toNonlinearProgram.eqCon (Sum.inr 0) =
          (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ M.eqCon p.1 p.2 0) ∘
            sndTot := rfl
      have hf_inr0 : fderiv ℝ (M.toNonlinearProgram.eqCon (Sum.inr 0))
          (qStar, xStar, yStar) (vec1 1, 0, 0) = 0 := by
        rw [heq_inr, hSnd.fderiv]; simp [proj1, fst1, sndTot]
      have hf_inl1 : fderiv ℝ (M.toNonlinearProgram.eqCon (Sum.inl 0))
          (qStar, xStar, yStar) (0, vec1 1, 0) = 1 := by
        rw [TransportMarket.fderiv_market_eqCon_inl]; simp
      have hf_inr1 : fderiv ℝ (M.toNonlinearProgram.eqCon (Sum.inr 0))
          (qStar, xStar, yStar) (0, vec1 1, 0) = -1 := by
        rw [heq_inr, hSnd.fderiv]; simp [proj1, fst1, sndTot]
      rw [Fintype.sum_sum_type] at h0 h1
      simp only [add_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, smul_apply, smul_eq_mul, zero_apply,
        hf_inl, hf_inr0, hf_inl1, hf_inr1] at h0 h1
      rcases i with k | k <;> obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.2) <;> linarith
    · intro i; exact map_zero _
    · rintro (k | (k | i)) hj
      · obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.2)
        norm_num [Optimization.NonlinearProgram.mem_activeSet_iff, M, counterexampleMarket,
          TransportMarket.toNonlinearProgram, qStar] at hj
      · obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.2)
        norm_num [Optimization.NonlinearProgram.mem_activeSet_iff, M, counterexampleMarket,
          TransportMarket.toNonlinearProgram, qStar] at hj
      · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
        norm_num [Optimization.NonlinearProgram.mem_activeSet_iff, M, counterexampleMarket,
          TransportMarket.toNonlinearProgram, yStar] at hj
  have hgss : IsGloballyStarShaped M.eqCon M.ineqCon := by
    rw [isGloballyStarShaped_iff]
    intro x hx s hs0 hs1
    rw [mem_projectedFeasibleSet_iff] at hx ⊢
    rcases hx with ⟨y, hyH, hyG⟩
    have hx_le : x 0 ≤ 3 := by
      have hH0 : (y 0) ^ 2 - x 0 + 1 + (y 0) ^ 3 = 0 := hyH 0
      have hG0 : y 0 - 1 ≤ 0 := hyG 0
      nlinarith [sq_nonneg (y 0 + 1)]
    have hsx_le : s * x 0 ≤ 3 := by
      rcases le_total (x 0) 0 with hx0 | hx0
      · nlinarith
      · nlinarith
    let a : ℝ := min (-1) (s * x 0 - 2)
    have ha_le1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let f : ℝ → ℝ := fun t ↦ t ^ 2 - s * x 0 + 1 + t ^ 3
    have hf_cont : ContinuousOn f (Set.Icc a 1) := by fun_prop
    have hfa : f a ≤ 0 := by
      have ha1 : a ≤ -1 := min_le_left _ _
      have ha2 : a ≤ s * x 0 - 2 := min_le_right _ _
      have hsq : (1 : ℝ) ≤ a ^ 2 := by nlinarith
      have hap : a + 1 ≤ 0 := by linarith
      have hmul : a ^ 2 * (a + 1) ≤ 1 * (a + 1) := mul_le_mul_of_nonpos_right hsq hap
      have hfa_eq : f a = a ^ 2 * (a + 1) + 1 - s * x 0 := by ring
      linarith
    have hf1 : 0 ≤ f 1 := by
      have hf1_eq : f 1 = 3 - s * x 0 := by ring
      linarith
    obtain ⟨y0, hy0_mem, hy0_eq⟩ :=
      intermediate_value_Icc ha_le1 hf_cont ⟨hfa, hf1⟩
    refine ⟨vec1 y0, fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      change y0 ^ 2 - s * x 0 + 1 + y0 ^ 3 = 0
      exact hy0_eq
    · fin_cases i
      change y0 - 1 ≤ 0
      linarith [hy0_mem.2]
  have hlss : IsLocallyStarShaped M.eqCon M.ineqCon xStar yStar :=
    hgss.isLocallyStarShaped hfeas.2
  have hrev_val : netRevenue (WithLp.toLp 2 lam) M.demand qStar = -1 := by
    rw [netRevenue_def, PiLp.inner_apply]
    simp [lam, M, counterexampleMarket, qStar]
  refine ⟨M, qStar, xStar, yStar, μLow, μHigh, lam, νIneq, νEq,
    hopt, hkkt, hsysMFCQ, hmfcqP, hgss, hlss, hrev_val, ?_⟩
  rw [isRevenueAdequate_iff, hrev_val]
  norm_num

end RevenueAdequacyTheorem

end Papers.arxiv_2605_21620

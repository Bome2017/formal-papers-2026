module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Ivanov Ivanov, "Optimality
   conditions via exact penalty functions", arXiv:2602.17795, https://arxiv.org/abs/2602.17795v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HadamardDerivative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Nonlinear Programming Setup, Exact Penalty Functions, and Constraint Qualifications

Core definitions and structural API for Vsevolod Ivanov Ivanov,
*Optimality conditions via exact penalty functions* (`arXiv:2602.17795`, Sections 1–4):

1. **Constrained problem `(P)` and neighborhoods**: `normBall` ($N_\delta(\bar x)$), `eqPenalty`
   ($h = \sum_{j=1}^q h_j^2$), `ineqSet` ($G = \{x \in X \mid g_i(x) \le 0\}$), `localIneqSet`
   ($G_\delta = G \cap N_\delta(\bar x)$), `feasibleSet` ($S = \{x \in G \mid h(x) = 0\}$),
   `IsLocalMinimizer`, and `IsIsolatedLocalMinimizer`.
2. **Exact quadratic-norm penalty function and rate infimum**: `penaltyObj`
   ($F(x, \gamma) = f(x) + \gamma h(x) + \frac{1}{2}\|x - \bar x\|^2$), Hadamard directional
   derivative invariance `lowerHadamardDeriv_penaltyObj_eq` at $\bar x$, `penaltyRateInf` ($d(x)$),
   and `SatisfiesPenaltyCQ` (condition (6)).
3. **Active constraints, Abadie constraint qualification, and extended-real scalar products**:
   `activeSet` ($I(x)$), `linearizedCone` ($C(x)$), `SatisfiesAbadieCQ`, and `erealScalarMul`
   implementing the paper's convention $0 \cdot (\pm\infty) = (\pm\infty) \cdot 0 = 0$.

## Main declarations

- `Papers.arxiv_2602_17795.normBall`, `Papers.arxiv_2602_17795.eqPenalty`,
  `Papers.arxiv_2602_17795.ineqSet`, `Papers.arxiv_2602_17795.localIneqSet`,
  `Papers.arxiv_2602_17795.feasibleSet`, `Papers.arxiv_2602_17795.IsLocalMinimizer`,
  `Papers.arxiv_2602_17795.IsIsolatedLocalMinimizer`.
- `Papers.arxiv_2602_17795.penaltyObj`,
  `Papers.arxiv_2602_17795.lowerHadamardDeriv_penaltyObj_eq`,
  `Papers.arxiv_2602_17795.penaltyRateInf`,
  `Papers.arxiv_2602_17795.SatisfiesPenaltyCQ`.
- `Papers.arxiv_2602_17795.activeSet`, `Papers.arxiv_2602_17795.linearizedCone`,
  `Papers.arxiv_2602_17795.SatisfiesAbadieCQ`, `Papers.arxiv_2602_17795.erealScalarMul`.

## Source correspondence

Anchored to `PENALTY_NEW.tex`:
- Section 2 (`\label{s2}`, lines 198–247): `normBall`, `eqPenalty`, `ineqSet`, `localIneqSet`,
  `feasibleSet`, `IsLocalMinimizer`, `penaltyObj`, `penaltyRateInf`, `SatisfiesPenaltyCQ`.
- Section 3 (`\label{s3}`, lines 381–391): `activeSet`, `erealScalarMul`.
- Section 4 (`\label{s4}`, lines 485–490, 643–651): `IsIsolatedLocalMinimizer`, `linearizedCone`,
  `SatisfiesAbadieCQ`.

## Formalization notes

See `Papers/arxiv_2602_17795/README.md` (`## Formalization Notes`) for details on the
penalty-parameter invariance `lowerHadamardDeriv_penaltyObj_eq` and statement refinements in
`FritzJohn.lean`.
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2602_17795

/-! ### 1. Neighborhoods, Constraint Sets, and Penalty Functions -/

/-- Metric characterization of `IsLocalMinOn` on a pseudometric space. -/
theorem isLocalMinOn_iff_ball {α : Type*} [PseudoMetricSpace α] {φ : α → ℝ} {S : Set α}
    {xBar : α} :
    IsLocalMinOn φ S xBar ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, dist x xBar < δ → φ xBar ≤ φ x := by
  dsimp only [IsLocalMinOn, IsLocalMin, IsMinFilter]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx hd ↦ h hd hx⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun {x} hd hx ↦ h x hx hd⟩

/-- Closed Euclidean ball
$N_\delta(\bar x) := \{x \in \mathbf{R}^l \mid \|x - \bar x\| \le \delta\}$. -/
noncomputable def normBall {l : ℕ} (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin l)) :=
  Metric.closedBall xBar δ

/-- Definitional unfolding of `normBall`. -/
theorem normBall_def {l : ℕ} (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    normBall xBar δ = Metric.closedBall xBar δ :=
  rfl

@[simp, grind =]
theorem mem_normBall_iff {l : ℕ} {xBar x : EuclideanSpace ℝ (Fin l)} {δ : ℝ} :
    x ∈ normBall xBar δ ↔ ‖x - xBar‖ ≤ δ := by
  simp [normBall, dist_eq_norm]

/-- Sum-of-squares equality violation $h(x) := \sum_{j=1}^q h_j(x)^2$. -/
def eqPenalty {l q : ℕ} (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin l)) : ℝ :=
  ∑ j : Fin q, (h j x) ^ 2

/-- Definitional unfolding of `eqPenalty`. -/
theorem eqPenalty_def {l q : ℕ} (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) :
    eqPenalty h = fun x ↦ ∑ j : Fin q, (h j x) ^ 2 :=
  rfl

@[simp, grind =]
theorem eqPenalty_apply {l q : ℕ} (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin l)) :
    eqPenalty h x = ∑ j : Fin q, (h j x) ^ 2 :=
  rfl

/-- `eqPenalty h x` is always nonnegative. -/
theorem eqPenalty_nonneg {l q : ℕ} (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin l)) : 0 ≤ eqPenalty h x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `eqPenalty h x = 0` if and only if every equality constraint vanishes at `x`. -/
theorem eqPenalty_eq_zero_iff {l q : ℕ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin l)} :
    eqPenalty h x = 0 ↔ ∀ j : Fin q, h j x = 0 := by
  rw [eqPenalty_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- If each $h_j$ is Hadamard differentiable on $X$, then $h = \sum_j h_j^2$ is Hadamard
differentiable on $X$. -/
theorem hadamardDifferentiableOn_eqPenalty {l q : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X) :
    HadamardDifferentiableOn (eqPenalty h) X :=
  HadamardDifferentiableOn.sum_sq Finset.univ fun j _ ↦ hh j

/-- At any feasible point $\bar x \in X$ where $h_j(\bar x) = 0$ for all $j$, $h = \sum_j h_j^2$
has zero Hadamard directional derivative along $X$ in every direction $u$. -/
theorem hasHadamardDerivWithinAt_eqPenalty_zero {l q : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ} {xBar : EuclideanSpace ℝ (Fin l)}
    (hxBar : xBar ∈ X) (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X)
    (hh0 : ∀ j : Fin q, h j xBar = 0) (u : EuclideanSpace ℝ (Fin l)) :
    HasHadamardDerivWithinAt (eqPenalty h) X xBar u 0 := by
  by_cases hu : u ∈ posTangentConeAt X xBar
  · choose dh hdh using fun j : Fin q ↦ hh j xBar hxBar u hu
    have hsum := HasHadamardDerivWithinAt.sum_sq Finset.univ fun j _ ↦ hdh j
    have hzero : (∑ j : Fin q, 2 * h j xBar * dh j) = 0 := by
      simp [hh0]
    rwa [hzero] at hsum
  · rw [hasHadamardDerivWithinAt_def, hadamardWithinFilter_eq_bot_of_notMem hu]
    exact tendsto_bot

/-- The inequality-and-set constraint set $G := \{x \in X \mid \forall i,\ g_i(x) \le 0\}$. -/
def ineqSet {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) : Set (EuclideanSpace ℝ (Fin l)) :=
  {x ∈ X | ∀ i : Fin m, g i x ≤ 0}

/-- Definitional unfolding of `ineqSet`. -/
theorem ineqSet_def {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) :
    ineqSet X g = {x ∈ X | ∀ i : Fin m, g i x ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_ineqSet_iff {l m : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {x : EuclideanSpace ℝ (Fin l)} :
    x ∈ ineqSet X g ↔ x ∈ X ∧ ∀ i : Fin m, g i x ≤ 0 :=
  Iff.rfl

/-- `ineqSet X g` is a subset of `X`. -/
theorem ineqSet_subset {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) : ineqSet X g ⊆ X :=
  fun _ hx ↦ hx.1

/-- When $X$ is closed and every $g_i$ is lower semicontinuous, $G = \text{ineqSet } X\ g$ is
closed. -/
theorem isClosed_ineqSet {l m : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} (hX : IsClosed X)
    (hg : ∀ i : Fin m, LowerSemicontinuous (g i)) : IsClosed (ineqSet X g) := by
  have heq : ineqSet X g = X ∩ ⋂ i : Fin m, {x | g i x ≤ 0} := by
    ext x
    simp
  rw [heq]
  refine hX.inter (isClosed_iInter fun i ↦ ?_)
  simpa [Set.preimage] using (hg i).isClosed_preimage 0

/-- Localized constraint set $G_\delta := G \cap N_\delta(\bar x)$. -/
noncomputable def localIneqSet {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin l)) :=
  ineqSet X g ∩ normBall xBar δ

/-- Definitional unfolding of `localIneqSet`. -/
theorem localIneqSet_def {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    localIneqSet X g xBar δ = ineqSet X g ∩ normBall xBar δ :=
  rfl

@[simp, grind =]
theorem mem_localIneqSet_iff {l m : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {xBar x : EuclideanSpace ℝ (Fin l)} {δ : ℝ} :
    x ∈ localIneqSet X g xBar δ ↔ x ∈ ineqSet X g ∧ ‖x - xBar‖ ≤ δ := by
  simp [localIneqSet]

/-- `localIneqSet X g xBar δ` is a subset of `ineqSet X g`. -/
theorem localIneqSet_subset_ineqSet {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    localIneqSet X g xBar δ ⊆ ineqSet X g :=
  inter_subset_left

/-- `localIneqSet X g xBar δ` is a subset of `normBall xBar δ`. -/
theorem localIneqSet_subset_normBall {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    localIneqSet X g xBar δ ⊆ normBall xBar δ :=
  inter_subset_right

/-- In $\mathbf{R}^l$, $G_\delta = G \cap N_\delta(\bar x)$ is compact whenever
$G = \text{ineqSet } X\ g$ is closed. -/
theorem isCompact_localIneqSet_of_isClosed {l m : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} (hG : IsClosed (ineqSet X g))
    (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    IsCompact (localIneqSet X g xBar δ) :=
  (isCompact_closedBall xBar δ).inter_left hG

/-- In $\mathbf{R}^l$, $G_\delta = G \cap N_\delta(\bar x)$ is compact whenever $X$ is closed and
all $g_i$ are lower semicontinuous. -/
theorem isCompact_localIneqSet {l m : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} (hX : IsClosed X)
    (hg : ∀ i : Fin m, LowerSemicontinuous (g i)) (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    IsCompact (localIneqSet X g xBar δ) :=
  isCompact_localIneqSet_of_isClosed (isClosed_ineqSet hX hg) xBar δ

/-- Feasible set $S := \{x \in G \mid h(x) = 0\}$ of problem `(P)`. -/
def feasibleSet {l m q : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) : Set (EuclideanSpace ℝ (Fin l)) :=
  {x ∈ ineqSet X g | eqPenalty h x = 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {l m q : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) :
    feasibleSet X g h = {x ∈ ineqSet X g | eqPenalty h x = 0} :=
  rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {l m q : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin l)} :
    x ∈ feasibleSet X g h ↔ x ∈ X ∧ (∀ i : Fin m, g i x ≤ 0) ∧ ∀ j : Fin q, h j x = 0 := by
  simp only [feasibleSet, mem_ofPred_eq, mem_ineqSet_iff, eqPenalty_eq_zero_iff]
  tauto

/-- `feasibleSet X g h` is a subset of `ineqSet X g`. -/
theorem feasibleSet_subset_ineqSet {l m q : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) :
    feasibleSet X g h ⊆ ineqSet X g :=
  fun _ hx ↦ hx.1

/-- `feasibleSet X g h` is a subset of `X`. -/
theorem feasibleSet_subset_set {l m q : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) :
    feasibleSet X g h ⊆ X :=
  (feasibleSet_subset_ineqSet X g h).trans (ineqSet_subset X g)

/-- $\bar x$ is a local minimizer of problem `(P)`. -/
def IsLocalMinimizer {l m q : ℕ} (f : EuclideanSpace ℝ (Fin l) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin l))) (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  xBar ∈ feasibleSet X g h ∧ IsLocalMinOn f (feasibleSet X g h) xBar

/-- Definitional unfolding of `IsLocalMinimizer`. -/
theorem isLocalMinimizer_def {l m q : ℕ} (f : EuclideanSpace ℝ (Fin l) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin l))) (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) :
    IsLocalMinimizer f X g h xBar =
      (xBar ∈ feasibleSet X g h ∧ IsLocalMinOn f (feasibleSet X g h) xBar) :=
  rfl

@[simp, grind =]
theorem isLocalMinimizer_iff {l m q : ℕ} {f : EuclideanSpace ℝ (Fin l) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin l))} {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ}
    {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ} {xBar : EuclideanSpace ℝ (Fin l)} :
    IsLocalMinimizer f X g h xBar ↔
      xBar ∈ feasibleSet X g h ∧ IsLocalMinOn f (feasibleSet X g h) xBar :=
  Iff.rfl

/-- Augmented exact penalty function
$F(x, \gamma) := f(x) + \gamma h(x) + \frac{1}{2}\|x - \bar x\|^2$. -/
noncomputable def penaltyObj {l q : ℕ} (f : EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin l)) (γ : ℝ) : ℝ :=
  f x + γ * eqPenalty h x + (1 / 2 : ℝ) * ‖x - xBar‖ ^ 2

/-- Definitional unfolding of `penaltyObj`. -/
theorem penaltyObj_def {l q : ℕ} (f : EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) :
    penaltyObj f h xBar = fun x γ ↦ f x + γ * eqPenalty h x + (1 / 2 : ℝ) * ‖x - xBar‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem penaltyObj_apply {l q : ℕ} (f : EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) (xBar x : EuclideanSpace ℝ (Fin l)) (γ : ℝ) :
    penaltyObj f h xBar x γ = f x + γ * eqPenalty h x + (1 / 2 : ℝ) * ‖x - xBar‖ ^ 2 :=
  rfl

/-- At $\bar x$ with $h_j(\bar x) = 0$ for all $j$, $F(\bar x, \gamma) = f(\bar x)$. -/
theorem penaltyObj_self_of_forall_eq_zero {l q : ℕ} (f : EuclideanSpace ℝ (Fin l) → ℝ)
    {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ} {xBar : EuclideanSpace ℝ (Fin l)}
    (hh0 : ∀ j : Fin q, h j xBar = 0) (γ : ℝ) :
    penaltyObj f h xBar xBar γ = f xBar := by
  simp [penaltyObj, hh0]

/-- At any feasible point $\bar x \in X$ where all $h_j$ are Hadamard differentiable on $X$,
the lower Hadamard derivative of $F(\cdot, \gamma)$ at $\bar x$ along $X$ coincides with that of
$f$ for every penalty parameter $\gamma \in \mathbb{R}$. -/
theorem lowerHadamardDeriv_penaltyObj_eq {l q : ℕ} (f : EuclideanSpace ℝ (Fin l) → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin l))} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hxBar : xBar ∈ X)
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X) (hh0 : ∀ j : Fin q, h j xBar = 0)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin l)) :
    lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u =
      lowerHadamardDeriv f X xBar u := by
  have hh_zero : HasHadamardDerivWithinAt (fun y ↦ γ * eqPenalty h y) X xBar u 0 := by
    simpa using (hasHadamardDerivWithinAt_eqPenalty_zero hxBar hh hh0 u).const_mul γ
  have hnorm_zero : HasHadamardDerivWithinAt (fun y ↦ (1 / 2 : ℝ) * ‖y - xBar‖ ^ 2) X xBar u 0 := by
    have h0 := (hasHadamardDerivWithinAt_norm_sub_sq xBar X xBar u).const_mul (1 / 2 : ℝ)
    simpa using h0
  have hfn : (fun x ↦ penaltyObj f h xBar x γ) =
      fun x ↦ (f x + γ * eqPenalty h x) + (1 / 2 : ℝ) * ‖x - xBar‖ ^ 2 := by
    ext x
    rfl
  rw [hfn, lowerHadamardDeriv_add_of_hasHadamardDerivWithinAt_zero _ hnorm_zero,
    lowerHadamardDeriv_add_of_hasHadamardDerivWithinAt_zero _ hh_zero]

/-- Infimal unit-tangent directional rate
$d(x) := \inf_{\|u\| = 1,\, u \in T(G, x)} h^\downarrow_H(x; u; X)$ in `EReal`. -/
noncomputable def penaltyRateInf {l m q : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin l)) : EReal :=
  sInf {lowerHadamardDeriv (eqPenalty h) X x u |
    (u : EuclideanSpace ℝ (Fin l)) (_ : ‖u‖ = 1) (_ : u ∈ posTangentConeAt (ineqSet X g) x)}

/-- Definitional unfolding of `penaltyRateInf`. -/
theorem penaltyRateInf_def {l m q : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin l)) :
    penaltyRateInf X g h x =
      sInf {lowerHadamardDeriv (eqPenalty h) X x u |
        (u : EuclideanSpace ℝ (Fin l)) (_ : ‖u‖ = 1) (_ : u ∈ posTangentConeAt (ineqSet X g) x)} :=
  rfl

/-- If `penaltyRateInf X g h x < b`, there exists a unit tangent direction
$u \in T(G, x)$ with $\|u\| = 1$ and $h^\downarrow_H(x; u; X) < b$. -/
theorem exists_unit_tangent_of_penaltyRateInf_lt {l m q : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin l))} {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ}
    {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ} {x : EuclideanSpace ℝ (Fin l)} {b : EReal}
    (hlt : penaltyRateInf X g h x < b) :
    ∃ u ∈ posTangentConeAt (ineqSet X g) x, ‖u‖ = 1 ∧
      lowerHadamardDeriv (eqPenalty h) X x u < b := by
  rw [penaltyRateInf_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨u, hu_norm, hu_tan, rfl⟩, hub⟩ := hlt
  exact ⟨u, hu_tan, hu_norm, hub⟩

/-- Constraint qualification (6): there exists $a > 0$ such that $d(x) \le -a$ for all
$x \in N_\delta(\bar x) \setminus S$. -/
def SatisfiesPenaltyCQ {l m q : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ x ∈ normBall xBar δ \ feasibleSet X g h,
    penaltyRateInf X g h x ≤ ((-a : ℝ) : EReal)

/-- Definitional unfolding of `SatisfiesPenaltyCQ`. -/
theorem satisfiesPenaltyCQ_def {l m q : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin l)) (δ : ℝ) :
    SatisfiesPenaltyCQ X g h xBar δ =
      ∃ a : ℝ, 0 < a ∧ ∀ x ∈ normBall xBar δ \ feasibleSet X g h,
        penaltyRateInf X g h x ≤ ((-a : ℝ) : EReal) :=
  rfl

@[simp, grind =]
theorem satisfiesPenaltyCQ_iff {l m q : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} {δ : ℝ} :
    SatisfiesPenaltyCQ X g h xBar δ ↔
      ∃ a : ℝ, 0 < a ∧ ∀ x ∈ normBall xBar δ \ feasibleSet X g h,
        penaltyRateInf X g h x ≤ ((-a : ℝ) : EReal) :=
  Iff.rfl

/-! ### 2. Active Constraints, Isolated Local Minimizers, Abadie CQ, and `EReal` Products -/

/-- Active inequality constraint index set $I(x) := \{i \in \{1, \dots, m\} \mid g_i(x) = 0\}$. -/
noncomputable def activeSet {l m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin l)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ g i x = 0

/-- Definitional unfolding of `activeSet`. -/
theorem activeSet_def {l m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin l)) :
    activeSet g x =
      (have _ := Classical.decPred fun i : Fin m ↦ g i x = 0
       Finset.univ.filter fun i ↦ g i x = 0) := by
  classical
  rfl

@[simp, grind =]
theorem mem_activeSet_iff {l m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ}
    {x : EuclideanSpace ℝ (Fin l)} {i : Fin m} :
    i ∈ activeSet g x ↔ g i x = 0 := by
  classical
  simp [activeSet]

/-- A feasible point $\bar x \in S$ is an *isolated local minimizer* of `(P)` if there exist
$A > 0$ and $\delta > 0$ such that $f(x) \ge f(\bar x) + A \|x - \bar x\|$ for all
$x \in S \cap N_\delta(\bar x)$. -/
def IsIsolatedLocalMinimizer {l m q : ℕ} (f : EuclideanSpace ℝ (Fin l) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin l))) (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  xBar ∈ feasibleSet X g h ∧ ∃ A : ℝ, 0 < A ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ feasibleSet X g h ∩ normBall xBar δ, f xBar + A * ‖x - xBar‖ ≤ f x

/-- Definitional unfolding of `IsIsolatedLocalMinimizer`. -/
theorem isIsolatedLocalMinimizer_def {l m q : ℕ} (f : EuclideanSpace ℝ (Fin l) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin l))) (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) :
    IsIsolatedLocalMinimizer f X g h xBar =
      (xBar ∈ feasibleSet X g h ∧ ∃ A : ℝ, 0 < A ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ feasibleSet X g h ∩ normBall xBar δ, f xBar + A * ‖x - xBar‖ ≤ f x) :=
  rfl

@[simp, grind =]
theorem isIsolatedLocalMinimizer_iff {l m q : ℕ} {f : EuclideanSpace ℝ (Fin l) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin l))} {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ}
    {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ} {xBar : EuclideanSpace ℝ (Fin l)} :
    IsIsolatedLocalMinimizer f X g h xBar ↔
      xBar ∈ feasibleSet X g h ∧ ∃ A : ℝ, 0 < A ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ feasibleSet X g h ∩ normBall xBar δ, f xBar + A * ‖x - xBar‖ ≤ f x :=
  Iff.rfl

/-- Every isolated local minimizer is in particular a local minimizer. -/
theorem IsIsolatedLocalMinimizer.isLocalMinimizer {l m q : ℕ} {f : EuclideanSpace ℝ (Fin l) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin l))} {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ}
    {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ} {xBar : EuclideanSpace ℝ (Fin l)}
    (hiso : IsIsolatedLocalMinimizer f X g h xBar) : IsLocalMinimizer f X g h xBar := by
  obtain ⟨hxBar, A, hA, δ, hδ, hbound⟩ := hiso
  refine ⟨hxBar, ?_⟩
  rw [isLocalMinOn_iff_ball]
  refine ⟨δ, hδ, fun x hxS hxdist ↦ ?_⟩
  have hxmem : x ∈ feasibleSet X g h ∩ normBall xBar δ :=
    ⟨hxS, mem_normBall_iff.mpr (le_of_lt (by simpa [dist_eq_norm] using hxdist))⟩
  have hnonneg : 0 ≤ A * ‖x - xBar‖ := mul_nonneg hA.le (norm_nonneg _)
  linarith [hbound x hxmem]

/-- Linearized tangent cone
$C(x) := \{u \in T(X, x) \mid \forall i \in I(x),\ (g_i)'_H(x; u; X) \le 0\}$. -/
noncomputable def linearizedCone {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ)
    (x : EuclideanSpace ℝ (Fin l)) : Set (EuclideanSpace ℝ (Fin l)) :=
  {u ∈ posTangentConeAt X x | ∀ i ∈ activeSet g x, hadamardDeriv (g i) X x u ≤ 0}

/-- Definitional unfolding of `linearizedCone`. -/
theorem linearizedCone_def {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    linearizedCone X g x =
      {u ∈ posTangentConeAt X x | ∀ i ∈ activeSet g x, hadamardDeriv (g i) X x u ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_linearizedCone_iff {l m : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {x u : EuclideanSpace ℝ (Fin l)} :
    u ∈ linearizedCone X g x ↔
      u ∈ posTangentConeAt X x ∧ ∀ i ∈ activeSet g x, hadamardDeriv (g i) X x u ≤ 0 :=
  Iff.rfl

/-- Generalized Abadie constraint qualification $T(G, \bar x) = C(\bar x)$. -/
def SatisfiesAbadieCQ {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  posTangentConeAt (ineqSet X g) xBar = linearizedCone X g xBar

/-- Definitional unfolding of `SatisfiesAbadieCQ`. -/
theorem satisfiesAbadieCQ_def {l m : ℕ} (X : Set (EuclideanSpace ℝ (Fin l)))
    (g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ) (xBar : EuclideanSpace ℝ (Fin l)) :
    SatisfiesAbadieCQ X g xBar = (posTangentConeAt (ineqSet X g) xBar = linearizedCone X g xBar) :=
  rfl

@[simp, grind =]
theorem satisfiesAbadieCQ_iff {l m : ℕ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {xBar : EuclideanSpace ℝ (Fin l)} :
    SatisfiesAbadieCQ X g xBar ↔ posTangentConeAt (ineqSet X g) xBar = linearizedCone X g xBar :=
  Iff.rfl

/-- Extended-real scalar multiplication enforcing the convention $0 \cdot (\pm\infty) = 0$
(Section 3, line 390 of `PENALTY_NEW.tex`). -/
noncomputable def erealScalarMul (c : ℝ) (z : EReal) : EReal := by
  classical
  exact if c = 0 then 0 else (c : EReal) * z

/-- Definitional unfolding of `erealScalarMul`. -/
theorem erealScalarMul_def (c : ℝ) (z : EReal) :
    erealScalarMul c z =
      (have _ := Classical.decEq ℝ c 0
       if c = 0 then 0 else (c : EReal) * z) := by
  classical
  rfl

@[simp, grind =]
theorem erealScalarMul_zero_left (z : EReal) : erealScalarMul 0 z = 0 := by
  classical
  simp [erealScalarMul]

@[simp, grind =]
theorem erealScalarMul_zero_right (c : ℝ) : erealScalarMul c 0 = 0 := by
  classical
  simp [erealScalarMul]

@[simp, grind =]
theorem erealScalarMul_coe (c r : ℝ) : erealScalarMul c (r : EReal) = ((c * r : ℝ) : EReal) := by
  classical
  by_cases hc : c = 0
  · simp [erealScalarMul, hc]
  · simp [erealScalarMul, hc, EReal.coe_mul]

/-- For `0 < c`, `erealScalarMul c ⊤ = ⊤`. -/
theorem erealScalarMul_top_of_pos {c : ℝ} (hc : 0 < c) : erealScalarMul c ⊤ = ⊤ := by
  classical
  simp [erealScalarMul, hc.ne', EReal.coe_mul_top_of_pos hc]

/-- For `0 < c`, `erealScalarMul c ⊥ = ⊥`. -/
theorem erealScalarMul_bot_of_pos {c : ℝ} (hc : 0 < c) : erealScalarMul c ⊥ = ⊥ := by
  classical
  simp [erealScalarMul, hc.ne', EReal.coe_mul_bot_of_pos hc]

/-- If `0 ≤ c` and `0 ≤ z`, then `0 ≤ erealScalarMul c z`. -/
theorem erealScalarMul_nonneg_of_nonneg {c : ℝ} {z : EReal} (hc : 0 ≤ c) (hz : 0 ≤ z) :
    0 ≤ erealScalarMul c z := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · induction z with
    | top => simp [erealScalarMul_top_of_pos hpos]
    | bot => exact False.elim (not_lt_of_ge hz EReal.bot_lt_zero)
    | coe r =>
      rw [erealScalarMul_coe, EReal.coe_nonneg]
      exact mul_nonneg hpos.le (EReal.coe_nonneg.mp hz)

/-- If `0 ≤ c` and `z ≤ 0`, then `erealScalarMul c z ≤ 0`. -/
theorem erealScalarMul_nonpos_of_nonneg_of_nonpos {c : ℝ} {z : EReal} (hc : 0 ≤ c) (hz : z ≤ 0) :
    erealScalarMul c z ≤ 0 := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · induction z with
    | top => exact False.elim (not_lt_of_ge hz EReal.zero_lt_top)
    | bot => simp [erealScalarMul_bot_of_pos hpos]
    | coe r =>
      rw [erealScalarMul_coe, EReal.coe_nonpos]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (EReal.coe_nonpos.mp hz)

/-- If `0 < c` and `0 < z`, then `0 < erealScalarMul c z`. -/
theorem erealScalarMul_pos_of_pos_of_pos {c : ℝ} {z : EReal} (hc : 0 < c) (hz : 0 < z) :
    0 < erealScalarMul c z := by
  induction z with
  | top => simp [erealScalarMul_top_of_pos hc]
  | bot => exact False.elim (not_lt_of_ge le_rfl (hz.trans EReal.bot_lt_zero))
  | coe r =>
    rw [erealScalarMul_coe, EReal.coe_pos]
    exact mul_pos hc (EReal.coe_pos.mp hz)

end Papers.arxiv_2602_17795

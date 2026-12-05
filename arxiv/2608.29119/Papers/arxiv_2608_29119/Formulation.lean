module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Guastalla, Jean-François Côté,
   Roberto Aringhieri, "The Stochastic Team Orienteering Problem", arXiv:2608.29119,
   https://arxiv.org/abs/2608.29119. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29119.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stochastic Team Orienteering Problem: Two-Index Formulation

Two-index flow-based mathematical formulation $\mathscr{F}$ of the Stochastic Team Orienteering
Problem (`arXiv:2608.29119`), reliability lower bound under Gavish–Graves flow constraints,
automatic subtour elimination under positive customer means, active route set $\mathcal{R}(x)$,
and chance-constrained first-stage feasibility.

## Main declarations

- `Papers.arxiv_2608_29119.FirstStageVars`,
  `Papers.arxiv_2608_29119.StopInstance.IsIntegerRouteFlow`,
  `Papers.arxiv_2608_29119.StopInstance.IsLiteralRelaxedFirstStage`,
  `Papers.arxiv_2608_29119.StopInstance.IsRelaxedFirstStage`,
  `Papers.arxiv_2608_29119.StopInstance.IsFeasibleFirstStage`
- `Papers.arxiv_2608_29119.StopInstance.routeMean_le_of_literalRelaxedFirstStage`,
  `Papers.arxiv_2608_29119.StopInstance.routeReliability_ge_half_of_literalRelaxedFirstStage`,
  `Papers.arxiv_2608_29119.StopInstance.satisfiesSubtourElim_of_pos_customer_mean`
- `Papers.arxiv_2608_29119.StopInstance.activeRoutes`,
  `Papers.arxiv_2608_29119.StopInstance.firstStageRecourse`,
  `Papers.arxiv_2608_29119.StopInstance.SatisfiesChanceConstraints`

## Source correspondence

`main.tex` (`\label{sec:problem}`,
`\eqref{eq:2STOPof}`–`\eqref{eq:2STOPdef4}`, `\eqref{eq:2secs}`).

## Formalization Notes

Depot boundary conditions excluding arcs entering `source` or leaving `sink` (and self-loops)
are made explicit via `SatisfiesDepotBoundary` alongside `IsLiteralRelaxedFirstStage`; see
`README.md#formalization-notes`.
-/

public section

open scoped BigOperators NNReal

namespace Papers.arxiv_2608_29119

/-! ### Section 1: Decision Variables and First-Stage Constraints -/

/-- First-stage decision variables `(x, y, z)` of the two-index STOP formulation on `V`. -/
@[ext] structure FirstStageVars (V : Type*) where
  /-- Arc traversal variables $x_{ij}$ (`x (source, sink)` counts empty routes). -/
  x : V × V → ℝ
  /-- Customer visit indicator variables $y_k$. -/
  y : V → ℝ
  /-- Continuous arrival-time flow variables $z_{ij}$ on directed arcs. -/
  z : V × V → ℝ

/-- Every route is duplicate-free. -/
theorem StopInstance.IsRoute.nodup {V : Type*} {I : StopInstance V} {r : List V}
    (hr : I.IsRoute r) : r.Nodup := (I.isRoute_iff.mp hr).isDirectedPath.nodup
/-- Every route starts at `I.source`. -/
theorem StopInstance.IsRoute.head?_eq {V : Type*} {I : StopInstance V} {r : List V}
    (hr : I.IsRoute r) : r.head? = some I.source := (I.isRoute_iff.mp hr).head?_eq
/-- Every route ends at `I.sink`. -/
theorem StopInstance.IsRoute.getLast?_eq {V : Type*} {I : StopInstance V} {r : List V}
    (hr : I.IsRoute r) : r.getLast? = some I.sink := (I.isRoute_iff.mp hr).getLast?_eq

section Constraints
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fleet start-and-end degree constraints at `source` and `sink`. -/
def StopInstance.SatisfiesStartEnd (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  (∑ e ∈ (fullArcFinset V).filter (·.1 = I.source), sol.x e = (I.fleetSize : ℝ)) ∧
    (∑ e ∈ (fullArcFinset V).filter (·.2 = I.sink), sol.x e = (I.fleetSize : ℝ))
lemma StopInstance.satisfiesStartEnd_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesStartEnd sol =
      ((∑ e ∈ (fullArcFinset V).filter (·.1 = I.source), sol.x e = (I.fleetSize : ℝ)) ∧
        (∑ e ∈ (fullArcFinset V).filter (·.2 = I.sink), sol.x e = (I.fleetSize : ℝ))) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesStartEnd_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesStartEnd sol ↔
      (∑ e ∈ (fullArcFinset V).filter (·.1 = I.source), sol.x e = (I.fleetSize : ℝ)) ∧
        (∑ e ∈ (fullArcFinset V).filter (·.2 = I.sink), sol.x e = (I.fleetSize : ℝ)) := by rfl

/-- Customer flow-conservation constraints equating in-degree and out-degree to `sol.y k`. -/
def StopInstance.SatisfiesConnectivity (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  ∀ k ∈ I.customers, (∑ e ∈ (fullArcFinset V).filter (·.2 = k), sol.x e = sol.y k) ∧
    (∑ e ∈ (fullArcFinset V).filter (·.1 = k), sol.x e = sol.y k)
lemma StopInstance.satisfiesConnectivity_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesConnectivity sol = ∀ k ∈ I.customers,
      (∑ e ∈ (fullArcFinset V).filter (·.2 = k), sol.x e = sol.y k) ∧
        (∑ e ∈ (fullArcFinset V).filter (·.1 = k), sol.x e = sol.y k) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesConnectivity_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesConnectivity sol ↔ ∀ k ∈ I.customers,
      (∑ e ∈ (fullArcFinset V).filter (·.2 = k), sol.x e = sol.y k) ∧
        (∑ e ∈ (fullArcFinset V).filter (·.1 = k), sol.x e = sol.y k) := by rfl

/-- Gavish–Graves arrival-time flow-balance constraints at each customer vertex. -/
def StopInstance.SatisfiesFlowBalance (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  ∀ k ∈ I.customers, ∑ e ∈ (fullArcFinset V).filter (·.1 = k), sol.z e -
    ∑ e ∈ (fullArcFinset V).filter (·.2 = k), sol.z e =
    ∑ e ∈ (fullArcFinset V).filter (·.1 = k), I.μ e.1 e.2 * sol.x e
lemma StopInstance.satisfiesFlowBalance_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesFlowBalance sol = ∀ k ∈ I.customers,
      ∑ e ∈ (fullArcFinset V).filter (·.1 = k), sol.z e -
        ∑ e ∈ (fullArcFinset V).filter (·.2 = k), sol.z e =
        ∑ e ∈ (fullArcFinset V).filter (·.1 = k), I.μ e.1 e.2 * sol.x e := by rfl
@[simp, grind =] theorem StopInstance.satisfiesFlowBalance_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesFlowBalance sol ↔ ∀ k ∈ I.customers,
      ∑ e ∈ (fullArcFinset V).filter (·.1 = k), sol.z e -
        ∑ e ∈ (fullArcFinset V).filter (·.2 = k), sol.z e =
        ∑ e ∈ (fullArcFinset V).filter (·.1 = k), I.μ e.1 e.2 * sol.x e := by rfl

/-- Gavish–Graves upper-bound constraints on arc arrival-time flows. -/
def StopInstance.SatisfiesFlowUB (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  ∀ e ∈ fullArcFinset V, sol.z e ≤ (I.Tmax - I.μ e.2 I.sink) * sol.x e
lemma StopInstance.satisfiesFlowUB_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesFlowUB sol =
      ∀ e ∈ fullArcFinset V, sol.z e ≤ (I.Tmax - I.μ e.2 I.sink) * sol.x e := by rfl
@[simp, grind =] theorem StopInstance.satisfiesFlowUB_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesFlowUB sol ↔
      ∀ e ∈ fullArcFinset V, sol.z e ≤ (I.Tmax - I.μ e.2 I.sink) * sol.x e := by rfl

/-- Lower-bound constraints on arc arrival-time flows. -/
def StopInstance.SatisfiesFlowLB (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  ∀ e ∈ fullArcFinset V, (I.μ I.source e.1 + I.μ e.1 e.2) * sol.x e ≤ sol.z e
lemma StopInstance.satisfiesFlowLB_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesFlowLB sol =
      ∀ e ∈ fullArcFinset V, (I.μ I.source e.1 + I.μ e.1 e.2) * sol.x e ≤ sol.z e := by rfl
@[simp, grind =] theorem StopInstance.satisfiesFlowLB_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesFlowLB sol ↔
      ∀ e ∈ fullArcFinset V, (I.μ I.source e.1 + I.μ e.1 e.2) * sol.x e ≤ sol.z e := by rfl

/-- Initial-depot flow initialization constraints on arcs `(source, k)` to customers. -/
def StopInstance.SatisfiesDepotFlow (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  ∀ k ∈ I.customers, sol.z (I.source, k) = I.μ I.source k * sol.x (I.source, k)
lemma StopInstance.satisfiesDepotFlow_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesDepotFlow sol =
      ∀ k ∈ I.customers, sol.z (I.source, k) = I.μ I.source k * sol.x (I.source, k) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesDepotFlow_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesDepotFlow sol ↔
      ∀ k ∈ I.customers, sol.z (I.source, k) = I.μ I.source k * sol.x (I.source, k) := by rfl

/-- Integrality and nonnegativity domain constraints on `(x, y, z)`. -/
def StopInstance.SatisfiesIntDomains (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  (∀ k ∈ I.customers, sol.y k = 0 ∨ sol.y k = 1) ∧
    (∀ e ∈ fullArcFinset V, e ≠ (I.source, I.sink) → sol.x e = 0 ∨ sol.x e = 1) ∧
    (∀ e ∈ fullArcFinset V, 0 ≤ sol.z e) ∧ (∃ m₀ : ℕ, sol.x (I.source, I.sink) = (m₀ : ℝ))
lemma StopInstance.satisfiesIntDomains_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesIntDomains sol = ((∀ k ∈ I.customers, sol.y k = 0 ∨ sol.y k = 1) ∧
      (∀ e ∈ fullArcFinset V, e ≠ (I.source, I.sink) → sol.x e = 0 ∨ sol.x e = 1) ∧
      (∀ e ∈ fullArcFinset V, 0 ≤ sol.z e) ∧ (∃ m₀ : ℕ, sol.x (I.source, I.sink) = (m₀ : ℝ))) := by
  rfl
@[simp, grind =] theorem StopInstance.satisfiesIntDomains_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesIntDomains sol ↔
      (∀ k ∈ I.customers, sol.y k = 0 ∨ sol.y k = 1) ∧
        (∀ e ∈ fullArcFinset V, e ≠ (I.source, I.sink) → sol.x e = 0 ∨ sol.x e = 1) ∧
        (∀ e ∈ fullArcFinset V, 0 ≤ sol.z e) ∧ (∃ m₀ : ℕ, sol.x (I.source, I.sink) = (m₀ : ℝ)) := by
  rfl

/-- Continuous LP relaxation domain bounds on `(x, y, z)`. -/
def StopInstance.SatisfiesCtsDomains (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  (∀ k ∈ I.customers, 0 ≤ sol.y k ∧ sol.y k ≤ 1) ∧
    (∀ e ∈ fullArcFinset V, e ≠ (I.source, I.sink) → 0 ≤ sol.x e ∧ sol.x e ≤ 1) ∧
    (∀ e ∈ fullArcFinset V, 0 ≤ sol.z e) ∧ 0 ≤ sol.x (I.source, I.sink)
lemma StopInstance.satisfiesCtsDomains_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesCtsDomains sol = ((∀ k ∈ I.customers, 0 ≤ sol.y k ∧ sol.y k ≤ 1) ∧
      (∀ e ∈ fullArcFinset V, e ≠ (I.source, I.sink) → 0 ≤ sol.x e ∧ sol.x e ≤ 1) ∧
      (∀ e ∈ fullArcFinset V, 0 ≤ sol.z e) ∧ 0 ≤ sol.x (I.source, I.sink)) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesCtsDomains_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesCtsDomains sol ↔
      (∀ k ∈ I.customers, 0 ≤ sol.y k ∧ sol.y k ≤ 1) ∧
        (∀ e ∈ fullArcFinset V, e ≠ (I.source, I.sink) → 0 ≤ sol.x e ∧ sol.x e ≤ 1) ∧
        (∀ e ∈ fullArcFinset V, 0 ≤ sol.z e) ∧ 0 ≤ sol.x (I.source, I.sink) := by rfl

/-- Integer domain constraints imply continuous relaxation domain constraints. -/
theorem StopInstance.SatisfiesIntDomains.satisfiesCtsDomains {I : StopInstance V}
    {sol : FirstStageVars V} (h : I.SatisfiesIntDomains sol) : I.SatisfiesCtsDomains sol := by
  rcases h with ⟨hy, hx, hz, m₀, hm₀⟩
  refine ⟨fun k hk ↦ ?_, fun e he hne ↦ ?_, hz, hm₀ ▸ Nat.cast_nonneg m₀⟩
  · rcases hy k hk with h0 | h1 <;> [simp [h0]; simp [h1]]
  · rcases hx e he hne with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- Depot boundary conditions forbidding arcs into `source`, arcs out of `sink`, self-loops, and
non-customer `y` support. -/
def StopInstance.SatisfiesDepotBoundary (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  (∀ v : V, sol.x (v, I.source) = 0 ∧ sol.x (I.sink, v) = 0 ∧ sol.x (v, v) = 0) ∧
    (∀ k : V, k ∉ I.customers → sol.y k = 0)
lemma StopInstance.satisfiesDepotBoundary_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesDepotBoundary sol =
      ((∀ v : V, sol.x (v, I.source) = 0 ∧ sol.x (I.sink, v) = 0 ∧ sol.x (v, v) = 0) ∧
        (∀ k : V, k ∉ I.customers → sol.y k = 0)) := by rfl
@[simp, grind =] theorem StopInstance.satisfiesDepotBoundary_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesDepotBoundary sol ↔
      (∀ v : V, sol.x (v, I.source) = 0 ∧ sol.x (I.sink, v) = 0 ∧ sol.x (v, v) = 0) ∧
        (∀ k : V, k ∉ I.customers → sol.y k = 0) := by rfl

/-- Generalized Dantzig–Fulkerson–Johnson subtour elimination constraints on customer subsets. -/
def StopInstance.SatisfiesSubtourElim (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  ∀ U ⊆ I.customers, ∀ k ∈ U, ∑ i ∈ U, ∑ j ∈ U, sol.x (i, j) ≤ ∑ i ∈ U, sol.y i - sol.y k
lemma StopInstance.satisfiesSubtourElim_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesSubtourElim sol =
      ∀ U ⊆ I.customers, ∀ k ∈ U, ∑ i ∈ U, ∑ j ∈ U, sol.x (i, j) ≤ ∑ i ∈ U, sol.y i - sol.y k := by
  rfl
@[simp, grind =] theorem StopInstance.satisfiesSubtourElim_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.SatisfiesSubtourElim sol ↔
      ∀ U ⊆ I.customers, ∀ k ∈ U, ∑ i ∈ U, ∑ j ∈ U, sol.x (i, j) ≤ ∑ i ∈ U, sol.y i - sol.y k := by
  rfl

/-- Combinatorial integer route-flow conditions (degree, integrality, boundary, and SECs). -/
def StopInstance.IsIntegerRouteFlow (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  I.SatisfiesStartEnd sol ∧ I.SatisfiesConnectivity sol ∧ I.SatisfiesIntDomains sol ∧
    I.SatisfiesDepotBoundary sol ∧ I.SatisfiesSubtourElim sol
lemma StopInstance.isIntegerRouteFlow_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.IsIntegerRouteFlow sol = (I.SatisfiesStartEnd sol ∧ I.SatisfiesConnectivity sol ∧
      I.SatisfiesIntDomains sol ∧ I.SatisfiesDepotBoundary sol ∧ I.SatisfiesSubtourElim sol) := by
  rfl
@[simp, grind =] theorem StopInstance.isIntegerRouteFlow_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.IsIntegerRouteFlow sol ↔
      I.SatisfiesStartEnd sol ∧ I.SatisfiesConnectivity sol ∧ I.SatisfiesIntDomains sol ∧
        I.SatisfiesDepotBoundary sol ∧ I.SatisfiesSubtourElim sol := by rfl

/-- Literal chance-relaxed first-stage constraints $\mathscr{F}$ prior to depot-boundary and
subtour-elimination constraints. -/
def StopInstance.IsLiteralRelaxedFirstStage (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  I.SatisfiesStartEnd sol ∧ I.SatisfiesConnectivity sol ∧ I.SatisfiesFlowBalance sol ∧
    I.SatisfiesFlowUB sol ∧ I.SatisfiesFlowLB sol ∧ I.SatisfiesDepotFlow sol ∧
    I.SatisfiesIntDomains sol
lemma StopInstance.isLiteralRelaxedFirstStage_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.IsLiteralRelaxedFirstStage sol =
      (I.SatisfiesStartEnd sol ∧ I.SatisfiesConnectivity sol ∧ I.SatisfiesFlowBalance sol ∧
        I.SatisfiesFlowUB sol ∧ I.SatisfiesFlowLB sol ∧ I.SatisfiesDepotFlow sol ∧
        I.SatisfiesIntDomains sol) := by rfl
@[simp, grind =] theorem StopInstance.isLiteralRelaxedFirstStage_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.IsLiteralRelaxedFirstStage sol ↔
      I.SatisfiesStartEnd sol ∧ I.SatisfiesConnectivity sol ∧ I.SatisfiesFlowBalance sol ∧
        I.SatisfiesFlowUB sol ∧ I.SatisfiesFlowLB sol ∧ I.SatisfiesDepotFlow sol ∧
        I.SatisfiesIntDomains sol := by rfl

/-- Chance-relaxed integer first-stage formulation $\mathscr{F}$ with depot boundary and SECs. -/
def StopInstance.IsRelaxedFirstStage (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  I.IsLiteralRelaxedFirstStage sol ∧ I.SatisfiesDepotBoundary sol ∧ I.SatisfiesSubtourElim sol
lemma StopInstance.isRelaxedFirstStage_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.IsRelaxedFirstStage sol = (I.IsLiteralRelaxedFirstStage sol ∧ I.SatisfiesDepotBoundary sol ∧
      I.SatisfiesSubtourElim sol) := by rfl
@[simp, grind =] theorem StopInstance.isRelaxedFirstStage_iff (I : StopInstance V)
    (sol : FirstStageVars V) : I.IsRelaxedFirstStage sol ↔
      I.IsLiteralRelaxedFirstStage sol ∧ I.SatisfiesDepotBoundary sol ∧
        I.SatisfiesSubtourElim sol := by rfl

/-- Extract `IsLiteralRelaxedFirstStage` from `IsRelaxedFirstStage`. -/
theorem StopInstance.IsRelaxedFirstStage.isLiteralRelaxedFirstStage {I : StopInstance V}
    {sol : FirstStageVars V} (h : I.IsRelaxedFirstStage sol) :
    I.IsLiteralRelaxedFirstStage sol := h.1
/-- Every chance-relaxed first-stage solution defines an integer route flow. -/
theorem StopInstance.IsRelaxedFirstStage.isIntegerRouteFlow {I : StopInstance V}
    {sol : FirstStageVars V} (h : I.IsRelaxedFirstStage sol) : I.IsIntegerRouteFlow sol :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.2.2.2.2, h.2.1, h.2.2⟩

/-! ### Section 2: Reliability Lower Bound and Automatic Subtour Elimination -/

private lemma z_eq_zero_of_x_eq_zero {I : StopInstance V} {sol : FirstStageVars V}
    (hub : I.SatisfiesFlowUB sol) (hz0 : ∀ e ∈ fullArcFinset V, 0 ≤ sol.z e)
    {e : V × V} (he : e ∈ fullArcFinset V) (hx : sol.x e = 0) : sol.z e = 0 :=
  le_antisymm (by simpa [hx] using hub e he) (hz0 e he)

private lemma zero_outside_of_sum_subset_eq {α : Type*} {S T : Finset α}
    {f : α → ℝ} (hsub : S ⊆ T) (h0 : ∀ a ∈ T, 0 ≤ f a) (heq : ∑ a ∈ S, f a = ∑ a ∈ T, f a)
    {a : α} (haT : a ∈ T) (haS : a ∉ S) : f a = 0 := by
  classical
  have hdiff : ∑ x ∈ T \ S, f x = 0 := by linarith [Finset.sum_sdiff hsub (f := f)]
  exact le_antisymm ((Finset.single_le_sum (fun x hx ↦ h0 x (Finset.mem_sdiff.mp hx).1)
    (Finset.mem_sdiff.mpr ⟨haT, haS⟩)).trans hdiff.le) (h0 a haT)

private lemma z_succ_of_customer_step {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsLiteralRelaxedFirstStage sol) {u k v : V} (hk : k ∈ I.customers)
    (huk : u ≠ k) (hkv : k ≠ v) (hx_in : sol.x (u, k) = 1) (hx_out : sol.x (k, v) = 1) :
    sol.z (k, v) = sol.z (u, k) + I.μ k v := by
  rcases hsol with ⟨_, hconn, hfb, hub, _, _, hy_dom, hx_dom, hz0, _⟩
  have hkc := I.mem_customers_iff.mp hk
  have hy_le : sol.y k ≤ 1 := by rcases hy_dom k hk with h | h <;> linarith
  have hin_mem : (u, k) ∈ (fullArcFinset V).filter (·.2 = k) := by simp [huk]
  have hout_mem : (k, v) ∈ (fullArcFinset V).filter (·.1 = k) := by simp [hkv]
  have hin0 : ∀ e ∈ (fullArcFinset V).filter (·.2 = k), 0 ≤ sol.x e := fun e he ↦ by
    rcases hx_dom e (Finset.mem_of_mem_filter e he) (fun h ↦
      hkc.2 ((Finset.mem_filter.mp he).2 ▸ congrArg Prod.snd h)) with h | h <;> linarith
  have hout0 : ∀ e ∈ (fullArcFinset V).filter (·.1 = k), 0 ≤ sol.x e := fun e he ↦ by
    rcases hx_dom e (Finset.mem_of_mem_filter e he) (fun h ↦
      hkc.1 ((Finset.mem_filter.mp he).2 ▸ congrArg Prod.fst h)) with h | h <;> linarith
  have hin_z : ∀ e ∈ ((fullArcFinset V).filter (·.2 = k)).erase (u, k), sol.x e = 0 := fun e he ↦ by
    have hsum := (hconn k hk).1; rw [← Finset.add_sum_erase _ _ hin_mem, hx_in] at hsum
    linarith [Finset.single_le_sum (fun a ha ↦ hin0 a (Finset.mem_of_mem_erase ha)) he,
      hin0 e (Finset.mem_of_mem_erase he)]
  have hout_z : ∀ e ∈ ((fullArcFinset V).filter (·.1 = k)).erase (k, v), sol.x e = 0 :=
    fun e he ↦ by
      have hsum := (hconn k hk).2; rw [← Finset.add_sum_erase _ _ hout_mem, hx_out] at hsum
      linarith [Finset.single_le_sum (fun a ha ↦ hout0 a (Finset.mem_of_mem_erase ha)) he,
        hout0 e (Finset.mem_of_mem_erase he)]
  have hzin : ∑ e ∈ (fullArcFinset V).filter (·.2 = k), sol.z e = sol.z (u, k) := by
    rw [← Finset.add_sum_erase _ _ hin_mem, Finset.sum_eq_zero fun e he ↦
      z_eq_zero_of_x_eq_zero hub hz0 (Finset.mem_of_mem_filter e (Finset.mem_of_mem_erase he))
        (hin_z e he), add_zero]
  have hzout : ∑ e ∈ (fullArcFinset V).filter (·.1 = k), sol.z e = sol.z (k, v) := by
    rw [← Finset.add_sum_erase _ _ hout_mem, Finset.sum_eq_zero fun e he ↦
      z_eq_zero_of_x_eq_zero hub hz0 (Finset.mem_of_mem_filter e (Finset.mem_of_mem_erase he))
        (hout_z e he), add_zero]
  have hμout : ∑ e ∈ (fullArcFinset V).filter (·.1 = k), I.μ e.1 e.2 * sol.x e = I.μ k v := by
    rw [← Finset.add_sum_erase _ _ hout_mem, hx_out, mul_one,
      Finset.sum_eq_zero fun e he ↦ by rw [hout_z e he, mul_zero], add_zero]
  linarith [hfb k hk]

private lemma z_prefix_eq_sum_of_customers {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsLiteralRelaxedFirstStage sol) :
    ∀ (l : List V) (c : V), (I.source :: (l ++ [c])).Nodup →
      (∀ k ∈ l, k ∈ I.customers) → c ∈ I.customers →
      (∀ e ∈ arcList (I.source :: (l ++ [c])), sol.x e = 1) →
      sol.z ((I.source :: l).getLast (List.cons_ne_nil _ _), c) =
        ((arcList (I.source :: (l ++ [c]))).map fun e ↦ I.μ e.1 e.2).sum := by
  intro l; induction l using List.reverseRecOn with
  | nil => intro c _ _ hc hx; simp [hsol.2.2.2.2.2.1 c hc, hx (I.source, c) (by simp)]
  | append_singleton l' b ih =>
    intro c hnd hl hc hx
    have hb : b ∈ I.customers := hl b (by simp)
    have hp_eq : I.source :: ((l' ++ [b]) ++ [c]) = (I.source :: (l' ++ [b])) ++ [c] := by
      simp [List.append_assoc]
    have hp_ne : I.source :: (l' ++ [b]) ≠ [] := List.cons_ne_nil _ _
    have hp_last : (I.source :: (l' ++ [b])).getLast hp_ne = b := by
      rw [List.getLast_cons (by simp), List.getLast_append_singleton]
    have harc_split : arcList (I.source :: ((l' ++ [b]) ++ [c])) =
        arcList (I.source :: (l' ++ [b])) ++ [(b, c)] := by
      rw [hp_eq, arcList_append hp_ne (List.cons_ne_nil c []), hp_last]; simp
    have hnd_init : (I.source :: (l' ++ [b])).Nodup := (List.nodup_append.mp (hp_eq ▸ hnd)).1
    have hx_init : ∀ e ∈ arcList (I.source :: (l' ++ [b])), sol.x e = 1 := fun e he ↦
      hx e (by rw [harc_split]; exact List.mem_append_left _ he)
    let a : V := (I.source :: l').getLast (List.cons_ne_nil _ _)
    have ha_eq : I.source :: (l' ++ [b]) = (I.source :: l') ++ [b] := by simp
    have harc_ab : arcList (I.source :: (l' ++ [b])) = arcList (I.source :: l') ++ [(a, b)] := by
      rw [ha_eq, arcList_append (List.cons_ne_nil _ _) (List.cons_ne_nil b [])]; simp [a]
    have hab_ne : a ≠ b := fun h ↦ (List.nodup_append.mp (ha_eq ▸ hnd_init)).2.2 a
      (List.getLast_mem _) b (List.mem_singleton_self b) h
    have hbc_ne : b ≠ c := fun h ↦ (List.nodup_append.mp (hp_eq ▸ hnd)).2.2 b (by simp) c
      (List.mem_singleton_self c) h
    rw [hp_last, z_succ_of_customer_step hsol hb hab_ne hbc_ne
      (hx_init (a, b) (by rw [harc_ab]; simp)) (hx (b, c) (by rw [harc_split]; simp)),
      ih b hnd_init (fun k hk ↦ hl k (List.mem_append_left _ hk)) hb hx_init, harc_split]
    simp

/-- Every non-empty route supported by a literal chance-relaxed first-stage solution has expected
travel time at most `Tmax`. -/
theorem StopInstance.routeMean_le_of_literalRelaxedFirstStage {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsLiteralRelaxedFirstStage sol) {r : List V}
    (hr : I.IsNonEmptyRoute r) (hx : ∀ e ∈ arcFinset r, sol.x e = 1) :
    I.routeMean r ≤ I.Tmax := by
  obtain ⟨hr_route, hw_ne⟩ := I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr
  set w : List V := Digraph.pathInterior r
  let l : List V := w.dropLast; let c : V := w.getLast hw_ne
  have hr_eq : r = (I.source :: (l ++ [c])) ++ [I.sink] := by
    simpa [w, l, c, List.dropLast_append_getLast hw_ne, List.append_assoc] using
      hr_route.eq_cons_pathInterior_concat
  have hw_cust : ∀ k ∈ w, k ∈ I.customers := fun k hk ↦ I.customerFinset_subset_customers r
    (by rw [I.customerFinset_isRoute hr_route, mem_nodeFinset_iff]; exact hk)
  have hc : c ∈ I.customers := hw_cust c (List.getLast_mem hw_ne)
  have hl : ∀ k ∈ l, k ∈ I.customers := fun k hk ↦ hw_cust k (List.mem_of_mem_dropLast hk)
  have hnd_r : r.Nodup := hr_route.nodup
  have hnd_p : (I.source :: (l ++ [c])).Nodup := (List.nodup_append.mp (hr_eq ▸ hnd_r)).1
  have hp_ne : I.source :: (l ++ [c]) ≠ [] := List.cons_ne_nil _ _
  have hp_last : (I.source :: (l ++ [c])).getLast hp_ne = c := by
    rw [List.getLast_cons (by simp), List.getLast_append_singleton]
  have harc_r : arcList r = arcList (I.source :: (l ++ [c])) ++ [(c, I.sink)] := by
    conv_lhs => rw [hr_eq]
    rw [arcList_append hp_ne (List.cons_ne_nil I.sink []), hp_last]; simp
  have hx_p : ∀ e ∈ arcList (I.source :: (l ++ [c])), sol.x e = 1 := fun e he ↦
    hx e (mem_arcFinset_iff.mpr (by rw [harc_r]; exact List.mem_append_left _ he))
  have hz_eq := z_prefix_eq_sum_of_customers hsol l c hnd_p hl hc hx_p
  let a : V := (I.source :: l).getLast (List.cons_ne_nil _ _)
  have hac_arc : (a, c) ∈ arcList (I.source :: (l ++ [c])) := by
    have ha_eq : I.source :: (l ++ [c]) = (I.source :: l) ++ [c] := by simp
    rw [ha_eq, arcList_append (List.cons_ne_nil _ _) (List.cons_ne_nil c [])]; simp [a]
  have hub_ac := hsol.2.2.2.1 (a, c) (arcFinset_subset_fullArcFinset hnd_p
    (mem_arcFinset_iff.mpr hac_arc))
  rw [hx_p (a, c) hac_arc, mul_one] at hub_ac
  rw [I.routeMean_eq_list_sum hnd_r, harc_r, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith [hz_eq]

/-- Gavish–Graves flow-balance and upper-bound constraints guarantee reliability at least `1 / 2`
for every non-empty route supported by a literal chance-relaxed integer solution. -/
theorem StopInstance.routeReliability_ge_half_of_literalRelaxedFirstStage {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsLiteralRelaxedFirstStage sol) {r : List V}
    (hr : I.IsNonEmptyRoute r) (hx : ∀ e ∈ arcFinset r, sol.x e = 1) :
    1 / 2 ≤ I.routeReliability r :=
  (I.half_le_routeReliability_iff_routeMean_le r).mpr
    (I.routeMean_le_of_literalRelaxedFirstStage hsol hr hx)

/-- Positive expected travel times on all customer arcs automatically imply the generalized
subtour elimination constraints for any literal chance-relaxed solution satisfying depot boundary
conditions. -/
theorem StopInstance.satisfiesSubtourElim_of_pos_customer_mean {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsLiteralRelaxedFirstStage sol)
    (hbnd : I.SatisfiesDepotBoundary sol) (hpos : ∀ e ∈ I.customerArcFinset, 0 < I.μ e.1 e.2) :
    I.SatisfiesSubtourElim sol := by
  rcases hsol with ⟨_, hconn, hfb, hub, _, _, hy_dom, hx_dom, hz0, _⟩
  intro U hU k₀ hk₀
  let E : Finset (V × V) := (fullArcFinset V).filter fun e ↦ e.1 ∈ U ∧ e.2 ∈ U
  have hsum_x : ∑ i ∈ U, ∑ j ∈ U, sol.x (i, j) = ∑ e ∈ E, sol.x e := by
    rw [← Finset.sum_product']; symm
    refine Finset.sum_subset (fun e he ↦ Finset.mem_product.mpr (Finset.mem_filter.mp he).2)
      fun ⟨a, b⟩ hab hnot ↦ ?_
    by_cases hne : a = b
    · subst hne; exact (hbnd.1 a).2.2
    · exact absurd (Finset.mem_filter.mpr
        ⟨mem_fullArcFinset_iff.mpr hne, Finset.mem_product.mp hab⟩) hnot
  have hx_zo : ∀ e ∈ E, sol.x e = 0 ∨ sol.x e = 1 := fun e he ↦
    hx_dom e (Finset.mem_of_mem_filter e he) fun h ↦
      (I.mem_customers_iff.mp (hU (Finset.mem_filter.mp he).2.1)).1 (congrArg Prod.fst h)
  have hx0 : ∀ k ∈ U, ∀ e ∈ fullArcFinset V, e.1 = k ∨ e.2 = k → 0 ≤ sol.x e := fun k hk e he h ↦ by
    rcases hx_dom e he (fun hss ↦ h.elim
      (fun h1 ↦ (I.mem_customers_iff.mp (hU hk)).1 (h1 ▸ congrArg Prod.fst hss))
      (fun h2 ↦ (I.mem_customers_iff.mp (hU hk)).2 (h2 ▸ congrArg Prod.snd hss))) with h | h <;>
      linarith
  have hsub1 : ∀ k, E.filter (·.1 = k) ⊆ (fullArcFinset V).filter (·.1 = k) := fun k e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter e (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩
  have hsub2 : ∀ k, E.filter (·.2 = k) ⊆ (fullArcFinset V).filter (·.2 = k) := fun k e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter e (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩
  have hfib1 : ∀ f : V × V → ℝ, ∑ k ∈ U, ∑ e ∈ E.filter (·.1 = k), f e = ∑ e ∈ E, f e :=
    fun f ↦ Finset.sum_fiberwise_of_maps_to (fun e he ↦ (Finset.mem_filter.mp he).2.1) f
  have hfib2 : ∀ f : V × V → ℝ, ∑ k ∈ U, ∑ e ∈ E.filter (·.2 = k), f e = ∑ e ∈ E, f e :=
    fun f ↦ Finset.sum_fiberwise_of_maps_to (fun e he ↦ (Finset.mem_filter.mp he).2.2) f
  have hout_le : ∀ k ∈ U, ∑ e ∈ E.filter (·.1 = k), sol.x e ≤ sol.y k := fun k hk ↦
    (hconn k (hU hk)).2 ▸ Finset.sum_le_sum_of_subset_of_nonneg (hsub1 k)
      fun e he _ ↦ hx0 k hk e (Finset.mem_of_mem_filter e he) (.inl (Finset.mem_filter.mp he).2)
  have hin_le : ∀ k ∈ U, ∑ e ∈ E.filter (·.2 = k), sol.x e ≤ sol.y k := fun k hk ↦
    (hconn k (hU hk)).1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (hsub2 k)
      fun e he _ ↦ hx0 k hk e (Finset.mem_of_mem_filter e he) (.inr (Finset.mem_filter.mp he).2)
  have hle_tot : ∑ e ∈ E, sol.x e ≤ ∑ k ∈ U, sol.y k := by
    rw [← hfib1]; exact Finset.sum_le_sum hout_le
  by_contra hgt; push Not at hgt; rw [hsum_x] at hgt
  have hy_k0 : sol.y k₀ = 1 := (hy_dom k₀ (hU hk₀)).resolve_left fun h0 ↦ by linarith
  have heq_tot : ∑ e ∈ E, sol.x e = ∑ k ∈ U, sol.y k := by
    have hxE : ∑ e ∈ E, sol.x e = ((E.filter fun e ↦ sol.x e = 1).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun e he ↦ by rcases hx_zo e he with h | h <;> simp [h]
    have hyU : ∑ i ∈ U, sol.y i = ((U.filter fun i ↦ sol.y i = 1).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i hi ↦ by rcases hy_dom i (hU hi) with h | h <;> simp [h]
    rw [hxE, hyU] at hgt hle_tot ⊢; rw [hy_k0] at hgt
    have hge1 : 1 ≤ (U.filter fun i ↦ sol.y i = 1).card :=
      Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hy_k0⟩⟩
    have hlt_n := Nat.cast_lt.mp (by rwa [Nat.cast_sub hge1, Nat.cast_one] :
      (((U.filter fun i ↦ sol.y i = 1).card - 1 : ℕ) : ℝ) < (E.filter fun e ↦ sol.x e = 1).card)
    have hle_n := Nat.cast_le.mp hle_tot
    exact congrArg Nat.cast (by omega)
  have hout_eq := (Finset.sum_eq_sum_iff_of_le hout_le).mp (by rw [hfib1, heq_tot])
  have hin_eq := (Finset.sum_eq_sum_iff_of_le hin_le).mp (by rw [hfib2, heq_tot])
  have hz1 : ∑ k ∈ U, ∑ e ∈ (fullArcFinset V).filter (·.1 = k), sol.z e = ∑ e ∈ E, sol.z e := by
    rw [← hfib1]; refine Finset.sum_congr rfl fun k hk ↦
      (Finset.sum_subset (hsub1 k) fun e he hnot ↦ z_eq_zero_of_x_eq_zero hub hz0
        (Finset.mem_of_mem_filter e he) (zero_outside_of_sum_subset_eq (hsub1 k)
          (fun a ha ↦ hx0 k hk a (Finset.mem_of_mem_filter a ha) (.inl (Finset.mem_filter.mp ha).2))
          ((hout_eq k hk).trans (hconn k (hU hk)).2.symm) he hnot)).symm
  have hz2 : ∑ k ∈ U, ∑ e ∈ (fullArcFinset V).filter (·.2 = k), sol.z e = ∑ e ∈ E, sol.z e := by
    rw [← hfib2]; refine Finset.sum_congr rfl fun k hk ↦
      (Finset.sum_subset (hsub2 k) fun e he hnot ↦ z_eq_zero_of_x_eq_zero hub hz0
        (Finset.mem_of_mem_filter e he) (zero_outside_of_sum_subset_eq (hsub2 k)
          (fun a ha ↦ hx0 k hk a (Finset.mem_of_mem_filter a ha) (.inr (Finset.mem_filter.mp ha).2))
          ((hin_eq k hk).trans (hconn k (hU hk)).1.symm) he hnot)).symm
  have hμs : ∑ k ∈ U, ∑ e ∈ (fullArcFinset V).filter (·.1 = k), I.μ e.1 e.2 * sol.x e =
      ∑ e ∈ E, I.μ e.1 e.2 * sol.x e := by
    rw [← hfib1]; refine Finset.sum_congr rfl fun k hk ↦
      (Finset.sum_subset (hsub1 k) fun e he hnot ↦ by
        rw [zero_outside_of_sum_subset_eq (hsub1 k)
          (fun a ha ↦ hx0 k hk a (Finset.mem_of_mem_filter a ha) (.inl (Finset.mem_filter.mp ha).2))
          ((hout_eq k hk).trans (hconn k (hU hk)).2.symm) he hnot, mul_zero]).symm
  have hbal : ∑ e ∈ E, I.μ e.1 e.2 * sol.x e = 0 := by
    have hs := Finset.sum_congr rfl fun k hk ↦ hfb k (hU hk)
    rw [Finset.sum_sub_distrib, hz1, hz2, sub_self, hμs] at hs; exact hs.symm
  obtain ⟨e₀, he₀, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hout_eq k₀ hk₀, hy_k0]; norm_num : ∑ e ∈ E.filter (·.1 = k₀), sol.x e ≠ 0)
  have he₀E := (Finset.mem_filter.mp he₀).1
  have hpos_e : ∀ e ∈ E, 0 < I.μ e.1 e.2 := fun e he ↦ by
    obtain ⟨hef, he1, he2⟩ := Finset.mem_filter.mp he
    exact hpos e (I.mem_customerArcFinset_iff.mpr ⟨mem_fullArcFinset_iff.mp hef,
      (I.mem_customers_iff.mp (hU he1)).1, (I.mem_customers_iff.mp (hU he1)).2,
      (I.mem_customers_iff.mp (hU he2)).1, (I.mem_customers_iff.mp (hU he2)).2⟩)
  have hpos_tot : 0 < ∑ e ∈ E, I.μ e.1 e.2 * sol.x e :=
    Finset.sum_pos' (fun e he ↦ by
      rcases hx_zo e he with h | h <;> [simp [h]; simpa [h] using (hpos_e e he).le])
      ⟨e₀, he₀E, by simpa [(hx_zo e₀ he₀E).resolve_left hne0] using hpos_e e₀ he₀E⟩
  linarith

end Constraints

/-! ### Section 3: Active Route Set and First-Stage Feasibility -/

private def allNodupLists (V : Type*) [Fintype V] [DecidableEq V] : Finset (List V) :=
  ((Finset.range (Fintype.card V + 1)).biUnion fun l ↦
    (Finset.univ : Finset (Fin l → V)).image fun f ↦ (List.finRange l).map f).filter List.Nodup

private lemma mem_allNodupLists_iff {V : Type*} [Fintype V] [DecidableEq V] {r : List V} :
    r ∈ allNodupLists V ↔ r.Nodup := by
  simp only [allNodupLists, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hnd
  exact ⟨r.length, Nat.lt_succ_of_le hnd.length_le_card, fun i ↦ r[i.1]'i.2,
    List.ext_getElem (by simp) fun i _ _ ↦ by simp⟩

section ActiveRoutes
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set $\mathcal{R}(x)$ of active non-empty routes in a first-stage solution. -/
noncomputable def StopInstance.activeRoutes (I : StopInstance V) (sol : FirstStageVars V) :
    Finset (List V) :=
  @Finset.filter (List V) (fun r ↦ I.IsNonEmptyRoute r ∧ ∀ e ∈ arcFinset r, sol.x e = 1)
    (fun _ ↦ Classical.propDecidable _) (allNodupLists V)

/-- Membership characterization for `StopInstance.activeRoutes`. -/
@[simp, grind =] theorem StopInstance.mem_activeRoutes_iff (I : StopInstance V)
    (sol : FirstStageVars V) {r : List V} :
    r ∈ I.activeRoutes sol ↔ I.IsNonEmptyRoute r ∧ ∀ e ∈ arcFinset r, sol.x e = 1 := by
  change r ∈ @Finset.filter _ _ (fun _ ↦ Classical.propDecidable _) (allNodupLists V) ↔ _
  rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _), mem_allNodupLists_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(I.isNonEmptyRoute_iff.mp h.1).1.nodup, h⟩⟩

/-- First-stage recourse objective $\mathcal{Q}(x) = \sum_{r \in \mathcal{R}(x)} \mathcal{Q}(r)$. -/
noncomputable def StopInstance.firstStageRecourse (I : StopInstance V)
    (sol : FirstStageVars V) : ℝ := I.solutionRecourse (I.activeRoutes sol)
lemma StopInstance.firstStageRecourse_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.firstStageRecourse sol = I.solutionRecourse (I.activeRoutes sol) := by rfl
/-- Nonnegativity of the first-stage recourse objective. -/
theorem StopInstance.firstStageRecourse_nonneg (I : StopInstance V) (sol : FirstStageVars V) :
    0 ≤ I.firstStageRecourse sol := I.solutionRecourse_nonneg _

/-- Route chance constraints requiring every active route to have reliability at least `I.α`. -/
def StopInstance.SatisfiesChanceConstraints (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  ∀ r ∈ I.activeRoutes sol, I.IsFeasibleRoute r
lemma StopInstance.satisfiesChanceConstraints_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesChanceConstraints sol = ∀ r ∈ I.activeRoutes sol, I.IsFeasibleRoute r := by rfl
@[simp, grind =] theorem StopInstance.satisfiesChanceConstraints_iff (I : StopInstance V)
    (sol : FirstStageVars V) :
    I.SatisfiesChanceConstraints sol ↔ ∀ r ∈ I.activeRoutes sol, I.IsFeasibleRoute r := by rfl

/-- Full first-stage feasibility combining the linear formulation $\mathscr{F}$ and chance
constraints. -/
def StopInstance.IsFeasibleFirstStage (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  I.IsRelaxedFirstStage sol ∧ I.SatisfiesChanceConstraints sol
lemma StopInstance.isFeasibleFirstStage_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.IsFeasibleFirstStage sol =
      (I.IsRelaxedFirstStage sol ∧ I.SatisfiesChanceConstraints sol) := by rfl
@[simp, grind =] theorem StopInstance.isFeasibleFirstStage_iff (I : StopInstance V)
    (sol : FirstStageVars V) :
    I.IsFeasibleFirstStage sol ↔ I.IsRelaxedFirstStage sol ∧ I.SatisfiesChanceConstraints sol := by
  rfl

/-- Extract `IsRelaxedFirstStage` from `IsFeasibleFirstStage`. -/
theorem StopInstance.IsFeasibleFirstStage.isRelaxedFirstStage {I : StopInstance V}
    {sol : FirstStageVars V} (h : I.IsFeasibleFirstStage sol) : I.IsRelaxedFirstStage sol := h.1
/-- Extract `IsIntegerRouteFlow` from `IsFeasibleFirstStage`. -/
theorem StopInstance.IsFeasibleFirstStage.isIntegerRouteFlow {I : StopInstance V}
    {sol : FirstStageVars V} (h : I.IsFeasibleFirstStage sol) : I.IsIntegerRouteFlow sol :=
  h.1.isIntegerRouteFlow
/-- Extract `SatisfiesChanceConstraints` from `IsFeasibleFirstStage`. -/
theorem StopInstance.IsFeasibleFirstStage.satisfiesChanceConstraints {I : StopInstance V}
    {sol : FirstStageVars V} (h : I.IsFeasibleFirstStage sol) :
    I.SatisfiesChanceConstraints sol := h.2

/-- Every active route of a chance-relaxed first-stage solution has mean at most `Tmax`. -/
theorem StopInstance.routeMean_le_of_relaxedFirstStage {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol) {r : List V}
    (hr : r ∈ I.activeRoutes sol) : I.routeMean r ≤ I.Tmax :=
  I.routeMean_le_of_literalRelaxedFirstStage hsol.1 ((I.mem_activeRoutes_iff sol).mp hr).1
    ((I.mem_activeRoutes_iff sol).mp hr).2

/-- Every active route of a chance-relaxed first-stage solution has reliability at least `1 / 2`. -/
theorem StopInstance.routeReliability_ge_half_of_relaxedFirstStage {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol) {r : List V}
    (hr : r ∈ I.activeRoutes sol) : 1 / 2 ≤ I.routeReliability r :=
  I.routeReliability_ge_half_of_literalRelaxedFirstStage hsol.1
    ((I.mem_activeRoutes_iff sol).mp hr).1
    ((I.mem_activeRoutes_iff sol).mp hr).2


end ActiveRoutes

end Papers.arxiv_2608_29119

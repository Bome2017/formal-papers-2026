module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Garbelli, "Data-Driven Stochastic
   VRP: Integration of Forecast Duration into Optimization for Utility Workforce Management",
   arXiv:2601.07514 (v1), https://arxiv.org/abs/2601.07514. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2601_07514.Defs

/-!
# Split-Depot Indexing, Route Timing Geometry, and Risk Buffers

Route walk geometry, deterministic and stochastic route durations, active vs. time-windowed
completion times, sub-Gaussian and conformal risk buffers, and chance-constrained feasibility
predicates for `arXiv:2601.07514v1`.

## Main declarations

- `Papers.arxiv_2601_07514.card_depotVertex`, `Papers.arxiv_2601_07514.depotVertexFinEquiv`:
  split-depot cardinality `|N| + 2` and canonical equivalence with `Fin (n + 2)`.
- `Papers.arxiv_2601_07514.routeVertices`, `Papers.arxiv_2601_07514.routeArcs`,
  `Papers.arxiv_2601_07514.routeTravelTime`, `Papers.arxiv_2601_07514.routeTravelCost`,
  `Papers.arxiv_2601_07514.routeMeanService`,
  `Papers.arxiv_2601_07514.routeDeterministicDuration`,
  `Papers.arxiv_2601_07514.stochasticRouteDuration`:
  route walk geometry and deterministic/stochastic travel and service totals.
- `Papers.arxiv_2601_07514.activeEndTime`, `Papers.arxiv_2601_07514.windowedEndTime`,
  `Papers.arxiv_2601_07514.IsRouteNoWait`:
  waiting-free vs. time-window-clamped route completion times.
- `Papers.arxiv_2601_07514.routeProxyVariance`,
  `Papers.arxiv_2601_07514.subgaussianRouteBuffer`,
  `Papers.arxiv_2601_07514.conformalRouteBuffer`,
  `Papers.arxiv_2601_07514.IsRouteChanceFeasible`,
  `Papers.arxiv_2601_07514.IsFleetChanceFeasible`,
  `Papers.arxiv_2601_07514.TracksRouteFamily`,
  `Papers.arxiv_2601_07514.IsFeasibleStochCVRPTW`,
  `Papers.arxiv_2601_07514.IsFeasibleCapacitatedStochCVRPTW`:
  sub-Gaussian and conformal route buffers and full chance-constrained CVRPTW feasibility.
-/

public section

namespace Papers.arxiv_2601_07514

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-! ### Split-depot cardinality and `Fin (n + 2)` equivalence -/

/-- Cardinality of the split-depot vertex set is `|N| + 2`. -/
@[simp]
theorem card_depotVertex {N : Type*} [Fintype N] :
    Fintype.card (DepotVertex N) = Fintype.card N + 2 := by
  rw [Fintype.card_congr (depotVertexSumEquiv N)]
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

/-- Canonical bijection between `DepotVertex (Fin n)` and `Fin (n + 2)` mapping `startDepot ↦ 0`,
`customer i ↦ i + 1`, and `endDepot ↦ n + 1`. -/
def depotVertexFinEquiv (n : ℕ) : DepotVertex (Fin n) ≃ Fin (n + 2) where
  toFun
    | .startDepot => 0
    | .customer i => i.castSucc.succ
    | .endDepot => Fin.last (n + 1)
  invFun v :=
    if h0 : v = 0 then .startDepot
    else if hlast : v = Fin.last (n + 1) then .endDepot
    else
      .customer ⟨v.val - 1, by
        have hv0 : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
        have hvl : v.val < n + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ v.isLt) fun h ↦
          hlast (Fin.ext h)
        omega⟩
  left_inv v := by
    cases v with
    | startDepot => simp
    | customer i => simp [Fin.ext_iff, i.isLt.ne]
    | endDepot => simp [Fin.ext_iff]
  right_inv v := by
    by_cases h0 : v = 0
    · subst h0; rfl
    · by_cases hl : v = Fin.last (n + 1)
      · subst hl; simp [h0]
      · simp only [h0, hl, ↓reduceDIte]
        ext
        have hv0 : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega

@[simp]
theorem depotVertexFinEquiv_startDepot (n : ℕ) :
    depotVertexFinEquiv n .startDepot = 0 := by rfl

@[simp]
theorem depotVertexFinEquiv_customer (n : ℕ) (i : Fin n) :
    depotVertexFinEquiv n (.customer i) = i.castSucc.succ := by rfl

@[simp]
theorem depotVertexFinEquiv_endDepot (n : ℕ) :
    depotVertexFinEquiv n .endDepot = Fin.last (n + 1) := by rfl

@[simp]
theorem depotVertexFinEquiv_symm_zero (n : ℕ) :
    (depotVertexFinEquiv n).symm 0 = .startDepot := by
  exact (depotVertexFinEquiv n).symm_apply_eq.mpr rfl

@[simp]
theorem depotVertexFinEquiv_symm_last (n : ℕ) :
    (depotVertexFinEquiv n).symm (Fin.last (n + 1)) = .endDepot := by
  exact (depotVertexFinEquiv n).symm_apply_eq.mpr rfl

@[simp]
theorem depotVertexFinEquiv_symm_succ_castSucc (n : ℕ) (i : Fin n) :
    (depotVertexFinEquiv n).symm i.castSucc.succ = .customer i := by
  exact (depotVertexFinEquiv n).symm_apply_eq.mpr rfl

/-- Evaluation of `(depotVertexFinEquiv n).symm` at a vertex index `v : Fin (n + 2)`. -/
theorem depotVertexFinEquiv_symm_apply (n : ℕ) (v : Fin (n + 2)) :
    (depotVertexFinEquiv n).symm v =
      if h0 : v = 0 then .startDepot
      else if hlast : v = Fin.last (n + 1) then .endDepot
      else
        .customer ⟨v.val - 1, by
          have hv0 : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
          have hvl : v.val < n + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ v.isLt) fun h ↦
            hlast (Fin.ext h)
          omega⟩ := by
  rfl

/-! ### Customer route sequences, realized durations, and risk buffers -/

section RoutesAndBuffers

variable {N Ω : Type*}

/-- Complete sequence of vertices `0 :: (R.map customer) ++ [n + 1]` visited along customer list
`R`. -/
def routeVertices (R : List N) : List (DepotVertex N) :=
  .startDepot :: (R.map .customer ++ [.endDepot])

lemma routeVertices_def (R : List N) :
    routeVertices R = .startDepot :: (R.map .customer ++ [.endDepot]) := by rfl

@[simp]
theorem routeVertices_nil :
    routeVertices ([] : List N) = [.startDepot, .endDepot] := by rfl

@[simp]
theorem routeVertices_cons (i : N) (R : List N) :
    routeVertices (i :: R) = .startDepot :: .customer i :: (R.map .customer ++ [.endDepot]) := by
  rfl

/-- Ordered list of consecutive directed arcs traversed along `routeVertices R`. -/
def routeArcs (R : List N) : List (DepotVertex N × DepotVertex N) :=
  (routeVertices R).zip (routeVertices R).tail

lemma routeArcs_def (R : List N) :
    routeArcs R = (routeVertices R).zip (routeVertices R).tail := by rfl

@[simp]
theorem routeArcs_nil :
    routeArcs ([] : List N) = [(.startDepot, .endDepot)] := by rfl

/-- Auxiliary travel sum from current node `u` through remaining customer list `R` to `endDepot`. -/
def routeTravelFrom (w : DepotVertex N → DepotVertex N → ℝ) :
    DepotVertex N → List N → ℝ
  | u, [] => w u .endDepot
  | u, i :: rest => w u (.customer i) + routeTravelFrom w (.customer i) rest

@[simp]
theorem routeTravelFrom_nil (w : DepotVertex N → DepotVertex N → ℝ) (u : DepotVertex N) :
    routeTravelFrom w u [] = w u .endDepot := by rfl

@[simp]
theorem routeTravelFrom_cons (w : DepotVertex N → DepotVertex N → ℝ) (u : DepotVertex N)
    (i : N) (rest : List N) :
    routeTravelFrom w u (i :: rest) =
      w u (.customer i) + routeTravelFrom w (.customer i) rest := by rfl

/-- Total deterministic arc travel time `∑ (u, v) ∈ routeArcs R, t u v` along route `R`. -/
def routeTravelTime (t : DepotVertex N → DepotVertex N → ℝ) (R : List N) : ℝ :=
  ((routeArcs R).map fun e ↦ t e.1 e.2).sum

lemma routeTravelTime_def (t : DepotVertex N → DepotVertex N → ℝ) (R : List N) :
    routeTravelTime t R = ((routeArcs R).map fun e ↦ t e.1 e.2).sum := by rfl

/-- Equivalence of `routeTravelTime` with recursive traversal from `startDepot`. -/
theorem routeTravelTime_eq_routeTravelFrom (t : DepotVertex N → DepotVertex N → ℝ) (R : List N) :
    routeTravelTime t R = routeTravelFrom t .startDepot R := by
  unfold routeTravelTime routeArcs routeVertices
  suffices ∀ (u : DepotVertex N) (L : List N),
      (((u :: (L.map .customer ++ [.endDepot])).zip
        (L.map .customer ++ [.endDepot])).map fun e ↦ t e.1 e.2).sum =
        routeTravelFrom t u L by
    exact this .startDepot R
  intro u L
  induction L generalizing u with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.sum_cons,
      routeTravelFrom_cons]
    rw [ih (.customer i)]

@[simp]
theorem routeTravelTime_nil (t : DepotVertex N → DepotVertex N → ℝ) :
    routeTravelTime t [] = t .startDepot .endDepot := by
  simp [routeTravelTime_eq_routeTravelFrom]

/-- Total deterministic arc travel cost `∑ (u, v) ∈ routeArcs R, c u v` along route `R`. -/
def routeTravelCost (c : DepotVertex N → DepotVertex N → ℝ) (R : List N) : ℝ :=
  ((routeArcs R).map fun e ↦ c e.1 e.2).sum

lemma routeTravelCost_def (c : DepotVertex N → DepotVertex N → ℝ) (R : List N) :
    routeTravelCost c R = ((routeArcs R).map fun e ↦ c e.1 e.2).sum := by rfl

/-- Equivalence of `routeTravelCost` with recursive traversal from `startDepot`. -/
theorem routeTravelCost_eq_routeTravelFrom (c : DepotVertex N → DepotVertex N → ℝ) (R : List N) :
    routeTravelCost c R = routeTravelFrom c .startDepot R :=
  routeTravelTime_eq_routeTravelFrom c R

@[simp]
theorem routeTravelCost_nil (c : DepotVertex N → DepotVertex N → ℝ) :
    routeTravelCost c [] = c .startDepot .endDepot := by
  simp [routeTravelCost_eq_routeTravelFrom]

/-- Sum of predicted service durations `∑ i ∈ R, μ i` along customer sequence `R`. -/
def routeMeanService (μ : N → ℝ) (R : List N) : ℝ :=
  (R.map μ).sum

lemma routeMeanService_def (μ : N → ℝ) (R : List N) :
    routeMeanService μ R = (R.map μ).sum := by rfl

@[simp]
theorem routeMeanService_nil (μ : N → ℝ) : routeMeanService μ [] = 0 := by rfl

@[simp]
theorem routeMeanService_cons (μ : N → ℝ) (i : N) (R : List N) :
    routeMeanService μ (i :: R) = μ i + routeMeanService μ R := by
  simp [routeMeanService]

@[simp]
theorem routeMeanService_append (μ : N → ℝ) (R₁ R₂ : List N) :
    routeMeanService μ (R₁ ++ R₂) = routeMeanService μ R₁ + routeMeanService μ R₂ := by
  simp [routeMeanService]

/-- Deterministic route duration `∑ i ∈ R, μ i + ∑ (u, v) ∈ routeArcs R, t u v`. -/
def routeDeterministicDuration (μ : N → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (R : List N) : ℝ :=
  routeMeanService μ R + routeTravelTime t R

@[simp]
theorem routeDeterministicDuration_apply (μ : N → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (R : List N) :
    routeDeterministicDuration μ t R = routeMeanService μ R + routeTravelTime t R := by rfl

/-- Decomposed stochastic service duration `S i ω = μ i + ε i ω` combining point forecast `μ i`
and residual noise `ε i`. -/
def serviceDuration (μ : N → ℝ) (ε : N → Ω → ℝ) (i : N) (ω : Ω) : ℝ :=
  μ i + ε i ω

@[simp]
theorem serviceDuration_apply (μ : N → ℝ) (ε : N → Ω → ℝ) (i : N) (ω : Ω) :
    serviceDuration μ ε i ω = μ i + ε i ω := by rfl

/-- Sum of stochastic service durations `∑ i ∈ R, S i ω` along customer sequence `R`. -/
def routeServiceSum (S : N → Ω → ℝ) (R : List N) (ω : Ω) : ℝ :=
  (R.map fun i ↦ S i ω).sum

lemma routeServiceSum_def (S : N → Ω → ℝ) (R : List N) (ω : Ω) :
    routeServiceSum S R ω = (R.map fun i ↦ S i ω).sum := by rfl

@[simp]
theorem routeServiceSum_nil (S : N → Ω → ℝ) (ω : Ω) :
    routeServiceSum S [] ω = 0 := by rfl

@[simp]
theorem routeServiceSum_cons (S : N → Ω → ℝ) (i : N) (R : List N) (ω : Ω) :
    routeServiceSum S (i :: R) ω = S i ω + routeServiceSum S R ω := by
  simp [routeServiceSum]

/-- Realized active route duration `∑ i ∈ R, S i ω + routeTravelTime t R`. -/
def stochasticRouteDuration (S : N → Ω → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (R : List N) (ω : Ω) : ℝ :=
  routeServiceSum S R ω + routeTravelTime t R

@[simp]
theorem stochasticRouteDuration_apply (S : N → Ω → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (R : List N) (ω : Ω) :
    stochasticRouteDuration S t R ω = routeServiceSum S R ω + routeTravelTime t R := by rfl

/-- Auxiliary sequential propagation of realized arrival time from vertex `u` at clock `cur`
through remaining customers `R` to `endDepot` under duration vector `s` without idle waiting. -/
def activeEndFrom (s : N → ℝ) (t : DepotVertex N → DepotVertex N → ℝ) :
    DepotVertex N → ℝ → List N → ℝ
  | u, cur, [] => cur + t u .endDepot
  | u, cur, i :: rest => activeEndFrom s t (.customer i) (cur + t u (.customer i) + s i) rest

@[simp]
theorem activeEndFrom_nil (s : N → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (u : DepotVertex N) (cur : ℝ) :
    activeEndFrom s t u cur [] = cur + t u .endDepot := by rfl

@[simp]
theorem activeEndFrom_cons (s : N → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (u : DepotVertex N) (cur : ℝ) (i : N) (rest : List N) :
    activeEndFrom s t u cur (i :: rest) =
      activeEndFrom s t (.customer i) (cur + t u (.customer i) + s i) rest := by rfl

/-- Realized arrival time at `endDepot` when departing `startDepot` at `t₀` and executing
customer sequence `R` sequentially under durations `s` without time-window idle waiting. -/
def activeEndTime (s : N → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (t₀ : ℝ) (R : List N) : ℝ :=
  activeEndFrom s t .startDepot t₀ R

theorem activeEndTime_apply (s : N → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (t₀ : ℝ) (R : List N) :
    activeEndTime s t t₀ R = activeEndFrom s t .startDepot t₀ R := by rfl

@[simp]
theorem activeEndTime_nil (s : N → ℝ) (t : DepotVertex N → DepotVertex N → ℝ) (t₀ : ℝ) :
    activeEndTime s t t₀ [] = t₀ + t .startDepot .endDepot := by rfl

/-- The waiting-free shift span `activeEndTime s t t₀ R - t₀` equals
`(R.map s).sum + routeTravelTime t R`. -/
@[simp]
theorem activeEndTime_sub_start (s : N → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (t₀ : ℝ) (R : List N) :
    activeEndTime s t t₀ R - t₀ = (R.map s).sum + routeTravelTime t R := by
  unfold activeEndTime
  rw [routeTravelTime_eq_routeTravelFrom]
  suffices ∀ (u : DepotVertex N) (cur : ℝ) (L : List N),
      activeEndFrom s t u cur L - cur = (L.map s).sum + routeTravelFrom t u L by
    exact this .startDepot t₀ R
  intro u cur L
  induction L generalizing u cur with
  | nil => simp
  | cons i rest ih =>
    simp only [activeEndFrom_cons, List.map_cons, List.sum_cons, routeTravelFrom_cons]
    have hstep := ih (.customer i) (cur + t u (.customer i) + s i)
    linarith

/-- Stochastic active shift span equals `stochasticRouteDuration S t R ω`. -/
theorem activeEndTime_sub_start_stoch (S : N → Ω → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (t₀ : ℝ) (R : List N) (ω : Ω) :
    activeEndTime (fun i ↦ S i ω) t t₀ R - t₀ = stochasticRouteDuration S t R ω := by
  simp [stochasticRouteDuration_apply, routeServiceSum_def]

/-- Auxiliary propagation of time-windowed completion time from vertex `u` at clock `cur`
through remaining customers `R` to `endDepot`, waiting until `earliestStart i` on early arrival. -/
def windowedEndFrom {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ) :
    DepotVertex N → ℝ → List N → ℝ
  | u, cur, [] => cur + net.travelTime u .endDepot
  | u, cur, i :: rest =>
      let arrival := cur + net.travelTime u (.customer i)
      windowedEndFrom net s (.customer i) (max (net.earliestStart i) arrival + s i) rest

@[simp]
theorem windowedEndFrom_nil {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ)
    (u : DepotVertex N) (cur : ℝ) :
    windowedEndFrom net s u cur [] = cur + net.travelTime u .endDepot := by rfl

@[simp]
theorem windowedEndFrom_cons {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ)
    (u : DepotVertex N) (cur : ℝ) (i : N) (rest : List N) :
    windowedEndFrom net s u cur (i :: rest) =
      windowedEndFrom net s (.customer i)
        (max (net.earliestStart i) (cur + net.travelTime u (.customer i)) + s i) rest := by rfl

/-- Realized arrival time at `endDepot` under time-window clamping `max (earliestStart i)` when
departing `startDepot` at `t₀` and executing `R` with customer durations `s`. -/
def windowedEndTime {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ)
    (t₀ : ℝ) (R : List N) : ℝ :=
  windowedEndFrom net s .startDepot t₀ R

theorem windowedEndTime_apply {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ)
    (t₀ : ℝ) (R : List N) :
    windowedEndTime net s t₀ R = windowedEndFrom net s .startDepot t₀ R := by rfl

@[simp]
theorem windowedEndTime_nil {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ) (t₀ : ℝ) :
    windowedEndTime net s t₀ [] = t₀ + net.travelTime .startDepot .endDepot := by rfl

/-- Auxiliary waiting-free arrival predicate from vertex `u` at clock `cur` along `R`. -/
def IsRouteNoWaitFrom {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ) :
    DepotVertex N → ℝ → List N → Prop
  | _, _, [] => True
  | u, cur, i :: rest =>
      let arrival := cur + net.travelTime u (.customer i)
      net.earliestStart i ≤ arrival ∧
        IsRouteNoWaitFrom net s (.customer i) (arrival + s i) rest

@[simp]
theorem isRouteNoWaitFrom_nil {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ)
    (u : DepotVertex N) (cur : ℝ) : IsRouteNoWaitFrom net s u cur [] ↔ True := by rfl

@[simp]
theorem isRouteNoWaitFrom_cons {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ)
    (u : DepotVertex N) (cur : ℝ) (i : N) (rest : List N) :
    IsRouteNoWaitFrom net s u cur (i :: rest) ↔
      net.earliestStart i ≤ cur + net.travelTime u (.customer i) ∧
        IsRouteNoWaitFrom net s (.customer i)
          (cur + net.travelTime u (.customer i) + s i) rest := by rfl

/-- Waiting-free route execution predicate: starting at `t₀`, arrival at every customer along
`R` is at or after `net.earliestStart i`. -/
def IsRouteNoWait {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ)
    (t₀ : ℝ) (R : List N) : Prop :=
  IsRouteNoWaitFrom net s .startDepot t₀ R

@[simp]
theorem isRouteNoWait_nil {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ) (t₀ : ℝ) :
    IsRouteNoWait net s t₀ [] := by trivial

@[simp]
theorem isRouteNoWait_cons {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ) (t₀ : ℝ)
    (i : N) (rest : List N) :
    IsRouteNoWait net s t₀ (i :: rest) ↔
      net.earliestStart i ≤ t₀ + net.travelTime .startDepot (.customer i) ∧
        IsRouteNoWaitFrom net s (.customer i)
          (t₀ + net.travelTime .startDepot (.customer i) + s i) rest := by rfl

/-- Time-window waiting never accelerates completion: `activeEndTime ≤ windowedEndTime`. -/
theorem activeEndTime_le_windowedEndTime {K : Type*} (net : CVRPTWNetwork N K) (s : N → ℝ)
    (t₀ : ℝ) (R : List N) :
    activeEndTime s net.travelTime t₀ R ≤ windowedEndTime net s t₀ R := by
  unfold activeEndTime windowedEndTime
  suffices ∀ (u : DepotVertex N) (c₁ c₂ : ℝ) (L : List N), c₁ ≤ c₂ →
      activeEndFrom s net.travelTime u c₁ L ≤ windowedEndFrom net s u c₂ L from
    this .startDepot t₀ t₀ R le_rfl
  intro u c₁ c₂ L hle
  induction L generalizing u c₁ c₂ with
  | nil => simp [hle]
  | cons i rest ih =>
    simp only [activeEndFrom_cons, windowedEndFrom_cons]
    refine ih (.customer i) _ _ ?_
    exact add_le_add ((add_le_add hle le_rfl).trans (le_max_right _ _)) le_rfl

/-- Under the waiting-free condition `IsRouteNoWait net s t₀ R`, time-windowed completion
`windowedEndTime` coincides identically with `activeEndTime`. -/
theorem windowedEndTime_eq_activeEndTime_of_noWait {K : Type*} (net : CVRPTWNetwork N K)
    (s : N → ℝ) (t₀ : ℝ) {R : List N} (h_noWait : IsRouteNoWait net s t₀ R) :
    windowedEndTime net s t₀ R = activeEndTime s net.travelTime t₀ R := by
  unfold windowedEndTime activeEndTime
  suffices ∀ (u : DepotVertex N) (cur : ℝ) (L : List N),
      IsRouteNoWaitFrom net s u cur L →
      windowedEndFrom net s u cur L = activeEndFrom s net.travelTime u cur L from
    this .startDepot t₀ R h_noWait
  intro u cur L hL
  induction L generalizing u cur with
  | nil => rfl
  | cons i rest ih =>
    rcases isRouteNoWaitFrom_cons net s u cur i rest |>.mp hL with ⟨harr, hrest⟩
    simp only [windowedEndFrom_cons, activeEndFrom_cons, max_eq_right harr]
    exact ih (.customer i) _ hrest

/-- Cumulative route proxy variance `∑ i ∈ R, σ_i^2` along customer sequence `R`. -/
def routeProxyVariance (σSq : N → ℝ≥0) (R : List N) : ℝ≥0 :=
  (R.map σSq).sum

lemma routeProxyVariance_def (σSq : N → ℝ≥0) (R : List N) :
    routeProxyVariance σSq R = (R.map σSq).sum := by rfl

@[simp]
theorem routeProxyVariance_nil (σSq : N → ℝ≥0) :
    routeProxyVariance σSq [] = 0 := by rfl

@[simp]
theorem routeProxyVariance_cons (σSq : N → ℝ≥0) (i : N) (R : List N) :
    routeProxyVariance σSq (i :: R) = σSq i + routeProxyVariance σSq R := by
  simp [routeProxyVariance]

@[simp]
theorem routeProxyVariance_append (σSq : N → ℝ≥0) (R₁ R₂ : List N) :
    routeProxyVariance σSq (R₁ ++ R₂) = routeProxyVariance σSq R₁ + routeProxyVariance σSq R₂ := by
  simp [routeProxyVariance]

@[simp]
theorem coe_routeProxyVariance (σSq : N → ℝ≥0) (R : List N) :
    (routeProxyVariance σSq R : ℝ) = (R.map fun i ↦ (σSq i : ℝ)).sum := by
  induction R with
  | nil => simp
  | cons i rest ih => simp [ih]

/-- Sub-Gaussian route risk buffer `Δ_α(R) = √(2 * (∑ i ∈ R, σ_i^2) * log(1 / α))`. -/
noncomputable def subgaussianRouteBuffer (σSq : N → ℝ≥0) (α : ℝ) (R : List N) : ℝ :=
  √(2 * (routeProxyVariance σSq R : ℝ) * Real.log (1 / α))

lemma subgaussianRouteBuffer_def (σSq : N → ℝ≥0) (α : ℝ) (R : List N) :
    subgaussianRouteBuffer σSq α R =
      √(2 * (routeProxyVariance σSq R : ℝ) * Real.log (1 / α)) := by rfl

@[simp]
theorem subgaussianRouteBuffer_nil (σSq : N → ℝ≥0) (α : ℝ) :
    subgaussianRouteBuffer σSq α [] = 0 := by
  simp [subgaussianRouteBuffer]

/-- Nonnegativity of the sub-Gaussian route buffer. -/
theorem subgaussianRouteBuffer_nonneg (σSq : N → ℝ≥0) (α : ℝ) (R : List N) :
    0 ≤ subgaussianRouteBuffer σSq α R :=
  Real.sqrt_nonneg _

/-- Additive conformal prediction route buffer `∑ i ∈ R, U_i`. -/
def conformalRouteBuffer (U : N → ℝ) (R : List N) : ℝ :=
  (R.map U).sum

lemma conformalRouteBuffer_def (U : N → ℝ) (R : List N) :
    conformalRouteBuffer U R = (R.map U).sum := by rfl

@[simp]
theorem conformalRouteBuffer_nil (U : N → ℝ) :
    conformalRouteBuffer U [] = 0 := by rfl

@[simp]
theorem conformalRouteBuffer_cons (U : N → ℝ) (i : N) (R : List N) :
    conformalRouteBuffer U (i :: R) = U i + conformalRouteBuffer U R := by
  simp [conformalRouteBuffer]

/-- Single-route shift-duration chance constraint
`1 - α ≤ P.real {ω | stochasticRouteDuration S t R ω ≤ H}`. -/
def IsRouteChanceFeasible [MeasurableSpace Ω] (P : Measure Ω) (S : N → Ω → ℝ)
    (t : DepotVertex N → DepotVertex N → ℝ) (H α : ℝ) (R : List N) : Prop :=
  1 - α ≤ P.real {ω | stochasticRouteDuration S t R ω ≤ H}

@[simp]
theorem isRouteChanceFeasible_iff [MeasurableSpace Ω] {P : Measure Ω} {S : N → Ω → ℝ}
    {t : DepotVertex N → DepotVertex N → ℝ} {H α : ℝ} {R : List N} :
    IsRouteChanceFeasible P S t H α R ↔
      1 - α ≤ P.real {ω | stochasticRouteDuration S t R ω ≤ H} := by rfl

/-- Equivalence between `IsRouteChanceFeasible` and canonical single-constraint
`ChanceConstrained.IsMeasureJCCFeasible`. -/
theorem isRouteChanceFeasible_iff_isMeasureJCCFeasible [MeasurableSpace Ω]
    (P : Measure Ω) (S : N → Ω → ℝ) (t : DepotVertex N → DepotVertex N → ℝ)
    (H α : ℝ) (R : List N) :
    IsRouteChanceFeasible P S t H α R ↔
      ChanceConstrained.IsMeasureJCCFeasible P
        (fun (_ : Fin 1) (R' : List N) (ω : Ω) ↦ stochasticRouteDuration S t R' ω - H) α R := by
  rw [ChanceConstrained.isMeasureJCCFeasible_fin_one_iff, isRouteChanceFeasible_iff]
  simp only [sub_nonpos]

/-- Fleet-level chance feasibility requiring every vehicle route `routes k` to satisfy its shift
limit `H k` at risk tolerance `α k`. -/
def IsFleetChanceFeasible {K : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (net : CVRPTWNetwork N K) (S : N → Ω → ℝ) (α : K → ℝ) (routes : K → List N) : Prop :=
  ∀ k : K, IsRouteChanceFeasible P S net.travelTime (net.shiftLimit k) (α k) (routes k)

@[simp]
theorem isFleetChanceFeasible_iff {K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {net : CVRPTWNetwork N K} {S : N → Ω → ℝ} {α : K → ℝ} {routes : K → List N} :
    IsFleetChanceFeasible P net S α routes ↔
      ∀ k : K, IsRouteChanceFeasible P S net.travelTime (net.shiftLimit k) (α k) (routes k) := by
  rfl

/-- Consistency between a binary `RoutingSchedule` and an explicit family of customer route lists
`routes : K → List N`: vehicle `k` traverses arc `(u, v)` iff `(u, v) ∈ routeArcs (routes k)`. -/
def TracksRouteFamily {K : Type*} [DecidableEq N] (sched : RoutingSchedule N K)
    (routes : K → List N) : Prop :=
  ∀ (u v : DepotVertex N) (k : K),
    sched.arcUsed u v k = if (u, v) ∈ routeArcs (routes k) then 1 else 0

@[simp]
theorem tracksRouteFamily_iff {K : Type*} [DecidableEq N] {sched : RoutingSchedule N K}
    {routes : K → List N} :
    TracksRouteFamily sched routes ↔ ∀ (u v : DepotVertex N) (k : K),
      sched.arcUsed u v k = if (u, v) ∈ routeArcs (routes k) then 1 else 0 := by rfl

/-- Full feasibility of a stochastic CVRPTW routing plan `(sched, routes)` combining deterministic
routing/timing/span constraints and fleet-level shift chance constraints. -/
def IsFeasibleStochCVRPTW {K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    [MeasurableSpace Ω] (P : Measure Ω) (net : CVRPTWNetwork N K) (μ : N → ℝ) (bigM : ℝ)
    (S : N → Ω → ℝ) (α : K → ℝ) (sched : RoutingSchedule N K) (routes : K → List N) : Prop :=
  HasUnitDepotFlow sched ∧
    ConservesCustomerFlow sched ∧
    VisitsEachCustomerOnce sched ∧
    PropagatesStartTimes net μ bigM sched ∧
    RespectsSoftTimeWindows net sched ∧
    IsBinaryArcSchedule net sched ∧
    HasBoundedPlannedSpan net sched ∧
    TracksRouteFamily sched routes ∧
    IsFleetChanceFeasible P net S α routes

@[simp]
theorem isFeasibleStochCVRPTW_iff {K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    [MeasurableSpace Ω] {P : Measure Ω} {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ}
    {S : N → Ω → ℝ} {α : K → ℝ} {sched : RoutingSchedule N K} {routes : K → List N} :
    IsFeasibleStochCVRPTW P net μ bigM S α sched routes ↔
      HasUnitDepotFlow sched ∧
        ConservesCustomerFlow sched ∧
        VisitsEachCustomerOnce sched ∧
        PropagatesStartTimes net μ bigM sched ∧
        RespectsSoftTimeWindows net sched ∧
        IsBinaryArcSchedule net sched ∧
        HasBoundedPlannedSpan net sched ∧
        TracksRouteFamily sched routes ∧
        IsFleetChanceFeasible P net S α routes := by rfl

/-- Full capacitated stochastic CVRPTW feasibility combining `IsFeasibleStochCVRPTW` with
per-vehicle load capacity constraints (`RespectsVehicleCapacity`). -/
def IsFeasibleCapacitatedStochCVRPTW {K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    [MeasurableSpace Ω] (P : Measure Ω) (net : CVRPTWNetwork N K) (μ : N → ℝ) (bigM : ℝ)
    (S : N → Ω → ℝ) (α : K → ℝ) (sched : RoutingSchedule N K) (routes : K → List N) : Prop :=
  IsFeasibleStochCVRPTW P net μ bigM S α sched routes ∧ RespectsVehicleCapacity net sched

@[simp]
theorem isFeasibleCapacitatedStochCVRPTW_iff {K : Type*} [Fintype N] [Fintype K] [DecidableEq N]
    [MeasurableSpace Ω] {P : Measure Ω} {net : CVRPTWNetwork N K} {μ : N → ℝ} {bigM : ℝ}
    {S : N → Ω → ℝ} {α : K → ℝ} {sched : RoutingSchedule N K} {routes : K → List N} :
    IsFeasibleCapacitatedStochCVRPTW P net μ bigM S α sched routes ↔
      IsFeasibleStochCVRPTW P net μ bigM S α sched routes ∧ RespectsVehicleCapacity net sched := by
  rfl

end RoutesAndBuffers

end Papers.arxiv_2601_07514

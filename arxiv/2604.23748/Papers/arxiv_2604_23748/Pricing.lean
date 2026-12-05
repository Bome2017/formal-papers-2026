module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart van Rossum, Rui Chen, and Andrea Lodi,
   "Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes", arXiv:2604.23748 (v1),
   https://arxiv.org/abs/2604.23748v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23748.Formulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Column Generation Pricing, Cut Robustness, and Load-Expanded Pricing DAG

Formalization of Section 3.2 (`\label{subsec:colgen}`, `\eqref{eq:reduced_cost}`) and the
cut-robustness theorem of Section 4.1 of Bart van Rossum, Rui Chen, and
Andrea Lodi, *Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes*
(`arXiv:2604.23748v1`):

1. **Master LP dual variables** (`DualVars`, `DualVars.IsDualFeasible`):
   dual multipliers `(μ, λ, σ, α, β)` corresponding to the customer partitioning, budget, fleet
   size, longest-route linking, and shortest-route big-`M` linking constraints `(1b)–(1f)`.
2. **Route reduced cost and fixed-last-customer specialization** (`reducedCost`,
   `reducedCost_eq_of_lastCustomer`):
   derivation of `\eqref{eq:reduced_cost}` when route `r` has last visited customer `i`.
3. **Arc-decomposability of the pricing subproblem** (`pricingArcWeight`,
   `reducedCost_eq_pathWeight`):
   decomposition of `reducedCost I M d r` into `pathWeight (pricingArcWeight I d i) (r.vertices I)`
   plus constant offset `M * d.beta i - d.sigma` for fixed last customer `i`.
4. **Robustness under arc-based cutting planes** (`cutAdjustedArcWeight`,
   `reducedCost_minus_cutDuals_eq_pathWeight`, `reducedCost_minus_tspCutDuals_eq_pathWeight`):
   subtracting cut dual contributions `∑ p ∈ cuts, π_p |A_p ∩ A(r)|` preserves arc-decomposability
   on the same pricing graph without altering pricing problem structure.
5. **Load-expanded pricing DAG** (`LoadNode`, `IsLoadArc`, `IsLoadArc.depot_not_start`,
   `IsLoadArc.load_lt_or_depot`, `loadExpanded_acyclic`, `Route.IsFeasibleRoute.exists_loadWalk`):
   directed graph on `(v, q) ∈ V × ℕ` tracking accumulated demand, strict acyclicity under
   `I.IsAdmissible`, and faithful embedding of every feasible route as a load-expanded walk.

## Main declarations

- `Papers.arxiv_2604_23748.DualVars`, `Papers.arxiv_2604_23748.DualVars.IsDualFeasible`
- `Papers.arxiv_2604_23748.reducedCost`,
  `Papers.arxiv_2604_23748.reducedCost_eq_of_lastCustomer`
- `Papers.arxiv_2604_23748.pricingArcWeight`,
  `Papers.arxiv_2604_23748.reducedCost_eq_pathWeight`
- `Papers.arxiv_2604_23748.cutAdjustedArcWeight`,
  `Papers.arxiv_2604_23748.reducedCost_minus_cutDuals_eq_pathWeight`,
  `Papers.arxiv_2604_23748.reducedCost_minus_tspCutDuals_eq_pathWeight`
- `Papers.arxiv_2604_23748.LoadNode`, `Papers.arxiv_2604_23748.IsLoadArc`,
  `Papers.arxiv_2604_23748.IsLoadArc.depot_not_start`,
  `Papers.arxiv_2604_23748.IsLoadArc.load_lt_or_depot`,
  `Papers.arxiv_2604_23748.loadExpanded_acyclic`,
  `Papers.arxiv_2604_23748.Route.IsFeasibleRoute.exists_loadWalk`

## Source correspondence

- `main.tex` (`\label{subsec:colgen}`, `\eqref{eq:reduced_cost}`):
  `DualVars`, `DualVars.IsDualFeasible`, `reducedCost`, `reducedCost_eq_of_lastCustomer`,
  `pricingArcWeight`, `reducedCost_eq_pathWeight`.
- `main.tex` (`\label{subsec:colgen}`, load-expanded graph):
  `LoadNode`, `IsLoadArc`, `IsLoadArc.depot_not_start`, `IsLoadArc.load_lt_or_depot`,
  `loadExpanded_acyclic`, `Route.IsFeasibleRoute.exists_loadWalk`.
- `main.tex` (`\label{subsec:cuts}`, `\eqref{eq:tsp_cut}`):
  `cutAdjustedArcWeight`, `reducedCost_minus_cutDuals_eq_pathWeight`,
  `reducedCost_minus_tspCutDuals_eq_pathWeight`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Optimization

namespace Papers.arxiv_2604_23748

section DualsAndReducedCost
variable {V : Type*}

/-- Dual variables `(μ, λ, σ, α, β)` of the route-based master LP relaxation `(1b)–(1f)`:
`μ_i` for customer partitioning `(1b)`, `λ` for total distance budget `(1c)`, `σ` for fleet
size `(1d)`, `α_i` for longest-route linking `(1e)`, and `β_i` for shortest-route big-`M`
linking `(1f)`. -/
@[ext]
structure DualVars (V : Type*) where
  /-- Dual multipliers `μ_i ∈ ℝ` for the customer partitioning constraints `(1b)`. -/
  mu : V → ℝ
  /-- Dual multiplier `λ ≥ 0` for the total distance budget constraint `(1c)`. -/
  lam : ℝ
  /-- Dual multiplier `σ ∈ ℝ` for the fleet size constraint `(1d)`. -/
  sigma : ℝ
  /-- Dual multipliers `α_i ≥ 0` for the longest-route linking constraints `(1e)`. -/
  alpha : V → ℝ
  /-- Dual multipliers `β_i ≥ 0` for the shortest-route big-`M` linking constraints `(1f)`. -/
  beta : V → ℝ

/-- Dual sign feasibility (`λ ≥ 0`, `α_i ≥ 0`, `β_i ≥ 0`) for the inequality constraints
`(1c)`, `(1e)`, and `(1f)`. -/
def DualVars.IsDualFeasible (d : DualVars V) : Prop :=
  0 ≤ d.lam ∧ (∀ i, 0 ≤ d.alpha i) ∧ (∀ i, 0 ≤ d.beta i)

lemma DualVars.isDualFeasible_def (d : DualVars V) :
    d.IsDualFeasible = (0 ≤ d.lam ∧ (∀ i, 0 ≤ d.alpha i) ∧ (∀ i, 0 ≤ d.beta i)) := rfl

@[simp, grind =] theorem DualVars.isDualFeasible_iff {d : DualVars V} :
    d.IsDualFeasible ↔ 0 ≤ d.lam ∧ (∀ i, 0 ≤ d.alpha i) ∧ (∀ i, 0 ≤ d.beta i) := Iff.rfl

theorem DualVars.IsDualFeasible.lam_nonneg {d : DualVars V} (h : d.IsDualFeasible) :
    0 ≤ d.lam := h.1

theorem DualVars.IsDualFeasible.alpha_nonneg {d : DualVars V} (h : d.IsDualFeasible) (i : V) :
    0 ≤ d.alpha i := h.2.1 i

theorem DualVars.IsDualFeasible.beta_nonneg {d : DualVars V} (h : d.IsDualFeasible) (i : V) :
    0 ≤ d.beta i := h.2.2 i

/-- Reduced cost `\tilde{c}_r` of route `r` in the master LP relaxation `(1a)–(1f)`. -/
def reducedCost [Fintype V] [DecidableEq V] (I : CVRPInstance V) (M : ℝ) (d : DualVars V)
    (r : Route V) : ℝ :=
  d.lam * r.length I +
    ∑ j ∈ I.customers, (d.alpha j - d.beta j) * r.length I * r.lastCustomerInd j +
    M * ∑ j ∈ I.customers, d.beta j * r.lastCustomerInd j -
    ∑ j ∈ I.customers, r.customerInd j * d.mu j - d.sigma

lemma reducedCost_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (M : ℝ) (d : DualVars V)
    (r : Route V) :
    reducedCost I M d r =
      d.lam * r.length I +
        ∑ j ∈ I.customers, (d.alpha j - d.beta j) * r.length I * r.lastCustomerInd j +
        M * ∑ j ∈ I.customers, d.beta j * r.lastCustomerInd j -
        ∑ j ∈ I.customers, r.customerInd j * d.mu j - d.sigma := rfl

private lemma sum_mul_lastCustomerInd_eq_of_getLast? [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {r : Route V} (hr : r.IsFeasibleRoute I) {i : V}
    (hlast : r.customers.getLast? = some i) (f : V → ℝ) :
    ∑ j ∈ I.customers, f j * r.lastCustomerInd j = f i := by
  have hi : i ∈ I.customers := hr.mem_customers (List.mem_of_getLast? hlast)
  have hzero : ∀ j ∈ I.customers, j ≠ i → f j * r.lastCustomerInd j = 0 := by
    intro j _ hne
    have h0 : r.lastCustomerInd j = 0 := by
      rw [Route.lastCustomerInd_eq_zero_iff, hlast]
      intro heq
      exact hne (Option.some.inj heq).symm
    rw [h0, mul_zero]
  rw [Finset.sum_eq_single i hzero (fun hnot ↦ (hnot hi).elim),
    Route.lastCustomerInd_eq_one_iff.mpr hlast, mul_one]

/-- Equation `\eqref{eq:reduced_cost}`: when `r` is feasible and its last visited customer is `i`,
all `b_{jr}` vanish for `j ≠ i` while `b_{ir} = 1`, collapsing the reduced cost to
`(λ + α_i - β_i) l_r + M β_i - ∑_{j ∈ N} a_{jr} μ_j - σ`. -/
theorem reducedCost_eq_of_lastCustomer [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    (M : ℝ) (d : DualVars V) {r : Route V} (hr : r.IsFeasibleRoute I) {i : V}
    (hlast : r.customers.getLast? = some i) :
    reducedCost I M d r =
      (d.lam + d.alpha i - d.beta i) * r.length I + M * d.beta i -
        ∑ j ∈ I.customers, r.customerInd j * d.mu j - d.sigma := by
  rw [reducedCost_def,
    sum_mul_lastCustomerInd_eq_of_getLast? hr hlast (fun j ↦ (d.alpha j - d.beta j) * r.length I),
    sum_mul_lastCustomerInd_eq_of_getLast? hr hlast d.beta]
  ring

end DualsAndReducedCost

section PricingDecompositionAndCutRobustness
variable {V : Type*}

/-- Modified arc weight `\bar{c}_{uv} = (λ + α_i - β_i) d_{uv} - 1_{v ∈ N} μ_v` in the pricing
subproblem with fixed last customer `lastCust = i`. -/
def pricingArcWeight [Fintype V] [DecidableEq V] (I : CVRPInstance V) (d : DualVars V)
    (lastCust : V) (u v : V) : ℝ :=
  (d.lam + d.alpha lastCust - d.beta lastCust) * I.dist u v -
    if v ∈ I.customers then d.mu v else 0

lemma pricingArcWeight_def [Fintype V] [DecidableEq V] (I : CVRPInstance V) (d : DualVars V)
    (lastCust u v : V) :
    pricingArcWeight I d lastCust u v =
      (d.lam + d.alpha lastCust - d.beta lastCust) * I.dist u v -
        if v ∈ I.customers then d.mu v else 0 := rfl

private lemma pathWeight_sub (w₁ w₂ : V → V → ℝ) (P : List V) :
    pathWeight (fun u v ↦ w₁ u v - w₂ u v) P = pathWeight w₁ P - pathWeight w₂ P := by
  induction P with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons v t' =>
      rw [pathWeight_cons_cons, pathWeight_cons_cons, pathWeight_cons_cons, ih]
      ring

private lemma pathWeight_add (w₁ w₂ : V → V → ℝ) (P : List V) :
    pathWeight (fun u v ↦ w₁ u v + w₂ u v) P = pathWeight w₁ P + pathWeight w₂ P := by
  induction P with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons v t' =>
      rw [pathWeight_cons_cons, pathWeight_cons_cons, pathWeight_cons_cons, ih]
      ring

private lemma pathWeight_const_mul (c : ℝ) (w : V → V → ℝ) (P : List V) :
    pathWeight (fun u v ↦ c * w u v) P = c * pathWeight w P := by
  induction P with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons v t' =>
      rw [pathWeight_cons_cons, pathWeight_cons_cons, ih]
      ring

private lemma pathWeight_snd_eq_sum_tail (g : V → ℝ) (P : List V) :
    pathWeight (fun _ v ↦ g v) P = (P.tail.map g).sum := by
  induction P with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons v t' =>
      rw [pathWeight_cons_cons, ih]
      simp

private lemma sum_customerInd_mul_eq_pathWeight_vertices [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {r : Route V} (hr : r.IsFeasibleRoute I) (mu : V → ℝ) :
    ∑ j ∈ I.customers, r.customerInd j * mu j =
      pathWeight (fun _ v ↦ if v ∈ I.customers then mu v else 0) (r.vertices I) := by
  let g : V → ℝ := fun v ↦ if v ∈ I.customers then mu v else 0
  have hg_depot : g I.depot = 0 := by
    simp [g]
  have htail : (r.vertices I).tail = r.customers ++ [I.depot] := by
    rw [Route.vertices_def, List.tail_cons]
  have hpath : pathWeight (fun _ v ↦ g v) (r.vertices I) = (r.customers.map g).sum := by
    rw [pathWeight_snd_eq_sum_tail, htail, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hg_depot, add_zero]
  have htoFinset : r.customers.toFinset = I.customers.filter (fun j ↦ j ∈ r.customers) := by
    ext j
    simp only [List.mem_toFinset, Finset.mem_filter]
    exact ⟨fun hj ↦ ⟨hr.mem_customers hj, hj⟩, fun h ↦ h.2⟩
  have hsum_customers :
      ∑ j ∈ I.customers, r.customerInd j * mu j = ∑ j ∈ r.customers.toFinset, g j := by
    rw [htoFinset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Route.customerInd_def]
    split_ifs with hmem
    · simp [g, CVRPInstance.mem_customers_iff.mp hj]
    · simp
  rw [hpath, hsum_customers, List.sum_toFinset _ hr.customers_nodup]

/-- Arc-decomposability of reduced cost (Section 3.2): for a fixed last customer `i`, the reduced
cost of any feasible route `r` ending at `i` decomposes as `pathWeight` under
`pricingArcWeight I d i` plus the route-independent constant `M * d.beta i - d.sigma`. -/
theorem reducedCost_eq_pathWeight [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    (M : ℝ) (d : DualVars V) {r : Route V} (hr : r.IsFeasibleRoute I) {i : V}
    (hlast : r.customers.getLast? = some i) :
    reducedCost I M d r =
      pathWeight (pricingArcWeight I d i) (r.vertices I) + M * d.beta i - d.sigma := by
  have hp :
      pathWeight (pricingArcWeight I d i) (r.vertices I) =
        (d.lam + d.alpha i - d.beta i) * r.length I -
          ∑ j ∈ I.customers, r.customerInd j * d.mu j := by
    calc
      pathWeight (pricingArcWeight I d i) (r.vertices I)
        = pathWeight (fun u v ↦ (d.lam + d.alpha i - d.beta i) * I.dist u v) (r.vertices I) -
            pathWeight (fun _ v ↦ if v ∈ I.customers then d.mu v else 0) (r.vertices I) :=
          pathWeight_sub _ _ (r.vertices I)
      _ = (d.lam + d.alpha i - d.beta i) * r.length I -
            ∑ j ∈ I.customers, r.customerInd j * d.mu j := by
          rw [pathWeight_const_mul, ← Route.length_def,
            sum_customerInd_mul_eq_pathWeight_vertices hr d.mu]
  rw [reducedCost_eq_of_lastCustomer M d hr hlast, hp]
  ring

/-- Cut-adjusted arc weight obtained by subtracting dual multipliers `π_p` of arc-based cutting
planes `∑_{a ∈ A_p} x_a ≤ rhs_p` on each cut arc `(u, v) ∈ cutArcs p`. -/
def cutAdjustedArcWeight {V ι : Type*} [Fintype V] [DecidableEq V]
    (I : CVRPInstance V) (d : DualVars V) (lastCust : V)
    (cuts : Finset ι) (pi : ι → ℝ) (cutArcs : ι → Finset (V × V))
    (u v : V) : ℝ :=
  pricingArcWeight I d lastCust u v +
    ∑ p ∈ cuts, (-pi p) * (if (u, v) ∈ cutArcs p then 1 else 0)

lemma cutAdjustedArcWeight_def {V ι : Type*} [Fintype V] [DecidableEq V]
    (I : CVRPInstance V) (d : DualVars V) (lastCust : V)
    (cuts : Finset ι) (pi : ι → ℝ) (cutArcs : ι → Finset (V × V))
    (u v : V) :
    cutAdjustedArcWeight I d lastCust cuts pi cutArcs u v =
      pricingArcWeight I d lastCust u v +
        ∑ p ∈ cuts, (-pi p) * (if (u, v) ∈ cutArcs p then 1 else 0) := rfl

private lemma cutAdjustedArcWeight_eq {V ι : Type*} [Fintype V] [DecidableEq V]
    (I : CVRPInstance V) (d : DualVars V) (lastCust : V)
    (cuts : Finset ι) (pi : ι → ℝ) (cutArcs : ι → Finset (V × V)) :
    cutAdjustedArcWeight I d lastCust cuts pi cutArcs =
      fun u v ↦ pricingArcWeight I d lastCust u v +
        ∑ p ∈ cuts, (-pi p) * (if (u, v) ∈ cutArcs p then 1 else 0) := rfl

private lemma pathWeight_finset_sum {ι : Type*} (s : Finset ι) (w : ι → V → V → ℝ) (P : List V) :
    pathWeight (fun u v ↦ ∑ p ∈ s, w p u v) P = ∑ p ∈ s, pathWeight (w p) P := by
  induction P with
  | nil => simp
  | cons u t ih =>
    cases t with
    | nil => simp
    | cons v t' =>
      rw [pathWeight_cons_cons, ih]
      simp_rw [pathWeight_cons_cons, Finset.sum_add_distrib]

private lemma sum_indicator_mem_finset_of_nodup {α : Type*} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) (S : Finset α) :
    (L.map fun a ↦ if a ∈ S then (1 : ℝ) else 0).sum =
      ((S.filter (fun a ↦ a ∈ L)).card : ℝ) := by
  have hfilter : L.toFinset.filter (fun a ↦ a ∈ S) = S.filter (fun a ↦ a ∈ L) := by
    ext a
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact and_comm
  rw [← List.sum_toFinset _ hnd, Finset.sum_boole, hfilter]

/-- Cut-robustness theorem (Section 4.1): for any finite family of arc-based cutting planes with
dual variables `π_p`, the dual-adjusted reduced cost of a feasible route `r` with last customer `i`
decomposes cleanly over the arcs of `r` via `cutAdjustedArcWeight`. -/
theorem reducedCost_minus_cutDuals_eq_pathWeight {V ι : Type*} [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (M : ℝ) (d : DualVars V) {r : Route V} (hr : r.IsFeasibleRoute I)
    {i : V} (hlast : r.customers.getLast? = some i)
    (cuts : Finset ι) (pi : ι → ℝ) (cutArcs : ι → Finset (V × V)) :
    reducedCost I M d r -
        ∑ p ∈ cuts, pi p * (((cutArcs p).filter (fun a ↦ a ∈ r.arcs I)).card : ℝ) =
      pathWeight (cutAdjustedArcWeight I d i cuts pi cutArcs) (r.vertices I) +
        M * d.beta i - d.sigma := by
  have hcut :
      pathWeight (fun u v ↦ ∑ p ∈ cuts, (-pi p) * (if (u, v) ∈ cutArcs p then 1 else 0))
          (r.vertices I) =
        ∑ p ∈ cuts, (-pi p) * (((cutArcs p).filter (fun a ↦ a ∈ r.arcs I)).card : ℝ) := by
    rw [pathWeight_finset_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pathWeight_const_mul, pathWeight_def, ← Route.arcs_def,
      sum_indicator_mem_finset_of_nodup hr.arcs_nodup (cutArcs p)]
  rw [cutAdjustedArcWeight_eq, pathWeight_add, hcut, reducedCost_eq_pathWeight M d hr hlast]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- Specialization of cut robustness to TSP-optimality cuts `\eqref{eq:tsp_cut}` induced by a
finite family of paths `P : ι → List V`. -/
theorem reducedCost_minus_tspCutDuals_eq_pathWeight {V ι : Type*} [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} (M : ℝ) (d : DualVars V) {r : Route V} (hr : r.IsFeasibleRoute I)
    {i : V} (hlast : r.customers.getLast? = some i)
    (cuts : Finset ι) (pi : ι → ℝ) (P : ι → List V) :
    reducedCost I M d r -
        ∑ p ∈ cuts, pi p * (((pathArcs (P p)).toFinset.filter (fun a ↦ a ∈ r.arcs I)).card : ℝ) =
      pathWeight (cutAdjustedArcWeight I d i cuts pi (fun p ↦ (pathArcs (P p)).toFinset))
        (r.vertices I) + M * d.beta i - d.sigma :=
  reducedCost_minus_cutDuals_eq_pathWeight M d hr hlast cuts pi (fun p ↦ (pathArcs (P p)).toFinset)

end PricingDecompositionAndCutRobustness

section LoadExpandedDAG
variable {V : Type*}

/-- Vertex `(v, q) ∈ V × ℕ` in the load-expanded pricing graph (Section 3.2), pairing a graph
node `v` with accumulated customer demand `q`. -/
abbrev LoadNode (V : Type*) := V × ℕ

/-- Directed arc relation in the load-expanded pricing graph: either a transition into a customer
`e₂.1 ≠ I.depot` incrementing accumulated demand by `I.demand e₂.1` within capacity `I.capacity`,
or a return arc from a customer `e₁.1 ≠ I.depot` back to the depot at unchanged load. -/
def IsLoadArc (I : CVRPInstance V) (e₁ e₂ : LoadNode V) : Prop :=
  (e₂.1 ≠ I.depot ∧ e₂.2 = e₁.2 + I.demand e₂.1 ∧ e₂.2 ≤ I.capacity) ∨
    (e₁.1 ≠ I.depot ∧ e₂.1 = I.depot ∧ e₂.2 = e₁.2)

lemma isLoadArc_def (I : CVRPInstance V) (e₁ e₂ : LoadNode V) :
    IsLoadArc I e₁ e₂ =
      ((e₂.1 ≠ I.depot ∧ e₂.2 = e₁.2 + I.demand e₂.1 ∧ e₂.2 ≤ I.capacity) ∨
        (e₁.1 ≠ I.depot ∧ e₂.1 = I.depot ∧ e₂.2 = e₁.2)) := rfl

@[simp, grind =] theorem isLoadArc_iff {I : CVRPInstance V} {e₁ e₂ : LoadNode V} :
    IsLoadArc I e₁ e₂ ↔
      (e₂.1 ≠ I.depot ∧ e₂.2 = e₁.2 + I.demand e₂.1 ∧ e₂.2 ≤ I.capacity) ∨
        (e₁.1 ≠ I.depot ∧ e₂.1 = I.depot ∧ e₂.2 = e₁.2) := Iff.rfl

/-- Any load-expanded arc leaving the depot must enter a customer node (`e₂.1 ≠ I.depot`). -/
theorem IsLoadArc.depot_not_start {I : CVRPInstance V} {e₁ e₂ : LoadNode V}
    (harc : IsLoadArc I e₁ e₂) (hdep : e₁.1 = I.depot) (_ : e₁.2 = 0) :
    e₂.1 ≠ I.depot := by
  rcases harc with ⟨h2, _, _⟩ | ⟨h1, _, _⟩
  · exact h2
  · exact absurd hdep h1

/-- Under `I.IsAdmissible`, every arc in the load-expanded graph either strictly increases the
accumulated load (`e₁.2 < e₂.2`) or returns from a customer to the depot at unchanged load. -/
theorem IsLoadArc.load_lt_or_depot {I : CVRPInstance V} (hI : I.IsAdmissible)
    {e₁ e₂ : LoadNode V} (harc : IsLoadArc I e₁ e₂) :
    e₁.2 < e₂.2 ∨ (e₁.1 ≠ I.depot ∧ e₂.1 = I.depot ∧ e₂.2 = e₁.2) := by
  rcases harc with ⟨h2, hq, _⟩ | hret
  · left
    have hd : 0 < I.demand e₂.1 := hI.demand_pos h2
    omega
  · exact Or.inr hret

private def IsLoadStrictOrder (I : CVRPInstance V) (e₁ e₂ : LoadNode V) : Prop :=
  e₁.2 < e₂.2 ∨ (e₁.2 = e₂.2 ∧ e₁.1 ≠ I.depot ∧ e₂.1 = I.depot)

private lemma IsLoadStrictOrder.trans {I : CVRPInstance V} {e₁ e₂ e₃ : LoadNode V}
    (h₁₂ : IsLoadStrictOrder I e₁ e₂) (h₂₃ : IsLoadStrictOrder I e₂ e₃) :
    IsLoadStrictOrder I e₁ e₃ := by
  rcases h₁₂ with hlt1 | ⟨heq1, _, hdep2⟩
  · rcases h₂₃ with hlt2 | ⟨heq2, _, _⟩
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases h₂₃ with hlt2 | ⟨_, hne2, _⟩
    · exact Or.inl (heq1 ▸ hlt2)
    · exact absurd hdep2 hne2

private lemma IsLoadStrictOrder.irrefl {I : CVRPInstance V} (e : LoadNode V) :
    ¬ IsLoadStrictOrder I e e := by
  rintro (hlt | ⟨_, hne, hdep⟩)
  · exact lt_irrefl _ hlt
  · exact hne hdep

private lemma IsLoadArc.to_strictOrder {I : CVRPInstance V} (hI : I.IsAdmissible)
    {e₁ e₂ : LoadNode V} (harc : IsLoadArc I e₁ e₂) :
    IsLoadStrictOrder I e₁ e₂ := by
  rcases harc.load_lt_or_depot hI with hlt | ⟨h1, h2, hq⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨hq.symm, h1, h2⟩

private lemma walk_strictOrder_head_getLast {I : CVRPInstance V} (hI : I.IsAdmissible) :
    ∀ {P : List (LoadNode V)} (hlen : 2 ≤ P.length),
      (∀ (i : ℕ) (hi : i + 1 < P.length), IsLoadArc I P[i] P[i + 1]) →
      ∀ (hne : P ≠ []), IsLoadStrictOrder I (P.head hne) (P.getLast hne)
  | [], hlen, _, _ => by simp at hlen
  | [_], hlen, _, _ => by simp at hlen
  | [a, b], _, hwalk, _ => by
    have hab : IsLoadArc I a b := hwalk 0 (by simp)
    simpa using hab.to_strictOrder hI
  | a :: b :: c :: rest, _, hwalk, _ => by
    have hab : IsLoadArc I a b := hwalk 0 (by simp)
    have htail_len : 2 ≤ (b :: c :: rest).length := by simp
    have htail_walk : ∀ (i : ℕ) (hi : i + 1 < (b :: c :: rest).length),
        IsLoadArc I (b :: c :: rest)[i] (b :: c :: rest)[i + 1] := by
      intro i hi
      exact hwalk (i + 1) (by simp at hi ⊢; omega)
    have ih := walk_strictOrder_head_getLast hI htail_len htail_walk (List.cons_ne_nil _ _)
    simpa using (hab.to_strictOrder hI).trans ih

/-- Acyclicity of the load-expanded pricing graph (Section 3.2): under `I.IsAdmissible`, no
non-trivial directed walk `P` (`P.length ≥ 2`) in the load-expanded graph can start and end at
the same `(vertex, load)` state. -/
theorem loadExpanded_acyclic {I : CVRPInstance V} (hI : I.IsAdmissible)
    {P : List (LoadNode V)} (hlen : 2 ≤ P.length)
    (hwalk : ∀ (i : ℕ) (hi : i + 1 < P.length), IsLoadArc I P[i] P[i + 1]) :
    P.head? ≠ P.getLast? := by
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hord : IsLoadStrictOrder I (P.head hne) (P.getLast hne) :=
    walk_strictOrder_head_getLast hI hlen hwalk hne
  intro heq
  have hhl : P.head hne = P.getLast hne := Option.some.inj <| by
    rw [← List.head?_eq_some_head hne, ← List.getLast?_eq_some_getLast hne, heq]
  rw [hhl] at hord
  exact IsLoadStrictOrder.irrefl (P.getLast hne) hord

private def buildCustomerLoadNodes (I : CVRPInstance V) (q₀ : ℕ) : List V → List (LoadNode V)
  | [] => []
  | c :: cs => (c, q₀ + I.demand c) :: buildCustomerLoadNodes I (q₀ + I.demand c) cs

private lemma buildCustomerLoadNodes_length (I : CVRPInstance V) (q₀ : ℕ) (cs : List V) :
    (buildCustomerLoadNodes I q₀ cs).length = cs.length := by
  induction cs generalizing q₀ with
  | nil => rfl
  | cons c cs ih => simp [buildCustomerLoadNodes, ih]

private lemma buildCustomerLoadNodes_map_fst (I : CVRPInstance V) (q₀ : ℕ) (cs : List V) :
    (buildCustomerLoadNodes I q₀ cs).map Prod.fst = cs := by
  induction cs generalizing q₀ with
  | nil => rfl
  | cons c cs ih => simp [buildCustomerLoadNodes, ih]

private lemma buildCustomerLoadNodes_getLast (I : CVRPInstance V) (q₀ : ℕ) :
    ∀ {cs : List V} (hne : cs ≠ []),
      let hne' : buildCustomerLoadNodes I q₀ cs ≠ [] := by
        rw [← List.length_pos_iff, buildCustomerLoadNodes_length]
        exact List.length_pos_iff.mpr hne
      (buildCustomerLoadNodes I q₀ cs).getLast hne' =
        (cs.getLast hne, q₀ + (cs.map I.demand).sum)
  | [], hne => absurd rfl hne
  | [c], _ => by simp [buildCustomerLoadNodes]
  | c₁ :: c₂ :: cs, _ => by
    have ih := buildCustomerLoadNodes_getLast I (q₀ + I.demand c₁) (List.cons_ne_nil c₂ cs)
    simp only [buildCustomerLoadNodes, List.getLast_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.add_assoc]

private lemma buildCustomerLoadNodes_walk (I : CVRPInstance V) (v₀ : V) (q₀ : ℕ) :
    ∀ {cs : List V} (hdep : ∀ c ∈ cs, c ≠ I.depot)
      (hcap : q₀ + (cs.map I.demand).sum ≤ I.capacity),
      let P := (v₀, q₀) :: buildCustomerLoadNodes I q₀ cs
      ∀ (i : ℕ) (hi : i + 1 < P.length), IsLoadArc I P[i] P[i + 1]
  | [], _, _, i, hi => by simp [buildCustomerLoadNodes] at hi
  | c :: cs, hdep, hcap, i, hi => by
    have hc_dep : c ≠ I.depot := hdep c (List.mem_cons_self ..)
    have hc_cap : q₀ + I.demand c ≤ I.capacity := by
      simp only [List.map_cons, List.sum_cons] at hcap
      omega
    have ih := buildCustomerLoadNodes_walk I c (q₀ + I.demand c)
      (fun x hx ↦ hdep x (List.mem_cons_of_mem c hx))
      (by simp only [List.map_cons, List.sum_cons] at hcap; omega)
    cases i with
    | zero =>
      simp only [buildCustomerLoadNodes, List.getElem_cons_zero, List.getElem_cons_succ,
        isLoadArc_iff]
      exact Or.inl ⟨hc_dep, trivial, hc_cap⟩
    | succ k =>
      have hk : k + 1 <
          ((c, q₀ + I.demand c) :: buildCustomerLoadNodes I (q₀ + I.demand c) cs).length := by
        simpa [buildCustomerLoadNodes] using hi
      simpa [buildCustomerLoadNodes] using ih k hk

/-- Every feasible route `r` lifts to a valid directed walk in the load-expanded pricing graph
from `(I.depot, 0)` to `(I.depot, r.load I)` whose vertex projection equals `r.vertices I`. -/
theorem Route.IsFeasibleRoute.exists_loadWalk {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) :
    ∃ P : List (LoadNode V),
      P.head? = some (I.depot, 0) ∧
      P.getLast? = some (I.depot, r.load I) ∧
      P.map Prod.fst = r.vertices I ∧
      ∀ (i : ℕ) (hi : i + 1 < P.length), IsLoadArc I P[i] P[i + 1] := by
  let P₀ : List (LoadNode V) := (I.depot, 0) :: buildCustomerLoadNodes I 0 r.customers
  let P : List (LoadNode V) := P₀ ++ [(I.depot, r.load I)]
  have hP₀_ne : P₀ ≠ [] := List.cons_ne_nil _ _
  have hcust_ne : buildCustomerLoadNodes I 0 r.customers ≠ [] := by
    rw [← List.length_pos_iff, buildCustomerLoadNodes_length]
    exact List.length_pos_iff.mpr hr.customers_ne_nil
  have hP₀_last : P₀.getLast hP₀_ne =
      (r.customers.getLast hr.customers_ne_nil, r.load I) := by
    have h1 := buildCustomerLoadNodes_getLast I 0 hr.customers_ne_nil
    simp only [P₀, List.getLast_cons hcust_ne, Route.load_def, Nat.zero_add] at h1 ⊢
    exact h1
  have hdep_all : ∀ c ∈ r.customers, c ≠ I.depot := fun c hc heq ↦ hr.depot_notMem (heq ▸ hc)
  have hwalk₀ := buildCustomerLoadNodes_walk I I.depot 0 hdep_all
    (by simpa [Route.load_def] using hr.load_le)
  refine ⟨P, rfl, ?_, ?_, ?_⟩
  · simp [P]
  · simp [P, P₀, Route.vertices_def, buildCustomerLoadNodes_map_fst]
  · intro i hi
    have hPlen : P.length = P₀.length + 1 := by simp [P]
    by_cases hlast : i + 1 < P₀.length
    · have h1 : P[i]'(by omega) = P₀[i]'(by omega) := List.getElem_append_left (by omega)
      have h2 : P[i + 1]'hi = P₀[i + 1]'hlast := List.getElem_append_left hlast
      rw [h1, h2]
      exact hwalk₀ i hlast
    · have hi_eq : i = P₀.length - 1 := by omega
      have h1 : P[i]'(by omega) = P₀.getLast hP₀_ne := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
        congr 1
      have h2 : P[i + 1]'hi = (I.depot, r.load I) := by
        have hge : P₀.length ≤ i + 1 := by omega
        rw [List.getElem_append_right hge]
        simp [show i + 1 - P₀.length = 0 by omega]
      rw [h1, h2, hP₀_last, isLoadArc_iff]
      refine Or.inr ⟨?_, rfl, rfl⟩
      intro heq
      exact hr.depot_notMem (heq ▸ List.getLast_mem hr.customers_ne_nil)

end LoadExpandedDAG

end Papers.arxiv_2604_23748

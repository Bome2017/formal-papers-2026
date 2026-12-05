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

public import PaperLib.Optimization.Combinatorial.HeldKarp
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Fair Capacitated Vehicle Routing Problem Definitions and Route Surgery

Foundational domain model for Section 2 of Bart van Rossum, Rui Chen, and
Andrea Lodi, *Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes*
(`arXiv:2604.23748v1`):

1. **CVRP instances and admissibility** (`CVRPInstance`, `CVRPInstance.customers`,
   `CVRPInstance.IsAdmissible`):
   depot node, positive integer customer demands, homogeneous vehicle capacity, fleet size,
   directed arc distances, and total routing distance budget.
2. **Feasible routes, route length, and customer/arc indicators** (`Route`,
   `Route.IsFeasibleRoute`, `FeasibleRoute`, `Route.customerInd`,
   `Route.lastCustomerInd`):
   elementary depot-to-depot cycles visiting one or more customers within vehicle capacity,
   finiteness of `FeasibleRoute I` on finite vertex types, and indicator identities.
3. **Feasible F-CVRP solutions and the range objective** (`IsFeasibleSolution`,
   `solutionLength`, `solutionRange`):
   exactly `K` routes partitioning all customers within budget `L`, minimizing the difference
   between longest and shortest selected routes.
4. **TSP-optimality, route subpaths, and infix surgery** (`IsTSPOptimalRoute`,
   `IsTSPViolatingRoute`, `IsFVRPTSPSolution`, `IsRouteSubpath`,
   `IsTSPViolatingPath`, `isTSPOptimalRoute_iff_heldKarpDP`,
   `isTSPViolatingPath_iff_heldKarpDP_lt`,
   `not_isTSPOptimalRoute_of_infix_isTSPViolatingPath`).

## Main declarations

- `Papers.arxiv_2604_23748.CVRPInstance`, `Papers.arxiv_2604_23748.CVRPInstance.customers`,
  `Papers.arxiv_2604_23748.CVRPInstance.IsAdmissible`
- `Papers.arxiv_2604_23748.Route`, `Papers.arxiv_2604_23748.Route.vertices`,
  `Papers.arxiv_2604_23748.Route.arcs`, `Papers.arxiv_2604_23748.Route.length`,
  `Papers.arxiv_2604_23748.Route.load`, `Papers.arxiv_2604_23748.Route.IsFeasibleRoute`,
  `Papers.arxiv_2604_23748.FeasibleRoute`
- `Papers.arxiv_2604_23748.Route.customerInd`, `Papers.arxiv_2604_23748.Route.lastCustomerInd`
- `Papers.arxiv_2604_23748.IsFeasibleSolution`, `Papers.arxiv_2604_23748.solutionLength`,
  `Papers.arxiv_2604_23748.solutionRange`
- `Papers.arxiv_2604_23748.IsTSPOptimalRoute`, `Papers.arxiv_2604_23748.IsTSPViolatingRoute`,
  `Papers.arxiv_2604_23748.IsFVRPTSPSolution`,
  `Papers.arxiv_2604_23748.exists_tspOptimalRoute_same_customers`
- `Papers.arxiv_2604_23748.IsRouteSubpath`, `Papers.arxiv_2604_23748.IsTSPViolatingPath`,
  `Papers.arxiv_2604_23748.isTSPViolatingPath_iff_heldKarpDP_lt`,
  `Papers.arxiv_2604_23748.exists_shorter_route_of_infix`,
  `Papers.arxiv_2604_23748.not_isTSPOptimalRoute_of_infix_isTSPViolatingPath`

## Source correspondence

- `main.tex`:
  - Problem parameters (`G = (V, A)`, `V = N ∪ {0}`, `d_i`, `K`, `Q`, `d_{ij}`, `L`):
    `CVRPInstance`, `CVRPInstance.customers`, `CVRPInstance.IsAdmissible`.
  - Routes, lengths, capacities, feasible solutions, and range: `Route`,
    `Route.length`, `Route.IsFeasibleRoute`, `IsFeasibleSolution`,
    `solutionLength`, `solutionRange`.
  - TSP-optimality and F-CVRP-TSP: `IsTSPOptimalRoute`, `IsTSPViolatingRoute`,
    `IsFVRPTSPSolution`, `isTSPOptimalRoute_iff_heldKarpDP`,
    `exists_tspOptimalRoute_same_customers`.
- `main.tex` (`\label{subsec:cuts}`, `\eqref{aspt:depot}`):
  - `IsRouteSubpath`, `IsTSPViolatingPath`,
    `isTSPViolatingPath_iff_heldKarpDP_lt`,
    `not_isTSPOptimalRoute_of_infix_isTSPViolatingPath`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Optimization

namespace Papers.arxiv_2604_23748

section InstanceAndRoute

/-- A fair capacitated vehicle routing problem instance on vertex type `V`, recording the depot
node, integer customer demands, vehicle capacity, fleet size, directed arc distances, and total
routing distance budget. -/
@[ext]
structure CVRPInstance (V : Type*) where
  /-- Designated depot vertex `0`. -/
  depot : V
  /-- Customer demand `d_i` at each vertex (`0` at depot, positive on customers). -/
  demand : V → ℕ
  /-- Homogeneous vehicle capacity `Q`. -/
  capacity : ℕ
  /-- Available fleet size `K`. -/
  vehicles : ℕ
  /-- Directed travel distance `d_{ij}` from `i` to `j`. -/
  dist : V → V → ℝ
  /-- Global routing distance budget `L`. -/
  budget : ℝ

/-- The customer set `N = V \ {depot}` of a finite CVRP instance. -/
def CVRPInstance.customers {V : Type*} [Fintype V] [DecidableEq V] (I : CVRPInstance V) :
    Finset V :=
  Finset.univ.erase I.depot

lemma CVRPInstance.customers_def {V : Type*} [Fintype V] [DecidableEq V] (I : CVRPInstance V) :
    I.customers = Finset.univ.erase I.depot := rfl

@[simp] theorem CVRPInstance.mem_customers_iff {V : Type*} [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {v : V} : v ∈ I.customers ↔ v ≠ I.depot := by
  simp [customers]

/-- Standing admissibility conditions of Section 2: `d_depot = 0`, positive customer demands
`d_i > 0` bounded above by `Q`, and positive fleet size `K > 0`. -/
def CVRPInstance.IsAdmissible {V : Type*} (I : CVRPInstance V) : Prop :=
  I.demand I.depot = 0 ∧
    (∀ v : V, v ≠ I.depot → 0 < I.demand v) ∧
    (∀ v : V, v ≠ I.depot → I.demand v ≤ I.capacity) ∧
    0 < I.vehicles

lemma CVRPInstance.isAdmissible_def {V : Type*} (I : CVRPInstance V) :
    I.IsAdmissible =
      (I.demand I.depot = 0 ∧
        (∀ v : V, v ≠ I.depot → 0 < I.demand v) ∧
        (∀ v : V, v ≠ I.depot → I.demand v ≤ I.capacity) ∧
        0 < I.vehicles) := rfl

@[simp, grind =] theorem CVRPInstance.isAdmissible_iff {V : Type*} {I : CVRPInstance V} :
    I.IsAdmissible ↔
      I.demand I.depot = 0 ∧
        (∀ v : V, v ≠ I.depot → 0 < I.demand v) ∧
        (∀ v : V, v ≠ I.depot → I.demand v ≤ I.capacity) ∧
        0 < I.vehicles := Iff.rfl

theorem CVRPInstance.IsAdmissible.demand_depot {V : Type*} {I : CVRPInstance V}
    (h : I.IsAdmissible) : I.demand I.depot = 0 := h.1

theorem CVRPInstance.IsAdmissible.demand_pos {V : Type*} {I : CVRPInstance V}
    (h : I.IsAdmissible) {v : V} (hv : v ≠ I.depot) : 0 < I.demand v := h.2.1 v hv

theorem CVRPInstance.IsAdmissible.demand_le_capacity {V : Type*} {I : CVRPInstance V}
    (h : I.IsAdmissible) {v : V} (hv : v ≠ I.depot) : I.demand v ≤ I.capacity := h.2.2.1 v hv

theorem CVRPInstance.IsAdmissible.vehicles_pos {V : Type*} {I : CVRPInstance V}
    (h : I.IsAdmissible) : 0 < I.vehicles := h.2.2.2

/-- A vehicle route represented by its ordered list of visited customers (excluding the start and
end depot visits). -/
@[ext]
structure Route (V : Type*) where
  /-- Ordered customer sequence `(c_1, ..., c_m)` visited along the route. -/
  customers : List V
deriving DecidableEq

/-- The full closed vertex sequence `[depot, c_1, ..., c_m, depot]` of a route `r`. -/
def Route.vertices {V : Type*} (I : CVRPInstance V) (r : Route V) : List V :=
  I.depot :: (r.customers ++ [I.depot])

/-- The directed arc sequence traversed by `r.vertices I`. -/
def Route.arcs {V : Type*} (I : CVRPInstance V) (r : Route V) : List (V × V) :=
  pathArcs (r.vertices I)

/-- Total travel distance `l_r` of route `r` along `r.vertices I`. -/
def Route.length {V : Type*} (I : CVRPInstance V) (r : Route V) : ℝ :=
  pathWeight I.dist (r.vertices I)

/-- Total customer demand served by route `r`. -/
def Route.load {V : Type*} (I : CVRPInstance V) (r : Route V) : ℕ :=
  (r.customers.map I.demand).sum

lemma Route.vertices_def {V : Type*} (I : CVRPInstance V) (r : Route V) :
    r.vertices I = I.depot :: (r.customers ++ [I.depot]) := rfl

lemma Route.arcs_def {V : Type*} (I : CVRPInstance V) (r : Route V) :
    r.arcs I = pathArcs (r.vertices I) := rfl

lemma Route.length_def {V : Type*} (I : CVRPInstance V) (r : Route V) :
    r.length I = pathWeight I.dist (r.vertices I) := rfl

lemma Route.load_def {V : Type*} (I : CVRPInstance V) (r : Route V) :
    r.load I = (r.customers.map I.demand).sum := rfl

@[simp] theorem Route.vertices_ne_nil {V : Type*} (I : CVRPInstance V) (r : Route V) :
    r.vertices I ≠ [] := List.cons_ne_nil _ _

@[simp] theorem Route.vertices_head? {V : Type*} (I : CVRPInstance V) (r : Route V) :
    (r.vertices I).head? = some I.depot := rfl

@[simp] theorem Route.vertices_getLast? {V : Type*} (I : CVRPInstance V) (r : Route V) :
    (r.vertices I).getLast? = some I.depot := by
  rw [Route.vertices, ← List.cons_append,
    List.getLast?_append_of_ne_nil _ (by simp : ([I.depot] : List V) ≠ [])]
  simp

@[simp] theorem Route.pathInterior_vertices {V : Type*} (I : CVRPInstance V) (r : Route V) :
    Digraph.pathInterior (r.vertices I) = r.customers := by
  rw [Digraph.pathInterior_def, Route.vertices, List.tail_cons,
    List.dropLast_append_of_ne_nil (by simp : ([I.depot] : List V) ≠ [])]
  simp

theorem Route.length_vertices_eq {V : Type*} (I : CVRPInstance V) (r : Route V) :
    (r.vertices I).length = r.customers.length + 2 := by
  simp [Route.vertices]

/-- A route `r` is feasible for `I` if it serves at least one customer, visits no customer twice,
does not visit the depot internally, and satisfies the vehicle capacity constraint. -/
def Route.IsFeasibleRoute {V : Type*} (I : CVRPInstance V) (r : Route V) : Prop :=
  r.customers ≠ [] ∧ r.customers.Nodup ∧ I.depot ∉ r.customers ∧ r.load I ≤ I.capacity

lemma Route.isFeasibleRoute_def {V : Type*} (I : CVRPInstance V) (r : Route V) :
    r.IsFeasibleRoute I =
      (r.customers ≠ [] ∧ r.customers.Nodup ∧ I.depot ∉ r.customers ∧ r.load I ≤ I.capacity) := rfl

@[simp, grind =] theorem Route.isFeasibleRoute_iff {V : Type*} {I : CVRPInstance V}
    {r : Route V} :
    r.IsFeasibleRoute I ↔
      r.customers ≠ [] ∧ r.customers.Nodup ∧ I.depot ∉ r.customers ∧ r.load I ≤ I.capacity :=
  Iff.rfl

theorem Route.IsFeasibleRoute.customers_ne_nil {V : Type*} {I : CVRPInstance V} {r : Route V}
    (h : r.IsFeasibleRoute I) : r.customers ≠ [] := h.1

theorem Route.IsFeasibleRoute.customers_nodup {V : Type*} {I : CVRPInstance V} {r : Route V}
    (h : r.IsFeasibleRoute I) : r.customers.Nodup := h.2.1

theorem Route.IsFeasibleRoute.depot_notMem {V : Type*} {I : CVRPInstance V} {r : Route V}
    (h : r.IsFeasibleRoute I) : I.depot ∉ r.customers := h.2.2.1

theorem Route.IsFeasibleRoute.load_le {V : Type*} {I : CVRPInstance V} {r : Route V}
    (h : r.IsFeasibleRoute I) : r.load I ≤ I.capacity := h.2.2.2

theorem Route.IsFeasibleRoute.three_le_vertices_length {V : Type*} {I : CVRPInstance V}
    {r : Route V} (h : r.IsFeasibleRoute I) : 3 ≤ (r.vertices I).length := by
  have hpos : 0 < r.customers.length := List.length_pos_iff.mpr h.customers_ne_nil
  rw [r.length_vertices_eq]; omega

theorem Route.IsFeasibleRoute.vertices_dropLast_nodup {V : Type*} {I : CVRPInstance V}
    {r : Route V} (h : r.IsFeasibleRoute I) : (r.vertices I).dropLast.Nodup := by
  have hdl : (r.vertices I).dropLast = I.depot :: r.customers := by
    rw [Route.vertices, ← List.cons_append,
      List.dropLast_append_of_ne_nil (by simp : ([I.depot] : List V) ≠ [])]
    simp
  rw [hdl]
  exact List.nodup_cons.mpr ⟨h.depot_notMem, h.customers_nodup⟩

theorem Route.IsFeasibleRoute.vertices_tail_nodup {V : Type*} {I : CVRPInstance V}
    {r : Route V} (h : r.IsFeasibleRoute I) : (r.vertices I).tail.Nodup := by
  rw [Route.vertices, List.tail_cons]
  exact List.nodup_append.mpr ⟨h.customers_nodup, List.nodup_singleton I.depot,
    fun x hx y hy hxy ↦ by
      simp only [List.mem_singleton] at hy
      exact h.depot_notMem (hy ▸ hxy ▸ hx)⟩

theorem Route.IsFeasibleRoute.arcs_nodup {V : Type*} {I : CVRPInstance V} {r : Route V}
    (h : r.IsFeasibleRoute I) : (r.arcs I).Nodup :=
  pathArcs_nodup_of_dropLast_nodup h.vertices_dropLast_nodup

theorem Route.IsFeasibleRoute.arc_fst_ne_snd {V : Type*} {I : CVRPInstance V} {r : Route V}
    (h : r.IsFeasibleRoute I) {a : V × V} (ha : a ∈ r.arcs I) : a.1 ≠ a.2 := by
  rw [Route.arcs_def, mem_pathArcs_iff_exists] at ha
  obtain ⟨i, hi, h1, h2⟩ := ha
  intro heq
  have heq' : (r.vertices I)[i]'(by omega) = (r.vertices I)[i + 1]'hi :=
    h1.trans (heq.trans h2.symm)
  have hlen := r.length_vertices_eq I
  by_cases hlast : i + 1 < r.customers.length + 1
  · have hi_dl : i < (r.vertices I).dropLast.length := by rw [List.length_dropLast]; omega
    have hi1_dl : i + 1 < (r.vertices I).dropLast.length := by rw [List.length_dropLast]; omega
    have hdl : (r.vertices I).dropLast[i]'hi_dl = (r.vertices I).dropLast[i + 1]'hi1_dl := by
      simpa [List.getElem_dropLast] using heq'
    have hidx : (⟨i, hi_dl⟩ : Fin (r.vertices I).dropLast.length) = ⟨i + 1, hi1_dl⟩ :=
      (List.nodup_iff_injective_getElem.mp h.vertices_dropLast_nodup) hdl
    have : i = i + 1 := Fin.mk.inj hidx
    omega
  · have hi_pos : 1 ≤ i := by
      have : 0 < r.customers.length := List.length_pos_iff.mpr h.customers_ne_nil
      omega
    have htl1 : i - 1 < (r.vertices I).tail.length := by rw [List.length_tail]; omega
    have htl2 : i < (r.vertices I).tail.length := by rw [List.length_tail]; omega
    have htl : (r.vertices I).tail[i - 1]'htl1 = (r.vertices I).tail[i]'htl2 := by
      rw [List.getElem_tail, List.getElem_tail]
      simpa [show i - 1 + 1 = i by omega] using heq'
    have hidx : (⟨i - 1, htl1⟩ : Fin (r.vertices I).tail.length) = ⟨i, htl2⟩ :=
      (List.nodup_iff_injective_getElem.mp h.vertices_tail_nodup) htl
    have : i - 1 = i := Fin.mk.inj hidx
    omega

theorem Route.IsFeasibleRoute.load_eq_of_mem_iff {V : Type*} {I : CVRPInstance V} {r r' : Route V}
    (h : r.IsFeasibleRoute I) (hnd' : r'.customers.Nodup)
    (hmem : ∀ c, c ∈ r'.customers ↔ c ∈ r.customers) : r'.load I = r.load I := by
  have hperm : List.Perm r'.customers r.customers :=
    (List.perm_ext_iff_of_nodup hnd' h.customers_nodup).mpr hmem
  exact (hperm.map I.demand).sum_eq

theorem Route.IsFeasibleRoute.of_same_customers {V : Type*} {I : CVRPInstance V} {r r' : Route V}
    (h : r.IsFeasibleRoute I) (hnd' : r'.customers.Nodup)
    (hmem : ∀ c, c ∈ r'.customers ↔ c ∈ r.customers) : r'.IsFeasibleRoute I := by
  refine ⟨?_, hnd', fun hdep ↦ h.depot_notMem ((hmem I.depot).mp hdep), ?_⟩
  · intro hnil
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h.customers_ne_nil
    have := (hmem c).mpr hc
    simp [hnil] at this
  · rw [h.load_eq_of_mem_iff hnd' hmem]
    exact h.load_le

/-- The type of feasible routes for CVRP instance `I`. -/
abbrev FeasibleRoute {V : Type*} (I : CVRPInstance V) : Type _ :=
  { r : Route V // r.IsFeasibleRoute I }

noncomputable instance instFintypeFeasibleRoute {V : Type*} [Fintype V]
    (I : CVRPInstance V) : Fintype (FeasibleRoute I) := by
  let encode : FeasibleRoute I → Σ k : Fin (Fintype.card V + 1), Fin k → V := fun r ↦
    ⟨⟨r.1.customers.length, Nat.lt_succ_of_le r.2.customers_nodup.length_le_card⟩,
      fun i ↦ r.1.customers[i]⟩
  refine Fintype.ofInjective encode fun r₁ r₂ hEq ↦ ?_
  have hlen : r₁.1.customers.length = r₂.1.customers.length :=
    Fin.mk.inj (congrArg Sigma.fst hEq)
  apply Subtype.ext
  apply Route.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hfn :
      HEq (fun j : Fin r₁.1.customers.length ↦ r₁.1.customers[j])
        (fun j : Fin r₂.1.customers.length ↦ r₂.1.customers[j]) :=
    (Sigma.ext_iff.mp hEq).2
  have haux :
      ∀ {k₁ k₂ : ℕ} (f₁ : Fin k₁ → V) (f₂ : Fin k₂ → V),
        k₁ = k₂ → HEq f₁ f₂ → ∀ (j : ℕ) (h₁ : j < k₁) (h₂ : j < k₂),
          f₁ ⟨j, h₁⟩ = f₂ ⟨j, h₂⟩ := by
    rintro k _ f₁ f₂ rfl rfl j h₁ h₂
    rfl
  exact haux (fun j ↦ r₁.1.customers[j]) (fun j ↦ r₂.1.customers[j])
    hlen hfn i hi₁ hi₂

end InstanceAndRoute

section IndicatorsAndSolutions
variable {V : Type*}

/-- Binary visit indicator `a_{ir} ∈ {0, 1}` equal to `1` iff customer `i` is visited on `r`. -/
def Route.customerInd [DecidableEq V] (r : Route V) (i : V) : ℝ :=
  if i ∈ r.customers then 1 else 0

/-- Binary last-customer indicator `b_{ir} ∈ {0, 1}` equal to `1` iff `i` is the last customer
visited by `r` before returning to the depot. -/
def Route.lastCustomerInd [DecidableEq V] (r : Route V) (i : V) : ℝ :=
  if r.customers.getLast? = some i then 1 else 0

lemma Route.customerInd_def [DecidableEq V] (r : Route V) (i : V) :
    r.customerInd i = if i ∈ r.customers then 1 else 0 := rfl

lemma Route.lastCustomerInd_def [DecidableEq V] (r : Route V) (i : V) :
    r.lastCustomerInd i = if r.customers.getLast? = some i then 1 else 0 := rfl

@[simp] theorem Route.customerInd_eq_one_iff [DecidableEq V] {r : Route V} {i : V} :
    r.customerInd i = 1 ↔ i ∈ r.customers := by
  rw [customerInd_def]; split_ifs with h <;> simp [h]

@[simp] theorem Route.customerInd_eq_zero_iff [DecidableEq V] {r : Route V} {i : V} :
    r.customerInd i = 0 ↔ i ∉ r.customers := by
  rw [customerInd_def]; split_ifs with h <;> simp [h]

theorem Route.customerInd_nonneg [DecidableEq V] (r : Route V) (i : V) :
    0 ≤ r.customerInd i := by
  rw [customerInd_def]; split_ifs <;> norm_num

theorem Route.customerInd_le_one [DecidableEq V] (r : Route V) (i : V) :
    r.customerInd i ≤ 1 := by
  rw [customerInd_def]; split_ifs <;> norm_num

@[simp] theorem Route.lastCustomerInd_eq_one_iff [DecidableEq V] {r : Route V} {i : V} :
    r.lastCustomerInd i = 1 ↔ r.customers.getLast? = some i := by
  rw [lastCustomerInd_def]; split_ifs with h <;> simp [h]

@[simp] theorem Route.lastCustomerInd_eq_zero_iff [DecidableEq V] {r : Route V} {i : V} :
    r.lastCustomerInd i = 0 ↔ r.customers.getLast? ≠ some i := by
  rw [lastCustomerInd_def]; split_ifs with h <;> simp [h]

theorem Route.lastCustomerInd_nonneg [DecidableEq V] (r : Route V) (i : V) :
    0 ≤ r.lastCustomerInd i := by
  rw [lastCustomerInd_def]; split_ifs <;> norm_num

theorem Route.lastCustomerInd_le_one [DecidableEq V] (r : Route V) (i : V) :
    r.lastCustomerInd i ≤ 1 := by
  rw [lastCustomerInd_def]; split_ifs <;> norm_num

theorem Route.lastCustomerInd_le_customerInd [DecidableEq V] (r : Route V) (i : V) :
    r.lastCustomerInd i ≤ r.customerInd i := by
  rw [lastCustomerInd_def, customerInd_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (List.mem_of_getLast? h1)).elim
  · exact zero_le_one
  · exact le_rfl

theorem Route.IsFeasibleRoute.lastCustomer_mem_customers [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {r : Route V} (h : r.IsFeasibleRoute I) :
    r.customers.getLast h.customers_ne_nil ∈ I.customers := by
  rw [CVRPInstance.mem_customers_iff]
  intro heq
  exact h.depot_notMem (heq ▸ List.getLast_mem h.customers_ne_nil)

theorem Route.IsFeasibleRoute.sum_lastCustomerInd_eq_one [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {r : Route V} (h : r.IsFeasibleRoute I) :
    ∑ i ∈ I.customers, r.lastCustomerInd i = 1 := by
  let c : V := r.customers.getLast h.customers_ne_nil
  have hc : c ∈ I.customers := h.lastCustomer_mem_customers
  have huniq : ∀ i ∈ I.customers, i ≠ c → r.lastCustomerInd i = 0 := by
    intro i _ hne
    rw [lastCustomerInd_eq_zero_iff, List.getLast?_eq_some_getLast h.customers_ne_nil]
    intro heq
    exact hne (Option.some.inj heq).symm
  rw [Finset.sum_eq_single c huniq (fun hnot ↦ (hnot hc).elim), lastCustomerInd_eq_one_iff,
    List.getLast?_eq_some_getLast h.customers_ne_nil]

/-- A finite set `S` of feasible routes is a feasible F-CVRP solution if `|S| = K`, every
customer in `N` is visited by a unique route in `S`, and total route length is at most `L`. -/
def IsFeasibleSolution [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (S : Finset (FeasibleRoute I)) : Prop :=
  S.card = I.vehicles ∧
    (∀ i ∈ I.customers, ∃! r ∈ S, i ∈ r.1.customers) ∧
    (∑ r ∈ S, r.1.length I) ≤ I.budget

lemma isFeasibleSolution_def [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (S : Finset (FeasibleRoute I)) :
    IsFeasibleSolution I S =
      (S.card = I.vehicles ∧
        (∀ i ∈ I.customers, ∃! r ∈ S, i ∈ r.1.customers) ∧
        (∑ r ∈ S, r.1.length I) ≤ I.budget) := rfl

theorem IsFeasibleSolution.card_eq [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S) : S.card = I.vehicles := hS.1

theorem IsFeasibleSolution.existsUnique_route [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S) {i : V}
    (hi : i ∈ I.customers) : ∃! r ∈ S, i ∈ r.1.customers := hS.2.1 i hi

theorem IsFeasibleSolution.length_le_budget [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S) :
    (∑ r ∈ S, r.1.length I) ≤ I.budget := hS.2.2

theorem IsFeasibleSolution.nonempty [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} (hI : I.IsAdmissible) (hS : IsFeasibleSolution I S) :
    S.Nonempty :=
  Finset.card_pos.mp (hS.card_eq.symm ▸ hI.vehicles_pos)

theorem Route.IsFeasibleRoute.mem_customers [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {r : Route V} (h : r.IsFeasibleRoute I) {c : V} (hc : c ∈ r.customers) : c ∈ I.customers := by
  rw [CVRPInstance.mem_customers_iff]
  intro heq
  exact h.depot_notMem (heq ▸ hc)

theorem IsFeasibleSolution.eq_of_mem_mem [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S)
    {r₁ r₂ : FeasibleRoute I} (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S) {c : V}
    (hc₁ : c ∈ r₁.1.customers) (hc₂ : c ∈ r₂.1.customers) : r₁ = r₂ := by
  have hcI : c ∈ I.customers := r₁.2.mem_customers hc₁
  obtain ⟨r₀, _, hr₀uniq⟩ := hS.existsUnique_route hcI
  exact (hr₀uniq r₁ ⟨hr₁, hc₁⟩).trans (hr₀uniq r₂ ⟨hr₂, hc₂⟩).symm

theorem IsFeasibleSolution.sum_customerInd_eq_one [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S)
    {i : V} (hi : i ∈ I.customers) : ∑ r ∈ S, r.1.customerInd i = 1 := by
  obtain ⟨r₀, ⟨hr₀S, hir₀⟩, hr₀uniq⟩ := hS.existsUnique_route hi
  have hzero : ∀ r ∈ S, r ≠ r₀ → r.1.customerInd i = 0 := by
    intro r hrS hne
    rw [Route.customerInd_eq_zero_iff]
    intro hi'
    exact hne (hr₀uniq r ⟨hrS, hi'⟩)
  rw [Finset.sum_eq_single r₀ hzero (fun hnot ↦ (hnot hr₀S).elim),
    Route.customerInd_eq_one_iff]
  exact hir₀

theorem IsFeasibleSolution.sum_lastCustomerInd_eq_one_of_mem [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S)
    {r : FeasibleRoute I} (hrS : r ∈ S) {i : V} (hlast : r.1.customers.getLast? = some i) :
    ∑ r' ∈ S, r'.1.lastCustomerInd i = 1 := by
  have hir : i ∈ r.1.customers := List.mem_of_getLast? hlast
  have hzero : ∀ r' ∈ S, r' ≠ r → r'.1.lastCustomerInd i = 0 := by
    intro r' hr'S hne
    rw [Route.lastCustomerInd_eq_zero_iff]
    intro hlast'
    exact hne (hS.eq_of_mem_mem hr'S hrS (List.mem_of_getLast? hlast') hir)
  rw [Finset.sum_eq_single r hzero (fun hnot ↦ (hnot hrS).elim),
    Route.lastCustomerInd_eq_one_iff]
  exact hlast

theorem IsFeasibleSolution.sum_lastCustomerInd_eq_zero_of_not_last [DecidableEq V]
    {I : CVRPInstance V} (S : Finset (FeasibleRoute I)) {i : V}
    (hno : ∀ r ∈ S, r.1.customers.getLast? ≠ some i) :
    ∑ r ∈ S, r.1.lastCustomerInd i = 0 :=
  Finset.sum_eq_zero fun r hr ↦ Route.lastCustomerInd_eq_zero_iff.mpr (hno r hr)

theorem IsFeasibleSolution.sum_lastCustomerInd_le_one [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S) (i : V) :
    ∑ r ∈ S, r.1.lastCustomerInd i ≤ 1 := by
  by_cases h : ∃ r ∈ S, r.1.customers.getLast? = some i
  · obtain ⟨r, hrS, hlast⟩ := h
    rw [hS.sum_lastCustomerInd_eq_one_of_mem hrS hlast]
  · push Not at h
    rw [sum_lastCustomerInd_eq_zero_of_not_last S h]
    norm_num

theorem IsFeasibleSolution.sum_length_lastCustomerInd_eq [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {S : Finset (FeasibleRoute I)} (hS : IsFeasibleSolution I S)
    {r : FeasibleRoute I} (hrS : r ∈ S) {i : V} (hlast : r.1.customers.getLast? = some i) :
    ∑ r' ∈ S, r'.1.length I * r'.1.lastCustomerInd i = r.1.length I := by
  have hir : i ∈ r.1.customers := List.mem_of_getLast? hlast
  have hzero : ∀ r' ∈ S, r' ≠ r → r'.1.length I * r'.1.lastCustomerInd i = 0 := by
    intro r' hr'S hne
    have h0 : r'.1.lastCustomerInd i = 0 := by
      rw [Route.lastCustomerInd_eq_zero_iff]
      intro hlast'
      exact hne (hS.eq_of_mem_mem hr'S hrS (List.mem_of_getLast? hlast') hir)
    rw [h0, mul_zero]
  rw [Finset.sum_eq_single r hzero (fun hnot ↦ (hnot hrS).elim),
    Route.lastCustomerInd_eq_one_iff.mpr hlast, mul_one]

/-- Total travel distance `∑_{r ∈ S} l_r` of a route collection `S`. -/
def solutionLength (I : CVRPInstance V) (S : Finset (FeasibleRoute I)) : ℝ :=
  ∑ r ∈ S, r.1.length I

lemma solutionLength_def (I : CVRPInstance V) (S : Finset (FeasibleRoute I)) :
    solutionLength I S = ∑ r ∈ S, r.1.length I := rfl

/-- The fairness range objective `max_{r ∈ S} l_r - min_{r ∈ S} l_r` of a nonempty route
collection `S`. -/
noncomputable def solutionRange (I : CVRPInstance V) (S : Finset (FeasibleRoute I))
    (hS : S.Nonempty) : ℝ :=
  (S.image fun r ↦ r.1.length I).max' (hS.image _) -
    (S.image fun r ↦ r.1.length I).min' (hS.image _)

lemma solutionRange_def (I : CVRPInstance V) (S : Finset (FeasibleRoute I)) (hS : S.Nonempty) :
    solutionRange I S hS =
      (S.image fun r ↦ r.1.length I).max' (hS.image _) -
        (S.image fun r ↦ r.1.length I).min' (hS.image _) := rfl

theorem solutionRange_nonneg (I : CVRPInstance V) (S : Finset (FeasibleRoute I))
    (hS : S.Nonempty) : 0 ≤ solutionRange I S hS := by
  rw [solutionRange_def, sub_nonneg]
  exact Finset.min'_le_max' _ (hS.image _)

theorem sub_le_solutionRange (I : CVRPInstance V) {S : Finset (FeasibleRoute I)} (hS : S.Nonempty)
    {r₁ r₂ : FeasibleRoute I} (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S) :
    r₁.1.length I - r₂.1.length I ≤ solutionRange I S hS := by
  rw [solutionRange_def]
  let f : FeasibleRoute I → ℝ := fun r ↦ r.1.length I
  have h1 : f r₁ ≤ (S.image f).max' (hS.image f) :=
    Finset.le_max' (S.image f) (f r₁) (Finset.mem_image_of_mem f hr₁)
  have h2 : (S.image f).min' (hS.image f) ≤ f r₂ :=
    Finset.min'_le (S.image f) (f r₂) (Finset.mem_image_of_mem f hr₂)
  linarith

theorem solutionRange_le_of_bounds (I : CVRPInstance V) {S : Finset (FeasibleRoute I)}
    (hS : S.Nonempty) {η γ : ℝ} (hhi : ∀ r ∈ S, r.1.length I ≤ η)
    (hlo : ∀ r ∈ S, γ ≤ r.1.length I) :
    solutionRange I S hS ≤ η - γ := by
  rw [solutionRange_def]
  let f : FeasibleRoute I → ℝ := fun r ↦ r.1.length I
  have hmax : (S.image f).max' (hS.image f) ≤ η := by
    refine Finset.max'_le (S.image f) (hS.image f) η fun x hx ↦ ?_
    obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hx
    exact hhi r hrS
  have hmin : γ ≤ (S.image f).min' (hS.image f) := by
    refine Finset.le_min' (S.image f) (hS.image f) γ fun x hx ↦ ?_
    obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hx
    exact hlo r hrS
  linarith

end IndicatorsAndSolutions

section TSPOptimalityAndSurgery
variable {V : Type*}

/-- A route `r` is TSP-optimal if no feasible route visiting the exact same customers has
strictly smaller length. -/
def IsTSPOptimalRoute (I : CVRPInstance V) (r : Route V) : Prop :=
  ∀ r' : Route V, r'.IsFeasibleRoute I → (∀ c, c ∈ r'.customers ↔ c ∈ r.customers) →
    r.length I ≤ r'.length I

/-- A route `r` is TSP-violating if some feasible route visiting the exact same customers has
strictly smaller length. -/
def IsTSPViolatingRoute (I : CVRPInstance V) (r : Route V) : Prop :=
  ∃ r' : Route V, r'.IsFeasibleRoute I ∧ (∀ c, c ∈ r'.customers ↔ c ∈ r.customers) ∧
    r'.length I < r.length I

lemma isTSPOptimalRoute_def (I : CVRPInstance V) (r : Route V) :
    IsTSPOptimalRoute I r =
      ∀ r' : Route V, r'.IsFeasibleRoute I → (∀ c, c ∈ r'.customers ↔ c ∈ r.customers) →
        r.length I ≤ r'.length I := rfl

lemma isTSPViolatingRoute_def (I : CVRPInstance V) (r : Route V) :
    IsTSPViolatingRoute I r =
      ∃ r' : Route V, r'.IsFeasibleRoute I ∧ (∀ c, c ∈ r'.customers ↔ c ∈ r.customers) ∧
        r'.length I < r.length I := rfl

theorem isTSPViolatingRoute_iff_not_isTSPOptimalRoute {I : CVRPInstance V} {r : Route V} :
    IsTSPViolatingRoute I r ↔ ¬ IsTSPOptimalRoute I r := by
  rw [isTSPViolatingRoute_def, isTSPOptimalRoute_def]
  push Not
  rfl

private lemma route_vertices_of_pathInterior_ends {I : CVRPInstance V} {P : List V}
    (hPlen : 2 ≤ P.length) (hPhead : P.head? = some I.depot)
    (hPlast : P.getLast? = some I.depot) :
    (⟨Digraph.pathInterior P⟩ : Route V).vertices I = P := by
  cases P with
  | nil => simp at hPlen
  | cons p₀ prest =>
    cases prest with
    | nil => simp at hPlen
    | cons p₁ prest' =>
      have hp0 : p₀ = I.depot := Option.some.inj (by simpa using hPhead)
      have hne : p₁ :: prest' ≠ [] := List.cons_ne_nil _ _
      have hplast : (p₁ :: prest').getLast hne = I.depot := Option.some.inj <| by
        simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne] using hPlast
      have hdl : (p₁ :: prest').dropLast ++ [I.depot] = p₁ :: prest' := by
        rw [← hplast]; exact List.dropLast_append_getLast hne
      rw [Route.vertices, hp0, Digraph.pathInterior_def]
      simp [hdl]

/-- Exact Held–Karp characterization of TSP-optimality for feasible routes. -/
theorem isTSPOptimalRoute_iff_heldKarpDP [DecidableEq V] {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) :
    IsTSPOptimalRoute I r ↔
      r.length I = heldKarpDP I.dist I.depot r.customers.toFinset I.depot := by
  have hle_dp : heldKarpDP I.dist I.depot r.customers.toFinset I.depot ≤ r.length I :=
    heldKarpDP_le_pathWeight' I.dist
      (by have := hr.three_le_vertices_length; omega)
      (r.vertices_head? I) (r.vertices_getLast? I)
      (by rw [r.pathInterior_vertices I]; exact hr.customers_nodup)
      (by rw [r.pathInterior_vertices I])
  constructor
  · intro hopt
    obtain ⟨P, hPlen, hPhead, hPlast, hPnd, hPset, hPw⟩ :=
      exists_pathWeight_eq_heldKarpDP' I.dist I.depot r.customers.toFinset I.depot
    let r' : Route V := ⟨Digraph.pathInterior P⟩
    have hmem : ∀ c, c ∈ r'.customers ↔ c ∈ r.customers := by
      intro c
      simpa [r', List.mem_toFinset] using Finset.ext_iff.mp hPset c
    have hr' : r'.IsFeasibleRoute I := hr.of_same_customers hPnd hmem
    have hPvert : r'.vertices I = P := route_vertices_of_pathInterior_ends hPlen hPhead hPlast
    have hr'len : r'.length I = heldKarpDP I.dist I.depot r.customers.toFinset I.depot := by
      rw [Route.length_def, hPvert, hPw]
    exact le_antisymm (hr'len ▸ hopt r' hr' hmem) hle_dp
  · intro heq r' hr' hmem
    have hset : r'.customers.toFinset = r.customers.toFinset := by
      ext c; simp [hmem c]
    have hdp_le : heldKarpDP I.dist I.depot r'.customers.toFinset I.depot ≤ r'.length I :=
      heldKarpDP_le_pathWeight' I.dist
        (by have := hr'.three_le_vertices_length; omega)
        (r'.vertices_head? I) (r'.vertices_getLast? I)
        (by rw [r'.pathInterior_vertices I]; exact hr'.customers_nodup)
        (by rw [r'.pathInterior_vertices I])
    rw [heq, ← hset]
    exact hdp_le

/-- Every feasible route `r` admits a TSP-optimal counterpart visiting the exact same customer set
with length at most `r.length I`. -/
theorem exists_tspOptimalRoute_same_customers {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) :
    ∃ r' : FeasibleRoute I,
      (∀ c, c ∈ r'.1.customers ↔ c ∈ r.customers) ∧
      IsTSPOptimalRoute I r'.1 ∧
      r'.1.length I ≤ r.length I := by
  classical
  obtain ⟨P, hPlen, hPhead, hPlast, hPnd, hPset, hPw⟩ :=
    exists_pathWeight_eq_heldKarpDP' I.dist I.depot r.customers.toFinset I.depot
  let r' : Route V := ⟨Digraph.pathInterior P⟩
  have hmem : ∀ c, c ∈ r'.customers ↔ c ∈ r.customers := by
    intro c; simpa [r', List.mem_toFinset] using Finset.ext_iff.mp hPset c
  have hr' : r'.IsFeasibleRoute I := hr.of_same_customers hPnd hmem
  have hPvert : r'.vertices I = P := route_vertices_of_pathInterior_ends hPlen hPhead hPlast
  have hset' : r'.customers.toFinset = r.customers.toFinset := by ext c; simp [hmem c]
  have hr'len : r'.length I = heldKarpDP I.dist I.depot r.customers.toFinset I.depot := by
    rw [Route.length_def, hPvert, hPw]
  have hr'opt : IsTSPOptimalRoute I r' :=
    (isTSPOptimalRoute_iff_heldKarpDP hr').mpr (by rw [hr'len, hset'])
  have hle_dp : heldKarpDP I.dist I.depot r.customers.toFinset I.depot ≤ r.length I :=
    heldKarpDP_le_pathWeight' I.dist
      (by have := hr.three_le_vertices_length; omega)
      (r.vertices_head? I) (r.vertices_getLast? I)
      (by rw [r.pathInterior_vertices I]; exact hr.customers_nodup)
      (by rw [r.pathInterior_vertices I])
  exact ⟨⟨r', hr'⟩, hmem, hr'opt, hr'len ▸ hle_dp⟩

/-- A feasible solution to F-CVRP-TSP is a feasible F-CVRP solution in which every selected route
is TSP-optimal. -/
def IsFVRPTSPSolution [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (S : Finset (FeasibleRoute I)) : Prop :=
  IsFeasibleSolution I S ∧ ∀ r ∈ S, IsTSPOptimalRoute I r.1

lemma isFVRPTSPSolution_def [Fintype V] [DecidableEq V] (I : CVRPInstance V)
    (S : Finset (FeasibleRoute I)) :
    IsFVRPTSPSolution I S = (IsFeasibleSolution I S ∧ ∀ r ∈ S, IsTSPOptimalRoute I r.1) := rfl

theorem IsFVRPTSPSolution.isFeasibleSolution [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} (h : IsFVRPTSPSolution I S) : IsFeasibleSolution I S := h.1

theorem IsFVRPTSPSolution.tspOptimal [Fintype V] [DecidableEq V] {I : CVRPInstance V}
    {S : Finset (FeasibleRoute I)} (h : IsFVRPTSPSolution I S) {r : FeasibleRoute I}
    (hr : r ∈ S) : IsTSPOptimalRoute I r.1 := h.2 r hr

/-- Admissible route-subpath predicate capturing the depot-free-interior condition
`\eqref{aspt:depot}` (`v_2, ..., v_{p-1} ≠ depot`), duplicate-free interior disjoint from endpoints,
and closing only at the depot (`v_1 = v_p` implies `p ≥ 3` and `v_1 = depot`). -/
def IsRouteSubpath (I : CVRPInstance V) (P : List V) : Prop :=
  2 ≤ P.length ∧
    (Digraph.pathInterior P).Nodup ∧
    (∀ v ∈ Digraph.pathInterior P, v ≠ I.depot) ∧
    (∀ h : P ≠ [], P.head h ∉ Digraph.pathInterior P) ∧
    (∀ h : P ≠ [], P.getLast h ∉ Digraph.pathInterior P) ∧
    (∀ h : P ≠ [], P.head h = P.getLast h → 3 ≤ P.length ∧ P.head h = I.depot)

lemma isRouteSubpath_def (I : CVRPInstance V) (P : List V) :
    IsRouteSubpath I P =
      (2 ≤ P.length ∧
        (Digraph.pathInterior P).Nodup ∧
        (∀ v ∈ Digraph.pathInterior P, v ≠ I.depot) ∧
        (∀ h : P ≠ [], P.head h ∉ Digraph.pathInterior P) ∧
        (∀ h : P ≠ [], P.getLast h ∉ Digraph.pathInterior P) ∧
        (∀ h : P ≠ [], P.head h = P.getLast h → 3 ≤ P.length ∧ P.head h = I.depot)) := rfl

private lemma split_ends_of_two_le {P : List V} (h : 2 ≤ P.length) :
    let hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    P = [P.head hne] ++ Digraph.pathInterior P ++ [P.getLast hne] := by
  cases P with
  | nil => simp at h
  | cons a rest =>
    cases rest with
    | nil => simp at h
    | cons b rest' =>
      have hne_tail : b :: rest' ≠ [] := List.cons_ne_nil _ _
      rw [Digraph.pathInterior_def]
      simp only [List.head_cons, List.tail_cons, List.getLast_cons_cons, List.singleton_append]
      congr 1
      exact (List.dropLast_append_getLast hne_tail).symm

theorem IsRouteSubpath.dropLast_nodup {I : CVRPInstance V} {P : List V}
    (hP : IsRouteSubpath I P) : P.dropLast.Nodup := by
  have h2 := hP.1
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hsplit := split_ends_of_two_le h2
  have hdl : P.dropLast = P.head hne :: Digraph.pathInterior P := by
    conv_lhs => rw [hsplit]
    rw [List.dropLast_append_of_ne_nil (by simp : ([P.getLast hne] : List V) ≠ [])]
    simp
  rw [hdl]
  exact List.nodup_cons.mpr ⟨hP.2.2.2.1 hne, hP.2.1⟩

theorem IsRouteSubpath.tail_nodup {I : CVRPInstance V} {P : List V}
    (hP : IsRouteSubpath I P) : P.tail.Nodup := by
  have h2 := hP.1
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hsplit := split_ends_of_two_le h2
  have htl : P.tail = Digraph.pathInterior P ++ [P.getLast hne] := by
    conv_lhs => rw [hsplit]
    simp
  rw [htl]
  exact List.nodup_append.mpr ⟨hP.2.1, List.nodup_singleton _, fun x hx y hy hxy ↦ by
    simp only [List.mem_singleton] at hy
    exact hP.2.2.2.2.1 hne (hy ▸ hxy ▸ hx)⟩

theorem IsRouteSubpath.pathArcs_nodup {I : CVRPInstance V} {P : List V}
    (hP : IsRouteSubpath I P) : (pathArcs P).Nodup :=
  pathArcs_nodup_of_dropLast_nodup hP.dropLast_nodup

theorem IsRouteSubpath.arc_fst_ne_snd {I : CVRPInstance V} {P : List V}
    (hP : IsRouteSubpath I P) {a : V × V} (ha : a ∈ pathArcs P) : a.1 ≠ a.2 := by
  rw [mem_pathArcs_iff_exists] at ha
  obtain ⟨i, hi, h1, h2⟩ := ha
  intro heq
  have heq' : P[i]'(by omega) = P[i + 1]'hi := h1.trans (heq.trans h2.symm)
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases hlast : i + 1 < P.length - 1
  · have hi_dl : i < P.dropLast.length := by rw [List.length_dropLast]; omega
    have hi1_dl : i + 1 < P.dropLast.length := by rw [List.length_dropLast]; omega
    have hdl : P.dropLast[i]'hi_dl = P.dropLast[i + 1]'hi1_dl := by
      simpa [List.getElem_dropLast] using heq'
    have hidx : (⟨i, hi_dl⟩ : Fin P.dropLast.length) = ⟨i + 1, hi1_dl⟩ :=
      (List.nodup_iff_injective_getElem.mp hP.dropLast_nodup) hdl
    have : i = i + 1 := Fin.mk.inj hidx
    omega
  · by_cases h0 : i = 0
    · have hlen2 : P.length = 2 := by omega
      have hhead : P.head hne = P[0]'(by omega) := List.head_eq_getElem_zero hne
      have hget : P.getLast hne = P[1]'(by omega) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hhl : P.head hne = P.getLast hne := by rw [hhead, hget]; simpa [h0] using heq'
      have := (hP.2.2.2.2.2 hne hhl).1
      omega
    · have htl1 : i - 1 < P.tail.length := by rw [List.length_tail]; omega
      have htl2 : i < P.tail.length := by rw [List.length_tail]; omega
      have htl : P.tail[i - 1]'htl1 = P.tail[i]'htl2 := by
        rw [List.getElem_tail, List.getElem_tail]
        simpa [show i - 1 + 1 = i by omega] using heq'
      have hidx : (⟨i - 1, htl1⟩ : Fin P.tail.length) = ⟨i, htl2⟩ :=
        (List.nodup_iff_injective_getElem.mp hP.tail_nodup) htl
      have : i - 1 = i := Fin.mk.inj hidx
      omega

private lemma pathInterior_append_both_nonempty {A M B : List V} (hA : A ≠ []) (hB : B ≠ []) :
    Digraph.pathInterior (A ++ M ++ B) = A.tail ++ M ++ B.dropLast := by
  rw [Digraph.pathInterior_def, List.append_assoc, List.tail_append_of_ne_nil hA,
    ← List.append_assoc, List.dropLast_append_of_ne_nil hB]

theorem route_vertices_isRouteSubpath {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) : IsRouteSubpath I (r.vertices I) := by
  refine ⟨by have := hr.three_le_vertices_length; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r.pathInterior_vertices I]; exact hr.customers_nodup
  · intro v hv heq
    rw [r.pathInterior_vertices I] at hv
    exact hr.depot_notMem (heq ▸ hv)
  · intro _
    rw [r.pathInterior_vertices I]
    exact hr.depot_notMem
  · intro hne
    rw [r.pathInterior_vertices I]
    have hlast : (r.vertices I).getLast hne = I.depot := by simp [Route.vertices]
    rw [hlast]
    exact hr.depot_notMem
  · intro _ _
    exact ⟨hr.three_le_vertices_length, rfl⟩

/-- Every contiguous subpath of length `≥ 2` of a feasible route satisfies `IsRouteSubpath`. -/
theorem IsRouteSubpath.of_infix {I : CVRPInstance V} {r : Route V} (hr : r.IsFeasibleRoute I)
    {pre P suf : List V} (heq : pre ++ P ++ suf = r.vertices I) (hP : 2 ≤ P.length) :
    IsRouteSubpath I P := by
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  let A : List V := pre ++ [P.head hPne]
  let B : List V := [P.getLast hPne] ++ suf
  have hA : A ≠ [] := by simp [A]
  have hB : B ≠ [] := by simp [B]
  have hsplit : pre ++ P ++ suf = A ++ Digraph.pathInterior P ++ B := by
    have h1 := split_ends_of_two_le hP
    conv_lhs => rw [h1]
    simp only [A, B, List.append_assoc]
  have hcust : A.tail ++ Digraph.pathInterior P ++ B.dropLast = r.customers := by
    rw [← pathInterior_append_both_nonempty hA hB, ← hsplit, heq, r.pathInterior_vertices I]
  have hcust_nd : (A.tail ++ Digraph.pathInterior P ++ B.dropLast).Nodup :=
    hcust ▸ hr.customers_nodup
  have hint_nd : (Digraph.pathInterior P).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp hcust_nd).1).2.1
  have hint_sub : Digraph.pathInterior P ⊆ r.customers := fun v hv ↦ by
    rw [← hcust]
    simp [List.mem_append, hv]
  have hint_dep : ∀ v ∈ Digraph.pathInterior P, v ≠ I.depot := fun v hv heq' ↦
    hr.depot_notMem (heq' ▸ hint_sub hv)
  have hhead_not : P.head hPne ∉ Digraph.pathInterior P := by
    intro hmem
    cases pre with
    | nil => exact hint_dep _ hmem (by
        have h0 : P.head hPne = (r.vertices I).head (r.vertices_ne_nil I) := by
          have := congrArg List.head? heq
          simp only [List.nil_append, List.head?_append_of_ne_nil _ hPne,
            List.head?_eq_some_head hPne, Route.vertices_head?, Option.some.injEq] at this
          exact this
        exact h0)
    | cons p₀ prest =>
      have hmem_A : P.head hPne ∈ A.tail := by simp [A]
      have hdisj := (List.nodup_append.mp (List.nodup_append.mp hcust_nd).1).2.2
      exact hdisj (P.head hPne) hmem_A (P.head hPne) hmem rfl
  have hlast_not : P.getLast hPne ∉ Digraph.pathInterior P := by
    intro hmem
    cases suf with
    | nil => exact hint_dep _ hmem (by
        have h0 : (r.vertices I).getLast (r.vertices_ne_nil I) = I.depot := by
          simp [Route.vertices]
        have h1 : P.getLast hPne = (r.vertices I).getLast (r.vertices_ne_nil I) := by
          have := congrArg List.getLast? heq
          simp only [List.append_nil, List.getLast?_append_of_ne_nil _ hPne,
            List.getLast?_eq_some_getLast hPne, Route.vertices_getLast?, Option.some.injEq] at this
          exact this.trans h0.symm
        exact h1.trans h0)
    | cons s₀ srest =>
      have hmem_B : P.getLast hPne ∈ B.dropLast := by
        simp [B, List.dropLast_cons_of_ne_nil (List.cons_ne_nil s₀ srest)]
      have hdisj := (List.nodup_append.mp hcust_nd).2.2
      exact hdisj (P.getLast hPne) (by simp [List.mem_append, hmem]) (P.getLast hPne) hmem_B rfl
  have hclose : P.head hPne = P.getLast hPne → 3 ≤ P.length ∧ P.head hPne = I.depot := by
    intro hhl
    have hpre_nil : pre = [] := by
      by_contra hne_pre
      cases pre with
      | nil => exact hne_pre rfl
      | cons p₀ prest =>
        cases suf with
        | nil =>
          have hlast0 : P.getLast hPne = I.depot := by
            have := congrArg List.getLast? heq
            simp only [List.append_nil, List.getLast?_append_of_ne_nil _ hPne,
              List.getLast?_eq_some_getLast hPne, Route.vertices_getLast?,
              Option.some.injEq] at this
            exact this
          have hmemA : P.head hPne ∈ A.tail := by simp [A]
          have hmem_r : P.head hPne ∈ r.customers := by
            rw [← hcust]; simp [List.mem_append, hmemA]
          exact hr.depot_notMem ((hhl.trans hlast0) ▸ hmem_r)
        | cons s₀ srest =>
          have hmemA : P.head hPne ∈ A.tail := by simp [A]
          have hmemB : P.getLast hPne ∈ B.dropLast := by
            simp [B, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
          have hdisj := (List.nodup_append.mp hcust_nd).2.2
          exact hdisj (P.head hPne) (by simp [List.mem_append, hmemA]) (P.getLast hPne) hmemB hhl
    have hsuf_nil : suf = [] := by
      by_contra hne_suf
      cases suf with
      | nil => exact hne_suf rfl
      | cons s₀ srest =>
        have hhead0 : P.head hPne = I.depot := by
          have := congrArg List.head? heq
          simp only [hpre_nil, List.nil_append, List.head?_append_of_ne_nil _ hPne,
            List.head?_eq_some_head hPne, Route.vertices_head?, Option.some.injEq] at this
          exact this
        have hmemB : P.getLast hPne ∈ B.dropLast := by
          simp [B, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
        have hmem_r : P.getLast hPne ∈ r.customers := by
          rw [← hcust]; simp [List.mem_append, hmemB]
        exact hr.depot_notMem ((hhl.symm.trans hhead0) ▸ hmem_r)
    rw [hpre_nil, hsuf_nil, List.nil_append, List.append_nil] at heq
    have hlen3 : 3 ≤ P.length := by rw [heq]; exact hr.three_le_vertices_length
    have hhd0 : P.head hPne = I.depot := by
      have := congrArg List.head? heq
      rw [List.head?_eq_some_head hPne, Route.vertices_head?, Option.some.injEq] at this
      exact this
    exact ⟨hlen3, hhd0⟩
  exact ⟨hP, hint_nd, hint_dep, fun _ ↦ hhead_not, fun _ ↦ hlast_not, fun _ ↦ hclose⟩

/-- A path `P` is a TSP-violating route subpath if `IsRouteSubpath I P` holds and there exists a
strictly shorter path `P'` with matching endpoints and duplicate-free interior over the exact same
interior nodes. -/
def IsTSPViolatingPath (I : CVRPInstance V) (P : List V) : Prop :=
  IsRouteSubpath I P ∧
    ∃ P' : List V,
      2 ≤ P'.length ∧ P'.head? = P.head? ∧ P'.getLast? = P.getLast? ∧
      (Digraph.pathInterior P').Nodup ∧
      (∀ v, v ∈ Digraph.pathInterior P' ↔ v ∈ Digraph.pathInterior P) ∧
      pathWeight I.dist P' < pathWeight I.dist P

lemma isTSPViolatingPath_def (I : CVRPInstance V) (P : List V) :
    IsTSPViolatingPath I P =
      (IsRouteSubpath I P ∧
        ∃ P' : List V,
          2 ≤ P'.length ∧ P'.head? = P.head? ∧ P'.getLast? = P.getLast? ∧
          (Digraph.pathInterior P').Nodup ∧
          (∀ v, v ∈ Digraph.pathInterior P' ↔ v ∈ Digraph.pathInterior P) ∧
          pathWeight I.dist P' < pathWeight I.dist P) := rfl

theorem isTSPViolatingPath_iff_heldKarpDP_lt [DecidableEq V] {I : CVRPInstance V} {P : List V} :
    IsTSPViolatingPath I P ↔
      IsRouteSubpath I P ∧
        ∃ s t : V, P.head? = some s ∧ P.getLast? = some t ∧
          heldKarpDP I.dist s (Digraph.pathInterior P).toFinset t < pathWeight I.dist P := by
  constructor
  · rintro ⟨hP, P', hP'len, hP'head, hP'last, hP'nd, hP'mem, hP'lt⟩
    have hPne : P ≠ [] := List.ne_nil_of_length_pos (by have := hP.1; omega)
    refine ⟨hP, P.head hPne, P.getLast hPne, List.head?_eq_some_head hPne,
      List.getLast?_eq_some_getLast hPne, ?_⟩
    rw [heldKarpDP_lt_iff_exists_shorter]
    refine ⟨P', hP'len, hP'head.trans (List.head?_eq_some_head hPne),
      hP'last.trans (List.getLast?_eq_some_getLast hPne), hP'nd, ?_, hP'lt⟩
    ext v; simp [hP'mem v]
  · rintro ⟨hP, s, t, hs, ht, hlt⟩
    rw [heldKarpDP_lt_iff_exists_shorter] at hlt
    obtain ⟨P', hP'len, hP'head, hP'last, hP'nd, hP'set, hP'lt⟩ := hlt
    refine ⟨hP, P', hP'len, hP'head.trans hs.symm, hP'last.trans ht.symm, hP'nd, ?_, hP'lt⟩
    intro v
    simpa [List.mem_toFinset] using Finset.ext_iff.mp hP'set v

theorem isTSPViolatingRoute_iff_isTSPViolatingPath_vertices {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) :
    IsTSPViolatingRoute I r ↔ IsTSPViolatingPath I (r.vertices I) := by
  constructor
  · rintro ⟨r', hr', hmem, hlt⟩
    refine ⟨route_vertices_isRouteSubpath hr, r'.vertices I,
      by have := hr'.three_le_vertices_length; omega, rfl,
      (r'.vertices_getLast? I).trans (r.vertices_getLast? I).symm,
      by rw [r'.pathInterior_vertices I]; exact hr'.customers_nodup, ?_, hlt⟩
    intro v
    rw [r'.pathInterior_vertices I, r.pathInterior_vertices I]
    exact hmem v
  · rintro ⟨_, P', hP'len, hP'head, hP'last, hP'nd, hP'mem, hP'lt⟩
    let r' : Route V := ⟨Digraph.pathInterior P'⟩
    have hmem : ∀ c, c ∈ r'.customers ↔ c ∈ r.customers := by
      intro c
      simpa [r', r.pathInterior_vertices I] using hP'mem c
    have hr' : r'.IsFeasibleRoute I := hr.of_same_customers hP'nd hmem
    have hPvert : r'.vertices I = P' :=
      route_vertices_of_pathInterior_ends hP'len hP'head (hP'last.trans (r.vertices_getLast? I))
    exact ⟨r', hr', hmem, by rw [Route.length_def, hPvert]; exact hP'lt⟩

/-- Infix surgery theorem: replacing any subpath `P` inside a feasible route `r` by a strictly
shorter path `P'` with matching endpoints and duplicate-free interior over the same interior nodes
yields a feasible route `r'` serving the same customers with strictly smaller length. -/
theorem exists_shorter_route_of_infix {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) {pre P P' suf : List V} (heq : pre ++ P ++ suf = r.vertices I)
    (hP : 2 ≤ P.length) (hP' : 2 ≤ P'.length)
    (hhead : P'.head? = P.head?) (hlast : P'.getLast? = P.getLast?)
    (hP'nd : (Digraph.pathInterior P').Nodup)
    (hP'mem : ∀ v, v ∈ Digraph.pathInterior P' ↔ v ∈ Digraph.pathInterior P)
    (hlt : pathWeight I.dist P' < pathWeight I.dist P) :
    ∃ r' : Route V,
      r'.IsFeasibleRoute I ∧
      (∀ c, c ∈ r'.customers ↔ c ∈ r.customers) ∧
      r'.length I < r.length I := by
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hP'ne : P' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hhd_eq : P'.head hP'ne = P.head hPne := Option.some.inj <| by
    rw [← List.head?_eq_some_head hP'ne, ← List.head?_eq_some_head hPne, hhead]
  have hlt_eq : P'.getLast hP'ne = P.getLast hPne := Option.some.inj <| by
    rw [← List.getLast?_eq_some_getLast hP'ne, ← List.getLast?_eq_some_getLast hPne, hlast]
  let A : List V := pre ++ [P.head hPne]
  let B : List V := [P.getLast hPne] ++ suf
  have hA : A ≠ [] := by simp [A]
  have hB : B ≠ [] := by simp [B]
  have hsplit1 : pre ++ P ++ suf = A ++ Digraph.pathInterior P ++ B := by
    conv_lhs => rw [split_ends_of_two_le hP]
    simp only [A, B, List.append_assoc]
  have hsplit2 : pre ++ P' ++ suf = A ++ Digraph.pathInterior P' ++ B := by
    conv_lhs => rw [split_ends_of_two_le hP', hhd_eq, hlt_eq]
    simp only [A, B, List.append_assoc]
  have hint1 : A.tail ++ Digraph.pathInterior P ++ B.dropLast = r.customers := by
    rw [← pathInterior_append_both_nonempty hA hB, ← hsplit1, heq, r.pathInterior_vertices I]
  have hint2 : Digraph.pathInterior (pre ++ P' ++ suf) =
      A.tail ++ Digraph.pathInterior P' ++ B.dropLast := by
    rw [hsplit2, pathInterior_append_both_nonempty hA hB]
  let r' : Route V := ⟨Digraph.pathInterior (pre ++ P' ++ suf)⟩
  have hcust_nd : (A.tail ++ Digraph.pathInterior P ++ B.dropLast).Nodup :=
    hint1 ▸ hr.customers_nodup
  have hndA_P : (A.tail ++ Digraph.pathInterior P).Nodup := (List.nodup_append.mp hcust_nd).1
  have hndA : A.tail.Nodup := (List.nodup_append.mp hndA_P).1
  have hdisjAP' : ∀ a ∈ A.tail, ∀ b ∈ Digraph.pathInterior P', a ≠ b := fun a ha b hb ↦
    (List.nodup_append.mp hndA_P).2.2 a ha b ((hP'mem b).mp hb)
  have hndA_P' : (A.tail ++ Digraph.pathInterior P').Nodup :=
    List.nodup_append.mpr ⟨hndA, hP'nd, hdisjAP'⟩
  have hndB : B.dropLast.Nodup := (List.nodup_append.mp hcust_nd).2.1
  have hdisjAP'_B :
      ∀ a ∈ A.tail ++ Digraph.pathInterior P', ∀ b ∈ B.dropLast, a ≠ b := by
    intro a ha b hb
    have ha1 : a ∈ A.tail ++ Digraph.pathInterior P := by
      rw [List.mem_append] at ha ⊢
      exact ha.imp id (hP'mem a).mp
    exact (List.nodup_append.mp hcust_nd).2.2 a ha1 b hb
  have hr'nd : r'.customers.Nodup := by
    change (Digraph.pathInterior (pre ++ P' ++ suf)).Nodup
    rw [hint2]
    exact List.nodup_append.mpr ⟨hndA_P', hndB, hdisjAP'_B⟩
  have hr'mem : ∀ c, c ∈ r'.customers ↔ c ∈ r.customers := by
    intro c
    change c ∈ Digraph.pathInterior (pre ++ P' ++ suf) ↔ c ∈ r.customers
    rw [hint2, ← hint1]
    simp [List.mem_append, hP'mem c]
  have hr'feas : r'.IsFeasibleRoute I := hr.of_same_customers hr'nd hr'mem
  have hr'vert : r'.vertices I = pre ++ P' ++ suf := by
    have h2 : 2 ≤ (pre ++ P' ++ suf).length := by simp; omega
    have hhead2 : (pre ++ P' ++ suf).head? = some I.depot := by
      have h1 := congrArg List.head? heq
      have hp1 : (pre ++ P ++ suf).head? = A.head? := by
        rw [hsplit1, List.append_assoc, List.head?_append_of_ne_nil _ hA]
      have hp2 : (pre ++ P' ++ suf).head? = A.head? := by
        rw [hsplit2, List.append_assoc, List.head?_append_of_ne_nil _ hA]
      rw [hp2, ← hp1, h1, Route.vertices_head?]
    have hlast2 : (pre ++ P' ++ suf).getLast? = some I.depot := by
      have h1 := congrArg List.getLast? heq
      have hp1 : (pre ++ P ++ suf).getLast? = B.getLast? := by
        rw [hsplit1, List.getLast?_append_of_ne_nil _ hB]
      have hp2 : (pre ++ P' ++ suf).getLast? = B.getLast? := by
        rw [hsplit2, List.getLast?_append_of_ne_nil _ hB]
      rw [hp2, ← hp1, h1, Route.vertices_getLast?]
    have hsplit_full := split_ends_of_two_le h2
    have hne2 : pre ++ P' ++ suf ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhd2 : (pre ++ P' ++ suf).head hne2 = I.depot := Option.some.inj <| by
      rw [← List.head?_eq_some_head hne2, hhead2]
    have hlt2 : (pre ++ P' ++ suf).getLast hne2 = I.depot := Option.some.inj <| by
      rw [← List.getLast?_eq_some_getLast hne2, hlast2]
    rw [Route.vertices]
    change I.depot :: (Digraph.pathInterior (pre ++ P' ++ suf) ++ [I.depot]) = pre ++ P' ++ suf
    conv_rhs => rw [hsplit_full, hhd2, hlt2]
    simp
  have hlt_len : r'.length I < r.length I := by
    rw [Route.length_def, Route.length_def, hr'vert, ← heq]
    exact pathWeight_replace_infix_lt I.dist pre hPne hP'ne hhead.symm hlast.symm suf hlt
  exact ⟨r', hr'feas, hr'mem, hlt_len⟩

/-- Any feasible route containing a TSP-violating route subpath as a contiguous infix is not
TSP-optimal. -/
theorem not_isTSPOptimalRoute_of_infix_isTSPViolatingPath {I : CVRPInstance V} {r : Route V}
    (hr : r.IsFeasibleRoute I) {pre P suf : List V} (heq : pre ++ P ++ suf = r.vertices I)
    (hP : IsTSPViolatingPath I P) : ¬ IsTSPOptimalRoute I r := by
  obtain ⟨hsub, P', hP'len, hP'head, hP'last, hP'nd, hP'mem, hP'lt⟩ := hP
  obtain ⟨r', hr', hmem, hlt⟩ :=
    exists_shorter_route_of_infix hr heq hsub.1 hP'len hP'head hP'last hP'nd hP'mem hP'lt
  exact isTSPViolatingRoute_iff_not_isTSPOptimalRoute.mp ⟨r', hr', hmem, hlt⟩

end TSPOptimalityAndSurgery

end Papers.arxiv_2604_23748

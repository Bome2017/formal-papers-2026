module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. J. K. Timp, N. Yorke-Smith, A. R. M
   Wolfert, "Solving Highly Constrained Multi-Objective Decision Problems with the IMAP-IGS
   Preference-Guided Metaheuristic Framework", arXiv:2607.17304 (v1),
   https://arxiv.org/abs/2607.17304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17304.Defs
public import PaperLib.Optimization.Scheduling.TimeWindow
public import PaperLib.Probability.RandomWalk.SpanningTreeLaw.Kirchhoff
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DAS-CMOP Benchmark Suite, Euclidean MO-VRPTW Formulation, and Analytical Objective Bounds

Benchmark formulations and analytical preference-bound theorems for `arXiv:2607.17304v1` under
standard Lean axioms (`Multiobjective.IsEfficient`, `Scheduling.IsInTimeWindow`,
`EuclideanSpace ℝ (Fin 2)`, and `SimpleGraph.spanningTrees`).
- `sections/3_problem_formulation.tex:67-110`: `dasCmopObj`, `isEfficient_dasCmopObj_iff`,
  `dasCmopConstraint`, `dasCmopFeasibleSet`, `dasCmopDistDim`, `dasCmopObj_mem_Icc_unit`,
  `dasCmopObj_mem_Icc_scaled`, `dasCmop30BiObjExample`.
- `sections/3_problem_formulation.tex:111-150`: `VrptwInstance`, `VrptwSchedule`,
  `IsWellFormedVrptw`, `IsCustomerPartition`, `IsFeasibleVrptw`, `vrptwMstWeight`,
  `vrptwMstWeight_le_totalDist`, `vrptwTotalDist_le_two_sum_depotDist`,
  `vrptwTotalDist_singleVehiclePerCustomer_eq`, `ceil_sum_demand_div_capacity_le_vehicleCount`,
  `vehicleCount_le_numCustomers`, `vrptwRouteBalance_nonneg`,
  `vrptwRouteBalance_le_two_sum_farthest`, `exampleFeasibleVrptw`.
## Formalization Notes
None in this module.
-/
@[expose] public section
namespace Papers.arxiv_2607_17304
open ProbabilityTheory Multiobjective Scheduling
/-! ### DAS-CMOP formulation, unconstrained Pareto front, and analytical bounds -/
section DasCmop
variable {XShape XDist ι ιI ιII ιIII : Type*}
/-- Decomposed DAS-CMOP objective $f_i(x_s, x_d) = \alpha_i(x_s) + \beta_i(x_s, x_d)$. -/
def dasCmopObj (αf : XShape → ι → ℝ) (βf : XShape → XDist → ι → ℝ)
    (x : XShape × XDist) (i : ι) : ℝ := αf x.1 i + βf x.1 x.2 i
lemma dasCmopObj_def (αf : XShape → ι → ℝ) (βf : XShape → XDist → ι → ℝ) :
    dasCmopObj αf βf = fun x i ↦ αf x.1 i + βf x.1 x.2 i := rfl
@[simp, grind =] lemma dasCmopObj_apply (αf : XShape → ι → ℝ) (βf : XShape → XDist → ι → ℝ)
    (x : XShape × XDist) (i : ι) : dasCmopObj αf βf x i = αf x.1 i + βf x.1 x.2 i := rfl
/-- Unconstrained DAS-CMOP Pareto front: when `βf ≥ 0` on `S_shape ×ˢ S_dist` and every
`xs ∈ S_shape` admits a zero-distance vector `xd₀ ∈ S_dist`, `x` is Pareto efficient iff
`x.2 ∈ S_dist`, `x.1` is Pareto efficient for `αf` on `S_shape`, and `∀ i, βf x.1 x.2 i = 0`. -/
theorem isEfficient_dasCmopObj_iff {S_shape : Set XShape} {S_dist : Set XDist}
    {αf : XShape → ι → ℝ} {βf : XShape → XDist → ι → ℝ}
    (hβ_nonneg : ∀ xs ∈ S_shape, ∀ xd ∈ S_dist, ∀ i, 0 ≤ βf xs xd i)
    (hβ_zero : ∀ xs ∈ S_shape, ∃ xd₀ ∈ S_dist, ∀ i, βf xs xd₀ i = 0) (x : XShape × XDist) :
    IsEfficient (S_shape ×ˢ S_dist) (dasCmopObj αf βf) x ↔
      x.2 ∈ S_dist ∧ IsEfficient S_shape αf x.1 ∧ ∀ i, βf x.1 x.2 i = 0 := by
  rw [isEfficient_iff_forall_lt, isEfficient_iff_forall_lt]; constructor
  · rintro ⟨⟨hx1, hx2⟩, hnd⟩
    have hβx : ∀ i, βf x.1 x.2 i = 0 := fun i ↦ by
      obtain ⟨xd₀, hxd₀, h0⟩ := hβ_zero x.1 hx1
      have hle : ∀ j, dasCmopObj αf βf (x.1, xd₀) j ≤ dasCmopObj αf βf x j := fun j ↦ by
        simpa only [dasCmopObj_apply, h0 j, add_zero, le_add_iff_nonneg_right] using
          hβ_nonneg x.1 hx1 x.2 hx2 j
      have hnotlt := not_lt.mp (hnd (x.1, xd₀) ⟨hx1, hxd₀⟩ hle i)
      simp only [dasCmopObj_apply, h0 i, add_zero] at hnotlt; linarith [hβ_nonneg x.1 hx1 x.2 hx2 i]
    refine ⟨hx2, ⟨hx1, fun xs' hxs' hle i ↦ ?_⟩, hβx⟩
    obtain ⟨xd', hxd', h0'⟩ := hβ_zero xs' hxs'
    have hle' : ∀ j, dasCmopObj αf βf (xs', xd') j ≤ dasCmopObj αf βf x j := fun j ↦ by
      simpa only [dasCmopObj_apply, h0' j, hβx j, add_zero] using hle j
    simpa only [dasCmopObj_apply, h0' i, hβx i, add_zero] using hnd (xs', xd') ⟨hxs', hxd'⟩ hle' i
  · rintro ⟨hx2, ⟨hx1, hnd1⟩, hβx⟩
    refine ⟨⟨hx1, hx2⟩, fun y ⟨hy1, hy2⟩ hle i ↦ not_lt.mpr ?_⟩
    have hle_shape : ∀ j, αf y.1 j ≤ αf x.1 j := fun j ↦ by
      have hj := hle j; simp only [dasCmopObj_apply, hβx j, add_zero] at hj
      linarith [hβ_nonneg y.1 hy1 y.2 hy2 j]
    have hnotlt := not_lt.mp (hnd1 y.1 hy1 hle_shape i)
    simp only [dasCmopObj_apply, hβx i, add_zero]; linarith [hβ_nonneg y.1 hy1 y.2 hy2 i]
/-- Combined Type-I (shape), Type-II (distance), and Type-III (objective) DAS-CMOP constraints. -/
@[simp] def dasCmopConstraint (αf : XShape → ι → ℝ) (βf : XShape → XDist → ι → ℝ)
    (gI : ιI → XShape → ℝ) (gII : ιII → (ι → ℝ) → ℝ) (gIII : ιIII → (ι → ℝ) → ℝ) :
    (ιI ⊕ ιII ⊕ ιIII) → XShape × XDist → ℝ
  | Sum.inl n, x => gI n x.1
  | Sum.inr (Sum.inl n), x => gII n (βf x.1 x.2)
  | Sum.inr (Sum.inr n), x => gIII n (dasCmopObj αf βf x)
/-- Constrained DAS-CMOP feasible decision set inside `S_shape ×ˢ S_dist`. -/
def dasCmopFeasibleSet (S_shape : Set XShape) (S_dist : Set XDist) (αf : XShape → ι → ℝ)
    (βf : XShape → XDist → ι → ℝ) (gI : ιI → XShape → ℝ) (gII : ιII → (ι → ℝ) → ℝ)
    (gIII : ιIII → (ι → ℝ) → ℝ) : Set (XShape × XDist) :=
  feasibleSet (S_shape ×ˢ S_dist) (dasCmopConstraint αf βf gI gII gIII) (fun _ : Empty ↦ fun _ ↦ 0)
lemma dasCmopFeasibleSet_def (S_shape : Set XShape) (S_dist : Set XDist) (αf : XShape → ι → ℝ)
    (βf : XShape → XDist → ι → ℝ) (gI : ιI → XShape → ℝ) (gII : ιII → (ι → ℝ) → ℝ)
    (gIII : ιIII → (ι → ℝ) → ℝ) : dasCmopFeasibleSet S_shape S_dist αf βf gI gII gIII =
      feasibleSet (S_shape ×ˢ S_dist) (dasCmopConstraint αf βf gI gII gIII)
        (fun _ : Empty ↦ fun _ ↦ 0) := rfl
/-- Membership characterization for `dasCmopFeasibleSet`. -/
@[simp, grind =] lemma mem_dasCmopFeasibleSet_iff {S_shape : Set XShape} {S_dist : Set XDist}
    {αf : XShape → ι → ℝ} {βf : XShape → XDist → ι → ℝ} {gI : ιI → XShape → ℝ}
    {gII : ιII → (ι → ℝ) → ℝ} {gIII : ιIII → (ι → ℝ) → ℝ} {x : XShape × XDist} :
    x ∈ dasCmopFeasibleSet S_shape S_dist αf βf gI gII gIII ↔ x.1 ∈ S_shape ∧ x.2 ∈ S_dist ∧
      (∀ n, gI n x.1 ≤ 0) ∧ (∀ n, gII n (βf x.1 x.2) ≤ 0) ∧
      ∀ n, gIII n (dasCmopObj αf βf x) ≤ 0 := by
  simp only [dasCmopFeasibleSet_def, mem_feasibleSet_iff, Set.mem_prod, Sum.forall,
    dasCmopConstraint, IsEmpty.forall_iff, and_true]; tauto
/-- Number of distance sub-vector variables $\kappa = D - (m - 1)$ in DAS-CMOP. -/
def dasCmopDistDim (D m : ℕ) : ℕ := D - (m - 1)
lemma dasCmopDistDim_def (D m : ℕ) : dasCmopDistDim D m = D - (m - 1) := rfl
@[simp] lemma dasCmopDistDim_30_2 : dasCmopDistDim 30 2 = 29 := rfl
@[simp] lemma dasCmopDistDim_30_3 : dasCmopDistDim 30 3 = 28 := rfl
/-- Analytical objective interval $[0, 1 + \kappa]$ for DAS-CMOP1--3 and DAS-CMOP9. -/
theorem dasCmopObj_mem_Icc_unit {αf : XShape → ι → ℝ} {βf : XShape → XDist → ι → ℝ}
    {xs : XShape} {xd : XDist} {i : ι} {D m : ℕ}
    (hα : αf xs i ∈ Set.Icc 0 1) (hβ : βf xs xd i ∈ Set.Icc 0 (dasCmopDistDim D m : ℝ)) :
    dasCmopObj αf βf (xs, xd) i ∈ Set.Icc 0 (1 + (dasCmopDistDim D m : ℝ)) :=
  ⟨by simp only [dasCmopObj_apply]; linarith [hα.1, hβ.1],
    by simp only [dasCmopObj_apply]; linarith [hα.2, hβ.2]⟩
/-- Exact $D = 30$ unit-distance upper bounds ($30$ for $m = 2$, $29$ for $m = 3$). -/
theorem dasCmopUpper_unit_30 :
    1 + (dasCmopDistDim 30 2 : ℝ) = 30 ∧ 1 + (dasCmopDistDim 30 3 : ℝ) = 29 := by
  norm_num [dasCmopDistDim_def]
/-- Analytical objective interval $[0, 1 + \frac{9}{4}\kappa]$ for DAS-CMOP4--8. -/
theorem dasCmopObj_mem_Icc_scaled {αf : XShape → ι → ℝ} {βf : XShape → XDist → ι → ℝ}
    {xs : XShape} {xd : XDist} {i : ι} {D m : ℕ} (hα : αf xs i ∈ Set.Icc 0 1)
    (hβ : βf xs xd i ∈ Set.Icc 0 ((9 / 4 : ℝ) * (dasCmopDistDim D m : ℝ))) :
    dasCmopObj αf βf (xs, xd) i ∈ Set.Icc 0 (1 + (9 / 4 : ℝ) * (dasCmopDistDim D m : ℝ)) :=
  ⟨by simp only [dasCmopObj_apply]; linarith [hα.1, hβ.1],
    by simp only [dasCmopObj_apply]; linarith [hα.2, hβ.2]⟩
/-- Exact $D = 30$ scaled-distance upper bounds ($\frac{265}{4}$ for $m = 2$, $64$ for $m = 3$). -/
theorem dasCmopUpper_scaled_30 :
    1 + (9 / 4 : ℝ) * (dasCmopDistDim 30 2 : ℝ) = 265 / 4 ∧
      1 + (9 / 4 : ℝ) * (dasCmopDistDim 30 3 : ℝ) = 64 := by norm_num [dasCmopDistDim_def]
/-- Constrained 30-variable bi-objective DAS-CMOP feasible set on $[0, 1] \times [0, 1]^{29}$. -/
noncomputable def dasCmop30FeasibleSet : Set (ℝ × (Fin 29 → ℝ)) :=
  dasCmopFeasibleSet (Set.Icc 0 1) {xd | ∀ j, xd j ∈ Set.Icc 0 1}
    (fun xs : ℝ ↦ ![xs, 1 - xs]) (fun _ (xd : Fin 29 → ℝ) (_ : Fin 2) ↦ ∑ j : Fin 29, xd j ^ 2)
    (fun _ : Unit ↦ fun xs ↦ (xs - 1 / 2) ^ 2 - 1 / 16)
    (fun _ : Unit ↦ fun b ↦ b 0 - 1 / 2) (fun _ : Unit ↦ fun f ↦ f 0 + f 1 - 3 / 2)
/-- Concrete feasible decision point $(\tfrac{1}{2}, 0)$ for `dasCmop30FeasibleSet`. -/
noncomputable def dasCmop30BiObjExample : ℝ × (Fin 29 → ℝ) := (1 / 2, fun _ ↦ 0)
/-- Non-vacuity and $[0, 30]$ objective-bound verification for `dasCmop30BiObjExample`. -/
theorem dasCmop30BiObjExample_properties :
    (∀ x ∈ (Set.Icc (0 : ℝ) 1) ×ˢ {xd : Fin 29 → ℝ | ∀ j, xd j ∈ Set.Icc 0 1}, ∀ i : Fin 2,
      dasCmopObj (fun xs : ℝ ↦ ![xs, 1 - xs])
        (fun _ (xd : Fin 29 → ℝ) (_ : Fin 2) ↦ ∑ j : Fin 29, xd j ^ 2) x i ∈ Set.Icc 0 30) ∧
    dasCmop30BiObjExample ∈ dasCmop30FeasibleSet ∧
    (0, fun _ ↦ 1) ∈ ((Set.Icc (0 : ℝ) 1) ×ˢ {xd : Fin 29 → ℝ | ∀ j, xd j ∈ Set.Icc 0 1}) \
      dasCmop30FeasibleSet ∧
    IsEfficient ((Set.Icc (0 : ℝ) 1) ×ˢ {xd : Fin 29 → ℝ | ∀ j, xd j ∈ Set.Icc 0 1})
      (dasCmopObj (fun xs : ℝ ↦ ![xs, 1 - xs])
        (fun _ (xd : Fin 29 → ℝ) (_ : Fin 2) ↦ ∑ j : Fin 29, xd j ^ 2)) dasCmop30BiObjExample := by
  refine ⟨?_, by simp [dasCmop30FeasibleSet, dasCmop30BiObjExample]; norm_num,
    ⟨⟨by norm_num, fun _ ↦ by norm_num⟩, by simp [dasCmop30FeasibleSet]; norm_num⟩, ?_⟩
  · rintro ⟨xs, xd⟩ ⟨⟨h0, h1⟩, hxd⟩ i
    have hα : (![xs, 1 - xs] : Fin 2 → ℝ) i ∈ Set.Icc 0 1 := by
      fin_cases i <;> simp <;> constructor <;> linarith
    have hβ : (∑ j : Fin 29, xd j ^ 2) ∈ Set.Icc 0 (dasCmopDistDim 30 2 : ℝ) :=
      ⟨Finset.sum_nonneg fun j _ ↦ sq_nonneg (xd j), (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
        fun j _ ↦ by rcases hxd j with ⟨_, _⟩; nlinarith).trans (by norm_num [dasCmopDistDim_def])⟩
    have hmem := dasCmopObj_mem_Icc_unit (αf := fun xs : ℝ ↦ ![xs, 1 - xs])
      (βf := fun _ (xd : Fin 29 → ℝ) (_ : Fin 2) ↦ ∑ j : Fin 29, xd j ^ 2) hα hβ
    rwa [dasCmopUpper_unit_30.1] at hmem
  · rw [isEfficient_dasCmopObj_iff (fun _ _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun _ _ ↦ ⟨fun _ ↦ 0, fun _ ↦ by norm_num, fun _ ↦ by simp⟩)]
    refine ⟨fun _ ↦ by norm_num [dasCmop30BiObjExample], ?_,
      fun _ ↦ by simp [dasCmop30BiObjExample]⟩
    rw [isEfficient_iff_forall_lt]; refine ⟨by norm_num [dasCmop30BiObjExample], fun y _ hle _ ↦ ?_⟩
    have h0 := hle 0; have h1 := hle 1
    simp only [dasCmop30BiObjExample, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    obtain rfl : y = 1 / 2 := by linarith
    exact lt_irrefl _
end DasCmop
/-! ### Planar Euclidean MO-VRPTW formulation and analytical objective bounds -/
section MoVrptw
/-- Instance of an $N$-customer planar Euclidean MO-VRPTW (`none` = depot, `some c` = customer). -/
@[ext] structure VrptwInstance (N : ℕ) where
  /-- Planar coordinates in `EuclideanSpace ℝ (Fin 2)` for depot (`none`) and customers (`some`). -/
  coords : Option (Fin N) → EuclideanSpace ℝ (Fin 2)
  /-- Customer demand $q_c$. -/
  demand : Fin N → ℝ
  /-- Customer service duration $s_c$. -/
  serviceTime : Fin N → ℝ
  /-- Earliest service start time $e_c$. -/
  earliest : Fin N → ℝ
  /-- Latest service start time $l_c$. -/
  latest : Fin N → ℝ
  /-- Homogeneous vehicle capacity $C > 0$. -/
  capacity : ℝ
  /-- Maximum route duration $t_{\max} \ge 0$. -/
  maxRouteTime : ℝ
/-- Multi-vehicle routing and timing schedule dispatching `K` vehicles across `N` customers. -/
@[ext] structure VrptwSchedule (N K : ℕ) where
  /-- Ordered list of customers visited on each vehicle route $j \in \{0, \dots, K - 1\}$. -/
  routes : Fin K → List (Fin N)
  /-- Vehicle arrival time $a_c$ at customer $c$. -/
  arrival : Fin N → ℝ
  /-- Waiting time $w_c$ before service starts at customer $c$. -/
  wait : Fin N → ℝ
section VrptwTheory
variable {N K : ℕ}
/-- Well-formedness of an MO-VRPTW instance. -/
def IsWellFormedVrptw (inst : VrptwInstance N) : Prop :=
  0 < inst.capacity ∧ (∀ c, 0 ≤ inst.demand c) ∧ (∀ c, 0 ≤ inst.serviceTime c) ∧
    (∀ c, inst.earliest c ≤ inst.latest c) ∧ 0 ≤ inst.maxRouteTime
lemma isWellFormedVrptw_def (inst : VrptwInstance N) : IsWellFormedVrptw inst =
    (0 < inst.capacity ∧ (∀ c, 0 ≤ inst.demand c) ∧ (∀ c, 0 ≤ inst.serviceTime c) ∧
      (∀ c, inst.earliest c ≤ inst.latest c) ∧ 0 ≤ inst.maxRouteTime) := rfl
@[simp, grind =] lemma isWellFormedVrptw_iff {inst : VrptwInstance N} : IsWellFormedVrptw inst ↔
    0 < inst.capacity ∧ (∀ c, 0 ≤ inst.demand c) ∧ (∀ c, 0 ≤ inst.serviceTime c) ∧
      (∀ c, inst.earliest c ≤ inst.latest c) ∧ 0 ≤ inst.maxRouteTime := Iff.rfl
/-- Euclidean travel distance between nodes `u` and `v`. -/
noncomputable def vrptwDist (inst : VrptwInstance N) (u v : Option (Fin N)) : ℝ :=
  dist (inst.coords u) (inst.coords v)
lemma vrptwDist_def (inst : VrptwInstance N) (u v : Option (Fin N)) :
    vrptwDist inst u v = dist (inst.coords u) (inst.coords v) := rfl
@[simp, grind =] lemma vrptwDist_apply (inst : VrptwInstance N) (u v : Option (Fin N)) :
    vrptwDist inst u v = dist (inst.coords u) (inst.coords v) := rfl
lemma vrptwDist_comm (inst : VrptwInstance N) (u v : Option (Fin N)) :
    vrptwDist inst u v = vrptwDist inst v u := dist_comm _ _
lemma vrptwDist_nonneg (inst : VrptwInstance N) (u v : Option (Fin N)) :
    0 ≤ vrptwDist inst u v := dist_nonneg
lemma vrptwDist_triangle (inst : VrptwInstance N) (u v w : Option (Fin N)) :
    vrptwDist inst u w ≤ vrptwDist inst u v + vrptwDist inst v w := dist_triangle _ _ _
/-- Remaining closed-tour distance starting from `prev`, visiting `cs`, and returning to depot. -/
@[simp] noncomputable def auxPathDist (inst : VrptwInstance N) : Option (Fin N) → List (Fin N) → ℝ
  | prev, [] => vrptwDist inst prev none
  | prev, c :: cs => vrptwDist inst prev (some c) + auxPathDist inst (some c) cs
/-- Closed depot-to-depot Euclidean distance $d_j$ of customer sequence `r`. -/
noncomputable def routeDist (inst : VrptwInstance N) (r : List (Fin N)) : ℝ :=
  auxPathDist inst none r
lemma routeDist_def (inst : VrptwInstance N) (r : List (Fin N)) :
    routeDist inst r = auxPathDist inst none r := rfl
/-- Open path travel distance starting from `prev` and visiting `cs` without returning to depot. -/
@[simp] noncomputable def openPathDist (inst : VrptwInstance N) : Option (Fin N) → List (Fin N) → ℝ
  | _, [] => 0
  | prev, c :: cs => vrptwDist inst prev (some c) + openPathDist inst (some c) cs
private lemma auxPathDist_nonneg (inst : VrptwInstance N) :
    ∀ prev cs, 0 ≤ auxPathDist inst prev cs
  | prev, [] => vrptwDist_nonneg inst prev none
  | _, c :: cs => add_nonneg (vrptwDist_nonneg _ _ _) (auxPathDist_nonneg inst (some c) cs)
/-- Every closed route distance `routeDist inst r` is nonnegative. -/
theorem routeDist_nonneg (inst : VrptwInstance N) (r : List (Fin N)) : 0 ≤ routeDist inst r :=
  auxPathDist_nonneg inst none r
private lemma openPathDist_le_auxPathDist (inst : VrptwInstance N) :
    ∀ prev cs, openPathDist inst prev cs ≤ auxPathDist inst prev cs
  | prev, [] => vrptwDist_nonneg inst prev none
  | _, c :: cs => by
      simp only [openPathDist, auxPathDist]
      linarith [openPathDist_le_auxPathDist inst (some c) cs]
/-- Closed distance of a single-customer route `[c]` equals $2 \, d(0, c)$. -/
theorem routeDist_singleton (inst : VrptwInstance N) (c : Fin N) :
    routeDist inst [c] = 2 * vrptwDist inst none (some c) := by
  rw [routeDist_def, auxPathDist, auxPathDist, ← vrptwDist_comm inst none (some c)]; ring
private lemma auxPathDist_le_dist_add_two_sum (inst : VrptwInstance N) :
    ∀ prev cs, auxPathDist inst prev cs ≤
      vrptwDist inst prev none + 2 * (cs.map fun c ↦ vrptwDist inst none (some c)).sum
  | prev, [] => by simp
  | prev, c :: cs => by
      simp only [auxPathDist, List.map_cons, List.sum_cons]
      linarith [auxPathDist_le_dist_add_two_sum inst (some c) cs,
        vrptwDist_triangle inst prev none (some c), vrptwDist_comm inst (some c) none]
/-- Triangle-inequality upper bound per route: `routeDist inst r ≤ 2 * ∑_{c ∈ r} d(0, c)`. -/
theorem routeDist_le_two_sum_depot (inst : VrptwInstance N) (r : List (Fin N)) :
    routeDist inst r ≤ 2 * (r.map fun c ↦ vrptwDist inst none (some c)).sum := by
  have h := auxPathDist_le_dist_add_two_sum inst none r
  rw [routeDist_def]; linarith [show vrptwDist inst none none = 0 by simp]
/-- Active (nonempty), duplicate-free customer route family partitioning all `N` customers. -/
def IsCustomerPartition (routes : Fin K → List (Fin N)) : Prop :=
  (∀ j, routes j ≠ []) ∧ (∀ j, (routes j).Nodup) ∧ ∀ c : Fin N, ∃! j : Fin K, c ∈ routes j
lemma isCustomerPartition_def (routes : Fin K → List (Fin N)) : IsCustomerPartition routes =
    ((∀ j, routes j ≠ []) ∧ (∀ j, (routes j).Nodup) ∧ ∀ c, ∃! j, c ∈ routes j) := rfl
@[simp, grind =] lemma isCustomerPartition_iff {routes : Fin K → List (Fin N)} :
    IsCustomerPartition routes ↔
      (∀ j, routes j ≠ []) ∧ (∀ j, (routes j).Nodup) ∧ ∀ c, ∃! j, c ∈ routes j := Iff.rfl
/-- Recursive arrival-time propagation starting from `prev` at departure time `departPrev`. -/
@[simp] def IsPathTimingConsistent (inst : VrptwInstance N)
    (arrival wait : Fin N → ℝ) : Option (Fin N) → ℝ → List (Fin N) → Prop
  | _, _, [] => True
  | prev, departPrev, c :: cs => arrival c = departPrev + vrptwDist inst prev (some c) ∧
      IsPathTimingConsistent inst arrival wait (some c) (arrival c + wait c + inst.serviceTime c) cs
/-- Route duration $\sum_{i \in \text{route } j} (t_i + w_i + s_i)$ along route `j`. -/
noncomputable def routeDuration (inst : VrptwInstance N) (sched : VrptwSchedule N K)
    (j : Fin K) : ℝ :=
  openPathDist inst none (sched.routes j) +
    ((sched.routes j).map fun c ↦ sched.wait c + inst.serviceTime c).sum
lemma routeDuration_def (inst : VrptwInstance N) (sched : VrptwSchedule N K) (j : Fin K) :
    routeDuration inst sched j = openPathDist inst none (sched.routes j) +
      ((sched.routes j).map fun c ↦ sched.wait c + inst.serviceTime c).sum := rfl
/-- Full MO-VRPTW feasibility combining customer partition, capacity, `Scheduling.IsInTimeWindow`
service windows $e_c \le a_c + w_c \le l_c$ with $w_c \ge 0$, arrival propagation, and
route-duration cap $t_{\max}$. -/
def IsFeasibleVrptw (inst : VrptwInstance N) (sched : VrptwSchedule N K) : Prop :=
  IsCustomerPartition sched.routes ∧
    (∀ j, ((sched.routes j).map inst.demand).sum ≤ inst.capacity) ∧
    (∀ c, 0 ≤ sched.wait c ∧
      IsInTimeWindow (inst.earliest c) (inst.latest c) 0 (sched.arrival c + sched.wait c)) ∧
    (∀ j, IsPathTimingConsistent inst sched.arrival sched.wait none 0 (sched.routes j)) ∧
    ∀ j, routeDuration inst sched j ≤ inst.maxRouteTime
lemma isFeasibleVrptw_def (inst : VrptwInstance N) (sched : VrptwSchedule N K) :
    IsFeasibleVrptw inst sched = (IsCustomerPartition sched.routes ∧
      (∀ j, ((sched.routes j).map inst.demand).sum ≤ inst.capacity) ∧
      (∀ c, 0 ≤ sched.wait c ∧
        IsInTimeWindow (inst.earliest c) (inst.latest c) 0 (sched.arrival c + sched.wait c)) ∧
      (∀ j, IsPathTimingConsistent inst sched.arrival sched.wait none 0 (sched.routes j)) ∧
      ∀ j, routeDuration inst sched j ≤ inst.maxRouteTime) := rfl
@[simp, grind =] lemma isFeasibleVrptw_iff {inst : VrptwInstance N} {sched : VrptwSchedule N K} :
    IsFeasibleVrptw inst sched ↔ IsCustomerPartition sched.routes ∧
      (∀ j, ((sched.routes j).map inst.demand).sum ≤ inst.capacity) ∧
      (∀ c, 0 ≤ sched.wait c ∧
        IsInTimeWindow (inst.earliest c) (inst.latest c) 0 (sched.arrival c + sched.wait c)) ∧
      (∀ j, IsPathTimingConsistent inst sched.arrival sched.wait none 0 (sched.routes j)) ∧
      ∀ j, routeDuration inst sched j ≤ inst.maxRouteTime := Iff.rfl
/-- First MO-VRPTW objective $f_1 = \sum_{j=1}^K d_j$: total Euclidean travel distance. -/
noncomputable def vrptwTotalDist (inst : VrptwInstance N) (sched : VrptwSchedule N K) : ℝ :=
  ∑ j : Fin K, routeDist inst (sched.routes j)
lemma vrptwTotalDist_def (inst : VrptwInstance N) (sched : VrptwSchedule N K) :
    vrptwTotalDist inst sched = ∑ j : Fin K, routeDist inst (sched.routes j) := rfl
/-- Second MO-VRPTW objective $f_2 = K$: number of dispatched vehicles. -/
def vrptwVehicleCount (_sched : VrptwSchedule N K) : ℝ := (K : ℝ)
@[simp, grind =] lemma vrptwVehicleCount_apply (sched : VrptwSchedule N K) :
    vrptwVehicleCount sched = (K : ℝ) := rfl
/-- Third MO-VRPTW objective $f_3 = d_{\max} - d_{\min}$: route-length balance across vehicles. -/
@[simp] noncomputable def vrptwRouteBalance : {K : ℕ} → VrptwInstance N → VrptwSchedule N K → ℝ
  | 0, _, _ => 0
  | _ + 1, inst, sched =>
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ routeDist inst (sched.routes j)) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ routeDist inst (sched.routes j))
/-- Additive Euclidean edge weight $\sum_{e \in E(T)} d(e)$ of `T` on `Option (Fin N)`. -/
noncomputable def vrptwTreeWeight (inst : VrptwInstance N)
    (T : SimpleGraph (Option (Fin N))) : ℝ :=
  ∑ e : Sym2 (Option (Fin N)), @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _)
    (Sym2.lift ⟨vrptwDist inst, vrptwDist_comm inst⟩ e) 0
lemma vrptwTreeWeight_def (inst : VrptwInstance N) (T : SimpleGraph (Option (Fin N))) :
    vrptwTreeWeight inst T = ∑ e : Sym2 (Option (Fin N)),
      @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _)
        (Sym2.lift ⟨vrptwDist inst, vrptwDist_comm inst⟩ e) 0 := rfl
/-- Minimum spanning tree (MST) Euclidean weight $\ell_1$ over depot and customers. -/
noncomputable def vrptwMstWeight (inst : VrptwInstance N) : ℝ :=
  ((⊤ : SimpleGraph (Option (Fin N))).spanningTrees).inf'
    (SimpleGraph.Connected.spanningTrees_nonempty SimpleGraph.connected_top) (vrptwTreeWeight inst)
lemma vrptwMstWeight_def (inst : VrptwInstance N) : vrptwMstWeight inst =
    ((⊤ : SimpleGraph (Option (Fin N))).spanningTrees).inf'
      (SimpleGraph.Connected.spanningTrees_nonempty SimpleGraph.connected_top)
      (vrptwTreeWeight inst) := rfl

private lemma sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (g : α → ℝ) : (l.map g).sum = ∑ c ∈ l.toFinset, g c := by
  induction l with | nil => simp | cons x xs ih => rw [List.nodup_cons] at hl; simp [hl.1, ih hl.2]
private lemma sum_univ_eq_sum_routes {routes : Fin K → List (Fin N)}
    (hpart : IsCustomerPartition routes) (g : Fin N → ℝ) :
    ∑ c : Fin N, g c = ∑ j : Fin K, ∑ c ∈ (routes j).toFinset, g c := by
  have huniv : (Finset.univ : Finset (Fin N)) =
      Finset.univ.biUnion (fun j : Fin K ↦ (routes j).toFinset) := by
    ext c; simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, true_iff]
    exact ⟨(hpart.2.2 c).choose, trivial, (hpart.2.2 c).choose_spec.1⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)))
      (fun j : Fin K ↦ (routes j).toFinset) := fun _ _ _ _ hne ↦ by
    simp only [Function.onFun, Finset.disjoint_left, List.mem_toFinset]
    exact fun c hc₁ hc₂ ↦ hne ((hpart.2.2 c).unique hc₁ hc₂)
  rw [huniv, Finset.sum_biUnion hdisj]

private def pathParent : Option (Fin N) → List (Fin N) → Fin N → Option (Fin N)
  | _, [], _ => none | prev, x :: xs, c => if c = x then prev else pathParent (some x) xs c
private def pathDepth : List (Fin N) → Fin N → ℕ
  | [], _ => 0 | x :: xs, c => if c = x then 1 else 1 + pathDepth xs c
private lemma one_le_pathDepth_of_mem {l : List (Fin N)} {c : Fin N} (hc : c ∈ l) :
    1 ≤ pathDepth l c := by
  induction l with
  | nil => nomatch hc
  | cons x xs ih =>
    simp only [pathDepth]; split_ifs with hcx
    · omega
    · have := ih ((List.mem_cons.mp hc).resolve_left hcx); omega
private lemma pathParent_depth_lt : ∀ {l : List (Fin N)}, l.Nodup → ∀ (prev : Option (Fin N))
    {c : Fin N}, c ∈ l → (pathParent prev l c = prev ∧ pathDepth l c = 1) ∨
      ∃ p ∈ l, pathParent prev l c = some p ∧ pathDepth l p < pathDepth l c
  | [], _, _, _, hc => nomatch hc
  | x :: xs, hl, prev, c, hc => by
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
    by_cases hcx : c = x
    · subst hcx; exact Or.inl ⟨by simp [pathParent], by simp [pathDepth]⟩
    · rcases pathParent_depth_lt hxs (some x) ((List.mem_cons.mp hc).resolve_left hcx) with
        ⟨hp, hd⟩ | ⟨p, hp_mem, hp_eq, hp_lt⟩
      · exact Or.inr ⟨x, List.mem_cons_self, by simp [pathParent, hcx, hp],
          by simp [pathDepth, hcx, hd]⟩
      · have hpx : p ≠ x := fun h ↦ hx (h ▸ hp_mem)
        exact Or.inr ⟨p, List.mem_cons_of_mem x hp_mem, by simp [pathParent, hcx, hp_eq],
          by simp [pathDepth, hcx, hpx]; omega⟩
private lemma sum_pathParent_eq_openPathDist (inst : VrptwInstance N) :
    ∀ {l : List (Fin N)}, l.Nodup → ∀ (prev : Option (Fin N)),
      (∑ c ∈ l.toFinset, vrptwDist inst (pathParent prev l c) (some c)) = openPathDist inst prev l
  | [], _, _ => by simp
  | x :: xs, hl, prev => by
    rcases List.nodup_cons.mp hl with ⟨hx_not_mem, hxs_nodup⟩
    have hx_fin : x ∉ xs.toFinset := by simpa using hx_not_mem
    rw [List.toFinset_cons, Finset.sum_insert hx_fin]
    have htail : (∑ c ∈ xs.toFinset, vrptwDist inst (pathParent prev (x :: xs) c) (some c)) =
        ∑ c ∈ xs.toFinset, vrptwDist inst (pathParent (some x) xs c) (some c) :=
      Finset.sum_congr rfl fun c hc ↦ by
        have hcx : c ≠ x := fun h ↦ hx_fin (h ▸ hc); simp [pathParent, hcx]
    rw [show pathParent prev (x :: xs) x = prev by simp [pathParent], htail,
      sum_pathParent_eq_openPathDist inst hxs_nodup (some x), openPathDist]
private noncomputable def routeOf {routes : Fin K → List (Fin N)}
    (hpart : IsCustomerPartition routes) (c : Fin N) : Fin K := (hpart.2.2 c).choose
private noncomputable def custParent {routes : Fin K → List (Fin N)}
    (hpart : IsCustomerPartition routes) (c : Fin N) : Option (Fin N) :=
  pathParent none (routes (routeOf hpart c)) c
private noncomputable def nodeDepth {routes : Fin K → List (Fin N)}
    (hpart : IsCustomerPartition routes) : Option (Fin N) → ℕ
  | none => 0 | some c => pathDepth (routes (routeOf hpart c)) c
private lemma nodeDepth_custParent_lt {routes : Fin K → List (Fin N)}
    (hpart : IsCustomerPartition routes) (c : Fin N) :
    nodeDepth hpart (custParent hpart c) < nodeDepth hpart (some c) := by
  have hc_mem : c ∈ routes (routeOf hpart c) := (hpart.2.2 c).choose_spec.1
  rcases pathParent_depth_lt (hpart.2.1 _) none hc_mem with ⟨hp, hd⟩ | ⟨p, hp_mem, hp_eq, hp_lt⟩
  · simp [custParent, hp, nodeDepth, hd]
  · have hr : routeOf hpart p = routeOf hpart c :=
      (hpart.2.2 p).unique (hpart.2.2 p).choose_spec.1 hp_mem
    simp [custParent, hp_eq, nodeDepth, hr, hp_lt]
private noncomputable def routeSpanningTree {routes : Fin K → List (Fin N)}
    (hpart : IsCustomerPartition routes) : SimpleGraph (Option (Fin N)) where
  Adj u v := ∃ c : Fin N,
    (u = custParent hpart c ∧ v = some c) ∨ (v = custParent hpart c ∧ u = some c)
  symm := ⟨by rintro u v ⟨c, h | h⟩; exacts [⟨c, Or.inr h⟩, ⟨c, Or.inl h⟩]⟩
  loopless := ⟨by rintro u ⟨c, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;>
    exact Nat.ne_of_lt (nodeDepth_custParent_lt hpart c) (congrArg (nodeDepth hpart) h)⟩
private noncomputable def routeSpanningTreeEdgeEquiv {routes : Fin K → List (Fin N)}
    (hpart : IsCustomerPartition routes) : Fin N ≃ (routeSpanningTree hpart).edgeSet := by
  let T := routeSpanningTree hpart
  refine Equiv.ofBijective
    (fun c ↦ ⟨s(custParent hpart c, some c), T.mem_edgeSet.mpr ⟨c, Or.inl ⟨rfl, rfl⟩⟩⟩) ⟨?_, ?_⟩
  · intro c₁ c₂ h
    rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp h) with ⟨_, hsome⟩ | ⟨h1, h2⟩
    · exact Option.some.inj hsome
    · have hl₁ := nodeDepth_custParent_lt hpart c₁; have hl₂ := nodeDepth_custParent_lt hpart c₂
      rw [h1] at hl₁; rw [← h2] at hl₂; exact absurd hl₂ (not_lt_of_gt hl₁)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
      rcases T.mem_edgeSet.mp he with ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨c, rfl⟩
      · exact ⟨c, Subtype.ext Sym2.eq_swap⟩
private lemma routeSpanningTree_isTree {routes : Fin K → List (Fin N)}
    (hpart : IsCustomerPartition routes) : (routeSpanningTree hpart).IsTree := by
  let T := routeSpanningTree hpart
  have hreach : ∀ n u, nodeDepth hpart u ≤ n → T.Reachable none u := by
    intro n; induction n with
    | zero =>
      rintro (_ | c) hu; · exact .refl none
      exact absurd hu (not_le_of_gt (one_le_pathDepth_of_mem (hpart.2.2 c).choose_spec.1))
    | succ _ ih =>
      rintro (_ | c) hu; · exact .refl none
      exact (ih (custParent hpart c) (by have := nodeDepth_custParent_lt hpart c; omega)).trans
        (show T.Adj (custParent hpart c) (some c) from ⟨c, Or.inl ⟨rfl, rfl⟩⟩).reachable
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (hreach _ u le_rfl).symm.trans (hreach _ v le_rfl)⟩, ?_⟩
  rw [Nat.card_congr (routeSpanningTreeEdgeEquiv hpart).symm, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
/-- First MO-VRPTW analytical lower bound ($\ell_1 \le f_1$): MST weight never exceeds total
closed-route travel distance. -/
theorem vrptwMstWeight_le_totalDist (inst : VrptwInstance N) (sched : VrptwSchedule N K)
    (hpart : IsCustomerPartition sched.routes) :
    vrptwMstWeight inst ≤ vrptwTotalDist inst sched := by
  classical
  let T := routeSpanningTree hpart; let eEquiv := routeSpanningTreeEdgeEquiv hpart
  have hmst : vrptwMstWeight inst ≤ vrptwTreeWeight inst T := by
    rw [vrptwMstWeight_def]; exact Finset.inf'_le _
      (SimpleGraph.mem_spanningTrees_iff.mpr ⟨le_top, routeSpanningTree_isTree hpart⟩)
  have hfilt : vrptwTreeWeight inst T = ∑ e ∈ Finset.univ.filter (· ∈ T.edgeSet),
      Sym2.lift ⟨vrptwDist inst, vrptwDist_comm inst⟩ e := by
    rw [vrptwTreeWeight_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  have htree_eq :
      vrptwTreeWeight inst T = ∑ c : Fin N, vrptwDist inst (custParent hpart c) (some c) := by
    rw [hfilt]; symm; exact Finset.sum_bij (fun c _ ↦ (eEquiv c).1)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eEquiv c).2⟩)
      (fun _ _ _ _ h ↦ eEquiv.injective (Subtype.ext h))
      (fun b hb ↦ let ⟨c, hc⟩ := eEquiv.surjective ⟨b, (Finset.mem_filter.mp hb).2⟩
        ⟨c, Finset.mem_univ c, congrArg Subtype.val hc⟩) (fun _ _ ↦ rfl)
  have hsum_open : (∑ c : Fin N, vrptwDist inst (custParent hpart c) (some c)) =
      ∑ j : Fin K, openPathDist inst none (sched.routes j) := by
    rw [sum_univ_eq_sum_routes hpart]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : (∑ c ∈ (sched.routes j).toFinset, vrptwDist inst (custParent hpart c) (some c)) =
        ∑ c ∈ (sched.routes j).toFinset,
          vrptwDist inst (pathParent none (sched.routes j) c) (some c) :=
      Finset.sum_congr rfl fun c hc ↦ by
        simp [custParent, routeOf,
          (hpart.2.2 c).unique (hpart.2.2 c).choose_spec.1 (List.mem_toFinset.mp hc)]
    rw [hcongr, sum_pathParent_eq_openPathDist inst (hpart.2.1 j) none]
  have hopen_le :
      (∑ j : Fin K, openPathDist inst none (sched.routes j)) ≤ vrptwTotalDist inst sched := by
    rw [vrptwTotalDist_def]; exact Finset.sum_le_sum fun j _ ↦ openPathDist_le_auxPathDist inst _ _
  linarith
/-- First MO-VRPTW analytical upper bound ($f_1 \le u_1 = 2 \sum_c d(0, c)$). -/
theorem vrptwTotalDist_le_two_sum_depotDist (inst : VrptwInstance N)
    (sched : VrptwSchedule N K) (hpart : IsCustomerPartition sched.routes) :
    vrptwTotalDist inst sched ≤ 2 * ∑ c : Fin N, vrptwDist inst none (some c) := by
  rw [vrptwTotalDist_def, sum_univ_eq_sum_routes hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← sum_map_eq_sum_toFinset (hpart.2.1 j)]
  exact routeDist_le_two_sum_depot inst (sched.routes j)
/-- Dispatching one dedicated vehicle `[c]` per customer forms a partition and attains exact
equality $f_1 = 2 \sum_c d(0, c)$. -/
theorem vrptwTotalDist_singleVehiclePerCustomer_eq (inst : VrptwInstance N)
    (sched : VrptwSchedule N N) (hsingle : sched.routes = fun c : Fin N ↦ [c]) :
    IsCustomerPartition sched.routes ∧
      vrptwTotalDist inst sched = 2 * ∑ c : Fin N, vrptwDist inst none (some c) :=
  ⟨by rw [isCustomerPartition_iff, hsingle]
      exact ⟨fun _ ↦ List.cons_ne_nil _ _, fun _ ↦ List.nodup_singleton _, fun c ↦
        ⟨c, List.mem_singleton_self c, fun _ hj ↦ (List.mem_singleton.mp hj).symm⟩⟩,
    by simp only [vrptwTotalDist_def, hsingle, routeDist_singleton, ← Finset.mul_sum]⟩
/-- Second MO-VRPTW analytical lower bound ($\ell_2 = \lceil (\sum_c q_c) / C \rceil \le f_2$). -/
theorem ceil_sum_demand_div_capacity_le_vehicleCount (inst : VrptwInstance N)
    (sched : VrptwSchedule N K) (hC : 0 < inst.capacity) (hpart : IsCustomerPartition sched.routes)
    (hcap : ∀ j : Fin K, ((sched.routes j).map inst.demand).sum ≤ inst.capacity) :
    ((⌈(∑ c : Fin N, inst.demand c) / inst.capacity⌉ : ℤ) : ℝ) ≤ vrptwVehicleCount sched := by
  have hsum : ∑ c : Fin N, inst.demand c ≤ (K : ℝ) * inst.capacity := by
    rw [sum_univ_eq_sum_routes hpart]
    refine (Finset.sum_le_sum (g := fun _ ↦ inst.capacity) fun j _ ↦ ?_).trans (by simp)
    rw [← sum_map_eq_sum_toFinset (hpart.2.1 j)]; exact hcap j
  rw [vrptwVehicleCount_apply]; exact_mod_cast Int.ceil_le.mpr
    (by rw [Int.cast_natCast, div_le_iff₀ hC]; exact hsum)
/-- Second MO-VRPTW analytical upper bound ($f_2 = K \le N = u_2$). -/
theorem vehicleCount_le_numCustomers (sched : VrptwSchedule N K)
    (hpart : IsCustomerPartition sched.routes) : vrptwVehicleCount sched ≤ (N : ℝ) := by
  have h1 : ∀ j : Fin K, (1 : ℝ) ≤ ∑ _c ∈ (sched.routes j).toFinset, (1 : ℝ) := fun j ↦ by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil (sched.routes j) (hpart.1 j)
    simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.one_le_card.mpr ⟨c, List.mem_toFinset.mpr hc⟩)
  calc vrptwVehicleCount sched = ∑ _j : Fin K, (1 : ℝ) := by simp
    _ ≤ ∑ j : Fin K, ∑ _c ∈ (sched.routes j).toFinset, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ h1 j
    _ = ∑ _c : Fin N, (1 : ℝ) := (sum_univ_eq_sum_routes hpart (fun _ ↦ (1 : ℝ))).symm
    _ = (N : ℝ) := by simp
/-- Third MO-VRPTW analytical lower bound ($\ell_3 = 0 \le f_3$), vanishing on equal-length
routes. -/
theorem vrptwRouteBalance_nonneg (inst : VrptwInstance N) (sched : VrptwSchedule N K) :
    0 ≤ vrptwRouteBalance inst sched ∧
      ((∀ j₁ j₂ : Fin K, routeDist inst (sched.routes j₁) = routeDist inst (sched.routes j₂)) →
        vrptwRouteBalance inst sched = 0) := by
  cases K with
  | zero => exact ⟨le_rfl, fun _ ↦ rfl⟩
  | succ _ =>
    simp only [vrptwRouteBalance]
    have hinf := Finset.inf'_le (fun j ↦ routeDist inst (sched.routes j)) (Finset.mem_univ 0)
    have hsup := Finset.le_sup' (fun j ↦ routeDist inst (sched.routes j)) (Finset.mem_univ 0)
    refine ⟨by linarith, fun heq ↦ ?_⟩
    linarith [Finset.sup'_le Finset.univ_nonempty (fun j ↦ routeDist inst (sched.routes j))
      fun j _ ↦ (heq j 0).le, Finset.le_inf' Finset.univ_nonempty
      (fun j ↦ routeDist inst (sched.routes j)) fun j _ ↦ (heq 0 j).le]
private lemma sum_subset_le_sum_farthest {d : Fin N → ℝ} (hd : ∀ c, 0 ≤ d c)
    {S J : Finset (Fin N)} (hcard : S.card ≤ J.card)
    (hJfar : ∀ c ∉ J, ∀ x ∈ J, d c ≤ d x) : ∑ c ∈ S, d c ≤ ∑ x ∈ J, d x := by
  have hinter : S.filter (· ∈ J) = J.filter (· ∈ S) := by ext x; simp [and_comm]
  have hS := Finset.sum_filter_add_sum_filter_not S (· ∈ J) d
  have hJ := Finset.sum_filter_add_sum_filter_not J (· ∈ S) d
  have hdiff_card : (S.filter (· ∉ J)).card ≤ (J.filter (· ∉ S)).card := by
    have hcS := Finset.card_filter_add_card_filter_not (s := S) (· ∈ J)
    have hcJ := Finset.card_filter_add_card_filter_not (s := J) (· ∈ S)
    rw [hinter] at hcS; omega
  rw [hinter] at hS
  suffices ∑ c ∈ S.filter (· ∉ J), d c ≤ ∑ x ∈ J.filter (· ∉ S), d x by linarith
  by_cases hSJ : (S.filter (· ∉ J)).Nonempty
  · have hJS : (J.filter (· ∉ S)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hSJ) hdiff_card)
    let m := (J.filter (· ∉ S)).inf' hJS d
    have h1 : ∑ c ∈ S.filter (· ∉ J), d c ≤ ((S.filter (· ∉ J)).card : ℝ) * m := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun c hc ↦ Finset.le_inf'
        hJS d fun x hx ↦ hJfar c (Finset.mem_filter.mp hc).2 x (Finset.mem_filter.mp hx).1
    have h2 : ((S.filter (· ∉ J)).card : ℝ) * m ≤ ((J.filter (· ∉ S)).card : ℝ) * m :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_card) (Finset.le_inf' hJS d fun x _ ↦ hd x)
    have h3 : ((J.filter (· ∉ S)).card : ℝ) * m ≤ ∑ x ∈ J.filter (· ∉ S), d x := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (f := fun _ ↦ m) fun _ hx ↦ Finset.inf'_le d hx
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSJ, Finset.sum_empty]
    exact Finset.sum_nonneg fun x _ ↦ hd x
/-- Third MO-VRPTW analytical upper bound ($f_3 \le u_3 = 2 \sum_{j \in \mathcal{J}} d(0, c_j)$). -/
theorem vrptwRouteBalance_le_two_sum_farthest {nMax : ℕ} (inst : VrptwInstance N)
    (sched : VrptwSchedule N K) (hpart : IsCustomerPartition sched.routes)
    (hlen : ∀ j : Fin K, (sched.routes j).length ≤ nMax) {J : Finset (Fin N)}
    (hJcard : min nMax N ≤ J.card)
    (hJfar : ∀ c ∉ J, ∀ j ∈ J, vrptwDist inst none (some c) ≤ vrptwDist inst none (some j)) :
    vrptwRouteBalance inst sched ≤ 2 * ∑ j ∈ J, vrptwDist inst none (some j) := by
  cases K with
  | zero =>
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ vrptwDist_nonneg inst none (some x))
  | succ _ =>
    simp only [vrptwRouteBalance]
    have hinf_nonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ routeDist inst (sched.routes j)) :=
      Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ routeDist_nonneg inst (sched.routes j)
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ routeDist inst (sched.routes j)) ≤ 2 * ∑ x ∈ J, vrptwDist inst none (some x) := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hcard_S : (sched.routes j).toFinset.card ≤ J.card :=
        (le_min (by rw [List.toFinset_card_of_nodup (hpart.2.1 j)]; exact hlen j)
          (by simpa using Finset.card_le_univ (sched.routes j).toFinset)).trans hJcard
      have hle1 := routeDist_le_two_sum_depot inst (sched.routes j)
      rw [sum_map_eq_sum_toFinset (hpart.2.1 j)] at hle1
      exact hle1.trans (mul_le_mul_of_nonneg_left (sum_subset_le_sum_farthest
        (fun c ↦ vrptwDist_nonneg inst none (some c)) hcard_S hJfar) (by norm_num))
    linarith
end VrptwTheory
/-- Concrete 3-customer planar Euclidean MO-VRPTW instance (`(3, 0)`, `(0, 4)`, `(-3, 0)`). -/
noncomputable def exampleVrptwInstance : VrptwInstance 3 where
  coords o := Option.elim o (WithLp.toLp 2 ![0, 0])
    ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![0, 4], WithLp.toLp 2 ![-3, 0]]
  demand := ![4, 5, 6]
  serviceTime := ![1, 1, 2]
  earliest := ![4, 9, 2]
  latest := ![8, 15, 10]
  capacity := 10
  maxRouteTime := 15
/-- Concrete 2-vehicle feasible schedule for `exampleVrptwInstance` (`[0, 1]` and `[2]`). -/
noncomputable def exampleFeasibleVrptw : VrptwSchedule 3 2 where
  routes := ![[0, 1], [2]]
  arrival := ![3, 10, 3]
  wait := ![1, 0, 0]
private lemma dist_toLp2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![x₂, y₂]) =
      √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]
/-- Non-vacuity verification: `exampleVrptwInstance` and `exampleFeasibleVrptw` satisfy
`IsWellFormedVrptw` and `IsFeasibleVrptw`, with exact Euclidean objectives `(18, 2, 6)`. -/
theorem exampleFeasibleVrptw_properties :
    IsWellFormedVrptw exampleVrptwInstance ∧
      IsFeasibleVrptw exampleVrptwInstance exampleFeasibleVrptw ∧
      vrptwTotalDist exampleVrptwInstance exampleFeasibleVrptw = 18 ∧
      vrptwVehicleCount exampleFeasibleVrptw = 2 ∧
      vrptwRouteBalance exampleVrptwInstance exampleFeasibleVrptw = 6 := by
  have h25 : √(25 : ℝ) = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hwf : IsWellFormedVrptw exampleVrptwInstance := by
    rw [isWellFormedVrptw_iff]
    refine ⟨by norm_num [exampleVrptwInstance], ?_, ?_, ?_, by norm_num [exampleVrptwInstance]⟩ <;>
      (intro c; fin_cases c <;> norm_num [exampleVrptwInstance])
  have hpart : IsCustomerPartition exampleFeasibleVrptw.routes := by
    rw [isCustomerPartition_iff]
    refine ⟨fun j ↦ by fin_cases j <;> simp [exampleFeasibleVrptw],
      fun j ↦ by fin_cases j <;> decide, fun c ↦ ⟨![0, 0, 1] c,
        by fin_cases c <;> simp [exampleFeasibleVrptw],
        fun j hj ↦ by fin_cases c <;> fin_cases j <;> simp [exampleFeasibleVrptw] at hj ⊢⟩⟩
  have hfeas : IsFeasibleVrptw exampleVrptwInstance exampleFeasibleVrptw := by
    rw [isFeasibleVrptw_iff]; refine ⟨hpart, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> norm_num [exampleFeasibleVrptw, exampleVrptwInstance]
    · intro c; fin_cases c <;>
        simp [isInTimeWindow_iff, exampleFeasibleVrptw, exampleVrptwInstance] <;> norm_num
    · intro j; fin_cases j <;> simp [exampleFeasibleVrptw, exampleVrptwInstance, dist_toLp2]
      norm_num [h25]
    · intro j; fin_cases j <;>
        simp [routeDuration_def, exampleFeasibleVrptw, exampleVrptwInstance, dist_toLp2] <;>
        norm_num [h25]
  let dRoute := fun j ↦ routeDist exampleVrptwInstance (exampleFeasibleVrptw.routes j)
  have hr0 : dRoute 0 = 12 := by
    simp [dRoute, routeDist_def, exampleFeasibleVrptw, exampleVrptwInstance, dist_toLp2]
    norm_num [h25]
  have hr1 : dRoute 1 = 6 := by
    simp [dRoute, routeDist_def, exampleFeasibleVrptw, exampleVrptwInstance, dist_toLp2]; norm_num
  have hf1 : vrptwTotalDist exampleVrptwInstance exampleFeasibleVrptw = 18 := by
    rw [vrptwTotalDist_def, Fin.sum_univ_two]; change dRoute 0 + dRoute 1 = 18; linarith
  have hf3 : vrptwRouteBalance exampleVrptwInstance exampleFeasibleVrptw = 6 := by
    simp only [vrptwRouteBalance]; change Finset.univ.sup' _ dRoute - Finset.univ.inf' _ dRoute = 6
    have hbd : ∀ j : Fin 2, 6 ≤ dRoute j ∧ dRoute j ≤ 12 := fun j ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;> linarith
    have hsup : Finset.univ.sup' Finset.univ_nonempty dRoute = 12 := le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ (hbd j).2) (hr0 ▸ Finset.le_sup' dRoute (Finset.mem_univ 0))
    have hinf : Finset.univ.inf' Finset.univ_nonempty dRoute = 6 := le_antisymm
      (hr1 ▸ Finset.inf'_le dRoute (Finset.mem_univ 1)) (Finset.le_inf' _ _ fun j _ ↦ (hbd j).1)
    linarith
  exact ⟨hwf, hfeas, hf1, rfl, hf3⟩
end MoVrptw
end Papers.arxiv_2607_17304

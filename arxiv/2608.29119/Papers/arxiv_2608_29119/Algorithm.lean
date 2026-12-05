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
public import Papers.arxiv_2608_29119.Formulation
public import Papers.arxiv_2608_29119.OptimalityCuts
public import Papers.arxiv_2608_29119.UpperBoundingFunctionals

import Papers.arxiv_2608_29119.RouteDecomposition
import Papers.arxiv_2608_29119.RouteReconstruction
import Papers.arxiv_2608_29119.Superadditivity
import Papers.arxiv_2608_29119.EuclideanWitnesses
import PaperLib.Combinatorics.Digraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Team Orienteering Problem: Two-Index ILM Algorithm and Feasibility Cuts

Formalization of Section 4.7 of *The Stochastic Team
Orienteering Problem* (`arXiv:2608.29119`), proved under standard Lean axioms:

1. Active-arc digraph $\mathcal{G}(\bar{x})$ (`activeDigraph`, `activeArcFinset`).
2. Set feasibility cuts `\eqref{setIneq}` (`SatisfiesSetFeasCut`): combinatorial and UBF validity,
   violation, `|S| = 1` erratum (`exists_setFeasCut_invalid_of_card_one`), and `sol.y k ≤ 0`.
3. Route feasibility cuts `\eqref{routeIneq}` (`SatisfiesRouteFeasCut`, `pathInteriorFinset`).
4. Left/right subpath feasibility cuts `\eqref{subpathIneq1}`–`\eqref{subpathIneq2}`
   (`leftFeasibleExt`, `rightFeasibleExt`, `SatisfiesLeftSubpathFeasCut`,
   `SatisfiesRightSubpathFeasCut`).
5. Subtour elimination `\eqref{eq:2secs}` and cycle-freeness of `activeDigraph sol`.
6. Algorithm 2 exactness (`isFeasibleFirstStage_of_no_violated_feasCuts`,
   `twoILM_exactness_customerScheme`, `twoILM_exactness_customerScheme_with_ubf`,
   `twoILM_exactness_routeScheme`, `twoILM_exactness_repairedSolutionScheme`) and Euclidean
   separation witness (`exists_feasCut_separation_witness`).

## Source correspondence

`main.tex` (Section 4.7, lines 925–1075).

## Formalization Notes

1. For `|N(r)| = 1`, `\eqref{setIneq}` evaluates to `0 ≤ -1` and cuts off feasible solutions, while
   `\eqref{routeIneq}` evaluates to `0 ≤ 0` and fails to cut off infeasible 1-customer routes
   (`exists_setFeasCut_invalid_of_card_one`); `sol.y k ≤ 0` is valid and separating.
2. Subtour elimination violation from an active directed cycle requires `0 ≤ sol.x (k, k)`.
3. Customer-scheme exactness (`twoILM_exactness_customerScheme`,
   `twoILM_exactness_customerScheme_with_ubf`) restricts `\eqref{eq:optcuts3}` to customer paths
   `w` satisfying `1 / 2 ≤ δ_{r_w}` (`README.md#formalization-notes` §8).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2608_29119

/-! ### Section 1: Active Arc Digraph $\mathcal{G}(\bar{x})$ -/

section ActiveGraph
variable {V : Type*}

/-- Active-arc digraph $\mathcal{G}(\bar{x})$ with arcs `(u, v)` having `u ≠ v` and
`0 < sol.x (u, v)`. -/
def activeDigraph (sol : FirstStageVars V) : Digraph V where
  Adj u v := u ≠ v ∧ 0 < sol.x (u, v)

lemma activeDigraph_def (sol : FirstStageVars V) :
    activeDigraph sol = ⟨fun u v ↦ u ≠ v ∧ 0 < sol.x (u, v)⟩ := by rfl

@[simp, grind =] theorem activeDigraph_adj (sol : FirstStageVars V) (u v : V) :
    (activeDigraph sol).Adj u v ↔ u ≠ v ∧ 0 < sol.x (u, v) := by rfl

/-- `activeDigraph sol` is loopless. -/
theorem activeDigraph_isLoopless (sol : FirstStageVars V) : (activeDigraph sol).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- Finset $\bar{A}$ of active arcs `(u, v)` with `u ≠ v` and `0 < sol.x (u, v)`. -/
noncomputable def activeArcFinset [Fintype V] [DecidableEq V] (sol : FirstStageVars V) :
    Finset (V × V) := (fullArcFinset V).filter fun e ↦ 0 < sol.x e

lemma activeArcFinset_def [Fintype V] [DecidableEq V] (sol : FirstStageVars V) :
    activeArcFinset sol = (fullArcFinset V).filter fun e ↦ 0 < sol.x e := by rfl

@[simp, grind =] theorem mem_activeArcFinset_iff [Fintype V] [DecidableEq V]
    (sol : FirstStageVars V) {e : V × V} :
    e ∈ activeArcFinset sol ↔ e.1 ≠ e.2 ∧ 0 < sol.x e := by simp [activeArcFinset_def]

/-- Every arc of an active route belongs to `activeArcFinset sol`. -/
theorem StopInstance.arcFinset_subset_activeArcFinset_of_mem_activeRoutes [Fintype V]
    [DecidableEq V] {I : StopInstance V} {sol : FirstStageVars V} {r : List V}
    (hr : r ∈ I.activeRoutes sol) : arcFinset r ⊆ activeArcFinset sol := fun e he ↦ by
  have hmem := (I.mem_activeRoutes_iff sol).mp hr
  have hnd := (I.isNonEmptyRoute_iff.mp hmem.1).1.nodup
  exact (mem_activeArcFinset_iff sol).mpr
    ⟨mem_fullArcFinset_iff.mp (arcFinset_subset_fullArcFinset hnd he),
      by rw [hmem.2 e he]; norm_num⟩

private lemma isChain_activeDigraph_of_arc_pos {w : List V} {sol : FirstStageVars V}
    (hnd : w.Nodup) (hx : ∀ e ∈ arcList w, 0 < sol.x e) :
    w.IsChain (activeDigraph sol).Adj := by
  rw [List.isChain_iff_getElem]; intro i hi
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hne : w[i] ≠ w[i + 1] := fun heq ↦
    absurd (congrArg Fin.val (@hinj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ heq)) (by dsimp; omega)
  have hsplit : w = w.take i ++ [w[i], w[i + 1]] ++ w.drop (i + 2) := by
    have h1 := List.take_append_drop i w
    rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hi), List.drop_eq_getElem_cons hi] at h1
    conv_lhs => rw [← h1]
    simp [List.append_assoc]
  exact (activeDigraph_adj sol _ _).mpr ⟨hne, hx _ ((arcList_infix_of_infix
    ⟨w.take i, w.drop (i + 2), hsplit.symm⟩).subset (by simp))⟩

/-- Every active route of `sol` is a directed path from `I.source` to `I.sink` in
`activeDigraph sol`. -/
theorem StopInstance.isDirectedPathFromTo_activeDigraph_of_mem_activeRoutes [Fintype V]
    [DecidableEq V] {I : StopInstance V} {sol : FirstStageVars V} {r : List V}
    (hr : r ∈ I.activeRoutes sol) :
    (activeDigraph sol).IsDirectedPathFromTo r I.source I.sink := by
  have hmem := (I.mem_activeRoutes_iff sol).mp hr
  have hroute := (I.isNonEmptyRoute_iff.mp hmem.1).1
  exact (Digraph.isDirectedPathFromTo_iff).mpr
    ⟨⟨(I.isRoute_iff.mp hroute).isDirectedPath.ne_nil, hroute.nodup,
      isChain_activeDigraph_of_arc_pos hroute.nodup fun e he ↦
        by rw [hmem.2 e (mem_arcFinset_iff.mpr he)]; norm_num⟩,
      hroute.head?_eq, hroute.getLast?_eq⟩

/-- For an integer route flow, a non-`(source, sink)` arc belongs to `activeArcFinset sol` iff it
lies on some active route. -/
theorem StopInstance.IsIntegerRouteFlow.mem_activeArcFinset_iff [Fintype V] [DecidableEq V]
    {I : StopInstance V} {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol)
    {e : V × V} (hne : e ≠ (I.source, I.sink)) :
    e ∈ activeArcFinset sol ↔ ∃ r ∈ I.activeRoutes sol, e ∈ arcFinset r := by
  rw [_root_.Papers.arxiv_2608_29119.mem_activeArcFinset_iff]
  refine ⟨fun ⟨hdiff, hpos⟩ ↦ (hsol.x_eq_one_iff (mem_fullArcFinset_iff.mpr hdiff) hne).mp
    ((hsol.x_eq_zero_or_one hne).resolve_left hpos.ne'), fun ⟨r, hr, her⟩ ↦ ?_⟩
  have hmem := (I.mem_activeRoutes_iff sol).mp hr
  exact ⟨mem_fullArcFinset_iff.mp (arcFinset_subset_fullArcFinset
    (I.isNonEmptyRoute_iff.mp hmem.1).1.nodup her), by rw [hmem.2 e her]; norm_num⟩

end ActiveGraph

/-! ### Section 2: Set Feasibility Cut `\eqref{setIneq}` -/

section SetFeasibilityCut

/-- Set feasibility cut `\eqref{setIneq}` on `S`:
$\sum_{i \in S} \sum_{j \in S} x_{ij} \leq |S| - 2$. -/
def StopInstance.SatisfiesSetFeasCut {V : Type*} (_I : StopInstance V) (S : Finset V)
    (sol : FirstStageVars V) : Prop := ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) ≤ (S.card : ℝ) - 2

lemma StopInstance.satisfiesSetFeasCut_def {V : Type*} (I : StopInstance V) (S : Finset V)
    (sol : FirstStageVars V) :
    I.SatisfiesSetFeasCut S sol = (∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) ≤ (S.card : ℝ) - 2) := by rfl

@[simp, grind =] theorem StopInstance.satisfiesSetFeasCut_iff {V : Type*} (I : StopInstance V)
    (S : Finset V) (sol : FirstStageVars V) :
    I.SatisfiesSetFeasCut S sol ↔ ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) ≤ (S.card : ℝ) - 2 := by rfl

section SetFeasValidity
variable {V : Type*}

private lemma pathInterior_nodup_of_isRoute {I : StopInstance V} {r : List V}
    (hr : I.IsRoute r) : (Digraph.pathInterior r).Nodup :=
  hr.nodup.sublist (List.IsInfix.sublist ⟨[I.source], [I.sink], by
    simpa [List.append_assoc] using hr.eq_cons_pathInterior_concat.symm⟩)

private lemma isCustomerPath_pathInterior_of_isNonEmptyRoute {I : StopInstance V} {r : List V}
    (hr : I.IsNonEmptyRoute r) : I.IsCustomerPath (Digraph.pathInterior r) := by
  obtain ⟨hr_route, hw_ne⟩ := I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr
  rw [I.isCustomerPath_iff, isDirectedPath_stopDigraph_iff]
  exact ⟨⟨hw_ne, pathInterior_nodup_of_isRoute hr_route⟩,
    (I.isRoute_iff.mp hr_route).isDirectedPath.head_notMem_pathInterior hr_route.head?_eq,
    (I.isRoute_iff.mp hr_route).isDirectedPath.getLast_notMem_pathInterior hr_route.getLast?_eq⟩

private lemma card_customerFinset_eq_length [DecidableEq V] {I : StopInstance V} {r : List V}
    (hr : I.IsRoute r) : (I.customerFinset r).card = (Digraph.pathInterior r).length := by
  rw [I.customerFinset_isRoute hr, nodeFinset_def,
    List.toFinset_card_of_nodup (pathInterior_nodup_of_isRoute hr)]

variable [Fintype V] [DecidableEq V]

private lemma sum_subsquare_le_card_sub_two_of_ne {I : StopInstance V} {sol : FirstStageVars V}
    (hflow : I.IsIntegerRouteFlow sol) {S : Finset V} (hS : S ⊆ I.customers) (hcard : 2 ≤ S.card)
    (hne : ∀ r ∈ I.activeRoutes sol, S ⊆ I.customerFinset r → False) :
    ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) ≤ (S.card : ℝ) - 2 := by
  obtain ⟨m, hm⟩ := hflow.sum_subsquare_natCast hS
  have hle := hflow.sum_subsquare_le_card_sub_one hS (Finset.card_pos.mp (by omega))
  have hne_sub : m ≠ S.card - 1 := fun heq ↦ by
    have hsum_eq : ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) = (S.card : ℝ) - 1 := by
      rw [hm, heq, Nat.cast_sub (by omega), Nat.cast_one]
    obtain ⟨r, hr, w, hperf, hw⟩ := (hflow.sum_subsquare_eq_card_sub_one_iff hS hcard).mp hsum_eq
    exact hne r hr fun k hk ↦ I.mem_customerFinset_iff.mpr
      ⟨(I.performsPath_iff.mp hperf).2.2.subset (mem_nodeFinset_iff.mp (hw ▸ hk)),
        (I.mem_customers_iff.mp (hS hk)).1, (I.mem_customers_iff.mp (hS hk)).2⟩
  have hm_le : m ≤ S.card - 1 := Nat.cast_le (α := ℝ).mp (by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hm ▸ hle)
  have hm_r : (m : ℝ) ≤ ((S.card - 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  rw [Nat.cast_sub hcard, Nat.cast_ofNat] at hm_r; linarith

/-- **Validity of `\eqref{setIneq}`**: if `S ⊆ I.customers`, `2 ≤ S.card`, and no feasible
non-empty route visits all of `S`, then `I.SatisfiesSetFeasCut S sol` holds. -/
theorem StopInstance.satisfiesSetFeasCut_valid {I : StopInstance V} {S : Finset V}
    (hS : S ⊆ I.customers) (hcard : 2 ≤ S.card) {sol : FirstStageVars V}
    (hsol : I.IsFeasibleFirstStage sol)
    (hno_feas : ∀ r, I.IsNonEmptyRoute r → S ⊆ I.customerFinset r → ¬ I.IsFeasibleRoute r) :
    I.SatisfiesSetFeasCut S sol :=
  (I.satisfiesSetFeasCut_iff S sol).mpr
    (sum_subsquare_le_card_sub_two_of_ne hsol.isIntegerRouteFlow hS hcard fun r hr hSr ↦
      hno_feas r ((I.mem_activeRoutes_iff sol).mp hr).1 hSr
        ((I.satisfiesChanceConstraints_iff sol).mp hsol.satisfiesChanceConstraints r hr))

/-- **Algorithm 2 UBF reliability validity for `\eqref{setIneq}`**: if `Lμ, Lσ` lower-bound
mean/variance of active routes visiting `S` (`2 ≤ S.card`) and `ubfReliability Lμ Lσ I.Tmax < I.α`,
then `I.SatisfiesSetFeasCut S sol` holds. -/
theorem StopInstance.satisfiesSetFeasCut_valid_of_ubfReliability_lt {I : StopInstance V}
    {S : Finset V} (hS : S ⊆ I.customers) (hcard : 2 ≤ S.card) {sol : FirstStageVars V}
    (hsol : I.IsFeasibleFirstStage sol) {Lμ : ℝ} {Lσ : ℝ≥0}
    (hLμ : ∀ r ∈ I.activeRoutes sol, S ⊆ I.customerFinset r → Lμ ≤ I.routeMean r)
    (hLσ : ∀ r ∈ I.activeRoutes sol, S ⊆ I.customerFinset r → Lσ ≤ I.routeVar r)
    (hub : ubfReliability Lμ Lσ I.Tmax < I.α) : I.SatisfiesSetFeasCut S sol := by
  refine (I.satisfiesSetFeasCut_iff S sol).mpr
    (sum_subsquare_le_card_sub_two_of_ne hsol.isIntegerRouteFlow hS hcard fun r hr hSr ↦ ?_)
  have hr_feas := (I.satisfiesChanceConstraints_iff sol).mp hsol.satisfiesChanceConstraints r hr
  have hr_ub := I.routeReliability_le_ubfReliability (hLμ r hr hSr) (hLσ r hr hSr)
    (I.routeReliability_ge_half_of_relaxedFirstStage hsol.isRelaxedFirstStage hr)
  linarith [((I.isFeasibleRoute_iff).mp hr_feas).2]

/-- **Held–Karp UBF reliability corollary for `\eqref{setIneq}`**: under both triangle
inequalities, if Held–Karp 1-tree reliability $\delta_{\mathrm{UB}} < \alpha$ on `S`, then
`I.SatisfiesSetFeasCut S sol` holds. -/
theorem StopInstance.satisfiesSetFeasCut_valid_of_heldKarp_lt {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {S : Finset V} (hS : S ⊆ I.customers)
    (hcard : 2 ≤ S.card) {sol : FirstStageVars V} (hsol : I.IsFeasibleFirstStage sol)
    (cμ cσ : Sym2 (Option {k : V // k ∈ S}) → ℝ) (πμ πσ : Option {k : V // k ∈ S} → ℝ)
    (hcμ_src : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ I.source u.1)
    (hcμ_snk : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ u.1 I.sink)
    (hcμ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cμ s(some u, some v) ≤ I.μ u.1 v.1)
    (hcσ_src : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq I.source u.1 : ℝ))
    (hcσ_snk : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq u.1 I.sink : ℝ))
    (hcσ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cσ s(some u, some v) ≤ (I.σSq u.1 v.1 : ℝ))
    (hub : ubfReliability (heldKarpOneTreeLB none cμ πμ)
      (heldKarpOneTreeLB none cσ πσ).toNNReal I.Tmax < I.α) :
    I.SatisfiesSetFeasCut S sol :=
  I.satisfiesSetFeasCut_valid_of_ubfReliability_lt hS hcard hsol
    (fun _r hr hSr ↦ I.heldKarpUBF_mean_lower_bound cμ πμ hcμ_src hcμ_snk hcμ_cust hμ
      (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1 hSr hcard)
    (fun _r hr hSr ↦ I.heldKarpUBF_var_lower_bound cσ πσ hcσ_src hcσ_snk hcσ_cust hσ
      (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1 hSr hcard)
    hub

/-- Every active route `r ∈ I.activeRoutes sol` strictly violates `\eqref{setIneq}` on
`I.customerFinset r`. -/
theorem StopInstance.not_satisfiesSetFeasCut_of_mem_activeRoutes {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {r : List V}
    (hr : r ∈ I.activeRoutes sol) : ¬ I.SatisfiesSetFeasCut (I.customerFinset r) sol := by
  rw [I.satisfiesSetFeasCut_iff]
  have hr_ne := ((I.mem_activeRoutes_iff sol).mp hr).1
  have hr_route := (I.isNonEmptyRoute_iff.mp hr_ne).1
  set w := Digraph.pathInterior r
  have hw_set : nodeFinset w = I.customerFinset r := (I.customerFinset_isRoute hr_route).symm
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil w
    (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr_ne).2
  have hsum := (hsol.sum_subsquare_eq_sub_one_visit_iff (I.customerFinset_subset_customers r)
    ⟨k, hw_set ▸ mem_nodeFinset_iff.mpr hk⟩).mpr ⟨r, hr, w,
      (I.performsPath_iff_infix_pathInterior hr_route
        (isCustomerPath_pathInterior_of_isNonEmptyRoute hr_ne)).mpr (List.infix_refl w), hw_set⟩
  linarith

/-- **Sharp 1-customer feasibility cut**: under both triangle inequalities, if
`[I.source, k, I.sink]` is infeasible, then `sol.y k ≤ 0` for every feasible `sol`. -/
theorem StopInstance.y_le_zero_of_not_isFeasibleRoute_singleton {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {k : V} (hk : k ∈ I.customers)
    (hinfeas : ¬ I.IsFeasibleRoute [I.source, k, I.sink]) {sol : FirstStageVars V}
    (hsol : I.IsFeasibleFirstStage sol) : sol.y k ≤ 0 := by
  rcases hsol.isIntegerRouteFlow.y_eq_zero_or_one k with hy0 | hy1
  · exact hy0.le
  · exfalso
    obtain ⟨r, hr, hkr⟩ := (hsol.isIntegerRouteFlow.y_eq_one_iff hk).mp hy1
    have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
    have hrel_le := I.routeReliability_le_singleCustomerReliability hμ hσ hr_route
      (I.routeReliability_ge_half_of_relaxedFirstStage hsol.isRelaxedFirstStage hr) hkr
    have hr_feas := (I.satisfiesChanceConstraints_iff sol).mp hsol.satisfiesChanceConstraints r hr
    have hα_le : I.α ≤ I.routeReliability [I.source, k, I.sink] := by
      simpa [I.singleCustomerReliability_def, I.routeOfCustomerPath_def] using
        ((I.isFeasibleRoute_iff).mp hr_feas).2.trans hrel_le
    have hkc := I.mem_customers_iff.mp hk
    exact hinfeas ((I.isFeasibleRoute_iff).mpr
      ⟨(I.isRoute_iff).mpr (isDirectedPathFromTo_stopDigraph_iff.mpr
        ⟨List.cons_ne_nil _ _, by simp [hkc.1.symm, hkc.2, I.source_ne_sink], rfl, rfl⟩), hα_le⟩)

/-- The single-customer cut `sol.y k ≤ 0` separates `I.varsOfRouteSet {[I.source, k, I.sink]}`. -/
theorem StopInstance.not_y_le_zero_of_varsOfRouteSet_singleton {I : StopInstance V} {k : V}
    (hk : k ∈ I.customers) : ¬ (I.varsOfRouteSet {[I.source, k, I.sink]}).y k ≤ 0 := by
  have hkc := I.mem_customers_iff.mp hk
  have hk_cf : k ∈ I.customerFinset [I.source, k, I.sink] :=
    I.mem_customerFinset_iff.mpr ⟨by simp, hkc.1, hkc.2⟩
  rw [I.varsOfRouteSet_y, ite_eq_left_iff.mpr fun h ↦
    absurd ⟨[I.source, k, I.sink], Finset.mem_singleton_self _, hk_cf⟩ h]
  norm_num

end SetFeasValidity
end SetFeasibilityCut

/-! ### Section 3: Route Feasibility Cut `\eqref{routeIneq}` -/

section RouteFeasibilityCut

/-- Finset of interior vertices of a list `w`, obtained from `Digraph.pathInterior w`. -/
def pathInteriorFinset {V : Type*} [DecidableEq V] (w : List V) : Finset V :=
  (Digraph.pathInterior w).toFinset

lemma pathInteriorFinset_def {V : Type*} [DecidableEq V] (w : List V) :
    pathInteriorFinset w = (Digraph.pathInterior w).toFinset := by rfl

@[simp, grind =] theorem mem_pathInteriorFinset_iff {V : Type*} [DecidableEq V] {w : List V}
    {k : V} : k ∈ pathInteriorFinset w ↔ k ∈ Digraph.pathInterior w := by
  simp [pathInteriorFinset_def]

@[simp] theorem pathInteriorFinset_nil {V : Type*} [DecidableEq V] :
    pathInteriorFinset ([] : List V) = ∅ := by simp [pathInteriorFinset_def]

@[simp] theorem pathInteriorFinset_singleton {V : Type*} [DecidableEq V] (v : V) :
    pathInteriorFinset [v] = ∅ := by simp [pathInteriorFinset_def]

@[simp] theorem pathInteriorFinset_pair {V : Type*} [DecidableEq V] (u v : V) :
    pathInteriorFinset [u, v] = ∅ := by simp [pathInteriorFinset_def]

/-- Endpoint-exclusion membership for `pathInteriorFinset` on duplicate-free nonempty lists. -/
theorem mem_pathInteriorFinset_iff_of_nodup {V : Type*} [DecidableEq V] {w : List V}
    (hnd : w.Nodup) (hw : w ≠ []) {k : V} :
    k ∈ pathInteriorFinset w ↔ k ∈ w ∧ k ≠ w.head hw ∧ k ≠ w.getLast hw := by
  rw [mem_pathInteriorFinset_iff, Digraph.mem_pathInterior_iff hnd (List.head?_eq_some_head hw)
    (List.getLast?_eq_some_getLast hw)]

/-- Cardinality of `pathInteriorFinset w` for a duplicate-free list `w`. -/
theorem pathInteriorFinset_card {V : Type*} [DecidableEq V] {w : List V} (hnd : w.Nodup) :
    (pathInteriorFinset w).card = w.length - 2 := by
  have hsub : List.Sublist (Digraph.pathInterior w) w :=
    (List.dropLast_sublist w.tail).trans (List.tail_sublist w)
  rw [pathInteriorFinset_def, List.toFinset_card_of_nodup (hnd.sublist hsub),
    Digraph.pathInterior_def, List.length_dropLast, List.length_tail]
  omega

/-- For a non-empty route `r`, `I.routeCustomerArcFinset r = arcFinset (Digraph.pathInterior r)`.
-/
theorem StopInstance.routeCustomerArcFinset_eq_arcFinset_pathInterior {V : Type*} [DecidableEq V]
    {I : StopInstance V} {r : List V} (hr : I.IsNonEmptyRoute r) :
    I.routeCustomerArcFinset r = arcFinset (Digraph.pathInterior r) := by
  obtain ⟨hroute, hw_ne⟩ := I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr
  set w := Digraph.pathInterior r
  have hsrc_not : I.source ∉ w :=
    (I.isRoute_iff.mp hroute).isDirectedPath.head_notMem_pathInterior hroute.head?_eq
  have hsnk_not : I.sink ∉ w :=
    (I.isRoute_iff.mp hroute).isDirectedPath.getLast_notMem_pathInterior hroute.getLast?_eq
  have harc_r : arcList r =
      [(I.source, w.head hw_ne)] ++ arcList w ++ [(w.getLast hw_ne, I.sink)] := by
    have hr_eq : r = ([I.source] ++ w) ++ [I.sink] := by
      simpa [w, List.append_assoc] using hroute.eq_cons_pathInterior_concat
    conv_lhs => rw [hr_eq]
    rw [arcList_append (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) w)
        (List.cons_ne_nil _ _), arcList_append (List.cons_ne_nil _ _) hw_ne]
    simp [List.getLast_cons hw_ne]
  ext e; rw [I.mem_routeCustomerArcFinset_iff, mem_arcFinset_iff, harc_r]
  simp only [List.mem_append, List.mem_singleton]
  refine ⟨fun h ↦ ?_, fun he ↦ ?_⟩
  · rcases h with ⟨(h1 | hmid) | h2, hs1, _, _, ht2⟩
    · exact absurd (congrArg Prod.fst h1) hs1
    · exact hmid
    · exact absurd (congrArg Prod.snd h2) ht2
  · have hm := mem_of_mem_arcList he
    exact ⟨.inl (.inr he), fun h ↦ hsrc_not (h ▸ hm.1), fun h ↦ hsnk_not (h ▸ hm.1),
      fun h ↦ hsrc_not (h ▸ hm.2), fun h ↦ hsnk_not (h ▸ hm.2)⟩

/-- Route feasibility cut `\eqref{routeIneq}` forbidding infeasible route `r`. -/
def StopInstance.SatisfiesRouteFeasCut {V : Type*} [DecidableEq V] (I : StopInstance V)
    (r : List V) (sol : FirstStageVars V) : Prop :=
  ∑ e ∈ I.routeCustomerArcFinset r, sol.x e ≤
    ∑ k ∈ pathInteriorFinset (Digraph.pathInterior r), sol.y k

lemma StopInstance.satisfiesRouteFeasCut_def {V : Type*} [DecidableEq V] (I : StopInstance V)
    (r : List V) (sol : FirstStageVars V) :
    I.SatisfiesRouteFeasCut r sol =
      (∑ e ∈ I.routeCustomerArcFinset r, sol.x e ≤
        ∑ k ∈ pathInteriorFinset (Digraph.pathInterior r), sol.y k) := by rfl

@[simp, grind =] theorem StopInstance.satisfiesRouteFeasCut_iff {V : Type*} [DecidableEq V]
    (I : StopInstance V) (r : List V) (sol : FirstStageVars V) :
    I.SatisfiesRouteFeasCut r sol ↔
      ∑ e ∈ I.routeCustomerArcFinset r, sol.x e ≤
        ∑ k ∈ pathInteriorFinset (Digraph.pathInterior r), sol.y k := by rfl

section RouteFeasProofs
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_arcFinset_le_sum_dropLast {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) :
    ∀ (w : List V), w.Nodup → (∀ k ∈ w, k ∈ I.customers) →
      ∑ e ∈ arcFinset w, sol.x e ≤ ∑ k ∈ w.dropLast.toFinset, sol.y k
  | [], _, _ | [_], _, _ => by simp
  | u :: v :: xs, hnd, hcust => by
    have hu_not : u ∉ v :: xs := (List.nodup_cons.mp hnd).1
    have ih := sum_arcFinset_le_sum_dropLast hsol (v :: xs) hnd.of_cons
      fun k hk ↦ hcust k (List.mem_cons_of_mem u hk)
    have harc_not : (u, v) ∉ arcFinset (v :: xs) := fun h ↦
      hu_not (mem_of_mem_arcList (mem_arcFinset_iff.mp h)).1
    have hu_drop : u ∉ (v :: xs).dropLast.toFinset := fun h ↦
      hu_not (List.mem_of_mem_dropLast (List.mem_toFinset.mp h))
    have hdrop_eq : (u :: v :: xs).dropLast.toFinset = insert u (v :: xs).dropLast.toFinset := by
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v xs), List.toFinset_cons]
    have hconn := ((I.satisfiesConnectivity_iff sol).mp
      ((I.isIntegerRouteFlow_iff sol).mp hsol).2.1) u (hcust u (List.mem_cons_self ..)) |>.2
    have hxy : sol.x (u, v) ≤ sol.y u := hconn ▸ Finset.single_le_sum (fun e _ ↦ hsol.x_nonneg e)
      (Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr fun (h : u = v) ↦
        hu_not (h ▸ List.mem_cons_self ..), rfl⟩)
    rw [arcFinset_cons_cons, Finset.sum_insert harc_not, hdrop_eq, Finset.sum_insert hu_drop]
    exact add_le_add hxy ih

private lemma sum_arcFinset_le_sum_pathInterior_aux {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) :
    ∀ (w : List V), w.Nodup → (∀ k ∈ w, k ∈ I.customers) →
      (w.length ≤ 1 ∨ ∃ e ∈ arcFinset w, sol.x e = 0) →
      ∑ e ∈ arcFinset w, sol.x e ≤ ∑ k ∈ pathInteriorFinset w, sol.y k
  | [], _, _, _ | [_], _, _, _ => by simp
  | [u, v], _, _, hzero => by
    rcases hzero with hlen | ⟨e, he, hex⟩
    · simp at hlen
    · have he_eq : e = (u, v) := by simpa using he
      simp [← he_eq, hex]
  | u :: v :: x :: xs, hnd, hcust, hzero => by
    have hnd_tail := hnd.of_cons
    have hu_not : u ∉ v :: x :: xs := (List.nodup_cons.mp hnd).1
    have harc_not : (u, v) ∉ arcFinset (v :: x :: xs) := fun h ↦
      hu_not (mem_of_mem_arcList (mem_arcFinset_iff.mp h)).1
    by_cases hxuv : sol.x (u, v) = 0
    · have hdl := sum_arcFinset_le_sum_dropLast hsol (v :: x :: xs) hnd_tail
        fun k hk ↦ hcust k (List.mem_cons_of_mem u hk)
      rw [arcFinset_cons_cons, Finset.sum_insert harc_not, hxuv, zero_add]
      simpa [pathInteriorFinset_def, Digraph.pathInterior_def] using hdl
    · have hzero_tail : ∃ e ∈ arcFinset (v :: x :: xs), sol.x e = 0 := by
        rcases hzero with hlen | ⟨e, he, hex⟩
        · simp at hlen
        · rw [arcFinset_cons_cons, Finset.mem_insert] at he
          exact he.elim (fun h ↦ absurd hex (h ▸ hxuv)) fun h ↦ ⟨e, h, hex⟩
      have ih := sum_arcFinset_le_sum_pathInterior_aux hsol (v :: x :: xs) hnd_tail
        (fun k hk ↦ hcust k (List.mem_cons_of_mem u hk)) (.inr hzero_tail)
      have hconn := ((I.satisfiesConnectivity_iff sol).mp
        ((I.isIntegerRouteFlow_iff sol).mp hsol).2.1) v
        (hcust v (List.mem_cons_of_mem u (List.mem_cons_self ..))) |>.1
      have hxy : sol.x (u, v) ≤ sol.y v := hconn ▸ Finset.single_le_sum (fun e _ ↦ hsol.x_nonneg e)
        (Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr fun (h : u = v) ↦
          hu_not (h ▸ List.mem_cons_self ..), rfl⟩)
      have hpi_eq : pathInteriorFinset (u :: v :: x :: xs) =
          insert v (pathInteriorFinset (v :: x :: xs)) := by
        simp [pathInteriorFinset_def, Digraph.pathInterior_def,
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil x xs)]
      have hv_not_pi : v ∉ pathInteriorFinset (v :: x :: xs) := fun h ↦
        (List.nodup_cons.mp hnd_tail).1 (List.mem_of_mem_dropLast (mem_pathInteriorFinset_iff.mp h))
      rw [arcFinset_cons_cons, Finset.sum_insert harc_not, hpi_eq, Finset.sum_insert hv_not_pi]
      exact add_le_add hxy ih

/-- **Key pigeonhole arc-to-interior bound**: for an integer route flow `sol` and customer path
`w`, if `w.length ≤ 1` or some arc of `w` has `sol.x e = 0`, then active arcs along `w` are at
most visited interior customers `∑ k ∈ pathInteriorFinset w, sol.y k`. -/
theorem StopInstance.sum_arcFinset_le_sum_pathInterior_of_exists_zero {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {w : List V}
    (hw : I.IsCustomerPath w) (hzero : w.length ≤ 1 ∨ ∃ e ∈ arcFinset w, sol.x e = 0) :
    ∑ e ∈ arcFinset w, sol.x e ≤ ∑ k ∈ pathInteriorFinset w, sol.y k := by
  have hwp := I.isCustomerPath_iff.mp hw
  exact sum_arcFinset_le_sum_pathInterior_aux hsol w hwp.1.nodup
    (fun k hk ↦ I.mem_customers_iff.mpr ⟨fun h ↦ hwp.2.1 (h ▸ hk), fun h ↦ hwp.2.2 (h ▸ hk)⟩)
    hzero

private lemma active_infix_of_not_zero {I : StopInstance V} {sol : FirstStageVars V}
    (hflow : I.IsIntegerRouteFlow sol) {w : List V} (hw : I.IsCustomerPath w)
    (hnot : ¬ (w.length ≤ 1 ∨ ∃ e ∈ arcFinset w, sol.x e = 0)) :
    2 ≤ w.length ∧ ∃ r ∈ I.activeRoutes sol,
      I.PerformsPath r w ∧ w <:+: Digraph.pathInterior r := by
  push Not at hnot
  have hwp := I.isCustomerPath_iff.mp hw
  have hlen : 2 ≤ w.length := Nat.succ_le_of_lt hnot.1
  have hx_all : ∀ e ∈ arcFinset w, sol.x e = 1 := fun e he ↦
    (hflow.x_eq_zero_or_one fun h ↦ hwp.2.1 ((Prod.mk.inj h).1 ▸
      (mem_of_mem_arcList (mem_arcFinset_iff.mp he)).1)).resolve_left (hnot.2 e he)
  have hy_head : sol.y (w.head hwp.1.ne_nil) = 1 := by
    obtain ⟨a, xs, hweq⟩ := List.exists_cons_of_ne_nil hwp.1.ne_nil
    have hxs_ne : xs ≠ [] := fun h ↦ by simp [hweq, h] at hlen
    obtain ⟨b, ys, hxseq⟩ := List.exists_cons_of_ne_nil hxs_ne
    have hw_eq : w = a :: b :: ys := hweq.trans (congrArg (a :: ·) hxseq)
    have hab : (a, b) ∈ arcFinset w := by simp [hw_eq]
    have hab_ne : (a, b) ≠ (I.source, I.sink) := fun h ↦
      hwp.2.1 ((Prod.mk.inj h).1 ▸ (by simp [hw_eq]))
    obtain ⟨r', hr', hab_r'⟩ := (hflow.x_eq_one_iff
      (arcFinset_subset_fullArcFinset hwp.1.nodup hab) hab_ne).mp (hx_all _ hab)
    have ha_cust : a ∈ I.customers := I.mem_customers_iff.mpr
      ⟨fun h ↦ hwp.2.1 (h ▸ (by simp [hw_eq])), fun h ↦ hwp.2.2 (h ▸ (by simp [hw_eq]))⟩
    simpa [hw_eq] using (hflow.y_eq_one_iff ha_cust).mpr ⟨r', hr', I.mem_customerFinset_iff.mpr
      ⟨(mem_of_mem_arcList (mem_arcFinset_iff.mp hab_r')).1,
        (I.mem_customers_iff.mp ha_cust).1, (I.mem_customers_iff.mp ha_cust).2⟩⟩
  obtain ⟨r, hr, hperf⟩ := hflow.exists_activeRoute_performsPath hw hx_all hy_head
  exact ⟨hlen, r, hr, hperf, (I.performsPath_iff_infix_pathInterior
    (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1 hw).mp hperf⟩

private lemma routeOfCustomerPath_feasible_of_infix {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsFeasibleFirstStage sol) {r u : List V} (hr : r ∈ I.activeRoutes sol)
    (hu : I.IsCustomerPath u) (hinf : u <:+: Digraph.pathInterior r) :
    I.IsFeasibleRoute (I.routeOfCustomerPath u) := by
  have hrel_le := I.routeReliability_le_routeOfCustomerPath_of_infix hμ hσ
    (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
    (I.routeReliability_ge_half_of_relaxedFirstStage hsol.isRelaxedFirstStage hr) hu hinf
  have hr_feas := (I.satisfiesChanceConstraints_iff sol).mp hsol.satisfiesChanceConstraints r hr
  exact (I.isFeasibleRoute_iff).mpr
    ⟨I.isRoute_routeOfCustomerPath hu, ((I.isFeasibleRoute_iff).mp hr_feas).2.trans hrel_le⟩

private lemma sum_arcFinset_eq_sub_one_of_infix {I : StopInstance V} {sol : FirstStageVars V}
    {r w : List V} (hr : r ∈ I.activeRoutes sol) (hnd : w.Nodup) (hlen : 2 ≤ w.length)
    (hinf : w <:+: Digraph.pathInterior r) :
    ∑ e ∈ arcFinset w, sol.x e = (w.length : ℝ) - 1 := by
  have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
  have hx1 : ∀ e ∈ arcFinset w, sol.x e = 1 := fun e he ↦ ((I.mem_activeRoutes_iff sol).mp hr).2 e
    (arcFinset_infix_subset (hinf.trans ⟨[I.source], [I.sink],
      hr_route.eq_cons_pathInterior_concat.symm⟩) he)
  rw [Finset.sum_congr rfl hx1, Finset.sum_const, nsmul_eq_mul, mul_one,
    arcFinset_card_of_nodup hnd, Nat.cast_sub (by omega), Nat.cast_one]

private lemma sum_pathInteriorFinset_le_sub_two {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {w : List V} (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    ∑ k ∈ pathInteriorFinset w, sol.y k ≤ (w.length : ℝ) - 2 := by
  calc ∑ k ∈ pathInteriorFinset w, sol.y k
      ≤ ∑ _k ∈ pathInteriorFinset w, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        rcases hsol.y_eq_zero_or_one k with h | h <;> linarith
    _ = (w.length : ℝ) - 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, pathInteriorFinset_card hnd,
          Nat.cast_sub hlen, Nat.cast_ofNat]

private lemma sum_pathInteriorFinset_eq_sub_two_of_performs {I : StopInstance V}
    {sol : FirstStageVars V} (hflow : I.IsIntegerRouteFlow sol) {r w : List V}
    (hr : r ∈ I.activeRoutes sol) (hw : I.IsCustomerPath w) (hlen : 2 ≤ w.length)
    (hperf : I.PerformsPath r w) :
    ∑ k ∈ pathInteriorFinset w, sol.y k = (w.length : ℝ) - 2 := by
  have hwp := I.isCustomerPath_iff.mp hw
  have hy_all : ∀ k ∈ pathInteriorFinset w, sol.y k = 1 := fun k hk ↦ by
    have hk_w : k ∈ w := Digraph.pathInterior_subset w (mem_pathInteriorFinset_iff.mp hk)
    have hk_cust : k ∈ I.customers := I.mem_customers_iff.mpr
      ⟨fun h ↦ hwp.2.1 (h ▸ hk_w), fun h ↦ hwp.2.2 (h ▸ hk_w)⟩
    exact (hflow.y_eq_one_iff hk_cust).mpr ⟨r, hr, I.mem_customerFinset_iff.mpr
      ⟨(I.performsPath_iff.mp hperf).2.2.subset hk_w,
        (I.mem_customers_iff.mp hk_cust).1, (I.mem_customers_iff.mp hk_cust).2⟩⟩
  rw [Finset.sum_congr rfl hy_all, Finset.sum_const, nsmul_eq_mul, mul_one,
    pathInteriorFinset_card hwp.1.nodup, Nat.cast_sub hlen, Nat.cast_ofNat]

/-- **Validity of `\eqref{routeIneq}`**: under both triangle inequalities, if `r` is an infeasible
non-empty route, then every feasible first-stage solution satisfies `I.SatisfiesRouteFeasCut r sol`.
-/
theorem StopInstance.satisfiesRouteFeasCut_valid {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsFeasibleFirstStage sol) {r : List V} (hr : I.IsNonEmptyRoute r)
    (hinfeas : ¬ I.IsFeasibleRoute r) : I.SatisfiesRouteFeasCut r sol := by
  rw [I.satisfiesRouteFeasCut_iff, I.routeCustomerArcFinset_eq_arcFinset_pathInterior hr]
  set w := Digraph.pathInterior r
  have hw_cp := isCustomerPath_pathInterior_of_isNonEmptyRoute hr
  by_cases hex : w.length ≤ 1 ∨ ∃ e ∈ arcFinset w, sol.x e = 0
  · exact I.sum_arcFinset_le_sum_pathInterior_of_exists_zero hsol.isIntegerRouteFlow hw_cp hex
  · obtain ⟨_, r', hr', _, hinf⟩ := active_infix_of_not_zero hsol.isIntegerRouteFlow hw_cp hex
    have hw_feas := routeOfCustomerPath_feasible_of_infix hμ hσ hsol hr' hw_cp hinf
    rw [I.routeOfCustomerPath_pathInterior (I.isNonEmptyRoute_iff.mp hr).1] at hw_feas
    exact absurd hw_feas hinfeas

/-- Every active route `r ∈ I.activeRoutes sol` visiting at least two customers strictly violates
`\eqref{routeIneq}`. -/
theorem StopInstance.not_satisfiesRouteFeasCut_of_mem_activeRoutes {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {r : List V}
    (hr : r ∈ I.activeRoutes sol) (hcard : 2 ≤ (I.customerFinset r).card) :
    ¬ I.SatisfiesRouteFeasCut r sol := by
  have hr_ne := ((I.mem_activeRoutes_iff sol).mp hr).1
  have hr_route := (I.isNonEmptyRoute_iff.mp hr_ne).1
  rw [I.satisfiesRouteFeasCut_iff, I.routeCustomerArcFinset_eq_arcFinset_pathInterior hr_ne]
  have hnd := pathInterior_nodup_of_isRoute hr_route
  have hlen : 2 ≤ (Digraph.pathInterior r).length := by
    rw [← card_customerFinset_eq_length hr_route]; exact hcard
  linarith [sum_arcFinset_eq_sub_one_of_infix hr hnd hlen (List.infix_refl _),
    sum_pathInteriorFinset_le_sub_two hsol hnd hlen]

omit [Fintype V] in
/-- For a single-customer route (`(I.customerFinset r).card = 1`), `\eqref{routeIneq}` degenerates
to `0 ≤ 0` and holds for every `sol`. -/
theorem StopInstance.satisfiesRouteFeasCut_of_card_eq_one {I : StopInstance V} {r : List V}
    (hr : I.IsNonEmptyRoute r) (hcard : (I.customerFinset r).card = 1) (sol : FirstStageVars V) :
    I.SatisfiesRouteFeasCut r sol := by
  rw [I.satisfiesRouteFeasCut_iff, I.routeCustomerArcFinset_eq_arcFinset_pathInterior hr]
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp (show (Digraph.pathInterior r).length = 1 by
    rw [← card_customerFinset_eq_length (I.isNonEmptyRoute_iff.mp hr).1, hcard])
  simp [hk]

end RouteFeasProofs
end RouteFeasibilityCut

/-! ### Section 4: Subpath Feasibility Cuts `\eqref{subpathIneq1}` & `\eqref{subpathIneq2}` -/

section SubpathFeasibilityCuts

/-- Left feasible extension set $L(w)$ for a customer path `w`. -/
noncomputable def StopInstance.leftFeasibleExt {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) : Finset V :=
  @Finset.filter V (fun j ↦ j = I.source ∨
    (j ∈ I.customers ∧ j ∉ w ∧ I.IsFeasibleRoute (I.routeOfCustomerPath (j :: w))))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma StopInstance.leftFeasibleExt_def {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) :
    I.leftFeasibleExt w = @Finset.filter V (fun j ↦ j = I.source ∨
      (j ∈ I.customers ∧ j ∉ w ∧ I.IsFeasibleRoute (I.routeOfCustomerPath (j :: w))))
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

@[simp, grind =] theorem StopInstance.mem_leftFeasibleExt_iff {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (w : List V) {j : V} :
    j ∈ I.leftFeasibleExt w ↔ j = I.source ∨
      (j ≠ I.source ∧ j ≠ I.sink ∧ j ∉ w ∧
        I.IsRoute (I.routeOfCustomerPath (j :: w)) ∧
        I.α ≤ I.routeReliability (I.routeOfCustomerPath (j :: w))) := by
  rw [leftFeasibleExt_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
  simp only [Finset.mem_univ, true_and, I.mem_customers_iff, I.isFeasibleRoute_iff, and_assoc]

/-- The depot source always belongs to `I.leftFeasibleExt w`. -/
theorem StopInstance.source_mem_leftFeasibleExt {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) : I.source ∈ I.leftFeasibleExt w :=
  (I.mem_leftFeasibleExt_iff w).mpr (.inl rfl)

/-- Right feasible extension set $R(w)$ for a customer path `w`. -/
noncomputable def StopInstance.rightFeasibleExt {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) : Finset V :=
  @Finset.filter V (fun j ↦ j = I.sink ∨
    (j ∈ I.customers ∧ j ∉ w ∧ I.IsFeasibleRoute (I.routeOfCustomerPath (w ++ [j]))))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma StopInstance.rightFeasibleExt_def {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) :
    I.rightFeasibleExt w = @Finset.filter V (fun j ↦ j = I.sink ∨
      (j ∈ I.customers ∧ j ∉ w ∧ I.IsFeasibleRoute (I.routeOfCustomerPath (w ++ [j]))))
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

@[simp, grind =] theorem StopInstance.mem_rightFeasibleExt_iff {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (w : List V) {j : V} :
    j ∈ I.rightFeasibleExt w ↔ j = I.sink ∨
      (j ≠ I.source ∧ j ≠ I.sink ∧ j ∉ w ∧
        I.IsRoute (I.routeOfCustomerPath (w ++ [j])) ∧
        I.α ≤ I.routeReliability (I.routeOfCustomerPath (w ++ [j]))) := by
  rw [rightFeasibleExt_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
  simp only [Finset.mem_univ, true_and, I.mem_customers_iff, I.isFeasibleRoute_iff, and_assoc]

/-- The depot sink always belongs to `I.rightFeasibleExt w`. -/
theorem StopInstance.sink_mem_rightFeasibleExt {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) : I.sink ∈ I.rightFeasibleExt w :=
  (I.mem_rightFeasibleExt_iff w).mpr (.inl rfl)

/-- Left subpath feasibility cut `\eqref{subpathIneq1}` for a nonempty customer path `w`. -/
def StopInstance.SatisfiesLeftSubpathFeasCut {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) (hw : w ≠ []) (sol : FirstStageVars V) : Prop :=
  ∑ e ∈ arcFinset w, sol.x e ≤
    ∑ k ∈ pathInteriorFinset w, sol.y k + ∑ j ∈ I.leftFeasibleExt w, sol.x (j, w.head hw)

lemma StopInstance.satisfiesLeftSubpathFeasCut_def {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) (hw : w ≠ []) (sol : FirstStageVars V) :
    I.SatisfiesLeftSubpathFeasCut w hw sol =
      (∑ e ∈ arcFinset w, sol.x e ≤
        ∑ k ∈ pathInteriorFinset w, sol.y k + ∑ j ∈ I.leftFeasibleExt w, sol.x (j, w.head hw)) :=
  by rfl

@[simp, grind =] theorem StopInstance.satisfiesLeftSubpathFeasCut_iff {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (w : List V) (hw : w ≠ []) (sol : FirstStageVars V) :
    I.SatisfiesLeftSubpathFeasCut w hw sol ↔
      ∑ e ∈ arcFinset w, sol.x e ≤
        ∑ k ∈ pathInteriorFinset w, sol.y k + ∑ j ∈ I.leftFeasibleExt w, sol.x (j, w.head hw) :=
  by rfl

/-- Right subpath feasibility cut `\eqref{subpathIneq2}` for a nonempty customer path `w`. -/
def StopInstance.SatisfiesRightSubpathFeasCut {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) (hw : w ≠ []) (sol : FirstStageVars V) : Prop :=
  ∑ e ∈ arcFinset w, sol.x e ≤
    ∑ k ∈ pathInteriorFinset w, sol.y k + ∑ j ∈ I.rightFeasibleExt w, sol.x (w.getLast hw, j)

lemma StopInstance.satisfiesRightSubpathFeasCut_def {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) (hw : w ≠ []) (sol : FirstStageVars V) :
    I.SatisfiesRightSubpathFeasCut w hw sol =
      (∑ e ∈ arcFinset w, sol.x e ≤
        ∑ k ∈ pathInteriorFinset w, sol.y k +
          ∑ j ∈ I.rightFeasibleExt w, sol.x (w.getLast hw, j)) := by rfl

@[simp, grind =] theorem StopInstance.satisfiesRightSubpathFeasCut_iff {V : Type*} [Fintype V]
    [DecidableEq V] (I : StopInstance V) (w : List V) (hw : w ≠ []) (sol : FirstStageVars V) :
    I.SatisfiesRightSubpathFeasCut w hw sol ↔
      ∑ e ∈ arcFinset w, sol.x e ≤
        ∑ k ∈ pathInteriorFinset w, sol.y k +
          ∑ j ∈ I.rightFeasibleExt w, sol.x (w.getLast hw, j) := by rfl

private lemma pair_mem_arcFinset_of_infix {V : Type*} [DecidableEq V] {a b : V} {r : List V}
    (h : [a, b] <:+: r) : (a, b) ∈ arcFinset r :=
  arcFinset_infix_subset h (by simp)

section SubpathFeasProofs
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Validity of `\eqref{subpathIneq1}`**: under both triangle inequalities, every feasible
first-stage solution satisfies the left subpath feasibility cut on any customer path `w`. -/
theorem StopInstance.satisfiesLeftSubpathFeasCut_valid {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsFeasibleFirstStage sol) {w : List V} (hw : I.IsCustomerPath w) :
    I.SatisfiesLeftSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol := by
  have hwp := I.isCustomerPath_iff.mp hw; have hw_ne := hwp.1.ne_nil
  rw [I.satisfiesLeftSubpathFeasCut_iff]
  have hflow := hsol.isIntegerRouteFlow
  by_cases hex : w.length ≤ 1 ∨ ∃ e ∈ arcFinset w, sol.x e = 0
  · linarith [I.sum_arcFinset_le_sum_pathInterior_of_exists_zero hflow hw hex,
      Finset.sum_nonneg (fun j (_ : j ∈ I.leftFeasibleExt w) ↦ hflow.x_nonneg (j, w.head hw_ne))]
  · obtain ⟨hlen, r, hr, hperf, A, B, hAB⟩ := active_infix_of_not_zero hflow hw hex
    have hr_ne := ((I.mem_activeRoutes_iff sol).mp hr).1
    have hr_route := (I.isNonEmptyRoute_iff.mp hr_ne).1
    have hex_left : ∃ j ∈ I.leftFeasibleExt w, sol.x (j, w.head hw_ne) = 1 := by
      by_cases hA : A = []
      · refine ⟨I.source, I.source_mem_leftFeasibleExt w, ((I.mem_activeRoutes_iff sol).mp hr).2 _
          (pair_mem_arcFinset_of_infix ⟨[], w.tail ++ B ++ [I.sink], ?_⟩)⟩
        rw [hr_route.eq_cons_pathInterior_concat, ← hAB, hA]
        conv_rhs => rw [← List.cons_head_tail hw_ne]
        simp only [List.nil_append, List.cons_append, List.append_assoc]
      · set j := A.getLast hA
        have hAdrop : A = A.dropLast ++ [j] := (List.dropLast_append_getLast hA).symm
        have hjw_inf : j :: w <:+: Digraph.pathInterior r := ⟨A.dropLast, B, by
          rw [← hAB]; conv_rhs => rw [hAdrop]
          simp only [List.nil_append, List.cons_append, List.append_assoc]⟩
        have hjw_cp := (isCustomerPath_pathInterior_of_isNonEmptyRoute hr_ne).of_infix
          (List.cons_ne_nil j w) hjw_inf
        have hj_cp := (I.isCustomerPath_iff.mp hjw_cp).2
        have hj_mem : j ∈ I.leftFeasibleExt w := (I.mem_leftFeasibleExt_iff w).mpr
          (.inr ⟨fun h ↦ hj_cp.1 (h ▸ List.mem_cons_self ..),
            fun h ↦ hj_cp.2 (h ▸ List.mem_cons_self ..),
            (List.nodup_cons.mp (I.isCustomerPath_iff.mp hjw_cp).1.nodup).1,
            (I.isFeasibleRoute_iff).mp
              (routeOfCustomerPath_feasible_of_infix hμ hσ hsol hr hjw_cp hjw_inf)⟩)
        refine ⟨j, hj_mem, ((I.mem_activeRoutes_iff sol).mp hr).2 _
          (pair_mem_arcFinset_of_infix ⟨[I.source] ++ A.dropLast, w.tail ++ B ++ [I.sink], ?_⟩)⟩
        rw [hr_route.eq_cons_pathInterior_concat, ← hAB]
        conv_rhs => rw [hAdrop, ← List.cons_head_tail hw_ne]
        simp only [List.nil_append, List.cons_append, List.append_assoc]
    obtain ⟨j₀, hj₀_mem, hj₀_x⟩ := hex_left
    have hsum_left : 1 ≤ ∑ j ∈ I.leftFeasibleExt w, sol.x (j, w.head hw_ne) :=
      hj₀_x ▸ Finset.single_le_sum (fun j _ ↦ hflow.x_nonneg (j, w.head hw_ne)) hj₀_mem
    linarith [sum_arcFinset_eq_sub_one_of_infix hr hwp.1.nodup hlen ⟨A, B, hAB⟩,
      sum_pathInteriorFinset_eq_sub_two_of_performs hflow hr hw hlen hperf]

/-- **Validity of `\eqref{subpathIneq2}`**: under both triangle inequalities, every feasible
first-stage solution satisfies the right subpath feasibility cut on any customer path `w`. -/
theorem StopInstance.satisfiesRightSubpathFeasCut_valid {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsFeasibleFirstStage sol) {w : List V} (hw : I.IsCustomerPath w) :
    I.SatisfiesRightSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol := by
  have hwp := I.isCustomerPath_iff.mp hw; have hw_ne := hwp.1.ne_nil
  rw [I.satisfiesRightSubpathFeasCut_iff]
  have hflow := hsol.isIntegerRouteFlow
  by_cases hex : w.length ≤ 1 ∨ ∃ e ∈ arcFinset w, sol.x e = 0
  · linarith [I.sum_arcFinset_le_sum_pathInterior_of_exists_zero hflow hw hex,
      Finset.sum_nonneg (fun j (_ : j ∈ I.rightFeasibleExt w) ↦
        hflow.x_nonneg (w.getLast hw_ne, j))]
  · obtain ⟨hlen, r, hr, hperf, A, B, hAB⟩ := active_infix_of_not_zero hflow hw hex
    have hr_ne := ((I.mem_activeRoutes_iff sol).mp hr).1
    have hr_route := (I.isNonEmptyRoute_iff.mp hr_ne).1
    have hex_right : ∃ j ∈ I.rightFeasibleExt w, sol.x (w.getLast hw_ne, j) = 1 := by
      cases B with
      | nil =>
        refine ⟨I.sink, I.sink_mem_rightFeasibleExt w, ((I.mem_activeRoutes_iff sol).mp hr).2 _
          (pair_mem_arcFinset_of_infix ⟨[I.source] ++ A ++ w.dropLast, [], ?_⟩)⟩
        rw [hr_route.eq_cons_pathInterior_concat, ← hAB]
        conv_rhs => rw [← List.dropLast_append_getLast hw_ne]
        simp only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc]
      | cons j B' =>
        have hwj_inf : w ++ [j] <:+: Digraph.pathInterior r := ⟨A, B', by
          rw [← hAB]; simp only [List.nil_append, List.cons_append, List.append_assoc]⟩
        have hwj_cp := (isCustomerPath_pathInterior_of_isNonEmptyRoute hr_ne).of_infix
          (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil j [])) hwj_inf
        have hj_not_w : j ∉ w := fun hjw ↦ (List.nodup_append.mp
          (I.isCustomerPath_iff.mp hwj_cp).1.nodup).2.2 j hjw j (List.mem_singleton_self j) rfl
        have hj_cp := (I.isCustomerPath_iff.mp hwj_cp).2
        have hj_mem : j ∈ I.rightFeasibleExt w := (I.mem_rightFeasibleExt_iff w).mpr
          (.inr ⟨fun h ↦ hj_cp.1 (h ▸ List.mem_append_right w (List.mem_singleton_self j)),
            fun h ↦ hj_cp.2 (h ▸ List.mem_append_right w (List.mem_singleton_self j)), hj_not_w,
            (I.isFeasibleRoute_iff).mp
              (routeOfCustomerPath_feasible_of_infix hμ hσ hsol hr hwj_cp hwj_inf)⟩)
        refine ⟨j, hj_mem, ((I.mem_activeRoutes_iff sol).mp hr).2 _
          (pair_mem_arcFinset_of_infix ⟨[I.source] ++ A ++ w.dropLast, B' ++ [I.sink], ?_⟩)⟩
        rw [hr_route.eq_cons_pathInterior_concat, ← hAB]
        conv_rhs => rw [← List.dropLast_append_getLast hw_ne]
        simp only [List.nil_append, List.cons_append, List.append_assoc]
    obtain ⟨j₀, hj₀_mem, hj₀_x⟩ := hex_right
    have hsum_right : 1 ≤ ∑ j ∈ I.rightFeasibleExt w, sol.x (w.getLast hw_ne, j) :=
      hj₀_x ▸ Finset.single_le_sum (fun j _ ↦ hflow.x_nonneg (w.getLast hw_ne, j)) hj₀_mem
    linarith [sum_arcFinset_eq_sub_one_of_infix hr hwp.1.nodup hlen ⟨A, B, hAB⟩,
      sum_pathInteriorFinset_eq_sub_two_of_performs hflow hr hw hlen hperf]

private lemma zero_in_arc_of_other_eq_one {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {j a : V} (ha : a ∈ I.customers) (hja : j ≠ a)
    (hx_ja : sol.x (j, a) = 1) {i : V} (hij : i ≠ j) : sol.x (i, a) = 0 := by
  by_cases hia : i = a
  · exact hia ▸ (((I.satisfiesDepotBoundary_iff sol).mp
      ((I.isIntegerRouteFlow_iff sol).mp hsol).2.2.2.1).1 i).2.2
  · have hconn := ((I.satisfiesConnectivity_iff sol).mp
      ((I.isIntegerRouteFlow_iff sol).mp hsol).2.1 a ha).1
    have hmem_ja : (j, a) ∈ (fullArcFinset V).filter (·.2 = a) :=
      Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hja, rfl⟩
    have hmem_ia : (i, a) ∈ ((fullArcFinset V).filter (·.2 = a)).erase (j, a) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hij (Prod.mk.inj h).1,
        Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hia, rfl⟩⟩
    have hy_le : sol.y a ≤ 1 := by rcases hsol.y_eq_zero_or_one a with h | h <;> linarith
    rw [← Finset.add_sum_erase _ _ hmem_ja, hx_ja] at hconn
    linarith [Finset.single_le_sum (fun e _ ↦ hsol.x_nonneg e) hmem_ia, hsol.x_nonneg (i, a)]

private lemma zero_out_arc_of_other_eq_one {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {a j : V} (ha : a ∈ I.customers) (haj : a ≠ j)
    (hx_aj : sol.x (a, j) = 1) {i : V} (hij : i ≠ j) : sol.x (a, i) = 0 := by
  by_cases hai : a = i
  · exact hai ▸ (((I.satisfiesDepotBoundary_iff sol).mp
      ((I.isIntegerRouteFlow_iff sol).mp hsol).2.2.2.1).1 a).2.2
  · have hconn := ((I.satisfiesConnectivity_iff sol).mp
      ((I.isIntegerRouteFlow_iff sol).mp hsol).2.1 a ha).2
    have hmem_aj : (a, j) ∈ (fullArcFinset V).filter (·.1 = a) :=
      Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr haj, rfl⟩
    have hmem_ai : (a, i) ∈ ((fullArcFinset V).filter (·.1 = a)).erase (a, j) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hij (Prod.mk.inj h).2,
        Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hai, rfl⟩⟩
    have hy_le : sol.y a ≤ 1 := by rcases hsol.y_eq_zero_or_one a with h | h <;> linarith
    rw [← Finset.add_sum_erase _ _ hmem_aj, hx_aj] at hconn
    linarith [Finset.single_le_sum (fun e _ ↦ hsol.x_nonneg e) hmem_ai, hsol.x_nonneg (a, i)]

/-- **Separation of `\eqref{subpathIneq1}`**: if `w <:+: Digraph.pathInterior r` has `2 ≤ w.length`
on `r ∈ I.activeRoutes sol` and the predecessor `j` of `w.head` satisfies `j ∉ I.leftFeasibleExt w`,
then `sol` violates `\eqref{subpathIneq1}` on `w`. -/
theorem StopInstance.not_satisfiesLeftSubpathFeasCut_of_pred_notMem {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {r w : List V}
    (hr : r ∈ I.activeRoutes sol) (hw : I.IsCustomerPath w) (hinf : w <:+: Digraph.pathInterior r)
    (hlen : 2 ≤ w.length) {j : V}
    (hj_arc : (j, w.head (I.isCustomerPath_iff.mp hw).1.ne_nil) ∈ arcFinset r)
    (hj_not : j ∉ I.leftFeasibleExt w) :
    ¬ I.SatisfiesLeftSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol := by
  have hwp := I.isCustomerPath_iff.mp hw; have hw_ne := hwp.1.ne_nil
  rw [I.satisfiesLeftSubpathFeasCut_iff]
  have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
  have ha_cust : w.head hw_ne ∈ I.customers := I.mem_customers_iff.mpr
    ⟨fun h ↦ hwp.2.1 (h ▸ List.head_mem hw_ne), fun h ↦ hwp.2.2 (h ▸ List.head_mem hw_ne)⟩
  have hja_ne : j ≠ w.head hw_ne :=
    mem_fullArcFinset_iff.mp (arcFinset_subset_fullArcFinset hr_route.nodup hj_arc)
  have hsum_ext : ∑ i ∈ I.leftFeasibleExt w, sol.x (i, w.head hw_ne) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ zero_in_arc_of_other_eq_one hsol ha_cust hja_ne
      (((I.mem_activeRoutes_iff sol).mp hr).2 _ hj_arc) fun (h : i = j) ↦ hj_not (h ▸ hi)
  linarith [sum_arcFinset_eq_sub_one_of_infix hr hwp.1.nodup hlen hinf,
    sum_pathInteriorFinset_le_sub_two hsol hwp.1.nodup hlen]

/-- **Separation of `\eqref{subpathIneq2}`**: if `w <:+: Digraph.pathInterior r` has `2 ≤ w.length`
on `r ∈ I.activeRoutes sol` and the successor `j` of `w.getLast` satisfies
`j ∉ I.rightFeasibleExt w`, then `sol` violates `\eqref{subpathIneq2}` on `w`. -/
theorem StopInstance.not_satisfiesRightSubpathFeasCut_of_succ_notMem {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {r w : List V}
    (hr : r ∈ I.activeRoutes sol) (hw : I.IsCustomerPath w) (hinf : w <:+: Digraph.pathInterior r)
    (hlen : 2 ≤ w.length) {j : V}
    (hj_arc : (w.getLast (I.isCustomerPath_iff.mp hw).1.ne_nil, j) ∈ arcFinset r)
    (hj_not : j ∉ I.rightFeasibleExt w) :
    ¬ I.SatisfiesRightSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol := by
  have hwp := I.isCustomerPath_iff.mp hw; have hw_ne := hwp.1.ne_nil
  rw [I.satisfiesRightSubpathFeasCut_iff]
  have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
  have ha_cust : w.getLast hw_ne ∈ I.customers := I.mem_customers_iff.mpr
    ⟨fun h ↦ hwp.2.1 (h ▸ List.getLast_mem hw_ne), fun h ↦ hwp.2.2 (h ▸ List.getLast_mem hw_ne)⟩
  have haj_ne : w.getLast hw_ne ≠ j :=
    mem_fullArcFinset_iff.mp (arcFinset_subset_fullArcFinset hr_route.nodup hj_arc)
  have hsum_ext : ∑ i ∈ I.rightFeasibleExt w, sol.x (w.getLast hw_ne, i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ zero_out_arc_of_other_eq_one hsol ha_cust haj_ne
      (((I.mem_activeRoutes_iff sol).mp hr).2 _ hj_arc) fun (h : i = j) ↦ hj_not (h ▸ hi)
  linarith [sum_arcFinset_eq_sub_one_of_infix hr hwp.1.nodup hlen hinf,
    sum_pathInteriorFinset_le_sub_two hsol hwp.1.nodup hlen]

end SubpathFeasProofs
end SubpathFeasibilityCuts

/-! ### Section 5: Subtour Elimination Constraints `\eqref{eq:2secs}` & Elementary Cycles -/

section SubtourElimination
variable {V : Type*}

private lemma exists_succ_in_cycle {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {u : V} (hu : u ∈ C) : ∃ v ∈ C, D.Adj u v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  by_cases hlt : i + 1 < C.length
  · exact ⟨C[i + 1], List.getElem_mem hlt, List.isChain_iff_getElem.mp hC.isChain i hlt⟩
  · have hlast : C[i] = C.getLast hC.ne_nil := by rw [List.getLast_eq_getElem]; congr 1; omega
    exact ⟨C.head hC.ne_nil, List.head_mem hC.ne_nil, hlast ▸ hC.adj_getLast_head⟩

private lemma exists_pred_in_cycle {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {v : V} (hv : v ∈ C) : ∃ u ∈ C, D.Adj u v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  cases i with
  | zero => exact ⟨C.getLast hC.ne_nil, List.getLast_mem hC.ne_nil,
      (List.head_eq_getElem_zero hC.ne_nil).symm ▸ hC.adj_getLast_head⟩
  | succ j => exact ⟨C[j], List.getElem_mem (by omega), List.isChain_iff_getElem.mp hC.isChain j hi⟩

section SubtourProofs
variable [Fintype V] [DecidableEq V]

/-- Explicit violation of `\eqref{eq:2secs}` on `U = C.toFinset` at any vertex `k ∈ U` for a
directed cycle `C` of customer vertices in `activeDigraph sol` (assuming `0 ≤ sol.x (v, v)`). -/
theorem StopInstance.not_subtourElim_at_isDirectedCycle {I : StopInstance V}
    {sol : FirstStageVars V} (hconn : I.SatisfiesConnectivity sol)
    (hint : I.SatisfiesIntDomains sol) {C : List V} (hdiag : ∀ v ∈ C, 0 ≤ sol.x (v, v))
    (hC : (activeDigraph sol).IsDirectedCycle C) (hC_cust : ∀ v ∈ C, v ∈ I.customers) :
    ∀ k ∈ C.toFinset,
      ∑ i ∈ C.toFinset, sol.y i - sol.y k <
        ∑ i ∈ C.toFinset, ∑ j ∈ C.toFinset, sol.x (i, j) := by
  intro k hk
  have hdom := (I.satisfiesIntDomains_iff sol).mp hint
  have hcon := (I.satisfiesConnectivity_iff sol).mp hconn
  have hsucc : ∀ u ∈ C.toFinset, ∃ v ∈ C.toFinset, u ≠ v ∧ sol.x (u, v) = 1 := fun u hu ↦ by
    obtain ⟨v, hvC, hadj⟩ := exists_succ_in_cycle hC (List.mem_toFinset.mp hu)
    obtain ⟨hne, hpos⟩ := (activeDigraph_adj sol u v).mp hadj
    have hne_ss : (u, v) ≠ (I.source, I.sink) := fun h ↦
      (I.mem_customers_iff.mp (hC_cust u (List.mem_toFinset.mp hu))).1 (Prod.mk.inj h).1
    exact ⟨v, List.mem_toFinset.mpr hvC, hne,
      (hdom.2.1 (u, v) (mem_fullArcFinset_iff.mpr hne) hne_ss).resolve_left hpos.ne'⟩
  have hrow_ge : ∀ i ∈ C.toFinset, (1 : ℝ) ≤ ∑ j ∈ C.toFinset, sol.x (i, j) := fun i hi ↦ by
    obtain ⟨v, hv, _, hxiv⟩ := hsucc i hi
    refine hxiv ▸ Finset.single_le_sum (f := fun j ↦ sol.x (i, j)) (fun j _ ↦ ?_) hv
    by_cases hij : i = j
    · exact hij ▸ hdiag i (List.mem_toFinset.mp hi)
    · have hne_ss : (i, j) ≠ (I.source, I.sink) := fun h ↦
        (I.mem_customers_iff.mp (hC_cust i (List.mem_toFinset.mp hi))).1 (Prod.mk.inj h).1
      rcases hdom.2.1 (i, j) (mem_fullArcFinset_iff.mpr hij) hne_ss with h | h <;> linarith
  have hsum_x_ge : (C.toFinset.card : ℝ) ≤ ∑ i ∈ C.toFinset, ∑ j ∈ C.toFinset, sol.x (i, j) :=
    calc (C.toFinset.card : ℝ) = ∑ _i ∈ C.toFinset, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ C.toFinset, ∑ j ∈ C.toFinset, sol.x (i, j) := Finset.sum_le_sum hrow_ge
  have hsum_y_le : ∑ i ∈ C.toFinset, sol.y i ≤ (C.toFinset.card : ℝ) :=
    calc ∑ i ∈ C.toFinset, sol.y i ≤ ∑ _i ∈ C.toFinset, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦
          by rcases hdom.1 i (hC_cust i (List.mem_toFinset.mp hi)) with h | h <;> linarith
      _ = (C.toFinset.card : ℝ) := by simp
  have hy_k_ge : (1 : ℝ) ≤ sol.y k := by
    obtain ⟨v, _, hkv, hxkv⟩ := hsucc k hk
    have hk_cust := hC_cust k (List.mem_toFinset.mp hk)
    rw [← (hcon k hk_cust).2, ← hxkv]
    refine Finset.single_le_sum (fun e he ↦ ?_)
      (Finset.mem_filter.mpr ⟨mem_fullArcFinset_iff.mpr hkv, rfl⟩)
    obtain ⟨he_full, he1⟩ := Finset.mem_filter.mp he
    have hne_ss : e ≠ (I.source, I.sink) := fun h ↦
      (I.mem_customers_iff.mp hk_cust).1 (he1 ▸ (Prod.mk.inj h).1)
    rcases hdom.2.1 e he_full hne_ss with h | h <;> linarith
  linarith

/-- Any directed cycle `C` of customer vertices in `activeDigraph sol` violates
`I.SatisfiesSubtourElim sol`. -/
theorem StopInstance.not_satisfiesSubtourElim_of_isDirectedCycle {I : StopInstance V}
    {sol : FirstStageVars V} (hconn : I.SatisfiesConnectivity sol)
    (hint : I.SatisfiesIntDomains sol) {C : List V} (hdiag : ∀ v ∈ C, 0 ≤ sol.x (v, v))
    (hC : (activeDigraph sol).IsDirectedCycle C) (hC_cust : ∀ v ∈ C, v ∈ I.customers) :
    ¬ I.SatisfiesSubtourElim sol := fun hsec ↦ by
  have hk : C.head hC.ne_nil ∈ C.toFinset := List.mem_toFinset.mpr (List.head_mem hC.ne_nil)
  have hle := (I.satisfiesSubtourElim_iff sol).mp hsec C.toFinset
    (fun v hv ↦ hC_cust v (List.mem_toFinset.mp hv)) _ hk
  linarith [I.not_subtourElim_at_isDirectedCycle hconn hint hdiag hC hC_cust _ hk]

/-- An integer route flow admits no directed cycle of customer vertices in `activeDigraph sol`. -/
theorem StopInstance.IsIntegerRouteFlow.no_customer_isDirectedCycle {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {C : List V}
    (hC : (activeDigraph sol).IsDirectedCycle C) (hC_cust : ∀ v ∈ C, v ∈ I.customers) :
    False := by
  obtain ⟨_, hconn, hint, hbnd, hsec⟩ := (I.isIntegerRouteFlow_iff sol).mp hsol
  exact I.not_satisfiesSubtourElim_of_isDirectedCycle hconn hint
    (fun v _ ↦ (((I.satisfiesDepotBoundary_iff sol).mp hbnd).1 v).2.2.ge) hC hC_cust hsec

/-- An integer route flow admits no directed cycle at all in `activeDigraph sol`. -/
theorem StopInstance.IsIntegerRouteFlow.no_isDirectedCycle {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {C : List V}
    (hC : (activeDigraph sol).IsDirectedCycle C) : False := by
  have hbnd := (I.satisfiesDepotBoundary_iff sol).mp
    ((I.isIntegerRouteFlow_iff sol).mp hsol).2.2.2.1
  refine hsol.no_customer_isDirectedCycle hC fun v hv ↦ ?_
  obtain ⟨u, _, hadj_in⟩ := exists_pred_in_cycle hC hv
  obtain ⟨w, _, hadj_out⟩ := exists_succ_in_cycle hC hv
  refine I.mem_customers_iff.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hadj_in
    linarith [((activeDigraph_adj sol u I.source).mp hadj_in).2, (hbnd.1 u).1]
  · rw [h] at hadj_out
    linarith [((activeDigraph_adj sol I.sink w).mp hadj_out).2, (hbnd.1 w).2.1]

end SubtourProofs
end SubtourElimination

/-! ### Section 6: Algorithm 2 Exactness, Convergence, and Euclidean Witnesses -/

section Algorithm2
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Algorithm 2 Callback Soundness**: if `sol` is a relaxed first-stage solution such that every
visited customer's single-customer route is feasible and no infeasible active multi-customer route
violates both `\eqref{setIneq}` and `\eqref{routeIneq}`, then `I.IsFeasibleFirstStage sol`. -/
theorem StopInstance.isFeasibleFirstStage_of_no_violated_feasCuts {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol)
    (hsingle : ∀ k ∈ I.customers, sol.y k = 1 → I.IsFeasibleRoute [I.source, k, I.sink])
    (hcuts : ∀ r ∈ I.activeRoutes sol, ¬ I.IsFeasibleRoute r → 2 ≤ (I.customerFinset r).card →
      I.SatisfiesSetFeasCut (I.customerFinset r) sol ∨ I.SatisfiesRouteFeasCut r sol) :
    I.IsFeasibleFirstStage sol := by
  rw [I.isFeasibleFirstStage_iff, I.satisfiesChanceConstraints_iff]
  refine ⟨hsol, fun r hr ↦ by_contra fun hinfeas ↦ ?_⟩
  have hflow := hsol.isIntegerRouteFlow
  have hr_ne := ((I.mem_activeRoutes_iff sol).mp hr).1
  have hr_route := (I.isNonEmptyRoute_iff.mp hr_ne).1
  by_cases hcard2 : 2 ≤ (I.customerFinset r).card
  · exact (hcuts r hr hinfeas hcard2).elim
      (I.not_satisfiesSetFeasCut_of_mem_activeRoutes hflow hr)
      (I.not_satisfiesRouteFeasCut_of_mem_activeRoutes hflow hr hcard2)
  · have hpos := List.length_pos_iff.mpr (I.isNonEmptyRoute_iff_pathInterior_ne_nil.mp hr_ne).2
    rw [card_customerFinset_eq_length hr_route] at hcard2
    obtain ⟨k, hk_eq⟩ := List.length_eq_one_iff.mp (by omega : (Digraph.pathInterior r).length = 1)
    have hr_eq : r = [I.source, k, I.sink] := by
      simpa [hk_eq, I.routeOfCustomerPath_def] using
        (I.routeOfCustomerPath_pathInterior hr_route).symm
    have hk_cf : k ∈ I.customerFinset r := by simp [I.customerFinset_isRoute hr_route, hk_eq]
    have hk_cust := I.customerFinset_subset_customers r hk_cf
    exact hinfeas (hr_eq ▸ hsingle k hk_cust ((hflow.y_eq_one_iff hk_cust).mpr ⟨r, hr, hk_cf⟩))

/-- Complete family of Algorithm 2 feasibility cuts. -/
def StopInstance.SatisfiesFeasibilityCuts (I : StopInstance V) (sol : FirstStageVars V) : Prop :=
  (∀ k ∈ I.customers, ¬ I.IsFeasibleRoute [I.source, k, I.sink] → sol.y k ≤ 0) ∧
    (∀ S ⊆ I.customers, 2 ≤ S.card →
      (∀ r, I.IsNonEmptyRoute r → S ⊆ I.customerFinset r → ¬ I.IsFeasibleRoute r) →
      I.SatisfiesSetFeasCut S sol) ∧
    (∀ r, I.IsNonEmptyRoute r → ¬ I.IsFeasibleRoute r → I.SatisfiesRouteFeasCut r sol) ∧
    (∀ (w : List V) (hw : I.IsCustomerPath w),
      I.SatisfiesLeftSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol ∧
      I.SatisfiesRightSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol)

lemma StopInstance.satisfiesFeasibilityCuts_def (I : StopInstance V) (sol : FirstStageVars V) :
    I.SatisfiesFeasibilityCuts sol =
      ((∀ k ∈ I.customers, ¬ I.IsFeasibleRoute [I.source, k, I.sink] → sol.y k ≤ 0) ∧
        (∀ S ⊆ I.customers, 2 ≤ S.card →
          (∀ r, I.IsNonEmptyRoute r → S ⊆ I.customerFinset r → ¬ I.IsFeasibleRoute r) →
          I.SatisfiesSetFeasCut S sol) ∧
        (∀ r, I.IsNonEmptyRoute r → ¬ I.IsFeasibleRoute r → I.SatisfiesRouteFeasCut r sol) ∧
        (∀ (w : List V) (hw : I.IsCustomerPath w),
          I.SatisfiesLeftSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol ∧
          I.SatisfiesRightSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol)) := by
  rfl

@[simp, grind =] theorem StopInstance.satisfiesFeasibilityCuts_iff (I : StopInstance V)
    (sol : FirstStageVars V) :
    I.SatisfiesFeasibilityCuts sol ↔
      (∀ k ∈ I.customers, ¬ I.IsFeasibleRoute [I.source, k, I.sink] → sol.y k ≤ 0) ∧
        (∀ S ⊆ I.customers, 2 ≤ S.card →
          (∀ r, I.IsNonEmptyRoute r → S ⊆ I.customerFinset r → ¬ I.IsFeasibleRoute r) →
          I.SatisfiesSetFeasCut S sol) ∧
        (∀ r, I.IsNonEmptyRoute r → ¬ I.IsFeasibleRoute r → I.SatisfiesRouteFeasCut r sol) ∧
        (∀ (w : List V) (hw : I.IsCustomerPath w),
          I.SatisfiesLeftSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol ∧
          I.SatisfiesRightSubpathFeasCut w (I.isCustomerPath_iff.mp hw).1.ne_nil sol) := by
  rfl

/-- Under both triangle inequalities, every feasible first-stage solution satisfies all Algorithm 2
feasibility cuts. -/
theorem StopInstance.IsFeasibleFirstStage.satisfiesFeasibilityCuts {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsFeasibleFirstStage sol) : I.SatisfiesFeasibilityCuts sol :=
  (I.satisfiesFeasibilityCuts_iff sol).mpr
    ⟨fun _ hk hinfeas ↦ I.y_le_zero_of_not_isFeasibleRoute_singleton hμ hσ hk hinfeas hsol,
      fun _ hS hcard hno ↦ I.satisfiesSetFeasCut_valid hS hcard hsol hno,
      fun _ hr hinfeas ↦ I.satisfiesRouteFeasCut_valid hμ hσ hsol hr hinfeas,
      fun _ hw ↦ ⟨I.satisfiesLeftSubpathFeasCut_valid hμ hσ hsol hw,
        I.satisfiesRightSubpathFeasCut_valid hμ hσ hsol hw⟩⟩

/-- Any relaxed first-stage solution satisfying `I.SatisfiesFeasibilityCuts sol` is feasible. -/
theorem StopInstance.isFeasibleFirstStage_of_satisfiesFeasibilityCuts {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol)
    (hcuts : I.SatisfiesFeasibilityCuts sol) : I.IsFeasibleFirstStage sol := by
  obtain ⟨hsingle, _, hroute, _⟩ := (I.satisfiesFeasibilityCuts_iff sol).mp hcuts
  exact I.isFeasibleFirstStage_of_no_violated_feasCuts hsol
    (fun k hk hyk ↦ by_contra fun h ↦ by linarith [hsingle k hk h])
    fun r hr _ _ ↦ .inr (hroute r ((I.mem_activeRoutes_iff sol).mp hr).1
      (by assumption))

/-- **Algorithm 2 Exactness (Customer-Based Optimality Cut Scheme)**: under both triangle
inequalities, maximizing `∑ k ∈ I.customers, lam k` over relaxed solutions satisfying Algorithm 2
feasibility cuts, `\eqref{single_customer_bound2}`, and reliable `\eqref{eq:optcuts3}` finds a
global optimum. -/
theorem StopInstance.twoILM_exactness_customerScheme {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol_star : FirstStageVars V}
    {lam_star : V → ℝ} (hsol_star : I.IsRelaxedFirstStage sol_star)
    (hcuts_star : I.SatisfiesFeasibilityCuts sol_star)
    (hbound_star : I.SatisfiesCustomerVarBound sol_star lam_star)
    (hopt_star : ∀ w, I.IsCustomerPath w →
      1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w) →
      I.SatisfiesCustomerOptCut w sol_star lam_star)
    (hmax : ∀ sol' lam', I.IsRelaxedFirstStage sol' → I.SatisfiesFeasibilityCuts sol' →
      I.SatisfiesCustomerVarBound sol' lam' →
      (∀ w, I.IsCustomerPath w → 1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w) →
        I.SatisfiesCustomerOptCut w sol' lam') →
      ∑ k ∈ I.customers, lam' k ≤ ∑ k ∈ I.customers, lam_star k) :
    I.IsFeasibleFirstStage sol_star ∧
      ∑ k ∈ I.customers, lam_star k = I.firstStageRecourse sol_star ∧
      ∀ sol, I.IsFeasibleFirstStage sol →
        I.firstStageRecourse sol ≤ I.firstStageRecourse sol_star := by
  have hfeas_star := I.isFeasibleFirstStage_of_satisfiesFeasibilityCuts hsol_star hcuts_star
  have hlam_eq : ∑ k ∈ I.customers, lam_star k = I.firstStageRecourse sol_star :=
    I.sum_lambda_eq_firstStageRecourse_of_max hμ hσ hsol_star.isIntegerRouteFlow
      (fun _ hr ↦ I.routeReliability_ge_half_of_relaxedFirstStage hsol_star hr)
      hbound_star hopt_star fun lam' hvb' hcut' ↦ hmax sol_star lam' hsol_star hcuts_star hvb' hcut'
  refine ⟨hfeas_star, hlam_eq, fun sol hsol ↦ ?_⟩
  rw [← hlam_eq, ← I.sum_canonicalCustomerVars_eq sol]
  exact hmax sol (I.canonicalCustomerVars sol) hsol.isRelaxedFirstStage
    (hsol.satisfiesFeasibilityCuts hμ hσ)
    (I.canonicalCustomerVars_satisfiesCustomerVarBound_of_relaxedFirstStage hμ hσ
      hsol.isRelaxedFirstStage)
    fun w hw ↦ I.canonicalCustomerVars_satisfiesCustomerOptCut_of_relaxedFirstStage hμ hσ
      hsol.isRelaxedFirstStage hw

/-- **Algorithm 2 Exactness with Held–Karp UBFs**: customer-based 2ILM exactness remains valid when
the master problem additionally enforces valid Held–Karp UBF inequalities `\eqref{eq:ubf}`. -/
theorem StopInstance.twoILM_exactness_customerScheme_with_ubf {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol_star : FirstStageVars V}
    {lam_star : V → ℝ} (hsol_star : I.IsRelaxedFirstStage sol_star)
    (hcuts_star : I.SatisfiesFeasibilityCuts sol_star)
    (hbound_star : I.SatisfiesCustomerVarBound sol_star lam_star)
    (hopt_star : ∀ w, I.IsCustomerPath w →
      1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w) →
      I.SatisfiesCustomerOptCut w sol_star lam_star)
    (hmax : ∀ sol' lam', I.IsRelaxedFirstStage sol' → I.SatisfiesFeasibilityCuts sol' →
      I.SatisfiesCustomerVarBound sol' lam' →
      (∀ w, I.IsCustomerPath w → 1 / 2 ≤ I.routeReliability (I.routeOfCustomerPath w) →
        I.SatisfiesCustomerOptCut w sol' lam') →
      (∀ (S : Finset V) (_hS : S ⊆ I.customers) (_hcard : 2 ≤ S.card)
        (cμ cσ : Sym2 (Option {k : V // k ∈ S}) → ℝ) (πμ πσ : Option {k : V // k ∈ S} → ℝ),
        (∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ I.source u.1) →
        (∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ u.1 I.sink) →
        (∀ u v : {k : V // k ∈ S}, u ≠ v → cμ s(some u, some v) ≤ I.μ u.1 v.1) →
        (∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq I.source u.1 : ℝ)) →
        (∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq u.1 I.sink : ℝ)) →
        (∀ u v : {k : V // k ∈ S}, u ≠ v → cσ s(some u, some v) ≤ (I.σSq u.1 v.1 : ℝ)) →
        I.SatisfiesUBF S (min (I.ubfProfitUB S (heldKarpOneTreeLB none cμ πμ)
          (heldKarpOneTreeLB none cσ πσ).toNNReal) (I.setRecourseUB S)) sol' lam') →
      ∑ k ∈ I.customers, lam' k ≤ ∑ k ∈ I.customers, lam_star k) :
    I.IsFeasibleFirstStage sol_star ∧
      ∑ k ∈ I.customers, lam_star k = I.firstStageRecourse sol_star ∧
      ∀ sol, I.IsFeasibleFirstStage sol →
        I.firstStageRecourse sol ≤ I.firstStageRecourse sol_star := by
  have hfeas_star := I.isFeasibleFirstStage_of_satisfiesFeasibilityCuts hsol_star hcuts_star
  have hcanon_ub : ∀ {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol),
      I.SatisfiesFeasibilityCuts sol →
      I.firstStageRecourse sol ≤ ∑ k ∈ I.customers, lam_star k := fun {sol} hsol hcuts ↦ by
    rw [← I.sum_canonicalCustomerVars_eq sol]
    exact hmax sol (I.canonicalCustomerVars sol) hsol hcuts
      (I.canonicalCustomerVars_satisfiesCustomerVarBound_of_relaxedFirstStage hμ hσ hsol)
      (fun w hw ↦
        I.canonicalCustomerVars_satisfiesCustomerOptCut_of_relaxedFirstStage hμ hσ hsol hw)
      fun S hS hcard cμ cσ πμ πσ hc1 hc2 hc3 hs1 hs2 hs3 ↦
        I.ubf_valid_heldKarp hsol.isIntegerRouteFlow hS hcard
          (fun _ hr ↦ I.routeReliability_ge_half_of_relaxedFirstStage hsol hr)
          hμ hσ cμ cσ πμ πσ hc1 hc2 hc3 hs1 hs2 hs3
  have hlam_eq : ∑ k ∈ I.customers, lam_star k = I.firstStageRecourse sol_star := by
    refine I.sum_lambda_eq_firstStageRecourse_of_optimal hsol_star.isIntegerRouteFlow hbound_star
      (fun r hr ↦ ?_) (hcanon_ub hsol_star hcuts_star)
    have hr_ne := ((I.mem_activeRoutes_iff sol_star).mp hr).1
    exact hopt_star (Digraph.pathInterior r) (isCustomerPath_pathInterior_of_isNonEmptyRoute hr_ne)
      (by rw [I.routeOfCustomerPath_pathInterior (I.isNonEmptyRoute_iff.mp hr_ne).1]
          exact I.routeReliability_ge_half_of_relaxedFirstStage hsol_star hr)
  refine ⟨hfeas_star, hlam_eq, fun sol hsol ↦ ?_⟩
  rw [← hlam_eq]; exact hcanon_ub hsol.isRelaxedFirstStage (hsol.satisfiesFeasibilityCuts hμ hσ)

/-- **Algorithm 2 Exactness (Route-Based Optimality Cut Scheme)**: under both triangle
inequalities and `P1UB`, maximizing `∑ k ∈ I.customers, ω k` over relaxed solutions satisfying
Algorithm 2 feasibility cuts, `\eqref{single_customer_bound1}`, and `\eqref{eq:optcuts2}` finds
a global optimum. -/
theorem StopInstance.twoILM_exactness_routeScheme {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {P1UB : ℝ}
    (hP1UB : ∀ r, I.IsFeasibleRoute r → I.routeRecourse r ≤ P1UB)
    {sol_star : FirstStageVars V} {ω_star : V → ℝ} (hsol_star : I.IsRelaxedFirstStage sol_star)
    (hcuts_star : I.SatisfiesFeasibilityCuts sol_star)
    (hbound_star : I.SatisfiesRouteVarBound P1UB sol_star ω_star)
    (hopt_star : ∀ r, I.IsFeasibleRoute r → I.SatisfiesRouteOptCut P1UB r sol_star ω_star)
    (hmax : ∀ sol' ω', I.IsRelaxedFirstStage sol' → I.SatisfiesFeasibilityCuts sol' →
      I.SatisfiesRouteVarBound P1UB sol' ω' →
      (∀ r, I.IsFeasibleRoute r → I.SatisfiesRouteOptCut P1UB r sol' ω') →
      ∑ k ∈ I.customers, ω' k ≤ ∑ k ∈ I.customers, ω_star k) :
    I.IsFeasibleFirstStage sol_star ∧
      ∑ k ∈ I.customers, ω_star k = I.firstStageRecourse sol_star ∧
      ∀ sol, I.IsFeasibleFirstStage sol →
        I.firstStageRecourse sol ≤ I.firstStageRecourse sol_star := by
  have hfeas_star := I.isFeasibleFirstStage_of_satisfiesFeasibilityCuts hsol_star hcuts_star
  have hcanon_opt : ∀ {sol : FirstStageVars V}, I.IsFeasibleFirstStage sol →
      ∀ r, I.IsFeasibleRoute r →
        I.SatisfiesRouteOptCut P1UB r sol (I.canonicalRouteVars sol) := by
    intro sol hsol r hr
    by_cases hne : I.IsNonEmptyRoute r
    · exact I.canonicalRouteVars_satisfiesRouteOptCut hsol.isIntegerRouteFlow
        (fun r' hr' ↦ hP1UB r' ((I.satisfiesChanceConstraints_iff sol).mp
          hsol.satisfiesChanceConstraints r' hr')) hne (hP1UB r hr)
    · rw [I.satisfiesRouteOptCut_iff]; intro k _ hfc; exfalso
      exact hne ((I.isNonEmptyRoute_iff_pathInterior_ne_nil).mpr
        ⟨(I.isFeasibleRoute_iff.mp hr).1, fun hnil ↦ by
          rw [firstCustomer?_def, hnil] at hfc; simp at hfc⟩)
  have hω_le_star : I.firstStageRecourse sol_star ≤ ∑ k ∈ I.customers, ω_star k := by
    rw [← I.sum_canonicalRouteVars_eq sol_star]
    exact hmax sol_star (I.canonicalRouteVars sol_star) hsol_star hcuts_star
      (I.canonicalRouteVars_satisfiesRouteVarBound hsol_star.isIntegerRouteFlow
        (fun r hr ↦ hP1UB r ((I.satisfiesChanceConstraints_iff sol_star).mp
          hfeas_star.satisfiesChanceConstraints r hr)))
      (hcanon_opt hfeas_star)
  have hω_eq : ∑ k ∈ I.customers, ω_star k = I.firstStageRecourse sol_star :=
    I.sum_omega_eq_firstStageRecourse_of_optimal hsol_star.isIntegerRouteFlow hbound_star
      (fun r hr ↦ hopt_star r ((I.satisfiesChanceConstraints_iff sol_star).mp
        hfeas_star.satisfiesChanceConstraints r hr)) hω_le_star
  refine ⟨hfeas_star, hω_eq, fun sol hsol ↦ ?_⟩
  rw [← hω_eq, ← I.sum_canonicalRouteVars_eq sol]
  exact hmax sol (I.canonicalRouteVars sol) hsol.isRelaxedFirstStage
    (hsol.satisfiesFeasibilityCuts hμ hσ)
    (I.canonicalRouteVars_satisfiesRouteVarBound hsol.isIntegerRouteFlow
      (fun r hr ↦ hP1UB r ((I.satisfiesChanceConstraints_iff sol).mp
        hsol.satisfiesChanceConstraints r hr)))
    (hcanon_opt hsol)

/-- **Algorithm 2 Exactness (Repaired Solution-Based Optimality Cut Scheme)**: under both triangle
inequalities and `PmUB`, maximizing `θ` over relaxed solutions satisfying Algorithm 2 feasibility
cuts and repaired solution-based optimality cuts finds a global optimum. -/
theorem StopInstance.twoILM_exactness_repairedSolutionScheme {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {PmUB : ℝ}
    (hPmUB : ∀ sol, I.IsFeasibleFirstStage sol → I.firstStageRecourse sol ≤ PmUB)
    {sol_star : FirstStageVars V} {θ_star : ℝ} (hsol_star : I.IsRelaxedFirstStage sol_star)
    (hcuts_star : I.SatisfiesFeasibilityCuts sol_star)
    (hopt_star : ∀ sol_nu, I.IsFeasibleFirstStage sol_nu →
      I.SatisfiesRepairedSolutionOptCut PmUB sol_nu sol_star θ_star)
    (hmax : ∀ sol' θ', I.IsRelaxedFirstStage sol' → I.SatisfiesFeasibilityCuts sol' →
      (∀ sol_nu, I.IsFeasibleFirstStage sol_nu →
        I.SatisfiesRepairedSolutionOptCut PmUB sol_nu sol' θ') →
      θ' ≤ θ_star) :
    I.IsFeasibleFirstStage sol_star ∧ θ_star = I.firstStageRecourse sol_star ∧
      ∀ sol, I.IsFeasibleFirstStage sol →
        I.firstStageRecourse sol ≤ I.firstStageRecourse sol_star := by
  have hfeas_star := I.isFeasibleFirstStage_of_satisfiesFeasibilityCuts hsol_star hcuts_star
  have hrec_le : I.firstStageRecourse sol_star ≤ θ_star :=
    hmax sol_star (I.firstStageRecourse sol_star) hsol_star hcuts_star fun sol_nu hnu ↦
      I.repairedSolutionOptCut_valid hnu.isIntegerRouteFlow (hPmUB sol_nu hnu)
        hfeas_star.isIntegerRouteFlow (hPmUB sol_star hfeas_star)
  have hθ_eq : θ_star = I.firstStageRecourse sol_star :=
    I.theta_eq_firstStageRecourse_of_repaired_optimal (hopt_star sol_star hfeas_star) hrec_le
  refine ⟨hfeas_star, hθ_eq, fun sol hsol ↦ ?_⟩
  rw [← hθ_eq]
  exact hmax sol (I.firstStageRecourse sol) hsol.isRelaxedFirstStage
    (hsol.satisfiesFeasibilityCuts hμ hσ) fun sol_nu hnu ↦
      I.repairedSolutionOptCut_valid hnu.isIntegerRouteFlow (hPmUB sol_nu hnu)
        hsol.isIntegerRouteFlow (hPmUB sol hsol)

section EuclideanWitnesses

private lemma euclideanStopInstance_dist_xAxis {U : Type*} (src snk : U) (hne : src ≠ snk)
    (p : U → ℝ) (hp : ∀ k, k ≠ src → k ≠ snk → 0 ≤ p k)
    (pos : U → EuclideanSpace ℝ (Fin 2)) (h1 : ∀ k, pos k 1 = 0) (T α : ℝ) (m : ℕ) (i j : U) :
    (euclideanStopInstance src snk hne p hp pos T α m).μ i j = |pos i 0 - pos j 0| := by
  rw [euclideanStopInstance_μ, EuclideanSpace.dist_eq, Fin.sum_univ_two, h1 i, h1 j]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma euclidean_singleton_isValidRouteSet {U : Type*} [DecidableEq U]
    (src snk : U) (hne : src ≠ snk) (p : U → ℝ) (hp : ∀ k, k ≠ src → k ≠ snk → 0 ≤ p k)
    (pos : U → EuclideanSpace ℝ (Fin 2)) (T α : ℝ) (m : ℕ) (hm : m = 1) {r : List U}
    (hr : (euclideanStopInstance src snk hne p hp pos T α m).IsNonEmptyRoute r) :
    (euclideanStopInstance src snk hne p hp pos T α m).IsValidRouteSet {r} := by
  rw [StopInstance.isValidRouteSet_iff]
  exact ⟨fun a ha ↦ (Finset.mem_singleton.mp ha) ▸ hr, by simp,
    by simp [euclideanStopInstance_fleetSize, hm]⟩

private lemma euclidean_singleton_feasible {U : Type*} [Fintype U] [DecidableEq U]
    (src snk : U) (hne : src ≠ snk) (p : U → ℝ) (hp : ∀ k, k ≠ src → k ≠ snk → 0 ≤ p k)
    (pos : U → EuclideanSpace ℝ (Fin 2)) (T α : ℝ) (m : ℕ) (hm : m = 1) (hα : 1 / 2 ≤ α)
    {r : List U}
    (hr : (euclideanStopInstance src snk hne p hp pos T α m).IsNonEmptyRoute r)
    (hfeas : (euclideanStopInstance src snk hne p hp pos T α m).IsFeasibleRoute r) :
    (euclideanStopInstance src snk hne p hp pos T α m).IsFeasibleFirstStage
      ((euclideanStopInstance src snk hne p hp pos T α m).varsOfRouteSet {r}) :=
  (euclidean_singleton_isValidRouteSet src snk hne p hp pos T α m hm hr
    ).isFeasibleFirstStage_varsOfRouteSet
    (fun _ _ ↦ euclideanStopInstance_mu_nonneg _ _ _ _ _ _ _ _ _ _ _)
    ⟨euclideanStopInstance_mu_diag _ _ _ _ _ _ _ _ _ _,
      euclideanStopInstance_mu_diag _ _ _ _ _ _ _ _ _ _⟩
    (euclideanStopInstance_meanTriangleIneq _ _ _ _ _ _ _ _ _)
    (fun a ha ↦ (Finset.mem_singleton.mp ha) ▸ hfeas)
    (by simpa [euclideanStopInstance_α] using hα)
    (.inl (by simp [euclideanStopInstance_fleetSize, hm]))

private lemma not_isFeasibleRoute_of_mean_gt {U : Type*} [Fintype U] [DecidableEq U]
    {I : StopInstance U} {r : List U} (hα : I.α = 1 / 2) (hmean : I.Tmax < I.routeMean r) :
    ¬ I.IsFeasibleRoute r := fun h ↦ by
  have h2 := ((I.isFeasibleRoute_iff).mp h).2; rw [hα] at h2
  linarith [(I.half_le_routeReliability_iff_routeMean_le r).mp h2]

private lemma isFeasibleRoute_of_mean_le {U : Type*} [Fintype U] [DecidableEq U]
    {I : StopInstance U} {r : List U} (hr : I.IsRoute r) (hα : I.α = 1 / 2)
    (hmean : I.routeMean r ≤ I.Tmax) : I.IsFeasibleRoute r :=
  (I.isFeasibleRoute_iff).mpr
    ⟨hr, by rw [hα, I.half_le_routeReliability_iff_routeMean_le]; exact hmean⟩

private noncomputable def setFeasErratumPos (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm <|
    match k with | 0 => ![0, 0] | 1 => ![5, 0] | 2 => ![1, 0] | 3 => ![2, 0]

private noncomputable def setFeasErratumInstance : StopInstance (Fin 4) :=
  euclideanStopInstance 0 3 (by decide) (fun k ↦ if k = 1 ∨ k = 2 then 1 else 0)
    (fun k _ _ ↦ by fin_cases k <;> norm_num) setFeasErratumPos 4 (1 / 2) 1

private lemma setFeasErratum_dist (i j : Fin 4) :
    setFeasErratumInstance.μ i j = |setFeasErratumPos i 0 - setFeasErratumPos j 0| :=
  euclideanStopInstance_dist_xAxis 0 3 (by decide) _ _ setFeasErratumPos
    (fun k ↦ by fin_cases k <;> rfl) 4 (1 / 2) 1 i j

/-- **Erratum Witness for `|S| = 1`**: on a genuine Euclidean `StopInstance (Fin 4)` satisfying
both triangle inequalities, `1 / 2 ≤ I.α`, and positive customer profits, an infeasible 1-customer
route `r = [0, 1, 3]` has `(I.customerFinset r).card = 1`, yet a feasible solution `sol` violates
`\eqref{setIneq}` (`0 ≤ -1`), `varsOfRouteSet {r}` satisfies `\eqref{routeIneq}` (`0 ≤ 0`), and
`sol.y 1 ≤ 0` is both valid and separating. -/
theorem StopInstance.exists_setFeasCut_invalid_of_card_one :
    ∃ (I : StopInstance (Fin 4)) (r : List (Fin 4)) (sol : FirstStageVars (Fin 4)),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 ≤ I.α ∧
        (∀ k ∈ I.customers, 0 < I.profit k) ∧
        I.IsNonEmptyRoute r ∧ (I.customerFinset r).card = 1 ∧ ¬ I.IsFeasibleRoute r ∧
        I.IsFeasibleFirstStage sol ∧ ¬ I.SatisfiesSetFeasCut (I.customerFinset r) sol ∧
        I.SatisfiesRouteFeasCut r (I.varsOfRouteSet {r}) ∧
        (∀ s, I.IsFeasibleFirstStage s → s.y 1 ≤ 0) ∧ ¬ (I.varsOfRouteSet {r}).y 1 ≤ 0 := by
  let I := setFeasErratumInstance; let r : List (Fin 4) := [0, 1, 3]
  let r₂ : List (Fin 4) := [0, 2, 3]; let sol := I.varsOfRouteSet {r₂}
  have hμ_tri : I.MeanTriangleIneq := euclideanStopInstance_meanTriangleIneq _ _ _ _ _ _ _ _ _
  have hσ_tri : I.VarTriangleIneq := euclideanStopInstance_varTriangleIneq _ _ _ _ _ _ _ _ _
  have hα : I.α = 1 / 2 := euclideanStopInstance_α _ _ _ _ _ _ _ _ _
  have hT : I.Tmax = 4 := euclideanStopInstance_Tmax _ _ _ _ _ _ _ _ _
  have hsrc : I.source = 0 := euclideanStopInstance_source _ _ _ _ _ _ _ _ _
  have hsnk : I.sink = 3 := euclideanStopInstance_sink _ _ _ _ _ _ _ _ _
  have hprof : ∀ k ∈ I.customers, 0 < I.profit k := fun k hk ↦ by
    rw [I.mem_customers_iff] at hk; fin_cases k <;> simp [I, setFeasErratumInstance] at hk ⊢
  have hr_ne : I.IsNonEmptyRoute r := (I.isNonEmptyRoute_iff).mpr
    ⟨(I.isRoute_iff).mpr (isDirectedPathFromTo_stopDigraph_iff.mpr
      ⟨by decide, by decide, by simp [hsrc, r], by simp [hsnk, r]⟩), by decide⟩
  have hr₂_ne : I.IsNonEmptyRoute r₂ := (I.isNonEmptyRoute_iff).mpr
    ⟨(I.isRoute_iff).mpr (isDirectedPathFromTo_stopDigraph_iff.mpr
      ⟨by decide, by decide, by simp [hsrc, r₂], by simp [hsnk, r₂]⟩), by decide⟩
  have hcf_r : I.customerFinset r = {1} := by
    ext k; fin_cases k <;> simp [I, setFeasErratumInstance, r]
  have hr_infeas : ¬ I.IsFeasibleRoute r := not_isFeasibleRoute_of_mean_gt hα <| by
    rw [I.routeMean_eq_list_sum (I.isNonEmptyRoute_iff.mp hr_ne).1.nodup, hT]
    simp [r, I, setFeasErratum_dist, setFeasErratumPos]; norm_num
  have hr₂_feas : I.IsFeasibleRoute r₂ := isFeasibleRoute_of_mean_le
    (I.isNonEmptyRoute_iff.mp hr₂_ne).1 hα <| by
    rw [I.routeMean_eq_list_sum (I.isNonEmptyRoute_iff.mp hr₂_ne).1.nodup, hT]
    simp [r₂, I, setFeasErratum_dist, setFeasErratumPos]; norm_num
  have hnot_set : ¬ I.SatisfiesSetFeasCut (I.customerFinset r) sol := by
    rw [I.satisfiesSetFeasCut_iff, hcf_r, Finset.sum_singleton, Finset.sum_singleton,
      Finset.card_singleton, I.varsOfRouteSet_x_eq_zero_of_notMem {r₂} (by simp [hsrc, hsnk])
        fun a ha hmem ↦ by rw [Finset.mem_singleton.mp ha] at hmem; simp [r₂] at hmem]
    norm_num
  have h1_cust : (1 : Fin 4) ∈ I.customers := I.mem_customers_iff.mpr (by simp [hsrc, hsnk])
  have hr_eq : r = [I.source, 1, I.sink] := by simp [r, hsrc, hsnk]
  refine ⟨I, r, sol, hμ_tri, hσ_tri, hα.ge, hprof, hr_ne,
    by rw [hcf_r, Finset.card_singleton], hr_infeas,
    euclidean_singleton_feasible 0 3 (by decide) _ _ setFeasErratumPos 4 (1 / 2) 1 rfl
      le_rfl hr₂_ne hr₂_feas, hnot_set,
    I.satisfiesRouteFeasCut_of_card_eq_one hr_ne (by rw [hcf_r, Finset.card_singleton]) _,
    fun s hs ↦ I.y_le_zero_of_not_isFeasibleRoute_singleton hμ_tri hσ_tri h1_cust
      (hr_eq ▸ hr_infeas) hs,
    by rw [hr_eq]; exact I.not_y_le_zero_of_varsOfRouteSet_singleton h1_cust⟩

private noncomputable def sepWitnessPos (k : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm <|
    match k with | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![2, 0] | 3 => ![5, 0] | 4 => ![4, 0]

private noncomputable def sepWitnessInstance : StopInstance (Fin 5) :=
  euclideanStopInstance 0 4 (by decide) (fun k ↦ if k = 0 ∨ k = 4 then 0 else 1)
    (fun k _ _ ↦ by fin_cases k <;> norm_num) sepWitnessPos 5 (1 / 2) 1

private lemma sepWitness_dist (i j : Fin 5) :
    sepWitnessInstance.μ i j = |sepWitnessPos i 0 - sepWitnessPos j 0| :=
  euclideanStopInstance_dist_xAxis 0 4 (by decide) _ _ sepWitnessPos
    (fun k ↦ by fin_cases k <;> rfl) 5 (1 / 2) 1 i j

/-- **Non-vacuous Euclidean Feasibility-Cut Separation Witness**: on a genuine Euclidean
`StopInstance (Fin 5)` (`Tmax = 5`, `α = 1 / 2`, `fleetSize = 1`), `w = [1, 2]` is a feasible
2-customer subpath inside `r = [0, 1, 2, 3, 4]` where `\eqref{setIneq}`, `\eqref{routeIneq}`,
and `\eqref{subpathIneq2}` strictly cut off `sol_r`, while `r_w = [0, 1, 2, 4]` yields a feasible
`sol_w` satisfying all Algorithm 2 feasibility cuts. -/
theorem StopInstance.exists_feasCut_separation_witness :
    ∃ (I : StopInstance (Fin 5)) (r w : List (Fin 5)) (hw : w ≠ [])
      (sol_r sol_w : FirstStageVars (Fin 5)),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 1 / 2 ≤ I.α ∧
        I.IsCustomerPath w ∧ w <:+: Digraph.pathInterior r ∧
        I.IsFeasibleRoute (I.routeOfCustomerPath w) ∧
        I.IsNonEmptyRoute r ∧ ¬ I.IsFeasibleRoute r ∧
        I.IsIntegerRouteFlow sol_r ∧ r ∈ I.activeRoutes sol_r ∧
        ¬ I.SatisfiesSetFeasCut (I.customerFinset r) sol_r ∧
        ¬ I.SatisfiesRouteFeasCut r sol_r ∧
        ¬ I.SatisfiesRightSubpathFeasCut w hw sol_r ∧
        I.IsFeasibleFirstStage sol_w ∧ I.SatisfiesFeasibilityCuts sol_w := by
  let I := sepWitnessInstance; let w : List (Fin 5) := [1, 2]
  let r : List (Fin 5) := [0, 1, 2, 3, 4]; let r_w : List (Fin 5) := I.routeOfCustomerPath w
  let sol_r := I.varsOfRouteSet {r}; let sol_w := I.varsOfRouteSet {r_w}
  have hμ_tri : I.MeanTriangleIneq := euclideanStopInstance_meanTriangleIneq _ _ _ _ _ _ _ _ _
  have hσ_tri : I.VarTriangleIneq := euclideanStopInstance_varTriangleIneq _ _ _ _ _ _ _ _ _
  have hα : I.α = 1 / 2 := euclideanStopInstance_α _ _ _ _ _ _ _ _ _
  have hT : I.Tmax = 5 := euclideanStopInstance_Tmax _ _ _ _ _ _ _ _ _
  have hsrc : I.source = 0 := euclideanStopInstance_source _ _ _ _ _ _ _ _ _
  have hsnk : I.sink = 4 := euclideanStopInstance_sink _ _ _ _ _ _ _ _ _
  have hw_cp : I.IsCustomerPath w := (I.isCustomerPath_iff).mpr
    ⟨isDirectedPath_stopDigraph_iff.mpr ⟨by decide, by decide⟩,
      by simp [hsrc, w], by simp [hsnk, w]⟩
  have hr_ne : I.IsNonEmptyRoute r := (I.isNonEmptyRoute_iff).mpr
    ⟨(I.isRoute_iff).mpr (isDirectedPathFromTo_stopDigraph_iff.mpr
      ⟨by decide, by decide, by simp [hsrc, r], by simp [hsnk, r]⟩), by decide⟩
  have hr_w_ne : I.IsNonEmptyRoute r_w := I.isNonEmptyRoute_routeOfCustomerPath hw_cp
  have hrw_eq : r_w = [0, 1, 2, 4] := by
    rw [show r_w = I.routeOfCustomerPath w from rfl, I.routeOfCustomerPath_def, hsrc, hsnk]; rfl
  have hr_w_feas : I.IsFeasibleRoute r_w := isFeasibleRoute_of_mean_le
    (I.isRoute_routeOfCustomerPath hw_cp) hα <| by
    rw [hrw_eq, I.routeMean_eq_list_sum (by decide), hT]
    simp [I, sepWitness_dist, sepWitnessPos]; norm_num
  have hr_infeas : ¬ I.IsFeasibleRoute r := not_isFeasibleRoute_of_mean_gt hα <| by
    rw [I.routeMean_eq_list_sum (I.isNonEmptyRoute_iff.mp hr_ne).1.nodup, hT]
    simp [r, I, sepWitness_dist, sepWitnessPos]; norm_num
  have hRr : I.IsValidRouteSet {r} := euclidean_singleton_isValidRouteSet 0 4 (by decide) _ _
    sepWitnessPos 5 (1 / 2) 1 rfl hr_ne
  have hsol_r_flow : I.IsIntegerRouteFlow sol_r := hRr.isIntegerRouteFlow_varsOfRouteSet
    fun _ _ ↦ euclideanStopInstance_mu_nonneg _ _ _ _ _ _ _ _ _ _ _
  have hr_act : r ∈ I.activeRoutes sol_r := by
    rw [hRr.activeRoutes_varsOfRouteSet]; exact Finset.mem_singleton_self r
  have hcf_r : I.customerFinset r = {1, 2, 3} := by
    ext k; fin_cases k <;> simp [I, sepWitnessInstance, r]
  have hw_inf : w <:+: Digraph.pathInterior r :=
    ⟨[], [3], by simp [w, r, Digraph.pathInterior_def]⟩
  have h3_not_R : (3 : Fin 5) ∉ I.rightFeasibleExt w := by
    rw [I.mem_rightFeasibleExt_iff]
    rintro (h34 | ⟨_, _, _, hrt, hrel⟩)
    · rw [hsnk] at h34; exact absurd h34 (by decide)
    · exact hr_infeas ((show I.routeOfCustomerPath (w ++ [3]) = r by
        rw [I.routeOfCustomerPath_def, hsrc, hsnk]; rfl) ▸
        (I.isFeasibleRoute_iff).mpr ⟨hrt, hrel⟩)
  have hsol_w_feas : I.IsFeasibleFirstStage sol_w := euclidean_singleton_feasible 0 4 (by decide)
    _ _ sepWitnessPos 5 (1 / 2) 1 rfl le_rfl hr_w_ne hr_w_feas
  refine ⟨I, r, w, List.cons_ne_nil 1 [2], sol_r, sol_w, hμ_tri, hσ_tri, hα.ge, hw_cp, hw_inf,
    hr_w_feas, hr_ne, hr_infeas, hsol_r_flow, hr_act,
    I.not_satisfiesSetFeasCut_of_mem_activeRoutes hsol_r_flow hr_act,
    I.not_satisfiesRouteFeasCut_of_mem_activeRoutes hsol_r_flow hr_act (by rw [hcf_r]; decide),
    I.not_satisfiesRightSubpathFeasCut_of_succ_notMem hsol_r_flow hr_act hw_cp hw_inf (by decide)
      (by simp [w, r]) h3_not_R,
    hsol_w_feas, hsol_w_feas.satisfiesFeasibilityCuts hμ_tri hσ_tri⟩

end EuclideanWitnesses
end Algorithm2

end Papers.arxiv_2608_29119

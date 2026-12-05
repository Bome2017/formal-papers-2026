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

public import Papers.arxiv_2608_29119.OptimalityCuts
public import PaperLib.Optimization.Combinatorial.OneTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Team Orienteering Problem: Upper-Bounding Functionals

Formalization of the Upper-Bounding Functionals (UBFs, Section `\ref{ssec:ubf}`, `\eqref{eq:ubf}`)
for *The Stochastic Team Orienteering Problem* (`arXiv:2608.29119`), proved under standard Lean
axioms:

1. **UBF multipliers, RHS, and activity**: `ubfT1`, `ubfT2`, `StopInstance.ubfRHS`,
   `StopInstance.SatisfiesUBF`, `StopInstance.ubf_active_iff_exists_activeRoute_performsPath`.
2. **Gaussian lower-estimation and Held–Karp 1-tree bridge**: `ubfReliability`,
   `StopInstance.ubfProfitUB`, `contractedCycleList`, `contractedSymmCost`, `heldKarpOneTreeLB`,
   `StopInstance.heldKarpUBF_mean_lower_bound`, `StopInstance.heldKarpUBF_var_lower_bound`,
   `StopInstance.heldKarpUBF_routeReliability_le`, `StopInstance.heldKarpUBF_ubfProfitUB_valid`.
3. **UBF validity**: `StopInstance.ubf_valid`, `StopInstance.ubf_valid_of_inactive`, and
   unconditional validity `StopInstance.ubf_valid_min_setRecourseUB`.
4. **Sharpness and improvement witnesses**: `Fin 3` (`Tmax < μ_r`), `Fin 5` Euclidean violation
   (`setRecourseUB S < qUB`), and `Fin 4` Euclidean strict improvement
   (`ubfProfitUB < setRecourseUB S`).

## Source correspondence

`main.tex` (`\label{ssec:ubf}`, `\eqref{eq:ubf}`, lines 692–733).

## Formalization Notes

1. Validity of `\eqref{eq:ubf}` requires `qUB ≤ I.setRecourseUB S` when inactive (`ubfT2 ≥ 1`).
   Subgraph-only 1-tree lower bounds over `S` can yield `I.setRecourseUB S < qUB` and violate UBF
   (`StopInstance.exists_ubf_violated_of_setRecourseUB_lt_qUB`); capping by
   `min qUB (I.setRecourseUB S)` restores unconditional validity (`ubf_valid_min_setRecourseUB`).
2. For `S.card = 1`, `ubfT1 S sol = 1` and `ubfT2 S sol = 0` hold even if unvisited (`lam k = 0`),
   requiring `0 ≤ qUB` (avoided when `2 ≤ S.card`).
3. `routeReliability_le_ubfReliability` requires `1 / 2 ≤ I.routeReliability r` (`μ_r ≤ Tmax`),
   and fails when `Tmax < μ_r` (`exists_routeReliability_gt_ubfReliability_of_mean_gt_Tmax`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2608_29119

/-! ### Section 1: UBF Cut Multipliers, RHS, and Predicate -/

section UBFMultipliers

/-- Multiplier `t₁ = (∑_{(i,j) ∈ S × S} x_{ij} - |S|) + 2` in the UBF `\eqref{eq:ubf}`. -/
noncomputable def ubfT1 {V : Type*} (S : Finset V) (sol : FirstStageVars V) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) - (S.card : ℝ)) + 2

/-- Definitional expansion of `ubfT1`. -/
lemma ubfT1_def {V : Type*} (S : Finset V) (sol : FirstStageVars V) :
    ubfT1 S sol = (∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) - (S.card : ℝ)) + 2 := by rfl

/-- Multiplier `t₂ = |S| - 1 - ∑_{(i,j) ∈ S × S} x_{ij}` in the UBF `\eqref{eq:ubf}`. -/
noncomputable def ubfT2 {V : Type*} (S : Finset V) (sol : FirstStageVars V) : ℝ :=
  (S.card : ℝ) - 1 - ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j)

/-- Definitional expansion of `ubfT2`. -/
lemma ubfT2_def {V : Type*} (S : Finset V) (sol : FirstStageVars V) :
    ubfT2 S sol = (S.card : ℝ) - 1 - ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) := by rfl

/-- The two UBF multipliers `ubfT1` and `ubfT2` sum to `1`. -/
theorem ubfT1_add_ubfT2 {V : Type*} (S : Finset V) (sol : FirstStageVars V) :
    ubfT1 S sol + ubfT2 S sol = 1 := by rw [ubfT1_def, ubfT2_def]; ring

/-- The UBF cut on `S` is active (`t₁ = 1 ∧ t₂ = 0`) iff `∑_{(i,j) ∈ S × S} x_{ij} = |S| - 1`.
-/
theorem ubfT1_eq_one_and_ubfT2_eq_zero_iff {V : Type*} (S : Finset V) (sol : FirstStageVars V) :
    ubfT1 S sol = 1 ∧ ubfT2 S sol = 0 ↔ ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) = (S.card : ℝ) - 1 := by
  rw [ubfT1_def, ubfT2_def]; exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

end UBFMultipliers

section UBFDefs
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Right-hand side of the Upper-Bounding Functional `\eqref{eq:ubf}` on customer set `S`. -/
noncomputable def StopInstance.ubfRHS (I : StopInstance V) (S : Finset V) (qUB : ℝ)
    (sol : FirstStageVars V) : ℝ :=
  qUB * ubfT1 S sol + I.setRecourseUB S * ubfT2 S sol

/-- Definitional expansion of `StopInstance.ubfRHS`. -/
lemma StopInstance.ubfRHS_def (I : StopInstance V) (S : Finset V) (qUB : ℝ)
    (sol : FirstStageVars V) :
    I.ubfRHS S qUB sol = qUB * ubfT1 S sol + I.setRecourseUB S * ubfT2 S sol := by rfl

/-- Satisfaction of the Upper-Bounding Functional `\eqref{eq:ubf}` for `S` at `(sol, lam)`. -/
def StopInstance.SatisfiesUBF (I : StopInstance V) (S : Finset V) (qUB : ℝ)
    (sol : FirstStageVars V) (lam : V → ℝ) : Prop :=
  ∑ k ∈ S, lam k ≤ I.ubfRHS S qUB sol

/-- Definitional expansion of `StopInstance.SatisfiesUBF`. -/
lemma StopInstance.satisfiesUBF_def (I : StopInstance V) (S : Finset V) (qUB : ℝ)
    (sol : FirstStageVars V) (lam : V → ℝ) :
    I.SatisfiesUBF S qUB sol lam = (∑ k ∈ S, lam k ≤ I.ubfRHS S qUB sol) := by rfl

/-- Characterization of `StopInstance.SatisfiesUBF`. -/
@[simp, grind =] theorem StopInstance.satisfiesUBF_iff (I : StopInstance V) (S : Finset V)
    (qUB : ℝ) (sol : FirstStageVars V) (lam : V → ℝ) :
    I.SatisfiesUBF S qUB sol lam ↔ ∑ k ∈ S, lam k ≤ I.ubfRHS S qUB sol := by rfl

/-- When the UBF on `S` is active (`t₁ = 1 ∧ t₂ = 0`), `I.ubfRHS S qUB sol` reduces to `qUB`. -/
theorem StopInstance.ubfRHS_eq_of_active (I : StopInstance V) {S : Finset V} (qUB : ℝ)
    {sol : FirstStageVars V} (hact : ubfT1 S sol = 1 ∧ ubfT2 S sol = 0) :
    I.ubfRHS S qUB sol = qUB := by rw [I.ubfRHS_def, hact.1, hact.2]; ring

/-- For an integer route flow and `S ⊆ I.customers` with `2 ≤ S.card`, the UBF on `S` is active
iff some active route performs a contiguous customer subpath on `S`. -/
theorem StopInstance.ubf_active_iff_exists_activeRoute_performsPath {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {S : Finset V}
    (hS : S ⊆ I.customers) (hcard : 2 ≤ S.card) :
    (ubfT1 S sol = 1 ∧ ubfT2 S sol = 0) ↔
      ∃ r ∈ I.activeRoutes sol, ∃ w : List V, I.PerformsPath r w ∧ nodeFinset w = S := by
  rw [ubfT1_eq_one_and_ubfT2_eq_zero_iff]; exact hsol.sum_subsquare_eq_card_sub_one_iff hS hcard

end UBFDefs

/-! ### Section 2: Gaussian Lower-Estimation Reliability and Held–Karp 1-Tree Bridge -/

section GaussianReliability

/-- Gaussian lower-estimation reliability `δ_UB = ℙ(ξ_LB ≤ Tmax)` for `ξ_LB ~ N(Lμ, Lσ)`. -/
noncomputable def ubfReliability (Lμ : ℝ) (Lσ : ℝ≥0) (Tmax : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal Lμ Lσ) Tmax

/-- Definitional expansion of `ubfReliability`. -/
lemma ubfReliability_def (Lμ : ℝ) (Lσ : ℝ≥0) (Tmax : ℝ) :
    ubfReliability Lμ Lσ Tmax =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal Lμ Lσ) Tmax := by rfl

/-- Nonnegativity of `ubfReliability`. -/
theorem ubfReliability_nonneg (Lμ : ℝ) (Lσ : ℝ≥0) (Tmax : ℝ) :
    0 ≤ ubfReliability Lμ Lσ Tmax := by
  rw [ubfReliability_def]; exact ProbabilityTheory.cdf_nonneg _ _

/-- Upper bound `1` on `ubfReliability`. -/
theorem ubfReliability_le_one (Lμ : ℝ) (Lσ : ℝ≥0) (Tmax : ℝ) :
    ubfReliability Lμ Lσ Tmax ≤ 1 := by
  rw [ubfReliability_def]; exact ProbabilityTheory.cdf_le_one _ _

/-- UBF profit upper bound `Q_UB(S) = δ_UB * ∑_{k ∈ S} p_k`. -/
noncomputable def StopInstance.ubfProfitUB {V : Type*} (I : StopInstance V) (S : Finset V)
    (Lμ : ℝ) (Lσ : ℝ≥0) : ℝ :=
  ubfReliability Lμ Lσ I.Tmax * ∑ k ∈ S, I.profit k

/-- Definitional expansion of `StopInstance.ubfProfitUB`. -/
lemma StopInstance.ubfProfitUB_def {V : Type*} (I : StopInstance V) (S : Finset V) (Lμ : ℝ)
    (Lσ : ℝ≥0) :
    I.ubfProfitUB S Lμ Lσ = ubfReliability Lμ Lσ I.Tmax * ∑ k ∈ S, I.profit k := by rfl

/-- Nonnegativity of `StopInstance.ubfProfitUB` for customer subsets. -/
theorem StopInstance.ubfProfitUB_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (I : StopInstance V) {S : Finset V} (hS : S ⊆ I.customers) (Lμ : ℝ) (Lσ : ℝ≥0) :
    0 ≤ I.ubfProfitUB S Lμ Lσ := by
  rw [I.ubfProfitUB_def]
  refine mul_nonneg (ubfReliability_nonneg Lμ Lσ I.Tmax) (Finset.sum_nonneg fun k hk ↦ ?_)
  have hkc := I.mem_customers_iff.mp (hS hk); exact I.profit_nonneg k hkc.1 hkc.2

section RouteUBFBridge
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `Lμ ≤ I.routeMean r`, `Lσ ≤ I.routeVar r`, and `1 / 2 ≤ I.routeReliability r`,
`ubfReliability Lμ Lσ I.Tmax` upper-bounds `I.routeReliability r`. -/
theorem StopInstance.routeReliability_le_ubfReliability {I : StopInstance V} {r : List V}
    {Lμ : ℝ} {Lσ : ℝ≥0} (hμ : Lμ ≤ I.routeMean r) (hσ : Lσ ≤ I.routeVar r)
    (hrel : 1 / 2 ≤ I.routeReliability r) :
    I.routeReliability r ≤ ubfReliability Lμ Lσ I.Tmax := by
  rw [I.routeReliability_eq_cdf_gaussianReal, ubfReliability_def]
  exact cdf_gaussianReal_antitone hμ
    ((I.half_le_routeReliability_iff_routeMean_le r).mp hrel) hσ

/-- Any route `r` with customer set `S` and `1 / 2 ≤ I.routeReliability r` has recourse bounded by
`I.ubfProfitUB S Lμ Lσ` whenever `Lμ ≤ I.routeMean r` and `Lσ ≤ I.routeVar r`. -/
theorem StopInstance.routeRecourse_le_ubfProfitUB {I : StopInstance V} {r : List V}
    {S : Finset V} {Lμ : ℝ} {Lσ : ℝ≥0} (hS : I.customerFinset r = S)
    (hrel : 1 / 2 ≤ I.routeReliability r) (hμ : Lμ ≤ I.routeMean r)
    (hσ : Lσ ≤ I.routeVar r) : I.routeRecourse r ≤ I.ubfProfitUB S Lμ Lσ := by
  rw [I.routeRecourse_def, I.ubfProfitUB_def, hS]
  have hprof : 0 ≤ ∑ k ∈ S, I.profit k := Finset.sum_nonneg fun k hk ↦ by
    have hkc := I.mem_customers_iff.mp (I.customerFinset_subset_customers r (hS ▸ hk))
    exact I.profit_nonneg k hkc.1 hkc.2
  exact mul_le_mul_of_nonneg_right (I.routeReliability_le_ubfReliability hμ hσ hrel) hprof

end RouteUBFBridge
end GaussianReliability

section OneTreeBridge

/-- Contracted Hamiltonian cycle vertex list on `Option {k : V // k ∈ S}`, placing `none` for the
merged source/sink depot followed by the elements of `w` lying in `S`. -/
def contractedCycleList {V : Type*} [DecidableEq V] (S : Finset V) (w : List V) :
    List (Option {k : V // k ∈ S}) :=
  none :: w.filterMap fun k ↦
    if hk : k ∈ S then Option.some (some (⟨k, hk⟩ : {x : V // x ∈ S})) else Option.none

/-- Definitional expansion of `contractedCycleList`. -/
lemma contractedCycleList_def {V : Type*} [DecidableEq V] (S : Finset V) (w : List V) :
    contractedCycleList S w = none :: w.filterMap fun k ↦
      if hk : k ∈ S then Option.some (some (⟨k, hk⟩ : {x : V // x ∈ S})) else Option.none :=
  by rfl

private def subMap {V : Type*} [DecidableEq V] (S : Finset V) (w : List V) :
    List (Option {k : V // k ∈ S}) :=
  w.filterMap fun k ↦
    if hk : k ∈ S then Option.some (some (⟨k, hk⟩ : {x : V // x ∈ S})) else Option.none

private lemma subMap_cons_of_mem {V : Type*} [DecidableEq V] {S : Finset V} {a : V} (ha : a ∈ S)
    (xs : List V) : subMap S (a :: xs) = some ⟨a, ha⟩ :: subMap S xs := by
  simp [subMap, dite_eq_left ha]

private lemma mem_subMap_iff {V : Type*} [DecidableEq V] (S : Finset V) (w : List V)
    (x : Option {k : V // k ∈ S}) :
    x ∈ subMap S w ↔ ∃ k ∈ w, ∃ hk : k ∈ S, x = some ⟨k, hk⟩ := by
  simp only [subMap, List.mem_filterMap]
  refine ⟨fun ⟨k, hk, h⟩ ↦ ?_, fun ⟨k, hk, hkS, hx⟩ ↦ ⟨k, hk, by simp [hx, dite_eq_left hkS]⟩⟩
  split_ifs at h with hkS; exact ⟨k, hk, hkS, (Option.some.inj h).symm⟩

private lemma subMap_nodup {V : Type*} [DecidableEq V] (S : Finset V) :
    ∀ {w : List V}, w.Nodup → (subMap S w).Nodup
  | [], _ => by simp [subMap]
  | a :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases ha : a ∈ S
    · rw [subMap_cons_of_mem ha, List.nodup_cons, mem_subMap_iff]
      exact ⟨fun ⟨k, hk, _, heq⟩ ↦ hnd.1 ((Subtype.mk.inj (Option.some.inj heq)) ▸ hk),
        subMap_nodup S hnd.2⟩
    · simp only [subMap, List.filterMap_cons, dite_eq_right ha]; exact subMap_nodup S hnd.2

private lemma subMap_length_of_subset {V : Type*} [DecidableEq V] (S : Finset V) :
    ∀ {w : List V}, (∀ k ∈ w, k ∈ S) → (subMap S w).length = w.length
  | [], _ => rfl
  | a :: xs, hsub => by
    rw [subMap_cons_of_mem (hsub a (by simp)), List.length_cons, List.length_cons,
      subMap_length_of_subset S fun k hk ↦ hsub k (List.mem_cons_of_mem a hk)]

private lemma contractedCycleList_nodup {V : Type*} [DecidableEq V] {S : Finset V} {w : List V}
    (hnd : w.Nodup) : (contractedCycleList S w).Nodup := by
  change (none :: subMap S w).Nodup; rw [List.nodup_cons, mem_subMap_iff]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ by simp at h, subMap_nodup S hnd⟩

private lemma contractedCycleList_length {V : Type*} [DecidableEq V] {S : Finset V} {w : List V}
    (hnd : w.Nodup) (hw : nodeFinset w = S) :
    (contractedCycleList S w).length = Fintype.card (Option {k : V // k ∈ S}) := by
  change (none :: subMap S w).length = _
  rw [List.length_cons, subMap_length_of_subset S (fun k hk ↦ hw ▸ mem_nodeFinset_iff.mpr hk),
    ← List.toFinset_card_of_nodup hnd, ← nodeFinset_def, hw, Fintype.card_option,
    Fintype.card_coe, add_comm]

/-- For any `Nodup` list `w` with `nodeFinset w = S` and `2 ≤ S.card`, `contractedCycleList S w`
induces a connected `2`-regular spanning subgraph of `⊤` on `Option {k : V // k ∈ S}`. -/
theorem isTwoRegularSubgraph_contractedCycleList {V : Type*} [DecidableEq V] {S : Finset V}
    {w : List V} (hnd : w.Nodup) (hw : nodeFinset w = S) (hcard : 2 ≤ S.card) :
    (⊤ : SimpleGraph (Option {k : V // k ∈ S})).IsTwoRegularSubgraph
      (SimpleGraph.cycleListEdgeFinset (contractedCycleList S w)) := by
  have h3 : 3 ≤ Fintype.card (Option {k : V // k ∈ S}) := by
    rw [Fintype.card_option, Fintype.card_coe]; omega
  have hC_nd := contractedCycleList_nodup (S := S) hnd
  have hC_len := contractedCycleList_length hnd hw
  refine SimpleGraph.isTwoRegularSubgraph_cycleListEdgeFinset hC_nd hC_len h3 fun e he ↦ ?_
  rw [Finset.mem_coe, SimpleGraph.mem_cycleListEdgeFinset_iff, List.mem_iff_getElem] at he
  obtain ⟨i, hi, rfl⟩ := he
  rw [SimpleGraph.getElem_cycleListEdges hi, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
  have hi' : i < (contractedCycleList S w).length := by
    simpa [SimpleGraph.cycleListEdges_length] using hi
  have hj' : (i + 1) % (contractedCycleList S w).length < (contractedCycleList S w).length :=
    Nat.mod_lt _ (by omega)
  intro heq
  have hinj := List.nodup_iff_injective_getElem.mp hC_nd
  have hval : i = (i + 1) % (contractedCycleList S w).length :=
    congrArg Fin.val (@hinj ⟨i, hi'⟩ ⟨_, hj'⟩ heq)
  have h3C : 3 ≤ (contractedCycleList S w).length := hC_len ▸ h3
  by_cases h1 : i + 1 < (contractedCycleList S w).length
  · rw [Nat.mod_eq_of_lt h1] at hval; omega
  · rw [show i + 1 = (contractedCycleList S w).length by omega, Nat.mod_self] at hval; omega

/-- Contracted cycle `contractedCycleList S w` is a `1`-tree rooted at `none` in the complete
graph on `Option {k : V // k ∈ S}`. -/
theorem isOneTree_contractedCycleList {V : Type*} [DecidableEq V] {S : Finset V} {w : List V}
    (hnd : w.Nodup) (hw : nodeFinset w = S) (hcard : 2 ≤ S.card) :
    (⊤ : SimpleGraph (Option {k : V // k ∈ S})).IsOneTree none
      (SimpleGraph.cycleListEdgeFinset (contractedCycleList S w) : Set _) :=
  SimpleGraph.IsOneTree.of_isTwoRegularSubgraph
    (isTwoRegularSubgraph_contractedCycleList hnd hw hcard) none

private lemma cycleListEdges_cons_eq_arcList {α : Type*} (v₀ : α) :
    ∀ (L : List α), SimpleGraph.cycleListEdges (v₀ :: L) =
      (arcList ((v₀ :: L) ++ [v₀])).map fun e ↦ s(e.1, e.2)
  | [] => by simp [SimpleGraph.cycleListEdges_def, arcList_cons_cons, arcList_singleton]
  | a :: xs => by
    rw [SimpleGraph.cycleListEdges_def, List.rotate_cons_succ, List.rotate_zero]
    have hgen : ∀ (x : α) (M : List α), List.zipWith Sym2.mk (x :: M) (M ++ [v₀]) =
        (arcList ((x :: M) ++ [v₀])).map fun e ↦ s(e.1, e.2) := fun x M ↦ by
      induction M generalizing x with
      | nil => simp [arcList_cons_cons, arcList_singleton]
      | cons b bs ih =>
        rw [List.cons_append, List.zipWith_cons_cons, List.cons_append, List.cons_append,
          arcList_cons_cons, List.map_cons, ih b]; rfl
    exact hgen v₀ (a :: xs)

private lemma sum_arcList_subMap_append_none_le {V : Type*} [DecidableEq V] {S : Finset V}
    (c : Sym2 (Option {k : V // k ∈ S}) → ℝ) (cost : V → V → ℝ) (snk : V)
    (hsnk : ∀ u : {k : V // k ∈ S}, c s(none, some u) ≤ cost u.1 snk)
    (hcust : ∀ u v : {k : V // k ∈ S}, u ≠ v → c s(some u, some v) ≤ cost u.1 v.1) :
    ∀ (a : V) (xs : List V) (ha : a ∈ S), (a :: xs).Nodup → (∀ k ∈ xs, k ∈ S) →
      ((arcList (some (⟨a, ha⟩ : {x : V // x ∈ S}) :: (subMap S xs ++ [none]))).map
        fun e ↦ c s(e.1, e.2)).sum ≤ ((arcList (a :: (xs ++ [snk]))).map fun e ↦ cost e.1 e.2).sum
  | a, [], ha, _, _ => by
    simp only [subMap, List.filterMap_nil, List.nil_append, arcList_cons_cons, arcList_singleton,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Sym2.eq_swap]; exact hsnk ⟨a, ha⟩
  | a, b :: rest, ha, hnd, hsub => by
    have hb := hsub b (by simp)
    have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have ih := sum_arcList_subMap_append_none_le c cost snk hsnk hcust b rest hb hnd.of_cons
      fun k hk ↦ hsub k (List.mem_cons_of_mem b hk)
    rw [subMap_cons_of_mem hb, List.cons_append, arcList_cons_cons, List.map_cons, List.sum_cons,
      List.cons_append, arcList_cons_cons, List.map_cons, List.sum_cons]
    exact add_le_add (hcust ⟨a, ha⟩ ⟨b, hb⟩ fun h ↦ hab (congrArg Subtype.val h)) ih

private lemma sum_cycleListEdgeFinset_contractedCycleList_le_cost {V : Type*} [DecidableEq V]
    {S : Finset V} (c : Sym2 (Option {k : V // k ∈ S}) → ℝ) (cost : V → V → ℝ) (src snk : V)
    (hsrc : ∀ u : {k : V // k ∈ S}, c s(none, some u) ≤ cost src u.1)
    (hsnk : ∀ u : {k : V // k ∈ S}, c s(none, some u) ≤ cost u.1 snk)
    (hcust : ∀ u v : {k : V // k ∈ S}, u ≠ v → c s(some u, some v) ≤ cost u.1 v.1)
    {w : List V} (hnd : w.Nodup) (hw : nodeFinset w = S) (hcard : 2 ≤ S.card) :
    ∑ e ∈ SimpleGraph.cycleListEdgeFinset (contractedCycleList S w), c e ≤
      ((arcList ([src] ++ w ++ [snk])).map fun e ↦ cost e.1 e.2).sum := by
  have hC_nd := contractedCycleList_nodup (S := S) hnd
  have hC_len : 3 ≤ (contractedCycleList S w).length := by
    rw [contractedCycleList_length hnd hw, Fintype.card_option, Fintype.card_coe]; omega
  rw [SimpleGraph.cycleListEdgeFinset_def,
    List.sum_toFinset _ (SimpleGraph.nodup_cycleListEdges hC_nd hC_len)]
  change ((SimpleGraph.cycleListEdges (none :: subMap S w)).map c).sum ≤ _
  rw [cycleListEdges_cons_eq_arcList, List.map_map]
  have hsub : ∀ k ∈ w, k ∈ S := fun k hk ↦ hw ▸ mem_nodeFinset_iff.mpr hk
  have hw_len : w.length = S.card := by
    rw [← List.toFinset_card_of_nodup hnd, ← nodeFinset_def, hw]
  obtain ⟨a, xs, rfl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (by rw [hw_len]; omega))
  have ha : a ∈ S := hsub a (by simp)
  have hL : (none :: subMap S (a :: xs)) ++ [none] =
      none :: some ⟨a, ha⟩ :: (subMap S xs ++ [none]) := by rw [subMap_cons_of_mem ha]; rfl
  rw [hL, show [src] ++ (a :: xs) ++ [snk] = src :: a :: (xs ++ [snk]) by simp,
    arcList_cons_cons, List.map_cons, List.sum_cons, arcList_cons_cons, List.map_cons,
    List.sum_cons]
  exact add_le_add (hsrc ⟨a, ha⟩) (sum_arcList_subMap_append_none_le c cost snk hsnk hcust a xs
    ha hnd fun k hk ↦ hsub k (List.mem_cons_of_mem a hk))

/-- Sum of symmetric edge costs `cμ` along `contractedCycleList S w` is at most
`I.routeMean (I.routeOfCustomerPath w)`. -/
theorem StopInstance.sum_cycleListEdgeFinset_contractedCycleList_le_routeMean {V : Type*}
    [DecidableEq V] {I : StopInstance V} {S : Finset V}
    (cμ : Sym2 (Option {k : V // k ∈ S}) → ℝ)
    (hcμ_src : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ I.source u.1)
    (hcμ_snk : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ u.1 I.sink)
    (hcμ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cμ s(some u, some v) ≤ I.μ u.1 v.1)
    {w : List V} (hw : I.IsCustomerPath w) (hw_set : nodeFinset w = S) (hcard : 2 ≤ S.card) :
    ∑ e ∈ SimpleGraph.cycleListEdgeFinset (contractedCycleList S w), cμ e ≤
      I.routeMean (I.routeOfCustomerPath w) := by
  have hr := I.isRoute_routeOfCustomerPath hw
  rw [I.routeMean_eq_list_sum hr.nodup, I.routeOfCustomerPath_def]
  exact sum_cycleListEdgeFinset_contractedCycleList_le_cost cμ I.μ I.source I.sink hcμ_src hcμ_snk
    hcμ_cust (I.isCustomerPath_iff.mp hw).1.nodup hw_set hcard

/-- Sum of symmetric edge costs `cσ` along `contractedCycleList S w` is at most
`(I.routeVar (I.routeOfCustomerPath w) : ℝ)`. -/
theorem StopInstance.sum_cycleListEdgeFinset_contractedCycleList_le_routeVar {V : Type*}
    [DecidableEq V] {I : StopInstance V} {S : Finset V}
    (cσ : Sym2 (Option {k : V // k ∈ S}) → ℝ)
    (hcσ_src : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq I.source u.1 : ℝ))
    (hcσ_snk : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq u.1 I.sink : ℝ))
    (hcσ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cσ s(some u, some v) ≤ (I.σSq u.1 v.1 : ℝ))
    {w : List V} (hw : I.IsCustomerPath w) (hw_set : nodeFinset w = S) (hcard : 2 ≤ S.card) :
    ∑ e ∈ SimpleGraph.cycleListEdgeFinset (contractedCycleList S w), cσ e ≤
      (I.routeVar (I.routeOfCustomerPath w) : ℝ) := by
  have hr := I.isRoute_routeOfCustomerPath hw
  rw [I.routeVar_eq_list_sum hr.nodup, I.routeOfCustomerPath_def, NNReal.coe_list_sum,
    List.map_map]
  exact sum_cycleListEdgeFinset_contractedCycleList_le_cost cσ (fun i j ↦ (I.σSq i j : ℝ))
    I.source I.sink hcσ_src hcσ_snk hcσ_cust (I.isCustomerPath_iff.mp hw).1.nodup hw_set hcard

private lemma sublist_append_cons_of_notMem {V : Type*} :
    ∀ {A B : List V} {b : V} {ys : List V},
      b ∉ A → (b :: ys).Sublist (A ++ b :: B) → (b :: ys).Sublist (b :: B)
  | [], _, _, _, _, h => h
  | _ :: _, _, _, _, hnot, hsub => by
    rw [List.mem_cons, not_or] at hnot; rw [List.cons_append] at hsub
    cases hsub with
    | cons _ h' => exact sublist_append_cons_of_notMem hnot.2 h'
    | cons_cons _ _ => exact absurd rfl hnot.1

private lemma arc_le_list_sum_of_triangle {V M : Type*} [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] (w : V → V → M)
    (htri : ∀ ⦃i j k : V⦄, i ≠ j → j ≠ k → i ≠ k → w i k ≤ w i j + w j k) :
    ∀ (p : List V), p.Nodup → 2 ≤ p.length → ∀ u v : V,
      p.head? = some u → p.getLast? = some v → w u v ≤ ((arcList p).map fun e ↦ w e.1 e.2).sum
  | [], _, hlen, _, _, _, _ | [_], _, hlen, _, _, _, _ => by simp at hlen
  | [u, v], _, _, a, b, ha, hb => by
    obtain rfl : a = u := by simpa using ha.symm
    obtain rfl : b = v := by simpa using hb.symm
    simp [arcList_cons_cons]
  | u :: x :: y :: xs, hnd, _, a, b, ha, hb => by
    obtain rfl : a = u := by simpa using ha.symm
    have hnd_tail := hnd.of_cons
    have hlast_tail : (x :: y :: xs).getLast? = some b := by
      simpa [List.getLast?_cons_cons] using hb
    have ih := arc_le_list_sum_of_triangle w htri (x :: y :: xs) hnd_tail (by simp) x b rfl
      hlast_tail
    have hux : a ≠ x := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have hub : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_of_getLast? hlast_tail)
    have hxb : x ≠ b := fun h ↦ by
      rw [← h] at hlast_tail
      exact (List.nodup_cons.mp hnd_tail).1
        (List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hlast_tail))
    simpa [arcList_cons_cons, List.map_cons, List.sum_cons] using
      (htri hux hxb hub).trans (add_le_add le_rfl ih)

private lemma sublist_sum_le_of_triangle {V M : Type*} [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] (w : V → V → M)
    (htri : ∀ ⦃i j k : V⦄, i ≠ j → j ≠ k → i ≠ k → w i k ≤ w i j + w j k) :
    ∀ (u v : List V), v.Nodup → u.Sublist v → 2 ≤ u.length →
      u.head? = v.head? → u.getLast? = v.getLast? →
      ((arcList u).map fun e ↦ w e.1 e.2).sum ≤ ((arcList v).map fun e ↦ w e.1 e.2).sum
  | [], _, _, _, hlen, _, _ | [_], _, _, _, hlen, _, _ => by simp at hlen
  | [a, b], v, hnd, hsub, _, hhd, hlast => by
    simpa [arcList_cons_cons, arcList_singleton] using arc_le_list_sum_of_triangle w htri v hnd
      (le_trans (by simp) hsub.length_le) a b hhd.symm hlast.symm
  | a :: b :: c :: xs, v, hnd, hsub, _, hhd, hlast => by
    cases v with
    | nil => simp at hhd
    | cons a' v' =>
      have ha_eq : a' = a := by simpa using hhd.symm
      subst a'
      have hnd_v' := hnd.of_cons; have ha_not : a ∉ v' := (List.nodup_cons.mp hnd).1
      have hsub' : (b :: c :: xs).Sublist v' := by
        cases hsub with
        | cons _ h' => exact absurd (h'.subset (by simp)) ha_not
        | cons_cons _ h' => exact h'
      have hb_mem : b ∈ v' := hsub'.subset (by simp)
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hb_mem
      have hv_eq : a :: v' = (a :: A) ++ (b :: B) := by simp [hAB]
      have hb_not_A : b ∉ A := fun hm ↦ by
        rw [hAB] at hnd_v'; exact (List.nodup_append.mp hnd_v').2.2 b hm b (by simp) rfl
      have hsub_B := sublist_append_cons_of_notMem hb_not_A (hAB ▸ hsub')
      have hv_arc : arcList (a :: v') = arcList ((a :: A) ++ [b]) ++ arcList (b :: B) := by
        rw [hv_eq, arcList_append (List.cons_ne_nil a A) (List.cons_ne_nil b B),
          arcList_append (List.cons_ne_nil a A) (List.cons_ne_nil b [])]
        simp [List.append_assoc]
      have hnd_pref : ((a :: A) ++ [b]).Nodup :=
        (List.nodup_append.mp (hv_eq ▸ hnd)).1.append (List.nodup_singleton b) fun x hx hxb ↦ by
          simp only [List.mem_singleton] at hxb; subst hxb
          rcases List.mem_cons.mp hx with rfl | hxA <;> [exact ha_not hb_mem; exact hb_not_A hxA]
      have hpref_le : w a b ≤ ((arcList ((a :: A) ++ [b])).map fun e ↦ w e.1 e.2).sum :=
        arc_le_list_sum_of_triangle w htri ((a :: A) ++ [b]) hnd_pref (by simp) a b (by simp)
          (by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
      have hlast_B : (b :: c :: xs).getLast? = (b :: B).getLast? := by
        have h1 : (a :: b :: c :: xs).getLast? = (b :: c :: xs).getLast? := by
          simp [List.getLast?_cons_cons]
        rw [← h1, hlast, hv_eq, List.getLast?_append_of_ne_nil (a :: A) (List.cons_ne_nil b B)]
      have htail_le := sublist_sum_le_of_triangle w htri (b :: c :: xs) (b :: B)
        ((List.nodup_append.mp (hv_eq ▸ hnd)).2.1) hsub_B (by simp) rfl hlast_B
      rw [arcList_cons_cons, List.map_cons, List.sum_cons, hv_arc, List.map_append,
        List.sum_append]
      exact add_le_add hpref_le htail_le

private lemma routeOfCustomerPath_filter_props {V : Type*} [DecidableEq V]
    {I : StopInstance V} {r : List V} (hr : I.IsRoute r) {S : Finset V}
    (hS : S ⊆ I.customerFinset r) (hne : S.Nonempty) :
    let wS := (Digraph.pathInterior r).filter (· ∈ S)
    I.IsCustomerPath wS ∧ nodeFinset wS = S ∧ (I.routeOfCustomerPath wS).Sublist r ∧
      (I.routeOfCustomerPath wS).head? = r.head? ∧
      (I.routeOfCustomerPath wS).getLast? = r.getLast? := by
  intro wS
  have hpi_nd : (Digraph.pathInterior r).Nodup := hr.nodup.sublist
    (List.IsInfix.sublist ⟨[I.source], [I.sink], hr.eq_cons_pathInterior_concat.symm⟩)
  have hwS_set : nodeFinset wS = S := by
    ext k; simp only [wS, mem_nodeFinset_iff, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun ⟨_, hkS⟩ ↦ hkS, fun hkS ↦ ⟨?_, hkS⟩⟩
    have hkr := hS hkS; rwa [I.customerFinset_isRoute hr, mem_nodeFinset_iff] at hkr
  have hwS_ne : wS ≠ [] := by
    obtain ⟨k, hkS⟩ := hne; exact List.ne_nil_of_mem (mem_nodeFinset_iff.mp (hwS_set ▸ hkS))
  have hwS_cp : I.IsCustomerPath wS := by
    rw [I.isCustomerPath_iff, isDirectedPath_stopDigraph_iff]
    refine ⟨⟨hwS_ne, hpi_nd.filter _⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (I.mem_customerFinset_iff.mp (hS (hwS_set ▸ mem_nodeFinset_iff.mpr h))).2.1 rfl
    · exact (I.mem_customerFinset_iff.mp (hS (hwS_set ▸ mem_nodeFinset_iff.mpr h))).2.2 rfl
  have hsub : (I.routeOfCustomerPath wS).Sublist r := by
    rw [I.routeOfCustomerPath_def]; conv_rhs => rw [hr.eq_cons_pathInterior_concat]
    exact ((List.Sublist.refl [I.source]).append List.filter_sublist).append (List.Sublist.refl _)
  refine ⟨hwS_cp, hwS_set, hsub, by rw [I.routeOfCustomerPath_def, hr.head?_eq]; simp, ?_⟩
  rw [I.routeOfCustomerPath_def, hr.getLast?_eq, List.getLast?_concat]

/-- Canonical undirected symmetric edge cost on `Option {k : V // k ∈ S}` induced by directed
arc costs `cost : V → V → ℝ`, taking the minimum of the two incident/opposite arc costs. -/
noncomputable def contractedSymmCost {V : Type*} (cost : V → V → ℝ) (src snk : V) (S : Finset V) :
    Sym2 (Option {k : V // k ∈ S}) → ℝ :=
  Sym2.lift
    ⟨fun a b ↦ match a, b with
      | none, none => 0
      | none, some u => min (cost src u.1) (cost u.1 snk)
      | some u, none => min (cost src u.1) (cost u.1 snk)
      | some u, some v => min (cost u.1 v.1) (cost v.1 u.1),
      fun a b ↦ by cases a <;> cases b <;> simp [min_comm]⟩

/-- Definitional expansion of `contractedSymmCost`. -/
lemma contractedSymmCost_def {V : Type*} (cost : V → V → ℝ) (src snk : V) (S : Finset V) :
    contractedSymmCost cost src snk S =
      Sym2.lift
        ⟨fun a b ↦ match a, b with
          | none, none => 0
          | none, some u => min (cost src u.1) (cost u.1 snk)
          | some u, none => min (cost src u.1) (cost u.1 snk)
          | some u, some v => min (cost u.1 v.1) (cost v.1 u.1),
          fun a b ↦ by cases a <;> cases b <;> simp [min_comm]⟩ := by rfl

/-- Depot edge bound for `contractedSymmCost` from `src`. -/
theorem contractedSymmCost_none_some_le_left {V : Type*} (cost : V → V → ℝ) (src snk : V)
    (S : Finset V) (u : {k : V // k ∈ S}) :
    contractedSymmCost cost src snk S s(none, some u) ≤ cost src u.1 := min_le_left _ _

/-- Depot edge bound for `contractedSymmCost` to `snk`. -/
theorem contractedSymmCost_none_some_le_right {V : Type*} (cost : V → V → ℝ) (src snk : V)
    (S : Finset V) (u : {k : V // k ∈ S}) :
    contractedSymmCost cost src snk S s(none, some u) ≤ cost u.1 snk := min_le_right _ _

/-- Customer edge bound for `contractedSymmCost`. -/
theorem contractedSymmCost_some_some_le {V : Type*} (cost : V → V → ℝ) (src snk : V)
    (S : Finset V) (u v : {k : V // k ∈ S}) :
    contractedSymmCost cost src snk S s(some u, some v) ≤ cost u.1 v.1 := min_le_left _ _

/-- Held–Karp Lagrangian `1`-tree lower bound on the complete graph `⊤ : SimpleGraph W` rooted at
`v₀`, for edge cost `c` and vertex multipliers `π`. -/
noncomputable def heldKarpOneTreeLB {W : Type*} [Fintype W] [DecidableEq W]
    (v₀ : W) (c : Sym2 W → ℝ) (π : W → ℝ) : ℝ :=
  let _ := Fintype.ofFinite (⊤ : SimpleGraph W).edgeSet
  ∑ e ∈ (⊤ : SimpleGraph W).minOneTreeFinset v₀ (SimpleGraph.heldKarpEdgeCost c π),
    SimpleGraph.heldKarpEdgeCost c π e - 2 * ∑ v : W, π v

/-- Definitional expansion of `heldKarpOneTreeLB`. -/
lemma heldKarpOneTreeLB_def {W : Type*} [Fintype W] [DecidableEq W]
    (v₀ : W) (c : Sym2 W → ℝ) (π : W → ℝ) :
    heldKarpOneTreeLB v₀ c π =
      let _ := Fintype.ofFinite (⊤ : SimpleGraph W).edgeSet
      ∑ e ∈ (⊤ : SimpleGraph W).minOneTreeFinset v₀ (SimpleGraph.heldKarpEdgeCost c π),
        SimpleGraph.heldKarpEdgeCost c π e - 2 * ∑ v : W, π v := by rfl

private lemma top_induce_ne_none_connected {α : Type*} [Nonempty α] :
    ((⊤ : SimpleGraph (Option α)).induce {v : Option α | v ≠ none}).Connected := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let root : {v : Option α // v ≠ none} := ⟨some a, by simp⟩
  have hreach : ∀ v : {v : Option α // v ≠ none},
      ((⊤ : SimpleGraph (Option α)).induce {v : Option α | v ≠ none}).Reachable root v := by
    intro ⟨v, hv⟩; by_cases heq : v = some a
    · subst heq; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      simp only [ne_eq, SimpleGraph.induce_top, SimpleGraph.completeGraph_eq_top,
        SimpleGraph.top_adj]
      exact fun h ↦ heq (congrArg Subtype.val h).symm
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨root⟩ }

private lemma top_card_filter_none_ge_two {α : Type*} [Fintype α] [DecidableEq α]
    (h2 : 2 ≤ Fintype.card α) [Fintype (⊤ : SimpleGraph (Option α)).edgeSet] :
    2 ≤ ((⊤ : SimpleGraph (Option α)).edgeFinset.filter (none ∈ ·)).card := by
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by rw [Finset.card_univ (α := α)]; omega)
  have hne : (s(none, some a) : Sym2 (Option α)) ≠ s(none, some b) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hab (Option.some.inj h); simp at h]
  refine (Finset.card_pair hne).symm.le.trans (Finset.card_le_card fun e he ↦ ?_)
  rw [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;>
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (by simp), by simp⟩

private lemma heldKarpOneTreeLB_le_route_cost {V : Type*} [DecidableEq V] {I : StopInstance V}
    {S : Finset V} (cost : V → V → ℝ)
    (htri : ∀ i j k : V, i ≠ j → j ≠ k → i ≠ k → cost i k ≤ cost i j + cost j k)
    (c : Sym2 (Option {k : V // k ∈ S}) → ℝ) (π : Option {k : V // k ∈ S} → ℝ)
    (hc_src : ∀ u : {k : V // k ∈ S}, c s(none, some u) ≤ cost I.source u.1)
    (hc_snk : ∀ u : {k : V // k ∈ S}, c s(none, some u) ≤ cost u.1 I.sink)
    (hc_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → c s(some u, some v) ≤ cost u.1 v.1)
    {r : List V} (hr : I.IsRoute r) (hS : S ⊆ I.customerFinset r) (hcard : 2 ≤ S.card) :
    heldKarpOneTreeLB none c π ≤ ((arcList r).map fun e ↦ cost e.1 e.2).sum := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let wS := (Digraph.pathInterior r).filter (· ∈ S)
  obtain ⟨hwS_cp, hwS_set, hsub, hhd, hlast⟩ := routeOfCustomerPath_filter_props hr hS hne
  have : Nonempty {k : V // k ∈ S} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let _ := Fintype.ofFinite (⊤ : SimpleGraph (Option {k : V // k ∈ S})).edgeSet
  have hhk := SimpleGraph.heldKarp_minOneTree_lower_bound
    (⊤ : SimpleGraph (Option {k : V // k ∈ S})) none c π top_induce_ne_none_connected
    (top_card_filter_none_ge_two (α := {k : V // k ∈ S}) (by simpa using hcard))
    (isTwoRegularSubgraph_contractedCycleList (I.isCustomerPath_iff.mp hwS_cp).1.nodup hwS_set
      hcard)
  rw [nsmul_eq_mul, Nat.cast_ofNat, ← heldKarpOneTreeLB_def] at hhk
  have hcyc := sum_cycleListEdgeFinset_contractedCycleList_le_cost c cost I.source I.sink hc_src
    hc_snk hc_cust (I.isCustomerPath_iff.mp hwS_cp).1.nodup hwS_set hcard
  have htri_le := sublist_sum_le_of_triangle cost (fun _ _ _ ↦ htri _ _ _)
    (I.routeOfCustomerPath wS) r hr.nodup hsub
    (I.isRoute_routeOfCustomerPath hwS_cp).two_le_length hhd hlast
  rw [← I.routeOfCustomerPath_def] at hcyc
  exact hhk.trans (hcyc.trans htri_le)

section HeldKarpMeanVar
variable {V : Type*} [DecidableEq V]

/-- **Held–Karp Mean Lower Bound**: for any route `r` visiting all customers in `S` (`2 ≤ S.card`)
and any symmetric mean edge cost `cμ` bounding the directed arc expectations of `I`, the Held–Karp
`1`-tree lower bound `heldKarpOneTreeLB none cμ πμ` lower-bounds `I.routeMean r`. -/
theorem StopInstance.heldKarpUBF_mean_lower_bound {I : StopInstance V} {S : Finset V}
    (cμ : Sym2 (Option {k : V // k ∈ S}) → ℝ) (πμ : Option {k : V // k ∈ S} → ℝ)
    (hcμ_src : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ I.source u.1)
    (hcμ_snk : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ u.1 I.sink)
    (hcμ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cμ s(some u, some v) ≤ I.μ u.1 v.1)
    (hμ : I.MeanTriangleIneq) {r : List V} (hr : I.IsRoute r) (hS : S ⊆ I.customerFinset r)
    (hcard : 2 ≤ S.card) : heldKarpOneTreeLB none cμ πμ ≤ I.routeMean r := by
  rw [I.meanTriangleIneq_def] at hμ; rw [I.routeMean_eq_list_sum hr.nodup]
  exact heldKarpOneTreeLB_le_route_cost I.μ hμ cμ πμ hcμ_src hcμ_snk hcμ_cust hr hS hcard

/-- **Held–Karp Variance Lower Bound** (in `ℝ≥0` via `.toNNReal`): for any route `r` visiting
`S` (`2 ≤ S.card`), `(heldKarpOneTreeLB none cσ πσ).toNNReal ≤ I.routeVar r`. -/
theorem StopInstance.heldKarpUBF_var_lower_bound {I : StopInstance V} {S : Finset V}
    (cσ : Sym2 (Option {k : V // k ∈ S}) → ℝ) (πσ : Option {k : V // k ∈ S} → ℝ)
    (hcσ_src : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq I.source u.1 : ℝ))
    (hcσ_snk : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq u.1 I.sink : ℝ))
    (hcσ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cσ s(some u, some v) ≤ (I.σSq u.1 v.1 : ℝ))
    (hσ : I.VarTriangleIneq) {r : List V} (hr : I.IsRoute r) (hS : S ⊆ I.customerFinset r)
    (hcard : 2 ≤ S.card) : (heldKarpOneTreeLB none cσ πσ).toNNReal ≤ I.routeVar r := by
  rw [I.varTriangleIneq_def] at hσ
  have hreal := heldKarpOneTreeLB_le_route_cost (fun i j ↦ (I.σSq i j : ℝ))
    (fun i j k hij hjk hik ↦ NNReal.coe_le_coe.mpr (hσ i j k hij hjk hik))
    cσ πσ hcσ_src hcσ_snk hcσ_cust hr hS hcard
  have hrvar : ((arcList r).map fun e ↦ (I.σSq e.1 e.2 : ℝ)).sum = (I.routeVar r : ℝ) := by
    rw [I.routeVar_eq_list_sum hr.nodup, NNReal.coe_list_sum, List.map_map]; rfl
  exact Real.toNNReal_le_iff_le_coe.mpr (hrvar ▸ hreal)

end HeldKarpMeanVar

section HeldKarpUBF
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Held–Karp UBF reliability bound: for any route `r` visiting `S` (`2 ≤ S.card`) with
`1 / 2 ≤ I.routeReliability r`, `I.routeReliability r ≤ ubfReliability Lμ Lσ I.Tmax`. -/
theorem StopInstance.heldKarpUBF_routeReliability_le {I : StopInstance V} {S : Finset V}
    (cμ cσ : Sym2 (Option {k : V // k ∈ S}) → ℝ) (πμ πσ : Option {k : V // k ∈ S} → ℝ)
    (hcμ_src : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ I.source u.1)
    (hcμ_snk : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ u.1 I.sink)
    (hcμ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cμ s(some u, some v) ≤ I.μ u.1 v.1)
    (hcσ_src : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq I.source u.1 : ℝ))
    (hcσ_snk : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq u.1 I.sink : ℝ))
    (hcσ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cσ s(some u, some v) ≤ (I.σSq u.1 v.1 : ℝ))
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r : List V} (hr : I.IsRoute r)
    (hS : S ⊆ I.customerFinset r) (hcard : 2 ≤ S.card) (hrel : 1 / 2 ≤ I.routeReliability r) :
    I.routeReliability r ≤
      ubfReliability (heldKarpOneTreeLB none cμ πμ) (heldKarpOneTreeLB none cσ πσ).toNNReal
        I.Tmax :=
  I.routeReliability_le_ubfReliability
    (I.heldKarpUBF_mean_lower_bound cμ πμ hcμ_src hcμ_snk hcμ_cust hμ hr hS hcard)
    (I.heldKarpUBF_var_lower_bound cσ πσ hcσ_src hcσ_snk hcσ_cust hσ hr hS hcard) hrel

/-- Held–Karp UBF profit upper bound: for any route `r` visiting `S` (`2 ≤ S.card`) with
`1 / 2 ≤ I.routeReliability r`, `I.routeReliability r * ∑ k ∈ S, I.profit k` is bounded by
`I.ubfProfitUB S (heldKarpOneTreeLB none cμ πμ) (heldKarpOneTreeLB none cσ πσ).toNNReal`. -/
theorem StopInstance.heldKarpUBF_ubfProfitUB_valid {I : StopInstance V} {S : Finset V}
    (cμ cσ : Sym2 (Option {k : V // k ∈ S}) → ℝ) (πμ πσ : Option {k : V // k ∈ S} → ℝ)
    (hcμ_src : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ I.source u.1)
    (hcμ_snk : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ u.1 I.sink)
    (hcμ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cμ s(some u, some v) ≤ I.μ u.1 v.1)
    (hcσ_src : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq I.source u.1 : ℝ))
    (hcσ_snk : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq u.1 I.sink : ℝ))
    (hcσ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cσ s(some u, some v) ≤ (I.σSq u.1 v.1 : ℝ))
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r : List V} (hr : I.IsRoute r)
    (hS : S ⊆ I.customerFinset r) (hcard : 2 ≤ S.card) (hrel : 1 / 2 ≤ I.routeReliability r) :
    I.routeReliability r * ∑ k ∈ S, I.profit k ≤
      I.ubfProfitUB S (heldKarpOneTreeLB none cμ πμ) (heldKarpOneTreeLB none cσ πσ).toNNReal := by
  rw [I.ubfProfitUB_def]
  refine mul_le_mul_of_nonneg_right
    (I.heldKarpUBF_routeReliability_le cμ cσ πμ πσ hcμ_src hcμ_snk hcμ_cust hcσ_src hcσ_snk
      hcσ_cust hμ hσ hr hS hcard hrel)
    (Finset.sum_nonneg fun k hk ↦ ?_)
  have hkc := I.mem_customers_iff.mp (I.customerFinset_subset_customers r (hS hk))
  exact I.profit_nonneg k hkc.1 hkc.2

end HeldKarpUBF
end OneTreeBridge

/-! ### Section 3: Validity of Upper-Bounding Functionals -/

section UBFValidity
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_le_setRecourseUB_of_bound {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {S : Finset V} (hS : S ⊆ I.customers) {lam : V → ℝ}
    (hlam : I.SatisfiesCustomerVarBound sol lam) : ∑ k ∈ S, lam k ≤ I.setRecourseUB S := by
  rw [I.setRecourseUB_def]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkc := hS hk; have hkc' := I.mem_customers_iff.mp hkc
  have hvb := (I.satisfiesCustomerVarBound_iff sol lam).mp hlam k hkc
  have hy_le : sol.y k ≤ 1 := by rcases hsol.y_eq_zero_or_one k with h | h <;> linarith
  have hprod : 0 ≤ I.profit k * I.singleCustomerReliability k :=
    mul_nonneg (I.profit_nonneg k hkc'.1 hkc'.2) (I.singleCustomerReliability_nonneg k)
  calc lam k ≤ sol.y k * (I.profit k * I.singleCustomerReliability k) := by linarith
    _ ≤ 1 * (I.profit k * I.singleCustomerReliability k) := mul_le_mul_of_nonneg_right hy_le hprod
    _ = I.singleCustomerReliability k * I.profit k := by ring

private lemma one_le_ubfT2_of_ne_one {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {S : Finset V} (hS : S ⊆ I.customers) (hne : S.Nonempty)
    (ht1 : ubfT1 S sol ≠ 1) : 1 ≤ ubfT2 S sol := by
  obtain ⟨m, hm⟩ := hsol.sum_subsquare_natCast hS
  have hne_sub : ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) ≠ (S.card : ℝ) - 1 := fun heq ↦
    ht1 ((ubfT1_eq_one_and_ubfT2_eq_zero_iff S sol).mpr heq).1
  have hlt_r : (m : ℝ) < ((S.card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hne.card_pos, Nat.cast_one]
    exact lt_of_le_of_ne (hm ▸ hsol.sum_subsquare_le_card_sub_one hS hne) (hm ▸ hne_sub)
  have hle' := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt_r))
  rw [Nat.cast_sub hne.card_pos, Nat.cast_one] at hle'
  rw [ubfT2_def, hm]; push_cast at hle'; linarith

/-- Whenever the UBF on `S` is inactive (`ubfT1 S sol ≠ 1`, so `1 ≤ ubfT2 S sol`) and
`qUB ≤ I.setRecourseUB S`, every `lam` satisfying `I.SatisfiesCustomerVarBound sol lam`
satisfies the UBF on `S`. -/
theorem StopInstance.ubf_valid_of_inactive {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {S : Finset V} (hS : S ⊆ I.customers) (hne : S.Nonempty)
    (ht1 : ubfT1 S sol ≠ 1) {qUB : ℝ} (hq_ps : qUB ≤ I.setRecourseUB S) {lam : V → ℝ}
    (hlam : I.SatisfiesCustomerVarBound sol lam) : I.SatisfiesUBF S qUB sol lam := by
  rw [I.satisfiesUBF_iff, I.ubfRHS_def]
  have hsum_le := sum_le_setRecourseUB_of_bound hsol hS hlam
  have ht2 := one_le_ubfT2_of_ne_one hsol hS hne ht1
  have ht1_eq : ubfT1 S sol = 1 - ubfT2 S sol := by linarith [ubfT1_add_ubfT2 S sol]
  have hdiff : 0 ≤ (I.setRecourseUB S - qUB) * (ubfT2 S sol - 1) :=
    mul_nonneg (sub_nonneg.mpr hq_ps) (sub_nonneg.mpr ht2)
  rw [ht1_eq]; linarith

omit [Fintype V] in
private lemma singleton_performsPath_of_mem_customerFinset {I : StopInstance V} {r : List V}
    (hr : I.IsRoute r) {k : V} (hk : k ∈ I.customerFinset r) :
    I.PerformsPath r [k] ∧ nodeFinset [k] = ({k} : Finset V) := by
  have hkc := I.mem_customerFinset_iff.mp hk
  have hcp : I.IsCustomerPath [k] := by
    rw [I.isCustomerPath_iff, isDirectedPath_stopDigraph_iff]
    exact ⟨⟨by simp, List.nodup_singleton k⟩, by simp [hkc.2.1.symm], by simp [hkc.2.2.symm]⟩
  have hmem : k ∈ Digraph.pathInterior r := by
    rwa [← mem_nodeFinset_iff, ← I.customerFinset_isRoute hr]
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hmem
  exact ⟨(I.performsPath_iff_infix_pathInterior hr hcp).mpr
    ⟨A, B, by simpa [List.append_assoc] using hAB.symm⟩, by ext x; simp [mem_nodeFinset_iff]⟩

private lemma sum_canonicalCustomerVars_eq_of_active_performs {I : StopInstance V}
    {sol : FirstStageVars V} (hsol : I.IsIntegerRouteFlow sol) {S : Finset V}
    (hS : S ⊆ I.customers) {r w : List V} (hr : r ∈ I.activeRoutes sol)
    (hperf : I.PerformsPath r w) (hw : nodeFinset w = S) :
    ∑ k ∈ S, I.canonicalCustomerVars sol k = I.routeReliability r * ∑ k ∈ S, I.profit k := by
  have hval : ∀ k ∈ S, I.canonicalCustomerVars sol k = I.routeReliability r * I.profit k := by
    intro k hk
    have hkr : k ∈ I.customerFinset r := I.mem_customerFinset_iff.mpr
      ⟨(I.performsPath_iff.mp hperf).2.2.subset (mem_nodeFinset_iff.mp (hw ▸ hk)),
        (I.mem_customers_iff.mp (hS hk)).1, (I.mem_customers_iff.mp (hS hk)).2⟩
    have hsing : (I.activeRoutes sol).filter (fun r' ↦ k ∈ I.customerFinset r') = {r} := by
      ext r'; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hr', hkr'⟩ ↦ ?_, fun h ↦ h ▸ ⟨hr, hkr⟩⟩; by_contra hne
      exact Finset.disjoint_left.mp (hsol.activeRoutes_pairwise_disjoint_customers hr' hr hne)
        hkr' hkr
    rw [I.canonicalCustomerVars_apply, hsing, Finset.sum_singleton]
  rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]

/-- Validity of UBF `\eqref{eq:ubf}` for canonical customer variables under `2 ≤ S.card` (without
requiring `0 ≤ qUB`). -/
theorem StopInstance.ubf_valid_of_two_le_card {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {S : Finset V} (hS : S ⊆ I.customers) (hcard : 2 ≤ S.card)
    (hrel : ∀ r ∈ I.activeRoutes sol, 1 / 2 ≤ I.routeReliability r)
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {qUB : ℝ}
    (hq_route : ∀ r ∈ I.activeRoutes sol, ∀ w : List V,
      I.PerformsPath r w → nodeFinset w = S → I.routeReliability r * ∑ k ∈ S, I.profit k ≤ qUB)
    (hq_ps : qUB ≤ I.setRecourseUB S) :
    I.SatisfiesUBF S qUB sol (I.canonicalCustomerVars sol) := by
  by_cases ht1 : ubfT1 S sol = 1
  · have ht2 : ubfT2 S sol = 0 := by linarith [ubfT1_add_ubfT2 S sol]
    obtain ⟨r, hr, w, hperf, hw⟩ :=
      (I.ubf_active_iff_exists_activeRoute_performsPath hsol hS hcard).mp ⟨ht1, ht2⟩
    rw [I.satisfiesUBF_iff, I.ubfRHS_eq_of_active qUB ⟨ht1, ht2⟩,
      sum_canonicalCustomerVars_eq_of_active_performs hsol hS hr hperf hw]
    exact hq_route r hr w hperf hw
  · exact I.ubf_valid_of_inactive hsol hS (Finset.card_pos.mp (by omega)) ht1 hq_ps
      (I.canonicalCustomerVars_satisfiesCustomerVarBound hμ hσ hsol hrel)

/-- Validity of UBF `\eqref{eq:ubf}` for canonical customer variables on any nonempty customer
subset `S` (requiring `0 ≤ qUB` to handle unvisited singletons `S.card = 1`). -/
theorem StopInstance.ubf_valid {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {S : Finset V} (hS : S ⊆ I.customers) (hne : S.Nonempty)
    (hrel : ∀ r ∈ I.activeRoutes sol, 1 / 2 ≤ I.routeReliability r)
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {qUB : ℝ} (hq_nonneg : 0 ≤ qUB)
    (hq_route : ∀ r ∈ I.activeRoutes sol, ∀ w : List V,
      I.PerformsPath r w → nodeFinset w = S → I.routeReliability r * ∑ k ∈ S, I.profit k ≤ qUB)
    (hq_ps : qUB ≤ I.setRecourseUB S) :
    I.SatisfiesUBF S qUB sol (I.canonicalCustomerVars sol) := by
  by_cases hcard : 2 ≤ S.card
  · exact I.ubf_valid_of_two_le_card hsol hS hcard hrel hμ hσ hq_route hq_ps
  · have h1 : S.card = 1 := by have := hne.card_pos; omega
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
    have hk : k ∈ I.customers := hS (Finset.mem_singleton_self k)
    have hdiag : ∑ i ∈ ({k} : Finset V), ∑ j ∈ ({k} : Finset V), sol.x (i, j) = 0 := by
      have hbnd := (I.satisfiesDepotBoundary_iff sol).mp
        ((I.isIntegerRouteFlow_iff sol).mp hsol).2.2.2.1
      simpa using (hbnd.1 k).2.2
    have hact : ubfT1 {k} sol = 1 ∧ ubfT2 {k} sol = 0 := by
      rw [ubfT1_eq_one_and_ubfT2_eq_zero_iff, hdiag, Finset.card_singleton]; norm_num
    rw [I.satisfiesUBF_iff, I.ubfRHS_eq_of_active qUB hact, Finset.sum_singleton]
    rcases hsol.y_eq_zero_or_one k with hy0 | hy1
    · have hemp : (I.activeRoutes sol).filter (fun r ↦ k ∈ I.customerFinset r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro r hr hkr
        linarith [(hsol.y_eq_one_iff hk).mpr ⟨r, hr, hkr⟩]
      rw [I.canonicalCustomerVars_apply, hemp, Finset.sum_empty]; exact hq_nonneg
    · obtain ⟨r, hr, hkr⟩ := (hsol.y_eq_one_iff hk).mp hy1
      have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
      obtain ⟨hperf, hw_set⟩ := singleton_performsPath_of_mem_customerFinset hr_route hkr
      have hsum := sum_canonicalCustomerVars_eq_of_active_performs hsol hS hr hperf hw_set
      rw [Finset.sum_singleton] at hsum; rw [hsum]; exact hq_route r hr [k] hperf hw_set

/-- Unconditional validity of the UBF `\eqref{eq:ubf}` when `qUB` is capped by
`min qUB (I.setRecourseUB S)` (removing the assumption `qUB ≤ I.setRecourseUB S`). -/
theorem StopInstance.ubf_valid_min_setRecourseUB {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {S : Finset V} (hS : S ⊆ I.customers) (hne : S.Nonempty)
    (hrel : ∀ r ∈ I.activeRoutes sol, 1 / 2 ≤ I.routeReliability r)
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {qUB : ℝ} (hq_nonneg : 0 ≤ qUB)
    (hq_route : ∀ r ∈ I.activeRoutes sol, ∀ w : List V,
      I.PerformsPath r w → nodeFinset w = S → I.routeReliability r * ∑ k ∈ S, I.profit k ≤ qUB) :
    I.SatisfiesUBF S (min qUB (I.setRecourseUB S)) sol (I.canonicalCustomerVars sol) := by
  refine I.ubf_valid hsol hS hne hrel hμ hσ (le_min hq_nonneg (I.setRecourseUB_nonneg hS))
    (fun r hr w hperf hw ↦ le_min (hq_route r hr w hperf hw) ?_) (min_le_right _ _)
  have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
  have hS_sub : S ⊆ I.customerFinset r := fun k hk ↦ I.mem_customerFinset_iff.mpr
    ⟨(I.performsPath_iff.mp hperf).2.2.subset (mem_nodeFinset_iff.mp (hw ▸ hk)),
      (I.mem_customers_iff.mp (hS hk)).1, (I.mem_customers_iff.mp (hS hk)).2⟩
  rw [Finset.mul_sum, I.setRecourseUB_def]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
    (I.routeReliability_le_singleCustomerReliability hμ hσ hr_route (hrel r hr) (hS_sub hk))
    (I.profit_nonneg k (I.mem_customers_iff.mp (hS hk)).1 (I.mem_customers_iff.mp (hS hk)).2)

/-- Unconditional UBF validity under Held–Karp lower bounds `(cμ, πμ)` and `(cσ, πσ)` when
`2 ≤ S.card`. -/
theorem StopInstance.ubf_valid_heldKarp {I : StopInstance V} {sol : FirstStageVars V}
    (hsol : I.IsIntegerRouteFlow sol) {S : Finset V} (hS : S ⊆ I.customers) (hcard : 2 ≤ S.card)
    (hrel : ∀ r ∈ I.activeRoutes sol, 1 / 2 ≤ I.routeReliability r)
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq)
    (cμ cσ : Sym2 (Option {k : V // k ∈ S}) → ℝ) (πμ πσ : Option {k : V // k ∈ S} → ℝ)
    (hcμ_src : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ I.source u.1)
    (hcμ_snk : ∀ u : {k : V // k ∈ S}, cμ s(none, some u) ≤ I.μ u.1 I.sink)
    (hcμ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cμ s(some u, some v) ≤ I.μ u.1 v.1)
    (hcσ_src : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq I.source u.1 : ℝ))
    (hcσ_snk : ∀ u : {k : V // k ∈ S}, cσ s(none, some u) ≤ (I.σSq u.1 I.sink : ℝ))
    (hcσ_cust : ∀ u v : {k : V // k ∈ S}, u ≠ v → cσ s(some u, some v) ≤ (I.σSq u.1 v.1 : ℝ)) :
    let Lμ := heldKarpOneTreeLB none cμ πμ
    let Lσ := (heldKarpOneTreeLB none cσ πσ).toNNReal
    I.SatisfiesUBF S (min (I.ubfProfitUB S Lμ Lσ) (I.setRecourseUB S)) sol
      (I.canonicalCustomerVars sol) := by
  intro Lμ Lσ
  refine I.ubf_valid_min_setRecourseUB hsol hS (Finset.card_pos.mp (by omega)) hrel hμ hσ
    (I.ubfProfitUB_nonneg hS Lμ Lσ) fun r hr w hperf hw ↦ ?_
  have hr_route := (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
  have hS_sub : S ⊆ I.customerFinset r := fun k hk ↦ I.mem_customerFinset_iff.mpr
    ⟨(I.performsPath_iff.mp hperf).2.2.subset (mem_nodeFinset_iff.mp (hw ▸ hk)),
      (I.mem_customers_iff.mp (hS hk)).1, (I.mem_customers_iff.mp (hS hk)).2⟩
  exact I.heldKarpUBF_ubfProfitUB_valid cμ cσ πμ πσ hcμ_src hcμ_snk hcμ_cust hcσ_src hcσ_snk
    hcσ_cust hμ hσ hr_route hS_sub hcard (hrel r hr)

end UBFValidity

/-! ### Section 4: Sharpness Counterexamples and Positive Improvement Witness -/

section Witnesses

private noncomputable def counterexampleMeanGtTmaxInstance : StopInstance (Fin 3) where
  source := 0; sink := 2; source_ne_sink := by decide
  profit _ := 1; profit_nonneg _ _ _ := by norm_num
  μ u v := if u = v then 0 else 1 / 2
  σSq u v := if u = v then 0 else 2
  Tmax := 0; α := 1 / 4; fleetSize := 1

/-- Sharpness of `1 / 2 ≤ I.routeReliability r` in
`StopInstance.routeReliability_le_ubfReliability`: when `I.Tmax < I.routeMean r`
(`I.routeReliability r < 1 / 2`), lower bounds `Lμ ≤ I.routeMean r` and `Lσ < I.routeVar r` can
violate `I.routeReliability r ≤ ubfReliability Lμ Lσ I.Tmax`. -/
theorem StopInstance.exists_routeReliability_gt_ubfReliability_of_mean_gt_Tmax :
    ∃ (I : StopInstance (Fin 3)) (r : List (Fin 3)) (Lμ : ℝ) (Lσ : ℝ≥0),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ I.IsRoute r ∧
        I.Tmax < I.routeMean r ∧ I.routeReliability r < 1 / 2 ∧
        Lμ ≤ I.routeMean r ∧ Lσ < I.routeVar r ∧
        ubfReliability Lμ Lσ I.Tmax < I.routeReliability r := by
  let I := counterexampleMeanGtTmaxInstance; let r : List (Fin 3) := [0, 1, 2]
  have hμ : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]; intro i j k hij hjk hik
    simp [I, counterexampleMeanGtTmaxInstance, hij, hjk, hik]
  have hσ : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]; intro i j k hij hjk hik
    simp only [I, counterexampleMeanGtTmaxInstance, hij, hjk, hik, ↓reduceIte]; norm_num
  have hr : I.IsRoute r := by
    rw [I.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    exact ⟨by decide, by decide, rfl, rfl⟩
  have hmean : I.routeMean r = 1 := by
    rw [I.routeMean_eq_list_sum hr.nodup]
    simp [r, I, counterexampleMeanGtTmaxInstance, arcList_cons_cons, arcList_singleton]; norm_num
  have hvar : I.routeVar r = 4 := by
    rw [I.routeVar_eq_list_sum hr.nodup]
    simp [r, I, counterexampleMeanGtTmaxInstance, arcList_cons_cons, arcList_singleton]; norm_num
  have hlt_half : I.routeReliability r < 1 / 2 := not_le.mp fun h ↦ by
    have h' := (I.half_le_routeReliability_iff_routeMean_le r).mp h
    rw [hmean] at h'; dsimp [I, counterexampleMeanGtTmaxInstance] at h'; norm_num at h'
  have hrel_eq : I.routeReliability r =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-1 / 2) := by
    rw [I.routeReliability_eq_cdf_zero_one (by rw [hvar]; norm_num), hmean, hvar]
    change ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      ((0 - 1) / √((4 : ℝ≥0) : ℝ)) = _
    congr 1; rw [show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hubf_eq : ubfReliability 1 (1 : ℝ≥0) I.Tmax =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-1) := by
    rw [ubfReliability_def, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 one_ne_zero]
    change ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      ((0 - 1) / √((1 : ℝ≥0) : ℝ)) = _
    congr 1; norm_num
  refine ⟨I, r, 1, 1, hμ, hσ, hr, by rw [hmean]; norm_num [I, counterexampleMeanGtTmaxInstance],
    hlt_half, by rw [hmean], by rw [hvar]; norm_num, ?_⟩
  rw [hubf_eq, hrel_eq]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)

private noncomputable def planarDist (a b : ℝ × ℝ) : ℝ :=
  √((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

private lemma planarDist_nonneg (a b : ℝ × ℝ) : 0 ≤ planarDist a b := Real.sqrt_nonneg _
private lemma planarDist_self (a : ℝ × ℝ) : planarDist a a = 0 := by simp [planarDist]
private lemma planarDist_symm (a b : ℝ × ℝ) : planarDist a b = planarDist b a := by
  simp only [planarDist]; congr 1; ring

private lemma planarDist_pos_of_ne {a b : ℝ × ℝ} (hne : a ≠ b) : 0 < planarDist a b := by
  rw [planarDist, Real.sqrt_pos]; by_contra hle; push Not at hle
  have h1 : (a.1 - b.1) ^ 2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
  have h2 : (a.2 - b.2) ^ 2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
  exact hne (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)))

private lemma planarDist_triangle (a b c : ℝ × ℝ) :
    planarDist a c ≤ planarDist a b + planarDist b c := by
  rw [planarDist, planarDist, planarDist, Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  set x₁ := a.1 - b.1; set y₁ := a.2 - b.2; set x₂ := b.1 - c.1; set y₂ := b.2 - c.2
  have hdot : x₁ * x₂ + y₁ * y₂ ≤ √((x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (x₁ * y₂ - y₁ * x₂)])
  rw [Real.sqrt_mul (add_nonneg (sq_nonneg x₁) (sq_nonneg y₁))] at hdot
  have hsq1 := Real.mul_self_sqrt (add_nonneg (sq_nonneg x₁) (sq_nonneg y₁))
  have hsq2 := Real.mul_self_sqrt (add_nonneg (sq_nonneg x₂) (sq_nonneg y₂))
  rw [show a.1 - c.1 = x₁ + x₂ by ring, show a.2 - c.2 = y₁ + y₂ by ring]; nlinarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_iff]; refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private noncomputable def planarStopInstance {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → ℝ × ℝ) (Tmax α : ℝ) (fleetSize : ℕ) : StopInstance V where
  source := source; sink := sink; source_ne_sink := source_ne_sink
  profit := profit; profit_nonneg := profit_nonneg
  μ i j := planarDist (pos i) (pos j)
  σSq i j := ⟨√(planarDist (pos i) (pos j)), Real.sqrt_nonneg _⟩
  Tmax := Tmax; α := α; fleetSize := fleetSize

private lemma planarStopInstance_meanTriangleIneq {V : Type*} (src snk : V) (hne : src ≠ snk)
    (profit : V → ℝ) (hp : ∀ k, k ≠ src → k ≠ snk → 0 ≤ profit k)
    (pos : V → ℝ × ℝ) (Tmax α : ℝ) (m : ℕ) :
    (planarStopInstance src snk hne profit hp pos Tmax α m).MeanTriangleIneq := by
  rw [StopInstance.meanTriangleIneq_def]; intro i j k _ _ _; exact planarDist_triangle _ _ _

private lemma planarStopInstance_varTriangleIneq {V : Type*} (src snk : V) (hne : src ≠ snk)
    (profit : V → ℝ) (hp : ∀ k, k ≠ src → k ≠ snk → 0 ≤ profit k)
    (pos : V → ℝ × ℝ) (Tmax α : ℝ) (m : ℕ) :
    (planarStopInstance src snk hne profit hp pos Tmax α m).VarTriangleIneq := by
  rw [StopInstance.varTriangleIneq_def]; intro i j k _ _ _
  exact (Real.sqrt_le_sqrt (planarDist_triangle (pos i) (pos j) (pos k))).trans
    (sqrt_add_le_sqrt_add_sqrt (planarDist_nonneg _ _) (planarDist_nonneg _ _))

private lemma contractedSymmCost_bounds {V : Type*} (cost : V → V → ℝ) (src snk : V)
    (S : Finset V) :
    (∀ u : {k : V // k ∈ S}, contractedSymmCost cost src snk S s(none, some u) ≤ cost src u.1 ∧
      contractedSymmCost cost src snk S s(none, some u) ≤ cost u.1 snk) ∧
    (∀ u v : {k : V // k ∈ S}, u ≠ v →
      contractedSymmCost cost src snk S s(some u, some v) ≤ cost u.1 v.1) :=
  ⟨fun u ↦ ⟨contractedSymmCost_none_some_le_left _ _ _ _ u,
    contractedSymmCost_none_some_le_right _ _ _ _ u⟩,
   fun u v _ ↦ contractedSymmCost_some_some_le _ _ _ _ u v⟩

private noncomputable def fin5CounterPos (k : Fin 5) : ℝ × ℝ :=
  match k with | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (3, 0) | 4 => (12, 0)

private noncomputable def fin5CounterInstance : StopInstance (Fin 5) :=
  planarStopInstance 0 4 (by decide) (fun k ↦ if k = 0 ∨ k = 4 then 0 else 1)
    (fun k hk0 hk4 ↦ by simp [hk0, hk4]) fin5CounterPos 12 (1 / 2) 3

private lemma fin5_dist_eval (i j : Fin 5) :
    planarDist (fin5CounterPos i) (fin5CounterPos j) =
      |(fin5CounterPos i).1 - (fin5CounterPos j).1| := by
  have hy : (fin5CounterPos i).2 - (fin5CounterPos j).2 = 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [fin5CounterPos]
  rw [planarDist, hy, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]

private lemma fin5_single_route_facts (k : Fin 5) (hk : k ∈ ({1, 2, 3} : Finset (Fin 5))) :
    fin5CounterInstance.IsFeasibleRoute [0, k, 4] ∧
      fin5CounterInstance.routeReliability [0, k, 4] = 1 / 2 := by
  have hk_ne : k ≠ 0 ∧ k ≠ 4 := by fin_cases k <;> simp at hk ⊢
  have hr : fin5CounterInstance.IsRoute [0, k, 4] := by
    rw [StopInstance.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    refine ⟨List.cons_ne_nil _ _, ?_, rfl, rfl⟩
    simp [hk_ne.1.symm, hk_ne.2, (by decide : (0 : Fin 5) ≠ 4)]
  have hmean : fin5CounterInstance.routeMean [0, k, 4] = 12 := by
    rw [fin5CounterInstance.routeMean_eq_list_sum hr.nodup]
    simp only [arcList_cons_cons, arcList_singleton, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, fin5CounterInstance, planarStopInstance, fin5_dist_eval]
    fin_cases k <;> simp at hk <;> norm_num [fin5CounterPos]
  have hvar_pos : 0 < fin5CounterInstance.routeVar [0, k, 4] := by
    have h0k : (0, k) ∈ arcFinset [0, k, 4] := by simp
    have hpos_d : 0 < planarDist (fin5CounterPos 0) (fin5CounterPos k) :=
      planarDist_pos_of_ne fun h ↦ hk_ne.1.symm (by
        have h1 := congrArg Prod.fst h
        fin_cases k <;> simp at hk <;> norm_num [fin5CounterPos] at h1)
    have hσ0k : (0 : ℝ≥0) < fin5CounterInstance.σSq 0 k :=
      NNReal.coe_pos.mp (Real.sqrt_pos.mpr hpos_d)
    rw [fin5CounterInstance.routeVar_def]
    exact lt_of_lt_of_le hσ0k
      (Finset.single_le_sum (f := fun e : Fin 5 × Fin 5 ↦ fin5CounterInstance.σSq e.1 e.2)
        (fun _ _ ↦ bot_le) h0k)
  have hrel : fin5CounterInstance.routeReliability [0, k, 4] = 1 / 2 := by
    rw [fin5CounterInstance.routeReliability_eq_cdf_gaussianReal, hmean]
    exact TauCeti.Probability.cdf_gaussianReal_self 12 hvar_pos.ne'
  exact ⟨(fin5CounterInstance.isFeasibleRoute_iff).mpr
    ⟨hr, by rw [hrel]; norm_num [fin5CounterInstance, planarStopInstance]⟩, hrel⟩

/-- Concrete non-degenerate `Fin 5` Euclidean STOP counterexample showing that when subgraph-only
`1`-tree lower bounds yield `I.setRecourseUB S < qUB`, an inactive UBF `\eqref{eq:ubf}` can
cut off a feasible solution `(sol, I.canonicalCustomerVars sol)` (whereas capping `qUB` by
`min qUB (I.setRecourseUB S)` restores satisfaction). -/
theorem StopInstance.exists_ubf_violated_of_setRecourseUB_lt_qUB :
    ∃ (I : StopInstance (Fin 5)) (S : Finset (Fin 5)) (sol : FirstStageVars (Fin 5))
      (cμ cσ : Sym2 (Option {k : Fin 5 // k ∈ S}) → ℝ)
      (πμ πσ : Option {k : Fin 5 // k ∈ S} → ℝ),
      S = {1, 2, 3} ∧ S ⊆ I.customers ∧ 1 / 2 ≤ I.α ∧
        I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ I.IsFeasibleFirstStage sol ∧
        (∀ u : {k : Fin 5 // k ∈ S}, cμ s(none, some u) ≤ I.μ I.source u.1 ∧
          cμ s(none, some u) ≤ I.μ u.1 I.sink) ∧
        (∀ u v : {k : Fin 5 // k ∈ S}, u ≠ v → cμ s(some u, some v) ≤ I.μ u.1 v.1) ∧
        (∀ u : {k : Fin 5 // k ∈ S}, cσ s(none, some u) ≤ (I.σSq I.source u.1 : ℝ) ∧
          cσ s(none, some u) ≤ (I.σSq u.1 I.sink : ℝ)) ∧
        (∀ u v : {k : Fin 5 // k ∈ S}, u ≠ v → cσ s(some u, some v) ≤ (I.σSq u.1 v.1 : ℝ)) ∧
        let Lμ := heldKarpOneTreeLB none cμ πμ
        let Lσ := (heldKarpOneTreeLB none cσ πσ).toNNReal
        let qUB := I.ubfProfitUB S Lμ Lσ
        I.setRecourseUB S < qUB ∧
        I.ubfRHS S qUB sol < ∑ k ∈ S, I.canonicalCustomerVars sol k ∧
        I.SatisfiesUBF S (min qUB (I.setRecourseUB S)) sol (I.canonicalCustomerVars sol) := by
  let I := fin5CounterInstance; let S : Finset (Fin 5) := {1, 2, 3}
  let R : Finset (List (Fin 5)) := {[0, 1, 4], [0, 2, 4], [0, 3, 4]}
  have hS_cust : S ⊆ I.customers := fun k hk ↦ by
    fin_cases k <;> simp [S, I, fin5CounterInstance, planarStopInstance] at hk ⊢
  have hμ : I.MeanTriangleIneq := planarStopInstance_meanTriangleIneq _ _ _ _ _ _ _ _ _
  have hσ : I.VarTriangleIneq := planarStopInstance_varTriangleIneq _ _ _ _ _ _ _ _ _
  have hcf_single : ∀ k ∈ S, I.customerFinset [0, k, 4] = {k} := fun k hk ↦ by
    ext x; fin_cases k <;> fin_cases x <;>
      simp [S, I, fin5CounterInstance, planarStopInstance] at hk ⊢
  have hR_valid : I.IsValidRouteSet R := by
    rw [I.isValidRouteSet_iff]; refine ⟨fun r hr ↦ ?_, fun a ha b hb hne ↦ ?_, ?_⟩
    · rcases (by simpa [R] using hr : r = [0, 1, 4] ∨ r = [0, 2, 4] ∨ r = [0, 3, 4]) with
        rfl | rfl | rfl <;> exact (I.isNonEmptyRoute_iff).mpr
          ⟨((I.isFeasibleRoute_iff).mp (fin5_single_route_facts _ (by simp)).1).1, by decide⟩
    · simp only [Finset.mem_coe, R, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hne |
          (rw [hcf_single _ (by simp [S]), hcf_single _ (by simp [S])]; decide)
    · exact ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)).trans
        (by simp [I, fin5CounterInstance, planarStopInstance])
  let sol := I.varsOfRouteSet R
  have hfeas : I.IsFeasibleFirstStage sol := by
    refine hR_valid.isFeasibleFirstStage_varsOfRouteSet (fun _ _ ↦ planarDist_nonneg _ _)
      ⟨planarDist_self _, planarDist_self _⟩ hμ (fun r hr ↦ ?_) le_rfl (.inr ?_)
    · rcases (by simpa [R] using hr : r = [0, 1, 4] ∨ r = [0, 2, 4] ∨ r = [0, 3, 4]) with
        rfl | rfl | rfl <;> exact (fin5_single_route_facts _ (by simp)).1
    · simp only [I, fin5CounterInstance, planarStopInstance, fin5_dist_eval]
      norm_num [fin5CounterPos]
  have hact_sol : I.activeRoutes sol = R := hR_valid.activeRoutes_varsOfRouteSet
  have hsumS : ∀ f : Fin 5 → ℝ, ∑ k ∈ S, f k = f 1 + f 2 + f 3 := fun f ↦ by
    simp only [S]
    rw [Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))),
      Finset.sum_singleton, add_assoc]
  have hset_ub : I.setRecourseUB S = 3 / 2 := by
    rw [I.setRecourseUB_def, hsumS]
    have h1 := (fin5_single_route_facts 1 (by simp)).2
    have h2 := (fin5_single_route_facts 2 (by simp)).2
    have h3 := (fin5_single_route_facts 3 (by simp)).2
    simp only [StopInstance.singleCustomerReliability_def, StopInstance.routeOfCustomerPath_def,
      I, fin5CounterInstance, planarStopInstance, List.cons_append, List.nil_append] at h1 h2 h3 ⊢
    rw [h1, h2, h3]; norm_num
  have hlam_sum : ∑ k ∈ S, I.canonicalCustomerVars sol k = 3 / 2 := by
    have heq_sub : ∀ k ∈ S, I.canonicalCustomerVars sol k =
        I.singleCustomerReliability k * I.profit k := fun k hk ↦ by
      have hk_or : k = 1 ∨ k = 2 ∨ k = 3 := by simpa [S] using hk
      have hsing : (I.activeRoutes sol).filter (fun r' ↦ k ∈ I.customerFinset r') =
          {[0, k, 4]} := by
        ext r'
        simp only [Finset.mem_filter, Finset.mem_singleton, hact_sol, R, Finset.mem_insert]
        refine ⟨fun ⟨hr', hm⟩ ↦ ?_, fun h ↦ h ▸ ⟨by rcases hk_or with rfl | rfl | rfl <;> simp,
          by rw [hcf_single k hk]; simp⟩⟩
        rcases hr' with rfl | rfl | rfl <;>
          [rw [hcf_single 1 (by simp [S])] at hm; rw [hcf_single 2 (by simp [S])] at hm;
           rw [hcf_single 3 (by simp [S])] at hm] <;>
          simp only [Finset.mem_singleton] at hm <;> subst hm <;> rfl
      rw [I.canonicalCustomerVars_apply, hsing, Finset.sum_singleton]
      simp [StopInstance.singleCustomerReliability_def, StopInstance.routeOfCustomerPath_def, I,
        fin5CounterInstance, planarStopInstance]
    rw [Finset.sum_congr rfl heq_sub, ← I.setRecourseUB_def, hset_ub]
  have hx_zero : ∑ i ∈ S, ∑ j ∈ S, sol.x (i, j) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    refine I.varsOfRouteSet_x_eq_zero_of_notMem R
      (fun h ↦ (I.mem_customers_iff.mp (hS_cust hi)).1 (Prod.mk.inj h).1) fun r hr harc ↦ ?_
    have hi_ne := I.mem_customers_iff.mp (hS_cust hi)
    have hj_ne := I.mem_customers_iff.mp (hS_cust hj)
    rcases (by simpa [R] using hr : r = [0, 1, 4] ∨ r = [0, 2, 4] ∨ r = [0, 3, 4]) with
      rfl | rfl | rfl <;>
      simp only [mem_arcFinset_iff, arcList_cons_cons, arcList_singleton, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at harc <;>
      rcases harc with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
      first | exact hi_ne.1 rfl | exact hj_ne.2 rfl
  have ht1 : ubfT1 S sol = -1 := by rw [ubfT1_def, hx_zero]; simp [S]; norm_num
  have ht2 : ubfT2 S sol = 2 := by rw [ubfT2_def, hx_zero]; simp [S]; norm_num
  let cμ := contractedSymmCost I.μ I.source I.sink S
  let cσ := contractedSymmCost (fun i j ↦ (I.σSq i j : ℝ)) I.source I.sink S
  let πμ : Option {k : Fin 5 // k ∈ S} → ℝ := 0
  let πσ : Option {k : Fin 5 // k ∈ S} → ℝ := 0
  have hLμ_le_6 : heldKarpOneTreeLB none cμ πμ ≤ 6 := by
    let u₁ : {k : Fin 5 // k ∈ S} := ⟨1, by simp [S]⟩
    let u₂ : {k : Fin 5 // k ∈ S} := ⟨2, by simp [S]⟩
    let u₃ : {k : Fin 5 // k ∈ S} := ⟨3, by simp [S]⟩
    let wC : List (Fin 5) := [1, 2, 3]
    have hwC_nd : wC.Nodup := by decide
    have hwC_set : nodeFinset wC = S := by ext x; fin_cases x <;> simp [wC, S, mem_nodeFinset_iff]
    have hone := isOneTree_contractedCycleList hwC_nd hwC_set (by simp [S])
    have : Nonempty {k : Fin 5 // k ∈ S} := ⟨u₁⟩
    let _ := Fintype.ofFinite (⊤ : SimpleGraph (Option {k : Fin 5 // k ∈ S})).edgeSet
    have hmin := SimpleGraph.sum_minOneTreeFinset_le_sum_of_isOneTree
      (G := (⊤ : SimpleGraph (Option {k : Fin 5 // k ∈ S}))) (v₀ := none)
      (SimpleGraph.heldKarpEdgeCost cμ πμ) top_induce_ne_none_connected
      (top_card_filter_none_ge_two (α := {k : Fin 5 // k ∈ S})
        (by rw [Fintype.card_coe]; simp [S])) hone
    have hC_eq : contractedCycleList S wC = [none, some u₁, some u₂, some u₃] := by
      simp [contractedCycleList_def, wC, dite_eq_left (by simp [S] : (1 : Fin 5) ∈ S),
        dite_eq_left (by simp [S] : (2 : Fin 5) ∈ S),
        dite_eq_left (by simp [S] : (3 : Fin 5) ∈ S), u₁, u₂, u₃]
    have hcost_C : ∑ e ∈ SimpleGraph.cycleListEdgeFinset (contractedCycleList S wC),
        SimpleGraph.heldKarpEdgeCost cμ πμ e ≤ 6 := by
      rw [SimpleGraph.cycleListEdgeFinset_def, List.sum_toFinset _
        (SimpleGraph.nodup_cycleListEdges (contractedCycleList_nodup (S := S) hwC_nd)
          (by rw [hC_eq]; simp)), hC_eq]
      simp only [SimpleGraph.cycleListEdges_def, List.rotate_cons_succ, List.rotate_zero,
        List.cons_append, List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_right,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        SimpleGraph.heldKarpEdgeCost_mk, πμ, Pi.zero_apply]
      have hc01 : cμ s(none, some u₁) ≤ 1 :=
        (contractedSymmCost_none_some_le_left _ _ _ _ _).trans_eq (by
          simp only [I, fin5CounterInstance, planarStopInstance, u₁, fin5_dist_eval]
          norm_num [fin5CounterPos])
      have hc12 : cμ s(some u₁, some u₂) ≤ 1 :=
        (contractedSymmCost_some_some_le _ _ _ _ _ _).trans_eq (by
          simp only [I, fin5CounterInstance, planarStopInstance, u₁, u₂, fin5_dist_eval]
          norm_num [fin5CounterPos])
      have hc23 : cμ s(some u₂, some u₃) ≤ 1 :=
        (contractedSymmCost_some_some_le _ _ _ _ _ _).trans_eq (by
          simp only [I, fin5CounterInstance, planarStopInstance, u₂, u₃, fin5_dist_eval]
          norm_num [fin5CounterPos])
      have hc34 : cμ s(some u₃, none) ≤ 3 := by
        rw [Sym2.eq_swap]; exact (contractedSymmCost_none_some_le_left _ _ _ _ _).trans_eq (by
          simp only [I, fin5CounterInstance, planarStopInstance, u₃, fin5_dist_eval]
          norm_num [fin5CounterPos])
      linarith
    have hsum_pi : ∑ v : Option {k : Fin 5 // k ∈ S}, πμ v = 0 := by simp [πμ]
    rw [heldKarpOneTreeLB_def, hsum_pi, mul_zero, sub_zero]; exact hmin.trans hcost_C
  have hrel_gt_half :
      1 / 2 < ubfReliability (heldKarpOneTreeLB none cμ πμ)
        (heldKarpOneTreeLB none cσ πσ).toNNReal I.Tmax := by
    rw [ubfReliability_def]
    set Lμ := heldKarpOneTreeLB none cμ πμ; set Lσ := (heldKarpOneTreeLB none cσ πσ).toNNReal
    have hT : Lμ < I.Tmax :=
      hLμ_le_6.trans_lt (by norm_num [I, fin5CounterInstance, planarStopInstance])
    by_cases hσ0 : Lσ = 0
    · rw [hσ0, TauCeti.Probability.cdf_gaussianReal_zero]
      split_ifs with hle <;> [norm_num; exact absurd hT.le hle]
    · rw [← TauCeti.Probability.cdf_gaussianReal_self Lμ hσ0]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal Lμ hσ0 hT
  have hq_gt : I.setRecourseUB S <
      I.ubfProfitUB S (heldKarpOneTreeLB none cμ πμ) (heldKarpOneTreeLB none cσ πσ).toNNReal := by
    rw [I.ubfProfitUB_def, hset_ub, hsumS]
    have hsum_p : I.profit 1 + I.profit 2 + I.profit 3 = 3 := by
      simp [I, fin5CounterInstance, planarStopInstance]; norm_num
    rw [hsum_p]; linarith
  have hbcμ := contractedSymmCost_bounds I.μ I.source I.sink S
  have hbcσ := contractedSymmCost_bounds (fun i j ↦ (I.σSq i j : ℝ)) I.source I.sink S
  refine ⟨I, S, sol, cμ, cσ, πμ, πσ, rfl, hS_cust, le_rfl, hμ, hσ, hfeas, hbcμ.1, hbcμ.2, hbcσ.1,
    hbcσ.2, hq_gt, by rw [I.ubfRHS_def, ht1, ht2, hset_ub, hlam_sum]; linarith, ?_⟩
  exact I.ubf_valid_heldKarp hfeas.isIntegerRouteFlow hS_cust (by simp [S])
    (fun r hr ↦ le_trans (by simp [I, fin5CounterInstance, planarStopInstance])
      ((I.isFeasibleRoute_iff).mp ((I.satisfiesChanceConstraints_iff sol).mp
        hfeas.satisfiesChanceConstraints r hr)).2)
    hμ hσ cμ cσ πμ πσ (fun u ↦ (hbcμ.1 u).1) (fun u ↦ (hbcμ.1 u).2) hbcμ.2
    (fun u ↦ (hbcσ.1 u).1) (fun u ↦ (hbcσ.1 u).2) hbcσ.2

private noncomputable def fin4PosWitnessPos (k : Fin 4) : ℝ × ℝ :=
  match k with | 0 => (0, 0) | 1 => (0, 3) | 2 => (4, 3) | 3 => (4, 0)

private noncomputable def fin4PosWitnessInstance : StopInstance (Fin 4) :=
  planarStopInstance 0 3 (by decide) (fun k ↦ if k = 1 ∨ k = 2 then 10 else 0)
    (fun k _ _ ↦ by split_ifs <;> norm_num) fin4PosWitnessPos 10 (1 / 2) 1

private lemma fin4PosWitness_dists :
    planarDist (fin4PosWitnessPos 0) (fin4PosWitnessPos 1) = 3 ∧
      planarDist (fin4PosWitnessPos 1) (fin4PosWitnessPos 2) = 4 ∧
      planarDist (fin4PosWitnessPos 2) (fin4PosWitnessPos 3) = 3 ∧
      planarDist (fin4PosWitnessPos 0) (fin4PosWitnessPos 2) = 5 ∧
      planarDist (fin4PosWitnessPos 1) (fin4PosWitnessPos 3) = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [planarDist]; norm_num [fin4PosWitnessPos])
  all_goals first
    | rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    | rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    | rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Positive improvement witness on a concrete non-degenerate `Fin 4` Euclidean STOP instance
(`3 × 4` rectangle): Held–Karp UBF profit upper bound strictly improves over `setRecourseUB`
(`ubfProfitUB < setRecourseUB S`) while `ubfT1 S sol = 1 ∧ ubfT2 S sol = 0` and
`SatisfiesUBF` holds actively. -/
theorem StopInstance.exists_ubf_strict_improvement_fin_four :
    ∃ (I : StopInstance (Fin 4)) (S : Finset (Fin 4)) (sol : FirstStageVars (Fin 4))
      (cμ cσ : Sym2 (Option {k : Fin 4 // k ∈ S}) → ℝ)
      (πμ πσ : Option {k : Fin 4 // k ∈ S} → ℝ),
      S = {1, 2} ∧ S ⊆ I.customers ∧ 1 / 2 ≤ I.α ∧
        I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ I.IsFeasibleFirstStage sol ∧
        (∀ u : {k : Fin 4 // k ∈ S}, cμ s(none, some u) ≤ I.μ I.source u.1 ∧
          cμ s(none, some u) ≤ I.μ u.1 I.sink) ∧
        (∀ u v : {k : Fin 4 // k ∈ S}, u ≠ v → cμ s(some u, some v) ≤ I.μ u.1 v.1) ∧
        (∀ u : {k : Fin 4 // k ∈ S}, cσ s(none, some u) ≤ (I.σSq I.source u.1 : ℝ) ∧
          cσ s(none, some u) ≤ (I.σSq u.1 I.sink : ℝ)) ∧
        (∀ u v : {k : Fin 4 // k ∈ S}, u ≠ v → cσ s(some u, some v) ≤ (I.σSq u.1 v.1 : ℝ)) ∧
        let Lμ := heldKarpOneTreeLB none cμ πμ
        let Lσ := (heldKarpOneTreeLB none cσ πσ).toNNReal
        I.ubfProfitUB S Lμ Lσ < I.setRecourseUB S ∧
        (ubfT1 S sol = 1 ∧ ubfT2 S sol = 0) ∧
        I.SatisfiesUBF S (I.ubfProfitUB S Lμ Lσ) sol (I.canonicalCustomerVars sol) := by
  let I := fin4PosWitnessInstance; let S : Finset (Fin 4) := {1, 2}
  let r : List (Fin 4) := [0, 1, 2, 3]; let R : Finset (List (Fin 4)) := {r}
  have hS_cust : S ⊆ I.customers := fun k hk ↦ by
    fin_cases k <;> simp [S, I, fin4PosWitnessInstance, planarStopInstance] at hk ⊢
  have hμ : I.MeanTriangleIneq := planarStopInstance_meanTriangleIneq _ _ _ _ _ _ _ _ _
  have hσ : I.VarTriangleIneq := planarStopInstance_varTriangleIneq _ _ _ _ _ _ _ _ _
  have hd := fin4PosWitness_dists
  have hr_route : I.IsRoute r := by
    rw [I.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    exact ⟨by decide, by decide, rfl, rfl⟩
  have hmean_r : I.routeMean r = 10 := by
    rw [I.routeMean_eq_list_sum hr_route.nodup]
    simp [r, I, fin4PosWitnessInstance, planarStopInstance, arcList_cons_cons, arcList_singleton,
      hd.1, hd.2.1, hd.2.2.1]; norm_num
  have hvar_r_pos : 0 < I.routeVar r := by
    have h01 : (0, 1) ∈ arcFinset r := by simp [r]
    have hσ01 : (0 : ℝ≥0) < I.σSq 0 1 :=
      NNReal.coe_pos.mp (Real.sqrt_pos.mpr (by rw [hd.1]; norm_num))
    rw [I.routeVar_def]
    exact lt_of_lt_of_le hσ01
      (Finset.single_le_sum (f := fun e : Fin 4 × Fin 4 ↦ I.σSq e.1 e.2) (fun _ _ ↦ bot_le) h01)
  have hrel_r : I.routeReliability r = 1 / 2 := by
    rw [I.routeReliability_eq_cdf_gaussianReal, hmean_r]
    exact TauCeti.Probability.cdf_gaussianReal_self 10 hvar_r_pos.ne'
  have hr_feas : I.IsFeasibleRoute r :=
    (I.isFeasibleRoute_iff).mpr
      ⟨hr_route, by rw [hrel_r]; norm_num [I, fin4PosWitnessInstance, planarStopInstance]⟩
  have hR_valid : I.IsValidRouteSet R := by
    rw [I.isValidRouteSet_iff]
    refine ⟨fun r' hr' ↦ ?_, by simp [R], by simp [R, I, fin4PosWitnessInstance,
      planarStopInstance]⟩
    simp only [R, Finset.mem_singleton] at hr'
    exact hr' ▸ (I.isNonEmptyRoute_iff).mpr ⟨hr_route, by decide⟩
  let sol := I.varsOfRouteSet R
  have hfeas : I.IsFeasibleFirstStage sol :=
    hR_valid.isFeasibleFirstStage_varsOfRouteSet (fun _ _ ↦ planarDist_nonneg _ _)
      ⟨planarDist_self _, planarDist_self _⟩ hμ
      (fun r' hr' ↦ by simp only [R, Finset.mem_singleton] at hr'; exact hr' ▸ hr_feas)
      le_rfl (.inl (by simp [R, I, fin4PosWitnessInstance, planarStopInstance]))
  have hact_sol : I.activeRoutes sol = R := hR_valid.activeRoutes_varsOfRouteSet
  let cμ := contractedSymmCost I.μ I.source I.sink S
  let cσ := contractedSymmCost (fun i j ↦ (I.σSq i j : ℝ)) I.source I.sink S
  let πμ : Option {k : Fin 4 // k ∈ S} → ℝ := 0
  let πσ : Option {k : Fin 4 // k ∈ S} → ℝ := 0
  let u₁ : {k : Fin 4 // k ∈ S} := ⟨1, by simp [S]⟩
  let u₂ : {k : Fin 4 // k ∈ S} := ⟨2, by simp [S]⟩
  let H : Finset (Sym2 (Option {k : Fin 4 // k ∈ S})) :=
    {s(none, some u₁), s(some u₁, some u₂), s(some u₂, none)}
  have hd1 : (s(none, some u₁) : Sym2 (Option {k : Fin 4 // k ∈ S})) ∉
      ({s(some u₁, some u₂), s(some u₂, none)} : Finset _) := by simp [u₁, u₂]
  have hd2 : (s(some u₁, some u₂) : Sym2 (Option {k : Fin 4 // k ∈ S})) ∉
      ({s(some u₂, none)} : Finset _) := by simp [u₁, u₂]
  have hH_univ : ∀ T : Finset (Sym2 (Option {k : Fin 4 // k ∈ S})),
      (⊤ : SimpleGraph (Option {k : Fin 4 // k ∈ S})).IsOneTree none (T : Set _) → T = H := by
    intro T hT
    have hsub : T ⊆ H := fun e he ↦ by
      have hG := hT.subset_edgeSet (Finset.mem_coe.mpr he)
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hG
      rcases a with _ | ⟨a, ha⟩ <;> rcases b with _ | ⟨b, hb⟩
      · exact absurd rfl hG
      · rcases (by simpa [S] using hb : b = 1 ∨ b = 2) with rfl | rfl
        · exact Finset.mem_insert_self ..
        · rw [Sym2.eq_swap]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rcases (by simpa [S] using ha : a = 1 ∨ a = 2) with rfl | rfl
        · rw [Sym2.eq_swap]; exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rcases (by simpa [S] using ha : a = 1 ∨ a = 2) with rfl | rfl <;>
          rcases (by simpa [S] using hb : b = 1 ∨ b = 2) with rfl | rfl <;>
          first | exact absurd rfl hG |
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..) |
            (rw [Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [hT.card_eq, Fintype.card_option, Fintype.card_coe, Finset.card_insert_of_notMem hd1,
        Finset.card_insert_of_notMem hd2, Finset.card_singleton]; simp [S])
  have : Nonempty {k : Fin 4 // k ∈ S} := ⟨u₁⟩
  let _ := Fintype.ofFinite (⊤ : SimpleGraph (Option {k : Fin 4 // k ∈ S})).edgeSet
  have hLμ_eq : heldKarpOneTreeLB none cμ πμ = 10 := by
    have hmin_eq := hH_univ _ (SimpleGraph.isOneTree_minOneTreeFinset
      (G := (⊤ : SimpleGraph (Option {k : Fin 4 // k ∈ S}))) (v₀ := none)
      (SimpleGraph.heldKarpEdgeCost cμ πμ) top_induce_ne_none_connected
      (top_card_filter_none_ge_two (α := {k : Fin 4 // k ∈ S})
        (by rw [Fintype.card_coe]; simp [S])))
    have hsum_pi : ∑ v : Option {k : Fin 4 // k ∈ S}, πμ v = 0 := by simp [πμ]
    rw [heldKarpOneTreeLB_def, hsum_pi, mul_zero, sub_zero, hmin_eq,
      Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton]
    simp only [SimpleGraph.heldKarpEdgeCost_mk, πμ, Pi.zero_apply, add_zero]
    have h01 : cμ s(none, some u₁) = 3 := by
      simp [cμ, contractedSymmCost_def, I, fin4PosWitnessInstance, planarStopInstance, u₁, hd.1,
        hd.2.2.2.2]; norm_num
    have h12 : cμ s(some u₁, some u₂) = 4 := by
      simp [cμ, contractedSymmCost_def, I, fin4PosWitnessInstance, planarStopInstance, u₁, u₂,
        planarDist_symm (fin4PosWitnessPos 2) (fin4PosWitnessPos 1), hd.2.1]
    have h23 : cμ s(some u₂, none) = 3 := by
      rw [Sym2.eq_swap]; simp [cμ, contractedSymmCost_def, I, fin4PosWitnessInstance,
        planarStopInstance, u₂, hd.2.2.2.1, hd.2.2.1]; norm_num
    rw [h01, h12, h23]; norm_num
  have hrel_ub_eq :
      ubfReliability (heldKarpOneTreeLB none cμ πμ) (heldKarpOneTreeLB none cσ πσ).toNNReal
        I.Tmax = 1 / 2 := by
    have hLσ_pos : (heldKarpOneTreeLB none cσ πσ).toNNReal ≠ 0 := by
      have hmin_eq := hH_univ _ (SimpleGraph.isOneTree_minOneTreeFinset
        (G := (⊤ : SimpleGraph (Option {k : Fin 4 // k ∈ S}))) (v₀ := none)
        (SimpleGraph.heldKarpEdgeCost cσ πσ) top_induce_ne_none_connected
        (top_card_filter_none_ge_two (α := {k : Fin 4 // k ∈ S})
          (by rw [Fintype.card_coe]; simp [S])))
      have hsum_pi : ∑ v : Option {k : Fin 4 // k ∈ S}, πσ v = 0 := by simp [πσ]
      have hcσ01 : 0 < cσ s(none, some u₁) := by
        simp only [cσ, contractedSymmCost_def, Sym2.lift_mk, I, fin4PosWitnessInstance,
          planarStopInstance, u₁, hd.1, hd.2.2.2.2]
        exact lt_min (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
      have hcσ12 : 0 < cσ s(some u₁, some u₂) := by
        simp only [cσ, contractedSymmCost_def, Sym2.lift_mk, I, fin4PosWitnessInstance,
          planarStopInstance, u₁, u₂,
          planarDist_symm (fin4PosWitnessPos 2) (fin4PosWitnessPos 1), hd.2.1]
        exact lt_min (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
      have hcσ23 : 0 < cσ s(some u₂, none) := by
        simp only [cσ, contractedSymmCost_def, Sym2.lift_mk, I, fin4PosWitnessInstance,
          planarStopInstance, u₂, hd.2.2.2.1, hd.2.2.1]
        exact lt_min (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
      have hne_0 : (0 : ℝ) < heldKarpOneTreeLB none cσ πσ := by
        rw [heldKarpOneTreeLB_def, hsum_pi, mul_zero, sub_zero, hmin_eq,
          Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton]
        simp only [SimpleGraph.heldKarpEdgeCost_mk, πσ, Pi.zero_apply, add_zero]
        linarith
      exact (Real.toNNReal_pos.mpr hne_0).ne'
    rw [ubfReliability_def, hLμ_eq]; exact TauCeti.Probability.cdf_gaussianReal_self 10 hLσ_pos
  have hq_eq : I.ubfProfitUB S (heldKarpOneTreeLB none cμ πμ)
      (heldKarpOneTreeLB none cσ πσ).toNNReal = 10 := by
    rw [I.ubfProfitUB_def, hrel_ub_eq, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    simp [I, fin4PosWitnessInstance, planarStopInstance]; norm_num
  have hsingle_gt : ∀ k ∈ S, 1 / 2 < I.singleCustomerReliability k := fun k hk ↦ by
    have hk_or : k = 1 ∨ k = 2 := by simpa [S] using hk
    have hmean_k : I.routeMean (I.routeOfCustomerPath [k]) = 8 := by
      rcases hk_or with rfl | rfl <;>
        rw [I.routeMean_eq_list_sum (by
          simp [StopInstance.routeOfCustomerPath_def, I, fin4PosWitnessInstance,
            planarStopInstance])] <;>
        simp [StopInstance.routeOfCustomerPath_def, I, fin4PosWitnessInstance, planarStopInstance,
          arcList_cons_cons, arcList_singleton, hd.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2] <;>
        norm_num
    have hvar_k : 0 < I.routeVar (I.routeOfCustomerPath [k]) := by
      have hpos_d : 0 < planarDist (fin4PosWitnessPos 0) (fin4PosWitnessPos k) := by
        rcases hk_or with rfl | rfl <;> [rw [hd.1]; rw [hd.2.2.2.1]] <;> norm_num
      have h0k : (I.source, k) ∈ arcFinset (I.routeOfCustomerPath [k]) := by
        simp [StopInstance.routeOfCustomerPath_def, I, fin4PosWitnessInstance, planarStopInstance]
      have hσ0k : (0 : ℝ≥0) < I.σSq I.source k :=
        NNReal.coe_pos.mp (Real.sqrt_pos.mpr hpos_d)
      rw [I.routeVar_def]
      exact lt_of_lt_of_le hσ0k
        (Finset.single_le_sum (f := fun e : Fin 4 × Fin 4 ↦ I.σSq e.1 e.2)
          (fun _ _ ↦ bot_le) h0k)
    rw [I.singleCustomerReliability_def, I.routeReliability_eq_cdf_gaussianReal, hmean_k,
      ← TauCeti.Probability.cdf_gaussianReal_self 8 hvar_k.ne']
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 8 hvar_k.ne'
      (by norm_num [I, fin4PosWitnessInstance, planarStopInstance])
  have hlt_ps : I.ubfProfitUB S (heldKarpOneTreeLB none cμ πμ)
      (heldKarpOneTreeLB none cσ πσ).toNNReal < I.setRecourseUB S := by
    rw [hq_eq, I.setRecourseUB_def, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    have h1 := hsingle_gt 1 (by simp [S]); have h2 := hsingle_gt 2 (by simp [S])
    have hp1 : I.profit 1 = 10 := by simp [I, fin4PosWitnessInstance, planarStopInstance]
    have hp2 : I.profit 2 = 10 := by simp [I, fin4PosWitnessInstance, planarStopInstance]
    rw [hp1, hp2]; linarith
  have hact : ubfT1 S sol = 1 ∧ ubfT2 S sol = 0 := by
    rw [I.ubf_active_iff_exists_activeRoute_performsPath hfeas.isIntegerRouteFlow hS_cust
      (by simp [S])]
    refine ⟨r, by rw [hact_sol]; simp [R], [1, 2], ?_, by ext x; simp [S, mem_nodeFinset_iff]⟩
    have hcp : I.IsCustomerPath [1, 2] := by
      rw [I.isCustomerPath_iff, isDirectedPath_stopDigraph_iff]
      exact ⟨⟨by decide, by decide⟩, by simp [I, fin4PosWitnessInstance, planarStopInstance],
        by simp [I, fin4PosWitnessInstance, planarStopInstance]⟩
    exact (I.performsPath_iff_infix_pathInterior hr_route hcp).mpr
      ⟨[], [], by simp [r, Digraph.pathInterior_def]⟩
  have hbcμ := contractedSymmCost_bounds I.μ I.source I.sink S
  have hbcσ := contractedSymmCost_bounds (fun i j ↦ (I.σSq i j : ℝ)) I.source I.sink S
  refine ⟨I, S, sol, cμ, cσ, πμ, πσ, rfl, hS_cust, le_rfl, hμ, hσ, hfeas, hbcμ.1, hbcμ.2, hbcσ.1,
    hbcσ.2, hlt_ps, hact, ?_⟩
  simpa [min_eq_left hlt_ps.le] using I.ubf_valid_heldKarp hfeas.isIntegerRouteFlow hS_cust
    (by simp [S]) (fun r' hr' ↦ le_trans (by simp [I, fin4PosWitnessInstance, planarStopInstance])
      ((I.isFeasibleRoute_iff).mp ((I.satisfiesChanceConstraints_iff sol).mp
        hfeas.satisfiesChanceConstraints r' hr')).2)
    hμ hσ cμ cσ πμ πσ (fun u ↦ (hbcμ.1 u).1) (fun u ↦ (hbcμ.1 u).2) hbcμ.2
    (fun u ↦ (hbcσ.1 u).1) (fun u ↦ (hbcσ.1 u).2) hbcσ.2

end Witnesses

end Papers.arxiv_2608_29119

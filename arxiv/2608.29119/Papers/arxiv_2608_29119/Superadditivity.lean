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

public import Papers.arxiv_2608_29119.RouteDecomposition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stochastic Team Orienteering Problem: Recourse Superadditivity and Set Upper Bounds

Recourse superadditivity along contiguous customer-path decompositions, partition generalization,
and set-based recourse upper bounds for the Stochastic Team Orienteering Problem
(`arXiv:2608.29119`), proved under standard Lean axioms together with two sharpness
counterexamples on `Fin 4`.

## Main declarations

- `Papers.arxiv_2608_29119.StopInstance`: `IsSuperadditiveOn`, `IsSuperadditive`,
  `routeReliability_le_routeOfCustomerPath_of_infix`,
  `routeReliability_le_singleCustomerReliability`, `routeRecourse_le_add_of_append`,
  `isSuperadditiveOn_of_triangle`, `isSuperadditive_of_triangle`,
  `isSuperadditiveOn_of_relaxedFirstStage`, `routeRecourse_le_sum_partition`,
  `routeRecourse_le_sum_partition_of_feasible`,
  `routeRecourse_le_sum_partition_of_relaxedFirstStage`,
  `routeRecourse_le_setRecourseUB`, `routeRecourse_le_setRecourseUB_of_eq`,
  `routeRecourse_le_setRecourseUB_of_subset`, `routeRecourse_le_setRecourseUB_of_feasible`,
  `routeRecourse_le_setRecourseUB_of_feasible_of_eq`,
  `routeRecourse_le_setRecourseUB_of_relaxedFirstStage`,
  `routeRecourse_le_setRecourseUB_of_relaxedFirstStage_of_eq`,
  `exists_not_superadditive_of_alpha_lt_half`, `exists_not_isSuperadditive_of_alpha_lt_half`,
  `exists_setRecourseUB_lt_routeRecourse_of_strict_subset`

## Source correspondence

`main.tex`.

## Formalization Notes

Two conditional hypotheses are surfaced and shown sharp on `Fin 4`:
1. Superadditivity of route recourse requires `1 / 2 ≤ δ_r` (which holds whenever `1 / 2 ≤ I.α`
   or for every active route of a relaxed first-stage solution); when `I.α < 1 / 2`, a feasible
   route can violate superadditivity (`exists_not_superadditive_of_alpha_lt_half`).
2. The set-based recourse upper bound `I.setRecourseUB S` bounds `I.routeRecourse r` when
   `I.customerFinset r ⊆ S` (in particular when `I.customerFinset r = S`), whereas a strict
   subset `S ⊂ I.customerFinset r` can satisfy `I.setRecourseUB S < I.routeRecourse r`
   (`exists_setRecourseUB_lt_routeRecourse_of_strict_subset`).
-/

public section

open scoped BigOperators NNReal

namespace Papers.arxiv_2608_29119

/-! ### Section 1: Superadditivity Definition and Reliability Monotonicity -/

section Superadditivity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Superadditivity of the route recourse function on a route `r`: whenever the interior customer
sequence splits as `q ++ h` for customer paths `q` and `h`, the recourse of `r` is at most the
sum of the recourses of the routes performing `q` and `h`. -/
def StopInstance.IsSuperadditiveOn (I : StopInstance V) (r : List V) : Prop :=
  ∀ q h : List V, I.IsCustomerPath q → I.IsCustomerPath h →
    Digraph.pathInterior r = q ++ h →
    I.routeRecourse r ≤
      I.routeRecourse (I.routeOfCustomerPath q) + I.routeRecourse (I.routeOfCustomerPath h)

/-- Definitional expansion of `StopInstance.IsSuperadditiveOn`. -/
lemma StopInstance.isSuperadditiveOn_def (I : StopInstance V) (r : List V) :
    I.IsSuperadditiveOn r =
      (∀ q h : List V, I.IsCustomerPath q → I.IsCustomerPath h →
        Digraph.pathInterior r = q ++ h →
        I.routeRecourse r ≤ I.routeRecourse (I.routeOfCustomerPath q) +
          I.routeRecourse (I.routeOfCustomerPath h)) := by
  rfl

/-- Characterization of `StopInstance.IsSuperadditiveOn`. -/
@[simp, grind =] theorem StopInstance.isSuperadditiveOn_iff (I : StopInstance V) {r : List V} :
    I.IsSuperadditiveOn r ↔
      ∀ q h : List V, I.IsCustomerPath q → I.IsCustomerPath h →
        Digraph.pathInterior r = q ++ h →
        I.routeRecourse r ≤ I.routeRecourse (I.routeOfCustomerPath q) +
          I.routeRecourse (I.routeOfCustomerPath h) := by
  rfl

/-- Global recourse superadditivity on an instance `I`: every feasible route satisfies
`StopInstance.IsSuperadditiveOn`. -/
def StopInstance.IsSuperadditive (I : StopInstance V) : Prop :=
  ∀ r, I.IsFeasibleRoute r → I.IsSuperadditiveOn r

/-- Definitional expansion of `StopInstance.IsSuperadditive`. -/
lemma StopInstance.isSuperadditive_def (I : StopInstance V) :
    I.IsSuperadditive = (∀ r, I.IsFeasibleRoute r → I.IsSuperadditiveOn r) := by
  rfl

/-- Characterization of `StopInstance.IsSuperadditive`. -/
@[simp, grind =] theorem StopInstance.isSuperadditive_iff (I : StopInstance V) :
    I.IsSuperadditive ↔ ∀ r, I.IsFeasibleRoute r → I.IsSuperadditiveOn r := by
  rfl

/-- Under both triangle inequalities, if a route `r` has reliability at least `1 / 2`, then any
contiguous customer subpath `u` of `r` yields a direct route `I.routeOfCustomerPath u` of at
least as high reliability. -/
theorem StopInstance.routeReliability_le_routeOfCustomerPath_of_infix {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r u : List V} (hr : I.IsRoute r)
    (hrel : 1 / 2 ≤ I.routeReliability r) (hu : I.IsCustomerPath u)
    (hinf : u <:+: Digraph.pathInterior r) :
    I.routeReliability r ≤ I.routeReliability (I.routeOfCustomerPath u) :=
  I.routeReliability_le_of_mean_var_le
    (hμ.routeMean_routeOfCustomerPath_le hr hu hinf)
    ((I.half_le_routeReliability_iff_routeMean_le r).mp hrel)
    (hσ.routeVar_routeOfCustomerPath_le hr hu hinf)

private lemma singleton_infix_of_mem {α : Type*} {x : α} {L : List α} (h : x ∈ L) :
    [x] <:+: L :=
  let ⟨A, B, hAB⟩ := List.append_of_mem h
  ⟨A, B, by simpa [List.append_assoc] using hAB.symm⟩

omit [Fintype V] in
private lemma isCustomerPath_singleton_of_mem_customerFinset {I : StopInstance V} {r : List V}
    {k : V} (hk : k ∈ I.customerFinset r) : I.IsCustomerPath [k] := by
  have hkc := I.mem_customerFinset_iff.mp hk
  rw [I.isCustomerPath_iff, isDirectedPath_stopDigraph_iff]
  refine ⟨⟨List.cons_ne_nil k [], List.nodup_singleton k⟩, ?_, ?_⟩
  · simp [hkc.2.1.symm]
  · simp [hkc.2.2.symm]

/-- Under both triangle inequalities, a route with reliability at least `1 / 2` has reliability at
most the single-customer direct-route reliability of each customer it visits. -/
theorem StopInstance.routeReliability_le_singleCustomerReliability {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r : List V} (hr : I.IsRoute r)
    (hrel : 1 / 2 ≤ I.routeReliability r) {k : V} (hk : k ∈ I.customerFinset r) :
    I.routeReliability r ≤ I.singleCustomerReliability k := by
  rw [I.singleCustomerReliability_def]
  have hmem : k ∈ Digraph.pathInterior r := by
    rw [← mem_nodeFinset_iff, ← I.customerFinset_isRoute hr]
    exact hk
  exact I.routeReliability_le_routeOfCustomerPath_of_infix hμ hσ hr hrel
    (isCustomerPath_singleton_of_mem_customerFinset hk) (singleton_infix_of_mem hmem)

end Superadditivity

/-! ### Section 2: Pairwise Superadditivity and Partition Generalization -/

section Partition
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma sum_profit_nonneg_of_isCustomerPath {I : StopInstance V} {w : List V}
    (hw : I.IsCustomerPath w) : 0 ≤ ∑ k ∈ nodeFinset w, I.profit k := by
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hmem : k ∈ w := mem_nodeFinset_iff.mp hk
  have hcp := (I.isCustomerPath_iff.mp hw).2
  exact I.profit_nonneg k (fun h ↦ hcp.1 (h ▸ hmem)) (fun h ↦ hcp.2 (h ▸ hmem))

private lemma routeRecourse_routeOfCustomerPath_eq {I : StopInstance V} {w : List V}
    (hw : I.IsCustomerPath w) :
    I.routeRecourse (I.routeOfCustomerPath w) =
      I.routeReliability (I.routeOfCustomerPath w) * ∑ k ∈ nodeFinset w, I.profit k := by
  rw [I.routeRecourse_def, I.customerFinset_isRoute (I.isRoute_routeOfCustomerPath hw),
    I.pathInterior_routeOfCustomerPath]

/-- Under both triangle inequalities and `1 / 2 ≤ I.routeReliability r`, splitting the customer
interior of route `r` as `q ++ h` satisfies the superadditivity inequality for recourse. -/
theorem StopInstance.routeRecourse_le_add_of_append {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r q h : List V} (hr : I.IsRoute r)
    (hrel : 1 / 2 ≤ I.routeReliability r) (hq : I.IsCustomerPath q) (hh : I.IsCustomerPath h)
    (hsplit : Digraph.pathInterior r = q ++ h) :
    I.routeRecourse r ≤
      I.routeRecourse (I.routeOfCustomerPath q) + I.routeRecourse (I.routeOfCustomerPath h) := by
  have hinf_q : q <:+: Digraph.pathInterior r := ⟨[], h, by simp [hsplit]⟩
  have hinf_h : h <:+: Digraph.pathInterior r := ⟨q, [], by simp [hsplit]⟩
  have hrel_q := I.routeReliability_le_routeOfCustomerPath_of_infix hμ hσ hr hrel hq hinf_q
  have hrel_h := I.routeReliability_le_routeOfCustomerPath_of_infix hμ hσ hr hrel hh hinf_h
  have hnd_int : (q ++ h).Nodup := by
    rw [← hsplit]
    exact hr.nodup.sublist
      (List.IsInfix.sublist ⟨[I.source], [I.sink], by
        simpa [List.append_assoc] using hr.eq_cons_pathInterior_concat.symm⟩)
  have hdisj : Disjoint (nodeFinset q) (nodeFinset h) := by
    rw [Finset.disjoint_left]
    intro k hkq hkh
    exact (List.nodup_append.mp hnd_int).2.2 k (mem_nodeFinset_iff.mp hkq) k
      (mem_nodeFinset_iff.mp hkh) rfl
  have hcf_eq : I.customerFinset r = nodeFinset q ∪ nodeFinset h := by
    rw [I.customerFinset_isRoute hr, hsplit]
    ext k
    simp [mem_nodeFinset_iff]
  have hsum_prof : ∑ k ∈ I.customerFinset r, I.profit k =
      (∑ k ∈ nodeFinset q, I.profit k) + ∑ k ∈ nodeFinset h, I.profit k := by
    rw [hcf_eq, Finset.sum_union hdisj]
  have hpq : 0 ≤ ∑ k ∈ nodeFinset q, I.profit k := sum_profit_nonneg_of_isCustomerPath hq
  have hph : 0 ≤ ∑ k ∈ nodeFinset h, I.profit k := sum_profit_nonneg_of_isCustomerPath hh
  rw [I.routeRecourse_def, hsum_prof, mul_add,
    routeRecourse_routeOfCustomerPath_eq hq, routeRecourse_routeOfCustomerPath_eq hh]
  exact add_le_add (mul_le_mul_of_nonneg_right hrel_q hpq)
    (mul_le_mul_of_nonneg_right hrel_h hph)

/-- Under both triangle inequalities, every route with reliability at least `1 / 2` satisfies
`StopInstance.IsSuperadditiveOn`. -/
theorem StopInstance.isSuperadditiveOn_of_triangle {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r : List V} (hr : I.IsRoute r)
    (hrel : 1 / 2 ≤ I.routeReliability r) : I.IsSuperadditiveOn r := by
  intro q h hq hh hsplit
  exact I.routeRecourse_le_add_of_append hμ hσ hr hrel hq hh hsplit

/-- Under both triangle inequalities and `1 / 2 ≤ I.α`, the recourse function is superadditive on
every feasible route. -/
theorem StopInstance.isSuperadditive_of_triangle {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α) :
    I.IsSuperadditive := by
  intro r hr
  have hr' := (I.isFeasibleRoute_iff).mp hr
  exact I.isSuperadditiveOn_of_triangle hμ hσ hr'.1 (hα.trans hr'.2)

/-- Under both triangle inequalities, every active route of a chance-relaxed first-stage solution
satisfies `StopInstance.IsSuperadditiveOn`. -/
theorem StopInstance.isSuperadditiveOn_of_relaxedFirstStage {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsRelaxedFirstStage sol) {r : List V} (hr : r ∈ I.activeRoutes sol) :
    I.IsSuperadditiveOn r :=
  I.isSuperadditiveOn_of_triangle hμ hσ
    (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
    (I.routeReliability_ge_half_of_relaxedFirstStage hsol hr)

/-- Partition generalization of recourse superadditivity: for any family `P` of contiguous
customer subpaths whose vertex sets partition `I.customerFinset r`, the recourse of `r` is at
most the sum of recourses of the routes performing the paths in `P`. -/
theorem StopInstance.routeRecourse_le_sum_partition {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r : List V} (hr : I.IsRoute r)
    (hrel : 1 / 2 ≤ I.routeReliability r) {P : Finset (List V)}
    (hP : ∀ w ∈ P, I.IsCustomerPath w ∧ w <:+: Digraph.pathInterior r)
    (hdisj : (P : Set (List V)).Pairwise fun w₁ w₂ ↦ Disjoint (nodeFinset w₁) (nodeFinset w₂))
    (hpart : P.biUnion nodeFinset = I.customerFinset r) :
    I.routeRecourse r ≤ ∑ w ∈ P, I.routeRecourse (I.routeOfCustomerPath w) := by
  have hsum_prof : ∑ k ∈ I.customerFinset r, I.profit k =
      ∑ w ∈ P, ∑ k ∈ nodeFinset w, I.profit k := by
    rw [← hpart, Finset.sum_biUnion hdisj]
  rw [I.routeRecourse_def, hsum_prof, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  have hwP := hP w hw
  rw [routeRecourse_routeOfCustomerPath_eq hwP.1]
  exact mul_le_mul_of_nonneg_right
    (I.routeReliability_le_routeOfCustomerPath_of_infix hμ hσ hr hrel hwP.1 hwP.2)
    (sum_profit_nonneg_of_isCustomerPath hwP.1)

/-- Partition generalization of recourse superadditivity for feasible routes when
`1 / 2 ≤ I.α`. -/
theorem StopInstance.routeRecourse_le_sum_partition_of_feasible {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α) {r : List V}
    (hr : I.IsFeasibleRoute r) {P : Finset (List V)}
    (hP : ∀ w ∈ P, I.IsCustomerPath w ∧ w <:+: Digraph.pathInterior r)
    (hdisj : (P : Set (List V)).Pairwise fun w₁ w₂ ↦ Disjoint (nodeFinset w₁) (nodeFinset w₂))
    (hpart : P.biUnion nodeFinset = I.customerFinset r) :
    I.routeRecourse r ≤ ∑ w ∈ P, I.routeRecourse (I.routeOfCustomerPath w) :=
  have hr' := (I.isFeasibleRoute_iff).mp hr
  I.routeRecourse_le_sum_partition hμ hσ hr'.1 (hα.trans hr'.2) hP hdisj hpart

/-- Partition generalization of recourse superadditivity for active routes of a chance-relaxed
first-stage solution. -/
theorem StopInstance.routeRecourse_le_sum_partition_of_relaxedFirstStage {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsRelaxedFirstStage sol) {r : List V} (hr : r ∈ I.activeRoutes sol)
    {P : Finset (List V)} (hP : ∀ w ∈ P, I.IsCustomerPath w ∧ w <:+: Digraph.pathInterior r)
    (hdisj : (P : Set (List V)).Pairwise fun w₁ w₂ ↦ Disjoint (nodeFinset w₁) (nodeFinset w₂))
    (hpart : P.biUnion nodeFinset = I.customerFinset r) :
    I.routeRecourse r ≤ ∑ w ∈ P, I.routeRecourse (I.routeOfCustomerPath w) :=
  I.routeRecourse_le_sum_partition hμ hσ
    (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
    (I.routeReliability_ge_half_of_relaxedFirstStage hsol hr) hP hdisj hpart

end Partition

/-! ### Section 3: Set-Based Recourse Upper Bound -/

section SetUpperBound
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under both triangle inequalities and `1 / 2 ≤ I.routeReliability r`, the set-based upper
bound evaluated at `I.customerFinset r` bounds `I.routeRecourse r`. -/
theorem StopInstance.routeRecourse_le_setRecourseUB {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r : List V} (hr : I.IsRoute r)
    (hrel : 1 / 2 ≤ I.routeReliability r) :
    I.routeRecourse r ≤ I.setRecourseUB (I.customerFinset r) := by
  let P : Finset (List V) := (I.customerFinset r).image fun k ↦ [k]
  have hP : ∀ w ∈ P, I.IsCustomerPath w ∧ w <:+: Digraph.pathInterior r := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    have hmem : k ∈ Digraph.pathInterior r := by
      rw [← mem_nodeFinset_iff, ← I.customerFinset_isRoute hr]
      exact hk
    exact ⟨isCustomerPath_singleton_of_mem_customerFinset hk,
      singleton_infix_of_mem hmem⟩
  have hdisj : (P : Set (List V)).Pairwise fun w₁ w₂ ↦
      Disjoint (nodeFinset w₁) (nodeFinset w₂) := by
    intro w₁ hw₁ w₂ hw₂ hne
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hw₂
    have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg (fun k ↦ [k]) h)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_nodeFinset_iff, List.mem_singleton] at hx₁ hx₂
    exact hk (hx₁.symm.trans hx₂)
  have hpart : P.biUnion nodeFinset = I.customerFinset r := by
    ext k
    simp only [P, Finset.mem_biUnion, Finset.mem_image, mem_nodeFinset_iff]
    constructor
    · rintro ⟨w, ⟨k', hk', rfl⟩, hk⟩
      have hkk' : k = k' := by simpa using hk
      exact hkk' ▸ hk'
    · intro hk
      exact ⟨[k], ⟨k, hk, rfl⟩, by simp⟩
  have hle := I.routeRecourse_le_sum_partition hμ hσ hr hrel hP hdisj hpart
  have hinj : Function.Injective (fun k : V ↦ [k]) := fun _ _ h ↦ (List.cons.inj h).1
  have hsum : ∑ w ∈ P, I.routeRecourse (I.routeOfCustomerPath w) =
      I.setRecourseUB (I.customerFinset r) := by
    rw [I.setRecourseUB_def]
    dsimp [P]
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact I.routeRecourse_singleton_customer (I.customerFinset_subset_customers r hk)
  exact hle.trans_eq hsum

/-- Set-based recourse upper bound when `I.customerFinset r = S`. -/
theorem StopInstance.routeRecourse_le_setRecourseUB_of_eq {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r : List V} (hr : I.IsRoute r)
    (hrel : 1 / 2 ≤ I.routeReliability r) {S : Finset V} (hS : I.customerFinset r = S) :
    I.routeRecourse r ≤ I.setRecourseUB S :=
  hS ▸ I.routeRecourse_le_setRecourseUB hμ hσ hr hrel

/-- Set-based recourse upper bound when `I.customerFinset r ⊆ S ⊆ I.customers`. -/
theorem StopInstance.routeRecourse_le_setRecourseUB_of_subset {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {r : List V} (hr : I.IsRoute r)
    (hrel : 1 / 2 ≤ I.routeReliability r) {S : Finset V} (hsub : I.customerFinset r ⊆ S)
    (hScust : S ⊆ I.customers) : I.routeRecourse r ≤ I.setRecourseUB S := by
  refine (I.routeRecourse_le_setRecourseUB hμ hσ hr hrel).trans ?_
  rw [I.setRecourseUB_def, I.setRecourseUB_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
  have hkc := I.mem_customers_iff.mp (hScust hk)
  exact mul_nonneg (I.singleCustomerReliability_nonneg k) (I.profit_nonneg k hkc.1 hkc.2)

/-- Set-based recourse upper bound for any feasible route when `1 / 2 ≤ I.α`. -/
theorem StopInstance.routeRecourse_le_setRecourseUB_of_feasible {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α) {r : List V}
    (hr : I.IsFeasibleRoute r) :
    I.routeRecourse r ≤ I.setRecourseUB (I.customerFinset r) :=
  have hr' := (I.isFeasibleRoute_iff).mp hr
  I.routeRecourse_le_setRecourseUB hμ hσ hr'.1 (hα.trans hr'.2)

/-- Set-based recourse upper bound for any feasible route visiting customer set `S` when
`1 / 2 ≤ I.α`. -/
theorem StopInstance.routeRecourse_le_setRecourseUB_of_feasible_of_eq {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) (hα : 1 / 2 ≤ I.α) {r : List V}
    (hr : I.IsFeasibleRoute r) {S : Finset V} (hS : I.customerFinset r = S) :
    I.routeRecourse r ≤ I.setRecourseUB S :=
  hS ▸ I.routeRecourse_le_setRecourseUB_of_feasible hμ hσ hα hr

/-- Set-based recourse upper bound for any active route of a chance-relaxed first-stage
solution. -/
theorem StopInstance.routeRecourse_le_setRecourseUB_of_relaxedFirstStage {I : StopInstance V}
    (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq) {sol : FirstStageVars V}
    (hsol : I.IsRelaxedFirstStage sol) {r : List V} (hr : r ∈ I.activeRoutes sol) :
    I.routeRecourse r ≤ I.setRecourseUB (I.customerFinset r) :=
  I.routeRecourse_le_setRecourseUB hμ hσ
    (I.isNonEmptyRoute_iff.mp ((I.mem_activeRoutes_iff sol).mp hr).1).1
    (I.routeReliability_ge_half_of_relaxedFirstStage hsol hr)

/-- Set-based recourse upper bound for an active route visiting customer set `S` in a
chance-relaxed first-stage solution. -/
theorem StopInstance.routeRecourse_le_setRecourseUB_of_relaxedFirstStage_of_eq
    {I : StopInstance V} (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq)
    {sol : FirstStageVars V} (hsol : I.IsRelaxedFirstStage sol) {r : List V}
    (hr : r ∈ I.activeRoutes sol) {S : Finset V} (hS : I.customerFinset r = S) :
    I.routeRecourse r ≤ I.setRecourseUB S :=
  hS ▸ I.routeRecourse_le_setRecourseUB_of_relaxedFirstStage hμ hσ hsol hr

end SetUpperBound

/-! ### Section 4: Sharpness Counterexamples on `Fin 4` -/

section Counterexamples

private lemma fin4_customerFinset_0123 (I : StopInstance (Fin 4))
    (h0 : I.source = 0) (h3 : I.sink = 3) :
    I.customerFinset [0, 1, 2, 3] = {1, 2} := by
  ext ⟨k, hk⟩
  simp only [StopInstance.mem_customerFinset_iff, Finset.mem_insert, Finset.mem_singleton,
    List.mem_cons, List.not_mem_nil, or_false, h0, h3]
  omega

private lemma fin4_mean_abs_0123 (I : StopInstance (Fin 4))
    (hμ : ∀ u v : Fin 4, I.μ u v = |(u.1 : ℝ) - (v.1 : ℝ)|) :
    I.routeMean [0, 1, 2, 3] = 3 := by
  rw [I.routeMean_eq_list_sum (by decide)]
  simp [hμ, arcList_cons_cons, arcList_singleton]; norm_num

private lemma fin4_mean_abs_013 (I : StopInstance (Fin 4))
    (hμ : ∀ u v : Fin 4, I.μ u v = |(u.1 : ℝ) - (v.1 : ℝ)|) :
    I.routeMean [0, 1, 3] = 3 := by
  rw [I.routeMean_eq_list_sum (by decide)]
  simp [hμ, arcList_cons_cons, arcList_singleton]; norm_num

private noncomputable def counterexampleSuperaddInstance : StopInstance (Fin 4) where
  source := 0
  sink := 3
  source_ne_sink := by decide
  profit k := if k = 1 then 100 else if k = 2 then 1 else 0
  profit_nonneg k _ _ := by split_ifs <;> norm_num
  μ u v := |(u.1 : ℝ) - (v.1 : ℝ)|
  σSq u v := if u ≠ v ∧ (u = 2 ∨ v = 2) then 1 else 0
  Tmax := 2
  α := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 3 2) 2
  fleetSize := 1

/-- Counterexample showing sharpness of the hypothesis `1 / 2 ≤ I.α` for recourse
superadditivity: there exists a `Fin 4` instance satisfying both triangle inequalities with
`0 < I.α < 1 / 2` and a feasible route `r` whose recourse strictly exceeds the sum of the
recourses of its split subroutes. -/
theorem StopInstance.exists_not_superadditive_of_alpha_lt_half :
    ∃ (I : StopInstance (Fin 4)) (r q h : List (Fin 4)),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 0 < I.α ∧ I.α < 1 / 2 ∧
        I.IsFeasibleRoute r ∧ I.IsCustomerPath q ∧ I.IsCustomerPath h ∧
        Digraph.pathInterior r = q ++ h ∧
        I.routeRecourse (I.routeOfCustomerPath q) +
          I.routeRecourse (I.routeOfCustomerPath h) < I.routeRecourse r := by
  let I := counterexampleSuperaddInstance
  let r : List (Fin 4) := [0, 1, 2, 3]; let q : List (Fin 4) := [1]; let h : List (Fin 4) := [2]
  have hμ : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]; intro i j k _ _ _
    simpa [I, counterexampleSuperaddInstance] using abs_sub_le (i.1 : ℝ) (j.1 : ℝ) (k.1 : ℝ)
  have hσ : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]; intro i j k hij hjk hik
    by_cases hi2 : i = 2
    · subst hi2; simp [I, counterexampleSuperaddInstance, hij, hik]
    · by_cases hk2 : k = 2
      · subst hk2; simp [I, counterexampleSuperaddInstance, hjk, hik]
      · simp [I, counterexampleSuperaddInstance, hi2, hk2]
  have hα_pos : 0 < I.α :=
    TauCeti.Probability.cdf_gaussianReal_pos 3 (by norm_num : (2 : ℝ≥0) ≠ 0) 2
  have hα_lt : I.α < 1 / 2 := not_le.mp (by
    change ¬ (1 / 2 ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 3 2) 2)
    rw [half_le_cdf_gaussianReal_iff]; norm_num)
  have hr_route : I.IsRoute r := by
    rw [I.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    exact ⟨by decide, by decide, rfl, rfl⟩
  have hq_cp : I.IsCustomerPath q := by
    rw [I.isCustomerPath_iff, isDirectedPath_stopDigraph_iff]
    exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩
  have hh_cp : I.IsCustomerPath h := by
    rw [I.isCustomerPath_iff, isDirectedPath_stopDigraph_iff]
    exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩
  have hsplit : Digraph.pathInterior r = q ++ h := by rw [Digraph.pathInterior_def]; decide
  have hmean_r : I.routeMean r = 3 := fin4_mean_abs_0123 I fun _ _ ↦ rfl
  have hvar_r : I.routeVar r = 2 := by
    rw [I.routeVar_eq_list_sum hr_route.nodup]
    simp [r, I, counterexampleSuperaddInstance, arcList_cons_cons, arcList_singleton]; norm_num
  have hrel_r : I.routeReliability r = I.α := by
    rw [I.routeReliability_eq_cdf_gaussianReal, hmean_r, hvar_r]; rfl
  have hr_feas : I.IsFeasibleRoute r := (I.isFeasibleRoute_iff).mpr ⟨hr_route, hrel_r.symm.le⟩
  have hrq_eq : I.routeOfCustomerPath q = [0, 1, 3] := by rw [I.routeOfCustomerPath_def]; decide
  have hrh_eq : I.routeOfCustomerPath h = [0, 2, 3] := by rw [I.routeOfCustomerPath_def]; decide
  have hmean_q : I.routeMean (I.routeOfCustomerPath q) = 3 := by
    rw [hrq_eq]; exact fin4_mean_abs_013 I fun _ _ ↦ rfl
  have hvar_q : I.routeVar (I.routeOfCustomerPath q) = 0 := by
    rw [hrq_eq, I.routeVar_eq_list_sum (by decide)]
    simp [I, counterexampleSuperaddInstance, arcList_cons_cons, arcList_singleton]
  have hrel_q : I.routeReliability (I.routeOfCustomerPath q) = 0 := by
    rw [I.routeReliability_eq_of_var_eq_zero hvar_q, hmean_q]
    split_ifs with hle
    · dsimp [I, counterexampleSuperaddInstance] at hle; norm_num at hle
    · rfl
  have hmean_h : I.routeMean (I.routeOfCustomerPath h) = 3 := by
    rw [hrh_eq, I.routeMean_eq_list_sum (by decide)]
    simp [I, counterexampleSuperaddInstance, arcList_cons_cons, arcList_singleton]; norm_num
  have hvar_h : I.routeVar (I.routeOfCustomerPath h) = 2 := by
    rw [hrh_eq, I.routeVar_eq_list_sum (by decide)]
    simp [I, counterexampleSuperaddInstance, arcList_cons_cons, arcList_singleton]; norm_num
  have hrel_h : I.routeReliability (I.routeOfCustomerPath h) = I.α := by
    rw [I.routeReliability_eq_cdf_gaussianReal, hmean_h, hvar_h]; rfl
  have hcf_r : I.customerFinset r = {1, 2} := fin4_customerFinset_0123 I rfl rfl
  have hcf_h : I.customerFinset (I.routeOfCustomerPath h) = {2} := by
    rw [I.customerFinset_isRoute (I.isRoute_routeOfCustomerPath hh_cp),
      I.pathInterior_routeOfCustomerPath, nodeFinset_def]; decide
  have hrec_q : I.routeRecourse (I.routeOfCustomerPath q) = 0 := by
    rw [I.routeRecourse_def, hrel_q, zero_mul]
  have hrec_h : I.routeRecourse (I.routeOfCustomerPath h) = I.α := by
    rw [I.routeRecourse_def, hrel_h, hcf_h, Finset.sum_singleton]
    simp [I, counterexampleSuperaddInstance]
  have hrec_r : I.routeRecourse r = 101 * I.α := by
    rw [I.routeRecourse_def, hrel_r, hcf_r, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    simp [I, counterexampleSuperaddInstance]; ring
  refine ⟨I, r, q, h, hμ, hσ, hα_pos, hα_lt, hr_feas, hq_cp, hh_cp, hsplit, ?_⟩
  rw [hrec_q, hrec_h, hrec_r]; linarith

/-- Corollary of `StopInstance.exists_not_superadditive_of_alpha_lt_half` directly refuting
`StopInstance.IsSuperadditive` on `Fin 4` when `0 < I.α < 1 / 2`. -/
theorem StopInstance.exists_not_isSuperadditive_of_alpha_lt_half :
    ∃ I : StopInstance (Fin 4),
      I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ 0 < I.α ∧ I.α < 1 / 2 ∧ ¬ I.IsSuperadditive := by
  obtain ⟨I, r, q, h, hμ, hσ, hα_pos, hα_lt, hr, hq, hh, hsplit, hlt⟩ :=
    StopInstance.exists_not_superadditive_of_alpha_lt_half
  refine ⟨I, hμ, hσ, hα_pos, hα_lt, fun hsup ↦ ?_⟩
  have hle := hsup r hr q h hq hh hsplit; linarith

private noncomputable def counterexampleStrictSubsetInstance : StopInstance (Fin 4) where
  source := 0
  sink := 3
  source_ne_sink := by decide
  profit k := if k = 2 then 10 else 1
  profit_nonneg _ _ _ := by split_ifs <;> norm_num
  μ u v := |(u.1 : ℝ) - (v.1 : ℝ)|
  σSq u v := if u = v then 0 else 1
  Tmax := 3
  α := 1 / 2
  fleetSize := 1

/-- Counterexample showing that `I.setRecourseUB S` need not bound `I.routeRecourse r` when `S` is
a strict subset of `I.customerFinset r`, even under `1 / 2 ≤ I.α`, both triangle inequalities,
and route feasibility. -/
theorem StopInstance.exists_setRecourseUB_lt_routeRecourse_of_strict_subset :
    ∃ (I : StopInstance (Fin 4)) (r : List (Fin 4)) (S : Finset (Fin 4)),
      1 / 2 ≤ I.α ∧ I.MeanTriangleIneq ∧ I.VarTriangleIneq ∧ I.IsFeasibleRoute r ∧
        S ⊂ I.customerFinset r ∧ I.setRecourseUB S < I.routeRecourse r := by
  let I := counterexampleStrictSubsetInstance
  let r : List (Fin 4) := [0, 1, 2, 3]; let S : Finset (Fin 4) := {1}
  have hα : 1 / 2 ≤ I.α := le_rfl
  have hμ : I.MeanTriangleIneq := by
    rw [I.meanTriangleIneq_def]; intro i j k _ _ _
    simpa [I, counterexampleStrictSubsetInstance] using abs_sub_le (i.1 : ℝ) (j.1 : ℝ) (k.1 : ℝ)
  have hσ : I.VarTriangleIneq := by
    rw [I.varTriangleIneq_def]; intro i j k hij hjk hik
    simp [I, counterexampleStrictSubsetInstance, hij, hjk, hik]
  have hr_route : I.IsRoute r := by
    rw [I.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    exact ⟨by decide, by decide, rfl, rfl⟩
  have hmean_r : I.routeMean r = 3 := fin4_mean_abs_0123 I fun _ _ ↦ rfl
  have hvar_r : I.routeVar r = 3 := by
    rw [I.routeVar_eq_list_sum hr_route.nodup]
    simp [r, I, counterexampleStrictSubsetInstance, arcList_cons_cons, arcList_singleton]
    norm_num
  have hrel_r : I.routeReliability r = 1 / 2 := by
    rw [I.routeReliability_eq_cdf_gaussianReal, hmean_r, hvar_r]
    exact TauCeti.Probability.cdf_gaussianReal_self 3 (by norm_num : (3 : ℝ≥0) ≠ 0)
  have hr_feas : I.IsFeasibleRoute r := (I.isFeasibleRoute_iff).mpr ⟨hr_route, hrel_r.symm.le⟩
  have hcf_r : I.customerFinset r = {1, 2} := fin4_customerFinset_0123 I rfl rfl
  have hS_sub : S ⊂ I.customerFinset r := by rw [hcf_r]; decide
  have hr1 : I.routeOfCustomerPath ([1] : List (Fin 4)) = [0, 1, 3] := by
    rw [I.routeOfCustomerPath_def]; decide
  have hmean_1 : I.routeMean (I.routeOfCustomerPath [1]) = 3 := by
    rw [hr1]; exact fin4_mean_abs_013 I fun _ _ ↦ rfl
  have hvar_1 : I.routeVar (I.routeOfCustomerPath [1]) = 2 := by
    rw [hr1, I.routeVar_eq_list_sum (by decide)]
    simp [I, counterexampleStrictSubsetInstance, arcList_cons_cons, arcList_singleton]; norm_num
  have hrel_1 : I.singleCustomerReliability 1 = 1 / 2 := by
    rw [I.singleCustomerReliability_def, I.routeReliability_eq_cdf_gaussianReal, hmean_1, hvar_1]
    exact TauCeti.Probability.cdf_gaussianReal_self 3 (by norm_num : (2 : ℝ≥0) ≠ 0)
  have hub_eq : I.setRecourseUB S = 1 / 2 := by
    rw [I.setRecourseUB_def, Finset.sum_singleton, hrel_1]
    simp [I, counterexampleStrictSubsetInstance]
  have hrec_eq : I.routeRecourse r = 11 / 2 := by
    rw [I.routeRecourse_def, hrel_r, hcf_r, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    simp [I, counterexampleStrictSubsetInstance]; norm_num
  refine ⟨I, r, S, hα, hμ, hσ, hr_feas, hS_sub, ?_⟩
  rw [hub_eq, hrec_eq]; norm_num

end Counterexamples

end Papers.arxiv_2608_29119

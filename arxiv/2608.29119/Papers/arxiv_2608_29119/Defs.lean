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

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Combinatorics.Digraph.Basic
import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw

/-!
# Stochastic Team Orienteering Problem: Network, Routes, and Gaussian Travel Times

Foundational definitions for *The Stochastic Team Orienteering Problem* (`arXiv:2608.29119`):
complete loopless network (`stopDigraph`, `StopInstance`), customer/arc sets (`customers`,
`fullArcFinset`, `customerArcFinset`), paths/routes (`arcList`, `arcFinset`, `nodeFinset`,
`customerFinset`, `routeCustomerArcFinset`, `IsCustomerPath`, `IsRoute`, `emptyRoute`,
`IsNonEmptyRoute`, `routeOfCustomerPath`, `PerformsPath`, `firstCustomer?`), Gaussian laws
(`arcTravelMeasure`, `arcTravelTime`, `routeTravelTime`, `routeMean`, `routeVar`,
`hasLaw_routeTravelTime`), reliability/recourse (`routeReliability`, `half_le_cdf_gaussianReal_iff`,
`cdf_gaussianReal_antitone`, `IsFeasibleRoute`, `routeRecourse`, `solutionRecourse`,
`singleCustomerReliability`, `setRecourseUB`), and triangle inequalities (`MeanTriangleIneq`,
`VarTriangleIneq`, `isFeasibleRoute_routeOfCustomerPath_of_infix`).

## Main declarations

- `Papers.arxiv_2608_29119.stopDigraph`, `Papers.arxiv_2608_29119.StopInstance`,
  `Papers.arxiv_2608_29119.arcList`, `Papers.arxiv_2608_29119.arcFinset`,
  `Papers.arxiv_2608_29119.nodeFinset`, `Papers.arxiv_2608_29119.fullArcFinset`,
  `Papers.arxiv_2608_29119.firstCustomer?`, `Papers.arxiv_2608_29119.StopInstance.IsRoute`,
  `Papers.arxiv_2608_29119.StopInstance.IsCustomerPath`,
  `Papers.arxiv_2608_29119.StopInstance.routeOfCustomerPath`,
  `Papers.arxiv_2608_29119.StopInstance.PerformsPath`,
  `Papers.arxiv_2608_29119.StopInstance.arcTravelMeasure`,
  `Papers.arxiv_2608_29119.StopInstance.hasLaw_routeTravelTime`,
  `Papers.arxiv_2608_29119.StopInstance.routeReliability`,
  `Papers.arxiv_2608_29119.StopInstance.singleCustomerReliability`,
  `Papers.arxiv_2608_29119.StopInstance.setRecourseUB`,
  `Papers.arxiv_2608_29119.half_le_cdf_gaussianReal_iff`,
  `Papers.arxiv_2608_29119.cdf_gaussianReal_antitone`,
  `Papers.arxiv_2608_29119.StopInstance.routeRecourse`,
  `Papers.arxiv_2608_29119.StopInstance.solutionRecourse`,
  `Papers.arxiv_2608_29119.StopInstance.MeanTriangleIneq`,
  `Papers.arxiv_2608_29119.StopInstance.VarTriangleIneq`,
  `Papers.arxiv_2608_29119.StopInstance.isFeasibleRoute_routeOfCustomerPath_of_infix`

## Source correspondence

`main.tex` (`\label{sec:problem}`, `\eqref{route_recourse}`, `\eqref{eq:set-ub}`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2608_29119

/-! ### Section 1: STOP Network Graph and Instance Structure -/

section Network

/-- The complete loopless directed graph on `V`, with an arc `(u, v)` iff `u ≠ v`. -/
def stopDigraph (V : Type*) : Digraph V := (⊤ : Digraph V).loopless
lemma stopDigraph_def (V : Type*) : stopDigraph V = (⊤ : Digraph V).loopless := by rfl
@[simp, grind =] theorem stopDigraph_adj {V : Type*} (u v : V) :
    (stopDigraph V).Adj u v ↔ u ≠ v := by simp [stopDigraph_def]

/-- Characterization of directed paths in `stopDigraph V` as nonempty duplicate-free lists. -/
theorem isDirectedPath_stopDigraph_iff {V : Type*} {P : List V} :
    (stopDigraph V).IsDirectedPath P ↔ P ≠ [] ∧ P.Nodup := by
  rw [Digraph.isDirectedPath_iff]
  refine ⟨fun ⟨hne, hnd, _⟩ ↦ ⟨hne, hnd⟩, fun ⟨hne, hnd⟩ ↦ ⟨hne, hnd, ?_⟩⟩
  rw [List.isChain_iff_getElem]; intro i hi; rw [stopDigraph_adj]
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  exact fun heq ↦ absurd (congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨i + 1, hi⟩ heq)) (by dsimp; omega)

/-- Characterization of `u`-to-`v` directed paths in `stopDigraph V`. -/
theorem isDirectedPathFromTo_stopDigraph_iff {V : Type*} {P : List V} {u v : V} :
    (stopDigraph V).IsDirectedPathFromTo P u v ↔
      P ≠ [] ∧ P.Nodup ∧ P.head? = some u ∧ P.getLast? = some v := by
  rw [Digraph.isDirectedPathFromTo_iff, isDirectedPath_stopDigraph_iff, and_assoc]

/-- An instance of the Stochastic Team Orienteering Problem (STOP) on vertex type `V`. -/
@[ext] structure StopInstance (V : Type*) where
  /-- Source (initial depot) vertex. -/
  source : V
  /-- Sink (destination) vertex. -/
  sink : V
  /-- Distinctness of the source and sink vertices. -/
  source_ne_sink : source ≠ sink
  /-- Deterministic profit collected at each vertex. -/
  profit : V → ℝ
  /-- Nonnegativity of customer profits outside `source` and `sink`. -/
  profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k
  /-- Expected travel time $\mu_{ij}$ on arc `(i, j)`. -/
  μ : V → V → ℝ
  /-- Travel-time variance $\sigma^2_{ij}$ on arc `(i, j)`. -/
  σSq : V → V → ℝ≥0
  /-- Deterministic route time budget $T_{\max}$. -/
  Tmax : ℝ
  /-- Route reliability probability threshold $\alpha$. -/
  α : ℝ
  /-- Number $m$ of available routes in the fleet. -/
  fleetSize : ℕ

/-- The set of directed arcs `(u, v)` with `u ≠ v` in `stopDigraph V`. -/
def fullArcFinset (V : Type*) [Fintype V] [DecidableEq V] : Finset (V × V) :=
  Finset.univ.filter fun e ↦ e.1 ≠ e.2
lemma fullArcFinset_def (V : Type*) [Fintype V] [DecidableEq V] :
    fullArcFinset V = Finset.univ.filter fun e ↦ e.1 ≠ e.2 := by rfl

section FiniteSets
variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp, grind =] theorem mem_fullArcFinset_iff {e : V × V} :
    e ∈ fullArcFinset V ↔ e.1 ≠ e.2 := by simp [fullArcFinset_def]

/-- The customer vertex set `V \ {source, sink}` of a finite STOP instance. -/
def StopInstance.customers (I : StopInstance V) : Finset V := Finset.univ \ {I.source, I.sink}
lemma StopInstance.customers_def (I : StopInstance V) :
    I.customers = Finset.univ \ {I.source, I.sink} := by rfl
@[simp, grind =] theorem StopInstance.mem_customers_iff (I : StopInstance V) {k : V} :
    k ∈ I.customers ↔ k ≠ I.source ∧ k ≠ I.sink := by simp [customers_def]

/-- The set of directed customer arcs not incident to `source` or `sink`. -/
def StopInstance.customerArcFinset (I : StopInstance V) : Finset (V × V) :=
  (fullArcFinset V).filter fun e ↦ e.1 ≠ I.source ∧ e.1 ≠ I.sink ∧ e.2 ≠ I.source ∧ e.2 ≠ I.sink
lemma StopInstance.customerArcFinset_def (I : StopInstance V) :
    I.customerArcFinset = (fullArcFinset V).filter fun e ↦
      e.1 ≠ I.source ∧ e.1 ≠ I.sink ∧ e.2 ≠ I.source ∧ e.2 ≠ I.sink := by rfl
@[simp, grind =] theorem StopInstance.mem_customerArcFinset_iff (I : StopInstance V)
    {e : V × V} : e ∈ I.customerArcFinset ↔
      e.1 ≠ e.2 ∧ e.1 ≠ I.source ∧ e.1 ≠ I.sink ∧ e.2 ≠ I.source ∧ e.2 ≠ I.sink := by
  simp [customerArcFinset_def]
end FiniteSets
end Network

/-! ### Section 2: Arc Lists, Paths, Customer Paths, and Routes -/

section PathsAndRoutes
variable {V : Type*}

/-- The list of consecutive directed arcs traversed by a vertex list. -/
def arcList : List V → List (V × V)
  | [] | [_] => []
  | u :: v :: xs => (u, v) :: arcList (v :: xs)
@[simp, grind =] theorem arcList_nil : arcList ([] : List V) = [] := by rfl
@[simp, grind =] theorem arcList_singleton (v : V) : arcList [v] = [] := by rfl
@[simp, grind =] theorem arcList_cons_cons (u v : V) (xs : List V) :
    arcList (u :: v :: xs) = (u, v) :: arcList (v :: xs) := by rfl
@[simp] theorem arcList_length (w : List V) : (arcList w).length = w.length - 1 := by
  match w with | [] | [_] => rfl | _ :: v :: xs => simpa using arcList_length (v :: xs)

theorem mem_of_mem_arcList {w : List V} {e : V × V} (he : e ∈ arcList w) : e.1 ∈ w ∧ e.2 ∈ w := by
  match w with
  | [] | [_] => simp at he
  | u :: v :: xs =>
    simp only [arcList_cons_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨by simp, by simp⟩
    · have h := mem_of_mem_arcList he'
      exact ⟨List.mem_cons_of_mem u h.1, List.mem_cons_of_mem u h.2⟩

theorem arcList_nodup_of_nodup {w : List V} (hnd : w.Nodup) : (arcList w).Nodup := by
  match w with
  | [] | [_] => simp
  | u :: v :: xs =>
    rw [arcList_cons_cons, List.nodup_cons]
    exact ⟨fun hm ↦ (List.nodup_cons.mp hnd).1 (mem_of_mem_arcList hm).1,
      arcList_nodup_of_nodup hnd.of_cons⟩

theorem arcList_append {p q : List V} (hp : p ≠ []) (hq : q ≠ []) :
    arcList (p ++ q) = arcList p ++ [(p.getLast hp, q.head hq)] ++ arcList q := by
  match p with
  | [] => exact absurd rfl hp
  | [u] => cases q with | nil => exact absurd rfl hq | cons _ _ => simp
  | u :: v :: xs =>
    have hne : v :: xs ≠ [] := List.cons_ne_nil v xs
    have hcons : (v :: xs) ++ q = v :: (xs ++ q) := by rfl
    rw [List.cons_append, show arcList (u :: ((v :: xs) ++ q)) =
      (u, v) :: arcList ((v :: xs) ++ q) from by rw [hcons, arcList_cons_cons, ← hcons],
      arcList_append hne hq, arcList_cons_cons, List.getLast_cons hne]
    simp [List.cons_append]

theorem arcList_infix_of_infix {w₁ w₂ : List V} (h : w₁ <:+: w₂) : arcList w₁ <:+: arcList w₂ := by
  obtain ⟨A, B, rfl⟩ := h
  by_cases hw₁ : w₁ = []
  · subst hw₁; simp
  · have hr : arcList w₁ <:+: arcList (w₁ ++ B) := by
      by_cases hB : B = []
      · subst hB; simp
      · rw [arcList_append hw₁ hB]
        exact ⟨[], [(w₁.getLast hw₁, B.head hB)] ++ arcList B, by simp⟩
    by_cases hA : A = []
    · subst hA; simpa using hr
    · have hne := List.append_ne_nil_of_left_ne_nil hw₁ B
      rw [List.append_assoc, arcList_append hA hne]
      exact hr.trans ⟨arcList A ++ [(A.getLast hA, (w₁ ++ B).head hne)], [], by simp⟩

/-- The finset of directed arcs composing a vertex list `w`. -/
def arcFinset [DecidableEq V] (w : List V) : Finset (V × V) := (arcList w).toFinset
lemma arcFinset_def [DecidableEq V] (w : List V) : arcFinset w = (arcList w).toFinset := by rfl
@[simp, grind =] theorem mem_arcFinset_iff [DecidableEq V] {w : List V} {e : V × V} :
    e ∈ arcFinset w ↔ e ∈ arcList w := by simp [arcFinset_def]
@[simp, grind =] theorem arcFinset_nil [DecidableEq V] : arcFinset ([] : List V) = ∅ := by rfl
@[simp, grind =] theorem arcFinset_singleton [DecidableEq V] (v : V) : arcFinset [v] = ∅ := by rfl
@[simp, grind =] theorem arcFinset_cons_cons [DecidableEq V] (u v : V) (xs : List V) :
    arcFinset (u :: v :: xs) = insert (u, v) (arcFinset (v :: xs)) := by simp [arcFinset_def]
theorem arcFinset_card_of_nodup [DecidableEq V] {w : List V} (hnd : w.Nodup) :
    (arcFinset w).card = w.length - 1 := by
  rw [arcFinset_def, List.toFinset_card_of_nodup (arcList_nodup_of_nodup hnd), arcList_length]
theorem arcFinset_subset_fullArcFinset [Fintype V] [DecidableEq V] {w : List V} (hnd : w.Nodup) :
    arcFinset w ⊆ fullArcFinset V := by
  intro e he; rw [mem_arcFinset_iff] at he; rw [mem_fullArcFinset_iff]
  induction w with
  | nil => simp at he
  | cons u t ih => cases t with
    | nil => simp at he
    | cons v xs =>
      rw [arcList_cons_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · dsimp only; exact fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      · exact ih hnd.of_cons he'
theorem arcFinset_infix_subset [DecidableEq V] {w₁ w₂ : List V} (h : w₁ <:+: w₂) :
    arcFinset w₁ ⊆ arcFinset w₂ := fun _ he ↦
  mem_arcFinset_iff.mpr ((arcList_infix_of_infix h).subset (mem_arcFinset_iff.mp he))
theorem sum_arcFinset_eq_list_sum {M : Type*} [AddCommMonoid M] [DecidableEq V] {w : List V}
    (hnd : w.Nodup) (f : V × V → M) : ∑ e ∈ arcFinset w, f e = ((arcList w).map f).sum := by
  rw [arcFinset_def, List.sum_toFinset _ (arcList_nodup_of_nodup hnd)]

/-- The finset of vertices `N(w)` occurring in `w`. -/
def nodeFinset [DecidableEq V] (w : List V) : Finset V := w.toFinset
lemma nodeFinset_def [DecidableEq V] (w : List V) : nodeFinset w = w.toFinset := by rfl
@[simp, grind =] theorem mem_nodeFinset_iff [DecidableEq V] {w : List V} {k : V} :
    k ∈ nodeFinset w ↔ k ∈ w := by simp [nodeFinset_def]

/-- The finset of customer vertices $\hat{N}(w)$ in `w`, excluding `source` and `sink`. -/
def StopInstance.customerFinset [DecidableEq V] (I : StopInstance V) (w : List V) : Finset V :=
  w.toFinset \ {I.source, I.sink}
lemma StopInstance.customerFinset_def [DecidableEq V] (I : StopInstance V) (w : List V) :
    I.customerFinset w = w.toFinset \ {I.source, I.sink} := by rfl
@[simp, grind =] theorem StopInstance.mem_customerFinset_iff [DecidableEq V] (I : StopInstance V)
    {w : List V} {k : V} : k ∈ I.customerFinset w ↔ k ∈ w ∧ k ≠ I.source ∧ k ≠ I.sink := by
  simp [customerFinset_def]
theorem StopInstance.customerFinset_subset_customers [Fintype V] [DecidableEq V]
    (I : StopInstance V) (w : List V) : I.customerFinset w ⊆ I.customers := fun _ hk ↦
  I.mem_customers_iff.mpr (I.mem_customerFinset_iff.mp hk).2

/-- The finset $\hat{A}(w)$ of arcs in `w` not incident to `source` or `sink`. -/
def StopInstance.routeCustomerArcFinset [DecidableEq V] (I : StopInstance V) (w : List V) :
    Finset (V × V) :=
  (arcFinset w).filter fun e ↦ e.1 ≠ I.source ∧ e.1 ≠ I.sink ∧ e.2 ≠ I.source ∧ e.2 ≠ I.sink
lemma StopInstance.routeCustomerArcFinset_def [DecidableEq V] (I : StopInstance V) (w : List V) :
    I.routeCustomerArcFinset w = (arcFinset w).filter fun e ↦
      e.1 ≠ I.source ∧ e.1 ≠ I.sink ∧ e.2 ≠ I.source ∧ e.2 ≠ I.sink := by rfl
@[simp, grind =] theorem StopInstance.mem_routeCustomerArcFinset_iff [DecidableEq V]
    (I : StopInstance V) {w : List V} {e : V × V} :
    e ∈ I.routeCustomerArcFinset w ↔
      e ∈ arcList w ∧ e.1 ≠ I.source ∧ e.1 ≠ I.sink ∧ e.2 ≠ I.source ∧ e.2 ≠ I.sink := by
  simp [routeCustomerArcFinset_def]

/-- A customers path is a directed path in `stopDigraph V` avoiding `source` and `sink`. -/
def StopInstance.IsCustomerPath (I : StopInstance V) (w : List V) : Prop :=
  (stopDigraph V).IsDirectedPath w ∧ I.source ∉ w ∧ I.sink ∉ w
lemma StopInstance.isCustomerPath_def (I : StopInstance V) (w : List V) :
    I.IsCustomerPath w = ((stopDigraph V).IsDirectedPath w ∧ I.source ∉ w ∧ I.sink ∉ w) := by rfl
@[simp, grind =] theorem StopInstance.isCustomerPath_iff (I : StopInstance V) {w : List V} :
    I.IsCustomerPath w ↔ (stopDigraph V).IsDirectedPath w ∧ I.source ∉ w ∧ I.sink ∉ w := by rfl
theorem StopInstance.IsCustomerPath.customerFinset_eq [DecidableEq V] {I : StopInstance V}
    {w : List V} (hw : I.IsCustomerPath w) : I.customerFinset w = nodeFinset w := by
  ext k; simp only [StopInstance.mem_customerFinset_iff, mem_nodeFinset_iff]
  exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, fun h ↦ hw.2.1 (h ▸ hk), fun h ↦ hw.2.2 (h ▸ hk)⟩⟩
theorem StopInstance.IsCustomerPath.of_infix {I : StopInstance V} {u w : List V}
    (hw : I.IsCustomerPath w) (hu : u ≠ []) (hinf : u <:+: w) : I.IsCustomerPath u :=
  ⟨isDirectedPath_stopDigraph_iff.mpr ⟨hu, hw.1.nodup.sublist hinf.sublist⟩,
    fun h ↦ hw.2.1 (hinf.subset h), fun h ↦ hw.2.2 (hinf.subset h)⟩

/-- A route in `I` is a directed path in `stopDigraph V` from `I.source` to `I.sink`. -/
def StopInstance.IsRoute (I : StopInstance V) (r : List V) : Prop :=
  (stopDigraph V).IsDirectedPathFromTo r I.source I.sink
lemma StopInstance.isRoute_def (I : StopInstance V) (r : List V) :
    I.IsRoute r = (stopDigraph V).IsDirectedPathFromTo r I.source I.sink := by rfl
@[simp, grind =] theorem StopInstance.isRoute_iff (I : StopInstance V) {r : List V} :
    I.IsRoute r ↔ (stopDigraph V).IsDirectedPathFromTo r I.source I.sink := by rfl
theorem StopInstance.IsRoute.two_le_length {I : StopInstance V} {r : List V} (hr : I.IsRoute r) :
    2 ≤ r.length := by
  cases r with
  | nil => exact absurd rfl hr.isDirectedPath.ne_nil
  | cons a t => cases t with
    | nil => exact absurd ((by simpa using hr.head?_eq : a = I.source).symm.trans
        (by simpa using hr.getLast?_eq)) I.source_ne_sink
    | cons _ _ => simp
theorem StopInstance.IsRoute.eq_cons_pathInterior_concat {I : StopInstance V} {r : List V}
    (hr : I.IsRoute r) : r = [I.source] ++ Digraph.pathInterior r ++ [I.sink] := by
  cases r with
  | nil => exact absurd rfl hr.isDirectedPath.ne_nil
  | cons a t =>
    obtain rfl : a = I.source := by simpa using hr.head?_eq
    cases t with
    | nil => have := hr.two_le_length; simp at this
    | cons b bs =>
      have hlast : (b :: bs).getLast (List.cons_ne_nil _ _) = I.sink := by
        simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast] using hr.getLast?_eq
      rw [Digraph.pathInterior_def, List.tail_cons, List.singleton_append, List.cons_append,
        ← hlast, List.dropLast_append_getLast]

/-- The empty route `[I.source, I.sink]` serving no customers. -/
def StopInstance.emptyRoute (I : StopInstance V) : List V := [I.source, I.sink]
lemma StopInstance.emptyRoute_def (I : StopInstance V) : I.emptyRoute = [I.source, I.sink] := by rfl
theorem StopInstance.isRoute_emptyRoute (I : StopInstance V) : I.IsRoute I.emptyRoute := by
  rw [isRoute_def, isDirectedPathFromTo_stopDigraph_iff, emptyRoute_def]; simp [I.source_ne_sink]

/-- A non-empty route visits at least one customer (`2 < r.length`). -/
def StopInstance.IsNonEmptyRoute (I : StopInstance V) (r : List V) : Prop :=
  I.IsRoute r ∧ 2 < r.length
lemma StopInstance.isNonEmptyRoute_def (I : StopInstance V) (r : List V) :
    I.IsNonEmptyRoute r = (I.IsRoute r ∧ 2 < r.length) := by rfl
@[simp, grind =] theorem StopInstance.isNonEmptyRoute_iff (I : StopInstance V) {r : List V} :
    I.IsNonEmptyRoute r ↔ I.IsRoute r ∧ 2 < r.length := by rfl
theorem StopInstance.isNonEmptyRoute_iff_pathInterior_ne_nil (I : StopInstance V) {r : List V} :
    I.IsNonEmptyRoute r ↔ I.IsRoute r ∧ Digraph.pathInterior r ≠ [] := by
  refine ⟨fun ⟨hr, hlen⟩ ↦ ⟨hr, fun heq ↦ ?_⟩, fun ⟨hr, hne⟩ ↦ ⟨hr, ?_⟩⟩
  · have := hr.eq_cons_pathInterior_concat; rw [heq, List.append_nil] at this; simp_all
  · have hpos := List.length_pos_iff.mpr hne
    have hlen : r.length = 1 + (Digraph.pathInterior r).length + 1 := by
      conv_lhs => rw [hr.eq_cons_pathInterior_concat]
      simp; omega
    omega

/-- The route `r_w = [I.source] ++ w ++ [I.sink]` performing a customers path `w`. -/
def StopInstance.routeOfCustomerPath (I : StopInstance V) (w : List V) : List V :=
  [I.source] ++ w ++ [I.sink]
lemma StopInstance.routeOfCustomerPath_def (I : StopInstance V) (w : List V) :
    I.routeOfCustomerPath w = [I.source] ++ w ++ [I.sink] := by rfl
@[simp] theorem StopInstance.pathInterior_routeOfCustomerPath (I : StopInstance V) (w : List V) :
    Digraph.pathInterior (I.routeOfCustomerPath w) = w := by
  simp [routeOfCustomerPath_def, Digraph.pathInterior_def]
theorem StopInstance.routeOfCustomerPath_pathInterior {I : StopInstance V} {r : List V}
    (hr : I.IsRoute r) : I.routeOfCustomerPath (Digraph.pathInterior r) = r :=
  hr.eq_cons_pathInterior_concat.symm
theorem StopInstance.isNonEmptyRoute_routeOfCustomerPath {I : StopInstance V} {w : List V}
    (hw : I.IsCustomerPath w) : I.IsNonEmptyRoute (I.routeOfCustomerPath w) := by
  rw [isNonEmptyRoute_iff, isRoute_def, isDirectedPathFromTo_stopDigraph_iff,
    routeOfCustomerPath_def]
  have hnd : ([I.source] ++ w ++ [I.sink]).Nodup := by
    rw [List.append_assoc, List.singleton_append, List.nodup_cons]
    refine ⟨fun h ↦ ?_, List.nodup_append.mpr ⟨hw.1.nodup, List.nodup_singleton _, ?_⟩⟩
    · simp only [List.mem_append, List.mem_singleton] at h; exact h.elim hw.2.1 I.source_ne_sink
    · intro x hx y hy heq; subst heq; simp only [List.mem_singleton] at hy; exact hw.2.2 (hy ▸ hx)
  refine ⟨⟨by simp, hnd, by simp, List.getLast?_concat ..⟩, ?_⟩
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw.1.ne_nil; simp; omega
theorem StopInstance.isRoute_routeOfCustomerPath {I : StopInstance V} {w : List V}
    (hw : I.IsCustomerPath w) : I.IsRoute (I.routeOfCustomerPath w) :=
  (I.isNonEmptyRoute_routeOfCustomerPath hw).1
theorem StopInstance.customerFinset_isRoute [DecidableEq V] {I : StopInstance V} {r : List V}
    (hr : I.IsRoute r) : I.customerFinset r = nodeFinset (Digraph.pathInterior r) := by
  ext k; rw [mem_customerFinset_iff, mem_nodeFinset_iff,
    Digraph.mem_pathInterior_iff hr.isDirectedPath.nodup hr.head?_eq hr.getLast?_eq]

/-- A route `r` performs a customers path `w` if `w` appears consecutively in `r`. -/
def StopInstance.PerformsPath (I : StopInstance V) (r w : List V) : Prop :=
  I.IsRoute r ∧ I.IsCustomerPath w ∧ w <:+: r
lemma StopInstance.performsPath_def (I : StopInstance V) (r w : List V) :
    I.PerformsPath r w = (I.IsRoute r ∧ I.IsCustomerPath w ∧ w <:+: r) := by rfl
@[simp, grind =] theorem StopInstance.performsPath_iff (I : StopInstance V) {r w : List V} :
    I.PerformsPath r w ↔ I.IsRoute r ∧ I.IsCustomerPath w ∧ w <:+: r := by rfl
theorem StopInstance.performsPath_iff_infix_pathInterior {I : StopInstance V} {r w : List V}
    (hr : I.IsRoute r) (hw : I.IsCustomerPath w) :
    I.PerformsPath r w ↔ w <:+: Digraph.pathInterior r := by
  rw [performsPath_iff]
  refine ⟨fun ⟨_, _, A, B, hAB⟩ ↦ ?_, fun ⟨A, B, hAB⟩ ↦ ⟨hr, hw, [I.source] ++ A,
    B ++ [I.sink], by rw [hr.eq_cons_pathInterior_concat, ← hAB]; simp [List.append_assoc]⟩⟩
  have hA : A ≠ [] := fun h0 ↦ by
    subst h0; exact hw.2.1 (List.mem_of_head? (by simpa [← hAB, hw.1.ne_nil] using hr.head?_eq))
  have hB : B ≠ [] := fun h0 ↦ by
    subst h0
    exact hw.2.2 (List.mem_of_getLast? (by simpa [← hAB, hw.1.ne_nil] using hr.getLast?_eq))
  have hsplit : A = I.source :: A.tail := by cases A with
    | nil => exact absurd rfl hA
    | cons a _ => obtain rfl : a = I.source := by simpa [← hAB, List.append_assoc] using hr.head?_eq
                  rfl
  have hsplitB : B = B.dropLast ++ [I.sink] := by
    have hlast : B.getLast hB = I.sink := by
      have := hr.getLast?_eq
      rw [← hAB, List.getLast?_append_of_ne_nil _ hB, List.getLast?_eq_some_getLast hB] at this
      exact Option.some.inj this
    rw [← hlast]; exact (List.dropLast_append_getLast hB).symm
  refine ⟨A.tail, B.dropLast, ?_⟩
  have h1 : [I.source] ++ (A.tail ++ w ++ B.dropLast) ++ [I.sink] =
      [I.source] ++ Digraph.pathInterior r ++ [I.sink] := by
    calc [I.source] ++ (A.tail ++ w ++ B.dropLast) ++ [I.sink]
      _ = (I.source :: A.tail) ++ w ++ (B.dropLast ++ [I.sink]) := by simp [List.append_assoc]
      _ = A ++ w ++ B := by rw [← hsplit, ← hsplitB]
      _ = r := hAB
      _ = [I.source] ++ Digraph.pathInterior r ++ [I.sink] := hr.eq_cons_pathInterior_concat
  exact List.append_cancel_left (List.append_cancel_right h1)

/-- The first customer visited by `r` (`none` for the empty route `[source, sink]`). -/
def firstCustomer? (r : List V) : Option V := (Digraph.pathInterior r).head?
lemma firstCustomer?_def (r : List V) : firstCustomer? r = (Digraph.pathInterior r).head? := by rfl
@[simp, grind =] theorem firstCustomer?_routeOfCustomerPath (I : StopInstance V) (w : List V) :
    firstCustomer? (I.routeOfCustomerPath w) = w.head? := by
  rw [firstCustomer?_def, I.pathInterior_routeOfCustomerPath]

end PathsAndRoutes

/-! ### Section 3: Gaussian Travel-Time Probability Space, Reliability, and Recourse -/

section ProbabilityAndReliability
variable {V : Type*}

/-- Product Gaussian probability measure on `(V × V) → ℝ` for independent arc travel times. -/
noncomputable def StopInstance.arcTravelMeasure [Fintype V] (I : StopInstance V) :
    Measure ((V × V) → ℝ) :=
  Measure.pi fun e : V × V ↦ ProbabilityTheory.gaussianReal (I.μ e.1 e.2) (I.σSq e.1 e.2)
lemma StopInstance.arcTravelMeasure_def [Fintype V] (I : StopInstance V) :
    I.arcTravelMeasure =
      Measure.pi fun e : V × V ↦ ProbabilityTheory.gaussianReal (I.μ e.1 e.2) (I.σSq e.1 e.2) := by
  rfl
/-- The product Gaussian travel-time measure `arcTravelMeasure` is a probability measure. -/
instance StopInstance.isProbabilityMeasure_arcTravelMeasure [Fintype V] (I : StopInstance V) :
    IsProbabilityMeasure I.arcTravelMeasure := by
  rw [StopInstance.arcTravelMeasure_def]; infer_instance

/-- The travel-time random variable $\xi_e$ on `(V × V) → ℝ`. -/
def arcTravelTime (e : V × V) (ω : (V × V) → ℝ) : ℝ := ω e
lemma arcTravelTime_def (e : V × V) (ω : (V × V) → ℝ) : arcTravelTime e ω = ω e := by rfl
@[simp, grind =] theorem arcTravelTime_apply (e : V × V) (ω : (V × V) → ℝ) :
    arcTravelTime e ω = ω e := by rfl
@[fun_prop] theorem measurable_arcTravelTime (e : V × V) : Measurable (arcTravelTime e) :=
  measurable_pi_apply e
theorem StopInstance.hasLaw_arcTravelTime [Fintype V] (I : StopInstance V) (e : V × V) :
    HasLaw (arcTravelTime e)
      (ProbabilityTheory.gaussianReal (I.μ e.1 e.2) (I.σSq e.1 e.2)) I.arcTravelMeasure := by
  rw [arcTravelMeasure_def]
  exact (measurePreserving_eval
    (fun p : V × V ↦ ProbabilityTheory.gaussianReal (I.μ p.1 p.2) (I.σSq p.1 p.2)) e).hasLaw
theorem StopInstance.iIndepFun_arcTravelTime [Fintype V] (I : StopInstance V) :
    iIndepFun (fun e : V × V ↦ arcTravelTime e) I.arcTravelMeasure := by
  rw [arcTravelMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- The uncertain travel time $\xi_r = \sum_{e \in A(r)} \xi_e$ along `r`. -/
def routeTravelTime [DecidableEq V] (r : List V) (ω : (V × V) → ℝ) : ℝ :=
  ∑ e ∈ arcFinset r, arcTravelTime e ω
lemma routeTravelTime_def [DecidableEq V] (r : List V) (ω : (V × V) → ℝ) :
    routeTravelTime r ω = ∑ e ∈ arcFinset r, arcTravelTime e ω := by rfl
@[simp, grind =] theorem routeTravelTime_apply [DecidableEq V] (r : List V) (ω : (V × V) → ℝ) :
    routeTravelTime r ω = ∑ e ∈ arcFinset r, ω e := by rfl

/-- Route expectation $\mu_r = \sum_{(i,j) \in A(r)} \mu_{ij}$. -/
def StopInstance.routeMean [DecidableEq V] (I : StopInstance V) (r : List V) : ℝ :=
  ∑ e ∈ arcFinset r, I.μ e.1 e.2
lemma StopInstance.routeMean_def [DecidableEq V] (I : StopInstance V) (r : List V) :
    I.routeMean r = ∑ e ∈ arcFinset r, I.μ e.1 e.2 := by rfl
theorem StopInstance.routeMean_eq_list_sum [DecidableEq V] (I : StopInstance V) {r : List V}
    (hnd : r.Nodup) : I.routeMean r = ((arcList r).map fun e ↦ I.μ e.1 e.2).sum := by
  rw [routeMean_def, sum_arcFinset_eq_list_sum hnd]
@[simp, grind =] theorem StopInstance.routeMean_pair [DecidableEq V] (I : StopInstance V)
    (u v : V) : I.routeMean [u, v] = I.μ u v := by simp [routeMean_def]

/-- Route variance $\sigma^2_r = \sum_{(i,j) \in A(r)} \sigma^2_{ij}$. -/
def StopInstance.routeVar [DecidableEq V] (I : StopInstance V) (r : List V) : ℝ≥0 :=
  ∑ e ∈ arcFinset r, I.σSq e.1 e.2
lemma StopInstance.routeVar_def [DecidableEq V] (I : StopInstance V) (r : List V) :
    I.routeVar r = ∑ e ∈ arcFinset r, I.σSq e.1 e.2 := by rfl
theorem StopInstance.routeVar_eq_list_sum [DecidableEq V] (I : StopInstance V) {r : List V}
    (hnd : r.Nodup) : I.routeVar r = ((arcList r).map fun e ↦ I.σSq e.1 e.2).sum := by
  rw [routeVar_def, sum_arcFinset_eq_list_sum hnd]
@[simp, grind =] theorem StopInstance.routeVar_pair [DecidableEq V] (I : StopInstance V)
    (u v : V) : I.routeVar [u, v] = I.σSq u v := by simp [routeVar_def]

/-- `routeTravelTime r` has Gaussian law `gaussianReal (I.routeMean r) (I.routeVar r)`. -/
theorem StopInstance.hasLaw_routeTravelTime [Fintype V] [DecidableEq V] (I : StopInstance V)
    (r : List V) : HasLaw (routeTravelTime r)
      (ProbabilityTheory.gaussianReal (I.routeMean r) (I.routeVar r)) I.arcTravelMeasure := by
  rw [routeMean_def, routeVar_def]
  exact PaperLib.ProbabilityTheory.iIndepFun.hasLaw_finset_sum_gaussianReal
    I.iIndepFun_arcTravelTime (arcFinset r) fun e _ ↦ I.hasLaw_arcTravelTime e

/-- For any Gaussian law `gaussianReal μ v`, `1 / 2 ≤ cdf (gaussianReal μ v) T` iff `μ ≤ T`. -/
theorem half_le_cdf_gaussianReal_iff (μ T : ℝ) (v : ℝ≥0) :
    1 / 2 ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) T ↔ μ ≤ T := by
  by_cases hv : v = 0
  · subst hv; rw [TauCeti.Probability.cdf_gaussianReal_zero]
    by_cases h : μ ≤ T <;> simp [h]; norm_num
  · have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal μ hv
    rw [← TauCeti.Probability.cdf_gaussianReal_self μ hv, hmono.le_iff_le]

/-- Monotonicity of Gaussian upper-tail reliability under `μ₁ ≤ μ₂ ≤ T` and `v₁ ≤ v₂`. -/
theorem cdf_gaussianReal_antitone {μ₁ μ₂ T : ℝ} {v₁ v₂ : ℝ≥0}
    (hμ : μ₁ ≤ μ₂) (hT : μ₂ ≤ T) (hv : v₁ ≤ v₂) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ₂ v₂) T ≤
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ₁ v₁) T := by
  by_cases hv₁ : v₁ = 0
  · subst hv₁; rw [TauCeti.Probability.cdf_gaussianReal_zero, ite_eq_left (hμ.trans hT)]
    exact ProbabilityTheory.cdf_le_one _ _
  · have hv₂ : v₂ ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hv₁) hv)
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₁ hv₁,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₂ hv₂]
    refine (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone ?_
    have hsqrt₁ : 0 < √(v₁ : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁))
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hT) hsqrt₁ (Real.sqrt_le_sqrt hv)).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left hμ T) hsqrt₁.le)

section FiniteReliability
variable [Fintype V] [DecidableEq V]

/-- Route reliability $\delta_r = \mathbb{P}(\xi_r \leq T_{\max})$. -/
noncomputable def StopInstance.routeReliability (I : StopInstance V) (r : List V) : ℝ :=
  I.arcTravelMeasure.real {ω | routeTravelTime r ω ≤ I.Tmax}
lemma StopInstance.routeReliability_def (I : StopInstance V) (r : List V) :
    I.routeReliability r = I.arcTravelMeasure.real {ω | routeTravelTime r ω ≤ I.Tmax} := by rfl
theorem StopInstance.routeReliability_eq_cdf_gaussianReal (I : StopInstance V) (r : List V) :
    I.routeReliability r = ProbabilityTheory.cdf
      (ProbabilityTheory.gaussianReal (I.routeMean r) (I.routeVar r)) I.Tmax := by
  rw [routeReliability_def,
    (I.hasLaw_routeTravelTime r).measureReal_eq (p := fun y : ℝ ↦ y ≤ I.Tmax) measurableSet_Iic]
  change (ProbabilityTheory.gaussianReal (I.routeMean r) (I.routeVar r)).real (Set.Iic I.Tmax) = _
  rw [← ProbabilityTheory.cdf_eq_real]
theorem StopInstance.routeReliability_eq_cdf_zero_one (I : StopInstance V) {r : List V}
    (hv : I.routeVar r ≠ 0) : I.routeReliability r = ProbabilityTheory.cdf
      (ProbabilityTheory.gaussianReal 0 1) ((I.Tmax - I.routeMean r) / √(I.routeVar r : ℝ)) := by
  rw [I.routeReliability_eq_cdf_gaussianReal,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (I.routeMean r) hv]
theorem StopInstance.routeReliability_eq_of_var_eq_zero (I : StopInstance V) {r : List V}
    (hv : I.routeVar r = 0) : I.routeReliability r = if I.routeMean r ≤ I.Tmax then 1 else 0 := by
  rw [I.routeReliability_eq_cdf_gaussianReal, hv, TauCeti.Probability.cdf_gaussianReal_zero]
theorem StopInstance.half_le_routeReliability_iff_routeMean_le (I : StopInstance V) (r : List V) :
    1 / 2 ≤ I.routeReliability r ↔ I.routeMean r ≤ I.Tmax := by
  rw [I.routeReliability_eq_cdf_gaussianReal]
  exact half_le_cdf_gaussianReal_iff (I.routeMean r) I.Tmax (I.routeVar r)
theorem StopInstance.routeReliability_le_of_mean_var_le (I : StopInstance V) {r₁ r₂ : List V}
    (hμ : I.routeMean r₁ ≤ I.routeMean r₂) (hT : I.routeMean r₂ ≤ I.Tmax)
    (hv : I.routeVar r₁ ≤ I.routeVar r₂) : I.routeReliability r₂ ≤ I.routeReliability r₁ := by
  rw [I.routeReliability_eq_cdf_gaussianReal, I.routeReliability_eq_cdf_gaussianReal]
  exact cdf_gaussianReal_antitone hμ hT hv

/-- Route `r` is feasible if it is a route satisfying `I.α ≤ δ_r`. -/
def StopInstance.IsFeasibleRoute (I : StopInstance V) (r : List V) : Prop :=
  I.IsRoute r ∧ I.α ≤ I.routeReliability r
lemma StopInstance.isFeasibleRoute_def (I : StopInstance V) (r : List V) :
    I.IsFeasibleRoute r = (I.IsRoute r ∧ I.α ≤ I.routeReliability r) := by rfl
@[simp, grind =] theorem StopInstance.isFeasibleRoute_iff (I : StopInstance V) {r : List V} :
    I.IsFeasibleRoute r ↔ I.IsRoute r ∧ I.α ≤ I.routeReliability r := by rfl

/-- Single-route recourse $\mathcal{Q}(r) = \delta_r \sum_{k \in \hat{N}(r)} p_k$. -/
noncomputable def StopInstance.routeRecourse (I : StopInstance V) (r : List V) : ℝ :=
  I.routeReliability r * ∑ k ∈ I.customerFinset r, I.profit k
lemma StopInstance.routeRecourse_def (I : StopInstance V) (r : List V) :
    I.routeRecourse r = I.routeReliability r * ∑ k ∈ I.customerFinset r, I.profit k := by rfl
theorem StopInstance.routeRecourse_nonneg (I : StopInstance V) (r : List V) :
    0 ≤ I.routeRecourse r := by
  rw [routeRecourse_def]
  refine mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun k hk ↦ ?_)
  exact I.profit_nonneg k (I.mem_customerFinset_iff.mp hk).2.1
    (I.mem_customerFinset_iff.mp hk).2.2
@[simp] theorem StopInstance.routeRecourse_emptyRoute (I : StopInstance V) :
    I.routeRecourse I.emptyRoute = 0 := by
  rw [routeRecourse_def, emptyRoute_def]
  have hempty : I.customerFinset [I.source, I.sink] = ∅ := by
    ext k; simp only [mem_customerFinset_iff, List.mem_cons, List.not_mem_nil, or_false,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) h1 h2 <;> [exact h1 rfl; exact h2 rfl]
  simp [hempty]

/-- Multi-route recourse $\mathcal{Q}(R) = \sum_{r \in R} \mathcal{Q}(r)$. -/
noncomputable def StopInstance.solutionRecourse (I : StopInstance V) (R : Finset (List V)) :
    ℝ := ∑ r ∈ R, I.routeRecourse r
lemma StopInstance.solutionRecourse_def (I : StopInstance V) (R : Finset (List V)) :
    I.solutionRecourse R = ∑ r ∈ R, I.routeRecourse r := by rfl
theorem StopInstance.solutionRecourse_nonneg (I : StopInstance V) (R : Finset (List V)) :
    0 ≤ I.solutionRecourse R := Finset.sum_nonneg fun r _ ↦ I.routeRecourse_nonneg r

/-- Single-customer direct-route reliability $\mathbb{P}(\xi_{1k} + \xi_{kn} \le T_{\max})$. -/
noncomputable def StopInstance.singleCustomerReliability (I : StopInstance V) (k : V) : ℝ :=
  I.routeReliability (I.routeOfCustomerPath [k])
lemma StopInstance.singleCustomerReliability_def (I : StopInstance V) (k : V) :
    I.singleCustomerReliability k = I.routeReliability (I.routeOfCustomerPath [k]) := by rfl
theorem StopInstance.singleCustomerReliability_nonneg (I : StopInstance V) (k : V) :
    0 ≤ I.singleCustomerReliability k := by
  rw [singleCustomerReliability_def, routeReliability_def]; exact measureReal_nonneg
theorem StopInstance.routeRecourse_singleton_customer (I : StopInstance V) {k : V}
    (hk : k ∈ I.customers) :
    I.routeRecourse (I.routeOfCustomerPath [k]) = I.singleCustomerReliability k * I.profit k := by
  have hcp : I.IsCustomerPath [k] := by
    rw [isCustomerPath_iff, isDirectedPath_stopDigraph_iff]
    exact ⟨⟨by simp, List.nodup_singleton k⟩, by simp [(I.mem_customers_iff.mp hk).1.symm],
      by simp [(I.mem_customers_iff.mp hk).2.symm]⟩
  have hcf : I.customerFinset (I.routeOfCustomerPath [k]) = {k} := by
    rw [I.customerFinset_isRoute (I.isRoute_routeOfCustomerPath hcp),
      I.pathInterior_routeOfCustomerPath]
    rfl
  rw [routeRecourse_def, hcf, Finset.sum_singleton, singleCustomerReliability_def]

/-- Set-based recourse upper bound
$P_S = \sum_{k \in S} \mathbb{P}(\xi_{1k} + \xi_{kn} \le T_{\max}) \cdot p_k$. -/
noncomputable def StopInstance.setRecourseUB (I : StopInstance V) (S : Finset V) : ℝ :=
  ∑ k ∈ S, I.singleCustomerReliability k * I.profit k
lemma StopInstance.setRecourseUB_def (I : StopInstance V) (S : Finset V) :
    I.setRecourseUB S = ∑ k ∈ S, I.singleCustomerReliability k * I.profit k := by rfl
theorem StopInstance.setRecourseUB_nonneg (I : StopInstance V) {S : Finset V}
    (hS : S ⊆ I.customers) : 0 ≤ I.setRecourseUB S := by
  rw [setRecourseUB_def]
  refine Finset.sum_nonneg fun k hk ↦ mul_nonneg (I.singleCustomerReliability_nonneg k) ?_
  have hc := I.mem_customers_iff.mp (hS hk)
  exact I.profit_nonneg k hc.1 hc.2

end FiniteReliability
end ProbabilityAndReliability

/-! ### Section 4: Triangle Inequalities and Subpath Feasibility -/

section TriangleInequalities
variable {V : Type*}

/-- Triangle inequality for arc mean travel times on all triples of distinct vertices. -/
def StopInstance.MeanTriangleIneq (I : StopInstance V) : Prop :=
  ∀ i j k : V, i ≠ j → j ≠ k → i ≠ k → I.μ i k ≤ I.μ i j + I.μ j k
lemma StopInstance.meanTriangleIneq_def (I : StopInstance V) :
    I.MeanTriangleIneq =
      ∀ i j k : V, i ≠ j → j ≠ k → i ≠ k → I.μ i k ≤ I.μ i j + I.μ j k := by rfl

/-- Triangle inequality for arc travel-time variances on all triples of distinct vertices. -/
def StopInstance.VarTriangleIneq (I : StopInstance V) : Prop :=
  ∀ i j k : V, i ≠ j → j ≠ k → i ≠ k → I.σSq i k ≤ I.σSq i j + I.σSq j k
lemma StopInstance.varTriangleIneq_def (I : StopInstance V) :
    I.VarTriangleIneq =
      ∀ i j k : V, i ≠ j → j ≠ k → i ≠ k → I.σSq i k ≤ I.σSq i j + I.σSq j k := by rfl

private lemma arc_le_list_sum_of_triangle {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (w : V → V → M)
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

theorem StopInstance.MeanTriangleIneq.arc_le_routeMean [DecidableEq V] {I : StopInstance V}
    (h : I.MeanTriangleIneq) {p : List V} (hp : (stopDigraph V).IsDirectedPath p)
    (hlen : 2 ≤ p.length) {u v : V} (hu : p.head? = some u) (hv : p.getLast? = some v) :
    I.μ u v ≤ I.routeMean p := by
  rw [I.routeMean_eq_list_sum hp.nodup]
  exact arc_le_list_sum_of_triangle I.μ (fun _ _ _ ↦ h _ _ _) p hp.nodup hlen u v hu hv

theorem StopInstance.VarTriangleIneq.arc_le_routeVar [DecidableEq V] {I : StopInstance V}
    (h : I.VarTriangleIneq) {p : List V} (hp : (stopDigraph V).IsDirectedPath p)
    (hlen : 2 ≤ p.length) {u v : V} (hu : p.head? = some u) (hv : p.getLast? = some v) :
    I.σSq u v ≤ I.routeVar p := by
  rw [I.routeVar_eq_list_sum hp.nodup]
  exact arc_le_list_sum_of_triangle I.σSq (fun _ _ _ ↦ h _ _ _) p hp.nodup hlen u v hu hv

private lemma routeOfCustomerPath_sum_le_of_infix {I : StopInstance V}
    {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] (w : V → V → M)
    (htri : ∀ ⦃i j k : V⦄, i ≠ j → j ≠ k → i ≠ k → w i k ≤ w i j + w j k)
    {r u : List V} (hr : I.IsRoute r) (hu : I.IsCustomerPath u)
    (hinf : u <:+: Digraph.pathInterior r) :
    ((arcList (I.routeOfCustomerPath u)).map fun e ↦ w e.1 e.2).sum ≤
      ((arcList r).map fun e ↦ w e.1 e.2).sum := by
  obtain ⟨A, B, hAB⟩ := hinf
  set L : List V := [I.source] ++ A; set R : List V := B ++ [I.sink]
  have hr_eq : r = L ++ u ++ R := by
    rw [hr.eq_cons_pathInterior_concat, ← hAB]; simp [L, R, List.append_assoc]
  have hL : L ≠ [] := by simp [L]
  have hR : R ≠ [] := by simp [R]
  have hune : u ≠ [] := hu.1.ne_nil
  have hL'_nd : (L ++ [u.head hune]).Nodup := by
    refine hr.isDirectedPath.nodup.sublist (List.IsInfix.sublist ⟨[], u.tail ++ R, ?_⟩)
    have hu_eq : [u.head hune] ++ u.tail = u := by
      cases u with | nil => exact absurd rfl hune | cons _ _ => rfl
    simp only [List.nil_append, List.append_assoc]; rw [← List.append_assoc [u.head hune], hu_eq,
      ← List.append_assoc, hr_eq]
  have hR'_nd : ([u.getLast hune] ++ R).Nodup := by
    refine hr.isDirectedPath.nodup.sublist (List.IsInfix.sublist ⟨L ++ u.dropLast, [], ?_⟩)
    simp only [List.append_nil, List.append_assoc]
    rw [← List.append_assoc u.dropLast, List.dropLast_append_getLast hune, ← List.append_assoc,
      hr_eq]
  have hboundL : w I.source (u.head hune) ≤
      ((arcList (L ++ [u.head hune])).map fun e ↦ w e.1 e.2).sum :=
    arc_le_list_sum_of_triangle w htri _ hL'_nd (by simp [L]) _ _ (by simp [L]) (by simp)
  have hboundR : w (u.getLast hune) I.sink ≤
      ((arcList ([u.getLast hune] ++ R)).map fun e ↦ w e.1 e.2).sum :=
    arc_le_list_sum_of_triangle w htri _ hR'_nd (by simp [R]) _ _ (by simp)
      (by rw [List.singleton_append, ← List.cons_append, List.getLast?_concat])
  have harc_r : arcList r =
      arcList (L ++ [u.head hune]) ++ arcList u ++ arcList ([u.getLast hune] ++ R) := by
    conv_lhs => rw [hr_eq, List.append_assoc]
    rw [arcList_append hL (List.append_ne_nil_of_left_ne_nil hune R),
      List.head_append_of_ne_nil hune, arcList_append hune hR,
      arcList_append hL (List.cons_ne_nil _ _), arcList_append (List.cons_ne_nil _ _) hR]
    simp [List.append_assoc]
  have harc_u : arcList (I.routeOfCustomerPath u) =
      [(I.source, u.head hune)] ++ arcList u ++ [(u.getLast hune, I.sink)] := by
    rw [I.routeOfCustomerPath_def, List.append_assoc,
      arcList_append (List.cons_ne_nil I.source []) (List.append_ne_nil_of_left_ne_nil hune _),
      List.head_append_of_ne_nil hune, arcList_append hune (List.cons_ne_nil I.sink [])]; simp
  rw [harc_u, harc_r, List.map_append, List.map_append, List.sum_append, List.sum_append,
    List.map_append, List.map_append, List.sum_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact add_le_add (add_le_add hboundL le_rfl) hboundR

theorem StopInstance.MeanTriangleIneq.routeMean_routeOfCustomerPath_le [DecidableEq V]
    {I : StopInstance V} (h : I.MeanTriangleIneq) {r u : List V} (hr : I.IsRoute r)
    (hu : I.IsCustomerPath u) (hinf : u <:+: Digraph.pathInterior r) :
    I.routeMean (I.routeOfCustomerPath u) ≤ I.routeMean r := by
  rw [I.routeMean_eq_list_sum (I.isRoute_routeOfCustomerPath hu).isDirectedPath.nodup,
    I.routeMean_eq_list_sum hr.isDirectedPath.nodup]
  exact routeOfCustomerPath_sum_le_of_infix I.μ (fun _ _ _ ↦ h _ _ _) hr hu hinf

theorem StopInstance.VarTriangleIneq.routeVar_routeOfCustomerPath_le [DecidableEq V]
    {I : StopInstance V} (h : I.VarTriangleIneq) {r u : List V} (hr : I.IsRoute r)
    (hu : I.IsCustomerPath u) (hinf : u <:+: Digraph.pathInterior r) :
    I.routeVar (I.routeOfCustomerPath u) ≤ I.routeVar r := by
  rw [I.routeVar_eq_list_sum (I.isRoute_routeOfCustomerPath hu).isDirectedPath.nodup,
    I.routeVar_eq_list_sum hr.isDirectedPath.nodup]
  exact routeOfCustomerPath_sum_le_of_infix I.σSq (fun _ _ _ ↦ h _ _ _) hr hu hinf

/-- Under both triangle inequalities and `1 / 2 ≤ I.α`, every customer subpath of a feasible
route is feasible when performed as `I.routeOfCustomerPath u`. -/
theorem StopInstance.isFeasibleRoute_routeOfCustomerPath_of_infix [Fintype V] [DecidableEq V]
    {I : StopInstance V} (hμ : I.MeanTriangleIneq) (hσ : I.VarTriangleIneq)
    (hα : 1 / 2 ≤ I.α) {r u : List V} (hr : I.IsFeasibleRoute r) (hu : I.IsCustomerPath u)
    (hinf : u <:+: Digraph.pathInterior r) : I.IsFeasibleRoute (I.routeOfCustomerPath u) :=
  ⟨I.isRoute_routeOfCustomerPath hu,
    hr.2.trans (I.routeReliability_le_of_mean_var_le
      (hμ.routeMean_routeOfCustomerPath_le hr.1 hu hinf)
      ((I.half_le_routeReliability_iff_routeMean_le r).mp (hα.trans hr.2))
      (hσ.routeVar_routeOfCustomerPath_le hr.1 hu hinf))⟩

end TriangleInequalities

end Papers.arxiv_2608_29119

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Ziad Ismaili Alaoui,
   Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild, "Space-Efficient Hierholzer for
   Undirected Graphs", arXiv:2608.19081, https://arxiv.org/abs/2608.19081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19081.SetupHelpers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3.1 Setup Phase and Section 4 Open-Walk Setup Phase

This module formalizes the complete Setup Phase of `main.tex` Section 3.1 (`setupPhaseMachine`)
and its Section 4 extension to open Eulerian walks (`openSetupPhaseMachine`) as explicit
compositions of read-only, linear-time, `O(n)`-word `StepMachine`s, establishing the shared
`SetupInvariant` consumed by `MainPhase`.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Shared Setup Output Invariant and Composed Section 3.1 Setup Phase -/

section SetupPhase

/-- Output type of both the Section 3.1 closed-tour Setup Phase and the Section 4 open-walk Setup
Phase: `((order, rank, W), S_sub)`. -/
abbrev SetupOutput (n : ℕ) := SetupSplit n × (Fin n → List (Fin n))

/-- Complete mathematical postcondition established by the Setup Phase (`main.tex` Section 3.1 for
`endV = order 0`, and Section 4 for `endV = dst`), consumed by `MainPhase`. -/
structure SetupInvariant {n : ℕ} (G : AdjArrayGraph n) (out : SetupOutput n)
    (endV : Fin n) : Prop where
  /-- `0 < n`. -/
  n_pos : 0 < n
  /-- `rank` is a left inverse of `order`. -/
  rank_order : ∀ i : Fin n, out.1.2.1 (out.1.1 i) = i
  /-- `order` is a left inverse of `rank`. -/
  order_rank : ∀ v : Fin n, out.1.1 (out.1.2.1 v) = v
  /-- Each segment `W i` (`i + 1 < n`) is a valid walk from `order i` to `order (i + 1)`. -/
  seg_walk : ∀ i : Fin n, ∀ hi : i.val + 1 < n,
    IsValidWalk (out.1.2.2 i) (out.1.1 i) (out.1.1 ⟨i.val + 1, hi⟩)
  /-- Final segment `W (n - 1)` is a valid walk from `order (n - 1)` to `endV`. -/
  last_walk :
    IsValidWalk (out.1.2.2 ⟨n - 1, Nat.sub_lt n_pos Nat.zero_lt_one⟩)
      (out.1.1 ⟨n - 1, Nat.sub_lt n_pos Nat.zero_lt_one⟩) endV
  /-- Total skeleton length `|S| ≤ 2 * n`. -/
  skeleton_len_le : ((List.finRange n).flatMap out.1.2.2).length ≤ 2 * n
  /-- `S_sub v` is a subsequence of `G.row v`. -/
  sub_sublist : ∀ v : Fin n, (out.2 v).Sublist (G.row v)
  /-- `S_sub` matches exact edge multiplicities of the skeleton `S = (finRange n).flatMap W`. -/
  sub_count : ∀ u v : Fin n,
    (out.2 u).count v = edgeCount ((List.finRange n).flatMap out.1.2.2) u v
  /-- `S_sub` is symmetric. -/
  sub_symm : ∀ u v : Fin n, (out.2 u).count v = (out.2 v).count u
  /-- Total length of `S_sub` is at most `4 * n`. -/
  sub_len_le : ∑ v : Fin n, (out.2 v).length ≤ 4 * n
  /-- Residual multigraph `G - S` has even degree at every vertex. -/
  diff_even : ∀ v : Fin n, Even ((diffGraph G out.2 sub_sublist sub_symm).degree v)

/-- Length of `(List.finRange n).flatMap W` equals `∑ i, (W i).length`. -/
theorem length_flatMap_finRange {n : ℕ} {α : Type*} (W : Fin n → List α) :
    ((List.finRange n).flatMap W).length = ∑ i : Fin n, (W i).length := by
  have haux : ∀ l : List (Fin n), (l.flatMap W).length = (l.map fun i ↦ (W i).length).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i t ih => simp only [List.flatMap_cons, List.length_append, List.map_cons,
        List.sum_cons, ih]
  rw [haux, sum_map_finRange]

/-- Combined Stages 1–3 of the Setup Phase: finds DFS spanning tree `T` and Forest-Lemma forest
`F ⊆ G - T` such that `G - (T + F)` is even (`main.tex` Section 3.1). -/
@[expose]
def setupTreeAndForestMachine (n : ℕ) :
    StepMachine n Unit (List (Fin n × Fin n) × List (Fin n × Fin n)) :=
  let s1 : StepMachine n Unit (List (Fin n × Fin n)) :=
    (((readOnlyDfsMachine n).preMap fun _ : Unit ↦ fun _ : Fin n ↦ []).postMap
      fun r ↦ r.2.1).comp (parentEdgesMachine n)
  let s2 : StepMachine n (List (Fin n × Fin n))
      (List (Fin n × Fin n) × (Fin n → List (Fin n))) :=
    (((edgesToAdjMachine n).comp (reorderMachine n)).carry
      (List (Fin n × Fin n)) encodeEdgeList encodeEdgeList_injective).preMap fun T ↦ (T, T)
  let s3 : StepMachine n (List (Fin n × Fin n) × (Fin n → List (Fin n)))
      (List (Fin n × Fin n) × List (Fin n × Fin n)) :=
    (forestLemmaMachine n).carry (List (Fin n × Fin n)) encodeEdgeList encodeEdgeList_injective
  (s1.comp s2).comp s3

/-- Execution theorem for `setupTreeAndForestMachine n` (shared by closed tours and open walks). -/
theorem setupTreeAndForestMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (hconn : G.toGraph.Connected) :
    ∃ (sf : (setupTreeAndForestMachine n).State) (T F : List (Fin n × Fin n)),
      (setupTreeAndForestMachine n).ExecutesWithin G ()
        (19 * n + 8 * G.numEdges + 8) (13 * n + 11) sf [] ∧
      (setupTreeAndForestMachine n).result sf = (T, F) ∧
      T = parentEdges (dfsExec G).parent ∧
      T.length + 1 = n ∧ F.length ≤ n ∧
      (∀ u v : Fin n, edgeCount T u v + edgeCount F u v ≤ G.mult u v) ∧
      (∀ v : Fin n, Even (G.degree v - (edgeListDegree T v + edgeListDegree F v))) := by
  have hsub0 : ∀ v : Fin n, ([] : List (Fin n)).Sublist (G.row v) := fun _ ↦ List.nil_sublist _
  have hsym0 : ∀ u v : Fin n, ([] : List (Fin n)).count v = ([] : List (Fin n)).count u :=
    fun _ _ ↦ rfl
  have hB0 : ∑ v : Fin n, ([] : List (Fin n)).length ≤ 0 := by simp
  have hdiff0 : diffGraph G (fun _ ↦ []) hsub0 hsym0 = G := diffGraph_nil G hsub0 hsym0
  obtain ⟨sfDfs, hexecDfs, hresDfs⟩ :=
    readOnlyDfsMachine_executesWithin G (fun _ ↦ []) 0 hsub0 hsym0 hB0
  rw [hdiff0] at hresDfs
  let parent := (dfsExec G).parent
  let T := parentEdges parent
  obtain ⟨hTforest, hTle, hTlen⟩ := dfsExec_parentEdges_spec G
  have hTlenEq : T.length + 1 = n := hTlen hconn
  have hTleN : T.length ≤ n := by omega
  obtain ⟨sfPar, hexecPar, hresPar⟩ := parentEdgesMachine_executesWithin G parent
  have hS1 : ((((readOnlyDfsMachine n).preMap fun _ : Unit ↦ fun _ : Fin n ↦ []).postMap
      fun r ↦ r.2.1).comp (parentEdgesMachine n)).ExecutesWithin G ()
      (5 * n + 2 * G.numEdges + 1) (9 * n + 5) (.inr sfPar) [] := by
    have h1 := (hexecDfs.preMap (x := ()) (fun _ : Unit ↦ fun _ : Fin n ↦ [])).postMap
      (fun r ↦ r.2.1)
    have hres1 : (((readOnlyDfsMachine n).preMap fun _ : Unit ↦ fun _ : Fin n ↦ []).postMap
        fun r ↦ r.2.1).result sfDfs = parent := by
      change ((readOnlyDfsMachine n).result sfDfs).2.1 = parent
      rw [hresDfs]
    have hcomp := h1.comp (hres1.symm ▸ hexecPar)
    rw [List.nil_append] at hcomp
    exact hcomp.mono (by omega) (by omega)
  -- Stage 2: `edgesToAdjMachine` + `reorderMachine` carried with `T`
  obtain ⟨sfAdj, hexecAdj, hcntAdj, hsumAdj⟩ := edgesToAdjMachine_executesWithin G T n hTleN
  have hleAdj : ∀ v u : Fin n, ((edgesToAdjMachine n).result sfAdj v).count u ≤ G.mult v u :=
    fun v u ↦ by rw [hcntAdj v u]; exact hTle v u
  have hBAdj : ∑ v : Fin n, ((edgesToAdjMachine n).result sfAdj v).length ≤ 2 * n := by omega
  obtain ⟨sfReo, hexecReo, hsubReo, hcntReo⟩ :=
    reorderMachine_executesWithin G ((edgesToAdjMachine n).result sfAdj) (2 * n) hleAdj hBAdj
  have hS2inner : ((edgesToAdjMachine n).comp (reorderMachine n)).ExecutesWithin G T
      (7 * n + 2 * G.numEdges + 1) (11 * n + 7) (.inr sfReo) [] := by
    simpa only [List.append_nil] using (hexecAdj.comp hexecReo).mono (by omega) (by omega)
  have hTenc : (encodeEdgeList T).length ≤ 2 * n := by rw [length_encodeEdgeList]; omega
  have hS2 := (hS2inner.carry encodeEdgeList encodeEdgeList_injective hTenc).preMap (x := T)
    (fun X : List (Fin n × Fin n) ↦ (X, X))
  -- Stage 3: `forestLemmaMachine` on `T_sub` carried with `T`
  let Tsub := (reorderMachine n).result sfReo
  have hTsubCnt : ∀ u v : Fin n, (Tsub u).count v = edgeCount T u v := fun u v ↦ by
    rw [hcntReo u v, hcntAdj u v]
  have hTsubSym : ∀ u v : Fin n, (Tsub u).count v = (Tsub v).count u := fun u v ↦ by
    rw [hTsubCnt u v, hTsubCnt v u, edgeCount_symm]
  have hTsubLen : ∑ v : Fin n, (Tsub v).length ≤ 2 * n := by
    have hpt : ∀ v : Fin n, (Tsub v).length = ((edgesToAdjMachine n).result sfAdj v).length := by
      intro v
      rw [list_length_eq_sum_count, list_length_eq_sum_count ((edgesToAdjMachine n).result sfAdj v)]
      exact Finset.sum_congr rfl fun u _ ↦ hcntReo v u
    rw [Finset.sum_congr rfl fun v _ ↦ hpt v]; exact hBAdj
  obtain ⟨sfFor, hexecFor, _, hFforest, hFle, hFeven⟩ :=
    forestLemmaMachine_executesWithin G Tsub (2 * n) hsubReo hTsubSym hTsubLen
  have hS3 := hexecFor.carry encodeEdgeList encodeEdgeList_injective hTenc
  let F := (forestLemmaMachine n).result sfFor
  -- Compose S1, S2, S3
  have hresS1 : ((((readOnlyDfsMachine n).preMap fun _ : Unit ↦ fun _ : Fin n ↦ []).postMap
      fun r ↦ r.2.1).comp (parentEdgesMachine n)).result (.inr sfPar) = T := by
    change (parentEdgesMachine n).result sfPar = T; exact hresPar
  have hS12 := hS1.comp (hresS1.symm ▸ hS2)
  rw [hresS1] at hS12
  have hresS12 : (((((readOnlyDfsMachine n).preMap fun _ : Unit ↦ fun _ : Fin n ↦ []).postMap
      fun r ↦ r.2.1).comp (parentEdgesMachine n)).comp
      ((((edgesToAdjMachine n).comp (reorderMachine n)).carry
        (List (Fin n × Fin n)) encodeEdgeList encodeEdgeList_injective).preMap
        fun X ↦ (X, X))).result (.inr (T, .inr sfReo)) = (T, Tsub) := rfl
  have hS123 := hS12.comp (hresS12.symm ▸ hS3)
  have hFlenLe : F.length ≤ n := by
    have hnPos : 0 < n := by omega
    exact le_of_lt (hFforest.length_lt hnPos)
  have hDiffMult : ∀ u v : Fin n,
      (diffGraph G Tsub hsubReo hTsubSym).mult u v = G.mult u v - edgeCount T u v := by
    intro u v
    rw [AdjArrayGraph.mult_eq, diffGraph_row, diffRow_count_of_sublist (hsubReo u), hTsubCnt u v,
      ← G.mult_eq]
  have hDiffDeg : ∀ v : Fin n,
      (diffGraph G Tsub hsubReo hTsubSym).degree v = G.degree v - edgeListDegree T v := by
    intro v
    rw [AdjArrayGraph.degree_eq_sum_mult_add_self, G.degree_eq_sum_mult_add_self,
      edgeListDegree_eq_sum_add_self]
    have hsumSub : (∑ u : Fin n, (G.mult v u - edgeCount T v u)) + (∑ u : Fin n, edgeCount T v u) =
        ∑ u : Fin n, G.mult v u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hTle v u)
    have h1 : (∑ u : Fin n, (diffGraph G Tsub hsubReo hTsubSym).mult v u) =
        ∑ u : Fin n, (G.mult v u - edgeCount T v u) :=
      Finset.sum_congr rfl fun u _ ↦ hDiffMult v u
    have h2 := hDiffMult v v
    have hleVV : edgeCount T v v ≤ G.mult v v := hTle v v
    omega
  refine ⟨.inr (T, sfFor), T, F, ?_, rfl, rfl, hTlenEq, hFlenLe, fun u v ↦ ?_, fun v ↦ ?_⟩
  · have hcomp := hS123
    rw [List.nil_append, List.nil_append] at hcomp
    exact hcomp.mono (by omega) (by omega)
  · have h1 := hFle u v
    rw [hDiffMult u v] at h1
    have h2 : edgeCount T u v ≤ G.mult u v := hTle u v
    change edgeCount T u v + edgeCount ((forestLemmaMachine n).result sfFor) u v ≤ G.mult u v
    omega
  · have h1 := hFeven v
    rw [hDiffDeg v, Nat.sub_sub] at h1
    exact h1

/-- Stage 6 of the Setup Phase: reorders `W : Fin n → List (Fin n × Fin n)` against `G` while
carrying `(order, rank, W)`. -/
@[expose]
def setupReorderSkeletonMachine (n : ℕ) :
    StepMachine n (SetupSplit n) (SetupOutput n) :=
  (((flatSegsToAdjMachine n).comp (reorderMachine n)).carry
    (SetupSplit n) encodeSetupSplit encodeSetupSplit_injective).preMap fun sp ↦ (sp, sp.2.2)

/-- Execution theorem for Stage 6 (`setupReorderSkeletonMachine n`). -/
theorem setupReorderSkeletonMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (sp : SetupSplit n) (endV : Fin n) (hnPos : 0 < n)
    (hro : ∀ i : Fin n, sp.2.1 (sp.1 i) = i)
    (hor : ∀ v : Fin n, sp.1 (sp.2.1 v) = v)
    (hseg : ∀ i : Fin n, ∀ hi : i.val + 1 < n,
      IsValidWalk (sp.2.2 i) (sp.1 i) (sp.1 ⟨i.val + 1, hi⟩))
    (hlast : IsValidWalk (sp.2.2 ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩)
      (sp.1 ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩) endV)
    (hlen : ((List.finRange n).flatMap sp.2.2).length ≤ 2 * n)
    (hle : ∀ u v : Fin n, edgeCount ((List.finRange n).flatMap sp.2.2) u v ≤ G.mult u v)
    (heven : ∀ v : Fin n,
      Even (G.degree v - edgeListDegree ((List.finRange n).flatMap sp.2.2) v)) :
    ∃ sf : (setupReorderSkeletonMachine n).State,
      (setupReorderSkeletonMachine n).ExecutesWithin G sp
        (11 * n + 2 * G.numEdges + 1) (26 * n + 9) sf [] ∧
      SetupInvariant G ((setupReorderSkeletonMachine n).result sf) endV ∧
      ((setupReorderSkeletonMachine n).result sf).1 = sp := by
  have hsumW : ∑ i : Fin n, (sp.2.2 i).length ≤ 2 * n := by
    rw [← length_flatMap_finRange]; exact hlen
  obtain ⟨sfFlat, hexecFlat, hcntFlat, hsumFlat⟩ :=
    flatSegsToAdjMachine_executesWithin G sp.2.2 (2 * n) hsumW
  have hleFlat : ∀ v u : Fin n, ((flatSegsToAdjMachine n).result sfFlat v).count u ≤ G.mult v u :=
    fun v u ↦ by rw [hcntFlat v u]; exact hle v u
  have hBFlat : ∑ v : Fin n, ((flatSegsToAdjMachine n).result sfFlat v).length ≤ 4 * n := by omega
  obtain ⟨sfReo, hexecReo, hsubReo, hcntReo⟩ :=
    reorderMachine_executesWithin G ((flatSegsToAdjMachine n).result sfFlat) (4 * n) hleFlat hBFlat
  have hinner : ((flatSegsToAdjMachine n).comp (reorderMachine n)).ExecutesWithin G sp.2.2
      (11 * n + 2 * G.numEdges + 1) (19 * n + 7) (.inr sfReo) [] := by
    simpa only [List.append_nil] using (hexecFlat.comp hexecReo).mono (by omega) (by omega)
  have hspEnc : (encodeSetupSplit sp).length ≤ 7 * n := by
    rw [length_encodeSetupSplit]; omega
  have hcarry := (hinner.carry encodeSetupSplit encodeSetupSplit_injective hspEnc).preMap (x := sp)
    (fun x : SetupSplit n ↦ (x, x.2.2))
  let Ssub := (reorderMachine n).result sfReo
  have hSsubCnt : ∀ u v : Fin n,
      (Ssub u).count v = edgeCount ((List.finRange n).flatMap sp.2.2) u v :=
    fun u v ↦ by rw [hcntReo u v, hcntFlat u v]
  have hSsubSym : ∀ u v : Fin n, (Ssub u).count v = (Ssub v).count u := fun u v ↦ by
    rw [hSsubCnt u v, hSsubCnt v u, edgeCount_symm]
  have hSsubLen : ∑ v : Fin n, (Ssub v).length ≤ 4 * n := by
    have hpt : ∀ v : Fin n,
        (Ssub v).length = ((flatSegsToAdjMachine n).result sfFlat v).length := by
      intro v
      rw [list_length_eq_sum_count,
        list_length_eq_sum_count ((flatSegsToAdjMachine n).result sfFlat v)]
      exact Finset.sum_congr rfl fun u _ ↦ hcntReo v u
    rw [Finset.sum_congr rfl fun v _ ↦ hpt v]; exact hBFlat
  have hdiffEven : ∀ v : Fin n, Even ((diffGraph G Ssub hsubReo hSsubSym).degree v) := by
    intro v
    have hDiffMult : ∀ u w : Fin n,
        (diffGraph G Ssub hsubReo hSsubSym).mult u w =
          G.mult u w - edgeCount ((List.finRange n).flatMap sp.2.2) u w := by
      intro u w
      rw [AdjArrayGraph.mult_eq, diffGraph_row, diffRow_count_of_sublist (hsubReo u),
        hSsubCnt u w, ← G.mult_eq]
    have hDiffDeg : (diffGraph G Ssub hsubReo hSsubSym).degree v =
        G.degree v - edgeListDegree ((List.finRange n).flatMap sp.2.2) v := by
      rw [AdjArrayGraph.degree_eq_sum_mult_add_self, G.degree_eq_sum_mult_add_self,
        edgeListDegree_eq_sum_add_self]
      have hsumSub :
          (∑ u : Fin n, (G.mult v u - edgeCount ((List.finRange n).flatMap sp.2.2) v u)) +
            (∑ u : Fin n, edgeCount ((List.finRange n).flatMap sp.2.2) v u) =
            ∑ u : Fin n, G.mult v u := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hle v u)
      have h1 : (∑ u : Fin n, (diffGraph G Ssub hsubReo hSsubSym).mult v u) =
          ∑ u : Fin n, (G.mult v u - edgeCount ((List.finRange n).flatMap sp.2.2) v u) :=
        Finset.sum_congr rfl fun u _ ↦ hDiffMult v u
      have h2 := hDiffMult v v
      have hleVV := hle v v
      omega
    rw [hDiffDeg]; exact heven v
  refine ⟨(sp, .inr sfReo), hcarry.mono (le_refl _) (by omega),
    { n_pos := hnPos
      rank_order := hro
      order_rank := hor
      seg_walk := hseg
      last_walk := hlast
      skeleton_len_le := hlen
      sub_sublist := hsubReo
      sub_count := hSsubCnt
      sub_symm := hSsubSym
      sub_len_le := hSsubLen
      diff_even := hdiffEven }, rfl⟩

/-- **Section 3.1 Setup Phase Machine (`main.tex` Section 3.1)**: given a read-only Eulerian
multigraph `G` (`n ≥ 2`), computes a spanning skeleton `S` of `≤ 2n - 2` edges, its first-visit
order `(order, rank, W)`, and the reordered subsequence `S_sub` of `G` in `O(m)` time and `O(n)`
words of working memory. -/
@[expose]
def setupPhaseMachine {n : ℕ} (v0 : Fin n) : StepMachine n Unit (SetupOutput n) :=
  let s4 : StepMachine n (List (Fin n × Fin n) × List (Fin n × Fin n))
      (Fin n × List (Fin n × Fin n)) :=
    ((weightOneAppendMachine n).comp (hierholzerMachine n)).comp (extractSingleCircuitMachine v0)
  (((setupTreeAndForestMachine n).comp s4).comp (firstVisitSplitMachine n)).comp
    (setupReorderSkeletonMachine n)

/-- **Section 3.1 Setup Phase Execution Theorem (`main.tex` Section 3.1)**: on any Eulerian
multigraph `G : AdjArrayGraph n` (`2 ≤ n`), `setupPhaseMachine v0` halts in at most
`52 * n + 10 * G.numEdges + 19` steps and `28 * n + 19` words of working memory, emitting no
output and establishing `SetupInvariant G out (out.1.1 ⟨0, _⟩)`. -/
theorem setupPhaseMachine_executesWithin {n : ℕ} (v0 : Fin n) (G : AdjArrayGraph n)
    (heuler : G.IsEulerianMultigraph) :
    ∃ sf : (setupPhaseMachine v0).State,
      (setupPhaseMachine v0).ExecutesWithin G ()
        (52 * n + 10 * G.numEdges + 19) (28 * n + 19) sf [] ∧
      SetupInvariant G ((setupPhaseMachine v0).result sf)
        (((setupPhaseMachine v0).result sf).1.1 ⟨0, Nat.zero_lt_of_lt v0.isLt⟩) := by
  obtain ⟨hn2, _, hconn, hGev⟩ := G.isEulerianMultigraph_iff.mp heuler
  have hnPos : 0 < n := by omega
  have hGdegEv : ∀ v : Fin n, Even (G.degree v) := G.isEven_toGraph_iff.mp hGev
  -- Stages 1–3
  obtain ⟨sfTF, T, F, hexecTF, hresTF, hTeq, hTlen, hFlen, hTFle, hTFeven⟩ :=
    setupTreeAndForestMachine_executesWithin G hconn
  -- Stage 4: `weightOneAppendMachine` + `hierholzerMachine` + `extractSingleCircuitMachine`
  obtain ⟨sfW1, hexecW1, hW1len, hW1cnt, hW1deg⟩ :=
    weightOneAppendMachine_executesWithin G T F (2 * n) (by omega)
  let wEdges := (weightOneAppendMachine n).result sfW1
  have hwLen : wEdges.length = T.length + F.length := hW1len
  have hW1even : ∀ v : Fin n, Even (edgeListDegree (stripWeights wEdges) v) := by
    intro v
    rw [hW1deg v]
    have hdegLe : edgeListDegree T v + edgeListDegree F v ≤ G.degree v := by
      rw [G.degree_eq_sum_mult_add_self, edgeListDegree_eq_sum_add_self,
        edgeListDegree_eq_sum_add_self]
      have hsum : ∑ u : Fin n, (edgeCount T v u + edgeCount F v u) ≤ ∑ u : Fin n, G.mult v u :=
        Finset.sum_le_sum fun u _ ↦ hTFle v u
      rw [Finset.sum_add_distrib] at hsum
      have hvv := hTFle v v
      omega
    obtain ⟨a, ha⟩ := hGdegEv v
    obtain ⟨b, hb⟩ := hTFeven v
    exact ⟨a - b, by omega⟩
  obtain ⟨sfH, hexecH, hHvalid, hHperm, hHmatch, hHdisj⟩ :=
    hierholzerMachine_executesWithin G wEdges (2 * n) (by omega) hW1even
  have hwNe : wEdges ≠ [] := by
    intro h0; have : wEdges.length = 0 := by rw [h0]; rfl
    omega
  have hwConn : (edgesToAdjArray (stripWeights wEdges)).toGraph.Connected := by
    refine connected_of_parentEdges_le G (stripWeights wEdges) hconn fun u v ↦ ?_
    rw [← hTeq, hW1cnt u v]; omega
  obtain ⟨⟨c1, c2⟩, hcsEq, _, hcWalk, hcSpan, hcCnt, _⟩ :=
    hierholzer_connected_single_circuit wEdges hwNe hwConn
      ((hierholzerMachine n).result sfH) hHvalid hHperm hHmatch hHdisj
  have hcLen : c2.length ≤ 2 * n := by
    have h1 := hHperm.length_eq
    rw [hcsEq] at h1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, length_idEdgeIds,
      List.length_range] at h1
    omega
  obtain ⟨sfExt, hexecExt, hresExt⟩ :=
    extractSingleCircuitMachine_executesWithin v0 G c1 c2 (2 * n) hcLen
  have hS4 : (((weightOneAppendMachine n).comp (hierholzerMachine n)).comp
      (extractSingleCircuitMachine v0)).ExecutesWithin G (T, F)
      (17 * n + 5) (28 * n + 16) (.inr sfExt) [] := by
    have h4a := hexecW1.comp hexecH
    have h4b := h4a.comp (show (extractSingleCircuitMachine v0).ExecutesWithin G
      (((weightOneAppendMachine n).comp (hierholzerMachine n)).result (.inr sfH))
      (4 * n + 2) (8 * n + 5) sfExt [] by
      change (extractSingleCircuitMachine v0).ExecutesWithin G ((hierholzerMachine n).result sfH)
        _ _ _ _
      rw [hcsEq]; exact hexecExt.mono (by omega) (by omega))
    rw [List.nil_append, List.nil_append] at h4b
    exact h4b.mono (by omega) (by omega)
  -- Stage 5: `firstVisitSplitMachine`
  let S := stripIdWeights c2
  have hSlen : S.length ≤ 2 * n := by rw [length_stripIdWeights]; exact hcLen
  obtain ⟨sfFV, hexecFV, hro, hor, hord0, hflat, hseg, hlast⟩ :=
    firstVisitSplitMachine_executesWithin G hSlen hcWalk hcSpan
  let sp : SetupSplit n := (sfFV.order, sfFV.rank, sfFV.segs)
  -- Stage 6: `setupReorderSkeletonMachine`
  have hSleG : ∀ u v : Fin n, edgeCount ((List.finRange n).flatMap sp.2.2) u v ≤ G.mult u v := by
    intro u v; change edgeCount ((List.finRange n).flatMap sfFV.segs) u v ≤ _
    rw [hflat, hcCnt u v, hW1cnt u v]; exact hTFle u v
  have hSdegEq : ∀ v : Fin n,
      edgeListDegree ((List.finRange n).flatMap sp.2.2) v =
        edgeListDegree T v + edgeListDegree F v := by
    intro v
    change edgeListDegree ((List.finRange n).flatMap sfFV.segs) v = _
    rw [hflat, edgeListDegree_eq_sum_add_self, edgeListDegree_eq_sum_add_self,
      edgeListDegree_eq_sum_add_self]
    have h1 : ∀ u : Fin n, edgeCount S v u = edgeCount T v u + edgeCount F v u := fun u ↦ by
      rw [hcCnt v u, hW1cnt v u]
    rw [Finset.sum_congr rfl fun u _ ↦ h1 u, Finset.sum_add_distrib, h1 v]
    omega
  have hSeven : ∀ v : Fin n,
      Even (G.degree v - edgeListDegree ((List.finRange n).flatMap sp.2.2) v) := fun v ↦ by
    rw [hSdegEq v]; exact hTFeven v
  have hlast0 : IsValidWalk (sp.2.2 ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩)
      (sp.1 ⟨n - 1, Nat.sub_lt hnPos Nat.zero_lt_one⟩) (sp.1 ⟨0, hnPos⟩) := by
    change IsValidWalk (sfFV.segs _) (sfFV.order _) (sfFV.order ⟨0, hnPos⟩)
    rw [hord0]; exact hlast
  obtain ⟨sfReo, hexecReo, hInv, hspEq⟩ :=
    setupReorderSkeletonMachine_executesWithin G sp (sp.1 ⟨0, hnPos⟩) hnPos hro hor hseg hlast0
      (by change ((List.finRange n).flatMap sfFV.segs).length ≤ _; rw [hflat]; exact hSlen)
      hSleG hSeven
  -- Compose everything
  have hresS4 : (((weightOneAppendMachine n).comp (hierholzerMachine n)).comp
      (extractSingleCircuitMachine v0)).result (.inr sfExt) = (c1, S) := by
    change (extractSingleCircuitMachine v0).result sfExt = (c1, S); exact hresExt
  have h14 := hexecTF.comp (hresTF.symm ▸ hS4)
  have h15 := h14.comp (by
    change (firstVisitSplitMachine n).ExecutesWithin G
      ((((weightOneAppendMachine n).comp (hierholzerMachine n)).comp
        (extractSingleCircuitMachine v0)).result (.inr sfExt)) _ _ _ _
    rw [hresS4]; exact hexecFV)
  have h16 := h15.comp (by
    change (setupReorderSkeletonMachine n).ExecutesWithin G sp _ _ _ _
    exact hexecReo)
  refine ⟨.inr sfReo, ?_, ?_⟩
  · rw [List.nil_append, List.nil_append, List.nil_append] at h16
    exact h16.mono (by omega) (by omega)
  · change SetupInvariant G ((setupReorderSkeletonMachine n).result sfReo)
      (((setupReorderSkeletonMachine n).result sfReo).1.1 ⟨0, hnPos⟩)
    rw [hspEq]
    exact hInv

/-! ### 2. Section 4 Open-Walk Setup Phase (`main.tex` Section 4) -/

/-- **Section 4 Open-Walk Setup Phase Machine (`main.tex` Section 4)**: given distinct odd-degree
endpoints `(src, dst)`, constructs a spanning skeleton walk `S` from `src` to `dst` by adding one
dummy edge `(dst, src)` to `T + F`, running `hierholzerMachine`, rotating and dropping the dummy
edge via `openTrailExtractMachine`, splitting via `firstVisitSplitMachine`, and reordering `S`
against `G`. -/
@[expose]
def openSetupPhaseMachine {n : ℕ} (v0 : Fin n) :
    StepMachine n (Fin n × Fin n) (SetupOutput n) :=
  let encPair : (Fin n × Fin n) → List ℕ := fun p ↦ [p.1.val, p.2.1]
  have hInjPair : Function.Injective encPair := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [encPair, List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2.1)
  let sTF : StepMachine n (Fin n × Fin n)
      ((Fin n × Fin n) × (List (Fin n × Fin n) × List (Fin n × Fin n))) :=
    ((setupTreeAndForestMachine n).carry (Fin n × Fin n) encPair hInjPair).preMap fun p ↦ (p, ())
  let sCirc : StepMachine n (List (Fin n × Fin n) × List (Fin n × Fin n))
      (Fin n × List (Fin n × Fin n)) :=
    ((weightOneAppendMachine n).comp (hierholzerMachine n)).comp (extractSingleCircuitMachine v0)
  let s4a : StepMachine n ((Fin n × Fin n) × (List (Fin n × Fin n) × List (Fin n × Fin n)))
      ((Fin n × Fin n) × (Fin n × List (Fin n × Fin n))) :=
    (sCirc.carry (Fin n × Fin n) encPair hInjPair).preMap
      fun x ↦ (x.1, (x.2.1, (x.1.2, x.1.1) :: x.2.2))
  let s4b : StepMachine n ((Fin n × Fin n) × (Fin n × List (Fin n × Fin n)))
      (Fin n × List (Fin n × Fin n)) :=
    ((openTrailExtractMachine n).carry (Fin n) (fun x ↦ [x.val])
      (fun a b h ↦ Fin.ext (List.cons.inj h).1)).preMap fun x ↦ (x.1.1, (x.1.1, x.1.2, x.2.2))
  (((sTF.comp s4a).comp s4b).comp (firstVisitSplitMachine n)).comp (setupReorderSkeletonMachine n)

/-- **Section 4 Open-Walk Setup Phase Execution Theorem (`main.tex` Section 4)**: given a connected
multigraph `G : AdjArrayGraph n` (`2 ≤ n`) whose odd-degree vertices are exactly `{src, dst}`
(`src ≠ dst`), `openSetupPhaseMachine v0` halts in `≤ 60 * n + 10 * G.numEdges + 38` steps and
`≤ 30 * n + 35` words of working memory, emitting no output and establishing
`SetupInvariant G out dst` with `order 0 = src`. -/
theorem openSetupPhaseMachine_executesWithin {n : ℕ} (v0 : Fin n) (G : AdjArrayGraph n)
    (hn2 : 2 ≤ n) (hconn : G.toGraph.Connected) {src dst : Fin n} (hne : src ≠ dst)
    (hodd : ∀ v : Fin n, Odd (G.degree v) ↔ v = src ∨ v = dst) :
    ∃ sf : (openSetupPhaseMachine v0).State,
      (openSetupPhaseMachine v0).ExecutesWithin G (src, dst)
        (60 * n + 10 * G.numEdges + 38) (30 * n + 35) sf [] ∧
      SetupInvariant G ((openSetupPhaseMachine v0).result sf) dst ∧
      ((openSetupPhaseMachine v0).result sf).1.1 ⟨0, Nat.zero_lt_of_lt v0.isLt⟩ = src := by
  have hnPos : 0 < n := by omega
  let encPair : (Fin n × Fin n) → List ℕ := fun p ↦ [p.1.val, p.2.1]
  have hInjPair : Function.Injective encPair := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [encPair, List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2.1)
  have hPairEnc : (encPair (src, dst)).length ≤ 2 := le_refl 2
  -- Stages 1–3 carried with `(src, dst)`
  obtain ⟨sfTF, T, F, hexecTF, hresTF, hTeq, hTlen, hFlen, hTFle, hTFeven⟩ :=
    setupTreeAndForestMachine_executesWithin G hconn
  have hSTF := (hexecTF.carry encPair hInjPair hPairEnc).preMap (x := (src, dst))
    (fun p : Fin n × Fin n ↦ (p, ()))
  -- Stage 4a: run `weightOneAppend` + `hierholzer` + `extractSingleCircuit` on `T + F + (dst, src)`
  obtain ⟨sfW1, hexecW1, hW1len, hW1cnt, hW1deg⟩ :=
    weightOneAppendMachine_executesWithin G T ((dst, src) :: F) (2 * n + 1)
      (by simp only [List.length_cons]; omega)
  let wEdges := (weightOneAppendMachine n).result sfW1
  have hwLen : wEdges.length = T.length + ((dst, src) :: F).length := hW1len
  have hW1even : ∀ v : Fin n, Even (edgeListDegree (stripWeights wEdges) v) := by
    intro v
    rw [hW1deg v, edgeListDegree_cons]
    have hdegLe : edgeListDegree T v + edgeListDegree F v ≤ G.degree v := by
      rw [G.degree_eq_sum_mult_add_self, edgeListDegree_eq_sum_add_self,
        edgeListDegree_eq_sum_add_self]
      have hsum : ∑ u : Fin n, (edgeCount T v u + edgeCount F v u) ≤ ∑ u : Fin n, G.mult v u :=
        Finset.sum_le_sum fun u _ ↦ hTFle v u
      rw [Finset.sum_add_distrib] at hsum
      have hvv := hTFle v v
      omega
    obtain ⟨b, hb⟩ := hTFeven v
    by_cases hvs : v = src
    · subst hvs
      obtain ⟨a, ha⟩ := (hodd v).mpr (Or.inl rfl)
      rw [ite_eq_right (Ne.symm hne), ite_eq_left rfl]
      exact ⟨a - b + 1, by omega⟩
    · by_cases hvd : v = dst
      · subst hvd
        obtain ⟨a, ha⟩ := (hodd v).mpr (Or.inr rfl)
        rw [ite_eq_left rfl, ite_eq_right hne]
        exact ⟨a - b + 1, by omega⟩
      · have hevG : Even (G.degree v) :=
          Nat.even_iff.mpr (by
            have hno : ¬ Odd (G.degree v) := fun ho ↦ ((hodd v).mp ho).elim hvs hvd
            rw [Nat.odd_iff] at hno; omega)
        obtain ⟨a, ha⟩ := hevG
        rw [ite_eq_right (Ne.symm hvd), ite_eq_right (Ne.symm hvs)]
        exact ⟨a - b, by omega⟩
  obtain ⟨sfH, hexecH, hHvalid, hHperm, hHmatch, hHdisj⟩ :=
    hierholzerMachine_executesWithin G wEdges (2 * n + 1)
      (by simp only [List.length_cons] at hwLen; omega) hW1even
  have hwNe : wEdges ≠ [] := by
    intro h0; have : wEdges.length = 0 := by rw [h0]; rfl
    simp only [List.length_cons] at hwLen; omega
  have hwConn : (edgesToAdjArray (stripWeights wEdges)).toGraph.Connected := by
    refine connected_of_parentEdges_le G (stripWeights wEdges) hconn fun u v ↦ ?_
    rw [← hTeq, hW1cnt u v]; omega
  obtain ⟨⟨c1, c2⟩, hcsEq, _, hcWalk, hcSpan, hcCnt, _⟩ :=
    hierholzer_connected_single_circuit wEdges hwNe hwConn
      ((hierholzerMachine n).result sfH) hHvalid hHperm hHmatch hHdisj
  have hcLen : c2.length ≤ 2 * n + 1 := by
    have h1 := hHperm.length_eq
    rw [hcsEq] at h1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, length_idEdgeIds,
      List.length_range] at h1
    simp only [List.length_cons] at hwLen; omega
  obtain ⟨sfExt, hexecExt, hresExt⟩ :=
    extractSingleCircuitMachine_executesWithin v0 G c1 c2 (2 * n + 1) hcLen
  have hS4aInner : (((weightOneAppendMachine n).comp (hierholzerMachine n)).comp
      (extractSingleCircuitMachine v0)).ExecutesWithin G (T, (dst, src) :: F)
      (17 * n + 14) (28 * n + 30) (.inr sfExt) [] := by
    have h4a := hexecW1.comp hexecH
    have h4b := h4a.comp (show (extractSingleCircuitMachine v0).ExecutesWithin G
      (((weightOneAppendMachine n).comp (hierholzerMachine n)).result (.inr sfH))
      (4 * n + 4) (8 * n + 9) sfExt [] by
      change (extractSingleCircuitMachine v0).ExecutesWithin G ((hierholzerMachine n).result sfH)
        _ _ _ _
      rw [hcsEq]; exact hexecExt.mono (by omega) (by omega))
    rw [List.nil_append, List.nil_append] at h4b
    exact h4b.mono (by omega) (by omega)
  have hS4a := (hS4aInner.carry encPair hInjPair hPairEnc).preMap (x := ((src, dst), (T, F)))
    (fun x : (Fin n × Fin n) × (List (Fin n × Fin n) × List (Fin n × Fin n)) ↦
      (x.1, (x.2.1, (x.1.2, x.1.1) :: x.2.2)))
  -- Stage 4b: rotate and drop dummy edge `(dst, src)` via `openTrailExtractMachine`
  let C := stripIdWeights c2
  have hClen : C.length ≤ 2 * n + 1 := by rw [length_stripIdWeights]; exact hcLen
  have hChas : 0 < edgeCount C src dst := by
    rw [hcCnt src dst, hW1cnt src dst, edgeCount_cons, ite_eq_left Sym2.eq_swap]; omega
  obtain ⟨sfOpen, hexecOpen, hWopen, hWopenLen, hWopenSpan, hWopenCnt⟩ :=
    openTrailExtractMachine_executesWithin G hne hClen hcWalk hChas
  let S := (openTrailExtractMachine n).result sfOpen
  have hS4b := (hexecOpen.carry (fun x : Fin n ↦ [x.val])
    (fun a b h ↦ Fin.ext (List.cons.inj h).1) (le_refl 1)).preMap (x := ((src, dst), (c1, C)))
    (fun x : (Fin n × Fin n) × (Fin n × List (Fin n × Fin n)) ↦
      (x.1.1, (x.1.1, x.1.2, x.2.2)))
  -- Stage 5: `firstVisitSplitMachine` on `(src, S)`
  have hSlen' : S.length + 1 = C.length := hWopenLen
  have hSlen : S.length ≤ 2 * n := by omega
  have hSspan : ∀ v : Fin n, v ∈ walkVertices src S := fun v ↦ hWopenSpan v (hcSpan v)
  obtain ⟨sfFV, hexecFV, hro, hor, hord0, hflat, hseg, hlast⟩ :=
    firstVisitSplitMachine_executesWithin G hSlen hWopen hSspan
  let sp : SetupSplit n := (sfFV.order, sfFV.rank, sfFV.segs)
  -- Stage 6: `setupReorderSkeletonMachine`
  have hScntEq : ∀ u v : Fin n, edgeCount S u v = edgeCount T u v + edgeCount F u v := by
    intro u v
    have h1 : edgeCount S u v + (if s(u, v) = s(src, dst) then 1 else 0) = edgeCount C u v :=
      hWopenCnt u v
    rw [hcCnt u v, hW1cnt u v, edgeCount_cons] at h1
    dsimp only at h1
    by_cases h : s(u, v) = s(src, dst)
    · rw [ite_eq_left h,
        ite_eq_left (by rw [Sym2.eq_swap (a := dst) (b := src)]; exact h.symm)] at h1
      omega
    · rw [ite_eq_right h,
        ite_eq_right (fun hEq ↦ h (by
          rw [Sym2.eq_swap (a := src) (b := dst)]; exact hEq.symm))] at h1
      omega
  have hSleG : ∀ u v : Fin n, edgeCount ((List.finRange n).flatMap sp.2.2) u v ≤ G.mult u v := by
    intro u v; change edgeCount ((List.finRange n).flatMap sfFV.segs) u v ≤ _
    rw [hflat, hScntEq u v]; exact hTFle u v
  have hSeven : ∀ v : Fin n,
      Even (G.degree v - edgeListDegree ((List.finRange n).flatMap sp.2.2) v) := by
    intro v
    have hdegEq : edgeListDegree ((List.finRange n).flatMap sp.2.2) v =
        edgeListDegree T v + edgeListDegree F v := by
      change edgeListDegree ((List.finRange n).flatMap sfFV.segs) v = _
      rw [hflat, edgeListDegree_eq_sum_add_self, edgeListDegree_eq_sum_add_self,
        edgeListDegree_eq_sum_add_self, Finset.sum_congr rfl fun u _ ↦ hScntEq v u,
        Finset.sum_add_distrib, hScntEq v v]
      omega
    rw [hdegEq]; exact hTFeven v
  obtain ⟨sfReo, hexecReo, hInv, hspEq⟩ :=
    setupReorderSkeletonMachine_executesWithin G sp dst hnPos hro hor hseg hlast
      (by change ((List.finRange n).flatMap sfFV.segs).length ≤ _; rw [hflat]; exact hSlen)
      hSleG hSeven
  -- Compose all stages
  have hresSTF : (((setupTreeAndForestMachine n).carry (Fin n × Fin n) encPair hInjPair).preMap
      fun p ↦ (p, ())).result ((src, dst), sfTF) = ((src, dst), (T, F)) := by
    change ((src, dst), (setupTreeAndForestMachine n).result sfTF) = _
    rw [hresTF]
  have h1 := hSTF.comp (hresSTF.symm ▸ hS4a)
  have hres4a : (((setupTreeAndForestMachine n).carry (Fin n × Fin n) encPair hInjPair).preMap
      (fun p ↦ (p, ())) |>.comp ((((weightOneAppendMachine n).comp (hierholzerMachine n)).comp
        (extractSingleCircuitMachine v0)).carry (Fin n × Fin n) encPair hInjPair |>.preMap
        fun x ↦ (x.1, (x.2.1, (x.1.2, x.1.1) :: x.2.2)))).result (.inr ((src, dst), .inr sfExt)) =
      ((src, dst), (c1, C)) := by
    change ((src, dst), ((extractSingleCircuitMachine v0).result sfExt)) = ((src, dst), (c1, C))
    rw [hresExt]
  have h2 := h1.comp (by rw [hres4a]; exact hS4b)
  have h3 := h2.comp (by
    change (firstVisitSplitMachine n).ExecutesWithin G (src, S) _ _ _ _
    exact hexecFV)
  have h4 := h3.comp (by
    change (setupReorderSkeletonMachine n).ExecutesWithin G sp _ _ _ _
    exact hexecReo)
  refine ⟨.inr sfReo, ?_, ?_, ?_⟩
  · rw [List.nil_append, List.nil_append, List.nil_append, List.nil_append] at h4
    exact h4.mono (by omega) (by omega)
  · change SetupInvariant G ((setupReorderSkeletonMachine n).result sfReo) dst
    exact hInv
  · change ((setupReorderSkeletonMachine n).result sfReo).1.1 ⟨0, hnPos⟩ = src
    rw [hspEq]; exact hord0

end SetupPhase

end Papers.arxiv_2608_19081

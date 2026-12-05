module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Steffen Staab,
   "Causality and Minimal Supports in Recursive Datalog", arXiv:2607.16443,
   https://arxiv.org/abs/2607.16443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16443.Reachability
public import Papers.arxiv_2607_16443.Separation
public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformFlow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Directed Edge-Cut Computation and Corollary `cor:compact`

This module formalizes the algorithmic max-flow/min-cut connection (`main.tex:592, 601-610`) and
Corollary `cor:compact` of Thapa and Staab, *Causality and Minimal Supports in Recursive Datalog*
(`arXiv:2607.16443`):

* **Unit-capacity max-flow/min-cut equals `λ_G(s, t)`**: for any finite directed graph `G` and
  distinct vertices `s ≠ t`, every minimum `s`–`t` cut `S` of the unit-capacity flow network
  `unitNetwork G s t` satisfies `minDirEdgeCut G s t = (unitNetwork G s t).cutCapacity S`
  (`minDirEdgeCut_eq_cutCapacity_of_isMinCut`), and the maximum flow value equals `λ_G(s, t)`
  (`exists_maxFlow_eq_minDirEdgeCut`).
* **Polynomial-time Turing machine for reachability deletion robustness**: for encoded directed
  graph reachability instances `DigraphReachInstance`, the exact robustness radius
  `DigraphReachInstance.reachRobustness` (which equals `r_{Π_tc, D_G, Path(s, t)} = λ_G(s, t)` on
  every valid instance via Theorem `thm:reachability`) is computable in polynomial time on a
  multi-tape Turing machine (`computableInPolyTime_reachRobustness`), proved by simulating the
  uniform `O((n + 1) ^ 5)` Word-RAM Edmonds–Karp solver (`exists_edmondsKarp_program`) through
  Cook–Reckhow simulation (`turingComputableInPolyTime_of_width`).
* **Corollary `cor:compact` (`cor_compact`)**: on the layered graph family `(∅, D_r, A_r)` from
  Theorem `thm:separation`, `|D_r| = 4r` and `|S_{Π_tc, D_r, A_r}| = 2^r = 2^{|D_r|/4}`, while the
  exact robustness radius `r_{Π_tc, D_r, A_r} = (layeredReachInstance r).reachRobustness` is
  computed in polynomial time by the general max-flow/min-cut Turing machine without enumerating
  the exponentially large support family.
-/

public section

namespace Papers.arxiv_2607_16443

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.EdmondsKarp
open Cslib.Algorithms.WordRAM.Karger
open Cslib.Complexity
open Cslib.WordRAM
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Unit-capacity flow network and Max-Flow/Min-Cut equality with `λ_G(s, t)` -/

section UnitFlow

variable {V : Type*}

/-- The unit-capacity flow network associated with a directed graph `G` and terminals `s, t`
(`main.tex:592, 610`). -/
def unitNetwork (G : Digraph V) [DecidableRel G.Adj] (s t : V) : Network V where
  cap u v := if G.Adj u v then 1 else 0
  s := s
  t := t

theorem unitNetwork_s (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    (unitNetwork G s t).s = s := by rfl

theorem unitNetwork_t (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    (unitNetwork G s t).t = t := by rfl

theorem unitNetwork_cap (G : Digraph V) [DecidableRel G.Adj] (s t u v : V) :
    (unitNetwork G s t).cap u v = if G.Adj u v then 1 else 0 := by rfl

theorem unitNetwork_cap_le_one (G : Digraph V) [DecidableRel G.Adj] (s t u v : V) :
    (unitNetwork G s t).cap u v ≤ 1 := by
  rw [unitNetwork_cap]
  split_ifs <;> omega

/-- The capacity of any vertex subset `S` in `unitNetwork G s t` equals the number of arcs of `G`
leaving `S`. -/
theorem cutCapacity_unitNetwork [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (s t : V) (S : Finset V) :
    (unitNetwork G s t).cutCapacity S = (G.outArcs S).card := by
  rw [Digraph.outArcs, Finset.card_filter, Finset.sum_product]
  rfl

/-- Every vertex `s`–`t` cut induces a directed `s`–`t` edge cut `G.outArcs S`. -/
theorem isDirEdgeCut_outArcs [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {s t : V} {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) :
    IsDirEdgeCut G s t (G.outArcs S) :=
  isDirEdgeCut_iff.mpr ⟨fun _ he => (Digraph.mem_outArcs.mp he).2.2, G.isArcCut_outArcs hs ht⟩

/-- Every minimum `s`–`t` cut of `unitNetwork G s t` has capacity equal to the minimum directed
`s`–`t` edge cut size `λ_G(s, t)` (`minDirEdgeCut G s t`). -/
theorem minDirEdgeCut_eq_cutCapacity_of_isMinCut [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    {S : Finset V} (hmin : (unitNetwork G s t).IsMinCut S) :
    minDirEdgeCut G s t = (unitNetwork G s t).cutCapacity S := by
  apply le_antisymm
  · have hcut : IsDirEdgeCut G s t (G.outArcs S) := isDirEdgeCut_outArcs G hmin.1.1 hmin.1.2
    have hle : (minDirEdgeCut G s t : ℕ∞) ≤ ((G.outArcs S).card : ℕ∞) := by
      rw [coe_minDirEdgeCut G hst]
      exact minDirEdgeCutENat_le_card hcut
    rw [← cutCapacity_unitNetwork G s t S] at hle
    exact ENat.natCast_le_natCast.mp hle
  · obtain ⟨S₀, hs₀, ht₀, P, hP, hdisj⟩ := exists_arcDisjoint_eq_outArcs G hst
    have hS₀_cut : (unitNetwork G s t).IsCut S₀ := ⟨hs₀, ht₀⟩
    have hmin_le : (unitNetwork G s t).cutCapacity S ≤ (G.outArcs S₀).card := by
      rw [← cutCapacity_unitNetwork G s t S₀]
      exact hmin.2 S₀ hS₀_cut
    have hle_min : ((G.outArcs S₀).card : ℕ∞) ≤ (minDirEdgeCut G s t : ℕ∞) := by
      rw [coe_minDirEdgeCut G hst, le_minDirEdgeCutENat_iff]
      intro C hC
      exact ENat.natCast_le_natCast.mpr
        (G.card_le_card_of_arcDisjoint_of_isArcCut hP hdisj (isDirEdgeCut_iff.mp hC).2)
    exact hmin_le.trans (ENat.natCast_le_natCast.mp hle_min)

/-- **Max-Flow / Min-Cut for directed edge connectivity**: in `unitNetwork G s t` (`s ≠ t`),
there exist a maximum flow `f` and a minimum cut `S` whose value equals `λ_G(s, t)`. -/
theorem exists_maxFlow_eq_minDirEdgeCut [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    ∃ (f : (unitNetwork G s t).Flow) (S : Finset V),
      f.IsMaxFlow ∧ (unitNetwork G s t).IsMinCut S ∧
      f.value = (minDirEdgeCut G s t : ℤ) := by
  obtain ⟨f, S, hmax, hmin, hval⟩ := Network.exists_maxFlow_eq_minCut (N := unitNetwork G s t) hst
  exact ⟨f, S, hmax, hmin, by rw [hval, minDirEdgeCut_eq_cutCapacity_of_isMinCut G hst hmin]⟩

end UnitFlow

/-! ### Encoded directed-graph reachability instances and polynomial-time Edmonds–Karp -/

/-- An encoded directed-graph reachability instance `(G, s, t)` over natural-number vertex labels.
Its declared vertex set is `graph.vertices` (deduplicated via `graph.distinctVertices`) and its
directed edges are the pairs `(u, v) ∈ graph.edges` between declared vertices. -/
@[ext]
structure DigraphReachInstance where
  /-- The underlying vertex and directed-edge lists. -/
  graph : Graph
  /-- The source vertex label `s`. -/
  s : ℕ
  /-- The target vertex label `t`. -/
  t : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `DigraphReachInstance` as a framed triple `(graph, (s, t))`. -/
def encDigraphReachInstance : DigraphReachInstance ↪ List Bool where
  toFun x := encPair encGraph (encPair encNat encNat) (x.graph, x.s, x.t)
  inj' x y h := by
    have hpair := (encPair encGraph (encPair encNat encNat)).injective h
    rcases x with ⟨g₁, s₁, t₁⟩
    rcases y with ⟨g₂, s₂, t₂⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl, rfl⟩
    rfl

namespace DigraphReachInstance

/-- Validity condition for a directed-graph reachability instance: both terminals `s, t` are
declared vertices and `s ≠ t`. -/
def IsValid (x : DigraphReachInstance) : Prop :=
  x.s ∈ x.graph.vertices ∧ x.t ∈ x.graph.vertices ∧ x.s ≠ x.t

instance instDecidableIsValid (x : DigraphReachInstance) : Decidable x.IsValid :=
  inferInstanceAs (Decidable (x.s ∈ x.graph.vertices ∧ x.t ∈ x.graph.vertices ∧ x.s ≠ x.t))

theorem isValid_iff {x : DigraphReachInstance} :
    x.IsValid ↔ x.s ∈ x.graph.vertices ∧ x.t ∈ x.graph.vertices ∧ x.s ≠ x.t := by rfl

/-- The directed graph on `Fin x.graph.distinctVertices.length` induced by `x.graph`. -/
def toDigraph (x : DigraphReachInstance) : Digraph (Fin x.graph.distinctVertices.length) where
  Adj u v := (x.graph.distinctVertices[u.1], x.graph.distinctVertices[v.1]) ∈ x.graph.edges

instance instDecidableRelToDigraph (x : DigraphReachInstance) : DecidableRel x.toDigraph.Adj :=
  fun u v =>
    inferInstanceAs (Decidable
      ((x.graph.distinctVertices[u.1], x.graph.distinctVertices[v.1]) ∈ x.graph.edges))

theorem toDigraph_adj_iff (x : DigraphReachInstance)
    (u v : Fin x.graph.distinctVertices.length) :
    x.toDigraph.Adj u v ↔
      (x.graph.distinctVertices[u.1], x.graph.distinctVertices[v.1]) ∈ x.graph.edges := by rfl

/-- Position of `s` in `x.graph.distinctVertices` for a valid instance `x`. -/
def sIdx {x : DigraphReachInstance} (h : x.IsValid) : Fin x.graph.distinctVertices.length :=
  ⟨x.graph.distinctVertices.idxOf x.s,
    List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr h.1)⟩

/-- Position of `t` in `x.graph.distinctVertices` for a valid instance `x`. -/
def tIdx {x : DigraphReachInstance} (h : x.IsValid) : Fin x.graph.distinctVertices.length :=
  ⟨x.graph.distinctVertices.idxOf x.t,
    List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr h.2.1)⟩

theorem distinctVertices_sIdx {x : DigraphReachInstance} (h : x.IsValid) :
    x.graph.distinctVertices[(x.sIdx h).1]'(x.sIdx h).2 = x.s :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr h.1))

theorem distinctVertices_tIdx {x : DigraphReachInstance} (h : x.IsValid) :
    x.graph.distinctVertices[(x.tIdx h).1]'(x.tIdx h).2 = x.t :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr h.2.1))

theorem sIdx_ne_tIdx {x : DigraphReachInstance} (h : x.IsValid) : x.sIdx h ≠ x.tIdx h := by
  intro heq
  have hval : (x.sIdx h).1 = (x.tIdx h).1 := congrArg Fin.val heq
  have hs := x.distinctVertices_sIdx h
  have ht := x.distinctVertices_tIdx h
  apply h.2.2
  rw [← hs, ← ht]
  congr 1

/-- The exact reachability deletion-robustness radius `λ_G(s, t)` (`= r_{Π_tc, D_G, Path(s, t)}`)
on valid instances, and `0` on invalid inputs. -/
noncomputable def reachRobustness (x : DigraphReachInstance) : ℕ :=
  if h : x.IsValid then minDirEdgeCut x.toDigraph (x.sIdx h) (x.tIdx h) else 0

theorem reachRobustness_of_isValid {x : DigraphReachInstance} (h : x.IsValid) :
    x.reachRobustness = minDirEdgeCut x.toDigraph (x.sIdx h) (x.tIdx h) := by
  simp [reachRobustness, h]

theorem reachRobustness_of_not_isValid {x : DigraphReachInstance} (h : ¬ x.IsValid) :
    x.reachRobustness = 0 := by
  simp [reachRobustness, h]

/-- On every valid directed-graph instance `x`, `x.reachRobustness` equals the Datalog
deletion-robustness radius `r_{Π_tc, D_G, Path(s, t)}` (`thm:reachability`). -/
theorem robustnessRadius_eq_reachRobustness {x : DigraphReachInstance} (h : x.IsValid) :
    robustnessRadius (tcProg (Fin x.graph.distinctVertices.length))
        (reachabilityInstance x.toDigraph (x.sIdx h) (x.tIdx h)) =
      (x.reachRobustness : ℕ∞) := by
  rw [reachRobustness_of_isValid h]
  exact reachability_robustnessRadius_eq_minDirEdgeCut x.toDigraph (x.sIdx_ne_tIdx h)

end DigraphReachInstance

/-! ### Word-RAM Edmonds–Karp reduction and Cook–Reckhow Turing-machine simulation -/

private def trivialZeroNetwork : Network (Fin 2) where
  cap _ _ := 0
  s := 0
  t := 1

private theorem trivialZeroNetwork_s_ne_t : trivialZeroNetwork.s ≠ trivialZeroNetwork.t := by
  decide

private theorem trivialZeroNetwork_cutCapacity (S : Finset (Fin 2)) :
    trivialZeroNetwork.cutCapacity S = 0 := by
  simp [Network.cutCapacity, trivialZeroNetwork]

private def flowNetworkSize (x : DigraphReachInstance) : ℕ :=
  if x.IsValid then x.graph.distinctVertices.length else 2

private def flowNetwork (x : DigraphReachInstance) : Network (Fin (flowNetworkSize x)) :=
  if h : x.IsValid then
    by
      have hsize : flowNetworkSize x = x.graph.distinctVertices.length := by
        simp [flowNetworkSize, h]
      exact hsize ▸ unitNetwork x.toDigraph (x.sIdx h) (x.tIdx h)
  else
    by
      have hsize : flowNetworkSize x = 2 := by
        simp [flowNetworkSize, h]
      exact hsize ▸ trivialZeroNetwork

private def reachAdjMatrix (x : DigraphReachInstance) : List ℕ :=
  x.graph.distinctVertices.flatMap fun u =>
    x.graph.distinctVertices.map fun v => if decide ((u, v) ∈ x.graph.edges) then 1 else 0

private def encodeReachFlowValid (x : DigraphReachInstance) : List ℕ :=
  x.graph.distinctVertices.length ::
    x.graph.distinctVertices.idxOf x.s ::
    x.graph.distinctVertices.idxOf x.t ::
    reachAdjMatrix x

/-- Row-major Word-RAM Edmonds–Karp input encoding `n :: s :: t :: capMatrix` for a
`DigraphReachInstance`. Invalid inputs are mapped to the trivial 2-vertex 0-capacity network
`[2, 0, 1, 0, 0, 0, 0]`, whose minimum cut capacity is `0`. -/
def encodeReachFlow (x : DigraphReachInstance) : List ℕ :=
  if decide (x.s ∈ x.graph.vertices) && decide (x.t ∈ x.graph.vertices) && decide (x.s ≠ x.t) then
    encodeReachFlowValid x
  else
    [2, 0, 1, 0, 0, 0, 0]

private theorem encodeFlowInput_cast {n m : ℕ} (h : n = m) (N : Network (Fin n)) :
    encodeFlowInput (h ▸ N) = encodeFlowInput N := by
  subst h
  rfl

private theorem flatMap_adj_eq_flattenMatrix (x : DigraphReachInstance) (h : x.IsValid) :
    reachAdjMatrix x =
      flattenMatrix (unitNetwork x.toDigraph (x.sIdx h) (x.tIdx h)).cap := by
  unfold reachAdjMatrix
  set vs := x.graph.distinctVertices
  set n := vs.length
  have hrowLen : ∀ u ∈ vs,
      (vs.map fun v => if decide ((u, v) ∈ x.graph.edges) then 1 else 0).length = n := by
    intro u _
    simp [n]
  have hlen :
      (vs.flatMap fun u => vs.map fun v =>
        if decide ((u, v) ∈ x.graph.edges) then 1 else 0).length = n * n := by
    rw [List.length_flatMap]
    have hmap :
        (vs.map fun u => (vs.map fun v =>
          if decide ((u, v) ∈ x.graph.edges) then 1 else 0).length) = List.replicate n n := by
      refine List.ext_getElem (by simp [n]) fun i hi _ => ?_
      simp [n]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  refine List.ext_getElem (by rw [hlen, length_flattenMatrix]) fun k hk₁ hk₂ => ?_
  rw [hlen] at hk₁
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 => by simp [hn0] at hk₁
  have hi : k / n < n := Nat.div_lt_of_lt_mul hk₁
  have hj : k % n < n := Nat.mod_lt k hn_pos
  have hk_eq : k = (k / n) * n + (k % n) := (Nat.div_add_mod' k n).symm
  have hgetL :
      (vs.flatMap fun u => vs.map fun v =>
        if decide ((u, v) ∈ x.graph.edges) then 1 else 0)[k]? =
      some (if decide ((vs[k / n], vs[k % n]) ∈ x.graph.edges) then 1 else 0) := by
    conv_lhs => rw [hk_eq]
    rw [List.getElem?_flatMap_mul_add vs _ n hrowLen hi hj]
    rw [List.getElem?_eq_getElem (by simpa [n] using hj), List.getElem_map]
  have hL :
      (vs.flatMap fun u => vs.map fun v =>
        if decide ((u, v) ∈ x.graph.edges) then 1 else 0)[k]'(by rw [hlen]; exact hk₁) =
      if decide ((vs[k / n], vs[k % n]) ∈ x.graph.edges) then 1 else 0 := by
    have h1 := List.getElem?_eq_getElem (l := vs.flatMap fun u => vs.map fun v =>
      if decide ((u, v) ∈ x.graph.edges) then 1 else 0) (i := k) (by rw [hlen]; exact hk₁)
    rw [hgetL] at h1
    exact Option.some.inj h1.symm
  have hR :
      (flattenMatrix (unitNetwork x.toDigraph (x.sIdx h) (x.tIdx h)).cap)[k]'hk₂ =
      if decide ((vs[k / n], vs[k % n]) ∈ x.graph.edges) then 1 else 0 := by
    have hfin := getElem_flattenMatrix (unitNetwork x.toDigraph (x.sIdx h) (x.tIdx h)).cap
      ⟨k / n, hi⟩ ⟨k % n, hj⟩
    have hidx : (k / n) * x.graph.distinctVertices.length + (k % n) = k := hk_eq.symm
    have hgetEq :
        (flattenMatrix (unitNetwork x.toDigraph (x.sIdx h) (x.tIdx h)).cap)[k]'hk₂ =
          (unitNetwork x.toDigraph (x.sIdx h) (x.tIdx h)).cap ⟨k / n, hi⟩ ⟨k % n, hj⟩ := by
      simpa only [hidx] using hfin
    rw [hgetEq, unitNetwork_cap]
    change (if (vs[k / n], vs[k % n]) ∈ x.graph.edges then 1 else 0) = _
    by_cases hmem : (vs[k / n], vs[k % n]) ∈ x.graph.edges <;> simp [hmem]
  rw [hL, hR]

private theorem encodeReachFlow_eq_encodeFlowInput (x : DigraphReachInstance) :
    encodeReachFlow x = encodeFlowInput (flowNetwork x) := by
  unfold encodeReachFlow flowNetwork
  by_cases h : x.IsValid
  · have hcond :
        (decide (x.s ∈ x.graph.vertices) && decide (x.t ∈ x.graph.vertices) &&
          decide (x.s ≠ x.t)) = true := by
      simp [h.1, h.2.1, h.2.2]
    simp only [hcond, ↓reduceIte, dite_eq_left_of_eq_true (eq_true h), encodeFlowInput_cast]
    simp only [encodeReachFlowValid, encodeFlowInput, unitNetwork_s, unitNetwork_t]
    rw [flatMap_adj_eq_flattenMatrix x h]
    rfl
  · have hcond :
        (decide (x.s ∈ x.graph.vertices) && decide (x.t ∈ x.graph.vertices) &&
          decide (x.s ≠ x.t)) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact h ⟨hc.1.1, hc.1.2, hc.2⟩
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, dite_eq_right_of_eq_false (eq_false h),
      encodeFlowInput_cast]
    decide

private theorem flowNetwork_spec (x : DigraphReachInstance) :
    (flowNetwork x).s ≠ (flowNetwork x).t ∧
    (∀ u v, (flowNetwork x).cap u v ≤ 1) ∧
    (∀ S, (flowNetwork x).IsMinCut S → (flowNetwork x).cutCapacity S = x.reachRobustness) := by
  unfold flowNetwork
  by_cases h : x.IsValid
  · have hsize : flowNetworkSize x = x.graph.distinctVertices.length := by
      simp [flowNetworkSize, h]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    generalize_proofs hp
    revert hp
    generalize hN : flowNetworkSize x = m at hsize ⊢
    subst hsize
    intro _
    refine ⟨x.sIdx_ne_tIdx h, unitNetwork_cap_le_one _ _ _, fun S hmin => ?_⟩
    rw [x.reachRobustness_of_isValid h]
    exact (minDirEdgeCut_eq_cutCapacity_of_isMinCut x.toDigraph (x.sIdx_ne_tIdx h) hmin).symm
  · have hsize : flowNetworkSize x = 2 := by
      simp [flowNetworkSize, h]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    generalize_proofs hp
    revert hp
    generalize hN : flowNetworkSize x = m at hsize ⊢
    subst hsize
    intro _
    refine ⟨trivialZeroNetwork_s_ne_t, fun _ _ => by simp [trivialZeroNetwork], fun S _ => ?_⟩
    rw [x.reachRobustness_of_not_isValid h, trivialZeroNetwork_cutCapacity]

private theorem flowNetworkSize_le_encLen (x : DigraphReachInstance) :
    flowNetworkSize x ≤ (encDigraphReachInstance x).length + 2 := by
  have hgraph : (encGraph x.graph).length ≤ (encDigraphReachInstance x).length := by
    change (encGraph x.graph).length ≤
      (encPair encGraph (encPair encNat encNat) (x.graph, x.s, x.t)).length
    simp only [length_encPair]
    omega
  unfold flowNetworkSize
  split_ifs
  · exact (x.graph.length_distinctVertices_le.trans hgraph).trans (Nat.le_add_right _ 2)
  · omega

private theorem computableInPolyTime_reachGraph :
    ComputableInPolyTime (fun x : DigraphReachInstance => x.graph)
      encDigraphReachInstance encGraph :=
  (ComputableInPolyTime.of_eq (f := fun x : DigraphReachInstance => (x.graph, x.s, x.t))
    (encIn := encDigraphReachInstance) (encOut := encPair encGraph (encPair encNat encNat))
    fun _ => rfl).fst'

private theorem computableInPolyTime_reachS :
    ComputableInPolyTime (fun x : DigraphReachInstance => x.s)
      encDigraphReachInstance encNat :=
  (ComputableInPolyTime.of_eq (f := fun x : DigraphReachInstance => (x.graph, x.s, x.t))
    (encIn := encDigraphReachInstance) (encOut := encPair encGraph (encPair encNat encNat))
    fun _ => rfl).snd'.fst'

private theorem computableInPolyTime_reachT :
    ComputableInPolyTime (fun x : DigraphReachInstance => x.t)
      encDigraphReachInstance encNat :=
  (ComputableInPolyTime.of_eq (f := fun x : DigraphReachInstance => (x.graph, x.s, x.t))
    (encIn := encDigraphReachInstance) (encOut := encPair encGraph (encPair encNat encNat))
    fun _ => rfl).snd'.snd'

private theorem computableInPolyTime_reachAdjMatrix :
    ComputableInPolyTime reachAdjMatrix encDigraphReachInstance (encList encNat) := by
  have hedges : ComputableInPolyTime (fun x : DigraphReachInstance => x.graph.edges)
      encDigraphReachInstance (encList (encPair encNat encNat)) :=
    encGraph_edges_polyTime computableInPolyTime_reachGraph
  have hvs : ComputableInPolyTime (fun x : DigraphReachInstance => x.graph.distinctVertices)
      encDigraphReachInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_reachGraph
  have hcell : ComputableInPolyTime
      (fun p : (DigraphReachInstance × ℕ) × ℕ =>
        if decide ((p.1.2, p.2) ∈ p.1.1.graph.edges) then (1 : ℕ) else 0)
      (encPair (encPair encDigraphReachInstance encNat) encNat) encNat := by
    have hp1 : ComputableInPolyTime
        (fun p : (DigraphReachInstance × ℕ) × ℕ => p.1.1)
        (encPair (encPair encDigraphReachInstance encNat) encNat) encDigraphReachInstance :=
      (fst (encPair encDigraphReachInstance encNat) encNat).fst'
    have hu : ComputableInPolyTime
        (fun p : (DigraphReachInstance × ℕ) × ℕ => p.1.2)
        (encPair (encPair encDigraphReachInstance encNat) encNat) encNat :=
      (fst (encPair encDigraphReachInstance encNat) encNat).snd'
    have hv : ComputableInPolyTime
        (fun p : (DigraphReachInstance × ℕ) × ℕ => p.2)
        (encPair (encPair encDigraphReachInstance encNat) encNat) encNat :=
      snd (encPair encDigraphReachInstance encNat) encNat
    exact (decide_mem (hedges.comp hp1) (hu.prod hv)).ite (const 1) (const 0)
  have hrow : ComputableInPolyTime
      (fun p : DigraphReachInstance × ℕ =>
        p.1.graph.distinctVertices.map fun v =>
          if decide ((p.2, v) ∈ p.1.graph.edges) then (1 : ℕ) else 0)
      (encPair encDigraphReachInstance encNat) (encList encNat) :=
    mapWithInput (hvs.comp (fst encDigraphReachInstance encNat)) hcell
  exact flatMapWithInput hvs hrow

private theorem computableInPolyTime_encodeReachFlowValid :
    ComputableInPolyTime encodeReachFlowValid encDigraphReachInstance (encList encNat) := by
  have hvs : ComputableInPolyTime (fun x : DigraphReachInstance => x.graph.distinctVertices)
      encDigraphReachInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_reachGraph
  have hlen : ComputableInPolyTime
      (fun x : DigraphReachInstance => x.graph.distinctVertices.length)
      encDigraphReachInstance encNat :=
    unary_to_binary.comp ((ComputableInPolyTime.length encNat).comp hvs)
  have hsIdx : ComputableInPolyTime
      (fun x : DigraphReachInstance => x.graph.distinctVertices.idxOf x.s)
      encDigraphReachInstance encNat :=
    unary_to_binary.comp (idxOfWithInput hvs computableInPolyTime_reachS)
  have htIdx : ComputableInPolyTime
      (fun x : DigraphReachInstance => x.graph.distinctVertices.idxOf x.t)
      encDigraphReachInstance encNat :=
    unary_to_binary.comp (idxOfWithInput hvs computableInPolyTime_reachT)
  have h1 := (cons encNat).comp (htIdx.prod computableInPolyTime_reachAdjMatrix)
  have h2 := (cons encNat).comp (hsIdx.prod h1)
  have h3 := (cons encNat).comp (hlen.prod h2)
  exact h3.of_enc_eq fun _ => rfl

/-- Constructing the dense Word-RAM Edmonds–Karp input list from an encoded directed graph
reachability instance is computable in polynomial time. -/
theorem computableInPolyTime_encodeReachFlow :
    ComputableInPolyTime encodeReachFlow encDigraphReachInstance (encList encNat) := by
  have hverts : ComputableInPolyTime (fun x : DigraphReachInstance => x.graph.vertices)
      encDigraphReachInstance (encList encNat) :=
    encGraph_vertices_polyTime computableInPolyTime_reachGraph
  have hcond : ComputableInPolyTime
      (fun x : DigraphReachInstance =>
        decide (x.s ∈ x.graph.vertices) && decide (x.t ∈ x.graph.vertices) && decide (x.s ≠ x.t))
      encDigraphReachInstance encBool :=
    bool_and.comp
      ((bool_and.comp
          ((decide_mem hverts computableInPolyTime_reachS).prod
            (decide_mem hverts computableInPolyTime_reachT))).prod
        (decide_ne computableInPolyTime_reachS computableInPolyTime_reachT))
  exact ComputableInPolyTime.ite hcond computableInPolyTime_encodeReachFlowValid
    (const [2, 0, 1, 0, 0, 0, 0])

/-- **Polynomial-time computability of reachability deletion robustness (`main.tex:592, 601-610`)**:
there is a deterministic polynomial-time multi-tape Turing machine computing
`DigraphReachInstance.reachRobustness` (`= λ_G(s, t) = r_{Π_tc, D_G, Path(s, t)}` on every valid
directed graph) via the uniform Word-RAM Edmonds–Karp maximum-flow/minimum-cut solver, without
enumerating the support family. -/
theorem computableInPolyTime_reachRobustness :
    Turing.MultiTapeTM.ComputableInPolyTime DigraphReachInstance.reachRobustness
      encDigraphReachInstance encNat := by
  obtain ⟨R, C, pc, _, prog, hprog⟩ := exists_edmondsKarp_program
  have hEK : prog.ComputesInTime (fun _ => encodeReachFlow)
      (fun x _ => C * (flowNetworkSize x + 1) ^ 5)
      (fun x w => Fits w (ekWorkspace (flowNetworkSize x)) ∧ Fits w (ekBound (flowNetworkSize x) 1))
      DigraphReachInstance.reachRobustness := by
    intro x w hw _
    obtain ⟨hst, hcap, hminCap⟩ := flowNetwork_spec x
    obtain ⟨y, steps, res, _, hruns, hhalt, hsteps, _, _, hmin, _, _, hres⟩ :=
      hprog (flowNetwork x) 1 w hst hcap hw.1 hw.2
    rw [← encodeReachFlow_eq_encodeFlowInput x] at hruns
    have hres_eq : res = x.reachRobustness := hres.trans (hminCap _ hmin)
    refine ⟨steps + 1, ⟨⟨pc, y⟩, steps, hruns, hres_eq ▸ hhalt, rfl⟩, hsteps⟩
  have hpolyWork : PolyBounded (fun x => (encDigraphReachInstance x).length)
      (fun x => ekWorkspace (flowNetworkSize x) + ekBound (flowNetworkSize x) 1) := by
    refine PolyBounded.of_forall_le 40 3 fun x => ?_
    have hn : flowNetworkSize x ≤ (encDigraphReachInstance x).length + 2 :=
      flowNetworkSize_le_encLen x
    set L := (encDigraphReachInstance x).length
    dsimp only [ekWorkspace, ekBound]
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have hsq : (flowNetworkSize x) * (flowNetworkSize x) ≤ 4 * (L + 1) ^ 2 := by nlinarith
    have hcb : (flowNetworkSize x) * (flowNetworkSize x) * (flowNetworkSize x) ≤
        8 * (L + 1) ^ 3 := by nlinarith
    nlinarith
  have hpolyEnc : PolyBounded (fun x => (encDigraphReachInstance x).length)
      (fun x => (encList encNat (encodeReachFlow x)).length) :=
    computableInPolyTime_encodeReachFlow.polyBounded_length
  obtain ⟨width, hwidth, hwidth_ge⟩ := exists_unary_majorant (encIn := encDigraphReachInstance)
    (u := fun x =>
      ekWorkspace (flowNetworkSize x) + ekBound (flowNetworkSize x) 1 +
        (encList encNat (encodeReachFlow x)).length)
    (hpolyWork.add hpolyEnc)
  have htime : PolyBounded (fun x => (encDigraphReachInstance x).length)
      (fun x => C * (flowNetworkSize x + 1) ^ 5) := by
    refine PolyBounded.of_forall_le (243 * C) 5 fun x => ?_
    have hn : flowNetworkSize x + 1 ≤ 3 * ((encDigraphReachInstance x).length + 1) := by
      have := flowNetworkSize_le_encLen x
      omega
    have hpow : (flowNetworkSize x + 1) ^ 5 ≤
        (3 * ((encDigraphReachInstance x).length + 1)) ^ 5 :=
      Nat.pow_le_pow_left hn 5
    have h3 : (3 * ((encDigraphReachInstance x).length + 1)) ^ 5 =
        243 * ((encDigraphReachInstance x).length + 1) ^ 5 := by ring
    calc C * (flowNetworkSize x + 1) ^ 5
        ≤ C * (243 * ((encDigraphReachInstance x).length + 1) ^ 5) :=
          Nat.mul_le_mul_left C (h3 ▸ hpow)
      _ = 243 * C * ((encDigraphReachInstance x).length + 1) ^ 5 := by ring
  refine hEK.turingComputableInPolyTime_of_width checkedExactOp_polyTime hwidth
    (fun x => ?_) (fun x => ?_) computableInPolyTime_encodeReachFlow htime
  · have hge := hwidth_ge x
    exact ⟨(fits_self (width x)).of_le (by omega), (fits_self (width x)).of_le (by omega)⟩
  · have hge := hwidth_ge x
    exact inputFits_of_length_encList_le (by omega)

/-! ### Specialization to the layered graph family and Corollary `cor:compact` -/

/-- The encoded directed-graph reachability instance for the `r`-layer diamond graph `G_r`
(`main.tex:289-295, 601-610`). -/
def layeredReachInstance (r : ℕ) : DigraphReachInstance where
  graph :=
    { vertices := List.range (2 * r + 2)
      edges :=
        (List.range (2 * r + 2)).flatMap fun u =>
          ((List.range (2 * r + 2)).filter fun v =>
            decide (layeredLayer v = layeredLayer u + 1)).map fun v => (u, v) }
  s := 0
  t := 2 * r + 1

theorem layeredReachInstance_isValid (r : ℕ) : (layeredReachInstance r).IsValid := by
  refine ⟨?_, ?_, ?_⟩
  · simp [layeredReachInstance]
  · simp [layeredReachInstance]
  · dsimp [layeredReachInstance]
    omega

private theorem mem_layeredReachInstance_edges {r u v : ℕ} :
    (u, v) ∈ (layeredReachInstance r).graph.edges ↔
      u < 2 * r + 2 ∧ v < 2 * r + 2 ∧ layeredLayer v = layeredLayer u + 1 := by
  simp only [layeredReachInstance, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hlay⟩, rfl, rfl⟩
    exact ⟨ha, hb, hlay⟩
  · rintro ⟨hu, hv, hlay⟩
    exact ⟨u, hu, v, ⟨hv, hlay⟩, rfl, rfl⟩

/-- Exact robustness radius of the layered instance `layeredInstance r` for `r ≥ 1`:
`r_{Π_tc, D_r, A_r} = 2`. -/
theorem layeredInstance_robustnessRadius {r : ℕ} (hr : 1 ≤ r) :
    robustnessRadius (tcProg ℕ) (layeredInstance r) = 2 := by
  apply le_antisymm
  · let Δ : Database tcSig ℕ := {edgeAtom 0 1, edgeAtom 0 2}
    have hΔsub : Δ ⊆ (layeredInstance r).endog := by
      rw [layeredInstance_endog]
      intro e he
      simp only [Δ, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_layeredDb_iff.mpr ⟨by omega, by omega, by rw [layeredLayer_eq, layeredLayer_eq]⟩
      · exact mem_layeredDb_iff.mpr ⟨by omega, by omega, by rw [layeredLayer_eq, layeredLayer_eq]⟩
    have hDest : IsDestroyingDeletion (tcProg ℕ) (layeredInstance r) Δ := by
      rw [isDestroyingDeletion_iff_isTransversal (P := tcProg ℕ) (I := layeredInstance r),
        isTransversal_iff]
      refine ⟨hΔsub, fun S hS => ?_⟩
      rw [layered_minimalSupports_eq_image r, Finset.mem_image] at hS
      obtain ⟨c, _, rfl⟩ := hS
      have hfirst := layeredSupport_first_mem hr c
      cases hc : c ⟨0, hr⟩
      · refine ⟨edgeAtom 0 1, Finset.mem_inter.mpr ⟨by simp [Δ], ?_⟩⟩
        rw [hc, layeredVertex_eq] at hfirst
        simpa using hfirst
      · refine ⟨edgeAtom 0 2, Finset.mem_inter.mpr ⟨by simp [Δ], ?_⟩⟩
        rw [hc, layeredVertex_eq] at hfirst
        simpa using hfirst
    have hcard : Δ.card ≤ 2 := by
      calc Δ.card ≤ ({edgeAtom 0 2} : Database tcSig ℕ).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    exact (robustnessRadius_le_card hDest).trans (ENat.natCast_le_natCast.mpr hcard)
  · rw [le_robustnessRadius_iff (P := tcProg ℕ) (I := layeredInstance r)]
    intro Δ hΔ
    rw [isDestroyingDeletion_iff_isTransversal (P := tcProg ℕ) (I := layeredInstance r),
      isTransversal_iff] at hΔ
    let Sfalse := layeredSupport r (fun _ => false)
    let Strue := layeredSupport r (fun _ => true)
    have hSf : Sfalse ∈ minimalSupports (tcProg ℕ) (layeredInstance r) := by
      rw [layered_minimalSupports_eq_image r]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hSt : Strue ∈ minimalSupports (tcProg ℕ) (layeredInstance r) := by
      rw [layered_minimalSupports_eq_image r]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨ef, hef⟩ := hΔ.2 Sfalse hSf
    obtain ⟨et, het⟩ := hΔ.2 Strue hSt
    rw [Finset.mem_inter] at hef het
    have hne : ef ≠ et := by
      intro heq
      subst heq
      exact Finset.disjoint_left.mp (layeredSupport_disjoint_const hr) hef.2 het.2
    have hcard : 2 ≤ Δ.card := by
      have hpair : ({ef, et} : Database tcSig ℕ) ⊆ Δ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hef.1
        · exact het.1
      calc 2 = ({ef, et} : Database tcSig ℕ).card := (Finset.card_pair hne).symm
        _ ≤ Δ.card := Finset.card_le_card hpair
    exact ENat.natCast_le_natCast.mpr hcard

/-- Exact value of `(layeredReachInstance r).reachRobustness` for `r ≥ 1`: it equals `2`,
matching `robustnessRadius (tcProg ℕ) (layeredInstance r)`. -/
theorem layeredReachInstance_reachRobustness {r : ℕ} (hr : 1 ≤ r) :
    (layeredReachInstance r).reachRobustness = 2 := by
  set x := layeredReachInstance r
  have hval : x.IsValid := layeredReachInstance_isValid r
  rw [x.reachRobustness_of_isValid hval]
  set G := x.toDigraph
  set s := x.sIdx hval
  set t := x.tIdx hval
  have hst : s ≠ t := x.sIdx_ne_tIdx hval
  have hsVal : x.graph.distinctVertices[s.1]'s.2 = 0 := x.distinctVertices_sIdx hval
  have htVal : x.graph.distinctVertices[t.1]'t.2 = 2 * r + 1 := x.distinctVertices_tIdx hval
  apply le_antisymm
  · have hcut : IsDirEdgeCut G s t (G.outArcs {s}) :=
      isDirEdgeCut_outArcs G (Finset.mem_singleton_self s)
        (fun hmem => hst (Finset.mem_singleton.mp hmem).symm)
    have hle : (minDirEdgeCut G s t : ℕ∞) ≤ ((G.outArcs {s}).card : ℕ∞) := by
      rw [coe_minDirEdgeCut G hst]
      exact minDirEdgeCutENat_le_card hcut
    have hcard : (G.outArcs {s}).card ≤ 2 := by
      let f : Fin x.graph.distinctVertices.length × Fin x.graph.distinctVertices.length → ℕ :=
        fun e => x.graph.distinctVertices[e.2.1]
      have hinj : Set.InjOn f (G.outArcs {s} : Set _) := by
        rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hf
        have hu₁ : u₁ = s := Finset.mem_singleton.mp (Digraph.mem_outArcs.mp h₁).1
        have hu₂ : u₂ = s := Finset.mem_singleton.mp (Digraph.mem_outArcs.mp h₂).1
        have hv : v₁ = v₂ := Fin.ext ((List.Nodup.getElem_inj_iff
          x.graph.nodup_distinctVertices).mp hf)
        exact Prod.ext (hu₁.trans hu₂.symm) hv
      have himg : (G.outArcs {s}).image f ⊆ ({1, 2} : Finset ℕ) := by
        intro w hw
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hw
        have hu : u = s := Finset.mem_singleton.mp (Digraph.mem_outArcs.mp huv).1
        have hadj := (Digraph.mem_outArcs.mp huv).2.2
        rw [DigraphReachInstance.toDigraph_adj_iff, hu, hsVal,
          mem_layeredReachInstance_edges] at hadj
        have hlay := hadj.2.2
        rw [layeredLayer_zero, layeredLayer_eq] at hlay
        change (x.graph.distinctVertices[v.1] + 1) / 2 = 0 + 1 at hlay
        simp only [Finset.mem_insert, Finset.mem_singleton]
        change x.graph.distinctVertices[v.1] = 1 ∨ x.graph.distinctVertices[v.1] = 2
        omega
      calc (G.outArcs {s}).card
          = ((G.outArcs {s}).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({1, 2} : Finset ℕ).card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_le_two
    exact (ENat.natCast_le_natCast.mp hle).trans hcard
  · have hidxOf (v : ℕ) (hv : v < 2 * r + 2) :
        x.graph.distinctVertices.idxOf v < x.graph.distinctVertices.length :=
      List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr (by
        simp [x, layeredReachInstance, hv]))
    let vFin (v : ℕ) (hv : v < 2 * r + 2) : Fin x.graph.distinctVertices.length :=
      ⟨x.graph.distinctVertices.idxOf v, hidxOf v hv⟩
    have hvFin_val (v : ℕ) (hv : v < 2 * r + 2) :
        x.graph.distinctVertices[(vFin v hv).1]'(vFin v hv).2 = v :=
      List.getElem_idxOf (hidxOf v hv)
    let mkPath (b : Bool) : List (Fin x.graph.distinctVertices.length) :=
      s :: ((List.finRange r).map fun j => vFin (layeredVertex j.1 b) (layeredVertex_lt j.2 b)) ++
        [t]
    have hdipath (b : Bool) : G.IsDipath s t (mkPath b) := by
      have hvals : (mkPath b).map (fun idx => x.graph.distinctVertices[idx.1]) =
          0 :: ((List.finRange r).map fun j => layeredVertex j.1 b) ++ [2 * r + 1] := by
        simp only [mkPath, List.cons_append, List.map_cons, List.map_append, List.map_map,
          Function.comp_def, List.map_nil, hvFin_val]
        rw [hsVal, htVal]
      have hvals_strict :
          (0 :: ((List.finRange r).map fun j => layeredVertex j.1 b) ++ [2 * r + 1]).IsChain
            (fun a c => layeredLayer c = layeredLayer a + 1) := by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hlenL :
            (0 :: ((List.finRange r).map fun j => layeredVertex j.1 b) ++ [2 * r + 1]).length =
              r + 2 := by
          simp
        rw [hlenL] at hi
        set L := 0 :: ((List.finRange r).map fun j => layeredVertex j.1 b) ++ [2 * r + 1]
        have hget (k : ℕ) (hk : k < r + 2) :
            layeredLayer (L[k]'(by rw [hlenL]; exact hk)) = k := by
          by_cases hk0 : k = 0
          · subst hk0; simp [L, layeredLayer_zero]
          · by_cases hkr : k = r + 1
            · subst hkr
              have : L[r + 1]'(by rw [hlenL]; omega) = 2 * r + 1 := by
                simp only [L, List.cons_append, List.getElem_cons_succ]
                rw [List.getElem_append_right (by simp)]
                simp
              rw [this, layeredLayer_target]
            · have hk1 : k - 1 < r := by omega
              have hEq : L[k]'(by rw [hlenL]; exact hk) = layeredVertex (k - 1) b := by
                cases k with
                | zero => exact False.elim (hk0 rfl)
                | succ m =>
                  simp only [L, List.cons_append, List.getElem_cons_succ]
                  rw [List.getElem_append_left (by simp; omega)]
                  simp
              rw [hEq, layeredLayer_vertex]
              omega
        rw [hget (i + 1) (by omega), hget i (by omega)]
      have hnodup : (mkPath b).Nodup := by
        refine List.Nodup.of_map (fun idx => layeredLayer x.graph.distinctVertices[idx.1]) ?_
        have hmap_lay :
            (mkPath b).map (fun idx => layeredLayer x.graph.distinctVertices[idx.1]) =
              List.range (r + 2) := by
          have h1 :
              (mkPath b).map (fun idx => layeredLayer x.graph.distinctVertices[idx.1]) =
                ((mkPath b).map fun idx => x.graph.distinctVertices[idx.1]).map layeredLayer := by
            rw [List.map_map]
            rfl
          rw [h1, hvals]
          refine List.ext_getElem (by simp) fun i _ hi₂ => ?_
          rw [List.length_range] at hi₂
          rw [List.getElem_range]
          by_cases hi0 : i = 0
          · subst hi0; simp [layeredLayer_zero]
          · by_cases hir : i = r + 1
            · subst hir
              simp only [List.cons_append, List.map_cons, List.map_append, List.map_map,
                List.getElem_cons_succ]
              rw [List.getElem_append_right (by simp)]
              simp [layeredLayer_target]
            · cases i with
              | zero => exact False.elim (hi0 rfl)
              | succ m =>
                have hm : m < r := by omega
                simp only [List.cons_append, List.map_cons, List.map_append, List.map_map,
                  List.getElem_cons_succ]
                rw [List.getElem_append_left (by simp; omega)]
                simp [layeredLayer_vertex]
        rw [hmap_lay]
        exact List.nodup_range
      have hchain : (mkPath b).IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        rw [DigraphReachInstance.toDigraph_adj_iff, mem_layeredReachInstance_edges]
        have hu_lt : x.graph.distinctVertices[(mkPath b)[i].1] < 2 * r + 2 := by
          have hmem : x.graph.distinctVertices[(mkPath b)[i].1] ∈ x.graph.vertices :=
            Graph.mem_distinctVertices.mp (List.getElem_mem _)
          simpa [x, layeredReachInstance] using hmem
        have hv_lt : x.graph.distinctVertices[(mkPath b)[i + 1].1] < 2 * r + 2 := by
          have hmem : x.graph.distinctVertices[(mkPath b)[i + 1].1] ∈ x.graph.vertices :=
            Graph.mem_distinctVertices.mp (List.getElem_mem _)
          simpa [x, layeredReachInstance] using hmem
        have hstep := (List.isChain_iff_getElem.mp hvals_strict) i
          (by rw [← hvals, List.length_map]; exact hi)
        refine ⟨hu_lt, hv_lt, ?_⟩
        have hgetM (k : ℕ) (hk : k < (mkPath b).length) :
            (0 :: ((List.finRange r).map fun j => layeredVertex j.1 b) ++ [2 * r + 1])[k]'(by
                rw [← hvals, List.length_map]; exact hk) =
              x.graph.distinctVertices[((mkPath b)[k]'hk).1] := by
          have := congrArg (fun l => l[k]?) hvals
          rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
            List.getElem?_eq_getElem (by rw [← hvals, List.length_map]; exact hk)] at this
          exact (Option.some.inj this).symm
        rwa [hgetM i (by omega), hgetM (i + 1) hi] at hstep
      have hlast : (mkPath b).getLast? = some t := by
        dsimp only [mkPath]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil t [])]
        rfl
      exact ⟨hnodup, by simp [mkPath], hlast, hchain⟩
    let P : Fin 2 → List (Fin x.graph.distinctVertices.length) :=
      fun i => if i.1 = 0 then mkPath false else mkPath true
    have hP : ∀ i : Fin 2, G.IsDipath s t (P i) := by
      intro i
      fin_cases i
      · exact hdipath false
      · exact hdipath true
    have hdisj : Digraph.ArcDisjoint P := by
      intro i j hij e hei hej
      have hpar (b : Bool) (he : e ∈ (mkPath b).zip (mkPath b).tail) :
          (x.graph.distinctVertices[e.1.1] ≠ 0 →
            x.graph.distinctVertices[e.1.1] % 2 = if b then 0 else 1) ∧
          (x.graph.distinctVertices[e.2.1] ≠ 2 * r + 1 →
            x.graph.distinctVertices[e.2.1] % 2 = if b then 0 else 1) ∧
          layeredLayer x.graph.distinctVertices[e.2.1] =
            layeredLayer x.graph.distinctVertices[e.1.1] + 1 := by
        have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp (hdipath b).2.2.2) e he
        rw [DigraphReachInstance.toDigraph_adj_iff, mem_layeredReachInstance_edges] at hadj
        have he1 : e.1 ∈ mkPath b := (List.of_mem_zip he).1
        have he2 : e.2 ∈ mkPath b := List.mem_of_mem_tail (List.of_mem_zip he).2
        have hmemPar : ∀ u ∈ mkPath b,
            x.graph.distinctVertices[u.1] = 0 ∨ x.graph.distinctVertices[u.1] = 2 * r + 1 ∨
              x.graph.distinctVertices[u.1] % 2 = if b then 0 else 1 := by
          intro u hu
          simp only [mkPath, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_finRange, true_and, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | ⟨j, rfl⟩ | rfl
          · exact Or.inl hsVal
          · right; right
            rw [hvFin_val _ (layeredVertex_lt j.2 b), layeredVertex_eq]
            cases b <;> simp; omega
          · exact Or.inr (Or.inl htVal)
        refine ⟨fun hne0 => ?_, fun hne1 => ?_, hadj.2.2⟩
        · rcases hmemPar e.1 he1 with h0 | h1 | hmod
          · exact False.elim (hne0 h0)
          · have hlay := hadj.2.2
            rw [h1, layeredLayer_target, layeredLayer_eq] at hlay
            have hlt : x.graph.distinctVertices[e.2.1] < 2 * r + 2 := hadj.2.1
            omega
          · exact hmod
        · rcases hmemPar e.2 he2 with h0 | h1 | hmod
          · have hlay := hadj.2.2
            rw [h0, layeredLayer_zero] at hlay
            omega
          · exact False.elim (hne1 h1)
          · exact hmod
      have he_both :
          e ∈ (mkPath false).zip (mkPath false).tail ∧
            e ∈ (mkPath true).zip (mkPath true).tail := by
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact ⟨hei, hej⟩
        · exact ⟨hej, hei⟩
        · exact False.elim (hij rfl)
      have hf := hpar false he_both.1
      have ht := hpar true he_both.2
      by_cases h0 : x.graph.distinctVertices[e.1.1] = 0
      · have hne1 : x.graph.distinctVertices[e.2.1] ≠ 2 * r + 1 := by
          intro h1
          have hlay := hf.2.2
          rw [h0, h1, layeredLayer_zero, layeredLayer_target] at hlay
          omega
        have h1 := hf.2.1 hne1
        have h2 := ht.2.1 hne1
        simp at h1 h2
        omega
      · have h1 := hf.1 h0
        have h2 := ht.1 h0
        simp at h1 h2
        omega
    have hle : (2 : ℕ∞) ≤ (minDirEdgeCut G s t : ℕ∞) := by
      rw [coe_minDirEdgeCut G hst, le_minDirEdgeCutENat_iff]
      intro C hC
      exact ENat.natCast_le_natCast.mpr
        (G.card_le_card_of_arcDisjoint_of_isArcCut hP hdisj (isDirEdgeCut_iff.mp hC).2)
    exact ENat.natCast_le_natCast.mp hle

/-- **Corollary `cor:compact`** (`main.tex:601-610`):
1. The exact reachability deletion-robustness radius `DigraphReachInstance.reachRobustness`
   (`= λ_G(s, t) = r_{Π_tc, D_G, Path(s, t)}` on every valid directed graph) is computable in
   polynomial time by a single multi-tape Turing machine (via Word-RAM Edmonds–Karp), without
   enumerating minimal supports.
2. On the layered graph family `(∅, D_r, A_r)` (`r ≥ 1`), `|D_r| = 4r` and
   `|S_{Π_tc, D_r, A_r}| = 2^r ≥ 2^{|D_r|/4}` (exponential in `|D_r|`), while the robustness
   radius `r_{Π_tc, D_r, A_r}` equals `(layeredReachInstance r).reachRobustness` (`= 2`). -/
theorem cor_compact :
    Turing.MultiTapeTM.ComputableInPolyTime DigraphReachInstance.reachRobustness
        encDigraphReachInstance encNat ∧
      (∀ (x : DigraphReachInstance) (h : x.IsValid),
        robustnessRadius (tcProg (Fin x.graph.distinctVertices.length))
            (reachabilityInstance x.toDigraph (x.sIdx h) (x.tIdx h)) =
          (x.reachRobustness : ℕ∞)) ∧
      (∀ r : ℕ, 1 ≤ r →
        (layeredInstance r).endog.card = 4 * r ∧
        (minimalSupports (tcProg ℕ) (layeredInstance r)).card = 2 ^ r ∧
        (2 : ℕ) ^ ((layeredInstance r).endog.card / 4) ≤
          (minimalSupports (tcProg ℕ) (layeredInstance r)).card ∧
        robustnessRadius (tcProg ℕ) (layeredInstance r) =
          ((layeredReachInstance r).reachRobustness : ℕ∞)) := by
  refine ⟨computableInPolyTime_reachRobustness,
    fun x h => x.robustnessRadius_eq_reachRobustness h, fun r hr => ?_⟩
  obtain ⟨hD, hS, _, _⟩ := layered_minimalSupports_exact hr
  refine ⟨hD, hS, ?_, ?_⟩
  · rw [hD, hS, Nat.mul_div_cancel_left r (by omega : 0 < 4)]
  · rw [layeredInstance_robustnessRadius hr, layeredReachInstance_reachRobustness hr]
    rfl

end Papers.arxiv_2607_16443

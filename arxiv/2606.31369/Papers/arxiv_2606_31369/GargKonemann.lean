module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, "Constant-factor approximation
   of maximum distance-2 independent set in graphs of bounded merge-width", arXiv:2606.31369,
   https://arxiv.org/abs/2606.31369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2606_31369.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Garg–Könemann Solver for Fractional Distance-2 Packing & Domination

Implements a deterministic polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`)
multiplicative-weights (Garg–Könemann) LP solver on `Cslib.Complexity.Graph` using exact
power-of-two integer weights `2 ^ e(u)` (`e(u) ≤ K = 3 · Nat.size (n + 2)`), producing
simultaneously:

- A feasible fractional `2`-independence weight `gkPrimalWeight G` (`x[v] / K`) achieving a
  `3`-approximation to `\alpha_2^*(G.induced)`:
  `fracDist2IndepNum G.induced ≤ 3 * ∑ v, gkPrimalWeight G v`.
- Polynomial-size integer dual multiplicities `gkDualMult G` (`2 ^ bestE[u]`) and threshold
  `gkDualThresh G ≥ 1` covering every closed neighborhood (`gkDualThresh G ≤ ∑_{u ∈ N[v]} mult u`),
  with total multiplicity `∑ v, gkDualMult G v ≤ 8 * n * (n + 2) ^ 3` (polynomial in `n`) and
  ratio `(∑ v, gkDualMult G v : ℝ) / (gkDualThresh G : ℝ) ≤ 3 * fracDomNum G.induced`.

These primal and dual outputs feed directly into the deterministic polynomial-time greedy
rounding algorithm for MIIS (Theorems 1.1, 3.3, Corollary 3.5) and the probabilistic
polynomial-time multi-round halving algorithm for MDS (Theorems 2.6, 2.7) in
`PolyTimeApprox.lean`.
-/

public section

namespace Papers.arxiv_2606_31369

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Adjacency Helpers on `Cslib.Complexity.Graph` -/

section GraphHelpers

/-- Closed-neighborhood adjacency test on vertex indices `i, j` of `vs = G.distinctVertices`. -/
@[expose] def closedAdjBool (G : Cslib.Complexity.Graph) (vs : List ℕ) (i j : ℕ) : Bool :=
  (i == j) || G.adjBool (vs.getD i 0) (vs.getD j 0)

/-- Distance-`≤ 2` adjacency test on vertex indices `i, j` of `vs = G.distinctVertices`. -/
@[expose] def dist2AdjBool (G : Cslib.Complexity.Graph) (vs : List ℕ) (i j : ℕ) : Bool :=
  closedAdjBool G vs i j ||
    vs.any fun z ↦ G.adjBool (vs.getD i 0) z && G.adjBool z (vs.getD j 0)

theorem closedAdjBool_comm (G : Cslib.Complexity.Graph) (vs : List ℕ) (i j : ℕ) :
    closedAdjBool G vs i j = closedAdjBool G vs j i := by
  simp only [closedAdjBool]
  have h1 : (i == j) = (j == i) := by
    by_cases h : i = j <;> simp [h, eq_comm]
  have h2 : G.adjBool (vs.getD i 0) (vs.getD j 0) = G.adjBool (vs.getD j 0) (vs.getD i 0) := by
    cases h : G.adjBool (vs.getD i 0) (vs.getD j 0)
    · symm
      rw [Cslib.Complexity.Graph.adjBool_eq_false_iff]
      intro hadj
      exact (Cslib.Complexity.Graph.adjBool_eq_false_iff G _ _).mp h hadj.symm
    · symm
      rw [Cslib.Complexity.Graph.adjBool_eq_true_iff]
      exact ((Cslib.Complexity.Graph.adjBool_eq_true_iff G _ _).mp h).symm
  rw [h1, h2]

theorem closedAdjBool_self (G : Cslib.Complexity.Graph) (vs : List ℕ) (i : ℕ) :
    closedAdjBool G vs i i = true := by
  simp [closedAdjBool]

theorem closedAdjBool_eq_true_iff (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    closedAdjBool G G.distinctVertices i.val j.val = true ↔
      G.vertexEquiv j ∈ closedNeighborFinset G.induced (G.vertexEquiv i) := by
  rw [closedAdjBool, Bool.or_eq_true, beq_iff_eq, Cslib.Complexity.Graph.adjBool_eq_true_iff,
    mem_closedNeighborFinset]
  have hi := G.vertexEquiv_apply i
  have hj := G.vertexEquiv_apply j
  rw [← hi, ← hj, ← Cslib.Complexity.Graph.induced_adj]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg G.vertexEquiv (Fin.ext h.symm))
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (congrArg Fin.val (G.vertexEquiv.injective h.symm))
    · exact Or.inr h

theorem dist2AdjBool_eq_true_iff (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    dist2AdjBool G G.distinctVertices i.val j.val = true ↔
      G.vertexEquiv j ∈ metricBallFinset G.induced (G.vertexEquiv i) 2 := by
  rw [dist2AdjBool, Bool.or_eq_true, closedAdjBool_eq_true_iff, mem_closedNeighborFinset,
    mem_metricBallFinset_two_iff, List.any_eq_true]
  have hi := G.vertexEquiv_apply i
  have hj := G.vertexEquiv_apply j
  constructor
  · rintro ((h | h) | ⟨z, hz, hboth⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [Bool.and_eq_true, Cslib.Complexity.Graph.adjBool_eq_true_iff,
        Cslib.Complexity.Graph.adjBool_eq_true_iff] at hboth
      have hzV : z ∈ G.vertices := G.mem_distinctVertices.mp hz
      refine Or.inr (Or.inr ⟨⟨z, hzV⟩, ?_, ?_⟩)
      · rw [Cslib.Complexity.Graph.induced_adj, hi]; exact hboth.1
      · rw [Cslib.Complexity.Graph.induced_adj, hj]; exact hboth.2
  · rintro (h | h | ⟨z, hiz, hzj⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨z.1, G.mem_distinctVertices.mpr z.2, ?_⟩
      rw [Bool.and_eq_true, Cslib.Complexity.Graph.adjBool_eq_true_iff,
        Cslib.Complexity.Graph.adjBool_eq_true_iff, ← hi, ← hj]
      exact ⟨(Cslib.Complexity.Graph.induced_adj).mp hiz,
        (Cslib.Complexity.Graph.induced_adj).mp hzj⟩

theorem dist2AdjBool_self (G : Cslib.Complexity.Graph) (vs : List ℕ) (i : ℕ) :
    dist2AdjBool G vs i i = true := by
  simp [dist2AdjBool, closedAdjBool_self]

theorem dist2AdjBool_comm (G : Cslib.Complexity.Graph) (vs : List ℕ) (i j : ℕ) :
    dist2AdjBool G vs i j = dist2AdjBool G vs j i := by
  simp only [dist2AdjBool, closedAdjBool_comm]
  congr 1
  apply List.any_congr rfl
  intro z
  have h1 : G.adjBool (vs.getD i 0) z = G.adjBool z (vs.getD i 0) := by
    cases h : G.adjBool (vs.getD i 0) z
    · symm
      rw [Cslib.Complexity.Graph.adjBool_eq_false_iff]
      intro hadj
      exact (Cslib.Complexity.Graph.adjBool_eq_false_iff G _ _).mp h hadj.symm
    · symm
      rw [Cslib.Complexity.Graph.adjBool_eq_true_iff]
      exact ((Cslib.Complexity.Graph.adjBool_eq_true_iff G _ _).mp h).symm
  have h2 : G.adjBool z (vs.getD j 0) = G.adjBool (vs.getD j 0) z := by
    cases h : G.adjBool z (vs.getD j 0)
    · symm
      rw [Cslib.Complexity.Graph.adjBool_eq_false_iff]
      intro hadj
      exact (Cslib.Complexity.Graph.adjBool_eq_false_iff G _ _).mp h hadj.symm
    · symm
      rw [Cslib.Complexity.Graph.adjBool_eq_true_iff]
      exact ((Cslib.Complexity.Graph.adjBool_eq_true_iff G _ _).mp h).symm
  rw [h1, h2, Bool.and_comm]

theorem computableInPolyTime_closedAdjBool :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) ↦
        closedAdjBool p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encUnary encUnary)) encBool := by
  unfold closedAdjBool
  have h1 := ComputableInPolyTime.fst (encPair encGraph (encList encNat))
    (encPair encUnary encUnary)
  have h2 := ComputableInPolyTime.snd (encPair encGraph (encList encNat))
    (encPair encUnary encUnary)
  have hG := h1.fst'
  have hvs := h1.snd'
  have hi := h2.fst'
  have hj := h2.snd'
  refine ComputableInPolyTime.bool_or' (ComputableInPolyTime.unary_beq hi hj) ?_
  exact Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG
    (ComputableInPolyTime.listGetDWithInput hvs hi 0)
    (ComputableInPolyTime.listGetDWithInput hvs hj 0)

theorem computableInPolyTime_dist2AdjBool :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) ↦
        dist2AdjBool p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encUnary encUnary)) encBool := by
  unfold dist2AdjBool
  let encP := encPair (encPair encGraph (encList encNat)) (encPair encUnary encUnary)
  have hvs : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) ↦ p.1.2) encP (encList encNat) :=
    (ComputableInPolyTime.fst _ _).snd'
  refine ComputableInPolyTime.bool_or' computableInPolyTime_closedAdjBool ?_
  refine ComputableInPolyTime.anyWithInput hvs ?_
  have hp := ComputableInPolyTime.fst encP encNat
  have hz := ComputableInPolyTime.snd encP encNat
  have hG := hp.fst'.fst'
  have hvs' := hp.fst'.snd'
  have hi := hp.snd'.fst'
  have hj := hp.snd'.snd'
  refine ComputableInPolyTime.bool_and' ?_ ?_
  · exact Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG
      (ComputableInPolyTime.listGetDWithInput hvs' hi 0) hz
  · exact Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG
      hz (ComputableInPolyTime.listGetDWithInput hvs' hj 0)

end GraphHelpers

/-! ### 2. Exact Doubling-Weight Garg–Könemann Algorithm -/

section GKAlgorithm

/-- State of the doubling-weight Garg–Könemann solver:
`(((e, x), bestE), (bestSum, bestMin))`. -/
abbrev GKState := ((List ℕ × List ℕ) × List ℕ) × (ℕ × ℕ)

/-- Canonical Turing-machine encoding of `GKState`:
`e` and `bestE` in unary (each entry `≤ K = O(log n)`), `x`, `bestSum`, `bestMin` in binary. -/
abbrev encGKState : GKState ↪ List Bool :=
  encPair
    (encPair (encPair (encList encUnary) (encList encNat)) (encList encUnary))
    (encPair encNat encNat)

/-- Exponent cap `K = 3 · Nat.size (|V| + 2)`, ensuring `2 ^ K ≤ 8 * (n + 2) ^ 3` and
`K * log 2 - log n ≥ K / 3`. -/
@[expose] def gkK (G : Cslib.Complexity.Graph) : ℕ :=
  3 * (G.distinctVertices.length + 2).size

/-- Total weight `Φ(e) = ∑_u 2 ^ e[u]` of an exponent vector `e`. -/
@[expose] def gkWeightSum (e : List ℕ) : ℕ :=
  (e.map fun a ↦ 2 ^ a).sum

/-- Closed-neighborhood weight `W_N(e, v) = ∑_{u ∈ N[v]} 2 ^ e[u]` for vertex index `v`. -/
@[expose] def gkNbdWeight (G : Cslib.Complexity.Graph) (vs : List ℕ) (e : List ℕ) (v : ℕ) : ℕ :=
  (e.zipIdx.map fun p ↦ if closedAdjBool G vs p.2 v then 2 ^ p.1 else 0).sum

/-- Index `v* < vs.length` minimizing `gkNbdWeight G vs e v`. -/
@[expose] def gkMinNbdIdx (G : Cslib.Complexity.Graph) (vs : List ℕ) (e : List ℕ) : ℕ :=
  (List.range vs.length).foldl
    (fun best j ↦ if gkNbdWeight G vs e j < gkNbdWeight G vs e best then j else best) 0

/-- Initial Garg–Könemann state for graph `G`. -/
@[expose] def gkInit (G : Cslib.Complexity.Graph) : GKState :=
  let n := G.distinctVertices.length
  (((List.replicate n 0, List.replicate n 0), List.replicate n 0), (n, 1))

/-- One Garg–Könemann iteration step on parameter `(G, vs, K)`. -/
@[expose] def gkStep (par : (Cslib.Complexity.Graph × List ℕ) × ℕ) (st : GKState) : GKState :=
  let G := par.1.1
  let vs := par.1.2
  let K := par.2
  let e := st.1.1.1
  let x := st.1.1.2
  let bestE := st.1.2
  let bestSum := st.2.1
  let bestMin := st.2.2
  if e.any (fun a ↦ decide (K ≤ a)) then st
  else
    let curSum := gkWeightSum e
    let vStar := gkMinNbdIdx G vs e
    let curMin := gkNbdWeight G vs e vStar
    let better := decide (curSum * bestMin < bestSum * curMin)
    let bestE' := if better then e else bestE
    let bestSum' := if better then curSum else bestSum
    let bestMin' := if better then curMin else bestMin
    let e' := e.zipIdx.map fun p ↦ if closedAdjBool G vs p.2 vStar then p.1 + 1 else p.1
    let x' := x.zipIdx.map fun p ↦ if p.2 == vStar then p.1 + 1 else p.1
    (((e', x'), bestE'), (bestSum', bestMin'))

/-- Run `|V| · K` iterations of the doubling-weight Garg–Könemann solver. -/
@[expose] def gkRun (G : Cslib.Complexity.Graph) : GKState :=
  let vs := G.distinctVertices
  let K := gkK G
  (gkStep ((G, vs), K))^[vs.length * K] (gkInit G)

/-- Integer primal vector `x : List ℕ` produced by `gkRun G`. -/
@[expose] def gkPrimalCounts (G : Cslib.Complexity.Graph) : List ℕ := (gkRun G).1.1.2

/-- Integer dual exponent vector `bestE : List ℕ` produced by `gkRun G`. -/
@[expose] def gkDualExps (G : Cslib.Complexity.Graph) : List ℕ := (gkRun G).1.2

/-- Integer dual threshold `bestMin : ℕ` produced by `gkRun G`. -/
@[expose] def gkDualThresh (G : Cslib.Complexity.Graph) : ℕ := (gkRun G).2.2

/-- Integer dual sum `bestSum : ℕ` produced by `gkRun G`. -/
@[expose] def gkDualSum (G : Cslib.Complexity.Graph) : ℕ := (gkRun G).2.1

/-- Real fractional `2`-independence weight on `G.induced`: `w(v) = x[v] / K`. -/
@[expose] noncomputable def gkPrimalWeight (G : Cslib.Complexity.Graph) :
    {v // v ∈ G.vertices} → ℝ :=
  fun v ↦ (((gkPrimalCounts G).getD (G.vertexEquiv.symm v).val 0 : ℕ) : ℝ) / (gkK G : ℝ)

/-- Integer dual multiplicity `2 ^ bestE[v]` on `G.induced`. -/
@[expose] def gkDualMult (G : Cslib.Complexity.Graph) : {v // v ∈ G.vertices} → ℕ :=
  fun v ↦ 2 ^ ((gkDualExps G).getD (G.vertexEquiv.symm v).val 0)

/-! ### 3. Arithmetic & Sum Identities for `gkWeightSum`, `gkNbdWeight`, `gkMinNbdIdx` -/

private theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem list_sum_eq_finset (l : List ℕ) :
    l.sum = ∑ i : Fin l.length, l.getD i.val 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ih]

/-- Upper bound `2 ^ gkK G ≤ 8 · (|V| + 2)^3`. -/
theorem two_pow_gkK_le (G : Cslib.Complexity.Graph) :
    2 ^ gkK G ≤ 8 * (G.distinctVertices.length + 2) ^ 3 := by
  set n := G.distinctVertices.length
  have hsz : 2 ^ (n + 2).size ≤ 2 * (n + 2) := by
    have hpos : 0 < (n + 2).size := Nat.size_pos.mpr (by omega)
    have hprev : 2 ^ ((n + 2).size - 1) ≤ n + 2 :=
      Nat.lt_size.mp (Nat.sub_lt hpos Nat.zero_lt_one)
    calc 2 ^ (n + 2).size = 2 * 2 ^ ((n + 2).size - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * (n + 2) := Nat.mul_le_mul_left 2 hprev
  calc 2 ^ gkK G = (2 ^ (n + 2).size) ^ 3 := by
        rw [gkK, mul_comm, pow_mul]
    _ ≤ (2 * (n + 2)) ^ 3 := Nat.pow_le_pow_left hsz 3
    _ = 8 * (n + 2) ^ 3 := by ring

/-- Lower bound `6 ≤ gkK G`. -/
theorem six_le_gkK (G : Cslib.Complexity.Graph) : 6 ≤ gkK G := by
  have hlt : 1 < (G.distinctVertices.length + 2).size := Nat.lt_size.mpr (by omega)
  rw [gkK]; omega

/-- Linear upper bound `gkK G ≤ 3 · (|V| + 2)`. -/
theorem gkK_le_three_mul (G : Cslib.Complexity.Graph) :
    gkK G ≤ 3 * (G.distinctVertices.length + 2) := by
  have hsz : (G.distinctVertices.length + 2).size ≤ G.distinctVertices.length + 2 :=
    Nat.size_le_self _
  rw [gkK]; omega

/-- Empty list has zero weight sum. -/
theorem gkWeightSum_nil : gkWeightSum [] = 0 := by simp [gkWeightSum]

/-- Cons equation for `gkWeightSum`. -/
theorem gkWeightSum_cons (a : ℕ) (t : List ℕ) :
    gkWeightSum (a :: t) = 2 ^ a + gkWeightSum t := by simp [gkWeightSum]

private theorem sum_zipIdx_map_eq_finset (l : List ℕ) (f : ℕ → ℕ → ℕ) :
    (l.zipIdx.map fun p ↦ f p.1 p.2).sum =
      ∑ i : Fin l.length, f (l.getD i.val 0) i.val := by
  have haux : ∀ (l : List ℕ) (k : ℕ),
      ((l.zipIdx k).map fun p ↦ f p.1 p.2).sum =
        ∑ i : Fin l.length, f (l.getD i.val 0) (k + i.val) := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a t ih =>
      intro k
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
        Fin.sum_univ_succ, Fin.val_zero, List.getD_cons_zero, Nat.add_zero, Fin.val_succ,
        List.getD_cons_succ, ih (k + 1)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; omega
  simpa only [Nat.zero_add] using haux l 0

/-- `gkWeightSum` expressed as a finite sum over indices. -/
theorem gkWeightSum_eq_finset (e : List ℕ) :
    gkWeightSum e = ∑ i : Fin e.length, 2 ^ (e.getD i.val 0) := by
  unfold gkWeightSum
  induction e with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ih]

private theorem gkNbdWeight_eq_finset (G : Cslib.Complexity.Graph) (vs : List ℕ) (e : List ℕ)
    (v : ℕ) :
    gkNbdWeight G vs e v =
      ∑ i : Fin e.length, if closedAdjBool G vs i.val v then 2 ^ (e.getD i.val 0) else 0 := by
  unfold gkNbdWeight
  exact sum_zipIdx_map_eq_finset e fun a idx ↦ if closedAdjBool G vs idx v then 2 ^ a else 0

private theorem gkNbdWeight_pos (G : Cslib.Complexity.Graph) (vs : List ℕ) (e : List ℕ)
    {v : ℕ} (hv : v < e.length) : 1 ≤ gkNbdWeight G vs e v := by
  rw [gkNbdWeight_eq_finset]
  have hle : (if closedAdjBool G vs v v then 2 ^ (e.getD v 0) else 0) ≤
      ∑ i : Fin e.length, if closedAdjBool G vs i.val v then 2 ^ (e.getD i.val 0) else 0 :=
    Finset.single_le_sum (f := fun i : Fin e.length ↦
      if closedAdjBool G vs i.val v then 2 ^ (e.getD i.val 0) else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨v, hv⟩)
  simp only [closedAdjBool_self, ↓reduceIte] at hle
  exact Nat.one_le_two_pow.trans hle

private theorem gkNbdWeight_le_gkWeightSum (G : Cslib.Complexity.Graph) (vs : List ℕ) (e : List ℕ)
    (v : ℕ) : gkNbdWeight G vs e v ≤ gkWeightSum e := by
  rw [gkNbdWeight_eq_finset, gkWeightSum_eq_finset]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

private theorem gkWeightSum_le_length_mul_pow {e : List ℕ} {K : ℕ} (hK : ∀ a ∈ e, a ≤ K) :
    gkWeightSum e ≤ e.length * 2 ^ K := by
  rw [gkWeightSum_eq_finset]
  calc ∑ i : Fin e.length, 2 ^ (e.getD i.val 0)
      ≤ ∑ _i : Fin e.length, 2 ^ K := Finset.sum_le_sum fun i _ ↦ by
        rw [list_getD_eq _ _ i.2]
        exact Nat.pow_le_pow_right (by norm_num) (hK _ (List.getElem_mem i.2))
    _ = e.length * 2 ^ K := by simp

private theorem gkMinNbdIdx_spec (G : Cslib.Complexity.Graph) (vs : List ℕ) (e : List ℕ)
    (hpos : 0 < vs.length) :
    gkMinNbdIdx G vs e < vs.length ∧
      ∀ j < vs.length, gkNbdWeight G vs e (gkMinNbdIdx G vs e) ≤ gkNbdWeight G vs e j := by
  let f : ℕ → ℕ := gkNbdWeight G vs e
  have hfold : ∀ m : ℕ, 0 < m →
      let r := (List.range m).foldl (fun best j ↦ if f j < f best then j else best) 0
      r < m ∧ ∀ j < m, f r ≤ f j := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ k ih =>
      intro _
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases k with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, lt_self_iff_false, ↓reduceIte]
        exact ⟨Nat.zero_lt_one, fun j hj ↦ by
          have h0 : j = 0 := by omega
          rw [h0]⟩
      | succ k' =>
        obtain ⟨hr_lt, hr_min⟩ := ih (Nat.succ_pos k')
        set r := (List.range (k' + 1)).foldl (fun best j ↦ if f j < f best then j else best) 0
        split_ifs with hlt
        · refine ⟨Nat.lt_succ_self _, fun j hj ↦ ?_⟩
          by_cases hjeq : j = k' + 1
          · rw [hjeq]
          · exact hlt.le.trans (hr_min j (by omega))
        · refine ⟨Nat.lt_succ_of_lt hr_lt, fun j hj ↦ ?_⟩
          by_cases hjeq : j = k' + 1
          · rw [hjeq]; exact Nat.le_of_not_lt hlt
          · exact hr_min j (by omega)
  exact hfold vs.length hpos

private theorem gkWeightSum_update (G : Cslib.Complexity.Graph) (vs : List ℕ) (e : List ℕ)
    (vStar : ℕ) :
    gkWeightSum (e.zipIdx.map fun p ↦ if closedAdjBool G vs p.2 vStar then p.1 + 1 else p.1) =
      gkWeightSum e + gkNbdWeight G vs e vStar := by
  let e' := e.zipIdx.map fun p ↦ if closedAdjBool G vs p.2 vStar then p.1 + 1 else p.1
  have hlen : e'.length = e.length := by simp [e']
  rw [gkWeightSum_eq_finset, gkWeightSum_eq_finset, gkNbdWeight_eq_finset, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.val, hlen ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using h))
    (fun j _ ↦ ⟨⟨j.val, hlen.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩) (fun i _ ↦ ?_)
  have hi : i.val < e.length := hlen ▸ i.2
  rw [list_getD_eq _ _ i.2, list_getD_eq _ _ hi]
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  by_cases hadj : closedAdjBool G vs i.val vStar = true
  · simp [hadj, pow_succ, mul_two]
  · simp [hadj]

/-! ### 4. Polynomial-Time Certificates for `gkRun` -/

/-- The exponent cap `gkK` is computable in deterministic polynomial time (in unary). -/
theorem computableInPolyTime_gkK :
    ComputableInPolyTime gkK encGraph encUnary := by
  unfold gkK
  have hlen : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encNat :=
    ComputableInPolyTime.length_list_binary'
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hadd : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length + 2)
      encGraph encNat :=
    ComputableInPolyTime.binary_add' hlen (ComputableInPolyTime.const 2)
  have hsz : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ (G.distinctVertices.length + 2).size) encGraph encUnary :=
    ComputableInPolyTime.binary_size.comp hadd
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hsz

private theorem computableInPolyTime_gkWeightSum :
    ComputableInPolyTime gkWeightSum (encList encUnary) encNat := by
  unfold gkWeightSum
  have hmap : ComputableInPolyTime (fun e : List ℕ ↦ e.map fun a ↦ 2 ^ a)
      (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (list := id) ComputableInPolyTime.id'
      (ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.binary_sum.comp hmap

private theorem computableInPolyTime_gkNbdWeight :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ ↦
        gkNbdWeight p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat))
        (encList encUnary)) encUnary) encNat := by
  unfold gkNbdWeight
  let encIn := encPair (encPair (encPair encGraph (encList encNat)) (encList encUnary)) encUnary
  have he : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ ↦ p.1.2)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).snd'
  have hzip : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ ↦ p.1.2.zipIdx)
      encIn (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.zipIdx encUnary).comp he
  have hq1 := ComputableInPolyTime.fst encIn (encPair encUnary encUnary)
  have hq2 := ComputableInPolyTime.snd encIn (encPair encUnary encUnary)
  have hcond : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦
        closedAdjBool q.1.1.1.1 q.1.1.1.2 q.2.2 q.1.2)
      (encPair encIn (encPair encUnary encUnary)) encBool :=
    computableInPolyTime_closedAdjBool.comp
      ((hq1.fst'.fst').prod (hq2.snd'.prod hq1.snd'))
  have hpow : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦ 2 ^ q.2.1)
      (encPair encIn (encPair encUnary encUnary)) encNat :=
    ComputableInPolyTime.binary_two_pow.comp hq2.fst'
  have hterm := hcond.ite' hpow (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWithInput hzip hterm)

private theorem computableInPolyTime_gkMinNbdIdx :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ ↦ gkMinNbdIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encUnary)) encUnary := by
  unfold gkMinNbdIdx
  let encP := encPair (encPair encGraph (encList encNat)) (encList encUnary)
  have hlist : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ ↦ List.range p.1.2.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.fst _ _).snd')
  have hstep : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ ↦
        if gkNbdWeight q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 <
            gkNbdWeight q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2
        then q.2 else q.1.2)
      (encPair (encPair encP encUnary) encUnary) encUnary := by
    have hq1 := ComputableInPolyTime.fst (encPair encP encUnary) encUnary
    have hq2 := ComputableInPolyTime.snd (encPair encP encUnary) encUnary
    have hwj := computableInPolyTime_gkNbdWeight.comp (hq1.fst'.prod hq2)
    have hwb := computableInPolyTime_gkNbdWeight.comp (hq1.fst'.prod hq1.snd')
    have hlt := ComputableInPolyTime.binary_lt' hwj hwb
    simpa only [Function.comp_def, decide_eq_true_eq] using hlt.ite' hq2 hq1.snd'
  refine (ComputableInPolyTime.foldlWith_spec
    (encIn := encP) (encP := encP) (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (par := id) (list := fun p ↦ List.range p.1.2.length) (init := fun _ ↦ 0)
    (step := fun p best j ↦ if gkNbdWeight p.1.1 p.1.2 p.2 j < gkNbdWeight p.1.1 p.1.2 p.2 best
      then j else best)
    ComputableInPolyTime.id' hlist (ComputableInPolyTime.const 0) hstep
    (fun p _ best ↦ best ≤ p.1.2.length)
    (fun _ ↦ Nat.zero_le _)
    (fun p _ best j hpref hinv ↦ by
      have hj : j < p.1.2.length := List.mem_range.mp (hpref.subset (by simp))
      split_ifs
      · exact hj.le
      · exact hinv)
    (size := fun p ↦ (encP p).length) PolyBounded.self
    (fun p _ best _ hinv ↦ by
      simp only [encUnary_apply, List.length_replicate]
      have h1 : p.1.2.length ≤ (encList encNat p.1.2).length :=
        length_le_length_encList encNat p.1.2
      have h2 : (encList encNat p.1.2).length ≤ (encPair encGraph (encList encNat) p.1).length :=
        length_le_encPair_right _ _ _
      have h3 : (encPair encGraph (encList encNat) p.1).length ≤ (encP p).length :=
        length_le_encPair_left _ _ _
      omega)).1

private theorem computableInPolyTime_gkStep :
    ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × GKState ↦ gkStep q.1 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encGKState) encGKState := by
  unfold gkStep
  let encPar := encPair (encPair encGraph (encList encNat)) encUnary
  let encIn := encPair encPar encGKState
  have hpar := ComputableInPolyTime.fst encPar encGKState
  have hst := ComputableInPolyTime.snd encPar encGKState
  have hGvs := hpar.fst'
  have hK := hpar.snd'
  have he := hst.fst'.fst'.fst'
  have hx := hst.fst'.fst'.snd'
  have hbe := hst.fst'.snd'
  have hbs := hst.snd'.fst'
  have hbm := hst.snd'.snd'
  have hdone : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × GKState ↦
        q.2.1.1.1.any fun a ↦ decide (q.1.2 ≤ a)) encIn encBool :=
    ComputableInPolyTime.anyWithInput he
      (ComputableInPolyTime.unary_le' (hK.comp (ComputableInPolyTime.fst encIn encUnary))
        (ComputableInPolyTime.snd encIn encUnary))
  have hcurSum := computableInPolyTime_gkWeightSum.comp he
  have hvStar := computableInPolyTime_gkMinNbdIdx.comp (hGvs.prod he)
  have hcurMin := computableInPolyTime_gkNbdWeight.comp ((hGvs.prod he).prod hvStar)
  have hbetter := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.binary_mul' hcurSum hbm)
    (ComputableInPolyTime.binary_mul' hbs hcurMin)
  have hbestE' := hbetter.ite' he hbe
  have hbestSum' := hbetter.ite' hcurSum hbs
  have hbestMin' := hbetter.ite' hcurMin hbm
  have he' : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × GKState ↦
        q.2.1.1.1.zipIdx.map fun p ↦
          if closedAdjBool q.1.1.1 q.1.1.2 p.2 (gkMinNbdIdx q.1.1.1 q.1.1.2 q.2.1.1.1)
          then p.1 + 1 else p.1) encIn (encList encUnary) := by
    have hzip := (ComputableInPolyTime.zipIdx encUnary).comp he
    have hr1 := ComputableInPolyTime.fst encIn (encPair encUnary encUnary)
    have hr2 := ComputableInPolyTime.snd encIn (encPair encUnary encUnary)
    have hcond := computableInPolyTime_closedAdjBool.comp
      ((hGvs.comp hr1).prod (hr2.snd'.prod (hvStar.comp hr1)))
    have hinc := ComputableInPolyTime.unary_add' hr2.fst' (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.mapWithInput hzip (hcond.ite' hinc hr2.fst')
  have hx' : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × GKState ↦
        q.2.1.1.2.zipIdx.map fun p ↦
          if p.2 == gkMinNbdIdx q.1.1.1 q.1.1.2 q.2.1.1.1 then p.1 + 1 else p.1)
      encIn (encList encNat) := by
    have hzip := (ComputableInPolyTime.zipIdx encNat).comp hx
    have hr1 := ComputableInPolyTime.fst encIn (encPair encNat encUnary)
    have hr2 := ComputableInPolyTime.snd encIn (encPair encNat encUnary)
    have hcond := ComputableInPolyTime.unary_beq hr2.snd' (hvStar.comp hr1)
    have hinc := ComputableInPolyTime.binary_add' hr2.fst' (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.mapWithInput hzip (hcond.ite' hinc hr2.fst')
  exact hdone.ite' hst
    (((he'.prod hx').prod hbestE').prod (hbestSum'.prod hbestMin'))

/-! ### 5. Loop Invariant, PolyTime Proof, and Primal-Dual 3-Approximation -/

/-- Loop invariant for `gkStep` after `t` iterations on `G`. -/
private def GKInv (G : Cslib.Complexity.Graph) (t : ℕ) (st : GKState) : Prop :=
  let vs := G.distinctVertices
  let n := vs.length
  let K := gkK G
  let e := st.1.1.1
  let x := st.1.1.2
  let bestE := st.1.2
  let bestSum := st.2.1
  let bestMin := st.2.2
  e.length = n ∧
  x.length = n ∧
  bestE.length = n ∧
  (∀ a ∈ e, a ≤ K) ∧
  (∀ a ∈ bestE, a ≤ K) ∧
  (∀ u < n, e.getD u 0 =
    ∑ v : Fin n, if closedAdjBool G vs u v.val then x.getD v.val 0 else 0) ∧
  x.sum ≤ t ∧
  1 ≤ bestMin ∧
  bestMin ≤ bestSum + 1 ∧
  bestSum = gkWeightSum bestE ∧
  (∀ v < n, bestMin ≤ gkNbdWeight G vs bestE v) ∧
  ((∃ u ∈ e, K ≤ u) ∨ t ≤ e.sum) ∧
  (0 < n → 1 ≤ bestSum ∧
    (gkWeightSum e : ℝ) ≤ (n : ℝ) * Real.exp ((x.sum : ℝ) / ((bestSum : ℝ) / (bestMin : ℝ))))

private theorem gkInv_init (G : Cslib.Complexity.Graph) : GKInv G 0 (gkInit G) := by
  dsimp only [GKInv, gkInit]
  have hw0 : gkWeightSum (List.replicate G.distinctVertices.length 0) =
      G.distinctVertices.length := by
    rw [gkWeightSum_eq_finset, List.length_replicate]
    calc ∑ i : Fin G.distinctVertices.length,
            2 ^ ((List.replicate G.distinctVertices.length 0).getD i.val 0)
        = ∑ _i : Fin G.distinctVertices.length, (1 : ℕ) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      _ = G.distinctVertices.length := by simp
  refine ⟨by simp, by simp, by simp,
    fun a ha ↦ by simp at ha; omega,
    fun a ha ↦ by simp at ha; omega,
    fun u hu ↦ by simp [hu],
    by simp, le_rfl, Nat.le_add_left 1 _, hw0.symm, ?_, Or.inr (Nat.zero_le _), ?_⟩
  · intro v hv
    exact gkNbdWeight_pos G G.distinctVertices (List.replicate G.distinctVertices.length 0)
      (by simp [hv])
  · intro hpos
    refine ⟨hpos, ?_⟩
    rw [hw0]
    simp

private theorem gkInv_step (G : Cslib.Complexity.Graph) (t : ℕ) (st : GKState)
    (ht : t < G.distinctVertices.length * gkK G) (hinv : GKInv G t st) :
    GKInv G (t + 1) (gkStep ((G, G.distinctVertices), gkK G) st) := by
  rcases st with ⟨⟨⟨e, x⟩, bestE⟩, ⟨bestSum, bestMin⟩⟩
  dsimp only [GKInv] at hinv
  obtain ⟨he_len, hx_len, hbe_len, he_le, hbe_le, he_eq, hx_sum, hbm_pos, hbm_sum, hbs_eq, hbm_le,
    hprog, hpot⟩ := hinv
  dsimp only [gkStep]
  by_cases hdone : e.any (fun a ↦ decide (gkK G ≤ a)) = true
  · simp only [hdone, ↓reduceIte]
    obtain ⟨u, hu, hKu⟩ := List.any_eq_true.mp hdone
    rw [decide_eq_true_eq] at hKu
    exact ⟨he_len, hx_len, hbe_len, he_le, hbe_le, he_eq, hx_sum.trans (Nat.le_succ t),
      hbm_pos, hbm_sum, hbs_eq, hbm_le, Or.inl ⟨u, hu, hKu⟩, hpot⟩
  · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
    have hall_lt : ∀ a ∈ e, a < gkK G := by
      intro a ha
      by_contra hge
      push Not at hge
      exact hdone (List.any_eq_true.mpr ⟨a, ha, decide_eq_true hge⟩)
    have hn_pos : 0 < G.distinctVertices.length := by
      by_contra h0
      have hn0 : G.distinctVertices.length = 0 := by omega
      rw [hn0, zero_mul] at ht
      omega
    set vs := G.distinctVertices
    set n := vs.length
    set K := gkK G
    set curSum := gkWeightSum e
    set vStar := gkMinNbdIdx G vs e
    set curMin := gkNbdWeight G vs e vStar
    obtain ⟨hvStar_lt, hvStar_min⟩ := gkMinNbdIdx_spec G vs e hn_pos
    have hcurMin_pos : 1 ≤ curMin := gkNbdWeight_pos G vs e (he_len.symm ▸ hvStar_lt)
    have hcurSum_pos : 1 ≤ curSum := hcurMin_pos.trans (gkNbdWeight_le_gkWeightSum G vs e vStar)
    set better := decide (curSum * bestMin < bestSum * curMin)
    set bestE' := if better then e else bestE
    set bestSum' := if better then curSum else bestSum
    set bestMin' := if better then curMin else bestMin
    set e' := e.zipIdx.map fun p ↦ if closedAdjBool G vs p.2 vStar then p.1 + 1 else p.1
    set x' := x.zipIdx.map fun p ↦ if p.2 == vStar then p.1 + 1 else p.1
    have he'_len : e'.length = n := by simp [e', he_len, n]
    have hx'_len : x'.length = n := by simp [x', hx_len, n]
    have hbe'_len : bestE'.length = n := by
      dsimp only [bestE']; split_ifs
      · exact he_len
      · exact hbe_len
    have he'_le : ∀ a ∈ e', a ≤ K := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      have hje : j < e.length := by simpa [e'] using hj
      simp only [e', List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      have hblt := hall_lt e[j] (List.getElem_mem hje)
      split_ifs <;> omega
    have hbe'_le : ∀ a ∈ bestE', a ≤ K := by
      dsimp only [bestE']; split_ifs
      · exact he_le
      · exact hbe_le
    have hx'_getD : ∀ v < n, x'.getD v 0 = x.getD v 0 + if v = vStar then 1 else 0 := by
      intro v hv
      have hvx : v < x.length := hx_len.symm ▸ hv
      have hvx' : v < x'.length := hx'_len.symm ▸ hv
      rw [list_getD_eq _ _ hvx', list_getD_eq _ _ hvx]
      simp only [x', List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      by_cases hEq : v = vStar <;> simp [hEq]
    have he'_getD : ∀ u < n, e'.getD u 0 =
        e.getD u 0 + if closedAdjBool G vs u vStar then 1 else 0 := by
      intro u hu
      have hue : u < e.length := he_len.symm ▸ hu
      have hue' : u < e'.length := he'_len.symm ▸ hu
      rw [list_getD_eq _ _ hue', list_getD_eq _ _ hue]
      simp only [e', List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      by_cases hadj : closedAdjBool G vs u vStar = true <;> simp [hadj]
    have he'_eq : ∀ u < n, e'.getD u 0 =
        ∑ v : Fin n, if closedAdjBool G vs u v.val then x'.getD v.val 0 else 0 := by
      intro u hu
      rw [he'_getD u hu, he_eq u hu]
      have hsum_eq : (∑ v : Fin n, if closedAdjBool G vs u v.val then x'.getD v.val 0 else 0) =
          (∑ v : Fin n, if closedAdjBool G vs u v.val then x.getD v.val 0 else 0) +
          ∑ v : Fin n, if closedAdjBool G vs u v.val then
            (if v.val = vStar then 1 else 0) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hx'_getD v.val v.2]
        split_ifs <;> omega
      rw [hsum_eq]
      congr 1
      rw [Finset.sum_eq_single ⟨vStar, hvStar_lt⟩]
      · simp
      · intro v _ hne
        have : v.val ≠ vStar := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hx'_sum_eq : x'.sum = x.sum + 1 := by
      rw [list_sum_eq_finset x', list_sum_eq_finset x]
      have hrew : (∑ i : Fin x'.length, x'.getD i.val 0) = ∑ i : Fin n, x'.getD i.val 0 :=
        Finset.sum_bij (fun i _ ↦ ⟨i.val, hx'_len ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
          (fun j _ ↦ ⟨⟨j.val, hx'_len.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      have hrew2 : (∑ i : Fin x.length, x.getD i.val 0) = ∑ i : Fin n, x.getD i.val 0 :=
        Finset.sum_bij (fun i _ ↦ ⟨i.val, hx_len ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
          (fun j _ ↦ ⟨⟨j.val, hx_len.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hrew, hrew2]
      calc ∑ i : Fin n, x'.getD i.val 0
          = ∑ i : Fin n, (x.getD i.val 0 + if i.val = vStar then 1 else 0) :=
            Finset.sum_congr rfl fun i _ ↦ hx'_getD i.val i.2
        _ = (∑ i : Fin n, x.getD i.val 0) + ∑ i : Fin n, (if i.val = vStar then 1 else 0) :=
            Finset.sum_add_distrib
        _ = (∑ i : Fin n, x.getD i.val 0) + 1 := by
            congr 1
            rw [Finset.sum_eq_single ⟨vStar, hvStar_lt⟩]
            · simp
            · intro i _ hne; have : i.val ≠ vStar := fun h ↦ hne (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
    have he'_sum_ge : e.sum + 1 ≤ e'.sum := by
      rw [list_sum_eq_finset e', list_sum_eq_finset e]
      have hrew : (∑ i : Fin e'.length, e'.getD i.val 0) = ∑ i : Fin n, e'.getD i.val 0 :=
        Finset.sum_bij (fun i _ ↦ ⟨i.val, he'_len ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
          (fun j _ ↦ ⟨⟨j.val, he'_len.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      have hrew2 : (∑ i : Fin e.length, e.getD i.val 0) = ∑ i : Fin n, e.getD i.val 0 :=
        Finset.sum_bij (fun i _ ↦ ⟨i.val, he_len ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
          (fun j _ ↦ ⟨⟨j.val, he_len.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hrew, hrew2]
      have h1 : 1 ≤ ∑ i : Fin n, if closedAdjBool G vs i.val vStar then 1 else 0 := by
        have hle := Finset.single_le_sum
          (f := fun i : Fin n ↦ if closedAdjBool G vs i.val vStar then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨vStar, hvStar_lt⟩)
        simpa [closedAdjBool_self] using hle
      have hadd : (∑ i : Fin n, e'.getD i.val 0) =
          (∑ i : Fin n, e.getD i.val 0) +
            ∑ i : Fin n, if closedAdjBool G vs i.val vStar then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ he'_getD i.val i.2
      omega
    have hprog' : (∃ u ∈ e', K ≤ u) ∨ t + 1 ≤ e'.sum := by
      rcases hprog with ⟨u, hu, hKu⟩ | htsum
      · exact absurd (hall_lt u hu) (not_lt.mpr hKu)
      · exact Or.inr (by omega)
    have hbm'_pos : 1 ≤ bestMin' := by
      dsimp only [bestMin']; split_ifs
      · exact hcurMin_pos
      · exact hbm_pos
    have hbm'_sum : bestMin' ≤ bestSum' + 1 := by
      dsimp only [bestMin', bestSum']; split_ifs
      · exact (gkNbdWeight_le_gkWeightSum G vs e vStar).trans (Nat.le_succ _)
      · exact hbm_sum
    have hbs'_eq : bestSum' = gkWeightSum bestE' := by
      dsimp only [bestSum', bestE']; split_ifs
      · rfl
      · exact hbs_eq
    have hbm'_le : ∀ v < n, bestMin' ≤ gkNbdWeight G vs bestE' v := by
      intro v hv
      dsimp only [bestMin', bestE']; split_ifs
      · exact hvStar_min v hv
      · exact hbm_le v hv
    obtain ⟨hbs_pos, hpot_prev⟩ := hpot hn_pos
    have hbs'_pos : 1 ≤ bestSum' := by
      dsimp only [bestSum']; split_ifs
      · exact hcurSum_pos
      · exact hbs_pos
    have hbeta'_le_prev : (bestSum' : ℝ) / (bestMin' : ℝ) ≤ (bestSum : ℝ) / (bestMin : ℝ) := by
      dsimp only [bestSum', bestMin', better]
      split_ifs with hlt
      · rw [decide_eq_true_eq] at hlt
        have hcm : (0 : ℝ) < curMin := by exact_mod_cast hcurMin_pos
        have hbm : (0 : ℝ) < bestMin := by exact_mod_cast hbm_pos
        rw [div_le_div_iff₀ hcm hbm]
        exact_mod_cast hlt.le
      · exact le_rfl
    have hbeta'_le_cur : (bestSum' : ℝ) / (bestMin' : ℝ) ≤ (curSum : ℝ) / (curMin : ℝ) := by
      dsimp only [bestSum', bestMin', better]
      split_ifs with hlt
      · exact le_rfl
      · rw [decide_eq_true_eq] at hlt
        have hle : bestSum * curMin ≤ curSum * bestMin := Nat.le_of_not_lt hlt
        have hcm : (0 : ℝ) < curMin := by exact_mod_cast hcurMin_pos
        have hbm : (0 : ℝ) < bestMin := by exact_mod_cast hbm_pos
        rw [div_le_div_iff₀ hbm hcm]
        exact_mod_cast hle
    have hpot' : (gkWeightSum e' : ℝ) ≤
        (n : ℝ) * Real.exp ((x'.sum : ℝ) / ((bestSum' : ℝ) / (bestMin' : ℝ))) := by
      set β := (bestSum : ℝ) / (bestMin : ℝ)
      set β' := (bestSum' : ℝ) / (bestMin' : ℝ)
      have hβ'_pos : 0 < β' := div_pos (by exact_mod_cast hbs'_pos) (by exact_mod_cast hbm'_pos)
      have hcm_pos : (0 : ℝ) < curMin := by exact_mod_cast hcurMin_pos
      have hcs_pos : (0 : ℝ) < curSum := by exact_mod_cast hcurSum_pos
      have hstep_sum : (gkWeightSum e' : ℝ) = (curSum : ℝ) + (curMin : ℝ) := by
        exact_mod_cast gkWeightSum_update G vs e vStar
      have hcm_le : (curMin : ℝ) ≤ (curSum : ℝ) / β' := by
        have h1 : β' * (curMin : ℝ) ≤ (curSum : ℝ) :=
          (le_div_iff₀ hcm_pos).mp hbeta'_le_cur
        exact (le_div_iff₀ hβ'_pos).mpr (by linarith)
      have hexp_mono : Real.exp ((x.sum : ℝ) / β) ≤ Real.exp ((x.sum : ℝ) / β') := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hβ'_pos hbeta'_le_prev
      have hprev' : (curSum : ℝ) ≤ (n : ℝ) * Real.exp ((x.sum : ℝ) / β') :=
        hpot_prev.trans (mul_le_mul_of_nonneg_left hexp_mono (Nat.cast_nonneg _))
      have h1e : 1 + 1 / β' ≤ Real.exp (1 / β') := by
        linarith [Real.add_one_le_exp (1 / β')]
      calc (gkWeightSum e' : ℝ)
          = (curSum : ℝ) + (curMin : ℝ) := hstep_sum
        _ ≤ (curSum : ℝ) + (curSum : ℝ) / β' := by linarith
        _ = (curSum : ℝ) * (1 + 1 / β') := by ring
        _ ≤ (curSum : ℝ) * Real.exp (1 / β') :=
            mul_le_mul_of_nonneg_left h1e hcs_pos.le
        _ ≤ ((n : ℝ) * Real.exp ((x.sum : ℝ) / β')) * Real.exp (1 / β') :=
            mul_le_mul_of_nonneg_right hprev' (Real.exp_pos _).le
        _ = (n : ℝ) * (Real.exp ((x.sum : ℝ) / β') * Real.exp (1 / β')) := by ring
        _ = (n : ℝ) * Real.exp ((x.sum : ℝ) / β' + 1 / β') := by rw [← Real.exp_add]
        _ = (n : ℝ) * Real.exp ((x'.sum : ℝ) / β') := by
            rw [hx'_sum_eq, Nat.cast_add, Nat.cast_one, add_div]
    dsimp only [GKInv]
    exact ⟨he'_len, hx'_len, hbe'_len, he'_le, hbe'_le, he'_eq,
      by omega, hbm'_pos, hbm'_sum, hbs'_eq, hbm'_le, hprog', fun _ ↦ ⟨hbs'_pos, hpot'⟩⟩

private theorem length_encNat_le_add_one (m : ℕ) : (encNat m).length ≤ m + 1 := by
  have h1 := length_encNat_le_log2 (j := m) (N := m) le_rfl
  have h2 : Nat.log2 m ≤ m := Nat.log2_le_self m
  omega

private theorem length_encList_unary_le (l : List ℕ) (B : ℕ) (hl : ∀ a ∈ l, a ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := hl a (List.mem_cons_self ..)
    have htl := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, encUnary_apply,
      List.length_replicate] at htl ⊢
    nlinarith

private theorem length_encList_nat_le (l : List ℕ) (B : ℕ) (hl : ∀ a ∈ l, a ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * (B + 1) + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := (length_encNat_le_add_one a).trans
      (Nat.add_le_add_right (hl a (List.mem_cons_self ..)) 1)
    have htl := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons] at htl ⊢
    nlinarith

private theorem length_encGKState_le_of_gkInv (G : Cslib.Complexity.Graph) (t : ℕ)
    (ht : t ≤ G.distinctVertices.length * gkK G) (st : GKState) (hinv : GKInv G t st) :
    (encGKState st).length ≤ 1000 * ((encGraph G).length + 3) ^ 4 := by
  rcases st with ⟨⟨⟨e, x⟩, bestE⟩, ⟨bestSum, bestMin⟩⟩
  dsimp only [GKInv] at hinv
  obtain ⟨he_len, hx_len, hbe_len, he_le, hbe_le, _, hx_sum, _, hbm_le_sum, hbs_eq, _, _, _⟩ :=
    hinv
  set n := G.distinctVertices.length
  set K := gkK G
  set L := (encGraph G).length
  have hnL : n ≤ L := G.length_distinctVertices_le
  have hK_le : K ≤ 3 * (L + 2) := (gkK_le_three_mul G).trans (by omega)
  have he_enc : (encList encUnary e).length ≤ n * (2 * K + 1) :=
    (length_encList_unary_le e K he_le).trans (by rw [he_len])
  have hbe_enc : (encList encUnary bestE).length ≤ n * (2 * K + 1) :=
    (length_encList_unary_le bestE K hbe_le).trans (by rw [hbe_len])
  have hx_enc : (encList encNat x).length ≤ n * (2 * (n * K + 1) + 1) :=
    (length_encList_nat_le x (n * K) fun a ha ↦
      (List.le_sum_of_mem ha).trans (hx_sum.trans ht)).trans (by rw [hx_len])
  have hpowK : 2 ^ K ≤ 8 * (L + 2) ^ 3 :=
    (two_pow_gkK_le G).trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3))
  have hbs_le : bestSum ≤ n * 2 ^ K := by
    rw [hbs_eq]
    exact (gkWeightSum_le_length_mul_pow hbe_le).trans (by rw [hbe_len])
  have hbs_poly : bestSum ≤ 8 * L * (L + 2) ^ 3 :=
    hbs_le.trans (by calc n * 2 ^ K ≤ L * (8 * (L + 2) ^ 3) := Nat.mul_le_mul hnL hpowK
      _ = 8 * L * (L + 2) ^ 3 := by ring)
  have hbs_enc : (encNat bestSum).length ≤ 8 * L * (L + 2) ^ 3 + 1 :=
    (length_encNat_le_add_one bestSum).trans (by omega)
  have hbm_enc : (encNat bestMin).length ≤ 8 * L * (L + 2) ^ 3 + 2 :=
    (length_encNat_le_add_one bestMin).trans (by omega)
  simp only [encGKState, length_encPair]
  have hL3 : (L + 2) ^ 3 ≤ (L + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h1 : n * (2 * K + 1) ≤ 7 * (L + 3) ^ 2 := by nlinarith
  have h2 : n * (2 * (n * K + 1) + 1) ≤ 7 * (L + 3) ^ 3 := by
    have hnk : n * K ≤ 3 * (L + 3) ^ 2 := by nlinarith
    have : 2 * (n * K + 1) + 1 ≤ 7 * (L + 3) ^ 2 := by nlinarith
    calc n * (2 * (n * K + 1) + 1) ≤ (L + 3) * (7 * (L + 3) ^ 2) := Nat.mul_le_mul (by omega) this
      _ = 7 * (L + 3) ^ 3 := by ring
  have h3 : 8 * L * (L + 2) ^ 3 ≤ 8 * (L + 3) ^ 4 := by
    calc 8 * L * (L + 2) ^ 3 ≤ 8 * (L + 3) * (L + 3) ^ 3 := Nat.mul_le_mul (by omega) hL3
      _ = 8 * (L + 3) ^ 4 := by ring
  have h4 : (L + 3) ^ 2 ≤ (L + 3) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : (L + 3) ^ 3 ≤ (L + 3) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : 1 ≤ (L + 3) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  omega

/-- Combined polynomial-time certificate and postcondition invariant for `gkRun`. -/
private theorem gkRun_polyTime_and_inv :
    ComputableInPolyTime gkRun encGraph encGKState ∧
      ∀ G : Cslib.Complexity.Graph, GKInv G (G.distinctVertices.length * gkK G) (gkRun G) := by
  have hpar : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ ((G, G.distinctVertices), gkK G))
      encGraph (encPair (encPair encGraph (encList encNat)) encUnary) :=
    (ComputableInPolyTime.id'.prod
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices).prod computableInPolyTime_gkK
  have hcount : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length * gkK G) encGraph encUnary := by
    have hlen : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
        encGraph encUnary :=
      (ComputableInPolyTime.length_list encNat).comp
        Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
    exact ComputableInPolyTime.unary_mul' hlen computableInPolyTime_gkK
  have hinit : ComputableInPolyTime gkInit encGraph encGKState := by
    unfold gkInit
    have hlen : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
        encGraph encUnary :=
      (ComputableInPolyTime.length_list encNat).comp
        Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
    have hlenB : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
        encGraph encNat :=
      ComputableInPolyTime.length_list_binary'
        Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
    have hrepU : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ List.replicate G.distinctVertices.length 0)
        encGraph (encList encUnary) :=
      ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const 0)
    have hrepB : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ List.replicate G.distinctVertices.length 0)
        encGraph (encList encNat) :=
      ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const 0)
    exact (((hrepU.prod hrepB).prod hrepU).prod (hlenB.prod (ComputableInPolyTime.const 1)))
  have hsize : PolyBounded (fun G : Cslib.Complexity.Graph ↦ (encGraph G).length)
      (fun G ↦ 1000 * ((encGraph G).length + 3) ^ 4) := by
    refine PolyBounded.of_forall_le 81000 4 fun G ↦ ?_
    have h3 : (encGraph G).length + 3 ≤ 3 * ((encGraph G).length + 1) := by omega
    calc 1000 * ((encGraph G).length + 3) ^ 4
        ≤ 1000 * (3 * ((encGraph G).length + 1)) ^ 4 :=
          Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left h3 4)
      _ = 81000 * ((encGraph G).length + 1) ^ 4 := by ring
  exact ComputableInPolyTime.iterateWith_spec hpar hcount hinit computableInPolyTime_gkStep
    GKInv gkInv_init (fun G t st ht hinv ↦ gkInv_step G t st ht hinv) hsize
    (fun G t st ht hinv ↦ length_encGKState_le_of_gkInv G t ht st hinv)

/-- The doubling-weight Garg–Könemann solver runs in deterministic polynomial time. -/
theorem computableInPolyTime_gkRun :
    ComputableInPolyTime gkRun encGraph encGKState :=
  gkRun_polyTime_and_inv.1

/-- The integer primal vector `gkPrimalCounts G` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_gkPrimalCounts :
    ComputableInPolyTime gkPrimalCounts encGraph (encList encNat) :=
  computableInPolyTime_gkRun.fst'.fst'.snd'

/-- The integer dual exponent vector `gkDualExps G` is computable in polynomial time. -/
theorem computableInPolyTime_gkDualExps :
    ComputableInPolyTime gkDualExps encGraph (encList encUnary) :=
  computableInPolyTime_gkRun.fst'.snd'

/-- The integer dual threshold `gkDualThresh G` is computable in polynomial time. -/
theorem computableInPolyTime_gkDualThresh :
    ComputableInPolyTime gkDualThresh encGraph encNat :=
  computableInPolyTime_gkRun.snd'.snd'

/-- The integer primal vector `gkPrimalCounts G` has length `G.distinctVertices.length`. -/
theorem length_gkPrimalCounts (G : Cslib.Complexity.Graph) :
    (gkPrimalCounts G).length = G.distinctVertices.length :=
  (gkRun_polyTime_and_inv.2 G).2.1

/-- The integer dual exponent vector `gkDualExps G` has length `G.distinctVertices.length`. -/
theorem length_gkDualExps (G : Cslib.Complexity.Graph) :
    (gkDualExps G).length = G.distinctVertices.length :=
  (gkRun_polyTime_and_inv.2 G).2.2.1

/-- Every entry of `gkDualExps G` is bounded by `gkK G`. -/
theorem gkDualExps_le_gkK (G : Cslib.Complexity.Graph) :
    ∀ a ∈ gkDualExps G, a ≤ gkK G :=
  (gkRun_polyTime_and_inv.2 G).2.2.2.2.1

/-- The dual threshold `gkDualThresh G` is always at least `1`. -/
theorem one_le_gkDualThresh (G : Cslib.Complexity.Graph) : 1 ≤ gkDualThresh G :=
  (gkRun_polyTime_and_inv.2 G).2.2.2.2.2.2.2.1

/-- The sum of `gkPrimalCounts G` is bounded by `G.distinctVertices.length * gkK G`. -/
theorem sum_gkPrimalCounts_le (G : Cslib.Complexity.Graph) :
    (gkPrimalCounts G).sum ≤ G.distinctVertices.length * gkK G :=
  (gkRun_polyTime_and_inv.2 G).2.2.2.2.2.2.1

/-- Feasibility of the Garg–Könemann primal fractional `2`-independence weight. -/
theorem gkPrimalWeight_isFracDist2Indep (G : Cslib.Complexity.Graph) :
    IsFracDist2Indep G.induced (gkPrimalWeight G) := by
  obtain ⟨he_len, _, _, he_le, _, he_eq, _, _, _, _, _, _, _⟩ := gkRun_polyTime_and_inv.2 G
  have hKpos : (0 : ℝ) < (gkK G : ℝ) := by
    have := six_le_gkK G; exact_mod_cast (by omega : 0 < gkK G)
  have hnbd_sum : ∀ u : {v // v ∈ G.vertices},
      ∑ v ∈ closedNeighborFinset G.induced u, gkPrimalWeight G v =
        (((gkRun G).1.1.1.getD (G.vertexEquiv.symm u).val 0 : ℕ) : ℝ) / (gkK G : ℝ) := by
    intro u
    set ui := G.vertexEquiv.symm u
    have hui_eq : G.vertexEquiv ui = u := G.vertexEquiv.apply_symm_apply u
    have he_u := he_eq ui.val ui.2
    simp only [gkPrimalWeight]
    rw [← Finset.sum_div]
    congr 1
    rw [he_u, Nat.cast_sum]
    have hfilt : ∑ v : Fin G.distinctVertices.length,
        (if closedAdjBool G G.distinctVertices ui.val v.val then
          ((gkPrimalCounts G).getD v.val 0 : ℝ) else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin G.distinctVertices.length ↦
          G.vertexEquiv v ∈ closedNeighborFinset G.induced u),
          ((gkPrimalCounts G).getD v.val 0 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hiff := closedAdjBool_eq_true_iff G ui v
      rw [hui_eq] at hiff
      by_cases h : G.vertexEquiv v ∈ closedNeighborFinset G.induced u
      · simp [h, hiff.mpr h]
      · have hf : closedAdjBool G G.distinctVertices ui.val v.val = false := by
          cases hb : closedAdjBool G G.distinctVertices ui.val v.val
          · rfl
          · exact absurd (hiff.mp hb) h
        simp [h, hf]
    have hbij : ∑ v ∈ closedNeighborFinset G.induced u,
        ((gkPrimalCounts G).getD (G.vertexEquiv.symm v).val 0 : ℝ) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin G.distinctVertices.length ↦
          G.vertexEquiv v ∈ closedNeighborFinset G.induced u),
          ((gkPrimalCounts G).getD v.val 0 : ℝ) := by
      refine Finset.sum_bij (fun v _ ↦ G.vertexEquiv.symm v)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩)
        (fun v₁ _ v₂ _ h ↦ G.vertexEquiv.symm.injective h)
        (fun j hj ↦ ⟨G.vertexEquiv j, (Finset.mem_filter.mp hj).2,
          G.vertexEquiv.symm_apply_apply j⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← hfilt]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp [gkPrimalCounts]
  refine ⟨fun v ↦ div_nonneg (Nat.cast_nonneg _) hKpos.le, fun v ↦ ?_, fun u ↦ ?_⟩
  · have hv_le : gkPrimalWeight G v ≤ ∑ y ∈ closedNeighborFinset G.induced v, gkPrimalWeight G y :=
      Finset.single_le_sum (f := gkPrimalWeight G)
        (fun y _ ↦ div_nonneg (Nat.cast_nonneg _) hKpos.le)
        (self_mem_closedNeighborFinset G.induced v)
    have hnbd_le : ∑ y ∈ closedNeighborFinset G.induced v, gkPrimalWeight G y ≤ 1 := by
      rw [hnbd_sum v, div_le_one hKpos]
      have hidx : (G.vertexEquiv.symm v).val < (gkRun G).1.1.1.length :=
        he_len.symm ▸ (G.vertexEquiv.symm v).2
      rw [list_getD_eq _ _ hidx]
      exact_mod_cast he_le _ (List.getElem_mem hidx)
    exact hv_le.trans hnbd_le
  · rw [hnbd_sum u, div_le_one hKpos]
    have hidx : (G.vertexEquiv.symm u).val < (gkRun G).1.1.1.length :=
      he_len.symm ▸ (G.vertexEquiv.symm u).2
    rw [list_getD_eq _ _ hidx]
    exact_mod_cast he_le _ (List.getElem_mem hidx)

/-- Coverage of every closed neighborhood by `gkDualMult G` with threshold `gkDualThresh G`. -/
theorem gkDualMult_covers (G : Cslib.Complexity.Graph) (u : {v // v ∈ G.vertices}) :
    gkDualThresh G ≤ ∑ v ∈ closedNeighborFinset G.induced u, gkDualMult G v := by
  obtain ⟨_, _, hbe_len, _, _, _, _, _, _, _, hbm_le, _, _⟩ := gkRun_polyTime_and_inv.2 G
  set ui := G.vertexEquiv.symm u
  have hui_eq : G.vertexEquiv ui = u := G.vertexEquiv.apply_symm_apply u
  have h1 := hbm_le ui.val ui.2
  rw [gkNbdWeight_eq_finset] at h1
  have hsum_eq : (∑ i : Fin (gkDualExps G).length,
      if closedAdjBool G G.distinctVertices i.val ui.val then 2 ^ ((gkDualExps G).getD i.val 0)
      else 0) = ∑ v ∈ closedNeighborFinset G.induced u, gkDualMult G v := by
    have hrew : (∑ i : Fin (gkDualExps G).length,
        if closedAdjBool G G.distinctVertices i.val ui.val then 2 ^ ((gkDualExps G).getD i.val 0)
        else 0) =
        ∑ i : Fin G.distinctVertices.length,
          if closedAdjBool G G.distinctVertices ui.val i.val then
            2 ^ ((gkDualExps G).getD i.val 0) else 0 :=
      Finset.sum_bij (fun i _ ↦ ⟨i.val, hbe_len ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
        (fun j _ ↦ ⟨⟨j.val, hbe_len.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by rw [closedAdjBool_comm])
    rw [hrew]
    have hfilt : (∑ i : Fin G.distinctVertices.length,
        if closedAdjBool G G.distinctVertices ui.val i.val then
          2 ^ ((gkDualExps G).getD i.val 0) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin G.distinctVertices.length ↦
          G.vertexEquiv i ∈ closedNeighborFinset G.induced u),
          2 ^ ((gkDualExps G).getD i.val 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff := closedAdjBool_eq_true_iff G ui i
      rw [hui_eq] at hiff
      by_cases h : G.vertexEquiv i ∈ closedNeighborFinset G.induced u
      · simp [h, hiff.mpr h]
      · have hf : closedAdjBool G G.distinctVertices ui.val i.val = false := by
          cases hb : closedAdjBool G G.distinctVertices ui.val i.val
          · rfl
          · exact absurd (hiff.mp hb) h
        simp [h, hf]
    rw [hfilt]
    refine Finset.sum_bij (fun i _ ↦ G.vertexEquiv i)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ h ↦ G.vertexEquiv.injective h)
      (fun v hv ↦ ⟨G.vertexEquiv.symm v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using hv⟩, G.vertexEquiv.apply_symm_apply v⟩)
      (fun i _ ↦ by simp [gkDualMult])
  exact hsum_eq ▸ h1

/-- Total dual multiplicity equals `gkDualSum G`. -/
theorem sum_gkDualMult_eq (G : Cslib.Complexity.Graph) :
    ∑ v : {v // v ∈ G.vertices}, gkDualMult G v = gkDualSum G := by
  obtain ⟨_, _, hbe_len, _, _, _, _, _, _, hbs_eq, _, _, _⟩ := gkRun_polyTime_and_inv.2 G
  rw [gkDualSum, hbs_eq, gkWeightSum_eq_finset]
  refine Finset.sum_bij
    (fun v _ ↦ ⟨(G.vertexEquiv.symm v).val, hbe_len.symm ▸ (G.vertexEquiv.symm v).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ _ v₂ _ h ↦ G.vertexEquiv.symm.injective (Fin.ext (by simpa using h)))
    (fun i _ ↦ ⟨G.vertexEquiv ⟨i.val, hbe_len ▸ i.2⟩, Finset.mem_univ _, Fin.ext (by simp)⟩)
    (fun _ _ ↦ rfl)

/-- Total dual multiplicity is polynomially bounded by `8 n (n + 2)^3`. -/
theorem sum_gkDualMult_le_poly (G : Cslib.Complexity.Graph) :
    ∑ v : {v // v ∈ G.vertices}, gkDualMult G v ≤
      8 * G.distinctVertices.length * (G.distinctVertices.length + 2) ^ 3 := by
  rw [sum_gkDualMult_eq]
  obtain ⟨_, _, _, _, hbe_le, _, _, _, _, hbs_eq, _, _, _⟩ := gkRun_polyTime_and_inv.2 G
  rw [gkDualSum, hbs_eq]
  calc gkWeightSum (gkDualExps G)
      ≤ (gkDualExps G).length * 2 ^ gkK G := gkWeightSum_le_length_mul_pow hbe_le
    _ = G.distinctVertices.length * 2 ^ gkK G := by rw [length_gkDualExps]
    _ ≤ G.distinctVertices.length * (8 * (G.distinctVertices.length + 2) ^ 3) :=
        Nat.mul_le_mul_left _ (two_pow_gkK_le G)
    _ = 8 * G.distinctVertices.length * (G.distinctVertices.length + 2) ^ 3 := by ring

/-- Core Garg–Könemann primal-dual `3`-approximation inequality:
`(∑ v, gkDualMult G v) / gkDualThresh G ≤ 3 * ∑ v, gkPrimalWeight G v`. -/
theorem gkDual_ratio_le_three_mul_gkPrimalWeight (G : Cslib.Complexity.Graph) :
    ((∑ v : {v // v ∈ G.vertices}, gkDualMult G v : ℕ) : ℝ) / (gkDualThresh G : ℝ) ≤
      3 * ∑ v : {v // v ∈ G.vertices}, gkPrimalWeight G v := by
  set n := G.distinctVertices.length
  set K := gkK G
  obtain ⟨he_len, hx_len, _, _, _, _, _, hbm_pos, _, _, _, hprog, hpot⟩ :=
    gkRun_polyTime_and_inv.2 G
  by_cases hn0 : n = 0
  · have hemp : IsEmpty {v // v ∈ G.vertices} := ⟨fun v ↦ by
      have hlt := (G.vertexEquiv.symm v).2; omega⟩
    simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hexK : ∃ u ∈ (gkRun G).1.1.1, K ≤ u := by
    rcases hprog with h | hsum_ge
    · exact h
    · by_contra hall
      push Not at hall
      have hlt : ∀ a ∈ (gkRun G).1.1.1, a ≤ K - 1 := fun a ha ↦ by
        have := hall a ha; omega
      have hle_sum : (gkRun G).1.1.1.sum ≤ n * (K - 1) := by
        have haux : ∀ l : List ℕ, (∀ a ∈ l, a ≤ K - 1) → l.sum ≤ l.length * (K - 1) := by
          intro l hl
          induction l with
          | nil => simp
          | cons a tl ih =>
            simp only [List.sum_cons, List.length_cons]
            have ha := hl a (by simp)
            have htl := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
            nlinarith
        exact (haux _ hlt).trans (by rw [he_len])
      have hKpos : 0 < K := by have := six_le_gkK G; omega
      have hstrict : n * (K - 1) < n * K := Nat.mul_lt_mul_of_pos_left (by omega) hn_pos
      have hge' : n * K ≤ (gkRun G).1.1.1.sum := hsum_ge
      omega
  have h2K_le : ((2 : ℝ) ^ K) ≤ (gkWeightSum (gkRun G).1.1.1 : ℝ) := by
    obtain ⟨u, hu, hKu⟩ := hexK
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hnat : 2 ^ K ≤ gkWeightSum (gkRun G).1.1.1 := by
      rw [gkWeightSum_eq_finset]
      have h1 := Finset.single_le_sum (f := fun j : Fin (gkRun G).1.1.1.length ↦
        2 ^ ((gkRun G).1.1.1.getD j.val 0)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨i, hi⟩)
      rw [list_getD_eq _ _ hi] at h1
      exact (Nat.pow_le_pow_right (by norm_num) hKu).trans h1
    exact_mod_cast hnat
  obtain ⟨hbs_pos, hpot_final⟩ := hpot hn_pos
  set β : ℝ := (gkDualSum G : ℝ) / (gkDualThresh G : ℝ)
  have hβ_pos : 0 < β := div_pos (by exact_mod_cast hbs_pos) (by exact_mod_cast hbm_pos)
  have hmain : (2 : ℝ) ^ K ≤ (n : ℝ) * Real.exp (((gkPrimalCounts G).sum : ℝ) / β) :=
    h2K_le.trans hpot_final
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hlog_ineq : (K : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) + ((gkPrimalCounts G).sum : ℝ) / β := by
    have h1 := Real.log_le_log (by positivity) hmain
    rw [Real.log_pow, Real.log_mul hn_posR.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    exact h1
  have hlog_n_le : Real.log (n : ℝ) ≤ ((K : ℝ) / 3) * Real.log 2 := by
    have hn_lt : n < 2 ^ (n + 2).size := by
      have : n + 2 < 2 ^ (n + 2).size := Nat.lt_size_self (n + 2)
      omega
    have hn_leR : (n : ℝ) ≤ (2 : ℝ) ^ ((n + 2).size) := by exact_mod_cast hn_lt.le
    have h1 := Real.log_le_log hn_posR hn_leR
    rw [Real.log_pow] at h1
    have hKeq : ((n + 2).size : ℝ) = (K : ℝ) / 3 := by
      have : K = 3 * (n + 2).size := rfl
      rw [this]; push_cast; ring
    rw [hKeq] at h1
    exact h1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hK_div3 : (K : ℝ) / 3 ≤ ((gkPrimalCounts G).sum : ℝ) / β := by
    have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hKposR : (0 : ℝ) < (K : ℝ) := by
    have := six_le_gkK G; exact_mod_cast (by omega : 0 < K)
  have hβ_le : β ≤ 3 * (((gkPrimalCounts G).sum : ℝ) / (K : ℝ)) := by
    have h1 : (K : ℝ) / 3 * β ≤ ((gkPrimalCounts G).sum : ℝ) :=
      (le_div_iff₀ hβ_pos).mp hK_div3
    have h2 : β * (K : ℝ) ≤ 3 * ((gkPrimalCounts G).sum : ℝ) := by linarith
    have h3 : 3 * (((gkPrimalCounts G).sum : ℝ) / (K : ℝ)) =
        (3 * ((gkPrimalCounts G).sum : ℝ)) / (K : ℝ) := by ring
    rw [h3, le_div_iff₀ hKposR]
    exact h2
  have hsum_primal : ∑ v : {v // v ∈ G.vertices}, gkPrimalWeight G v =
      ((gkPrimalCounts G).sum : ℝ) / (K : ℝ) := by
    simp only [gkPrimalWeight]
    rw [← Finset.sum_div]
    congr 1
    rw [list_sum_eq_finset (gkPrimalCounts G), Nat.cast_sum]
    refine Finset.sum_bij
      (fun v _ ↦ ⟨(G.vertexEquiv.symm v).val, hx_len.symm ▸ (G.vertexEquiv.symm v).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun v₁ _ v₂ _ h ↦ G.vertexEquiv.symm.injective (Fin.ext (Fin.mk.inj h)))
      (fun i _ ↦ ⟨G.vertexEquiv ⟨i.val, hx_len ▸ i.2⟩, Finset.mem_univ _, Fin.ext (by simp)⟩)
      (fun _ _ ↦ rfl)
  rw [sum_gkDualMult_eq, hsum_primal]
  exact hβ_le

/-- **Primal 3-approximation guarantee** of the polynomial-time Garg–Könemann solver:
`\alpha_2^*(G.induced) ≤ 3 · ∑ v, gkPrimalWeight G v`. -/
theorem fracDist2IndepNum_le_three_mul_gkPrimalWeight (G : Cslib.Complexity.Graph) :
    fracDist2IndepNum G.induced ≤ 3 * ∑ v : {v // v ∈ G.vertices}, gkPrimalWeight G v := by
  rw [← fracDomNum_eq_fracDist2IndepNum]
  have hfd_le : fracDomNum G.induced ≤
      ((∑ v : {v // v ∈ G.vertices}, gkDualMult G v : ℕ) : ℝ) / (gkDualThresh G : ℝ) := by
    let y : {v // v ∈ G.vertices} → ℝ :=
      fun v ↦ min 1 ((gkDualMult G v : ℝ) / (gkDualThresh G : ℝ))
    have htpos : (0 : ℝ) < (gkDualThresh G : ℝ) := by
      exact_mod_cast one_le_gkDualThresh G
    have hy : IsFracDom G.induced y := by
      refine ⟨fun v ↦ le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) htpos.le),
        fun v ↦ min_le_left _ _, fun u ↦ ?_⟩
      by_cases hex : ∃ v ∈ closedNeighborFinset G.induced u,
          1 ≤ (gkDualMult G v : ℝ) / (gkDualThresh G : ℝ)
      · obtain ⟨v, hv, hge⟩ := hex
        have hy_v : y v = 1 := min_eq_left hge
        have hle := Finset.single_le_sum
          (f := y) (fun w _ ↦ le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) htpos.le)) hv
        linarith
      · push Not at hex
        have hsum_eq : ∑ v ∈ closedNeighborFinset G.induced u, y v =
            ∑ v ∈ closedNeighborFinset G.induced u,
              (gkDualMult G v : ℝ) / (gkDualThresh G : ℝ) :=
          Finset.sum_congr rfl fun v hv ↦ min_eq_right (hex v hv).le
        rw [hsum_eq, ← Finset.sum_div, one_le_div htpos]
        exact_mod_cast gkDualMult_covers G u
    calc fracDomNum G.induced
        ≤ ∑ v : {v // v ∈ G.vertices}, y v := fracDomNum_le_sum hy
      _ ≤ ∑ v : {v // v ∈ G.vertices}, (gkDualMult G v : ℝ) / (gkDualThresh G : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ min_le_right _ _
      _ = ((∑ v : {v // v ∈ G.vertices}, gkDualMult G v : ℕ) : ℝ) / (gkDualThresh G : ℝ) := by
          rw [← Finset.sum_div, Nat.cast_sum]
  exact hfd_le.trans (gkDual_ratio_le_three_mul_gkPrimalWeight G)

/-- **Dual 3-approximation guarantee** of the polynomial-time Garg–Könemann solver:
`(∑ v, gkDualMult G v) / gkDualThresh G ≤ 3 · \gamma^*(G.induced)`. -/
theorem gkDual_ratio_le_three_mul_fracDomNum (G : Cslib.Complexity.Graph) :
    ((∑ v : {v // v ∈ G.vertices}, gkDualMult G v : ℕ) : ℝ) / (gkDualThresh G : ℝ) ≤
      3 * fracDomNum G.induced := by
  rw [fracDomNum_eq_fracDist2IndepNum]
  have hprimal_le : ∑ v : {v // v ∈ G.vertices}, gkPrimalWeight G v ≤ fracDist2IndepNum G.induced :=
    sum_le_fracDist2IndepNum (gkPrimalWeight_isFracDist2Indep G)
  exact (gkDual_ratio_le_three_mul_gkPrimalWeight G).trans (by linarith)

/-- Total primal weight equals `(gkPrimalCounts G).sum / gkK G`. -/
theorem sum_gkPrimalWeight_eq (G : Cslib.Complexity.Graph) :
    ∑ v : {v // v ∈ G.vertices}, gkPrimalWeight G v =
      ((gkPrimalCounts G).sum : ℝ) / (gkK G : ℝ) := by
  have hx_len := length_gkPrimalCounts G
  simp only [gkPrimalWeight]
  rw [← Finset.sum_div]
  congr 1
  rw [list_sum_eq_finset (gkPrimalCounts G), Nat.cast_sum]
  refine Finset.sum_bij
    (fun v _ ↦ ⟨(G.vertexEquiv.symm v).val, lt_of_lt_of_eq (G.vertexEquiv.symm v).2 hx_len.symm⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ _ v₂ _ h ↦ G.vertexEquiv.symm.injective (Fin.ext (Fin.mk.inj h)))
    (fun i _ ↦ ⟨G.vertexEquiv ⟨i.val, lt_of_lt_of_eq i.2 hx_len⟩,
      Finset.mem_univ _, Fin.ext (by simp)⟩)
    (fun _ _ ↦ rfl)

/-- Vertex-wise formula for `gkDualMult G v`. -/
theorem gkDualMult_apply (G : Cslib.Complexity.Graph) (v : {v // v ∈ G.vertices}) :
    gkDualMult G v = 2 ^ ((gkDualExps G).getD (G.vertexEquiv.symm v).val 0) := rfl

/-- Total dual weight sum of `gkDualExps G` equals `∑ v, gkDualMult G v`. -/
theorem gkWeightSum_gkDualExps_eq (G : Cslib.Complexity.Graph) :
    gkWeightSum (gkDualExps G) = ∑ v : {v // v ∈ G.vertices}, gkDualMult G v := by
  have hbe_len := length_gkDualExps G
  rw [gkWeightSum_eq_finset]
  refine Finset.sum_bij
    (fun i _ ↦ G.vertexEquiv ⟨i.val, lt_of_lt_of_eq i.2 hbe_len⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj (G.vertexEquiv.injective h)))
    (fun v _ ↦ ⟨⟨(G.vertexEquiv.symm v).val, lt_of_lt_of_eq (G.vertexEquiv.symm v).2 hbe_len.symm⟩,
      Finset.mem_univ _, by simp⟩)
    (fun i _ ↦ by simp [gkDualMult])

end GKAlgorithm

end Papers.arxiv_2606_31369

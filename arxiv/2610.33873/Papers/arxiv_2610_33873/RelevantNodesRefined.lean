module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Daniel Tamayo-Castro, Aldo
   Ramirez-Arellano, Juan Bory-Reyes, "Exploring topological features of a complex network of
   prime factors and composite numbers", arXiv:2610.33873 (v1),
   https://arxiv.org/abs/2610.33873v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2610_33873.ConnectivityAndDiameter
public import Papers.arxiv_2610_33873.RelevantNodes

import Mathlib.Tactic.Linarith

/-!
# Weighted Degree Difference and No Disconnection Algorithms for Relevant Nodes

This module formalizes the two refined relevant-node algorithms introduced in Section III.B of the
paper:

1. **Algorithm 2 (Weighted Degree Difference)**: normalizes each node's
   degree by the average network degree and scans consecutive sorted degrees within a dynamic
   window of length $\max(\lceil \ln N \rceil, L)$ for jumps exceeding $1$.
2. **Algorithm 3 (No Disconnection Algorithm)**: sorts the output of Algorithm 1 in ascending
   vertex order and iteratively removes any candidate vertex whose deletion preserves connectivity
   of the remaining network. On the prime-factor network $R(N)$ for every $N \ge 6$, this
   refinement isolates precisely the prime numbers $p \le \sqrt{N}$, and removing any subset (or
   all) of the primes in $(\sqrt{N}, N/2]$ simultaneously preserves connectivity.

## Main declarations

- **Weighted degree and Algorithm 2**:
  - `Papers.arxiv_2610_33873.averageDegree`,
    `Papers.arxiv_2610_33873.averageDegree_eq_two_mul_card_edges`,
    `Papers.arxiv_2610_33873.averageDegree_pos`,
    `Papers.arxiv_2610_33873.weightedDegree`,
    `Papers.arxiv_2610_33873.weightedDegree_nonneg`: average network degree and normalized
    weighted degree $g_p(v) = \deg(v) / AD$.
  - `Papers.arxiv_2610_33873.weightedDegreeWindowLen`,
    `Papers.arxiv_2610_33873.firstWeightedDegreeJumpAux`,
    `Papers.arxiv_2610_33873.weightedDegreeDifferenceAux`,
    `Papers.arxiv_2610_33873.weightedDegreeDifferenceAlgo`,
    `Papers.arxiv_2610_33873.weightedDegreeDifferenceAlgo_sublist`,
    `Papers.arxiv_2610_33873.nodup_weightedDegreeDifferenceAlgo`,
    `Papers.arxiv_2610_33873.weightedDegree_gt_one_of_mem_weightedDegreeDifferenceAlgo`:
    Algorithm 2 implementation, sublist/nodup invariants, and guarantee that selected nodes exceed
    average degree whenever the list is not exhausted.
- **Algorithm 3 (No Disconnection) and characterization on $R(N)$**:
  - `Papers.arxiv_2610_33873.noDisconnectionCandidates`,
    `Papers.arxiv_2610_33873.noDisconnectionStepAux`,
    `Papers.arxiv_2610_33873.noDisconnectionAlgo`: ascending-order post-processing of Algorithm 1
    retaining only vertices whose removal disconnects the remaining subgraph.
  - `Papers.arxiv_2610_33873.connected_induce_compl_of_subset_diff_reducedNodes`: simultaneous
    removal of any subset (or all) of primes in $(\sqrt{N}, N/2]$ preserves connectivity of $R(N)$
    for every $N \ge 4$.
  - `Papers.arxiv_2610_33873.noDisconnectionAlgo_primeFactorGraph`,
    `Papers.arxiv_2610_33873.mem_noDisconnectionAlgo_primeFactorGraph_iff`,
    `Papers.arxiv_2610_33873.mem_noDisconnectionAlgo_primeFactorGraph_real_iff`: exact
    characterization proving Algorithm 3 on $R(N)$ returns precisely the primes $p \le \sqrt{N}$
    in increasing order for every $N \ge 6$.

## Source correspondence

Corresponds to Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, and Juan Bory-Reyes,
*Exploring topological features of a complex network of prime factors and composite numbers*,
`arXiv:2610.33873v1` (`apssamp.tex`):

- **Section III.B, Algorithm 2 (`\label{AlgoWeighDeg}`, lines 354–363)**:
  `averageDegree`, `weightedDegree`, `weightedDegreeWindowLen`, `weightedDegreeDifferenceAlgo`.
- **Section III.B, Algorithm 3 (lines 380–391)**:
  `noDisconnectionAlgo`, `connected_induce_compl_of_subset_diff_reducedNodes`,
  `noDisconnectionAlgo_primeFactorGraph`.

## Formalization Notes

None for the results in this module. (For $N \in \{4, 5\}$, $V(R(N)) = \{2, 4\}$ has only two
vertices so removing $2$ leaves the singleton $\{4\}$ connected; for all $N \ge 6$, removing any
prime $p \le \sqrt{N}$ leaves $p^2$ isolated in a graph of at least two remaining vertices, so
`noDisconnectionAlgo_primeFactorGraph` holds for every $N \ge 6$.)
-/

@[expose] public section

namespace Papers.arxiv_2610_33873

/-! ### 1. Average Degree, Weighted Degree, and Algorithm 2 -/

section Algorithm2

variable {V : Type*}

/-- Average vertex degree $AD = \frac{1}{|V|} \sum_{v \in V} \deg(v)$ of a finite simple graph. -/
noncomputable def averageDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

/-- Unfolding lemma for `averageDegree`. -/
lemma averageDegree_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    averageDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) :=
  rfl

/-- Handshaking identity expressing `averageDegree G` as `2 * |E(G)| / |V(G)|`. -/
theorem averageDegree_eq_two_mul_card_edges (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    averageDegree G = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  rw [averageDegree_def]
  congr 1
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  exact_mod_cast hsum

/-- `averageDegree G` is strictly positive whenever `G` has at least one edge. -/
lemma averageDegree_pos {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hedge : G.edgeFinset.Nonempty) : 0 < averageDegree G := by
  rw [averageDegree_eq_two_mul_card_edges]
  obtain ⟨e, he⟩ := hedge
  have hcardE : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨e, he⟩
  have hneV : Nonempty V := by
    induction e using Sym2.ind with
    | _ u _ => exact ⟨u⟩
  have hcardV : 0 < Fintype.card V := Fintype.card_pos
  positivity

/-- Weighted degree $g_p(v) = \deg(v) / AD$ of a vertex `v` in a finite simple graph `G`. -/
noncomputable def weightedDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : ℝ :=
  (G.degree v : ℝ) / averageDegree G

/-- Unfolding lemma for `weightedDegree`. -/
lemma weightedDegree_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    weightedDegree G v = (G.degree v : ℝ) / averageDegree G :=
  rfl

/-- Nonnegativity of `weightedDegree G v`. -/
lemma weightedDegree_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    0 ≤ weightedDegree G v := by
  rw [weightedDegree_def, averageDegree_def]
  exact div_nonneg (Nat.cast_nonneg _)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Dynamic search window length $\max(\lceil \ln N \rceil, L)$ in Algorithm 2. -/
noncomputable def weightedDegreeWindowLen (N L : ℕ) : ℕ :=
  max (Nat.ceil (Real.log (N : ℝ))) L

/-- Unfolding lemma for `weightedDegreeWindowLen`. -/
lemma weightedDegreeWindowLen_def (N L : ℕ) :
    weightedDegreeWindowLen N L = max (Nat.ceil (Real.log (N : ℝ))) L :=
  rfl

/-- Scan at most `rem` consecutive pairs `(xs[j], xs[j+1])` from the start of `xs` for the first
index `j` with `weightedDegree G xs[j] - weightedDegree G xs[j+1] > 1`. -/
noncomputable def firstWeightedDegreeJumpAux (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : List V → ℕ → Option ℕ
  | [], _ => none
  | [_], _ => none
  | _ :: _ :: _, 0 => none
  | x :: y :: rest, rem + 1 =>
    if 1 < weightedDegree G x - weightedDegree G y then some 0
    else (firstWeightedDegreeJumpAux G (y :: rest) rem).map (· + 1)

/-- Specification of `firstWeightedDegreeJumpAux`: if `some j` is returned, then `j + 1 < xs.length`
and `weightedDegree G xs[j] - weightedDegree G xs[j + 1] > 1`. -/
lemma firstWeightedDegreeJumpAux_spec (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    ∀ (xs : List V) (rem j : ℕ),
      firstWeightedDegreeJumpAux G xs rem = some j →
        ∃ (hj : j + 1 < xs.length),
          1 < weightedDegree G xs[j] - weightedDegree G xs[j + 1]
  | [], _, _, h => by simp [firstWeightedDegreeJumpAux] at h
  | [_], _, _, h => by simp [firstWeightedDegreeJumpAux] at h
  | _ :: _ :: _, 0, _, h => by simp [firstWeightedDegreeJumpAux] at h
  | x :: y :: rest, rem + 1, j, h => by
    rw [firstWeightedDegreeJumpAux] at h
    split_ifs at h with hjump
    · injection h with hj
      subst hj
      exact ⟨by simp, hjump⟩
    · rw [Option.map_eq_some_iff] at h
      rcases h with ⟨k, hk, rfl⟩
      obtain ⟨hk_len, hk_jump⟩ := firstWeightedDegreeJumpAux_spec G (y :: rest) rem k hk
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons] at hk_len ⊢
        omega
      · simpa using hk_jump

/-- Recursive loop of Algorithm 2 (Weighted Degree Difference) starting with accumulated relevant
list `acc` and remaining degree-sorted nodes `xs`. -/
noncomputable def weightedDegreeDifferenceAux (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (N : ℕ) (acc : List V) (xs : List V) : List V :=
  match h : firstWeightedDegreeJumpAux G xs (weightedDegreeWindowLen N acc.length) with
  | none => acc
  | some j =>
    have hj : j + 1 < xs.length := (firstWeightedDegreeJumpAux_spec G xs _ j h).1
    weightedDegreeDifferenceAux G N (acc ++ xs.take (j + 1)) (xs.drop (j + 1))
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Algorithm 2 (Weighted Degree Difference): given a finite simple graph
`G` and scale parameter `N`, sorts vertices from highest to lowest degree and iteratively extracts
prefixes preceding weighted-degree drops exceeding `1` within windows of length
`max ⌈ln N⌉ L`. -/
noncomputable def weightedDegreeDifferenceAlgo [LinearOrder V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (N : ℕ) : List V :=
  weightedDegreeDifferenceAux G N [] (disconnectionSortedList G Finset.univ)

/-- Unfolding lemma for `weightedDegreeDifferenceAlgo`. -/
lemma weightedDegreeDifferenceAlgo_def [LinearOrder V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (N : ℕ) :
    weightedDegreeDifferenceAlgo G N =
      weightedDegreeDifferenceAux G N [] (disconnectionSortedList G Finset.univ) :=
  rfl

private lemma weightedDegreeDifferenceAux_sublist (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (N : ℕ) (acc xs : List V) :
    (weightedDegreeDifferenceAux G N acc xs).Sublist (acc ++ xs) := by
  rw [weightedDegreeDifferenceAux]
  split
  · exact List.sublist_append_left acc xs
  · next j h =>
    have hj : j + 1 < xs.length := (firstWeightedDegreeJumpAux_spec G xs _ j h).1
    have ih := weightedDegreeDifferenceAux_sublist G N (acc ++ xs.take (j + 1)) (xs.drop (j + 1))
    rw [List.append_assoc, List.take_append_drop] at ih
    exact ih
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- The output of Algorithm 2 is always a sublist of `disconnectionSortedList G Finset.univ`. -/
theorem weightedDegreeDifferenceAlgo_sublist [LinearOrder V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (N : ℕ) :
    (weightedDegreeDifferenceAlgo G N).Sublist (disconnectionSortedList G Finset.univ) := by
  simpa [weightedDegreeDifferenceAlgo_def] using
    weightedDegreeDifferenceAux_sublist G N [] (disconnectionSortedList G Finset.univ)

/-- The list of relevant nodes produced by Algorithm 2 has no duplicate vertices. -/
theorem nodup_weightedDegreeDifferenceAlgo [LinearOrder V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (N : ℕ) :
    (weightedDegreeDifferenceAlgo G N).Nodup :=
  (weightedDegreeDifferenceAlgo_sublist G N).nodup (nodup_disconnectionSortedList G Finset.univ)

/-- Every vertex selected by Algorithm 2 precedes later vertices in `disconnectionOrder`. -/
theorem pairwise_weightedDegreeDifferenceAlgo [LinearOrder V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (N : ℕ) :
    (weightedDegreeDifferenceAlgo G N).Pairwise (disconnectionOrder G Finset.univ) :=
  List.Pairwise.sublist (weightedDegreeDifferenceAlgo_sublist G N)
    (pairwise_disconnectionSortedList G Finset.univ)

private lemma weightedDegreeDifferenceAux_gt_one (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (N : ℕ) (hedge : G.edgeFinset.Nonempty) :
    ∀ (k : ℕ) (acc xs : List V), xs.length ≤ k →
      (acc ++ xs).Pairwise (fun u w ↦ G.degree w ≤ G.degree u) →
      (∀ v ∈ acc, 1 < weightedDegree G v) →
      ∀ v ∈ weightedDegreeDifferenceAux G N acc xs, 1 < weightedDegree G v
  | 0, acc, xs, hlen, _, hacc, v, hv => by
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hxs
    rw [weightedDegreeDifferenceAux] at hv
    simp only [firstWeightedDegreeJumpAux] at hv
    exact hacc v hv
  | k + 1, acc, xs, hlen, hpw, hacc, v, hv => by
    rw [weightedDegreeDifferenceAux] at hv
    split at hv
    · exact hacc v hv
    · next j h =>
      obtain ⟨hj, hjump⟩ := firstWeightedDegreeJumpAux_spec G xs _ j h
      have hdrop_len : (xs.drop (j + 1)).length ≤ k := by
        simp only [List.length_drop]
        omega
      have hsplit : acc ++ xs = (acc ++ xs.take (j + 1)) ++ xs.drop (j + 1) := by
        rw [List.append_assoc, List.take_append_drop]
      have hpw' : ((acc ++ xs.take (j + 1)) ++ xs.drop (j + 1)).Pairwise
          (fun u w ↦ G.degree w ≤ G.degree u) := hsplit ▸ hpw
      have hacc' : ∀ u ∈ acc ++ xs.take (j + 1), 1 < weightedDegree G u := by
        intro u hu
        rcases List.mem_append.mp hu with hu_acc | hu_take
        · exact hacc u hu_acc
        · obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hu_take
          rw [List.length_take] at hi_len
          have hi_xs : i < xs.length := by omega
          have hi_le_j : i ≤ j := by omega
          rw [List.getElem_take]
          have hdeg_le : G.degree xs[j] ≤ G.degree xs[i] := by
            rcases eq_or_lt_of_le hi_le_j with rfl | hlt
            · exact le_rfl
            · have hpw_xs : xs.Pairwise (fun a b ↦ G.degree b ≤ G.degree a) :=
                (List.pairwise_append.mp hpw).2.1
              exact List.Pairwise.rel_get_of_lt hpw_xs hlt
          have havg_pos : 0 < averageDegree G := averageDegree_pos hedge
          have hwd_le : weightedDegree G xs[j] ≤ weightedDegree G xs[i] := by
            rw [weightedDegree_def, weightedDegree_def]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hdeg_le) havg_pos.le
          have hw_nonneg : 0 ≤ weightedDegree G xs[j + 1] := weightedDegree_nonneg G xs[j + 1]
          linarith
      exact weightedDegreeDifferenceAux_gt_one G N hedge k (acc ++ xs.take (j + 1))
        (xs.drop (j + 1)) hdrop_len hpw' hacc' v hv

/-- Every vertex selected by Algorithm 2 on a nonempty-edge graph has weighted degree strictly
greater than `1` (exceeding the average degree of the network). -/
theorem weightedDegree_gt_one_of_mem_weightedDegreeDifferenceAlgo [LinearOrder V]
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (N : ℕ)
    (hedge : G.edgeFinset.Nonempty) {v : V}
    (hv : v ∈ weightedDegreeDifferenceAlgo G N) :
    1 < weightedDegree G v := by
  rw [weightedDegreeDifferenceAlgo_def] at hv
  have hpw : (disconnectionSortedList G Finset.univ).Pairwise
      (fun a b ↦ G.degree b ≤ G.degree a) := by
    refine (pairwise_disconnectionSortedList G Finset.univ).imp ?_
    intro a b hab
    rw [disconnectionOrder_def, inducedDeg_univ, inducedDeg_univ] at hab
    rcases hab with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  exact weightedDegreeDifferenceAux_gt_one G N hedge _ [] (disconnectionSortedList G Finset.univ)
    le_rfl (by simpa using hpw) (by simp) v hv

end Algorithm2

/-! ### 2. Algorithm 3 (No Disconnection Algorithm) and Characterization on $R(N)$ -/

section Algorithm3

variable {V : Type*}

/-- Candidate list for Algorithm 3: the relevant nodes of Algorithm 1 sorted from smallest to
largest according to the vertex order `u ≤ v`. -/
def noDisconnectionCandidates [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : List V :=
  (disconnectionRelevantNodes G).insertionSort (· ≤ ·)

/-- Unfolding lemma for `noDisconnectionCandidates`. -/
lemma noDisconnectionCandidates_def [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    noDisconnectionCandidates G = (disconnectionRelevantNodes G).insertionSort (· ≤ ·) :=
  rfl

/-- Iterative refinement loop of Algorithm 3 (No Disconnection): removes `v` from the active vertex
set `S` if `(G.induce (S.erase v : Set V)).Connected` holds (so no remaining vertices become
disconnected), and otherwise retains `v` in both the relevant list and `S`. -/
noncomputable def noDisconnectionStepAux [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : List V → List V
  | [] => []
  | v :: rest =>
    by
      classical
      exact if (G.induce (S.erase v : Set V)).Connected then
        noDisconnectionStepAux G (S.erase v) rest
      else
        v :: noDisconnectionStepAux G S rest

/-- Algorithm 3 (No Disconnection Algorithm): refines `disconnectionRelevantNodes G` in ascending
vertex order by discarding any node whose deletion leaves the remaining network connected. -/
noncomputable def noDisconnectionAlgo [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : List V :=
  noDisconnectionStepAux G Finset.univ (noDisconnectionCandidates G)

/-- Unfolding lemma for `noDisconnectionAlgo`. -/
lemma noDisconnectionAlgo_def [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    noDisconnectionAlgo G = noDisconnectionStepAux G Finset.univ (noDisconnectionCandidates G) :=
  rfl

/-- Simultaneous removal connectivity on $R(N)$: for every $N \ge 4$, removing any subset $U$ (or
all) of the primes in $(\sqrt{N}, N/2]$ leaves a connected induced subgraph containing $R'(N)$. -/
theorem connected_induce_compl_of_subset_diff_reducedNodes {N : ℕ} (hN : 4 ≤ N)
    {U : Set (Node N)} (hU : ∀ u ∈ U, u.1 ∉ reducedNodes N) :
    ((primeFactorGraph N).induce {u : Node N | u ∉ U}).Connected := by
  let H := (primeFactorGraph N).induce {u : Node N | u ∉ U}
  have h4_red : 4 ∈ reducedNodes N :=
    (composite_mem_reducedNodes_iff (by decide) (by decide)).mpr hN
  have h4_node : 4 ∈ primeFactorNodes N := reducedNodes_subset_primeFactorNodes N h4_red
  let v4 : Node N := ⟨4, h4_node⟩
  have hv4_H : v4 ∈ ({u : Node N | u ∉ U} : Set (Node N)) := fun hv4U ↦ hU v4 hv4U h4_red
  have hred_reach : ∀ a b : ReducedNode N,
      H.Reachable ⟨reducedToNode N a, fun haU ↦ hU _ haU a.2⟩
        ⟨reducedToNode N b, fun hbU ↦ hU _ hbU b.2⟩ := by
    intro a b
    obtain ⟨w⟩ := preconnected_reducedGraph N a b
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hadj : H.Adj ⟨reducedToNode N x, fun hxU ↦ hU _ hxU x.2⟩
          ⟨reducedToNode N y, fun hyU ↦ hU _ hyU y.2⟩ :=
        (reducedGraphEmbedding N).map_rel_iff.mpr hxy
      exact (SimpleGraph.Adj.reachable hadj).trans ih
  have hto_red : ∀ x : {u : Node N | u ∉ U},
      ∃ a : ReducedNode N,
        H.Reachable x ⟨reducedToNode N a, fun haU ↦ hU _ haU a.2⟩ := by
    intro x
    by_cases hx : x.1.1 ∈ reducedNodes N
    · exact ⟨⟨x.1.1, hx⟩, SimpleGraph.Reachable.refl _⟩
    · have hmem := mem_primeFactorNodes_iff.mp x.1.2
      by_cases hp : x.1.1.Prime
      · have h2x_le : 2 * x.1.1 ≤ N := hmem.2.2 hp
        have hnp_2x : ¬ (2 * x.1.1).Prime := by
          intro hpm
          rw [Nat.prime_mul_iff] at hpm
          rcases hpm with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact Nat.Prime.ne_one hp h1
          · exact Nat.Prime.ne_one Nat.prime_two h1
        have h2x_red : 2 * x.1.1 ∈ reducedNodes N :=
          (composite_mem_reducedNodes_iff (by have := hp.two_le; omega) hnp_2x).mpr h2x_le
        let m : ReducedNode N := ⟨2 * x.1.1, h2x_red⟩
        have hadj : H.Adj x ⟨reducedToNode N m, fun hmU ↦ hU _ hmU m.2⟩ := by
          rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, primeFactorGraph_adj_iff,
            primeFactorAdj_iff]
          left
          refine ⟨hp, ?_, hnp_2x, dvd_mul_left x.1.1 2⟩
          change 2 ≤ 2 * x.1.1
          have := hp.two_le
          omega
        exact ⟨m, SimpleGraph.Adj.reachable hadj⟩
      · let xR : ReducedNode N := ⟨x.1.1, (composite_mem_reducedNodes_iff hmem.1 hp).mpr hmem.2.1⟩
        exact ⟨xR, SimpleGraph.Reachable.refl _⟩
  have : Nonempty {u : Node N | u ∉ U} := ⟨⟨v4, hv4_H⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, hxa⟩ := hto_red x
  obtain ⟨b, hyb⟩ := hto_red y
  exact hxa.trans ((hred_reach a b).trans hyb.symm)

private lemma connected_induce_erase_of_not_reduced {N : ℕ} (hN : 4 ≤ N)
    {S : Finset (Node N)} (hred : ∀ u : Node N, u.1 ∈ reducedNodes N → u ∈ S)
    {p : Node N} (hp_not_red : p.1 ∉ reducedNodes N) :
    ((primeFactorGraph N).induce (S.erase p : Set (Node N))).Connected := by
  let H := (primeFactorGraph N).induce (S.erase p : Set (Node N))
  have h4_red : 4 ∈ reducedNodes N :=
    (composite_mem_reducedNodes_iff (by decide) (by decide)).mpr hN
  let v4 : Node N := ⟨4, reducedNodes_subset_primeFactorNodes N h4_red⟩
  have hv4_ne : v4 ≠ p := fun h ↦ hp_not_red (h ▸ h4_red)
  have hv4_S : v4 ∈ (S.erase p : Set (Node N)) := by
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨hv4_ne, hred v4 h4_red⟩
  have hred_S : ∀ a : ReducedNode N, reducedToNode N a ∈ (S.erase p : Set (Node N)) := by
    intro a
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun h ↦ hp_not_red (h ▸ a.2), hred (reducedToNode N a) a.2⟩
  have hred_reach : ∀ a b : ReducedNode N,
      H.Reachable ⟨reducedToNode N a, hred_S a⟩ ⟨reducedToNode N b, hred_S b⟩ := by
    intro a b
    obtain ⟨w⟩ := preconnected_reducedGraph N a b
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hadj : H.Adj ⟨reducedToNode N x, hred_S x⟩ ⟨reducedToNode N y, hred_S y⟩ :=
        (reducedGraphEmbedding N).map_rel_iff.mpr hxy
      exact (SimpleGraph.Adj.reachable hadj).trans ih
  have hto_red : ∀ x : (S.erase p : Set (Node N)),
      ∃ a : ReducedNode N, H.Reachable x ⟨reducedToNode N a, hred_S a⟩ := by
    intro x
    have hmem := mem_primeFactorNodes_iff.mp x.1.2
    by_cases hx : x.1.1 ∈ reducedNodes N
    · exact ⟨⟨x.1.1, hx⟩, SimpleGraph.Reachable.refl _⟩
    · by_cases hp : x.1.1.Prime
      · have h2x_le : 2 * x.1.1 ≤ N := hmem.2.2 hp
        have hnp_2x : ¬ (2 * x.1.1).Prime := by
          intro hpm
          rw [Nat.prime_mul_iff] at hpm
          rcases hpm with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact Nat.Prime.ne_one hp h1
          · exact Nat.Prime.ne_one Nat.prime_two h1
        have h2x_red : 2 * x.1.1 ∈ reducedNodes N :=
          (composite_mem_reducedNodes_iff (by have := hp.two_le; omega) hnp_2x).mpr h2x_le
        let m : ReducedNode N := ⟨2 * x.1.1, h2x_red⟩
        have hadj : H.Adj x ⟨reducedToNode N m, hred_S m⟩ := by
          rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, primeFactorGraph_adj_iff,
            primeFactorAdj_iff]
          left
          refine ⟨hp, ?_, hnp_2x, dvd_mul_left x.1.1 2⟩
          change 2 ≤ 2 * x.1.1
          have := hp.two_le
          omega
        exact ⟨m, SimpleGraph.Adj.reachable hadj⟩
      · exact ⟨⟨x.1.1, (composite_mem_reducedNodes_iff hmem.1 hp).mpr hmem.2.1⟩,
          SimpleGraph.Reachable.refl _⟩
  have : Nonempty (S.erase p : Set (Node N)) := ⟨⟨v4, hv4_S⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, hxa⟩ := hto_red x
  obtain ⟨b, hyb⟩ := hto_red y
  exact hxa.trans ((hred_reach a b).trans hyb.symm)

private lemma not_connected_induce_erase_of_prime_sq_le {N : ℕ} (hN : 6 ≤ N)
    {S : Finset (Node N)} (hred : ∀ u : Node N, u.1 ∈ reducedNodes N → u ∈ S)
    {p : Node N} (hp : p.1.Prime) (hpsq : p.1 ^ 2 ≤ N) :
    ¬ ((primeFactorGraph N).induce (S.erase p : Set (Node N))).Connected := by
  intro hconn
  have hnp_sq : ¬ (p.1 ^ 2).Prime := by
    intro hpm
    rw [sq, Nat.prime_mul_iff] at hpm
    rcases hpm with ⟨_, hp1⟩ | ⟨_, hp1⟩ <;> exact hp.ne_one hp1
  have h4_le_sq : 4 ≤ p.1 ^ 2 := by
    have := hp.two_le
    nlinarith
  have hsq_red : p.1 ^ 2 ∈ reducedNodes N :=
    (composite_mem_reducedNodes_iff (by omega) hnp_sq).mpr hpsq
  let m : Node N := ⟨p.1 ^ 2, reducedNodes_subset_primeFactorNodes N hsq_red⟩
  have hm_ne_p : m ≠ p := by
    intro heq
    have hval : p.1 ^ 2 = p.1 := congrArg Subtype.val heq
    have := hp.two_le
    nlinarith
  have hm_mem : m ∈ (S.erase p : Set (Node N)) := by
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨hm_ne_p, hred m hsq_red⟩
  obtain ⟨w, hw_mem, hw_ne_m⟩ : ∃ w : Node N, w ∈ (S.erase p : Set (Node N)) ∧ w ≠ m := by
    by_cases hp2 : p.1 = 2
    · have h6_red : 6 ∈ reducedNodes N :=
        (composite_mem_reducedNodes_iff (by decide) (by decide)).mpr hN
      let v6 : Node N := ⟨6, reducedNodes_subset_primeFactorNodes N h6_red⟩
      refine ⟨v6, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨fun h ↦ by have : (6 : ℕ) = p.1 := congrArg Subtype.val h; omega, hred v6 h6_red⟩
      · intro h
        have : (6 : ℕ) = p.1 ^ 2 := congrArg Subtype.val h
        nlinarith
    · have h2_red : 2 ∈ reducedNodes N := (prime_mem_reducedNodes_iff Nat.prime_two).mpr (by omega)
      let v2 : Node N := ⟨2, reducedNodes_subset_primeFactorNodes N h2_red⟩
      refine ⟨v2, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨fun h ↦ hp2 (congrArg Subtype.val h).symm, hred v2 h2_red⟩
      · intro h
        have : (2 : ℕ) = p.1 ^ 2 := congrArg Subtype.val h
        omega
  obtain ⟨walk⟩ := hconn.preconnected ⟨m, hm_mem⟩ ⟨w, hw_mem⟩
  cases walk with
  | nil => exact hw_ne_m rfl
  | @cons _ z _ hmz _ =>
    have hz_ne_p : z.1 ≠ p := (Finset.mem_erase.mp z.2).1
    have hadj : (primeFactorGraph N).Adj m z.1 := hmz
    rw [primeFactorGraph_adj_iff, primeFactorAdj_iff] at hadj
    rcases hadj with ⟨hmp, _⟩ | ⟨hzp, _, _, hdvd⟩
    · exact hnp_sq hmp
    · have hzdvd : z.1.1 ∣ p.1 := hzp.dvd_of_dvd_pow hdvd
      have hzeq : z.1.1 = p.1 := (Nat.prime_dvd_prime_iff_eq hzp hp).mp hzdvd
      exact hz_ne_p (Subtype.ext hzeq)

private lemma noDisconnectionStepAux_primeFactorGraph {N : ℕ} (hN : 6 ≤ N) :
    ∀ (rest : List (Node N)) (S : Finset (Node N)),
      (∀ u : Node N, u.1 ∈ reducedNodes N → u ∈ S) →
      (∀ p ∈ rest, p.1.Prime) →
      noDisconnectionStepAux (primeFactorGraph N) S rest =
        rest.filter (fun p ↦ decide (p.1 ^ 2 ≤ N))
  | [], _, _, _ => by simp [noDisconnectionStepAux]
  | p :: rest, S, hred, hp_all => by
    have hp : p.1.Prime := hp_all p List.mem_cons_self
    have hp_rest : ∀ q ∈ rest, q.1.Prime := fun q hq ↦ hp_all q (List.mem_cons_of_mem p hq)
    by_cases hpsq : p.1 ^ 2 ≤ N
    · have hnot_conn := not_connected_induce_erase_of_prime_sq_le hN hred hp hpsq
      rw [noDisconnectionStepAux,
        (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hnot_conn]
      simp only [List.filter_cons, decide_eq_true hpsq, ↓reduceIte]
      rw [noDisconnectionStepAux_primeFactorGraph hN rest S hred hp_rest]
    · have hp_not_red : p.1 ∉ reducedNodes N := fun hmem ↦
        hpsq ((prime_mem_reducedNodes_iff hp).mp hmem)
      have hconn := connected_induce_erase_of_not_reduced (by omega) hred hp_not_red
      have hred' : ∀ u : Node N, u.1 ∈ reducedNodes N → u ∈ S.erase p := by
        intro u hu
        rw [Finset.mem_erase]
        exact ⟨fun h ↦ hp_not_red (h ▸ hu), hred u hu⟩
      rw [noDisconnectionStepAux,
        (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hconn h]
      simp only [List.filter_cons, decide_eq_false hpsq, Bool.false_eq_true, ↓reduceIte]
      rw [noDisconnectionStepAux_primeFactorGraph hN rest (S.erase p) hred' hp_rest]

/-- **Algorithm 3 (No Disconnection) on $R(N)$**: for every $N \ge 6$, refining Algorithm 1 by
discarding nodes whose removal leaves the remaining network connected yields precisely the prime
numbers $p \le \sqrt{N}$ in strictly increasing order. -/
theorem noDisconnectionAlgo_primeFactorGraph {N : ℕ} (hN : 6 ≤ N) :
    (noDisconnectionAlgo (primeFactorGraph N)).map Subtype.val =
      (Nat.primesLE (Nat.sqrt N)).sort (· ≤ ·) := by
  have hstep :
      noDisconnectionStepAux (primeFactorGraph N) Finset.univ
        (noDisconnectionCandidates (primeFactorGraph N)) =
      (noDisconnectionCandidates (primeFactorGraph N)).filter
        fun p ↦ decide (p.1 ^ 2 ≤ N) :=
    noDisconnectionStepAux_primeFactorGraph hN _ Finset.univ (fun u _ ↦ Finset.mem_univ u)
      (fun p hp ↦ by
        rw [noDisconnectionCandidates_def, List.mem_insertionSort] at hp
        exact mem_disconnectionRelevantNodes_primeFactorGraph_iff.mp hp)
  have hsort_eq :
      ((disconnectionRelevantNodes (primeFactorGraph N)).insertionSort (· ≤ ·)).map Subtype.val =
        (Nat.primesLE (N / 2)).sort (· ≤ ·) := by
    have hperm :
        ((disconnectionRelevantNodes (primeFactorGraph N)).insertionSort (· ≤ ·)).Perm
          (disconnectionRelevantNodes (primeFactorGraph N)) :=
      List.perm_insertionSort _ _
    have hmap_perm :
        (((disconnectionRelevantNodes (primeFactorGraph N)).insertionSort (· ≤ ·)).map
            Subtype.val).Perm
          ((Nat.primesLE (N / 2)).sort (· ≤ ·)) := by
      rw [← disconnectionRelevantNodes_primeFactorGraph]
      exact hperm.map Subtype.val
    have hpw1 :
        (((disconnectionRelevantNodes (primeFactorGraph N)).insertionSort (· ≤ ·)).map
            Subtype.val).Pairwise (· ≤ ·) :=
      (List.pairwise_insertionSort _ _).map _ fun _ _ h ↦ h
    have hpw2 : ((Nat.primesLE (N / 2)).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
      Finset.pairwise_sort _ _
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2) hpw1 hpw2 hmap_perm
  have hfilter_comm :
      (((disconnectionRelevantNodes (primeFactorGraph N)).insertionSort (· ≤ ·)).filter
          fun p : Node N ↦ decide (p.1 ^ 2 ≤ N)).map Subtype.val =
        (((disconnectionRelevantNodes (primeFactorGraph N)).insertionSort (· ≤ ·)).map
            Subtype.val).filter fun q : ℕ ↦ decide (q ^ 2 ≤ N) := by
    induction (disconnectionRelevantNodes (primeFactorGraph N)).insertionSort (· ≤ ·) with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons]
      split_ifs <;> simp [ih]
  have hfilter_sort :
      ((Nat.primesLE (N / 2)).sort (· ≤ ·)).filter (fun q : ℕ ↦ decide (q ^ 2 ≤ N)) =
        ((Nat.primesLE (N / 2)).filter fun q : ℕ ↦ q ^ 2 ≤ N).sort (· ≤ ·) := by
    have hnd1 :
        (((Nat.primesLE (N / 2)).sort (· ≤ ·)).filter fun q : ℕ ↦ decide (q ^ 2 ≤ N)).Nodup :=
      (Finset.sort_nodup _ _).filter _
    have hnd2 :
        (((Nat.primesLE (N / 2)).filter fun q : ℕ ↦ q ^ 2 ≤ N).sort (· ≤ ·)).Nodup :=
      Finset.sort_nodup _ _
    have hperm :
        (((Nat.primesLE (N / 2)).sort (· ≤ ·)).filter fun q : ℕ ↦ decide (q ^ 2 ≤ N)).Perm
          (((Nat.primesLE (N / 2)).filter fun q : ℕ ↦ q ^ 2 ≤ N).sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun q ↦ by
        simp [Finset.mem_sort, Finset.mem_filter]
    have hpw1 :
        (((Nat.primesLE (N / 2)).sort (· ≤ ·)).filter fun q : ℕ ↦ decide (q ^ 2 ≤ N)).Pairwise
          (· ≤ ·) :=
      (Finset.pairwise_sort _ _).filter _
    have hpw2 :
        (((Nat.primesLE (N / 2)).filter fun q : ℕ ↦ q ^ 2 ≤ N).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
      Finset.pairwise_sort _ _
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2) hpw1 hpw2 hperm
  have hmain :
      (noDisconnectionStepAux (primeFactorGraph N) Finset.univ
        (noDisconnectionCandidates (primeFactorGraph N))).map Subtype.val =
      (Nat.primesLE (Nat.sqrt N)).sort (· ≤ ·) := by
    rw [hstep, noDisconnectionCandidates_def, hfilter_comm, hsort_eq, hfilter_sort]
    congr 1
    ext q
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.le_sqrt, sq]
    constructor
    · rintro ⟨⟨_, hqp⟩, hsq⟩
      exact ⟨hsq, hqp⟩
    · rintro ⟨hsq, hqp⟩
      have h2q : 2 * q ≤ N := by
        have := hqp.two_le
        nlinarith
      have hq_div : q ≤ N / 2 := by omega
      exact ⟨⟨hq_div, hqp⟩, hsq⟩
  rw [noDisconnectionAlgo_def]
  convert hmain

/-- A vertex `u : Node N` is retained by Algorithm 3 on $R(N)$ ($N \ge 6$) if and only if `u.1` is
prime and `u.1 ^ 2 ≤ N`. -/
theorem mem_noDisconnectionAlgo_primeFactorGraph_iff {N : ℕ} (hN : 6 ≤ N) {u : Node N} :
    u ∈ noDisconnectionAlgo (primeFactorGraph N) ↔ u.1.Prime ∧ u.1 ^ 2 ≤ N := by
  have hmap : u.1 ∈ (noDisconnectionAlgo (primeFactorGraph N)).map Subtype.val ↔
      u ∈ noDisconnectionAlgo (primeFactorGraph N) := by
    simp only [List.mem_map]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ Subtype.ext hvu ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  rw [← hmap, noDisconnectionAlgo_primeFactorGraph hN, Finset.mem_sort, Nat.mem_primesLE,
    Nat.le_sqrt, sq, and_comm]

/-- Real square-root characterization of Algorithm 3 on $R(N)$ ($N \ge 6$): `u` is retained if
and only if `u.1` is prime and `(u.1 : ℝ) ≤ Real.sqrt (N : ℝ)`. -/
theorem mem_noDisconnectionAlgo_primeFactorGraph_real_iff {N : ℕ} (hN : 6 ≤ N) {u : Node N} :
    u ∈ noDisconnectionAlgo (primeFactorGraph N) ↔
      u.1.Prime ∧ (u.1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
  rw [mem_noDisconnectionAlgo_primeFactorGraph_iff hN]
  refine and_congr_right fun _ ↦ ?_
  rw [Real.le_sqrt (Nat.cast_nonneg u.1) (Nat.cast_nonneg N)]
  exact_mod_cast Iff.rfl

end Algorithm3

end Papers.arxiv_2610_33873

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22350.DeBruijnSubgraph

/-!
# The Sawada–Williams–Wong Result (Subsection 1.3 and Result 1.1)

This module formalizes Subsection 1.3 and Result 1.1
(`\label{result:Sawada-Williams-Wong}`, Corollary 3 of Sawada–Williams–Wong 2016) from
Chris J Mitchell and Peter R Wild, *Weight-constrained universal sequences* (`arXiv:2607.22350v4`):

1. **Sawada–Williams–Wong closure (`IsSawadaWilliamsWongLanguage`)**: the class
   $\mathcal{C}(n, k)$ of sets $S \subseteq \mathbb{Z}_k^n$ closed under left cyclic rotation and
   under replacing any trailing suffix of length $i \ge 0$ with $(k - 1)^i$.
2. **Eulerian property and cut-down de Bruijn sequence (`result_Sawada_Williams_Wong`)**: for
   $k \ge 2$, $n \ge 2$, and any nonempty $S \in \mathcal{C}(n, k)$, the edge-induced subdigraph
   $H$ of $B_k(n - 1)$ determined by $S$ is Eulerian, and there exists a periodic cut-down de
   Bruijn sequence whose $n$-tuples are precisely $S$.
3. **Non-vacuity witness (`witness_Sawada_Williams_Wong`)**: explicit instantiation on $k = 3$,
   $n = 3$, and the language of non-zero ternary $3$-tuples.

## Main declarations

- `IsSawadaWilliamsWongLanguage`
- `result_Sawada_Williams_Wong`
- `witness_Sawada_Williams_Wong`

## Source correspondence

Corresponds to Subsection 1.3 and Result 1.1 of `arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function

/-- A set `S : Set (KTuple k n)` belongs to the Sawada–Williams–Wong class $\mathcal{C}(n, k)$ if
it is closed under cyclic rotation and under replacing the last `i` coordinates of any member by
`k - 1` for every `i : ℕ`. -/
@[expose]
def IsSawadaWilliamsWongLanguage (k n : ℕ) (S : Set (KTuple k n)) : Prop :=
  (∀ a ∈ S, cyclicShift a ∈ S) ∧
    ∀ a ∈ S, ∀ i : ℕ,
      (tupleOfFn fun j : Fin n ↦
        if j.1 + i < n then coord a j else ((k - 1 : ℕ) : ZMod k)) ∈ S

private lemma cyclicShift_mem_iff {k n : ℕ} (hn : 1 ≤ n) {S : Set (KTuple k n)}
    (hcyc : ∀ a ∈ S, cyclicShift a ∈ S) (a : KTuple k n) :
    cyclicShift a ∈ S ↔ a ∈ S := by
  refine ⟨fun h ↦ ?_, hcyc a⟩
  have hiter : ∀ m : ℕ, ∀ x ∈ S, cyclicShift^[m] x ∈ S := by
    intro m
    induction m with
    | zero => intro x hx; exact hx
    | succ m ih => intro x hx; rw [Function.iterate_succ_apply']; exact hcyc _ (ih x hx)
  have hback := hiter (n - 1) (cyclicShift a) h
  have hsum : (n - 1).succ = n := by omega
  rwa [← Function.iterate_succ_apply, hsum, iterate_cyclicShift_self hn] at hback

private lemma isBalanced_edgeInduced_of_cyclicShift {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (S : Set (KTuple k n)) (hcyc : ∀ a ∈ S, cyclicShift a ∈ S)
    (H : (deBruijnDigraph (ZMod k) (n - 1)).Subgraph)
    (hH : H = edgeInducedSubgraph (deBruijnDigraph (ZMod k) (n - 1))
      fun u v ↦ edgeTuple hn u v ∈ S)
    [Fintype H.verts] :
    H.coe.IsBalanced := by
  classical
  subst hH
  intro v
  let H' := edgeInducedSubgraph (deBruijnDigraph (ZMod k) (n - 1))
    fun u v ↦ edgeTuple hn u v ∈ S
  let inSet : Finset (ZMod k) :=
    Finset.univ.filter fun x : ZMod k ↦ edgeTuple hn (prependVertex x v.1) v.1 ∈ S
  let outSet : Finset (ZMod k) :=
    Finset.univ.filter fun x : ZMod k ↦ edgeTuple hn v.1 (appendVertex v.1 x) ∈ S
  have hsets : inSet = outSet := by
    ext x
    simp only [inSet, outSet, Finset.mem_filter, Finset.mem_univ, true_and,
      edgeTuple_appendVertex_eq_cyclicShift hn x v.1, cyclicShift_mem_iff (by omega) hcyc]
  rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  trans inSet.card
  · refine Finset.card_bij (fun u _ ↦ coord u.1 ⟨0, by omega⟩) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj,
        edgeInducedSubgraph_adj] at hu
      have heq := eq_prependVertex_of_deBruijnAdj hn hu.1
      simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← heq]
      exact hu.2
    · intro u₁ hu₁ u₂ hu₂ hcoord
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj,
        edgeInducedSubgraph_adj] at hu₁ hu₂
      ext1
      rw [eq_prependVertex_of_deBruijnAdj hn hu₁.1,
        eq_prependVertex_of_deBruijnAdj hn hu₂.1, hcoord]
    · intro x hx
      simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hadj : H'.Adj (prependVertex x v.1) v.1 := ⟨deBruijnAdj_prependVertex hn x v.1, hx⟩
      refine ⟨⟨prependVertex x v.1, H'.head_vert hadj⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj]
        exact hadj
      · rw [← coord_edgeTuple_castSucc hn (prependVertex x v.1) v.1 ⟨0, by omega⟩,
          coord_edgeTuple_prependVertex_zero]
  · rw [hsets]
    symm
    refine Finset.card_bij (fun u _ ↦ coord u.1 ⟨n - 2, by omega⟩) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj,
        edgeInducedSubgraph_adj] at hu
      have heq := eq_appendVertex_of_deBruijnAdj hn hu.1
      simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← heq]
      exact hu.2
    · intro u₁ hu₁ u₂ hu₂ hcoord
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj,
        edgeInducedSubgraph_adj] at hu₁ hu₂
      ext1
      rw [eq_appendVertex_of_deBruijnAdj hn hu₁.1,
        eq_appendVertex_of_deBruijnAdj hn hu₂.1, hcoord]
    · intro x hx
      simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hadj : H'.Adj v.1 (appendVertex v.1 x) := ⟨deBruijnAdj_appendVertex hn v.1 x, hx⟩
      refine ⟨⟨appendVertex v.1 x, H'.tail_vert hadj⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj]
        exact hadj
      · rw [← coord_edgeTuple_last hn v.1 (appendVertex v.1 x),
          coord_edgeTuple_appendVertex_last]

private def stepMax {k n : ℕ} (a : KTuple k n) : KTuple k n :=
  tupleOfFn fun i : Fin n ↦
    if hi : i.1 + 1 < n then coord a ⟨i.1 + 1, hi⟩ else ((k - 1 : ℕ) : ZMod k)

private lemma stepMax_eq_suffix_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    stepMax a =
      tupleOfFn fun j : Fin n ↦
        if j.1 + 1 < n then coord (cyclicShift a) j else ((k - 1 : ℕ) : ZMod k) := by
  ext j
  simp only [stepMax, coord_tupleOfFn]
  split_ifs with hj
  · rw [coord_cyclicShift hn]
    congr 1
    ext
    dsimp
    exact (Nat.mod_eq_of_lt hj).symm
  · rfl

private lemma stepMax_mem {k n : ℕ} (hn : 1 ≤ n) {S : Set (KTuple k n)}
    (hS : IsSawadaWilliamsWongLanguage k n S) {a : KTuple k n} (ha : a ∈ S) :
    stepMax a ∈ S := by
  rw [stepMax_eq_suffix_cyclicShift hn]
  exact hS.2 (cyclicShift a) (hS.1 a ha) 1

private lemma iterate_stepMax_mem {k n : ℕ} (hn : 1 ≤ n) {S : Set (KTuple k n)}
    (hS : IsSawadaWilliamsWongLanguage k n S) {a : KTuple k n} (ha : a ∈ S) (m : ℕ) :
    stepMax^[m] a ∈ S := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact stepMax_mem hn hS ih

private lemma tupleSrc_stepMax {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) :
    tupleSrc hn (stepMax a) = tupleDst hn a := by
  ext i
  have hi : i.1 + 1 < n := by have := i.2; omega
  rw [coord_tupleSrc, coord_tupleDst]
  simp [stepMax, hi]

private lemma coord_iterate_stepMax {k n : ℕ} (m : ℕ) (a : KTuple k n) (j : Fin n) :
    coord (stepMax^[m] a) j =
      if h : j.1 + m < n then coord a ⟨j.1 + m, h⟩ else ((k - 1 : ℕ) : ZMod k) := by
  induction m generalizing j with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases h1 : j.1 + 1 < n
    · have hstep : coord (stepMax (stepMax^[m] a)) j = coord (stepMax^[m] a) ⟨j.1 + 1, h1⟩ := by
        simp [stepMax, h1]
      rw [hstep, ih ⟨j.1 + 1, h1⟩]
      by_cases h2 : j.1 + (m + 1) < n
      · have h1m : j.1 + 1 + m < n := by omega
        simp only [h1m, h2, ↓reduceDIte]
        congr 1
        ext
        dsimp
        omega
      · have h1m : ¬(j.1 + 1 + m < n) := by omega
        simp [h1m, h2]
    · have hstep : coord (stepMax (stepMax^[m] a)) j = ((k - 1 : ℕ) : ZMod k) := by
        simp [stepMax, h1]
      have h2 : ¬(j.1 + (m + 1) < n) := by omega
      rw [hstep]
      simp [h2]

private lemma iterate_stepMax_n_eq {k n : ℕ} (a : KTuple k n) :
    stepMax^[n] a = tupleOfFn fun _ : Fin n ↦ ((k - 1 : ℕ) : ZMod k) := by
  ext j
  rw [coord_iterate_stepMax, coord_tupleOfFn]
  have hge : ¬(j.1 + n < n) := by omega
  simp [hge]

/-- Result 1.1 (`\label{result:Sawada-Williams-Wong}`, Corollary 3 of Sawada–Williams–Wong 2016):
for $k \ge 2$, $n \ge 2$, and any nonempty Sawada–Williams–Wong language $S \in \mathcal{C}(n, k)$,
the edge-induced subdigraph $H$ of $B_k(n - 1)$ whose arcs correspond to the $n$-tuples in $S$ is
Eulerian, and hence there exists a periodic cut-down de Bruijn sequence containing precisely the
$n$-tuples in $S$. -/
theorem result_Sawada_Williams_Wong {k n : ℕ} [NeZero k] (_hk : 2 ≤ k) (hn : 2 ≤ n)
    (S : Set (KTuple k n)) (hS : IsSawadaWilliamsWongLanguage k n S) (hne : S.Nonempty) :
    let H := edgeInducedSubgraph (deBruijnDigraph (ZMod k) (n - 1)) fun u v ↦ edgeTuple hn u v ∈ S
    IsEulerianSubgraph H ∧ ∃ (m : ℕ) (seq : ℕ → ZMod k),
      1 ≤ m ∧ IsCutDownDeBruijnSeq k n m seq ∧
      ∀ a : KTuple k n, (∃ i < m, windowTuple n seq i = a) ↔ a ∈ S := by
  classical
  intro H
  have hadj_iff (a : KTuple k n) : H.Adj (tupleSrc hn a) (tupleDst hn a) ↔ a ∈ S := by
    rw [edgeInducedSubgraph_adj, edgeTuple_tupleSrc_tupleDst]
    exact and_iff_right (deBruijnAdj_tupleSrc_tupleDst hn a)
  obtain ⟨a₀, ha₀⟩ := hne
  let aMax : KTuple k n := tupleOfFn fun _ : Fin n ↦ ((k - 1 : ℕ) : ZMod k)
  let vMax : KTuple k (n - 1) := tupleOfFn fun _ : Fin (n - 1) ↦ ((k - 1 : ℕ) : ZMod k)
  have haMax_mem : aMax ∈ S := by
    have h := iterate_stepMax_mem (by omega) hS ha₀ n
    rwa [iterate_stepMax_n_eq] at h
  have haMax_adj : H.Adj (tupleSrc hn aMax) (tupleDst hn aMax) := (hadj_iff aMax).mpr haMax_mem
  have hvMax_src : tupleSrc hn aMax = vMax := by
    ext i; simp [aMax, vMax]
  have hvMax_mem : vMax ∈ H.verts := hvMax_src ▸ H.head_vert haMax_adj
  have hne_verts : Nonempty H.verts := ⟨⟨vMax, hvMax_mem⟩⟩
  have hbal : H.coe.IsBalanced := isBalanced_edgeInduced_of_cyclicShift hn S hS.1 H rfl
  have hreach_max : ∀ u ∈ H.verts, Relation.ReflTransGen H.Adj u vMax := by
    have hfrom_src : ∀ b ∈ S, Relation.ReflTransGen H.Adj (tupleSrc hn b) vMax := by
      intro b hb
      have hiter : ∀ m : ℕ, Relation.ReflTransGen H.Adj (tupleSrc hn b)
          (tupleSrc hn (stepMax^[m] b)) := by
        intro m
        induction m with
        | zero => exact .refl
        | succ m ih =>
          have hstep : H.Adj (tupleSrc hn (stepMax^[m] b)) (tupleDst hn (stepMax^[m] b)) :=
            (hadj_iff _).mpr (iterate_stepMax_mem (by omega) hS hb m)
          rw [Function.iterate_succ_apply', tupleSrc_stepMax hn]
          exact ih.tail hstep
      have hn_reach := hiter n
      rw [iterate_stepMax_n_eq] at hn_reach
      change Relation.ReflTransGen H.Adj (tupleSrc hn b) (tupleSrc hn aMax) at hn_reach
      rwa [hvMax_src] at hn_reach
    intro u hu
    rw [edgeInducedSubgraph_mem_verts] at hu
    obtain ⟨w, huw | hwu⟩ := hu
    · have ha : edgeTuple hn u w ∈ S := ((edgeInducedSubgraph_adj _ _ _ _).mp huw).2
      have hb := hfrom_src (edgeTuple hn u w) ha
      rwa [tupleSrc_edgeTuple] at hb
    · have ha : edgeTuple hn w u ∈ S := ((edgeInducedSubgraph_adj _ _ _ _).mp hwu).2
      have hdst : tupleDst hn (edgeTuple hn w u) = u := tupleDst_edgeTuple hn (H.adj_sub hwu)
      have hb := hfrom_src (stepMax (edgeTuple hn w u)) (stepMax_mem (by omega) hS ha)
      rwa [tupleSrc_stepMax hn, hdst] at hb
  have hlift : ∀ {x y : KTuple k (n - 1)} (hx : x ∈ H.verts) (hy : y ∈ H.verts),
      Relation.ReflTransGen H.Adj x y → Relation.ReflTransGen H.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hxy
    induction hxy with
    | refl => exact .refl
    | @tail u z _ huz ih => exact (ih (H.head_vert huz)).tail huz
  have hsc : H.coe.IsStronglyConnected := by
    intro u v
    have hu : Relation.ReflTransGen H.coe.Adj u ⟨vMax, hvMax_mem⟩ :=
      hlift u.2 hvMax_mem (hreach_max u.1 u.2)
    have hv : Relation.ReflTransGen H.coe.Adj ⟨vMax, hvMax_mem⟩ v :=
      (hbal.reflTransGen_comm).mpr (hlift v.2 hvMax_mem (hreach_max v.1 v.2))
    exact hu.trans hv
  have heul : IsEulerianSubgraph H := (isEulerianSubgraph_iff H).mpr ⟨hne_verts, hbal, hsc⟩
  obtain ⟨m, seq, hm, hseq, hmem⟩ :=
    exists_cutDownDeBruijnSeq_of_isEulerian hn H rfl heul ⟨a₀, (hadj_iff a₀).mpr ha₀⟩
  refine ⟨heul, m, seq, hm, hseq, fun a ↦ ?_⟩
  rw [hmem a, hadj_iff a]

/-- Joint non-vacuity witness for `result_Sawada_Williams_Wong` on `k = 3`, `n = 3`, and the
language `S` of ternary $3$-tuples containing at least one non-zero symbol. -/
theorem witness_Sawada_Williams_Wong :
    let k : ℕ := 3
    let n : ℕ := 3
    let S : Set (KTuple k n) := { a : KTuple k n | ∃ j : Fin n, coord a j ≠ 0 }
    NeZero k ∧ 2 ≤ k ∧ 2 ≤ n ∧ IsSawadaWilliamsWongLanguage k n S ∧ S.Nonempty ∧
      (let H := edgeInducedSubgraph (deBruijnDigraph (ZMod k) (n - 1))
        fun u v ↦ edgeTuple (by decide : 2 ≤ n) u v ∈ S
      IsEulerianSubgraph H ∧ ∃ (m : ℕ) (seq : ℕ → ZMod k),
        1 ≤ m ∧ IsCutDownDeBruijnSeq k n m seq ∧
        ∀ a : KTuple k n, (∃ i < m, windowTuple n seq i = a) ↔ a ∈ S) := by
  intro k n S
  have hS : IsSawadaWilliamsWongLanguage k n S := by
    refine ⟨?_, ?_⟩
    · intro a ⟨j, hj⟩
      refine ⟨⟨(j.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
      rw [coord_cyclicShift (by decide)]
      have hidx : (⟨((j.1 + 2) % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j := by
        ext; dsimp; have := j.2; omega
      rwa [hidx]
    · intro a ⟨j, hj⟩ i
      by_cases hi : i = 0
      · subst hi
        refine ⟨j, ?_⟩
        rw [coord_tupleOfFn]
        split_ifs with hlt
        · exact hj
        · exfalso; exact hlt j.2
      · refine ⟨⟨2, by decide⟩, ?_⟩
        rw [coord_tupleOfFn]
        split_ifs with hlt
        · exfalso; dsimp at hlt; omega
        · decide
  have hne : S.Nonempty := by
    refine ⟨tupleOfFn fun _ : Fin 3 ↦ (1 : ZMod 3), ⟨0, by decide⟩, ?_⟩
    rw [coord_tupleOfFn]
    decide
  exact ⟨inferInstance, by decide, by decide, hS, hne,
    result_Sawada_Williams_Wong (by decide) (by decide) S hS hne⟩

end Papers.arxiv_2607_22350

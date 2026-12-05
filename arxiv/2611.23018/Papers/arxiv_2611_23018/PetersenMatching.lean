module

/- Source paper attribution (adapted work): Jorik Jooken, "An infinite family of bipartite
hypotraceable graphs", arXiv:2611.23018 (v1), https://arxiv.org/abs/2611.23018, Copyright (c) 2026
Jorik Jooken. Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; no
endorsement by the original author is implied (not reviewed or endorsed by the author). -/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The Petersen Graph Matching Decomposition and Odd Cycles

This module develops the matching-cycle decomposition of the Petersen graph
`SimpleGraph.petersenGraph` on `Fin 5 × Bool` (outer vertices `(i, false)` for $p, q, r, s, t$ and
inner vertices `(i, true)` for $p', q', r', s', t'$), its cyclic shift automorphisms, the odd-cycle
observation on any three matching edges, and the two explicit Hamiltonian paths $Q_{\mathrm{in}}$
and $Q_{\mathrm{out}}$ used in the construction of bipartite hypotraceable graphs.

Specifically, deleting the perfect matching $M = \{s((i, \mathrm{false}), (i, \mathrm{true})) \mid
i \in \mathrm{Fin}\,5\}$ from `petersenGraph` leaves two disjoint $5$-cycles, oriented as
$(i, \mathrm{false}) \to (i + 1, \mathrm{false})$ and
$(i, \mathrm{true}) \to (i + 3, \mathrm{true})$ (`petersenOut`, with inverse `petersenIn`). Any
three matching edges induce a subgraph containing a $5$-cycle and hence a non-bipartite subgraph.
`petersenQIn` and `petersenQOut` are explicit Hamiltonian paths in `petersenGraph` alternating
matching edges with edges of $P - M$, meeting the matching edge $0$ via incoming edges
(`petersenIn`) and outgoing edges (`petersenOut`) respectively.

## Main declarations

* `Papers.arxiv_2611_23018.petersenMatchingEdge`, `Papers.arxiv_2611_23018.petersenOut`,
  `Papers.arxiv_2611_23018.petersenIn`:
  the spoke matching edges of `SimpleGraph.petersenGraph` and the successor/predecessor maps of
  the oriented $2$-factor $\vec C$ on $P - M$.
* `Papers.arxiv_2611_23018.petersenOut_in`, `Papers.arxiv_2611_23018.petersenIn_out`,
  `Papers.arxiv_2611_23018.petersenOut_ne_flip`, `Papers.arxiv_2611_23018.petersenIn_ne_flip`,
  `Papers.arxiv_2611_23018.petersenOut_ne_in`, `Papers.arxiv_2611_23018.petersenGraph_adj_iff`:
  inverse identities, distinctness of the three neighbors of each vertex, and exact adjacency
  characterization in `SimpleGraph.petersenGraph`.
* `Papers.arxiv_2611_23018.petersenShift`: cyclic shift graph automorphisms
  `petersenGraph ≃g petersenGraph` preserving `petersenOut`, `petersenIn`, and shifting
  `petersenMatchingEdge`.
* `Papers.arxiv_2611_23018.petersen_three_matching_five_cycle`,
  `Papers.arxiv_2611_23018.petersen_three_matching_not_isBipartite`: any three matching edges
  induce a $5$-cycle and hence a non-bipartite subgraph.
* `Papers.arxiv_2611_23018.petersenQIn`, `Papers.arxiv_2611_23018.petersenQIn_isPath`,
  `Papers.arxiv_2611_23018.mem_support_petersenQIn`,
  `Papers.arxiv_2611_23018.petersenQIn_isHamiltonian`, `Papers.arxiv_2611_23018.petersenQIn_edges`,
  `Papers.arxiv_2611_23018.petersenQIn_edges_pm`:
  the explicit Hamiltonian path $Q_{\mathrm{in}}$ from `(3, false)` to `(4, true)` and its edge
  alternation.
* `Papers.arxiv_2611_23018.petersenQOut`, `Papers.arxiv_2611_23018.petersenQOut_isPath`,
  `Papers.arxiv_2611_23018.mem_support_petersenQOut`,
  `Papers.arxiv_2611_23018.petersenQOut_isHamiltonian`,
  `Papers.arxiv_2611_23018.petersenQOut_edges`, `Papers.arxiv_2611_23018.petersenQOut_edges_pm`:
  the explicit Hamiltonian path $Q_{\mathrm{out}}$ from `(2, false)` to `(1, true)` and its edge
  alternation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2611.23018v1`):

* `\label{subsec:Petersen}`, `\label{fig:Petersen}` —
  `Papers.arxiv_2611_23018.petersenMatchingEdge`, `Papers.arxiv_2611_23018.petersenOut`,
  `Papers.arxiv_2611_23018.petersenIn`, `Papers.arxiv_2611_23018.petersenOut_in`,
  `Papers.arxiv_2611_23018.petersenIn_out`, `Papers.arxiv_2611_23018.petersenOut_ne_flip`,
  `Papers.arxiv_2611_23018.petersenIn_ne_flip`, `Papers.arxiv_2611_23018.petersenOut_ne_in`,
  `Papers.arxiv_2611_23018.petersenGraph_adj_iff`, `Papers.arxiv_2611_23018.petersenShift`.
* `\label{obs:Petersen-matching}` —
  `Papers.arxiv_2611_23018.petersen_three_matching_five_cycle`,
  `Papers.arxiv_2611_23018.petersen_three_matching_not_isBipartite`.
* `\label{thm:main}` (explicit Hamiltonian paths $Q_{\mathrm{in}}$ and $Q_{\mathrm{out}}$) —
  `Papers.arxiv_2611_23018.petersenQIn`, `Papers.arxiv_2611_23018.petersenQIn_isPath`,
  `Papers.arxiv_2611_23018.mem_support_petersenQIn`,
  `Papers.arxiv_2611_23018.petersenQIn_isHamiltonian`, `Papers.arxiv_2611_23018.petersenQIn_edges`,
  `Papers.arxiv_2611_23018.petersenQIn_edges_pm`, `Papers.arxiv_2611_23018.petersenQOut`,
  `Papers.arxiv_2611_23018.petersenQOut_isPath`,
  `Papers.arxiv_2611_23018.mem_support_petersenQOut`,
  `Papers.arxiv_2611_23018.petersenQOut_isHamiltonian`,
  `Papers.arxiv_2611_23018.petersenQOut_edges`, `Papers.arxiv_2611_23018.petersenQOut_edges_pm`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23018

open SimpleGraph

section MatchingDecomposition

/-- The `i`-th spoke edge of the canonical perfect matching `M` of `SimpleGraph.petersenGraph`,
joining `(i, false)` to `(i, true)`. -/
def petersenMatchingEdge (i : Fin 5) : Sym2 (Fin 5 × Bool) :=
  s((i, false), (i, true))

/-- Definitional equation for `SimpleGraph.petersenMatchingEdge`. -/
lemma petersenMatchingEdge_def (i : Fin 5) :
    petersenMatchingEdge i = s((i, false), (i, true)) := rfl

/-- Each spoke `petersenMatchingEdge i` is an edge of `SimpleGraph.petersenGraph`. -/
lemma petersenMatchingEdge_mem_edgeSet (i : Fin 5) :
    petersenMatchingEdge i ∈ petersenGraph.edgeSet := by
  fin_cases i <;> decide

/-- The outgoing neighbor map on `Fin 5 × Bool` along the oriented $2$-factor $\vec C$ of
`petersenGraph` obtained by deleting the spoke matching `M`: outer vertices advance by `+ 1` and
inner vertices advance by `+ 3`. -/
def petersenOut (u : Fin 5 × Bool) : Fin 5 × Bool :=
  if u.2 then (u.1 + 3, true) else (u.1 + 1, false)

/-- Definitional equation for `SimpleGraph.petersenOut`. -/
lemma petersenOut_def (u : Fin 5 × Bool) :
    petersenOut u = if u.2 then (u.1 + 3, true) else (u.1 + 1, false) := rfl

@[simp]
lemma petersenOut_false (i : Fin 5) : petersenOut (i, false) = (i + 1, false) := rfl

@[simp]
lemma petersenOut_true (i : Fin 5) : petersenOut (i, true) = (i + 3, true) := rfl

/-- The incoming neighbor map on `Fin 5 × Bool` along the oriented $2$-factor $\vec C$ of
`petersenGraph` obtained by deleting the spoke matching `M`: outer vertices step by `+ 4` and
inner vertices step by `+ 2`. -/
def petersenIn (u : Fin 5 × Bool) : Fin 5 × Bool :=
  if u.2 then (u.1 + 2, true) else (u.1 + 4, false)

/-- Definitional equation for `SimpleGraph.petersenIn`. -/
lemma petersenIn_def (u : Fin 5 × Bool) :
    petersenIn u = if u.2 then (u.1 + 2, true) else (u.1 + 4, false) := rfl

@[simp]
lemma petersenIn_false (i : Fin 5) : petersenIn (i, false) = (i + 4, false) := rfl

@[simp]
lemma petersenIn_true (i : Fin 5) : petersenIn (i, true) = (i + 2, true) := rfl

/-- `petersenIn` is left inverse to `petersenOut`. -/
@[simp]
theorem petersenOut_in (u : Fin 5 × Bool) : petersenIn (petersenOut u) = u := by
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- `petersenOut` is left inverse to `petersenIn`. -/
@[simp]
theorem petersenIn_out (u : Fin 5 × Bool) : petersenOut (petersenIn u) = u := by
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- `petersenOut u` is distinct from the matching neighbor `(u.1, !u.2)`. -/
theorem petersenOut_ne_flip (u : Fin 5 × Bool) : petersenOut u ≠ (u.1, !u.2) := by
  rcases u with ⟨i, b⟩
  cases b <;> simp [petersenOut]

/-- `petersenIn u` is distinct from the matching neighbor `(u.1, !u.2)`. -/
theorem petersenIn_ne_flip (u : Fin 5 × Bool) : petersenIn u ≠ (u.1, !u.2) := by
  rcases u with ⟨i, b⟩
  cases b <;> simp [petersenIn]

/-- `petersenOut u` and `petersenIn u` are distinct vertices. -/
theorem petersenOut_ne_in (u : Fin 5 × Bool) : petersenOut u ≠ petersenIn u := by
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- Every vertex `u` is adjacent in `SimpleGraph.petersenGraph` to `petersenOut u`. -/
lemma petersenOut_adj (u : Fin 5 × Bool) : petersenGraph.Adj u (petersenOut u) := by
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- Every vertex `u` is adjacent in `SimpleGraph.petersenGraph` to `petersenIn u`. -/
lemma petersenIn_adj (u : Fin 5 × Bool) : petersenGraph.Adj u (petersenIn u) := by
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- Exact three-neighbor characterization of adjacency in `SimpleGraph.petersenGraph`: `v` is
adjacent to `u` iff `v` is the matching mate `(u.1, !u.2)`, `petersenOut u`, or
`petersenIn u`. -/
theorem petersenGraph_adj_iff (u v : Fin 5 × Bool) :
    petersenGraph.Adj u v ↔ v = (u.1, !u.2) ∨ v = petersenOut u ∨ v = petersenIn u := by
  rcases u with ⟨i, b₁⟩
  rcases v with ⟨j, b₂⟩
  fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;> decide

end MatchingDecomposition

section ShiftAutomorphism

/-- The cyclic shift automorphism `u ↦ (u.1 + k, u.2)` of `SimpleGraph.petersenGraph`. -/
def petersenShift (k : Fin 5) : petersenGraph ≃g petersenGraph where
  toFun u := (u.1 + k, u.2)
  invFun u := (u.1 - k, u.2)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_rel_iff' {u v} := by
    rcases u with ⟨i, b₁⟩
    rcases v with ⟨j, b₂⟩
    cases b₁ <;> cases b₂ <;> simp only [petersenGraph_adj, Equiv.coe_fn_mk]
    · simp only [add_right_comm _ k, add_left_inj]
    · simp
    · simp
    · simp only [add_right_comm _ k, add_left_inj]

@[simp]
lemma petersenShift_apply (k : Fin 5) (u : Fin 5 × Bool) :
    petersenShift k u = (u.1 + k, u.2) := rfl

@[simp]
lemma petersenShift_symm_apply (k : Fin 5) (u : Fin 5 × Bool) :
    (petersenShift k).symm u = (u.1 - k, u.2) := rfl

/-- `petersenShift k` commutes with `petersenOut`. -/
theorem petersenShift_petersenOut (k : Fin 5) (u : Fin 5 × Bool) :
    petersenShift k (petersenOut u) = petersenOut (petersenShift k u) := by
  rcases u with ⟨i, b⟩
  cases b <;> simp [petersenOut, add_assoc, add_comm]

/-- `petersenShift k` commutes with `petersenIn`. -/
theorem petersenShift_petersenIn (k : Fin 5) (u : Fin 5 × Bool) :
    petersenShift k (petersenIn u) = petersenIn (petersenShift k u) := by
  rcases u with ⟨i, b⟩
  cases b <;> simp [petersenIn, add_assoc, add_comm]

/-- `petersenShift k` maps `petersenMatchingEdge i` to `petersenMatchingEdge (i + k)`. -/
theorem petersenShift_petersenMatchingEdge (k i : Fin 5) :
    Sym2.map (petersenShift k) (petersenMatchingEdge i) = petersenMatchingEdge (i + k) := rfl

end ShiftAutomorphism

section ThreeMatchingFiveCycle

private def petersenCycle012 : petersenGraph.Walk (0, false) (0, false) :=
  Walk.cons (v := (1, false)) (by decide) <|
  Walk.cons (v := (2, false)) (by decide) <|
  Walk.cons (v := (2, true)) (by decide) <|
  Walk.cons (v := (0, true)) (by decide) <|
  Walk.cons (v := (0, false)) (by decide) Walk.nil

private lemma petersenCycle012_support :
    petersenCycle012.support =
      [(0, false), (1, false), (2, false), (2, true), (0, true), (0, false)] := rfl

private lemma petersenCycle012_edges :
    petersenCycle012.edges =
      [ s((0, false), (1, false))
      , s((1, false), (2, false))
      , s((2, false), (2, true))
      , s((2, true), (0, true))
      , s((0, true), (0, false)) ] := rfl

private lemma petersenCycle012_isCycle : petersenCycle012.IsCycle := by
  dsimp only [petersenCycle012]
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  refine ⟨by decide, by decide⟩

private lemma petersenCycle012_length : petersenCycle012.length = 5 := rfl

private lemma petersenCycle012_mem_fst {x : Fin 5 × Bool} (hx : x ∈ petersenCycle012.support) :
    x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
  rw [petersenCycle012_support] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inl rfl
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (Or.inr rfl)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr rfl)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl rfl
          · rw [List.mem_singleton] at hx
            subst hx
            exact Or.inl rfl

private def petersenCycle013 : petersenGraph.Walk (0, false) (0, false) :=
  Walk.cons (v := (1, false)) (by decide) <|
  Walk.cons (v := (1, true)) (by decide) <|
  Walk.cons (v := (3, true)) (by decide) <|
  Walk.cons (v := (0, true)) (by decide) <|
  Walk.cons (v := (0, false)) (by decide) Walk.nil

private lemma petersenCycle013_support :
    petersenCycle013.support =
      [(0, false), (1, false), (1, true), (3, true), (0, true), (0, false)] := rfl

private lemma petersenCycle013_isCycle : petersenCycle013.IsCycle := by
  dsimp only [petersenCycle013]
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  refine ⟨by decide, by decide⟩

private lemma petersenCycle013_length : petersenCycle013.length = 5 := rfl

private lemma petersenCycle013_mem_fst {x : Fin 5 × Bool} (hx : x ∈ petersenCycle013.support) :
    x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 3 := by
  rw [petersenCycle013_support] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inl rfl
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr rfl)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl rfl
          · rw [List.mem_singleton] at hx
            subst hx
            exact Or.inl rfl

private lemma exists_shift_pattern_of_three_le_card (I : Finset (Fin 5)) (hI : 3 ≤ I.card) :
    ∃ k : Fin 5, (k ∈ I ∧ k + 1 ∈ I ∧ k + 2 ∈ I) ∨ (k ∈ I ∧ k + 1 ∈ I ∧ k + 3 ∈ I) := by
  revert I hI
  decide

private lemma exists_five_cycle_in_induce_of_map {I : Finset (Fin 5)} {v : Fin 5 × Bool}
    (w : petersenGraph.Walk v v) (hw_cyc : w.IsCycle) (hw_len : w.length = 5)
    (hw_mem : ∀ x ∈ w.support, x.1 ∈ I) :
    ∃ (v' : {x : Fin 5 × Bool | x.1 ∈ I})
      (w' : (petersenGraph.induce {x : Fin 5 × Bool | x.1 ∈ I}).Walk v' v'),
      w'.IsCycle ∧ w'.length = 5 := by
  let S : Set (Fin 5 × Bool) := {x : Fin 5 × Bool | x.1 ∈ I}
  let w' := w.induce S hw_mem
  refine ⟨⟨v, hw_mem v w.start_mem_support⟩, w', ?_, ?_⟩
  · exact Walk.IsCycle.of_map (f := (Embedding.induce S).toHom) (by simpa [w'] using hw_cyc)
  · have hlen := Walk.length_map (Embedding.induce S).toHom (p := w')
    rw [Walk.map_induce] at hlen
    exact hlen.symm.trans hw_len

/-- **Observation on three matching edges**: the subgraph of `SimpleGraph.petersenGraph` induced by
the six endpoints of any three distinct spoke edges of `M` contains a cycle of length `5`. -/
theorem petersen_three_matching_five_cycle {I : Finset (Fin 5)} (hI : 3 ≤ I.card) :
    ∃ (v : {x : Fin 5 × Bool | x.1 ∈ I})
      (w : (petersenGraph.induce {x : Fin 5 × Bool | x.1 ∈ I}).Walk v v),
      w.IsCycle ∧ w.length = 5 := by
  obtain ⟨k, h12 | h13⟩ := exists_shift_pattern_of_three_le_card I hI
  · let w := petersenCycle012.map (petersenShift k).toHom
    have hw_cyc : w.IsCycle := petersenCycle012_isCycle.map (petersenShift k).injective
    have hw_len : w.length = 5 := by rw [Walk.length_map, petersenCycle012_length]
    have hw_mem : ∀ x ∈ w.support, x.1 ∈ I := by
      intro x hx
      rw [Walk.support_map, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rcases petersenCycle012_mem_fst hy with h0 | h1 | h2
      · simpa [h0] using h12.1
      · simpa [h1, add_comm] using h12.2.1
      · simpa [h2, add_comm] using h12.2.2
    exact exists_five_cycle_in_induce_of_map w hw_cyc hw_len hw_mem
  · let w := petersenCycle013.map (petersenShift k).toHom
    have hw_cyc : w.IsCycle := petersenCycle013_isCycle.map (petersenShift k).injective
    have hw_len : w.length = 5 := by rw [Walk.length_map, petersenCycle013_length]
    have hw_mem : ∀ x ∈ w.support, x.1 ∈ I := by
      intro x hx
      rw [Walk.support_map, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rcases petersenCycle013_mem_fst hy with h0 | h1 | h3
      · simpa [h0] using h13.1
      · simpa [h1, add_comm] using h13.2.1
      · simpa [h3, add_comm] using h13.2.2
    exact exists_five_cycle_in_induce_of_map w hw_cyc hw_len hw_mem

/-- Because any three matching edges induce a $5$-cycle, the induced subgraph on `{x | x.1 ∈ I}`
for `3 ≤ I.card` is not bipartite. -/
theorem petersen_three_matching_not_isBipartite {I : Finset (Fin 5)} (hI : 3 ≤ I.card) :
    ¬ (petersenGraph.induce {x : Fin 5 × Bool | x.1 ∈ I}).IsBipartite := by
  intro hb
  obtain ⟨_, w, _, hlen⟩ := petersen_three_matching_five_cycle hI
  have h2 := hb.chromaticNumber_le
  have h3 := w.three_le_chromaticNumber_of_odd_loop (by rw [hlen]; decide)
  exact absurd (h3.trans h2) (by decide)

end ThreeMatchingFiveCycle

section ExplicitHamiltonianPaths

/-- The explicit Hamiltonian path $Q_{\mathrm{in}} = (s, s', q', q, r, r', p', p, t, t')$ in
`SimpleGraph.petersenGraph`, from `(3, false)` to `(4, true)`. -/
def petersenQIn : petersenGraph.Walk (3, false) (4, true) :=
  Walk.cons (v := (3, true)) (by decide) <|
  Walk.cons (v := (1, true)) (by decide) <|
  Walk.cons (v := (1, false)) (by decide) <|
  Walk.cons (v := (2, false)) (by decide) <|
  Walk.cons (v := (2, true)) (by decide) <|
  Walk.cons (v := (0, true)) (by decide) <|
  Walk.cons (v := (0, false)) (by decide) <|
  Walk.cons (v := (4, false)) (by decide) <|
  Walk.cons (v := (4, true)) (by decide) Walk.nil

/-- The vertex support list of `petersenQIn`. -/
theorem petersenQIn_support :
    petersenQIn.support =
      [ (3, false), (3, true), (1, true), (1, false), (2, false)
      , (2, true), (0, true), (0, false), (4, false), (4, true) ] := rfl

/-- `petersenQIn` is a simple path. -/
theorem petersenQIn_isPath : petersenQIn.IsPath := by
  rw [Walk.isPath_def, petersenQIn_support]
  decide

/-- Every vertex of `SimpleGraph.petersenGraph` lies on `petersenQIn`. -/
theorem mem_support_petersenQIn (v : Fin 5 × Bool) : v ∈ petersenQIn.support := by
  rw [petersenQIn_support]
  rcases v with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- `petersenQIn` is a Hamiltonian path in `SimpleGraph.petersenGraph`. -/
theorem petersenQIn_isHamiltonian : petersenQIn.IsHamiltonian :=
  petersenQIn_isPath.isHamiltonian_of_mem mem_support_petersenQIn

/-- The exact edge list of `petersenQIn`, alternating matching edges `3, 1, 2, 0, 4` with edges of
$P - M$. -/
theorem petersenQIn_edges :
    petersenQIn.edges =
      [ petersenMatchingEdge 3
      , s((3, true), (1, true))
      , petersenMatchingEdge 1
      , s((1, false), (2, false))
      , petersenMatchingEdge 2
      , s((2, true), (0, true))
      , petersenMatchingEdge 0
      , s((0, false), (4, false))
      , petersenMatchingEdge 4 ] := by
  simp [petersenQIn, petersenMatchingEdge, Sym2.eq_swap]

/-- The edge list of `petersenQIn` expressed in terms of the oriented $2$-factor maps
`petersenOut` and `petersenIn`: in particular, the two $P - M$ edges meeting matching edge `0`
(`(0, false)` and `(0, true)`) connect to `petersenIn (0, true)` and `petersenIn (0, false)`. -/
theorem petersenQIn_edges_pm :
    petersenQIn.edges =
      [ petersenMatchingEdge 3
      , s((3, true), petersenOut (3, true))
      , petersenMatchingEdge 1
      , s((1, false), petersenOut (1, false))
      , petersenMatchingEdge 2
      , s(petersenIn (0, true), (0, true))
      , petersenMatchingEdge 0
      , s((0, false), petersenIn (0, false))
      , petersenMatchingEdge 4 ] := by
  simp [petersenQIn_edges, petersenOut, petersenIn]

/-- The explicit Hamiltonian path $Q_{\mathrm{out}} = (r, r', t', t, s, s', p', p, q, q')$ in
`SimpleGraph.petersenGraph`, from `(2, false)` to `(1, true)`. -/
def petersenQOut : petersenGraph.Walk (2, false) (1, true) :=
  Walk.cons (v := (2, true)) (by decide) <|
  Walk.cons (v := (4, true)) (by decide) <|
  Walk.cons (v := (4, false)) (by decide) <|
  Walk.cons (v := (3, false)) (by decide) <|
  Walk.cons (v := (3, true)) (by decide) <|
  Walk.cons (v := (0, true)) (by decide) <|
  Walk.cons (v := (0, false)) (by decide) <|
  Walk.cons (v := (1, false)) (by decide) <|
  Walk.cons (v := (1, true)) (by decide) Walk.nil

/-- The vertex support list of `petersenQOut`. -/
theorem petersenQOut_support :
    petersenQOut.support =
      [ (2, false), (2, true), (4, true), (4, false), (3, false)
      , (3, true), (0, true), (0, false), (1, false), (1, true) ] := rfl

/-- `petersenQOut` is a simple path. -/
theorem petersenQOut_isPath : petersenQOut.IsPath := by
  rw [Walk.isPath_def, petersenQOut_support]
  decide

/-- Every vertex of `SimpleGraph.petersenGraph` lies on `petersenQOut`. -/
theorem mem_support_petersenQOut (v : Fin 5 × Bool) : v ∈ petersenQOut.support := by
  rw [petersenQOut_support]
  rcases v with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- `petersenQOut` is a Hamiltonian path in `SimpleGraph.petersenGraph`. -/
theorem petersenQOut_isHamiltonian : petersenQOut.IsHamiltonian :=
  petersenQOut_isPath.isHamiltonian_of_mem mem_support_petersenQOut

/-- The exact edge list of `petersenQOut`, alternating matching edges `2, 4, 3, 0, 1` with edges of
$P - M$. -/
theorem petersenQOut_edges :
    petersenQOut.edges =
      [ petersenMatchingEdge 2
      , s((2, true), (4, true))
      , petersenMatchingEdge 4
      , s((4, false), (3, false))
      , petersenMatchingEdge 3
      , s((3, true), (0, true))
      , petersenMatchingEdge 0
      , s((0, false), (1, false))
      , petersenMatchingEdge 1 ] := by
  simp [petersenQOut, petersenMatchingEdge, Sym2.eq_swap]

/-- The edge list of `petersenQOut` expressed in terms of the oriented $2$-factor map
`petersenOut`: in particular, the two $P - M$ edges meeting matching edge `0` (`(0, false)` and
`(0, true)`) connect to `petersenOut (0, true)` and `petersenOut (0, false)`. -/
theorem petersenQOut_edges_pm :
    petersenQOut.edges =
      [ petersenMatchingEdge 2
      , s((4, true), petersenOut (4, true))
      , petersenMatchingEdge 4
      , s((3, false), petersenOut (3, false))
      , petersenMatchingEdge 3
      , s(petersenOut (0, true), (0, true))
      , petersenMatchingEdge 0
      , s((0, false), petersenOut (0, false))
      , petersenMatchingEdge 1 ] := by
  simp [petersenQOut_edges, petersenOut, Sym2.eq_swap]

end ExplicitHamiltonianPaths

end Papers.arxiv_2611_23018

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamaan Attwa, Matías Azócar Carvajal,
   Simona Boyadzhiyska, Théo Pierron, Anusch Taraz, "The density of graphs with no $\ell$-path
   connecting equal-degree vertices: a short proof", arXiv:2605.09798,
   https://arxiv.org/abs/2605.09798. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal-Degree Path Extremal Function, Introductory Problems, and Lower-Bound Constructions

Core definitions and Section 1 constructions for the extremal problem of avoiding two distinct
vertices of equal degree joined by a path of fixed length $\ell$.

## Main declarations

* `Papers.arxiv_2605_09798.HasEqualDegreePath`: predicate asserting that a simple graph
  contains two distinct vertices of equal degree connected by a path of length `ℓ`.
* `Papers.arxiv_2605_09798.extremalEqualDegreePathEdges`: the extremal function $p_\ell(n)$,
  defined as the maximum number of edges in an $n$-vertex simple graph containing no two vertices
  of equal degree joined by a path of length `ℓ`.
* `Papers.arxiv_2605_09798.ErdosHajnalProblem`: the Erdős–Hajnal problem for paths of length `3`
  on `2 * n + 1` vertices, with equivalence `erdosHajnalProblem_iff` and `n = 1` counterexample
  `not_erdosHajnalProblem_at_one` ($K_3$).
* `Papers.arxiv_2605_09798.IsOddP3UniqueExtremal`,
  `Papers.arxiv_2605_09798.IsEvenP3UniqueExtremal`,
  `Papers.arxiv_2605_09798.extremalEqualDegreePathEdges_three_odd_eq_of_unique`,
  `Papers.arxiv_2605_09798.extremalEqualDegreePathEdges_three_even_eq_of_unique`, and
  `Papers.arxiv_2605_09798.chenMaTheorem_implies_extremal_values`: parameterized extremal-uniqueness
  predicates for paths of length `3` (from Theorem 1.2, `thm:chen-ma`) and unconditional proofs
  that they imply the exact extremal values $p_3(2n+1) = n^2 + n$ and $p_3(2n) = n^2 - 1$.
* `Papers.arxiv_2605_09798.ChenMaOddPathConjecture` and
  `Papers.arxiv_2605_09798.EvenPathAsymptoticQuestion`: the odd-length exact conjecture and
  even-length asymptotic question.
* `Papers.arxiv_2605_09798.odd_lower_bound_extremalEqualDegreePathEdges` and
  `Papers.arxiv_2605_09798.odd_even_vertices_lower_bound_extremalEqualDegreePathEdges`:
  complete bipartite lower bounds $p_\ell(2n+1) \ge n^2 + n$ and $p_\ell(2n) \ge n^2 - 1$ for
  odd $\ell \ge 3$.
* `Papers.arxiv_2605_09798.halfGraph` and
  `Papers.arxiv_2605_09798.even_lower_bound_extremalEqualDegreePathEdges`: the half-graph
  construction on `2 * n` vertices and lower bound $p_\ell(2n) \ge n(n+1)/2$ for even $\ell \ge 2$.

## Source correspondence

* `mydef`: `HasEqualDegreePath`, `extremalEqualDegreePathEdges`, `extremalEqualDegreePathEdges_def`
* `prob`: `ErdosHajnalProblem`, `erdosHajnalProblem_iff`
* `thm:chen-ma` (`thm:cm-odd`, `thm:cm-even`): `IsOddP3UniqueExtremal`, `IsEvenP3UniqueExtremal`,
  `extremalEqualDegreePathEdges_three_odd_eq_of_unique`,
  `extremalEqualDegreePathEdges_three_even_eq_of_unique`, `chenMaTheorem_implies_extremal_values`
* `conj:chen-ma`: `ChenMaOddPathConjecture`
* `ques`: `EvenPathAsymptoticQuestion`
* Section 1 constructions: `completeBipartiteGraph_not_hasEqualDegreePath_odd`, `halfGraph`,
  `halfGraph_not_hasEqualDegreePath_even`, `even_lower_bound_extremalEqualDegreePathEdges`
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2605_09798

/-! ### Equal-degree path predicate and extremal edge function -/

section EqualDegreePath

variable {V W : Type*}

/-- A simple graph `G` satisfies `HasEqualDegreePath G ℓ` if it contains two distinct vertices
`u ≠ v` of equal degree (measured via `(G.neighborSet ·).ncard`) joined by a simple path of
length `ℓ`. -/
def HasEqualDegreePath (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ (u v : V) (p : G.Walk u v),
    u ≠ v ∧ (G.neighborSet u).ncard = (G.neighborSet v).ncard ∧ p.IsPath ∧ p.length = ℓ

theorem hasEqualDegreePath_def (G : SimpleGraph V) (ℓ : ℕ) :
    HasEqualDegreePath G ℓ ↔
      ∃ (u v : V) (p : G.Walk u v),
        u ≠ v ∧ (G.neighborSet u).ncard = (G.neighborSet v).ncard ∧ p.IsPath ∧ p.length = ℓ :=
  Iff.rfl

/-- Finite decidable characterization of `HasEqualDegreePath` using `SimpleGraph.degree`. -/
theorem hasEqualDegreePath_iff_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) :
    HasEqualDegreePath G ℓ ↔
      ∃ (u v : V) (p : G.Walk u v),
        u ≠ v ∧ G.degree u = G.degree v ∧ p.IsPath ∧ p.length = ℓ := by
  simp only [HasEqualDegreePath, G.ncard_neighborSet]

/-- For positive path length `1 ≤ ℓ`, endpoint distinctness `u ≠ v` is automatic from `p.IsPath`
and `p.length = ℓ`. -/
theorem hasEqualDegreePath_iff_of_pos (G : SimpleGraph V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasEqualDegreePath G ℓ ↔
      ∃ (u v : V) (p : G.Walk u v),
        (G.neighborSet u).ncard = (G.neighborSet v).ncard ∧ p.IsPath ∧ p.length = ℓ := by
  refine ⟨fun ⟨u, v, p, _, hdeg, hp, hlen⟩ ↦ ⟨u, v, p, hdeg, hp, hlen⟩, ?_⟩
  rintro ⟨u, v, p, hdeg, hp, hlen⟩
  refine ⟨u, v, p, ?_, hdeg, hp, hlen⟩
  rintro rfl
  cases p with
  | nil => simp at hlen; omega
  | cons hadj q =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 q.end_mem_support

private lemma ncard_neighborSet_map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) :
    (H.neighborSet (e u)).ncard = (G.neighborSet u).ncard := by
  have hset : H.neighborSet (e u) = e '' G.neighborSet u := by
    ext w
    simp only [mem_neighborSet, Set.mem_image]
    constructor
    · intro huw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [← e.map_rel_iff, e.apply_symm_apply w]
      exact huw
    · rintro ⟨x, hux, rfl⟩
      exact e.map_rel_iff.mpr hux
  rw [hset, Set.ncard_image_of_injective _ e.injective]

private lemma iso_ncard_edgeSet_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

/-- `HasEqualDegreePath` is invariant under graph isomorphism. -/
theorem Iso.hasEqualDegreePath_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℓ : ℕ) :
    HasEqualDegreePath G ℓ ↔ HasEqualDegreePath H ℓ := by
  constructor
  · rintro ⟨u, v, p, huv, hdeg, hp, hlen⟩
    refine ⟨e u, e v, p.map e.toHom, fun h ↦ huv (e.injective h), ?_,
      hp.map e.injective, by simpa using hlen⟩
    rw [ncard_neighborSet_map_iso e u, ncard_neighborSet_map_iso e v, hdeg]
  · rintro ⟨u, v, p, huv, hdeg, hp, hlen⟩
    refine ⟨e.symm u, e.symm v, p.map e.symm.toHom, fun h ↦ huv (e.symm.injective h), ?_,
      hp.map e.symm.injective, by simpa using hlen⟩
    rw [ncard_neighborSet_map_iso e.symm u, ncard_neighborSet_map_iso e.symm v, hdeg]

/-- The edgeless graph has no equal-degree path of positive length. -/
@[simp]
theorem not_hasEqualDegreePath_bot_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ HasEqualDegreePath (⊥ : SimpleGraph V) ℓ := by
  rintro ⟨u, v, p, _, _, _, hlen⟩
  cases p with
  | nil => simp at hlen; omega
  | cons hadj _ => simp at hadj

/-- If a `Bool`-colored graph has the property that equal-degree vertices always receive the same
color, then it contains no equal-degree path of odd length. -/
theorem not_hasEqualDegreePath_of_isBipartite_odd (G : SimpleGraph V) (c : G.Coloring Bool)
    (hcol : ∀ u v : V, (G.neighborSet u).ncard = (G.neighborSet v).ncard → c u = c v)
    {ℓ : ℕ} (hℓ : Odd ℓ) :
    ¬ HasEqualDegreePath G ℓ := by
  rintro ⟨u, v, p, _, hdeg, _, hlen⟩
  have heq : c u = c v := hcol u v hdeg
  have heven : Even p.length := (c.even_length_iff_congr p).mpr (by simp [heq])
  rw [hlen] at heven
  exact (Nat.not_odd_iff_even.mpr heven) hℓ

/-- If a `Bool`-colored graph has the property that distinct vertices of the same color have
distinct degrees, then it contains no equal-degree path of even length. -/
theorem not_hasEqualDegreePath_of_isBipartite_even (G : SimpleGraph V) (c : G.Coloring Bool)
    (hcol : ∀ u v : V, u ≠ v → c u = c v →
      (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard)
    {ℓ : ℕ} (hℓ : Even ℓ) :
    ¬ HasEqualDegreePath G ℓ := by
  rintro ⟨u, v, p, huv, hdeg, _, hlen⟩
  have heven : Even p.length := hlen ▸ hℓ
  have heq : c u = c v := by simpa using (c.even_length_iff_congr p).mp heven
  exact hcol u v huv heq hdeg

end EqualDegreePath

section ExtremalFunction

/-- The extremal function $p_\ell(n)$: the maximum number of edges in an $n$-vertex simple graph
containing no two vertices of equal degree connected by a path of length `ℓ`. -/
noncomputable def extremalEqualDegreePathEdges (ℓ n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ HasEqualDegreePath G ℓ ∧ G.edgeSet.ncard = m }

theorem extremalEqualDegreePathEdges_def (ℓ n : ℕ) :
    extremalEqualDegreePathEdges ℓ n =
      sSup { m : ℕ | ∃ G : SimpleGraph (Fin n),
        ¬ HasEqualDegreePath G ℓ ∧ G.edgeSet.ncard = m } :=
  rfl

private lemma ncard_edgeSet_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  calc G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card :=
        Finset.card_le_card (fun e he ↦ by
          induction e using Sym2.ind with
          | _ u v =>
            rw [mem_edgeFinset] at he ⊢
            exact G.ne_of_adj he)
    _ = (Fintype.card (Fin n)).choose 2 := card_edgeFinset_top_eq_card_choose_two
    _ = n.choose 2 := by simp

private lemma bddAbove_admissibleEdgeCounts (ℓ n : ℕ) :
    BddAbove { m : ℕ | ∃ G : SimpleGraph (Fin n),
      ¬ HasEqualDegreePath G ℓ ∧ G.edgeSet.ncard = m } := by
  refine ⟨n.choose 2, ?_⟩
  rintro m ⟨G, _, rfl⟩
  exact ncard_edgeSet_le_choose_two G

private lemma zero_mem_admissibleEdgeCounts_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    0 ∈ { m : ℕ | ∃ G : SimpleGraph (Fin n),
      ¬ HasEqualDegreePath G ℓ ∧ G.edgeSet.ncard = m } :=
  ⟨⊥, not_hasEqualDegreePath_bot_of_pos hℓ, by simp⟩

/-- Upper bound $p_\ell(n) \le \binom{n}{2}$. -/
theorem extremalEqualDegreePathEdges_le_choose (ℓ n : ℕ) :
    extremalEqualDegreePathEdges ℓ n ≤ n.choose 2 := by
  rcases Set.eq_empty_or_nonempty
      { m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ HasEqualDegreePath G ℓ ∧ G.edgeSet.ncard = m } with
    hempty | hne
  · rw [extremalEqualDegreePathEdges, hempty]
    simp
  · exact csSup_le hne (fun m ⟨G, _, hm⟩ ↦ hm ▸ ncard_edgeSet_le_choose_two G)

/-- Every `n`-vertex simple graph without an equal-degree `ℓ`-path has at most $p_\ell(n)$ edges. -/
theorem card_edgeFinset_le_extremalEqualDegreePathEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hG : ¬ HasEqualDegreePath G ℓ) :
    G.edgeFinset.card ≤ extremalEqualDegreePathEdges ℓ (Fintype.card V) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp only [G', SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨a, b, hab, hau, hbv⟩
          rw [← e.injective hau, ← e.injective hbv]
          exact hab
        · intro huv
          exact ⟨u, v, huv, rfl, rfl⟩ }
  have hG' : ¬ HasEqualDegreePath G' ℓ := by
    rwa [← Iso.hasEqualDegreePath_iff iso ℓ]
  have hcard : G'.edgeSet.ncard = G.edgeFinset.card := by
    rw [← iso_ncard_edgeSet_eq iso, ← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  exact le_csSup (bddAbove_admissibleEdgeCounts ℓ (Fintype.card V)) ⟨G', hG', hcard⟩

/-- Lower bound witness principle: exhibiting an `n`-vertex graph with `m` edges and no
equal-degree `ℓ`-path proves `m ≤ extremalEqualDegreePathEdges ℓ n`. -/
theorem le_extremalEqualDegreePathEdges_of_exists {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ n m : ℕ} (hn : Fintype.card V = n)
    (hG : ¬ HasEqualDegreePath G ℓ) (hm : m ≤ G.edgeFinset.card) :
    m ≤ extremalEqualDegreePathEdges ℓ n := by
  subst hn
  exact hm.trans (card_edgeFinset_le_extremalEqualDegreePathEdges G hG)

/-- For `1 ≤ ℓ`, the supremum $p_\ell(n)$ is attained by some `n`-vertex simple graph. -/
theorem exists_graph_card_edgeFinset_eq_extremalEqualDegreePathEdges {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (n : ℕ) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ¬ HasEqualDegreePath G ℓ ∧ G.edgeFinset.card = extremalEqualDegreePathEdges ℓ n := by
  classical
  obtain ⟨G, hG, hcard⟩ := Nat.sSup_mem ⟨0, zero_mem_admissibleEdgeCounts_of_pos hℓ n⟩
    (bddAbove_admissibleEdgeCounts ℓ n)
  refine ⟨G, inferInstance, hG, ?_⟩
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hcard
  exact hcard

end ExtremalFunction

/-! ### Lower-bound constructions: complete bipartite graphs and half-graphs -/

section LowerBoundConstructions

/-- Coloring of `completeBipartiteGraph A B` by `Bool`. -/
private def completeBipartiteColoring (A B : Type*) :
    (completeBipartiteGraph A B).Coloring Bool :=
  Coloring.mk (fun v ↦ match v with | Sum.inl _ => true | Sum.inr _ => false) (by
    intro u v huv
    rcases u with a | b <;> rcases v with a' | b' <;> simp at huv ⊢)

private lemma ncard_neighborSet_completeBipartite_inl (a b : ℕ) (i : Fin a) :
    ((completeBipartiteGraph (Fin a) (Fin b)).neighborSet (Sum.inl i)).ncard = b := by
  classical
  rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]
  have h : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (Sum.inl i) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    rcases v with i' | j <;> simp
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma ncard_neighborSet_completeBipartite_inr (a b : ℕ) (j : Fin b) :
    ((completeBipartiteGraph (Fin a) (Fin b)).neighborSet (Sum.inr j)).ncard = a := by
  classical
  rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]
  have h : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (Sum.inr j) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    rcases v with i | j' <;> simp
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Edge count of the complete bipartite graph $K_{a,b}$. -/
theorem card_edgeFinset_completeBipartiteGraph (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b)).edgeFinset.card = a * b := by
  have hsum :
      ∑ v : Fin a ⊕ Fin b, (completeBipartiteGraph (Fin a) (Fin b)).degree v =
        2 * (completeBipartiteGraph (Fin a) (Fin b)).edgeFinset.card :=
    sum_degrees_eq_twice_card_edges _
  rw [Fintype.sum_sum_type] at hsum
  simp_rw [← ncard_neighborSet, ncard_neighborSet_completeBipartite_inl,
    ncard_neighborSet_completeBipartite_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [Nat.mul_comm b a] at hsum
  omega

/-- Whenever `a ≠ b`, $K_{a,b}$ contains no equal-degree path of odd length. -/
theorem completeBipartiteGraph_not_hasEqualDegreePath_odd {a b ℓ : ℕ} (hab : a ≠ b)
    (hℓ : Odd ℓ) :
    ¬ HasEqualDegreePath (completeBipartiteGraph (Fin a) (Fin b)) ℓ := by
  refine not_hasEqualDegreePath_of_isBipartite_odd _ (completeBipartiteColoring (Fin a) (Fin b))
    (fun u v hdeg ↦ ?_) hℓ
  rcases u with i | j <;> rcases v with i' | j'
  · rfl
  · rw [ncard_neighborSet_completeBipartite_inl, ncard_neighborSet_completeBipartite_inr] at hdeg
    exact absurd hdeg.symm hab
  · rw [ncard_neighborSet_completeBipartite_inr, ncard_neighborSet_completeBipartite_inl] at hdeg
    exact absurd hdeg hab
  · rfl

/-- Odd-length lower bound $n^2 + n \le p_\ell(2n + 1)$ for every odd `ℓ`. -/
theorem odd_lower_bound_extremalEqualDegreePathEdges (n : ℕ) {ℓ : ℕ} (hℓ : Odd ℓ) :
    n ^ 2 + n ≤ extremalEqualDegreePathEdges ℓ (2 * n + 1) := by
  classical
  refine le_extremalEqualDegreePathEdges_of_exists
    (completeBipartiteGraph (Fin n) (Fin (n + 1))) ?_
    (completeBipartiteGraph_not_hasEqualDegreePath_odd (by omega) hℓ) ?_
  · simp; omega
  · rw [card_edgeFinset_completeBipartiteGraph]
    nlinarith

/-- Odd-length lower bound $n^2 - 1 \le p_\ell(2n)$ for `1 ≤ n` and every odd `ℓ`. -/
theorem odd_even_vertices_lower_bound_extremalEqualDegreePathEdges {n : ℕ} (hn : 1 ≤ n)
    {ℓ : ℕ} (hℓ : Odd ℓ) :
    n ^ 2 - 1 ≤ extremalEqualDegreePathEdges ℓ (2 * n) := by
  classical
  refine le_extremalEqualDegreePathEdges_of_exists
    (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))) ?_
    (completeBipartiteGraph_not_hasEqualDegreePath_odd (by omega) hℓ) ?_
  · simp; omega
  · rw [card_edgeFinset_completeBipartiteGraph]
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]
      have hsq : (m + 1) ^ 2 = m * (m + 1 + 1) + 1 := by ring
      omega

/-- The *half graph* on `2 * n` vertices (`Fin n ⊕ Fin n`), where `Sum.inl i` and `Sum.inr j`
are adjacent if and only if `i.1 ≤ j.1`. -/
def halfGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => i.1 ≤ j.1
    | Sum.inr j, Sum.inl i => i.1 ≤ j.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with i | j <;> rcases v with i' | j' <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with i | j <;> exact h⟩

@[simp]
theorem halfGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (halfGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i.1 ≤ j.1 :=
  Iff.rfl

@[simp]
theorem halfGraph_adj_inr_inl (n : ℕ) (j i : Fin n) :
    (halfGraph n).Adj (Sum.inr j) (Sum.inl i) ↔ i.1 ≤ j.1 :=
  Iff.rfl

@[simp]
theorem not_halfGraph_adj_inl_inl (n : ℕ) (i i' : Fin n) :
    ¬ (halfGraph n).Adj (Sum.inl i) (Sum.inl i') :=
  not_false

@[simp]
theorem not_halfGraph_adj_inr_inr (n : ℕ) (j j' : Fin n) :
    ¬ (halfGraph n).Adj (Sum.inr j) (Sum.inr j') :=
  not_false

/-- Proper `2`-coloring of `halfGraph n`. -/
def halfGraphColoring (n : ℕ) : (halfGraph n).Coloring Bool :=
  Coloring.mk (fun v ↦ match v with | Sum.inl _ => true | Sum.inr _ => false) (by
    intro u v huv
    rcases u with i | j <;> rcases v with i' | j' <;> simp at huv ⊢)

/-- Degree of `Sum.inl i` in `halfGraph n` is `n - i.1`. -/
@[simp]
theorem ncard_neighborSet_halfGraph_inl (n : ℕ) (i : Fin n) :
    ((halfGraph n).neighborSet (Sum.inl i)).ncard = n - i.1 := by
  classical
  rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]
  have h : (halfGraph n).neighborFinset (Sum.inl i) =
      (Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    rcases v with i' | j <;> simp
  rw [h, Finset.card_map]
  have himg : (Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1)).image Fin.val =
      Finset.Ico i.1 n := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, hij⟩ ↦ ⟨hij ▸ hj, hij ▸ j.2⟩, fun ⟨hm1, hm2⟩ ↦ ⟨⟨m, hm2⟩, hm1, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

/-- Degree of `Sum.inr j` in `halfGraph n` is `j.1 + 1`. -/
@[simp]
theorem ncard_neighborSet_halfGraph_inr (n : ℕ) (j : Fin n) :
    ((halfGraph n).neighborSet (Sum.inr j)).ncard = j.1 + 1 := by
  classical
  rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]
  have h : (halfGraph n).neighborFinset (Sum.inr j) =
      (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    rcases v with i | j' <;> simp
  rw [h, Finset.card_map]
  have himg : (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1)).image Fin.val =
      Finset.Iic j.1 := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact ⟨fun ⟨i, hi, him⟩ ↦ him ▸ hi, fun hm ↦ ⟨⟨m, hm.trans_lt j.2⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Iic]

/-- Edge count of `halfGraph n` is `n * (n + 1) / 2`. -/
theorem card_edgeFinset_halfGraph (n : ℕ) [DecidableRel (halfGraph n).Adj] :
    (halfGraph n).edgeFinset.card = n * (n + 1) / 2 := by
  have hsum : ∑ v : Fin n ⊕ Fin n, (halfGraph n).degree v = 2 * (halfGraph n).edgeFinset.card :=
    sum_degrees_eq_twice_card_edges (halfGraph n)
  rw [Fintype.sum_sum_type] at hsum
  simp_rw [← ncard_neighborSet, ncard_neighborSet_halfGraph_inl,
    ncard_neighborSet_halfGraph_inr] at hsum
  have h1 : ∑ i : Fin n, (n - i.1) = ∑ m ∈ Finset.range n, (n - m) := by
    rw [← Finset.sum_image (f := fun m ↦ n - m) (g := Fin.val)
      (fun a _ b _ h ↦ Fin.ext h)]
    congr 1; ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, him⟩ ↦ him ▸ i.2, fun hm ↦ ⟨⟨m, hm⟩, rfl⟩⟩
  have h2 : ∑ j : Fin n, (j.1 + 1) = ∑ m ∈ Finset.range n, (m + 1) := by
    rw [← Finset.sum_image (f := fun m ↦ m + 1) (g := Fin.val)
      (fun a _ b _ h ↦ Fin.ext h)]
    congr 1; ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨j, hjm⟩ ↦ hjm ▸ j.2, fun hm ↦ ⟨⟨m, hm⟩, rfl⟩⟩
  rw [h1, h2, ← Finset.sum_add_distrib] at hsum
  have hconst : ∑ m ∈ Finset.range n, ((n - m) + (m + 1)) = n * (n + 1) := by
    calc ∑ m ∈ Finset.range n, ((n - m) + (m + 1))
        = ∑ _m ∈ Finset.range n, (n + 1) :=
          Finset.sum_congr rfl fun m hm ↦ by rw [Finset.mem_range] at hm; omega
      _ = n * (n + 1) := by simp
  rw [hconst] at hsum
  omega

/-- `halfGraph n` contains no equal-degree path of even length. -/
theorem halfGraph_not_hasEqualDegreePath_even (n : ℕ) {ℓ : ℕ} (hℓ : Even ℓ) :
    ¬ HasEqualDegreePath (halfGraph n) ℓ := by
  refine not_hasEqualDegreePath_of_isBipartite_even (halfGraph n) (halfGraphColoring n)
    (fun u v huv hcol hdeg ↦ ?_) hℓ
  rcases u with i | j <;> rcases v with i' | j'
  · simp only [ncard_neighborSet_halfGraph_inl] at hdeg
    exact huv (congrArg Sum.inl (Fin.ext (by omega)))
  · exact Bool.noConfusion hcol
  · exact Bool.noConfusion hcol
  · simp only [ncard_neighborSet_halfGraph_inr] at hdeg
    exact huv (congrArg Sum.inr (Fin.ext (by omega)))

/-- Even-length lower bound $n(n + 1) / 2 \le p_\ell(2n)$ for every even `ℓ`. -/
theorem even_lower_bound_extremalEqualDegreePathEdges (n : ℕ) {ℓ : ℕ} (hℓ : Even ℓ) :
    n * (n + 1) / 2 ≤ extremalEqualDegreePathEdges ℓ (2 * n) := by
  classical
  refine le_extremalEqualDegreePathEdges_of_exists (halfGraph n) ?_
    (halfGraph_not_hasEqualDegreePath_even n hℓ) ?_
  · simp; omega
  · rw [card_edgeFinset_halfGraph]

end LowerBoundConstructions

/-! ### Introductory problem, theorem, conjecture, and question -/

section IntroStatements

/-- **Erdős–Hajnal Problem**: Every `(2 * n + 1)`-vertex graph with `n ^ 2 + n + 1` edges contains
two vertices of equal degree connected by a path of length `3`. -/
def ErdosHajnalProblem : Prop :=
  ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 * n + 1))) [DecidableRel G.Adj],
    n ^ 2 + n + 1 ≤ G.edgeFinset.card → HasEqualDegreePath G 3

/-- Equivalence between `ErdosHajnalProblem` and the extremal upper bound
$p_3(2n+1) \le n^2 + n$ for all `n`. -/
theorem erdosHajnalProblem_iff :
    ErdosHajnalProblem ↔ ∀ n : ℕ, extremalEqualDegreePathEdges 3 (2 * n + 1) ≤ n ^ 2 + n := by
  constructor
  · intro hEH n
    obtain ⟨G, _, hG, hcard⟩ :=
      exists_graph_card_edgeFinset_eq_extremalEqualDegreePathEdges (by omega : 1 ≤ 3) (2 * n + 1)
    rw [← hcard]
    by_contra hlt
    exact hG (hEH n G (by omega))
  · intro hex n G _ hcard
    by_contra hG
    have hle := card_edgeFinset_le_extremalEqualDegreePathEdges G hG
    simp only [Fintype.card_fin] at hle
    have hbound := hex n
    omega

/-- At `n = 1` (`3` vertices), $K_3$ has `3 = 1^2 + 1 + 1` edges and no path of length `3`. -/
theorem not_erdosHajnalProblem_at_one : ¬ ErdosHajnalProblem := by
  intro hEH
  have hcard : 1 ^ 2 + 1 + 1 ≤ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by decide
  obtain ⟨u, v, p, _, _, hp, hlen⟩ := hEH 1 (⊤ : SimpleGraph (Fin 3)) hcard
  have hlen_sup : p.support.length = 4 := by simp [hlen]
  have hcard_sup : p.support.toFinset.card = 4 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, hlen_sup]
  have hle : p.support.toFinset.card ≤ Fintype.card (Fin 3) :=
    Finset.card_le_univ p.support.toFinset
  simp at hle
  omega

/-- Uniqueness property for odd-order extremal graphs avoiding equal-degree paths of length `3`
(quoted in Theorem 1.2(a), `thm:chen-ma`, and improved by Liu–Zeng):
every `(2 * n + 1)`-vertex graph with at least `n ^ 2 + n` edges and no equal-degree path of
length `3` is isomorphic to $K_{n,n+1}$. -/
def IsOddP3UniqueExtremal (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin (2 * n + 1))) [DecidableRel G.Adj],
    n ^ 2 + n ≤ G.edgeFinset.card → ¬ HasEqualDegreePath G 3 →
    Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1)))

/-- Uniqueness property for even-order extremal graphs avoiding equal-degree paths of length `3`
(quoted in Theorem 1.2(b), `thm:chen-ma`, and improved by Liu–Zeng):
every `(2 * n)`-vertex graph with at least `n ^ 2 - 1` edges and no equal-degree path of
length `3` is isomorphic to $K_{n-1,n+1}$. -/
def IsEvenP3UniqueExtremal (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
    n ^ 2 - 1 ≤ G.edgeFinset.card → ¬ HasEqualDegreePath G 3 →
    Nonempty (G ≃g completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1)))

/-- Whenever `IsOddP3UniqueExtremal n` holds, the exact extremal edge count is
$p_3(2n+1) = n^2 + n$. -/
theorem extremalEqualDegreePathEdges_three_odd_eq_of_unique {n : ℕ}
    (h : IsOddP3UniqueExtremal n) :
    extremalEqualDegreePathEdges 3 (2 * n + 1) = n ^ 2 + n := by
  classical
  apply le_antisymm
  · obtain ⟨G, _, hG, hcard⟩ :=
      exists_graph_card_edgeFinset_eq_extremalEqualDegreePathEdges (by omega : 1 ≤ 3) (2 * n + 1)
    rw [← hcard]
    by_contra hlt
    obtain ⟨iso⟩ := h G (by omega) hG
    have h1 : G.edgeFinset.card =
        (completeBipartiteGraph (Fin n) (Fin (n + 1))).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_edgeFinset, coe_edgeFinset]
      exact iso_ncard_edgeSet_eq iso
    rw [card_edgeFinset_completeBipartiteGraph] at h1
    nlinarith
  · exact odd_lower_bound_extremalEqualDegreePathEdges n (by decide)

/-- Whenever `1 ≤ n` and `IsEvenP3UniqueExtremal n` hold, the exact extremal edge count is
$p_3(2n) = n^2 - 1$. -/
theorem extremalEqualDegreePathEdges_three_even_eq_of_unique {n : ℕ} (hn : 1 ≤ n)
    (h : IsEvenP3UniqueExtremal n) :
    extremalEqualDegreePathEdges 3 (2 * n) = n ^ 2 - 1 := by
  classical
  apply le_antisymm
  · obtain ⟨G, _, hG, hcard⟩ :=
      exists_graph_card_edgeFinset_eq_extremalEqualDegreePathEdges (by omega : 1 ≤ 3) (2 * n)
    rw [← hcard]
    by_contra hlt
    obtain ⟨iso⟩ := h G (by omega) hG
    have h1 : G.edgeFinset.card =
        (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_edgeFinset, coe_edgeFinset]
      exact iso_ncard_edgeSet_eq iso
    rw [card_edgeFinset_completeBipartiteGraph] at h1
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel] at h1
      have hsq : (m + 1) ^ 2 = m * (m + 1 + 1) + 1 := by ring
      omega
  · exact odd_even_vertices_lower_bound_extremalEqualDegreePathEdges hn (by decide)

/-- The odd- and even-order uniqueness properties from Theorem 1.2 (`thm:chen-ma`) imply the exact
extremal values $p_3(2n+1) = n^2 + n$ ($n \ge 600$) and $p_3(2n) = n^2 - 1$ ($n \ge n_0$). -/
theorem chenMaTheorem_implies_extremal_values
    (hOdd : ∀ n : ℕ, 600 ≤ n → IsOddP3UniqueExtremal n)
    (hEven : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → IsEvenP3UniqueExtremal n) :
    (∀ n : ℕ, 600 ≤ n → extremalEqualDegreePathEdges 3 (2 * n + 1) = n ^ 2 + n) ∧
    (∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      extremalEqualDegreePathEdges 3 (2 * n) = n ^ 2 - 1) := by
  refine ⟨fun n hn ↦ extremalEqualDegreePathEdges_three_odd_eq_of_unique (hOdd n hn), ?_⟩
  obtain ⟨n₀, hn₀, hCM2⟩ := hEven
  exact ⟨n₀, hn₀, fun n hn ↦
    extremalEqualDegreePathEdges_three_even_eq_of_unique (by omega) (hCM2 n hn)⟩

/-- **Chen–Ma Odd-Path Conjecture**: For every odd `ℓ ≥ 3` and sufficiently large `n`,
$p_\ell(2n + 1) = n^2 + n$. -/
def ChenMaOddPathConjecture : Prop :=
  ∀ ℓ : ℕ, 3 ≤ ℓ → Odd ℓ →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → extremalEqualDegreePathEdges ℓ (2 * n + 1) = n ^ 2 + n

/-- **Even-Path Asymptotic Question**: Is $p_\ell(n) = (1/8 + o(1)) n^2$ for every even `ℓ ≥ 2`? -/
def EvenPathAsymptoticQuestion : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → Even ℓ →
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      |(extremalEqualDegreePathEdges ℓ n : ℝ) - (n : ℝ) ^ 2 / 8| ≤ ε * (n : ℝ) ^ 2

end IntroStatements

end Papers.arxiv_2605_09798

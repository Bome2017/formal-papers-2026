module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import PaperLib.Combinatorics.ExtremalGraphTheory.PathStarMatching
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

/-!
# Extremal Graphs, Isolated-Free Subgraphs, and Containment Helpers

Foundational definitions, extremal constructions, and structural characterizations for the signless
Laplacian spectral Turán theorem for $\{C_4, K_{1, m-k}\}$ inside
`Papers.arxiv_2601_17726`:

1. **Isolated-free graphs** (`IsIsolatedFree`, `nonIsolatedSubgraph`).
2. **Extremal graph $S^+_{m, k+1}$** (`starPlusMatching` on `StarPlusMatchingVert`) and its
   equitable 3-part partition (`starPlusPartition`).
3. **Structural characterization isomorphism** (`iso_starPlusMatching_of_neighborSet_eq`).
4. **Containment helpers** (`card_inter_neighborFinset_le_one_of_free_cycleGraph_four`,
   `not_free_starGraph_iff_exists_le_degree`).

## Main declarations

- `Papers.arxiv_2601_17726.IsIsolatedFree`, `Papers.arxiv_2601_17726.isIsolatedFree_def`,
  `Papers.arxiv_2601_17726.isIsolatedFree_iff`,
  `Papers.arxiv_2601_17726.IsIsolatedFree.degree_pos`,
  `Papers.arxiv_2601_17726.isIsolatedFree_iff_of_iso`,
  `Papers.arxiv_2601_17726.IsIsolatedFree.card_le_two_mul_card_edgeFinset`,
  `Papers.arxiv_2601_17726.IsIsolatedFree.connected_two_le_card`,
  `Papers.arxiv_2601_17726.IsIsolatedFree.induce_connectedComponent`,
  `Papers.arxiv_2601_17726.nonIsolatedSubgraph`,
  `Papers.arxiv_2601_17726.isIsolatedFree_induce_pos_degree`,
  `Papers.arxiv_2601_17726.card_edgeFinset_induce_pos_degree`,
  `Papers.arxiv_2601_17726.degree_induce_pos_degree`.
- `Papers.arxiv_2601_17726.StarPlusMatchingVert`,
  `Papers.arxiv_2601_17726.starPlusMatching`,
  `Papers.arxiv_2601_17726.starPlusMatching_adj`,
  `Papers.arxiv_2601_17726.instDecidableRelStarPlusMatchingAdj`,
  `Papers.arxiv_2601_17726.isUniversal_starPlusMatching_center`,
  `Papers.arxiv_2601_17726.connected_starPlusMatching`,
  `Papers.arxiv_2601_17726.isIsolatedFree_starPlusMatching`,
  `Papers.arxiv_2601_17726.card_starPlusMatchingVert`,
  `Papers.arxiv_2601_17726.degree_starPlusMatching_center`,
  `Papers.arxiv_2601_17726.degree_starPlusMatching_matching`,
  `Papers.arxiv_2601_17726.degree_starPlusMatching_pendant`,
  `Papers.arxiv_2601_17726.card_edgeFinset_starPlusMatching`,
  `Papers.arxiv_2601_17726.free_cycleGraph_four_starPlusMatching`,
  `Papers.arxiv_2601_17726.free_starGraph_starPlusMatching`,
  `Papers.arxiv_2601_17726.starPlusMatching_zero_iso_starPlusEdgeGraph`,
  `Papers.arxiv_2601_17726.starPlusPartition`,
  `Papers.arxiv_2601_17726.starPlusPartition_surjective`.
- `Papers.arxiv_2601_17726.iso_starPlusMatching_of_neighborSet_eq`.
- `Papers.arxiv_2601_17726.card_inter_neighborFinset_le_one_of_free_cycleGraph_four`,
  `Papers.arxiv_2601_17726.not_free_starGraph_iff_exists_le_degree`.

## Source correspondence

Corresponds to the graph constructions and structural characterizations in
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`): Theorem 1.3, Theorem 1.5, Lemma 2.4, Claim 3.1, and
the structural characterization at the end of Section 3.
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph

/-! ### 1. Isolated-Free Graphs and Non-Isolated Induced Subgraphs -/

section IsolatedFree

variable {V W : Type*}

/-- A locally finite simple graph is *isolated-free* if every vertex has positive degree. -/
def IsIsolatedFree (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∀ v : V, 0 < G.degree v

/-- Definitional expansion of `IsIsolatedFree`. -/
theorem isIsolatedFree_def (G : SimpleGraph V) [G.LocallyFinite] :
    IsIsolatedFree G = ∀ v : V, 0 < G.degree v := by
  unfold IsIsolatedFree; rfl

/-- Characterization of `IsIsolatedFree`. -/
@[simp, grind =]
theorem isIsolatedFree_iff (G : SimpleGraph V) [G.LocallyFinite] :
    IsIsolatedFree G ↔ ∀ v : V, 0 < G.degree v := by
  rw [isIsolatedFree_def]

/-- Every vertex of an isolated-free graph has positive degree. -/
theorem IsIsolatedFree.degree_pos {G : SimpleGraph V} [G.LocallyFinite]
    (h : IsIsolatedFree G) (v : V) : 0 < G.degree v :=
  (isIsolatedFree_iff G).mp h v

/-- Graph isomorphisms preserve isolated-freeness. -/
theorem isIsolatedFree_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    IsIsolatedFree G ↔ IsIsolatedFree H := by
  rw [isIsolatedFree_iff, isIsolatedFree_iff]
  constructor
  · intro h w
    rw [← e.symm.degree_eq w]
    exact h (e.symm w)
  · intro h v
    rw [← e.degree_eq v]
    exact h (e v)

/-- In a finite isolated-free graph, the number of vertices is at most twice the number of
edges. -/
theorem IsIsolatedFree.card_le_two_mul_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsIsolatedFree G) :
    Fintype.card V ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ h.degree_pos v

/-- Every connected isolated-free finite graph has at least two vertices. -/
theorem IsIsolatedFree.connected_two_le_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hiso : IsIsolatedFree G) :
    2 ≤ Fintype.card V := by
  let v : V := Classical.choice hconn.nonempty
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (hiso.degree_pos v)
  exact Fintype.one_lt_card_iff.mpr ⟨v, w, G.ne_of_adj hvw⟩

/-- Every connected component of an isolated-free graph is isolated-free. -/
theorem IsIsolatedFree.induce_connectedComponent {G : SimpleGraph V} [G.LocallyFinite]
    (h : IsIsolatedFree G) (C : G.ConnectedComponent) [(G.induce C.supp).LocallyFinite] :
    IsIsolatedFree (G.induce C.supp) := by
  rw [isIsolatedFree_iff]
  intro v
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v.1).mp (h.degree_pos v.1)
  have hw : w ∈ C.supp := C.mem_supp_of_adj_mem_supp v.2 hvw
  exact ((G.induce C.supp).degree_pos_iff_exists_adj v).mpr ⟨⟨w, hw⟩, hvw⟩

/-- The induced subgraph on the vertices of positive degree. -/
abbrev nonIsolatedSubgraph (G : SimpleGraph V) [G.LocallyFinite] :
    SimpleGraph {v : V | 0 < G.degree v} :=
  G.induce {v : V | 0 < G.degree v}

/-- Deleting isolated vertices preserves the degree of every positive-degree vertex. -/
theorem degree_induce_pos_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : {v : V | 0 < G.degree v}) :
    (G.induce {v : V | 0 < G.degree v}).degree v = G.degree v.1 := by
  refine degree_induce_of_support_subset (fun w hw ↦ ?_) v
  exact (G.degree_pos_iff_mem_support w).mpr hw

/-- Restricting a finite graph to its vertices of positive degree yields an isolated-free
graph. -/
theorem isIsolatedFree_induce_pos_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsIsolatedFree (G.induce {v : V | 0 < G.degree v}) := by
  rw [isIsolatedFree_iff]
  intro v
  rw [degree_induce_pos_degree v]
  exact v.2

/-- Deleting isolated vertices preserves the number of edges. -/
theorem card_edgeFinset_induce_pos_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    (G.induce {v : V | 0 < G.degree v}).edgeFinset.card = G.edgeFinset.card := by
  refine card_edgeFinset_induce_of_support_subset fun w hw ↦ ?_
  exact (G.degree_pos_iff_mem_support w).mpr hw

end IsolatedFree

/-! ### 2. The Extremal Graph $S^+_{m, k+1}$ -/

section StarPlusMatching

/-- Vertex type of the extremal graph $S^+_{m, k+1}$: a central vertex `.inl ()`, `k + 1` matching
pairs `.inr (.inl (i, b))`, and `m - 3 * k - 3` pendant vertices `.inr (.inr j)`. -/
abbrev StarPlusMatchingVert (m k : ℕ) :=
  Unit ⊕ (Fin (k + 1) × Fin 2) ⊕ Fin (m - 3 * k - 3)

/-- The extremal graph $S^+_{m, k+1}$ obtained by adding $k + 1$ independent edges among the
leaves of the star $K_{1, m-k-1}$. -/
def starPlusMatching (m k : ℕ) : SimpleGraph (StarPlusMatchingVert m k) where
  Adj
    | .inl (), .inr _ => True
    | .inr _, .inl () => True
    | .inr (.inl p), .inr (.inl q) => p.1 = q.1 ∧ p.2 ≠ q.2
    | _, _ => False
  symm := ⟨by
    rintro (⟨⟩ | ⟨p | j⟩) (⟨⟩ | ⟨q | l⟩) h <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (⟨⟩ | ⟨⟨i, b⟩ | j⟩) h <;> first | exact h | exact h.2 rfl⟩

/-- Adjacency characterization in `starPlusMatching`. -/
@[simp, grind =]
lemma starPlusMatching_adj {m k : ℕ} {u v : StarPlusMatchingVert m k} :
    (starPlusMatching m k).Adj u v ↔
      match u, v with
      | .inl (), .inr _ => True
      | .inr _, .inl () => True
      | .inr (.inl p), .inr (.inl q) => p.1 = q.1 ∧ p.2 ≠ q.2
      | _, _ => False := by
  unfold starPlusMatching
  rfl

/-- Decidable adjacency instance for `starPlusMatching`. -/
instance instDecidableRelStarPlusMatchingAdj (m k : ℕ) :
    DecidableRel (starPlusMatching m k).Adj
  | .inl (), .inr _ => decidable_of_iff' True starPlusMatching_adj
  | .inr _, .inl () => decidable_of_iff' True starPlusMatching_adj
  | .inr (.inl p), .inr (.inl q) =>
      decidable_of_iff' (p.1 = q.1 ∧ p.2 ≠ q.2) starPlusMatching_adj
  | .inl (), .inl () => decidable_of_iff' False starPlusMatching_adj
  | .inr (.inl _), .inr (.inr _) => decidable_of_iff' False starPlusMatching_adj
  | .inr (.inr _), .inr (.inl _) => decidable_of_iff' False starPlusMatching_adj
  | .inr (.inr _), .inr (.inr _) => decidable_of_iff' False starPlusMatching_adj

/-- The center vertex `.inl ()` is universal in `starPlusMatching m k`. -/
theorem isUniversal_starPlusMatching_center (m k : ℕ) :
    (starPlusMatching m k).IsUniversal (.inl ()) := by
  rintro (⟨⟩ | x) hne
  · exact (hne rfl).elim
  · simp

/-- `starPlusMatching m k` is connected for all `m` and `k`. -/
theorem connected_starPlusMatching (m k : ℕ) : (starPlusMatching m k).Connected :=
  .of_isUniversal (isUniversal_starPlusMatching_center m k)

/-- `starPlusMatching m k` has no isolated vertices. -/
theorem isIsolatedFree_starPlusMatching (m k : ℕ) :
    IsIsolatedFree (starPlusMatching m k) := by
  rw [isIsolatedFree_iff]
  rintro (⟨⟩ | x)
  · exact ((starPlusMatching m k).degree_pos_iff_exists_adj (.inl ())).mpr
      ⟨.inr (.inl (0, 0)), by simp⟩
  · exact ((starPlusMatching m k).degree_pos_iff_exists_adj (.inr x)).mpr ⟨.inl (), by simp⟩

/-- For `3 * k + 3 ≤ m`, `StarPlusMatchingVert m k` has cardinality `m - k`. -/
theorem card_starPlusMatchingVert {m k : ℕ} (hmk : 3 * k + 3 ≤ m) :
    Fintype.card (StarPlusMatchingVert m k) = m - k := by
  simp only [StarPlusMatchingVert, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin]
  omega

/-- For `3 * k + 3 ≤ m`, the center vertex `.inl ()` of `starPlusMatching m k` has degree
`m - k - 1`. -/
theorem degree_starPlusMatching_center {m k : ℕ} (hmk : 3 * k + 3 ≤ m) :
    (starPlusMatching m k).degree (.inl ()) = m - k - 1 := by
  rw [(degree_eq_card_sub_one (starPlusMatching m k) (.inl ())).mpr
    (isUniversal_starPlusMatching_center m k), card_starPlusMatchingVert hmk]

private lemma fin_two_ne_iff_eq_add_one (a b : Fin 2) : a ≠ b ↔ b = a + 1 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma neighborFinset_starPlusMatching_matching (m k : ℕ) (p : Fin (k + 1) × Fin 2) :
    (starPlusMatching m k).neighborFinset (.inr (.inl p)) =
      {.inl (), .inr (.inl (p.1, p.2 + 1))} := by
  ext (⟨⟩ | ⟨q | j⟩)
  · simp
  · simp only [mem_neighborFinset, starPlusMatching_adj, Finset.mem_insert, Finset.mem_singleton,
      Sum.inr.injEq, Sum.inl.injEq, Prod.ext_iff, reduceCtorEq, false_or]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨hp1.symm, (fin_two_ne_iff_eq_add_one p.2 q.2).mp hp2⟩
    · rintro ⟨hq1, hq2⟩
      exact ⟨hq1.symm, (fin_two_ne_iff_eq_add_one p.2 q.2).mpr hq2⟩
  · simp

/-- Every matching vertex `.inr (.inl p)` in `starPlusMatching m k` has degree `2`. -/
theorem degree_starPlusMatching_matching (m k : ℕ) (p : Fin (k + 1) × Fin 2) :
    (starPlusMatching m k).degree (.inr (.inl p)) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_starPlusMatching_matching,
    Finset.card_pair (by simp)]

private lemma neighborFinset_starPlusMatching_pendant (m k : ℕ) (j : Fin (m - 3 * k - 3)) :
    (starPlusMatching m k).neighborFinset (.inr (.inr j)) = {.inl ()} := by
  ext (⟨⟩ | ⟨q | l⟩) <;> simp

/-- Every pendant vertex `.inr (.inr j)` in `starPlusMatching m k` has degree `1`. -/
theorem degree_starPlusMatching_pendant (m k : ℕ) (j : Fin (m - 3 * k - 3)) :
    (starPlusMatching m k).degree (.inr (.inr j)) = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_starPlusMatching_pendant,
    Finset.card_singleton]

/-- For `3 * k + 3 ≤ m`, `starPlusMatching m k` has exactly `m` edges. -/
theorem card_edgeFinset_starPlusMatching {m k : ℕ} (hmk : 3 * k + 3 ≤ m) :
    (starPlusMatching m k).edgeFinset.card = m := by
  have hsum : ∑ v : StarPlusMatchingVert m k, (starPlusMatching m k).degree v = 2 * m := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
    simp_rw [degree_starPlusMatching_matching, degree_starPlusMatching_pendant]
    rw [degree_starPlusMatching_center hmk]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul]
    omega
  have hhand := (starPlusMatching m k).sum_degrees_eq_twice_card_edges
  omega

/-- `starPlusMatching m k` is $C_4$-free for all `m` and `k`. -/
theorem free_cycleGraph_four_starPlusMatching (m k : ℕ) :
    (cycleGraph 4).Free (starPlusMatching m k) := by
  rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]
  have hpend : ∀ j, ((starPlusMatching m k).neighborFinset (.inr (.inr j))).card ≤ 1 :=
    fun j ↦ by rw [neighborFinset_starPlusMatching_pendant, Finset.card_singleton]
  have hcm : ∀ i b,
      ((starPlusMatching m k).neighborFinset (.inl ()) ∩
        (starPlusMatching m k).neighborFinset (.inr (.inl (i, b)))).card ≤ 1 := fun i b ↦ by
    refine (Finset.card_le_card (t := {.inr (.inl (i, b + 1))}) fun w hw ↦ ?_).trans (by simp)
    rw [Finset.mem_inter, neighborFinset_starPlusMatching_matching] at hw
    rcases Finset.mem_insert.mp hw.2 with h0 | h1
    · simp [h0] at hw
    · exact h1
  intro u v huv
  rcases u with ⟨⟩ | (⟨i, b⟩ | j) <;> rcases v with ⟨⟩ | (⟨i', b'⟩ | j')
  · exact (huv rfl).elim
  · exact hcm i' b'
  · exact (Finset.card_le_card Finset.inter_subset_right).trans (hpend j')
  · rw [Finset.inter_comm]; exact hcm i b
  · refine (Finset.card_le_card (t := {.inl ()}) fun w hw ↦ ?_).trans (by simp)
    rw [Finset.mem_inter, neighborFinset_starPlusMatching_matching,
      neighborFinset_starPlusMatching_matching] at hw
    rcases Finset.mem_insert.mp hw.1 with h0 | h1
    · simp [h0]
    · rcases Finset.mem_insert.mp hw.2 with h0' | h1'
      · simp [h0']
      · exfalso
        rw [Finset.mem_singleton] at h1 h1'
        have heq := h1.symm.trans h1'
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.ext_iff] at heq
        have hb : b = b' := by have := heq.2; fin_cases b <;> fin_cases b' <;> simp_all
        exact huv (by rw [heq.1, hb])
  · exact (Finset.card_le_card Finset.inter_subset_right).trans (hpend j')
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (hpend j)
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (hpend j)
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (hpend j)

/-- For `3 * k + 3 ≤ m`, `starPlusMatching m k` contains no star $K_{1, m - k}$. -/
theorem free_starGraph_starPlusMatching {m k : ℕ} (hmk : 3 * k + 3 ≤ m) :
    (starGraph (0 : Fin (m - k + 1))).Free (starPlusMatching m k) := by
  rw [show (0 : Fin (m - k + 1)) = ⟨0, by omega⟩ from rfl,
    free_starGraph_iff_forall_degree_lt (by omega)]
  rintro (⟨⟩ | (p | j))
  · rw [degree_starPlusMatching_center hmk]
    omega
  · rw [degree_starPlusMatching_matching]
    omega
  · rw [degree_starPlusMatching_pendant]
    omega

/-- At `k = 0` and `3 ≤ m`, `starPlusMatching m 0` is isomorphic to `starPlusEdgeGraph m`. -/
theorem starPlusMatching_zero_iso_starPlusEdgeGraph {m : ℕ} (hm : 3 ≤ m) :
    Nonempty (starPlusMatching m 0 ≃g starPlusEdgeGraph m) := by
  let toF : StarPlusMatchingVert m 0 → Fin m
    | .inl () => ⟨0, by omega⟩
    | .inr (.inl (_, b)) => if b = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    | .inr (.inr j) => ⟨j.1 + 3, by omega⟩
  let invF : Fin m → StarPlusMatchingVert m 0 := fun x ↦
    if hx0 : x.1 = 0 then .inl ()
    else if hx1 : x.1 = 1 then .inr (.inl (0, 0))
    else if hx2 : x.1 = 2 then .inr (.inl (0, 1))
    else .inr (.inr ⟨x.1 - 3, by omega⟩)
  have hleft : Function.LeftInverse invF toF := by
    rintro (⟨⟩ | (⟨i, b⟩ | j))
    · simp [toF, invF]
    · fin_cases i; fin_cases b <;> simp [toF, invF]
    · simp [toF, invF]
  have hright : Function.RightInverse invF toF := by
    intro x; dsimp only [invF]
    split_ifs with hx0 hx1 hx2
    · exact Fin.ext hx0.symm
    · exact Fin.ext hx1.symm
    · exact Fin.ext hx2.symm
    · apply Fin.ext; dsimp only [toF]; omega
  let e : StarPlusMatchingVert m 0 ≃ Fin m := ⟨toF, invF, hleft, hright⟩
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change (starPlusEdgeGraph m).Adj (toF u) (toF v) ↔ (starPlusMatching m 0).Adj u v
  rcases u with ⟨⟩ | (⟨i, b⟩ | j) <;> rcases v with ⟨⟩ | (⟨i', b'⟩ | j')
  · simp [toF]
  · fin_cases i'; fin_cases b' <;>
      · simp only [toF, starPlusEdgeGraph_adj, starPlusMatching_adj, ne_eq, Fin.ext_iff]; grind
  · simp only [toF, starPlusEdgeGraph_adj, starPlusMatching_adj, ne_eq, Fin.ext_iff]
    grind
  · fin_cases i; fin_cases b <;>
      · simp only [toF, starPlusEdgeGraph_adj, starPlusMatching_adj, ne_eq, Fin.ext_iff]; grind
  · fin_cases i; fin_cases i'; fin_cases b <;> fin_cases b' <;>
      · simp only [toF, starPlusEdgeGraph_adj, starPlusMatching_adj, ne_eq, Fin.ext_iff]; grind
  · fin_cases i; fin_cases b <;>
      · simp only [toF, starPlusEdgeGraph_adj, starPlusMatching_adj, ne_eq, Fin.ext_iff]; grind
  · simp only [toF, starPlusEdgeGraph_adj, starPlusMatching_adj, ne_eq, Fin.ext_iff]; grind
  · fin_cases i'; fin_cases b' <;>
      · simp only [toF, starPlusEdgeGraph_adj, starPlusMatching_adj, ne_eq, Fin.ext_iff]; grind
  · simp only [toF, starPlusEdgeGraph_adj, starPlusMatching_adj, ne_eq, Fin.ext_iff]; grind

/-- The canonical 3-part equitable vertex partition of `StarPlusMatchingVert m k`:
`0` for the center `.inl ()`, `1` for matching vertices `.inr (.inl _)`, and `2` for pendant
vertices `.inr (.inr _)`. -/
def starPlusPartition (m k : ℕ) : StarPlusMatchingVert m k → Fin 3
  | .inl () => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- Definitional expansion of `starPlusPartition`. -/
theorem starPlusPartition_def (m k : ℕ) :
    starPlusPartition m k = fun v ↦
      match v with
      | .inl () => 0
      | .inr (.inl _) => 1
      | .inr (.inr _) => 2 := by
  unfold starPlusPartition
  rfl

/-- Evaluation of `starPlusPartition` at the central vertex `.inl ()`. -/
@[simp]
lemma starPlusPartition_inl (m k : ℕ) : starPlusPartition m k (.inl ()) = 0 := by
  rw [starPlusPartition_def]

/-- Evaluation of `starPlusPartition` at matching vertices `.inr (.inl p)`. -/
@[simp]
lemma starPlusPartition_inr_inl (m k : ℕ) (p : Fin (k + 1) × Fin 2) :
    starPlusPartition m k (.inr (.inl p)) = 1 := by
  rw [starPlusPartition_def]

/-- Evaluation of `starPlusPartition` at pendant vertices `.inr (.inr j)`. -/
@[simp]
lemma starPlusPartition_inr_inr (m k : ℕ) (j : Fin (m - 3 * k - 3)) :
    starPlusPartition m k (.inr (.inr j)) = 2 := by
  rw [starPlusPartition_def]

/-- For `3 * k + 4 ≤ m`, all three parts of `starPlusPartition m k` are nonempty. -/
theorem starPlusPartition_surjective {m k : ℕ} (hmk : 3 * k + 4 ≤ m) :
    Function.Surjective (starPlusPartition m k) := by
  intro c
  fin_cases c
  · exact ⟨.inl (), starPlusPartition_inl m k⟩
  · exact ⟨.inr (.inl (0, 0)), starPlusPartition_inr_inl m k (0, 0)⟩
  · exact ⟨.inr (.inr ⟨0, by omega⟩), starPlusPartition_inr_inr m k ⟨0, by omega⟩⟩

end StarPlusMatching

/-! ### 3. Structural Characterization Isomorphism -/

section StructuralCharacterization

/-- If `uStar` is adjacent to every other vertex in `G`, its neighborhood `A` has cardinality
`m - k - 1`, every vertex of `A` has at most one neighbor in `A`, and `G[A]` has `k + 1` edges,
then `G` is isomorphic to `starPlusMatching m k`. -/
theorem iso_starPlusMatching_of_neighborSet_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} (uStar : V) (hmk : 3 * k + 3 ≤ m)
    (hA_card : (G.neighborFinset uStar).card = m - k - 1)
    (huniv : Finset.univ = insert uStar (G.neighborFinset uStar))
    (hdegA : ∀ u ∈ G.neighborFinset uStar,
      (G.neighborFinset u ∩ G.neighborFinset uStar).card ≤ 1)
    (hedgeA : (G.induce (G.neighborFinset uStar : Set V)).edgeFinset.card = k + 1) :
    Nonempty (G ≃g starPlusMatching m k) := by
  let A : Finset V := G.neighborFinset uStar
  let H : SimpleGraph (A : Set V) := G.induce (A : Set V)
  have hH_unique : ∀ {x y z : (A : Set V)}, H.Adj x y → H.Adj x z → y = z := fun {x y z} hxy hxz ↦
    Subtype.ext <| Finset.card_le_one.mp (hdegA x.1 x.2) y.1
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hxy, y.2⟩) z.1
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 z.1).mpr hxz, z.2⟩)
  have hE_card : Fintype.card H.edgeFinset = k + 1 := by
    rw [Fintype.card_coe]; exact hedgeA
  let eE : Fin (k + 1) ≃ H.edgeFinset := (Fintype.equivFinOfCardEq hE_card).symm
  let matchVert : Fin (k + 1) × Fin 2 → (A : Set V)
    | (i, 0) => (eE i).1.out.1
    | (i, 1) => (eE i).1.out.2
  have hpair_out : ∀ i : Fin (k + 1), s(matchVert (i, 0), matchVert (i, 1)) = (eE i).1 :=
    fun i ↦ (eE i).1.out_eq
  have hadj_out : ∀ i : Fin (k + 1), H.Adj (matchVert (i, 0)) (matchVert (i, 1)) := fun i ↦ by
    have hmem : (eE i).1 ∈ H.edgeSet := H.mem_edgeFinset.mp (eE i).2
    rwa [← hpair_out i] at hmem
  have hadj_match : ∀ (i : Fin (k + 1)) (b b' : Fin 2),
      b ≠ b' → H.Adj (matchVert (i, b)) (matchVert (i, b')) := fun i b b' hne ↦ by
    fin_cases b <;> fin_cases b' <;>
      first | exact (hne rfl).elim | exact hadj_out i | exact (hadj_out i).symm
  have hmatch_inj : Function.Injective matchVert := fun ⟨i, b⟩ ⟨j, b'⟩ heq ↦ by
    have hpartner : matchVert (i, b + 1) = matchVert (j, b' + 1) :=
      hH_unique (hadj_match i b (b + 1) (by fin_cases b <;> decide))
        (heq ▸ hadj_match j b' (b' + 1) (by fin_cases b' <;> decide))
    have hsym : (eE i).1 = (eE j).1 := by
      have hi : s(matchVert (i, b), matchVert (i, b + 1)) = (eE i).1 := by
        fin_cases b <;> first | exact hpair_out i | (rw [Sym2.eq_swap]; exact hpair_out i)
      have hj : s(matchVert (j, b'), matchVert (j, b' + 1)) = (eE j).1 := by
        fin_cases b' <;> first | exact hpair_out j | (rw [Sym2.eq_swap]; exact hpair_out j)
      rw [← hi, ← hj, heq, hpartner]
    obtain rfl : i = j := eE.injective (Subtype.ext hsym)
    have hne : matchVert (i, 0) ≠ matchVert (i, 1) := (hadj_out i).ne
    fin_cases b <;> fin_cases b' <;> first | rfl | exact (hne heq).elim | exact (hne heq.symm).elim
  let M : Finset (A : Set V) := Finset.univ.image matchVert
  have hM_card : M.card = 2 * k + 2 := by
    rw [Finset.card_image_of_injective _ hmatch_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]; omega
  have hA_card' : Fintype.card (A : Set V) = m - k - 1 := (Fintype.card_coe A).trans hA_card
  have hMc_card : Fintype.card {x : (A : Set V) // x ∉ M} = m - 3 * k - 3 := by
    rw [Fintype.card_subtype_compl, hA_card', Fintype.card_coe, hM_card]; omega
  let eP : Fin (m - 3 * k - 3) ≃ {x : (A : Set V) // x ∉ M} :=
    (Fintype.equivFinOfCardEq hMc_card).symm
  have hnotAdj_Mc : ∀ {x : (A : Set V)}, x ∉ M → ∀ y : (A : Set V), ¬ H.Adj x y := by
    intro x hx y hxy
    obtain ⟨i, hi⟩ := eE.surjective ⟨s(x, y), H.mem_edgeFinset.mpr hxy⟩
    have hxmem : x ∈ (eE i).1 := congrArg Subtype.val hi ▸ Sym2.mem_mk_left x y
    rw [← hpair_out i, Sym2.mem_iff] at hxmem
    rcases hxmem with rfl | rfl <;> exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let φ : StarPlusMatchingVert m k → V
    | .inl () => uStar
    | .inr (.inl p) => (matchVert p).1
    | .inr (.inr j) => (eP j).1.1
  have hφ_inj : Function.Injective φ := by
    rintro (⟨⟩ | (p | j)) (⟨⟩ | (q | l)) heq
    · rfl
    · have h := (matchVert q).2; change uStar = (matchVert q).1 at heq; rw [← heq] at h
      exact absurd h (G.notMem_neighborFinset_self uStar)
    · have h := (eP l).1.2; change uStar = (eP l).1.1 at heq; rw [← heq] at h
      exact absurd h (G.notMem_neighborFinset_self uStar)
    · have h := (matchVert p).2; change (matchVert p).1 = uStar at heq; rw [heq] at h
      exact absurd h (G.notMem_neighborFinset_self uStar)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hmatch_inj (Subtype.ext heq))
    · exact ((eP l).2 (Subtype.ext heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p))).elim
    · have h := (eP j).1.2; change (eP j).1.1 = uStar at heq; rw [heq] at h
      exact absurd h (G.notMem_neighborFinset_self uStar)
    · exact ((eP j).2 (Subtype.ext heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ q))).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (eP.injective (Subtype.ext (Subtype.ext heq)))
  have hV_card : Fintype.card V = m - k := by
    rw [← Finset.card_univ, huniv,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self uStar), hA_card]; omega
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [card_starPlusMatchingVert hmk, hV_card]⟩
  let iso : starPlusMatching m k ≃g G :=
    { toEquiv := Equiv.ofBijective φ hφ_bij
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj (φ u) (φ v) ↔ (starPlusMatching m k).Adj u v
        rcases u with ⟨⟩ | (⟨i, b⟩ | j) <;> rcases v with ⟨⟩ | (⟨i', b'⟩ | j')
        · simp [φ]
        · simpa [φ] using (G.mem_neighborFinset uStar (matchVert (i', b')).1).mp
            (matchVert (i', b')).2
        · simpa [φ] using (G.mem_neighborFinset uStar (eP j').1.1).mp (eP j').1.2
        · exact by
            simpa [φ] using
              ((G.mem_neighborFinset uStar (matchVert (i, b)).1).mp (matchVert (i, b)).2).symm
        · change H.Adj (matchVert (i, b)) (matchVert (i', b')) ↔ i = i' ∧ b ≠ b'
          constructor
          · intro hadj
            have huniq := hH_unique hadj (hadj_match i b (b + 1) (by fin_cases b <;> decide))
            have hpair := hmatch_inj huniq
            simp only [Prod.ext_iff] at hpair
            exact ⟨hpair.1.symm, (fin_two_ne_iff_eq_add_one b b').mpr hpair.2⟩
          · rintro ⟨rfl, hne⟩; exact hadj_match i b b' hne
        · dsimp only [φ]; rw [starPlusMatching_adj, iff_false]
          exact fun hadj ↦ hnotAdj_Mc (eP j').2 (matchVert (i, b)) (G.adj_symm hadj)
        · exact by
            simpa [φ] using
              ((G.mem_neighborFinset uStar (eP j).1.1).mp (eP j).1.2).symm
        · dsimp only [φ]; rw [starPlusMatching_adj, iff_false]
          exact fun hadj ↦ hnotAdj_Mc (eP j).2 (matchVert (i', b')) hadj
        · dsimp only [φ]; rw [starPlusMatching_adj, iff_false]
          exact fun hadj ↦ hnotAdj_Mc (eP j).2 (eP j').1 hadj }
  exact ⟨iso.symm⟩

end StructuralCharacterization

/-! ### 4. Containment Helpers -/

section ContainmentHelpers

/-- In a finite $C_4$-free graph, any two distinct vertices have at most one common neighbor. -/
theorem card_inter_neighborFinset_le_one_of_free_cycleGraph_four {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (cycleGraph 4).Free G) {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
  free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hfree huv

/-- For `1 ≤ r`, a finite graph contains a star $K_{1, r}$ (`starGraph (0 : Fin (r + 1))`) if and
only if it has a vertex of degree at least `r`. -/
theorem not_free_starGraph_iff_exists_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) :
    ¬ (starGraph (0 : Fin (r + 1))).Free G ↔ ∃ v : V, r ≤ G.degree v := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa [not_lt] using
    (free_starGraph_iff_forall_degree_lt (G := G) (r := (r' + 1) + 1) (by omega)).not

end ContainmentHelpers

end Papers.arxiv_2601_17726

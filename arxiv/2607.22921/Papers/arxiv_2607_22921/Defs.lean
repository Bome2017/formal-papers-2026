module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Brignall, "Hereditary pattern-free
   classes are not always 2-wqo", arXiv:2607.22921 (v1), https://arxiv.org/abs/2607.22921v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.Pattern
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Cover

/-!
# Definitions for the Widdershins Graph $W_\infty$, Its Age, and Linear Order

Core definitions and foundational API for the countably infinite Widdershins graph $W_\infty$,
its hereditary age $\mathcal{C} = \mathrm{Age}(W_\infty)$, and the canonical linear order
$v_1 \prec u_1 \prec v_2 \prec u_2 \prec \cdots$ (`arXiv:2607.22921v1`, Sections 1–2):

1. **Vertex set $U \cup V$ and bipartition**: `Papers.arxiv_2607_22921.WiddershinsVertex` with
   parts `uSet` and `vSet`, disjointness, union coverage, countability, and infiniteness.
2. **The graph $W_\infty$ and its age $\mathcal{C} = \mathrm{Age}(W_\infty)$**:
   `widdershinsAdj`, `widdershinsGraph`, decidable adjacency, independent set `uSet`, clique
   `vSet`, and `widdershinsClass` with pattern-freeness reduction to `widdershinsGraph`.
3. **Linear order $v_1 \prec u_1 \prec v_2 \prec u_2 \prec \cdots$**: rank bijection
   `WiddershinsVertex.rankOrderIso`, `LinearOrder`, covering relation `· ⋖ ·`, and opposite-part
   characterization of consecutive vertices.

## Main declarations

- **Vertices & parts**: `Papers.arxiv_2607_22921.WiddershinsVertex`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.u_injective`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.v_injective`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.uSet`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.vSet`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.disjoint_uSet_vSet`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.uSet_union_vSet`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.infinite_uSet`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.infinite_vSet`.
- **Graph $W_\infty$ and age $\mathcal{C}$**: `Papers.arxiv_2607_22921.widdershinsAdj`,
  `Papers.arxiv_2607_22921.widdershinsGraph`,
  `Papers.arxiv_2607_22921.isIndepSet_widdershinsGraph_uSet`,
  `Papers.arxiv_2607_22921.isClique_widdershinsGraph_vSet`,
  `Papers.arxiv_2607_22921.subsingleton_inter_uSet_of_isClique`,
  `Papers.arxiv_2607_22921.subsingleton_inter_vSet_of_isIndepSet`,
  `Papers.arxiv_2607_22921.widdershinsClass`,
  `Papers.arxiv_2607_22921.widdershinsClass_iff_exists_finite_induce_iso`,
  `Papers.arxiv_2607_22921.isGraphClass_widdershinsClass`,
  `Papers.arxiv_2607_22921.isHereditaryGraphClass_widdershinsClass`,
  `Papers.arxiv_2607_22921.widdershinsClass_isPatternFreeAt_iff`,
  `Papers.arxiv_2607_22921.widdershinsClass_isPatternFree_iff`.
- **Linear order**: `Papers.arxiv_2607_22921.WiddershinsVertex.rank`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.ofRank`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.instLinearOrder`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.rankOrderIso`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.covBy_iff_rank_eq_add_one`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.covBy_iff_cases`,
  `Papers.arxiv_2607_22921.WiddershinsVertex.not_same_part_of_covBy`.

## Source correspondence

Corresponds to `2wqo-pattern.tex` (`arXiv:2607.22921v1`):
- Lines 176–185 ($W_\infty$, $U$, $V$, $\mathcal{C} = \mathrm{Age}(W_\infty)$) and
  `\label{fig:widdershins-graph}` (lines 189–224): `WiddershinsVertex`, `widdershinsGraph`,
  `isIndepSet_widdershinsGraph_uSet`, `isClique_widdershinsGraph_vSet`, `widdershinsClass`.
- Lines 280–283 (linear order $\prec$): `WiddershinsVertex.instLinearOrder`,
  `WiddershinsVertex.covBy_iff_cases`, `WiddershinsVertex.not_same_part_of_covBy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_22921

open SimpleGraph

/-! ### 1. Vertex Set and Parts $U, V$ -/

/-- The countably infinite vertex set $U \cup V$ of the Widdershins graph $W_\infty$,
partitioned into $U = \{u_i \mid i \in \mathbb{N}^+\}$ and
$V = \{v_i \mid i \in \mathbb{N}^+\}$. -/
inductive WiddershinsVertex : Type
  /-- The vertex $u_i \in U$ indexed by `i : ℕ+`. -/
  | u (i : ℕ+)
  /-- The vertex $v_i \in V$ indexed by `i : ℕ+`. -/
  | v (i : ℕ+)
  deriving DecidableEq

namespace WiddershinsVertex

section VerticesAndParts

/-- The constructor `WiddershinsVertex.u` is injective. -/
theorem u_injective : Function.Injective u := fun _ _ h ↦ by cases h; rfl

/-- The constructor `WiddershinsVertex.v` is injective. -/
theorem v_injective : Function.Injective v := fun _ _ h ↦ by cases h; rfl

@[simp]
lemma u_ne_v (i j : ℕ+) : u i ≠ v j := fun h ↦ by cases h

@[simp]
lemma v_ne_u (i j : ℕ+) : v i ≠ u j := fun h ↦ by cases h

/-- The independent part $U = \{u_i \mid i \in \mathbb{N}^+\} \subseteq V(W_\infty)$. -/
def uSet : Set WiddershinsVertex := Set.range u

/-- Definitional unfolding of `WiddershinsVertex.uSet`. -/
lemma uSet_def : uSet = Set.range u := rfl

/-- The clique part $V = \{v_i \mid i \in \mathbb{N}^+\} \subseteq V(W_\infty)$. -/
def vSet : Set WiddershinsVertex := Set.range v

/-- Definitional unfolding of `WiddershinsVertex.vSet`. -/
lemma vSet_def : vSet = Set.range v := rfl

@[simp, grind .]
lemma u_mem_uSet (i : ℕ+) : u i ∈ uSet := ⟨i, rfl⟩

@[simp, grind .]
lemma v_notMem_uSet (i : ℕ+) : v i ∉ uSet := by
  rintro ⟨j, hj⟩
  cases hj

@[simp, grind .]
lemma v_mem_vSet (i : ℕ+) : v i ∈ vSet := ⟨i, rfl⟩

@[simp, grind .]
lemma u_notMem_vSet (i : ℕ+) : u i ∉ vSet := by
  rintro ⟨j, hj⟩
  cases hj

/-- Membership characterization for the part `uSet`. -/
lemma mem_uSet_iff (x : WiddershinsVertex) : x ∈ uSet ↔ ∃ i : ℕ+, x = u i := by
  simp [uSet_def, eq_comm]

/-- Membership characterization for the part `vSet`. -/
lemma mem_vSet_iff (x : WiddershinsVertex) : x ∈ vSet ↔ ∃ i : ℕ+, x = v i := by
  simp [vSet_def, eq_comm]

/-- Every Widdershins vertex lies in `uSet` or `vSet`. -/
lemma mem_uSet_or_mem_vSet (x : WiddershinsVertex) : x ∈ uSet ∨ x ∈ vSet := by
  cases x with
  | u i => exact Or.inl (u_mem_uSet i)
  | v i => exact Or.inr (v_mem_vSet i)

/-- A vertex lies in `vSet` if and only if it does not lie in `uSet`. -/
lemma mem_vSet_iff_notMem_uSet (x : WiddershinsVertex) : x ∈ vSet ↔ x ∉ uSet := by
  cases x <;> simp

/-- A vertex lies in `uSet` if and only if it does not lie in `vSet`. -/
lemma mem_uSet_iff_notMem_vSet (x : WiddershinsVertex) : x ∈ uSet ↔ x ∉ vSet := by
  cases x <;> simp

/-- The parts `uSet` and `vSet` are disjoint. -/
theorem disjoint_uSet_vSet : Disjoint uSet vSet :=
  Set.disjoint_left.mpr fun x hx ↦ (mem_uSet_iff_notMem_vSet x).mp hx

/-- The parts `uSet` and `vSet` cover `Set.univ`. -/
theorem uSet_union_vSet : uSet ∪ vSet = Set.univ :=
  Set.eq_univ_iff_forall.mpr mem_uSet_or_mem_vSet

/-- The part `uSet` is infinite. -/
theorem infinite_uSet : uSet.Infinite :=
  Set.infinite_range_of_injective u_injective

/-- The part `vSet` is infinite. -/
theorem infinite_vSet : vSet.Infinite :=
  Set.infinite_range_of_injective v_injective

/-- `WiddershinsVertex` is countable via embedding into `ℕ+ ⊕ ℕ+`. -/
instance instCountable : Countable WiddershinsVertex :=
  Function.Injective.countable
    (f := fun x : WiddershinsVertex ↦ match x with | .u i => Sum.inl i | .v i => Sum.inr i)
    fun x y h ↦ by
      cases x <;> cases y <;> cases h <;> rfl

/-- `WiddershinsVertex` is infinite. -/
instance instInfinite : Infinite WiddershinsVertex :=
  Infinite.of_injective (fun n : ℕ ↦ u ⟨n + 1, Nat.succ_pos n⟩) fun m n h ↦ by
    have hinj := u_injective h
    exact Nat.succ.inj (congrArg PNat.val hinj)

end VerticesAndParts

end WiddershinsVertex

/-! ### 2. The Countably Infinite Graph $W_\infty$ and Its Age $\mathcal{C}$ -/

section GraphAndAge

/-- Adjacency predicate of the Widdershins graph $W_\infty$: `uSet` is independent, `vSet` is a
clique, and `u i` is adjacent to `v j` if and only if `i = j` or `i ≤ j - 2`. -/
def widdershinsAdj : WiddershinsVertex → WiddershinsVertex → Prop
  | .u _, .u _ => False
  | .v i, .v j => i ≠ j
  | .u i, .v j => (i : ℤ) = (j : ℤ) ∨ (i : ℤ) ≤ (j : ℤ) - 2
  | .v j, .u i => (i : ℤ) = (j : ℤ) ∨ (i : ℤ) ≤ (j : ℤ) - 2

/-- The countably infinite Widdershins graph $W_\infty$ on `WiddershinsVertex`. -/
def widdershinsGraph : SimpleGraph WiddershinsVertex where
  Adj := widdershinsAdj
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | u i => exact h
    | v i => exact h rfl⟩

/-- Computable decidable adjacency instance for `widdershinsGraph`. -/
instance instDecidableRelWiddershinsGraphAdj : DecidableRel widdershinsGraph.Adj := fun x y ↦
  match x, y with
  | .u _, .u _ => isFalse id
  | .v i, .v j => inferInstanceAs (Decidable (i ≠ j))
  | .u i, .v j => inferInstanceAs (Decidable ((i : ℤ) = (j : ℤ) ∨ (i : ℤ) ≤ (j : ℤ) - 2))
  | .v j, .u i => inferInstanceAs (Decidable ((i : ℤ) = (j : ℤ) ∨ (i : ℤ) ≤ (j : ℤ) - 2))

@[simp, grind .]
lemma widdershinsGraph_adj_u_u (i j : ℕ+) : ¬ widdershinsGraph.Adj (.u i) (.u j) :=
  id

@[simp, grind =]
lemma widdershinsGraph_adj_v_v (i j : ℕ+) : widdershinsGraph.Adj (.v i) (.v j) ↔ i ≠ j :=
  Iff.rfl

@[simp, grind =]
lemma widdershinsGraph_adj_u_v (i j : ℕ+) :
    widdershinsGraph.Adj (.u i) (.v j) ↔ (i : ℤ) = (j : ℤ) ∨ (i : ℤ) ≤ (j : ℤ) - 2 :=
  Iff.rfl

@[simp, grind =]
lemma widdershinsGraph_adj_v_u (j i : ℕ+) :
    widdershinsGraph.Adj (.v j) (.u i) ↔ (i : ℤ) = (j : ℤ) ∨ (i : ℤ) ≤ (j : ℤ) - 2 :=
  Iff.rfl

/-- Natural-number characterization of adjacency between `u i` and `v j` in `widdershinsGraph`. -/
lemma widdershinsGraph_adj_u_v_iff_nat (i j : ℕ+) :
    widdershinsGraph.Adj (.u i) (.v j) ↔ i = j ∨ (i : ℕ) + 2 ≤ (j : ℕ) := by
  rw [widdershinsGraph_adj_u_v]
  constructor
  · rintro (h | h)
    · exact Or.inl (PNat.coe_inj.mp (Int.ofNat.inj h))
    · exact Or.inr (by omega)
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (by omega)

/-- Natural-number characterization of adjacency between `v j` and `u i` in `widdershinsGraph`. -/
lemma widdershinsGraph_adj_v_u_iff_nat (j i : ℕ+) :
    widdershinsGraph.Adj (.v j) (.u i) ↔ i = j ∨ (i : ℕ) + 2 ≤ (j : ℕ) := by
  rw [adj_comm]
  exact widdershinsGraph_adj_u_v_iff_nat i j

/-- The part `WiddershinsVertex.uSet` is an independent set in `widdershinsGraph`. -/
theorem isIndepSet_widdershinsGraph_uSet : widdershinsGraph.IsIndepSet WiddershinsVertex.uSet := by
  intro x hx y hy _ hadj
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact widdershinsGraph_adj_u_u i j hadj

/-- The part `WiddershinsVertex.vSet` is a clique in `widdershinsGraph`. -/
theorem isClique_widdershinsGraph_vSet : widdershinsGraph.IsClique WiddershinsVertex.vSet := by
  intro x hx y hy hne
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact (widdershinsGraph_adj_v_v i j).mpr fun h ↦ hne (congrArg WiddershinsVertex.v h)

/-- Any clique in `widdershinsGraph` meets `WiddershinsVertex.uSet` in at most one vertex. -/
theorem subsingleton_inter_uSet_of_isClique {S : Set WiddershinsVertex}
    (hS : widdershinsGraph.IsClique S) : (S ∩ WiddershinsVertex.uSet).Subsingleton := by
  intro x ⟨hxS, hxU⟩ y ⟨hyS, hyU⟩
  by_contra hne
  exact isIndepSet_widdershinsGraph_uSet hxU hyU hne (hS hxS hyS hne)

/-- Any independent set in `widdershinsGraph` meets `WiddershinsVertex.vSet` in at most one
vertex. -/
theorem subsingleton_inter_vSet_of_isIndepSet {S : Set WiddershinsVertex}
    (hS : widdershinsGraph.IsIndepSet S) : (S ∩ WiddershinsVertex.vSet).Subsingleton := by
  intro x ⟨hxS, hxV⟩ y ⟨hyS, hyV⟩
  by_contra hne
  exact hS hxS hyS hne (isClique_widdershinsGraph_vSet hxV hyV hne)

/-- The hereditary graph class $\mathcal{C} = \mathrm{Age}(W_\infty)$ of all finite graphs
isomorphic to induced subgraphs of `widdershinsGraph`. -/
def widdershinsClass : GraphClass := widdershinsGraph.age

/-- Definitional unfolding of `widdershinsClass`. -/
lemma widdershinsClass_def : widdershinsClass = widdershinsGraph.age := rfl

@[simp, grind =]
lemma widdershinsClass_apply {V : Type} (H : SimpleGraph V) :
    widdershinsClass H ↔ Finite V ∧ (H ⊴ widdershinsGraph) := by
  rw [widdershinsClass_def, age_apply]

/-- A graph `H` belongs to `widdershinsClass` if and only if it is isomorphic to the subgraph of
`widdershinsGraph` induced on some finite subset of `WiddershinsVertex`. -/
theorem widdershinsClass_iff_exists_finite_induce_iso {V : Type} (H : SimpleGraph V) :
    widdershinsClass H ↔
      ∃ s : Set WiddershinsVertex, s.Finite ∧ Nonempty (H ≃g widdershinsGraph.induce s) := by
  rw [widdershinsClass_def, age_iff_exists_finite_induce_iso]

/-- `widdershinsClass` is closed under graph isomorphism. -/
theorem isGraphClass_widdershinsClass : IsGraphClass widdershinsClass := by
  rw [widdershinsClass_def]
  exact isGraphClass_age widdershinsGraph

/-- `widdershinsClass` is a hereditary graph class. -/
theorem isHereditaryGraphClass_widdershinsClass : IsHereditaryGraphClass widdershinsClass := by
  rw [widdershinsClass_def]
  exact isHereditaryGraphClass_age widdershinsGraph

/-- `widdershinsClass` is `(m, r)`-pattern-free if and only if `widdershinsGraph` is
`(m, r)`-pattern-free. -/
@[grind =]
theorem widdershinsClass_isPatternFreeAt_iff (m r : ℕ) :
    widdershinsClass.IsPatternFreeAt m r ↔ widdershinsGraph.IsPatternFreeAt m r := by
  rw [widdershinsClass_def, age_isPatternFreeAt_iff]

/-- `widdershinsClass` is pattern-free if and only if `widdershinsGraph` is pattern-free. -/
@[grind =]
theorem widdershinsClass_isPatternFree_iff :
    widdershinsClass.IsPatternFree ↔ widdershinsGraph.IsPatternFree := by
  rw [widdershinsClass_def, age_isPatternFree_iff]

end GraphAndAge

/-! ### 3. Linear Order $\prec$ and Covering Relation -/

namespace WiddershinsVertex

section LinearOrder

/-- Position of a vertex in the canonical order $v_1 \prec u_1 \prec v_2 \prec u_2 \prec \cdots$. -/
def rank : WiddershinsVertex → ℕ
  | .v i => 2 * ((i : ℕ) - 1)
  | .u i => 2 * ((i : ℕ) - 1) + 1

@[simp]
lemma rank_v (i : ℕ+) : rank (v i) = 2 * ((i : ℕ) - 1) := rfl

@[simp]
lemma rank_u (i : ℕ+) : rank (u i) = 2 * ((i : ℕ) - 1) + 1 := rfl

/-- The inverse of `WiddershinsVertex.rank`, sending `n : ℕ` to the `n`-th vertex in
$v_1 \prec u_1 \prec v_2 \prec u_2 \prec \cdots$. -/
def ofRank (n : ℕ) : WiddershinsVertex :=
  if n % 2 = 0 then .v (n / 2).succPNat else .u (n / 2).succPNat

@[simp]
lemma ofRank_rank (x : WiddershinsVertex) : ofRank x.rank = x := by
  cases x with
  | u i =>
    have hi : 1 ≤ (i : ℕ) := i.pos
    dsimp only [rank_u, ofRank]
    split_ifs with h
    · omega
    · congr 1
      apply PNat.coe_inj.mp
      rw [Nat.succPNat_coe]
      omega
  | v i =>
    have hi : 1 ≤ (i : ℕ) := i.pos
    dsimp only [rank_v, ofRank]
    split_ifs with h
    · congr 1
      apply PNat.coe_inj.mp
      rw [Nat.succPNat_coe]
      omega
    · omega

@[simp]
lemma rank_ofRank (n : ℕ) : (ofRank n).rank = n := by
  dsimp only [ofRank]
  split_ifs with h
  · rw [rank_v, Nat.succPNat_coe]
    omega
  · rw [rank_u, Nat.succPNat_coe]
    omega

/-- `WiddershinsVertex.rank` is injective. -/
theorem rank_injective : Function.Injective rank :=
  Function.LeftInverse.injective ofRank_rank

/-- A vertex belongs to `vSet` if and only if its rank is even. -/
lemma mem_vSet_iff_rank_mod_two {x : WiddershinsVertex} : x ∈ vSet ↔ x.rank % 2 = 0 := by
  cases x with
  | u i => simp
  | v i => simp

/-- A vertex belongs to `uSet` if and only if its rank is odd. -/
lemma mem_uSet_iff_rank_mod_two {x : WiddershinsVertex} : x ∈ uSet ↔ x.rank % 2 = 1 := by
  cases x with
  | u i => simp
  | v i => simp

/-- Canonical linear order $v_1 \prec u_1 \prec v_2 \prec u_2 \prec \cdots$ on
`WiddershinsVertex`, lifted from `ℕ` via `WiddershinsVertex.rank`. -/
instance instLinearOrder : LinearOrder WiddershinsVertex :=
  LinearOrder.lift' rank rank_injective

/-- Characterization of `≤` on `WiddershinsVertex` via `rank`. -/
lemma le_iff_rank_le {x y : WiddershinsVertex} : x ≤ y ↔ x.rank ≤ y.rank :=
  Iff.rfl

/-- Characterization of `<` on `WiddershinsVertex` via `rank`. -/
lemma lt_iff_rank_lt {x y : WiddershinsVertex} : x < y ↔ x.rank < y.rank :=
  Iff.rfl

/-- Order isomorphism between `WiddershinsVertex` and `ℕ` realized by `rank` and `ofRank`. -/
def rankOrderIso : WiddershinsVertex ≃o ℕ where
  toFun := rank
  invFun := ofRank
  left_inv := ofRank_rank
  right_inv := rank_ofRank
  map_rel_iff' := Iff.rfl

@[simp]
lemma rankOrderIso_apply (x : WiddershinsVertex) : rankOrderIso x = x.rank := rfl

@[simp]
lemma rankOrderIso_symm_apply (n : ℕ) : rankOrderIso.symm n = ofRank n := rfl

/-- For every `i : ℕ+`, `v i < u i`. -/
lemma v_lt_u_self (i : ℕ+) : v i < u i := by
  rw [lt_iff_rank_lt, rank_v, rank_u]
  omega

/-- For every `i : ℕ+`, `u i < v (i + 1)`. -/
lemma u_lt_v_add_one (i : ℕ+) : u i < v (i + 1) := by
  rw [lt_iff_rank_lt, rank_u, rank_v]
  have hi : 1 ≤ (i : ℕ) := i.pos
  have hadd : ((i + 1 : ℕ+) : ℕ) = (i : ℕ) + 1 := rfl
  omega

@[simp]
lemma v_lt_v_iff {i j : ℕ+} : v i < v j ↔ i < j := by
  rw [lt_iff_rank_lt, rank_v, rank_v, ← PNat.coe_lt_coe]
  have hi : 1 ≤ (i : ℕ) := i.pos
  have hj : 1 ≤ (j : ℕ) := j.pos
  omega

@[simp]
lemma u_lt_u_iff {i j : ℕ+} : u i < u j ↔ i < j := by
  rw [lt_iff_rank_lt, rank_u, rank_u, ← PNat.coe_lt_coe]
  have hi : 1 ≤ (i : ℕ) := i.pos
  have hj : 1 ≤ (j : ℕ) := j.pos
  omega

@[simp]
lemma v_lt_u_iff {i j : ℕ+} : v i < u j ↔ i ≤ j := by
  rw [lt_iff_rank_lt, rank_v, rank_u, ← PNat.coe_le_coe]
  have hi : 1 ≤ (i : ℕ) := i.pos
  have hj : 1 ≤ (j : ℕ) := j.pos
  omega

@[simp]
lemma u_lt_v_iff {i j : ℕ+} : u i < v j ↔ i < j := by
  rw [lt_iff_rank_lt, rank_u, rank_v, ← PNat.coe_lt_coe]
  have hi : 1 ≤ (i : ℕ) := i.pos
  have hj : 1 ≤ (j : ℕ) := j.pos
  omega

/-- Two vertices `x, y` are consecutive in $\prec$ (`x ⋖ y`) if and only if
`y.rank = x.rank + 1`. -/
theorem covBy_iff_rank_eq_add_one {x y : WiddershinsVertex} : x ⋖ y ↔ y.rank = x.rank + 1 := by
  constructor
  · intro h
    have hlt : x.rank < y.rank := h.1
    by_contra hne
    have hgt : x.rank + 1 < y.rank := by omega
    refine h.2 (c := ofRank (x.rank + 1)) ?_ ?_
    · rw [lt_iff_rank_lt, rank_ofRank]
      omega
    · rw [lt_iff_rank_lt, rank_ofRank]
      exact hgt
  · intro h
    refine ⟨(lt_iff_rank_lt).mpr (by omega), fun z hxz hzy ↦ ?_⟩
    rw [lt_iff_rank_lt] at hxz hzy
    omega

/-- Computable decidable covering instance for `(· ⋖ ·)` on `WiddershinsVertex`. -/
instance instDecidableRelCovBy :
    DecidableRel ((· ⋖ ·) : WiddershinsVertex → WiddershinsVertex → Prop) :=
  fun x y ↦ decidable_of_iff (y.rank = x.rank + 1) covBy_iff_rank_eq_add_one.symm

/-- Case characterization of consecutive vertices `x ⋖ y` in
$v_1 \prec u_1 \prec v_2 \prec u_2 \prec \cdots$. -/
theorem covBy_iff_cases {x y : WiddershinsVertex} :
    x ⋖ y ↔ (∃ i : ℕ+, x = v i ∧ y = u i) ∨ (∃ i : ℕ+, x = u i ∧ y = v (i + 1)) := by
  rw [covBy_iff_rank_eq_add_one]
  constructor
  · intro h
    cases x with
    | v i =>
      cases y with
      | v j =>
        simp only [rank_v] at h
        omega
      | u j =>
        simp only [rank_u, rank_v] at h
        have hi : 1 ≤ (i : ℕ) := i.pos
        have hj : 1 ≤ (j : ℕ) := j.pos
        have hij : i = j := PNat.coe_inj.mp (by omega)
        exact Or.inl ⟨i, rfl, congrArg u hij.symm⟩
    | u i =>
      cases y with
      | u j =>
        simp only [rank_u] at h
        omega
      | v j =>
        simp only [rank_v, rank_u] at h
        have hi : 1 ≤ (i : ℕ) := i.pos
        have hj : 1 ≤ (j : ℕ) := j.pos
        have hij : i + 1 = j := PNat.coe_inj.mp (by change (i : ℕ) + 1 = (j : ℕ); omega)
        exact Or.inr ⟨i, rfl, congrArg v hij.symm⟩
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · simp
    · simp only [rank_v, rank_u]
      have hi : 1 ≤ (i : ℕ) := i.pos
      have hadd : ((i + 1 : ℕ+) : ℕ) = (i : ℕ) + 1 := rfl
      omega

/-- Consecutive vertices `x ⋖ y` in $\prec$ always lie in opposite parts `uSet` and `vSet`. -/
theorem not_same_part_of_covBy {x y : WiddershinsVertex} (h : x ⋖ y) :
    (x ∈ uSet ↔ y ∈ vSet) ∧ (x ∈ vSet ↔ y ∈ uSet) := by
  rw [covBy_iff_cases] at h
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> simp

end LinearOrder

end WiddershinsVertex

end Papers.arxiv_2607_22921

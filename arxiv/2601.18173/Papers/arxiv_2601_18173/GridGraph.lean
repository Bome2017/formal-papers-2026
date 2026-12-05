module

public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Grid Graphs of Permutations

Formalization of Sections 1–2 (Preliminaries) and Section 3 recall (Catalan decomposition) of
N. B. Huamaní, *Vertex degrees in grid graphs associated with 213-avoiding permutations*
(`arXiv:2601.18173v1`): grid graphs of permutations built on `Combinatorics.Grid.polyominoGraph`,
vertex and vertical/horizontal edge counts, local degree criteria by level, internal degree-$4$
and degree-$1$ characterizations, degree-count sums, reversal isomorphism, the
`Av_n(213) ↔ Av_n(312)` transfer, and the Section 3 Catalan block decomposition recalled from
`PaperLib.Combinatorics.PermutationPattern.Catalan`.

## Main declarations

- `gridVertexFinset`, `gridGraph`, `gridVertex`, `isPolyomino_gridVertexFinset`,
  `card_gridVertexFinset`: the grid vertex set `{(i, j) | 1 ≤ i ≤ n, 1 ≤ j ≤ π_i}` (indexed via
  `Fin n`), induced grid graph on `Combinatorics.Grid.polyominoGraph`, polyomino connectedness
  for `n ≥ 1`, and cardinality `\binom{n + 1}{2}`.
- `horizEdges`, `vertEdgeFinset`, `horizEdgeFinset`, `card_vertEdgeFinset`,
  `card_horizEdgeFinset`, `card_edgeFinset_gridGraph`, `sum_degrees_gridGraph`: vertical and
  horizontal edge decomposition, edge counts `\binom{n}{2}` and `H(π)`, and degree-sum identity.
- `degree_gridVertex_internal`, `degree_gridVertex_zero`, `degree_gridVertex_last`,
  `degree_gridGraph_mem_Icc`, `deg4TripleCount`, `card_col_deg4_eq`,
  `degree_top_internal_eq_one_iff`, `degree_non_top_internal_ge_two`: local degree-by-level
  formulas, degree bounds `{1, 2, 3, 4}` for `n ≥ 2`, internal column degree-$4$ counts, and
  internal degree-$1$ peak characterizations.
- `degCount`, `sum_degCount_eq_card`, `sum_mul_degCount_eq_sum_degrees`, `gridGraphReversalIso`,
  `degCount_mul_revPerm`, `horizEdges_mul_revPerm`, `avoidsPattern213Equiv312`,
  `sum_avoidsPattern_perm312_eq_perm213`: degree counts, reversal graph isomorphism, reversal
  invariance of `degCount` and `horizEdges`, and bijection/sum transfer between `Av_n(213)` and
  `Av_n(312)`.
- `decomp213_lt`, `decomp213_splitGlueCast_iff`, `lem_decomp213`, `card_avoids213_eq_catalan`:
  Section 3 recall of the Catalan block decomposition around the minimum entry `0` and
  enumeration `|Av_n(213)| = C_n` from `PaperLib.Combinatorics.PermutationPattern.Catalan`.

## Source correspondence

Sections 1–3 of `sample-dmtcs-episciences.tex`:
- Section 1 & Section 2.1: `gridVertexFinset`, `gridGraph`, `gridVertex`, `horizEdges`,
  `vertEdgeFinset`, `horizEdgeFinset`, `card_gridVertexFinset`, `card_vertEdgeFinset`,
  `card_horizEdgeFinset`, `card_edgeFinset_gridGraph`, `sum_degrees_gridGraph`,
  `isPolyomino_gridVertexFinset`, `degree_gridGraph_mem_Icc`.
- Section 2.2: `degree_gridVertex_internal`,
  `degree_gridVertex_zero`, `degree_gridVertex_last`, `deg4TripleCount`,
  `deg4TripleCount_int_eq`, `card_col_deg4_eq`, `degree_top_internal_eq_one_iff`,
  `degree_non_top_internal_ge_two`.
- Section 2.3: `degCount`,
  `sum_degCount_eq_card`, `sum_mul_degCount_eq_sum_degrees`, `gridGraphReversalIso`,
  `degCount_mul_revPerm`, `horizEdges_mul_revPerm`, `avoidsPattern213Equiv312`,
  `sum_avoidsPattern_perm312_eq_perm213`, `sum_avoidsPattern_perm312_degCount`,
  `sum_avoidsPattern_perm312_horizEdges`.
- Section 3:
  `decomp213_lt`, `decomp213_splitGlueCast_iff`, `lem_decomp213`, `card_avoids213_eq_catalan`
  (recalled from `PaperLib.Combinatorics.PermutationPattern.Catalan`).

## Formalization Notes

None (in the boundary criteria for the first and last columns, we explicitly include the
implicit hypothesis `2 ≤ n` so both adjacent boundary columns exist).
-/

@[expose] public section

namespace Papers.arxiv_2601_18173

open Equiv (Perm)
open Equiv.Perm

section GridGraph

/-- The finite set of lattice cells `{(i + 1, s) | i : Fin n, 1 ≤ s ≤ (π i).val + 1}` forming
the vertex set of the grid graph associated with `π : Perm (Fin n)`. -/
def gridVertexFinset {n : ℕ} (π : Perm (Fin n)) : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion fun i : Fin n ↦
    (Finset.Icc (1 : ℤ) ((π i).val + 1 : ℤ)).image fun s ↦ ((i.val : ℤ) + 1, s)

/-- Definitional unfolding of `Papers.arxiv_2601_18173.gridVertexFinset`. -/
lemma gridVertexFinset_def {n : ℕ} (π : Perm (Fin n)) :
    gridVertexFinset π =
      Finset.univ.biUnion fun i : Fin n ↦
        (Finset.Icc (1 : ℤ) ((π i).val + 1 : ℤ)).image fun s ↦ ((i.val : ℤ) + 1, s) := rfl

/-- Membership characterization for `Papers.arxiv_2601_18173.gridVertexFinset`. -/
@[simp, grind =] lemma mem_gridVertexFinset {n : ℕ} {π : Perm (Fin n)} {v : ℤ × ℤ} :
    v ∈ gridVertexFinset π ↔
      ∃ i : Fin n, v.1 = (i.val : ℤ) + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ (π i).val + 1 := by
  simp only [gridVertexFinset_def, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
    Finset.mem_Icc, true_and, Prod.ext_iff]
  constructor
  · rintro ⟨i, s, ⟨hs1, hs2⟩, hi, hs⟩
    exact ⟨i, hi.symm, hs ▸ hs1, hs ▸ hs2⟩
  · rintro ⟨i, hv1, hv2a, hv2b⟩
    exact ⟨i, v.2, ⟨hv2a, hv2b⟩, hv1.symm, rfl⟩

/-- Column-indexed membership characterization for
`Papers.arxiv_2601_18173.gridVertexFinset`. -/
lemma mk_mem_gridVertexFinset {n : ℕ} {π : Perm (Fin n)} {i : Fin n} {s : ℤ} :
    ((i.val : ℤ) + 1, s) ∈ gridVertexFinset π ↔ 1 ≤ s ∧ s ≤ (π i).val + 1 := by
  rw [mem_gridVertexFinset]
  constructor
  · rintro ⟨j, hj, hs1, hs2⟩
    have hij : i = j := Fin.ext (by omega)
    subst hij
    exact ⟨hs1, hs2⟩
  · intro ⟨hs1, hs2⟩
    exact ⟨i, rfl, hs1, hs2⟩

/-- The cardinality of `Papers.arxiv_2601_18173.gridVertexFinset` equals the sum of column
heights `∑ i : Fin n, ((π i).val + 1)`. -/
theorem card_gridVertexFinset_eq_sum {n : ℕ} (π : Perm (Fin n)) :
    (gridVertexFinset π).card = ∑ i : Fin n, ((π i).val + 1) := by
  rw [gridVertexFinset_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Int.card_Icc]
    omega
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
    rcases Finset.mem_image.mp hvi with ⟨_, _, hvi'⟩
    rcases Finset.mem_image.mp hvj with ⟨_, _, hvj'⟩
    have h1 : (i.val : ℤ) + 1 = (j.val : ℤ) + 1 :=
      (congrArg Prod.fst hvi').trans (congrArg Prod.fst hvj').symm
    exact hij (Fin.ext (by omega))

/-- The total number of vertices in the grid graph of `π : Perm (Fin n)` equals `\binom{n + 1}{2}`.
-/
theorem card_gridVertexFinset {n : ℕ} (π : Perm (Fin n)) :
    (gridVertexFinset π).card = Nat.choose (n + 1) 2 := by
  rw [card_gridVertexFinset_eq_sum]
  have hperm : ∑ i : Fin n, ((π i).val + 1) = ∑ j : Fin n, (j.val + 1) :=
    Fintype.sum_equiv π (fun i ↦ (π i).val + 1) (fun j ↦ j.val + 1) fun _ ↦ rfl
  rw [hperm, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j + 1) n, Finset.sum_add_distrib,
    Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    Nat.choose_two_right]
  have hmul : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have hev : Even ((m + 1) * m) := Nat.even_mul_pred_self (m + 1)
      obtain ⟨k, hk⟩ := hev
      have h1 : (m + 1) * m = 2 * k := by omega
      have h2 : (m + 2) * (m + 1) = 2 * (k + m + 1) := by linarith
      rw [Nat.add_sub_cancel, h1, h2]; omega
  rw [hmul, Nat.add_sub_cancel]

/-- The total number of vertices in the grid graph of `π : Perm (Fin n)` equals `n * (n + 1) / 2`.
-/
theorem card_gridVertexFinset_eq_mul_div {n : ℕ} (π : Perm (Fin n)) :
    (gridVertexFinset π).card = n * (n + 1) / 2 := by
  rw [card_gridVertexFinset, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Construct a vertex of `Papers.arxiv_2601_18173.gridVertexFinset` from column `i : Fin n`
and level `s : ℕ` satisfying `1 ≤ s ≤ (π i).val + 1`. -/
def gridVertex {n : ℕ} (π : Perm (Fin n)) (i : Fin n) (s : ℕ)
    (hs1 : 1 ≤ s) (hs2 : s ≤ (π i).val + 1) : gridVertexFinset π :=
  ⟨((i.val : ℤ) + 1, (s : ℤ)), mk_mem_gridVertexFinset.mpr ⟨by omega, by omega⟩⟩

/-- Coordinate projection of `Papers.arxiv_2601_18173.gridVertex`. -/
@[simp, grind =] lemma gridVertex_coe {n : ℕ} (π : Perm (Fin n)) (i : Fin n) (s : ℕ)
    (hs1 : 1 ≤ s) (hs2 : s ≤ (π i).val + 1) :
    (gridVertex π i s hs1 hs2).1 = ((i.val : ℤ) + 1, (s : ℤ)) := rfl

/-- The grid graph associated with a permutation `π : Perm (Fin n)`, defined as the induced
grid graph `Combinatorics.Grid.polyominoGraph` on
`Papers.arxiv_2601_18173.gridVertexFinset`. -/
def gridGraph {n : ℕ} (π : Perm (Fin n)) : SimpleGraph (gridVertexFinset π) :=
  Combinatorics.Grid.polyominoGraph (gridVertexFinset π)

/-- Definitional unfolding of `Papers.arxiv_2601_18173.gridGraph`. -/
lemma gridGraph_def {n : ℕ} (π : Perm (Fin n)) :
    gridGraph π = Combinatorics.Grid.polyominoGraph (gridVertexFinset π) := rfl

/-- Decidable adjacency on `Papers.arxiv_2601_18173.gridGraph`. -/
instance instDecidableRelGridGraphAdj {n : ℕ} (π : Perm (Fin n)) :
    DecidableRel (gridGraph π).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (Combinatorics.Grid.gridGraphZ2.Adj u.1 v.1))

/-- Adjacency in `Papers.arxiv_2601_18173.gridGraph` agrees with adjacency in
`Combinatorics.Grid.gridGraphZ2`. -/
@[simp, grind =] lemma gridGraph_adj {n : ℕ} {π : Perm (Fin n)} {u v : gridVertexFinset π} :
    (gridGraph π).Adj u v ↔ Combinatorics.Grid.gridGraphZ2.Adj u.1 v.1 := Iff.rfl

/-- Vertical and horizontal adjacency characterization in `Papers.arxiv_2601_18173.gridGraph`:
two vertices are adjacent if and only if they lie in the same column at consecutive levels or at
the same level in adjacent columns. -/
lemma gridGraph_adj_iff {n : ℕ} {π : Perm (Fin n)} {u v : gridVertexFinset π} :
    (gridGraph π).Adj u v ↔
      (u.1.1 = v.1.1 ∧ (u.1.2 - v.1.2).natAbs = 1) ∨
        ((u.1.1 - v.1.1).natAbs = 1 ∧ u.1.2 = v.1.2) := by
  rw [gridGraph_adj, Combinatorics.Grid.gridGraphZ2_adj]
  omega

/-- The degree of a vertex in `Papers.arxiv_2601_18173.gridGraph` equals the number of its
four lattice neighbors belonging to `Papers.arxiv_2601_18173.gridVertexFinset`. -/
lemma gridGraph_degree {n : ℕ} (π : Perm (Fin n)) (v : gridVertexFinset π) :
    (gridGraph π).degree v =
      ((Combinatorics.Grid.gridNeighbors v.1).filter (· ∈ gridVertexFinset π)).card := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have hcard : Fintype.card ((gridGraph π).neighborSet v) =
      Fintype.card ((Combinatorics.Grid.polyominoGraph (gridVertexFinset π)).neighborSet v) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hcard, SimpleGraph.card_neighborSet_eq_degree]
  exact Combinatorics.Grid.polyominoGraph_degree (gridVertexFinset π) v

private lemma gridGraph_reachable_col_base {n : ℕ} (hn : 1 ≤ n) (π : Perm (Fin n)) :
    ∀ k (hk : k < n),
      (gridGraph π).Reachable
        (gridVertex π ⟨0, hn⟩ 1 le_rfl (Nat.succ_pos _))
        (gridVertex π ⟨k, hk⟩ 1 le_rfl (Nat.succ_pos _)) := by
  intro k
  induction k with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    intro hm
    have hadj : (gridGraph π).Adj
        (gridVertex π ⟨m, by omega⟩ 1 le_rfl (Nat.succ_pos _))
        (gridVertex π ⟨m + 1, hm⟩ 1 le_rfl (Nat.succ_pos _)) := by
      rw [gridGraph_adj_iff]
      right; refine ⟨?_, rfl⟩
      simp only [gridVertex_coe]; omega
    exact (ih (by omega)).trans hadj.reachable

private lemma gridGraph_reachable_up {n : ℕ} (π : Perm (Fin n)) (i : Fin n) :
    ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ (π i).val + 1),
      (gridGraph π).Reachable
        (gridVertex π i 1 le_rfl (Nat.succ_pos _))
        (gridVertex π i m hm1 hm2) := by
  intro m
  induction m with
  | zero => intro hm1 _; omega
  | succ k ih =>
    intro hk1 hk2
    rcases eq_or_lt_of_le hk1 with h1 | h1
    · have hk0 : k = 0 := by omega
      subst hk0; exact SimpleGraph.Reachable.refl _
    · have hk1' : 1 ≤ k := by omega
      have hadj : (gridGraph π).Adj
          (gridVertex π i k hk1' (by omega))
          (gridVertex π i (k + 1) hk1 hk2) := by
        rw [gridGraph_adj_iff]
        left; refine ⟨rfl, ?_⟩
        simp only [gridVertex_coe]; omega
      exact (ih hk1' (by omega)).trans hadj.reachable

/-- For every `n ≥ 1` and `π : Perm (Fin n)`, `Papers.arxiv_2601_18173.gridVertexFinset` is a
connected polyomino in `ℤ × ℤ`. -/
theorem isPolyomino_gridVertexFinset {n : ℕ} (hn : 1 ≤ n) (π : Perm (Fin n)) :
    Combinatorics.Grid.IsPolyomino (gridVertexFinset π) := by
  rw [Combinatorics.Grid.isPolyomino_iff]
  let root : gridVertexFinset π := gridVertex π ⟨0, hn⟩ 1 le_rfl (Nat.succ_pos _)
  refine ⟨⟨root.1, root.2⟩, ?_⟩
  rw [← gridGraph_def, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, fun v ↦ ?_⟩
  obtain ⟨i, hi1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
  have hv_eq : v = gridVertex π i v.1.2.toNat (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext
    · simpa [gridVertex_coe] using hi1
    · simp only [gridVertex_coe]; omega
  rw [hv_eq]
  exact (gridGraph_reachable_col_base hn π i.val i.isLt).trans
    (gridGraph_reachable_up π i v.1.2.toNat (by omega) (by omega))

/-- The number of horizontal edges of the grid graph of `π : Perm (Fin n)`, given by
`∑ t : Fin (n - 1), min (π_t) (π_{t + 1})` (in 1-based column heights). -/
def horizEdges {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  ∑ t : Fin (n - 1), min ((π ⟨t.val, by omega⟩).val + 1) ((π ⟨t.val + 1, by omega⟩).val + 1)

/-- Definitional unfolding of `Papers.arxiv_2601_18173.horizEdges`. -/
lemma horizEdges_def {n : ℕ} (π : Perm (Fin n)) :
    horizEdges π =
      ∑ t : Fin (n - 1),
        min ((π ⟨t.val, by omega⟩).val + 1) ((π ⟨t.val + 1, by omega⟩).val + 1) := rfl

/-- The unique permutation on `Fin 0` has zero horizontal edges. -/
@[simp, grind =] lemma horizEdges_zero (π : Perm (Fin 0)) : horizEdges π = 0 := by
  simp [horizEdges_def]

/-- The unique permutation on `Fin 1` has zero horizontal edges. -/
@[simp, grind =] lemma horizEdges_one (π : Perm (Fin 1)) : horizEdges π = 0 := by
  simp [horizEdges_def]

/-- The finite set of vertical edges of `Papers.arxiv_2601_18173.gridGraph`. -/
def vertEdgeFinset {n : ℕ} (π : Perm (Fin n)) : Finset (Sym2 (gridVertexFinset π)) :=
  (gridGraph π).edgeFinset.filter
    (· ∈ Sym2.fromRel (⟨fun _ _ h ↦ h.symm⟩ :
      Std.Symm fun u v : gridVertexFinset π ↦ u.1.1 = v.1.1))

/-- Definitional unfolding of `Papers.arxiv_2601_18173.vertEdgeFinset`. -/
lemma vertEdgeFinset_def {n : ℕ} (π : Perm (Fin n)) :
    vertEdgeFinset π =
      (gridGraph π).edgeFinset.filter
        (· ∈ Sym2.fromRel (⟨fun _ _ h ↦ h.symm⟩ :
          Std.Symm fun u v : gridVertexFinset π ↦ u.1.1 = v.1.1)) := rfl

/-- The finite set of horizontal edges of `Papers.arxiv_2601_18173.gridGraph`. -/
def horizEdgeFinset {n : ℕ} (π : Perm (Fin n)) : Finset (Sym2 (gridVertexFinset π)) :=
  (gridGraph π).edgeFinset.filter
    (· ∈ Sym2.fromRel (⟨fun _ _ h ↦ h.symm⟩ :
      Std.Symm fun u v : gridVertexFinset π ↦ u.1.2 = v.1.2))

/-- Definitional unfolding of `Papers.arxiv_2601_18173.horizEdgeFinset`. -/
lemma horizEdgeFinset_def {n : ℕ} (π : Perm (Fin n)) :
    horizEdgeFinset π =
      (gridGraph π).edgeFinset.filter
        (· ∈ Sym2.fromRel (⟨fun _ _ h ↦ h.symm⟩ :
          Std.Symm fun u v : gridVertexFinset π ↦ u.1.2 = v.1.2)) := rfl

/-- Every vertical edge belongs to `(gridGraph π).edgeFinset`. -/
lemma vertEdgeFinset_subset_edgeFinset {n : ℕ} (π : Perm (Fin n)) :
    vertEdgeFinset π ⊆ (gridGraph π).edgeFinset :=
  Finset.filter_subset _ _

/-- Every horizontal edge belongs to `(gridGraph π).edgeFinset`. -/
lemma horizEdgeFinset_subset_edgeFinset {n : ℕ} (π : Perm (Fin n)) :
    horizEdgeFinset π ⊆ (gridGraph π).edgeFinset :=
  Finset.filter_subset _ _

/-- Membership of an unordered vertex pair in `Papers.arxiv_2601_18173.vertEdgeFinset`. -/
@[simp, grind =] lemma mem_vertEdgeFinset {n : ℕ} {π : Perm (Fin n)} {u v : gridVertexFinset π} :
    s(u, v) ∈ vertEdgeFinset π ↔ (gridGraph π).Adj u v ∧ u.1.1 = v.1.1 := by
  simp only [vertEdgeFinset_def, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, Sym2.fromRel_prop]

/-- Membership of an unordered vertex pair in `Papers.arxiv_2601_18173.horizEdgeFinset`. -/
@[simp, grind =] lemma mem_horizEdgeFinset {n : ℕ} {π : Perm (Fin n)} {u v : gridVertexFinset π} :
    s(u, v) ∈ horizEdgeFinset π ↔ (gridGraph π).Adj u v ∧ u.1.2 = v.1.2 := by
  simp only [horizEdgeFinset_def, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, Sym2.fromRel_prop]

/-- Vertical and horizontal edges of `Papers.arxiv_2601_18173.gridGraph` are disjoint. -/
theorem disjoint_vertEdgeFinset_horizEdgeFinset {n : ℕ} (π : Perm (Fin n)) :
    _root_.Disjoint (vertEdgeFinset π) (horizEdgeFinset π) := by
  refine Finset.disjoint_left.mpr fun e hev heh ↦ ?_
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨hadj, hfst⟩ := mem_vertEdgeFinset.mp hev
    obtain ⟨_, hsnd⟩ := mem_horizEdgeFinset.mp heh
    rw [gridGraph_adj_iff] at hadj
    omega

/-- The edge set of `Papers.arxiv_2601_18173.gridGraph` is the union of its vertical and
horizontal edges. -/
theorem vertEdgeFinset_union_horizEdgeFinset {n : ℕ} (π : Perm (Fin n)) :
    vertEdgeFinset π ∪ horizEdgeFinset π = (gridGraph π).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [Finset.mem_union, mem_vertEdgeFinset, mem_horizEdgeFinset,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hadj
      have hadj' := gridGraph_adj_iff.mp hadj
      rcases hadj' with ⟨hfst, _⟩ | ⟨_, hsnd⟩
      · exact Or.inl ⟨hadj, hfst⟩
      · exact Or.inr ⟨hadj, hsnd⟩

/-- The number of vertical edges in the grid graph of `π : Perm (Fin n)` equals `\binom{n}{2}`. -/
theorem card_vertEdgeFinset {n : ℕ} (π : Perm (Fin n)) :
    (vertEdgeFinset π).card = Nat.choose n 2 := by
  have hcard : (vertEdgeFinset π).card = Fintype.card (Σ i : Fin n, Fin (π i).val) := by
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij
        (fun p _ ↦ s(gridVertex π p.1 (p.2.val + 1) (Nat.succ_pos _) (by omega),
          gridVertex π p.1 (p.2.val + 2) (Nat.succ_pos _) (by omega)))
        (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun e he ↦ ?_)
    · rw [mem_vertEdgeFinset, gridGraph_adj_iff]
      refine ⟨Or.inl ⟨rfl, ?_⟩, rfl⟩
      simp only [gridVertex_coe]
      omega
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hfst : (p₁.1.val : ℤ) + 1 = (p₂.1.val : ℤ) + 1 :=
          congrArg (fun x : gridVertexFinset π ↦ x.1.1) h1
        have hsnd : (p₁.2.val + 1 : ℤ) = (p₂.2.val + 1 : ℤ) :=
          congrArg (fun x : gridVertexFinset π ↦ x.1.2) h1
        have hi : p₁.1 = p₂.1 := Fin.ext (by omega)
        cases p₁; cases p₂; dsimp at hi hsnd; subst hi
        congr 1; exact Fin.ext (by omega)
      · have hsnd1 : (p₁.2.val + 1 : ℤ) = (p₂.2.val + 2 : ℤ) :=
          congrArg (fun x : gridVertexFinset π ↦ x.1.2) h1
        have hsnd2 : (p₁.2.val + 2 : ℤ) = (p₂.2.val + 1 : ℤ) :=
          congrArg (fun x : gridVertexFinset π ↦ x.1.2) h2
        omega
    · induction e using Sym2.ind with
      | h u v =>
        obtain ⟨hadj, hfst⟩ := mem_vertEdgeFinset.mp he
        rw [gridGraph_adj_iff] at hadj
        have hdiff : (u.1.2 - v.1.2).natAbs = 1 := by
          rcases hadj with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · omega
        have hstep : v.1.2 = u.1.2 + 1 ∨ u.1.2 = v.1.2 + 1 := by omega
        rcases hstep with huv | huv
        · obtain ⟨i, hi1, hu2a, hu2b⟩ := mem_gridVertexFinset.mp u.2
          obtain ⟨j, hj1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
          have hij : i = j := Fin.ext (by omega)
          subst hij
          refine ⟨⟨i, ⟨u.1.2.toNat - 1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
          congr 1 <;> apply Subtype.ext <;> apply Prod.ext <;>
            simp only [gridVertex_coe] <;> omega
        · obtain ⟨i, hi1, hu2a, hu2b⟩ := mem_gridVertexFinset.mp u.2
          obtain ⟨j, hj1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
          have hij : i = j := Fin.ext (by omega)
          subst hij
          refine ⟨⟨i, ⟨v.1.2.toNat - 1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_swap]
          congr 1 <;> apply Subtype.ext <;> apply Prod.ext <;>
            simp only [gridVertex_coe] <;> omega
  rw [hcard, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hperm : ∑ i : Fin n, (π i).val = ∑ j : Fin n, j.val :=
    Fintype.sum_equiv π (fun i ↦ (π i).val) (fun j ↦ j.val) fun _ ↦ rfl
  rw [hperm, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j) n, Finset.sum_range_id,
    Nat.choose_two_right]

/-- The number of horizontal edges in the grid graph of `π : Perm (Fin n)` equals
`Papers.arxiv_2601_18173.horizEdges`. -/
theorem card_horizEdgeFinset {n : ℕ} (π : Perm (Fin n)) :
    (horizEdgeFinset π).card = horizEdges π := by
  have hcard : (horizEdgeFinset π).card =
      Fintype.card (Σ t : Fin (n - 1),
        Fin (min ((π ⟨t.val, by omega⟩).val + 1) ((π ⟨t.val + 1, by omega⟩).val + 1))) := by
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij
        (fun p _ ↦
          s(gridVertex π ⟨p.1.val, by omega⟩ (p.2.val + 1) (Nat.succ_pos _)
              (by have := p.2.isLt; omega),
            gridVertex π ⟨p.1.val + 1, by omega⟩ (p.2.val + 1) (Nat.succ_pos _)
              (by have := p.2.isLt; omega)))
        (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun e he ↦ ?_)
    · rw [mem_horizEdgeFinset, gridGraph_adj_iff]
      refine ⟨Or.inr ⟨?_, rfl⟩, rfl⟩
      simp only [gridVertex_coe]; omega
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hfst : (p₁.1.val : ℤ) + 1 = (p₂.1.val : ℤ) + 1 :=
          congrArg (fun x : gridVertexFinset π ↦ x.1.1) h1
        have hsnd : (p₁.2.val + 1 : ℤ) = (p₂.2.val + 1 : ℤ) :=
          congrArg (fun x : gridVertexFinset π ↦ x.1.2) h1
        have ht : p₁.1 = p₂.1 := Fin.ext (by omega)
        cases p₁; cases p₂; dsimp at ht hsnd; subst ht
        congr 1; exact Fin.ext (by omega)
      · have hfst1 : (p₁.1.val : ℤ) + 1 = ((p₂.1.val + 1 : ℕ) : ℤ) + 1 :=
          congrArg (fun x : gridVertexFinset π ↦ x.1.1) h1
        have hfst2 : ((p₁.1.val + 1 : ℕ) : ℤ) + 1 = (p₂.1.val : ℤ) + 1 :=
          congrArg (fun x : gridVertexFinset π ↦ x.1.1) h2
        omega
    · induction e using Sym2.ind with
      | h u v =>
        obtain ⟨hadj, hsnd⟩ := mem_horizEdgeFinset.mp he
        rw [gridGraph_adj_iff] at hadj
        have hdiff : (u.1.1 - v.1.1).natAbs = 1 := by
          rcases hadj with ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · exact h
        have hstep : v.1.1 = u.1.1 + 1 ∨ u.1.1 = v.1.1 + 1 := by omega
        rcases hstep with huv | huv
        · obtain ⟨i, hi1, hu2a, hu2b⟩ := mem_gridVertexFinset.mp u.2
          obtain ⟨j, hj1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
          have hi_lt : i.val < n - 1 := by omega
          have hi_fin : (⟨(⟨i.val, hi_lt⟩ : Fin (n - 1)).val, by omega⟩ : Fin n) = i :=
            Fin.ext rfl
          have hj_fin : (⟨(⟨i.val, hi_lt⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = j :=
            Fin.ext (by dsimp; omega)
          have hu2b' : u.1.2 ≤
              (π ⟨(⟨i.val, hi_lt⟩ : Fin (n - 1)).val, by omega⟩).val + 1 :=
            hi_fin.symm ▸ hu2b
          have hv2b' : u.1.2 ≤
              (π ⟨(⟨i.val, hi_lt⟩ : Fin (n - 1)).val + 1, by omega⟩).val + 1 :=
            hsnd ▸ hj_fin.symm ▸ hv2b
          refine ⟨⟨⟨i.val, hi_lt⟩, ⟨u.1.2.toNat - 1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
          congr 1 <;> apply Subtype.ext <;> apply Prod.ext <;>
            simp only [gridVertex_coe] <;> omega
        · obtain ⟨i, hi1, hu2a, hu2b⟩ := mem_gridVertexFinset.mp u.2
          obtain ⟨j, hj1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
          have hj_lt : j.val < n - 1 := by omega
          have hj_fin : (⟨(⟨j.val, hj_lt⟩ : Fin (n - 1)).val, by omega⟩ : Fin n) = j :=
            Fin.ext rfl
          have hi_fin : (⟨(⟨j.val, hj_lt⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp; omega)
          have hv2b' : v.1.2 ≤
              (π ⟨(⟨j.val, hj_lt⟩ : Fin (n - 1)).val, by omega⟩).val + 1 :=
            hj_fin.symm ▸ hv2b
          have hu2b' : v.1.2 ≤
              (π ⟨(⟨j.val, hj_lt⟩ : Fin (n - 1)).val + 1, by omega⟩).val + 1 :=
            hsnd.symm ▸ hi_fin.symm ▸ hu2b
          refine ⟨⟨⟨j.val, hj_lt⟩, ⟨v.1.2.toNat - 1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_swap]
          congr 1 <;> apply Subtype.ext <;> apply Prod.ext <;>
            simp only [gridVertex_coe] <;> omega
  rw [hcard, Fintype.card_sigma, horizEdges_def]
  simp only [Fintype.card_fin]

/-- Total number of edges in `Papers.arxiv_2601_18173.gridGraph`: `\binom{n}{2} + H(π)`. -/
theorem card_edgeFinset_gridGraph {n : ℕ} (π : Perm (Fin n)) :
    (gridGraph π).edgeFinset.card = Nat.choose n 2 + horizEdges π := by
  rw [← vertEdgeFinset_union_horizEdgeFinset π,
    Finset.card_union_of_disjoint (disjoint_vertEdgeFinset_horizEdgeFinset π),
    card_vertEdgeFinset, card_horizEdgeFinset]

/-- Handshaking identity for `Papers.arxiv_2601_18173.gridGraph`: the sum of all vertex
degrees equals `2 * (\binom{n}{2} + H(π))`. -/
theorem sum_degrees_gridGraph {n : ℕ} (π : Perm (Fin n)) :
    ∑ v : gridVertexFinset π, (gridGraph π).degree v = 2 * (Nat.choose n 2 + horizEdges π) := by
  rw [(gridGraph π).sum_degrees_eq_twice_card_edges, card_edgeFinset_gridGraph]

end GridGraph

section LocalDegrees

private lemma card_filter_gridNeighbors_eq (P : Finset (ℤ × ℤ)) (x y : ℤ) :
    ((Combinatorics.Grid.gridNeighbors (x, y)).filter (· ∈ P)).card =
      (if (x, y - 1) ∈ P then 1 else 0) + (if (x, y + 1) ∈ P then 1 else 0) +
        (if (x - 1, y) ∈ P then 1 else 0) + (if (x + 1, y) ∈ P then 1 else 0) := by
  rw [Combinatorics.Grid.gridNeighbors_def]
  have hp : ∀ a b c d : ℤ × ℤ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (({a, b, c, d} : Finset (ℤ × ℤ)).filter (· ∈ P)).card =
        (if d ∈ P then 1 else 0) + (if c ∈ P then 1 else 0) +
          (if b ∈ P then 1 else 0) + (if a ∈ P then 1 else 0) := by
    intro a b c d hab hac had hbc hbd hcd
    have hcard : ∀ (z : ℤ × ℤ) (S : Finset (ℤ × ℤ)), z ∉ S →
        ((insert z S).filter (· ∈ P)).card =
          (if z ∈ P then 1 else 0) + (S.filter (· ∈ P)).card := by
      intro z S hz
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem fun hm ↦ hz (Finset.mem_filter.mp hm).1]; omega
      · rw [zero_add]
    have ha_not : a ∉ ({b, c, d} : Finset (ℤ × ℤ)) := by simp [hab, hac, had]
    have hb_not : b ∉ ({c, d} : Finset (ℤ × ℤ)) := by simp [hbc, hbd]
    have hc_not : c ∉ ({d} : Finset (ℤ × ℤ)) := by simp [hcd]
    rw [hcard a _ ha_not, hcard b _ hb_not, hcard c _ hc_not, Finset.filter_singleton]
    have hd_card : (if d ∈ P then ({d} : Finset (ℤ × ℤ)) else ∅).card =
        if d ∈ P then 1 else 0 := by split_ifs <;> simp
    rw [hd_card]; omega
  apply hp <;> simp only [ne_eq, Prod.ext_iff] <;> omega

private lemma gridVertex_sub_one_notMem {n : ℕ} (π : Perm (Fin n)) (y : ℤ) :
    ((0 : ℤ), y) ∉ gridVertexFinset π := by
  rw [mem_gridVertexFinset]; rintro ⟨i, hi, _⟩; omega

private lemma gridVertex_add_n_notMem {n : ℕ} (π : Perm (Fin n)) (y : ℤ) :
    ((n : ℤ) + 1, y) ∉ gridVertexFinset π := by
  rw [mem_gridVertexFinset]; rintro ⟨i, hi, _⟩; have hi_lt : i.val < n := i.isLt; omega

/-- Local degree formula by level for an internal column `i` (`0 < i.val`, `i.val + 1 < n`). -/
theorem degree_gridVertex_internal {n : ℕ} (π : Perm (Fin n)) (i : Fin n)
    (hi0 : 0 < i.val) (hin : i.val + 1 < n) (s : ℕ) (hs1 : 1 ≤ s)
    (hs2 : s ≤ (π i).val + 1) :
    (gridGraph π).degree (gridVertex π i s hs1 hs2) =
      (if 1 < s then 1 else 0) + (if s < (π i).val + 1 then 1 else 0) +
        (if s ≤ (π ⟨i.val - 1, by omega⟩).val + 1 then 1 else 0) +
        (if s ≤ (π ⟨i.val + 1, by omega⟩).val + 1 then 1 else 0) := by
  rw [gridGraph_degree, gridVertex_coe, card_filter_gridNeighbors_eq]
  have h1 : (((i.val : ℤ) + 1, (s : ℤ) - 1) ∈ gridVertexFinset π) = (1 < s) := by
    rw [mk_mem_gridVertexFinset]; exact propext ⟨fun ⟨h, _⟩ ↦ by omega, fun h ↦ ⟨by omega,
      by omega⟩⟩
  have h2 : (((i.val : ℤ) + 1, (s : ℤ) + 1) ∈ gridVertexFinset π) = (s < (π i).val + 1) := by
    rw [mk_mem_gridVertexFinset]; exact propext ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega,
      by omega⟩⟩
  have h3 : (((i.val : ℤ) + 1 - 1, (s : ℤ)) ∈ gridVertexFinset π) =
      (s ≤ (π ⟨i.val - 1, by omega⟩).val + 1) := by
    have hsub : (i.val : ℤ) + 1 - 1 = ((⟨i.val - 1, by omega⟩ : Fin n).val : ℤ) + 1 := by
      dsimp; omega
    rw [hsub, mk_mem_gridVertexFinset]
    exact propext ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩
  have h4 : (((i.val : ℤ) + 1 + 1, (s : ℤ)) ∈ gridVertexFinset π) =
      (s ≤ (π ⟨i.val + 1, by omega⟩).val + 1) := by
    have hadd : (i.val : ℤ) + 1 + 1 = ((⟨i.val + 1, by omega⟩ : Fin n).val : ℤ) + 1 := by dsimp
    rw [hadd, mk_mem_gridVertexFinset]
    exact propext ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩
  simp only [h1, h2, h3, h4]

/-- Local degree formula by level for the first column (`i = 0`), assuming `2 ≤ n`. -/
theorem degree_gridVertex_zero {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) (s : ℕ)
    (hs1 : 1 ≤ s) (hs2 : s ≤ (π ⟨0, by omega⟩).val + 1) :
    (gridGraph π).degree (gridVertex π ⟨0, by omega⟩ s hs1 hs2) =
      (if 1 < s then 1 else 0) + (if s < (π ⟨0, by omega⟩).val + 1 then 1 else 0) +
        (if s ≤ (π ⟨1, by omega⟩).val + 1 then 1 else 0) := by
  rw [gridGraph_degree, gridVertex_coe, card_filter_gridNeighbors_eq]
  have h1 : ((((⟨0, by omega⟩ : Fin n).val : ℤ) + 1, (s : ℤ) - 1) ∈ gridVertexFinset π) =
      (1 < s) := by
    rw [mk_mem_gridVertexFinset]; exact propext ⟨fun ⟨h, _⟩ ↦ by omega, fun h ↦ ⟨by omega,
      by omega⟩⟩
  have h2 : ((((⟨0, by omega⟩ : Fin n).val : ℤ) + 1, (s : ℤ) + 1) ∈ gridVertexFinset π) =
      (s < (π ⟨0, by omega⟩).val + 1) := by
    rw [mk_mem_gridVertexFinset]; exact propext ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega,
      by omega⟩⟩
  have h3 : ((((⟨0, by omega⟩ : Fin n).val : ℤ) + 1 - 1, (s : ℤ)) ∉ gridVertexFinset π) := by
    simpa using gridVertex_sub_one_notMem π (s : ℤ)
  have h4 : ((((⟨0, by omega⟩ : Fin n).val : ℤ) + 1 + 1, (s : ℤ)) ∈ gridVertexFinset π) =
      (s ≤ (π ⟨1, by omega⟩).val + 1) := by
    have hadd : ((⟨0, by omega⟩ : Fin n).val : ℤ) + 1 + 1 =
        ((⟨1, by omega⟩ : Fin n).val : ℤ) + 1 := by dsimp
    rw [hadd, mk_mem_gridVertexFinset]
    exact propext ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩
  simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]

/-- Local degree formula by level for the last column (`i = n - 1`), assuming `2 ≤ n`. -/
theorem degree_gridVertex_last {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) (s : ℕ)
    (hs1 : 1 ≤ s) (hs2 : s ≤ (π ⟨n - 1, by omega⟩).val + 1) :
    (gridGraph π).degree (gridVertex π ⟨n - 1, by omega⟩ s hs1 hs2) =
      (if 1 < s then 1 else 0) + (if s < (π ⟨n - 1, by omega⟩).val + 1 then 1 else 0) +
        (if s ≤ (π ⟨n - 2, by omega⟩).val + 1 then 1 else 0) := by
  rw [gridGraph_degree, gridVertex_coe, card_filter_gridNeighbors_eq]
  have h1 : ((((⟨n - 1, by omega⟩ : Fin n).val : ℤ) + 1, (s : ℤ) - 1) ∈ gridVertexFinset π) =
      (1 < s) := by
    rw [mk_mem_gridVertexFinset]; exact propext ⟨fun ⟨h, _⟩ ↦ by omega, fun h ↦ ⟨by omega,
      by omega⟩⟩
  have h2 : ((((⟨n - 1, by omega⟩ : Fin n).val : ℤ) + 1, (s : ℤ) + 1) ∈ gridVertexFinset π) =
      (s < (π ⟨n - 1, by omega⟩).val + 1) := by
    rw [mk_mem_gridVertexFinset]; exact propext ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega,
      by omega⟩⟩
  have h3 : ((((⟨n - 1, by omega⟩ : Fin n).val : ℤ) + 1 - 1, (s : ℤ)) ∈ gridVertexFinset π) =
      (s ≤ (π ⟨n - 2, by omega⟩).val + 1) := by
    have hsub : ((⟨n - 1, by omega⟩ : Fin n).val : ℤ) + 1 - 1 =
        ((⟨n - 2, by omega⟩ : Fin n).val : ℤ) + 1 := by dsimp; omega
    rw [hsub, mk_mem_gridVertexFinset]
    exact propext ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩
  have h4 : ((((⟨n - 1, by omega⟩ : Fin n).val : ℤ) + 1 + 1, (s : ℤ)) ∉ gridVertexFinset π) := by
    have hadd : ((⟨n - 1, by omega⟩ : Fin n).val : ℤ) + 1 + 1 = (n : ℤ) + 1 := by dsimp; omega
    rw [hadd]
    exact gridVertex_add_n_notMem π (s : ℤ)
  simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]

/-- For `n ≥ 2`, every vertex of `Papers.arxiv_2601_18173.gridGraph` has degree in
`{1, 2, 3, 4}`. -/
theorem degree_gridGraph_mem_Icc {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n))
    (v : gridVertexFinset π) :
    1 ≤ (gridGraph π).degree v ∧ (gridGraph π).degree v ≤ 4 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hv2b' : v.1.2.toNat ≤ (π ⟨0, by omega⟩).val + 1 := by rw [← hi_eq]; omega
      have hv_eq : v = gridVertex π ⟨0, by omega⟩ v.1.2.toNat (by omega) hv2b' := by
        apply Subtype.ext; apply Prod.ext
        · simpa [gridVertex_coe, hi0] using hi1
        · simp only [gridVertex_coe]; omega
      rw [hv_eq, degree_gridVertex_zero hn π]
      split_ifs <;> omega
    · by_cases hin : i.val + 1 = n
      · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by omega)
        have hv2b' : v.1.2.toNat ≤ (π ⟨n - 1, by omega⟩).val + 1 := by rw [← hi_eq]; omega
        have hv_eq : v = gridVertex π ⟨n - 1, by omega⟩ v.1.2.toNat (by omega) hv2b' := by
          apply Subtype.ext; apply Prod.ext
          · have hival : (i.val : ℤ) = (n - 1 : ℕ) := by omega
            simpa [gridVertex_coe, hival] using hi1
          · simp only [gridVertex_coe]; omega
        rw [hv_eq, degree_gridVertex_last hn π]
        split_ifs <;> omega
      · have hv_eq : v = gridVertex π i v.1.2.toNat (by omega) (by omega) := by
          apply Subtype.ext; apply Prod.ext
          · simpa [gridVertex_coe] using hi1
          · simp only [gridVertex_coe]; omega
        rw [hv_eq, degree_gridVertex_internal π i (by omega) (by omega)]
        split_ifs <;> omega
  · rw [gridGraph_degree]
    exact (Finset.card_filter_le _ _).trans_eq (Combinatorics.Grid.card_gridNeighbors v.1)

/-- Number of degree-`4` vertices in an internal column of height `b` with neighbors of heights
`a` and `c`: `min a (min c (b - 1)) - 1` (equivalently `max 0 (min a c (b - 1) - 1)`). -/
def deg4TripleCount (a b c : ℕ) : ℕ :=
  min a (min c (b - 1)) - 1

/-- Definitional unfolding of `Papers.arxiv_2601_18173.deg4TripleCount`. -/
lemma deg4TripleCount_def (a b c : ℕ) :
    deg4TripleCount a b c = min a (min c (b - 1)) - 1 := rfl

/-- Integer-arithmetic expression `max 0 (min a (min c (b - 1)) - 1)` for
`Papers.arxiv_2601_18173.deg4TripleCount` when `1 ≤ b`. -/
theorem deg4TripleCount_int_eq {a b c : ℕ} (hb : 1 ≤ b) :
    (deg4TripleCount a b c : ℤ) =
      max (0 : ℤ) (min (a : ℤ) (min (c : ℤ) ((b : ℤ) - 1)) - 1) := by
  rw [deg4TripleCount_def]; omega

/-- Number of degree-`4` vertices in an internal column `i` (`0 < i.val`, `i.val + 1 < n`). -/
theorem card_col_deg4_eq {n : ℕ} (π : Perm (Fin n)) (i : Fin n)
    (hi0 : 0 < i.val) (hin : i.val + 1 < n) :
    (Finset.univ.filter fun v : gridVertexFinset π ↦
        v.1.1 = (i.val : ℤ) + 1 ∧ (gridGraph π).degree v = 4).card =
      deg4TripleCount
        ((π ⟨i.val - 1, by omega⟩).val + 1)
        ((π i).val + 1)
        ((π ⟨i.val + 1, by omega⟩).val + 1) := by
  let a := (π ⟨i.val - 1, by omega⟩).val + 1
  let b := (π i).val + 1
  let c := (π ⟨i.val + 1, by omega⟩).val + 1
  change _ = deg4TripleCount a b c
  rw [deg4TripleCount_def]
  have hcard :
      (Finset.univ.filter fun v : gridVertexFinset π ↦
          v.1.1 = (i.val : ℤ) + 1 ∧ (gridGraph π).degree v = 4).card =
        (Finset.Icc 2 (min a (min c (b - 1)))).card := by
    symm
    refine Finset.card_bij
        (fun s hs ↦
          gridVertex π i s (by have := (Finset.mem_Icc.mp hs).1; omega)
            (by have := (Finset.mem_Icc.mp hs).2; omega))
        (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_) (fun v hv ↦ ?_)
    · have hs' := Finset.mem_Icc.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩
      rw [degree_gridVertex_internal π i hi0 hin]
      simp only [show 1 < s by omega, show s < (π i).val + 1 by omega,
        show s ≤ (π ⟨i.val - 1, by omega⟩).val + 1 by omega,
        show s ≤ (π ⟨i.val + 1, by omega⟩).val + 1 by omega, ↓reduceIte]
    · have hfst : (s₁ : ℤ) = (s₂ : ℤ) := congrArg (fun x : gridVertexFinset π ↦ x.1.2) h; omega
    · obtain ⟨_, hv1, hvdeg⟩ := Finset.mem_filter.mp hv
      obtain ⟨j, hj1, hv2a, hv2b⟩ := mem_gridVertexFinset.mp v.2
      have hji : j = i := Fin.ext (by omega)
      have hv2b' : v.1.2 ≤ (π i).val + 1 := hji ▸ hv2b
      have hv_eq : v = gridVertex π i v.1.2.toNat (by omega) (by omega) := by
        apply Subtype.ext; apply Prod.ext
        · simpa [gridVertex_coe] using hv1
        · simp only [gridVertex_coe]; omega
      rw [hv_eq, degree_gridVertex_internal π i hi0 hin] at hvdeg
      have hcond : 1 < v.1.2.toNat ∧ v.1.2.toNat < b ∧ v.1.2.toNat ≤ a ∧
          v.1.2.toNat ≤ c := by by_contra hnot; split_ifs at hvdeg <;> omega
      exact ⟨v.1.2.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hv_eq.symm⟩
  rw [hcard, Nat.card_Icc]; omega

/-- In an internal column `i` (`0 < i.val`, `i.val + 1 < n`), the top vertex `(i + 1, π_i)` has
degree `1` if and only if `π_i ≥ 2` and `π_i > max {π_{i-1}, π_{i+1}}`. -/
theorem degree_top_internal_eq_one_iff {n : ℕ} (π : Perm (Fin n)) (i : Fin n)
    (hi0 : 0 < i.val) (hin : i.val + 1 < n) :
    (gridGraph π).degree (gridVertex π i ((π i).val + 1) (Nat.succ_pos _) le_rfl) = 1 ↔
      2 ≤ (π i).val + 1 ∧
        max ((π ⟨i.val - 1, by omega⟩).val + 1) ((π ⟨i.val + 1, by omega⟩).val + 1) <
          (π i).val + 1 := by
  rw [degree_gridVertex_internal π i hi0 hin]
  have hself : ¬ ((π i).val + 1 < (π i).val + 1) := lt_irrefl _
  simp only [hself, ↓reduceIte, add_zero]
  split_ifs <;> omega

/-- In an internal column `i` (`0 < i.val`, `i.val + 1 < n`), every non-top vertex (`s < π_i`) has
degree at least `2`. -/
theorem degree_non_top_internal_ge_two {n : ℕ} (π : Perm (Fin n)) (i : Fin n)
    (hi0 : 0 < i.val) (hin : i.val + 1 < n) (s : ℕ) (hs1 : 1 ≤ s)
    (hs_lt : s < (π i).val + 1) :
    2 ≤ (gridGraph π).degree (gridVertex π i s hs1 (le_of_lt hs_lt)) := by
  rw [degree_gridVertex_internal π i hi0 hin]
  simp only [hs_lt, ↓reduceIte]
  rcases eq_or_lt_of_le hs1 with rfl | hgt
  · have hleft : 1 ≤ (π ⟨i.val - 1, by omega⟩).val + 1 := Nat.succ_pos _
    have hright : 1 ≤ (π ⟨i.val + 1, by omega⟩).val + 1 := Nat.succ_pos _
    simp only [hleft, hright, ↓reduceIte]; omega
  · simp only [hgt, ↓reduceIte]; omega

end LocalDegrees

section ReversalSymmetry

/-- Number of vertices of degree `r` in the grid graph of `π : Perm (Fin n)`. -/
def degCount (r : ℕ) {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : gridVertexFinset π ↦ (gridGraph π).degree v = r).card

/-- Definitional unfolding of `Papers.arxiv_2601_18173.degCount`. -/
lemma degCount_def (r : ℕ) {n : ℕ} (π : Perm (Fin n)) :
    degCount r π =
      (Finset.univ.filter fun v : gridVertexFinset π ↦ (gridGraph π).degree v = r).card := rfl

/-- For `n ≥ 2`, summing `degCount r π` over `1 ≤ r ≤ 4` recovers the total vertex count of
`Papers.arxiv_2601_18173.gridVertexFinset`. -/
theorem sum_degCount_eq_card {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    ∑ r ∈ Finset.Icc 1 4, degCount r π = (gridVertexFinset π).card := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset (gridVertexFinset π)),
      (gridGraph π).degree v ∈ Finset.Icc 1 4 := fun v _ ↦
    Finset.mem_Icc.mpr (degree_gridGraph_mem_Icc hn π v)
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (gridVertexFinset π)))
    (t := Finset.Icc 1 4) (f := fun v ↦ (gridGraph π).degree v) hmaps
  rw [Finset.card_univ, Fintype.card_coe] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [degCount_def]

/-- For `n ≥ 2`, summing `r * degCount r π` over `1 ≤ r ≤ 4` recovers the sum of vertex
degrees of `Papers.arxiv_2601_18173.gridGraph`. -/
theorem sum_mul_degCount_eq_sum_degrees {n : ℕ} (hn : 2 ≤ n) (π : Perm (Fin n)) :
    ∑ r ∈ Finset.Icc 1 4, r * degCount r π =
      ∑ v : gridVertexFinset π, (gridGraph π).degree v := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset (gridVertexFinset π)),
      (gridGraph π).degree v ∈ Finset.Icc 1 4 := fun v _ ↦
    Finset.mem_Icc.mpr (degree_gridGraph_mem_Icc hn π v)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (gridVertexFinset π)))
    (t := Finset.Icc 1 4) (g := fun v ↦ (gridGraph π).degree v) hmaps
    (fun v ↦ (gridGraph π).degree v)
  rw [← hfib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∑ v ∈ Finset.univ.filter (fun v : gridVertexFinset π ↦
      (gridGraph π).degree v = r), (gridGraph π).degree v =
      ∑ _ ∈ Finset.univ.filter (fun v : gridVertexFinset π ↦
        (gridGraph π).degree v = r), r :=
    Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, degCount_def]

/-- Horizontal reflection `(x, y) ↦ (n + 1 - x, y)` preserves membership in
`Papers.arxiv_2601_18173.gridVertexFinset` under permutation reversal. -/
lemma rev_mem_gridVertexFinset_iff {n : ℕ} (π : Perm (Fin n)) (v : ℤ × ℤ) :
    ((n : ℤ) + 1 - v.1, v.2) ∈ gridVertexFinset (π * Fin.revPerm) ↔
      v ∈ gridVertexFinset π := by
  simp only [mem_gridVertexFinset]
  constructor
  · rintro ⟨j, hj1, hv2a, hv2b⟩
    refine ⟨j.rev, ?_, hv2a, ?_⟩
    · have hj_val : j.rev.val = n - (j.val + 1) := Fin.val_rev j
      have hj_lt : j.val < n := j.isLt
      omega
    · simpa [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] using hv2b
  · rintro ⟨i, hi1, hv2a, hv2b⟩
    refine ⟨i.rev, ?_, hv2a, ?_⟩
    · have hi_val : i.rev.val = n - (i.val + 1) := Fin.val_rev i
      have hi_lt : i.val < n := i.isLt
      omega
    · simpa [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] using hv2b

/-- Reversal graph isomorphism between `gridGraph π` and `gridGraph (π * Fin.revPerm)`, induced
by horizontal reflection `(x, y) ↦ (n + 1 - x, y)`. -/
def gridGraphReversalIso {n : ℕ} (π : Perm (Fin n)) :
    gridGraph π ≃g gridGraph (π * Fin.revPerm) where
  toFun u := ⟨((n : ℤ) + 1 - u.1.1, u.1.2), (rev_mem_gridVertexFinset_iff π u.1).mpr u.2⟩
  invFun v := ⟨((n : ℤ) + 1 - v.1.1, v.1.2), by
    have hv := v.2
    rw [← rev_mem_gridVertexFinset_iff]
    simpa only [sub_sub_cancel] using hv⟩
  left_inv u := Subtype.ext (Prod.ext (by dsimp; omega) rfl)
  right_inv v := Subtype.ext (Prod.ext (by dsimp; omega) rfl)
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, gridGraph_adj, Combinatorics.Grid.gridGraphZ2_adj]
    intro a b
    omega

/-- Forward action of `Papers.arxiv_2601_18173.gridGraphReversalIso` on coordinates. -/
@[simp, grind =] lemma gridGraphReversalIso_apply {n : ℕ} (π : Perm (Fin n))
    (u : gridVertexFinset π) :
    (gridGraphReversalIso π u).1 = ((n : ℤ) + 1 - u.1.1, u.1.2) := rfl

/-- Inverse action of `Papers.arxiv_2601_18173.gridGraphReversalIso` on coordinates. -/
@[simp, grind =] lemma gridGraphReversalIso_symm_apply {n : ℕ} (π : Perm (Fin n))
    (v : gridVertexFinset (π * Fin.revPerm)) :
    ((gridGraphReversalIso π).symm v).1 = ((n : ℤ) + 1 - v.1.1, v.1.2) := rfl

/-- Reversal preserves the number of degree-`r` vertices of the grid graph. -/
theorem degCount_mul_revPerm (r : ℕ) {n : ℕ} (π : Perm (Fin n)) :
    degCount r (π * Fin.revPerm) = degCount r π := by
  rw [degCount_def, degCount_def]
  symm
  refine Finset.card_bij (fun u _ ↦ gridGraphReversalIso π u)
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun u₁ _ u₂ _ h ↦ (gridGraphReversalIso π).injective h)
    (fun v hv ↦ ⟨(gridGraphReversalIso π).symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (gridGraphReversalIso π).apply_symm_apply v⟩)
  · rw [(gridGraphReversalIso π).degree_eq u]
    exact (Finset.mem_filter.mp hu).2
  · have hdeg := (gridGraphReversalIso π).degree_eq ((gridGraphReversalIso π).symm v)
    rw [(gridGraphReversalIso π).apply_symm_apply] at hdeg
    rw [← hdeg]
    exact (Finset.mem_filter.mp hv).2

/-- Reversal preserves the horizontal edge statistic `Papers.arxiv_2601_18173.horizEdges`. -/
theorem horizEdges_mul_revPerm {n : ℕ} (π : Perm (Fin n)) :
    horizEdges (π * Fin.revPerm) = horizEdges π := by
  rw [horizEdges_def, horizEdges_def]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun t ↦ ?_
  have ht_lt : t.val < n - 1 := t.isLt
  have hrev_lt : (Fin.revPerm t).val < n - 1 := (Fin.revPerm t).isLt
  have h1 : Fin.revPerm ⟨t.val, by omega⟩ =
      ⟨(Fin.revPerm t).val + 1, Nat.add_lt_of_lt_sub hrev_lt⟩ := by
    apply Fin.ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have h2 : Fin.revPerm ⟨t.val + 1, by omega⟩ =
      ⟨(Fin.revPerm t).val, lt_of_lt_of_le hrev_lt (Nat.sub_le n 1)⟩ := by
    apply Fin.ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2]
  exact min_comm _ _

/-- Reversal `π ↦ π * Fin.revPerm` restricts to a bijection between `213`-avoiding and
`312`-avoiding permutations of `Fin n`. -/
def avoidsPattern213Equiv312 (n : ℕ) :
    {π : Perm (Fin n) // π.AvoidsPattern PatternPerm.perm213} ≃
      {π : Perm (Fin n) // π.AvoidsPattern PatternPerm.perm312} where
  toFun p := ⟨p.1 * Fin.revPerm, by
    rw [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm312]
    exact p.2⟩
  invFun q := ⟨q.1 * Fin.revPerm, by
    rw [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm213]
    exact q.2⟩
  left_inv p := Subtype.ext (by ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply])
  right_inv q := Subtype.ext (by ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply])

/-- Forward action of `Papers.arxiv_2601_18173.avoidsPattern213Equiv312`. -/
@[simp, grind =] lemma avoidsPattern213Equiv312_apply (n : ℕ)
    (p : {π : Perm (Fin n) // π.AvoidsPattern PatternPerm.perm213}) :
    (avoidsPattern213Equiv312 n p).1 = p.1 * Fin.revPerm := rfl

/-- Inverse action of `Papers.arxiv_2601_18173.avoidsPattern213Equiv312`. -/
@[simp, grind =] lemma avoidsPattern213Equiv312_symm_apply (n : ℕ)
    (q : {π : Perm (Fin n) // π.AvoidsPattern PatternPerm.perm312}) :
    ((avoidsPattern213Equiv312 n).symm q).1 = q.1 * Fin.revPerm := rfl

/-- Summing any reversal-invariant statistic over `Av_n(312)` gives the same value as summing over
`Av_n(213)`. -/
theorem sum_avoidsPattern_perm312_eq_perm213 {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Perm (Fin n) → M) (hf : ∀ π : Perm (Fin n), f (π * Fin.revPerm) = f π) :
    ∑ π ∈ Finset.univ.filter (·.AvoidsPattern PatternPerm.perm312), f π =
      ∑ π ∈ Finset.univ.filter (·.AvoidsPattern PatternPerm.perm213), f π := by
  symm
  refine Finset.sum_equiv (Equiv.mulRight (Fin.revPerm : Perm (Fin n))) (fun π ↦ ?_)
    (fun π _ ↦ (hf π).symm)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight,
    avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm312]

/-- Total number of degree-`r` vertices over `Av_n(312)` equals the total over `Av_n(213)`. -/
theorem sum_avoidsPattern_perm312_degCount (r n : ℕ) :
    ∑ π ∈ (Finset.univ : Finset (Perm (Fin n))).filter (·.AvoidsPattern PatternPerm.perm312),
        degCount r π =
      ∑ π ∈ (Finset.univ : Finset (Perm (Fin n))).filter (·.AvoidsPattern PatternPerm.perm213),
        degCount r π :=
  sum_avoidsPattern_perm312_eq_perm213 (degCount r) (degCount_mul_revPerm r)

/-- Total number of horizontal edges over `Av_n(312)` equals the total over `Av_n(213)`. -/
theorem sum_avoidsPattern_perm312_horizEdges (n : ℕ) :
    ∑ π ∈ (Finset.univ : Finset (Perm (Fin n))).filter (·.AvoidsPattern PatternPerm.perm312),
        horizEdges π =
      ∑ π ∈ (Finset.univ : Finset (Perm (Fin n))).filter (·.AvoidsPattern PatternPerm.perm213),
        horizEdges π :=
  sum_avoidsPattern_perm312_eq_perm213 horizEdges horizEdges_mul_revPerm

end ReversalSymmetry

section CatalanDecomposition

/-- In a `213`-avoiding permutation `π : Perm (Fin (n + 1))` with `π k = 0`, every entry
strictly left of `k` exceeds every entry strictly right of `k`.
Recalled from `Equiv.Perm.lt_of_avoidsPattern_perm213_of_eq_zero` in
`PaperLib.Combinatorics.PermutationPattern.Catalan`. -/
theorem decomp213_lt {n : ℕ} {π : Perm (Fin (n + 1))}
    (hπ : π.AvoidsPattern PatternPerm.perm213) {k p q : Fin (n + 1)} (hk : π k = 0)
    (hpk : p < k) (hkq : k < q) : π q < π p :=
  lt_of_avoidsPattern_perm213_of_eq_zero hπ hk hpk hkq

/-- Characterization of `213`-avoidance under minimum-entry block gluing `splitGlueCast`.
Recalled from
`Equiv.Perm.avoidsPattern_perm213_splitGlueCast` in
`PaperLib.Combinatorics.PermutationPattern.Catalan`. -/
theorem decomp213_splitGlueCast_iff {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) :
    (splitGlueCast hij α β).AvoidsPattern PatternPerm.perm213 ↔
      α.AvoidsPattern PatternPerm.perm213 ∧ β.AvoidsPattern PatternPerm.perm213 :=
  avoidsPattern_perm213_splitGlueCast hij α β

/-- Catalan block decomposition of `213`-avoiding permutations around the position of `0`: every
entry left of `k` (`π k = 0`) exceeds
every entry right of `k`, `π` decomposes via `splitGlueCast` into `213`-avoiding blocks `α`
and `β` of lengths `k.val` and `n - k.val`, and conversely every `splitGlueCast` of
`213`-avoiding blocks avoids `213`. Recalled from
`PaperLib.Combinatorics.PermutationPattern.Catalan`. -/
theorem lem_decomp213 {n : ℕ} {π : Perm (Fin (n + 1))}
    (hπ : π.AvoidsPattern PatternPerm.perm213) {k : Fin (n + 1)} (hk : π k = 0) :
    (∀ {p q : Fin (n + 1)}, p < k → k < q → π q < π p) ∧
      (∃ (α : Perm (Fin k.val)) (β : Perm (Fin (n - k.val))),
        α.AvoidsPattern PatternPerm.perm213 ∧
        β.AvoidsPattern PatternPerm.perm213 ∧
        π = splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) α β) ∧
      (∀ {i j : ℕ} (hij : i + j = n) (α : Perm (Fin i)) (β : Perm (Fin j)),
        α.AvoidsPattern PatternPerm.perm213 →
        β.AvoidsPattern PatternPerm.perm213 →
        (splitGlueCast hij α β).AvoidsPattern PatternPerm.perm213) := by
  refine ⟨fun hpk hkq ↦ lt_of_avoidsPattern_perm213_of_eq_zero hπ hk hpk hkq, ?_,
    fun hij α β hα hβ ↦ (avoidsPattern_perm213_splitGlueCast hij α β).mpr ⟨hα, hβ⟩⟩
  have hkeq : π.symm 0 = k := π.symm_apply_eq.mpr hk.symm
  clear hk
  subst hkeq
  exact ⟨leftSplitPerm π hπ, rightSplitPerm π hπ,
    leftSplitPerm_avoids π hπ, rightSplitPerm_avoids π hπ,
    (congrArg Subtype.val
      ((avoids213DecompEquiv n).symm_apply_apply ⟨π, mem_avoidsFinset.mpr hπ⟩)).symm⟩

/-- Catalan enumeration `|Av_n(213)| = catalan n` (Section 3), recalled from
`Equiv.Perm.card_avoidsFinset_perm213` in
`PaperLib.Combinatorics.PermutationPattern.Catalan`. -/
theorem card_avoids213_eq_catalan (n : ℕ) :
    (avoidsFinset n PatternPerm.perm213).card = catalan n :=
  card_avoidsFinset_perm213 n

end CatalanDecomposition

end Papers.arxiv_2601_18173

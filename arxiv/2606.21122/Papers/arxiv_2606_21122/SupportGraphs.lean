module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassam Mourad, Issam Kaddoura, Hassan Issa,
   "Negative index, matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices",
   arXiv:2606.21122, https://arxiv.org/abs/2606.21122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_21122/README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Papers.arxiv_2606_21122.SpectralPreliminaries
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Support Graphs, Path Matchings, and the Rank--Term-Rank Bound

This module formalizes Subsection 2.1 of Bassam Mourad, Issam Kaddoura, and Hassan Issa,
*Negative index, matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices*
(`arXiv:2606.21122`), covering graph-supported matrices, Hadamard zero-pattern characterizations,
off-diagonal support graphs, bipartite support graphs, term rank, and the rank--term-rank
inequality (Eq. (2.1)), together with Examples 2.2 and 2.3.

## Main declarations

- `Papers.arxiv_2606_21122.IsSupportedOnGraph`,
  `Papers.arxiv_2606_21122.hadamard_allOnes_sub_one_sub_adjMatrix_eq_zero_iff`,
  `Papers.arxiv_2606_21122.offDiagSupportGraph`,
  `Papers.arxiv_2606_21122.offDiagSupportGraph_reversibleSymmetrize`,
  `Papers.arxiv_2606_21122.offDiagSupportGraph_le_pathGraph_of_isTridiagonal`,
  `Papers.arxiv_2606_21122.pathGraphParityColoring`,
  `Papers.arxiv_2606_21122.isBipartite_pathGraph`,
  `Papers.arxiv_2606_21122.maxMatchingSize_pathGraph`,
  `Papers.arxiv_2606_21122.isBipartite_offDiagSupportGraph_of_isTridiagonal`,
  `Papers.arxiv_2606_21122.exSupportGraphMatrix`.
- `Papers.arxiv_2606_21122.bipartiteSupportGraph`,
  `Papers.arxiv_2606_21122.termRank`,
  `Papers.arxiv_2606_21122.termRank_eq_maxMatchingSize_bipartiteSupportGraph`,
  `Papers.arxiv_2606_21122.rank_le_termRank`,
  `Papers.arxiv_2606_21122.rank_le_maxMatchingSize_bipartiteSupportGraph`,
  `Papers.arxiv_2606_21122.exBipartiteMatrix`.

## Source correspondence

Corresponds to Subsection 2.1 (`Support graphs and matchings`, lines 315--497) of
`arXiv:2606.21122` (`MKI5.tex`):
- Lines 317--407, Example 2.2: `IsSupportedOnGraph`,
  `hadamard_allOnes_sub_one_sub_adjMatrix_eq_zero_iff`, `offDiagSupportGraph`,
  `offDiagSupportGraph_le_pathGraph_of_isTridiagonal`, `isBipartite_pathGraph`,
  `maxMatchingSize_pathGraph`, `exSupportGraphMatrix`.
- Lines 408--497, Eq. (2.1), Example 2.3: `bipartiteSupportGraph`, `termRank`,
  `termRank_eq_maxMatchingSize_bipartiteSupportGraph`, `rank_le_termRank`,
  `rank_le_maxMatchingSize_bipartiteSupportGraph`, `exBipartiteMatrix`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2606_21122

/-! ### 1. Graph Support, Off-Diagonal Support Graphs, and Path Matchings -/

section SupportGraphs

variable {V R : Type*} [Zero R]

/-- A square matrix `S` is supported on `G` when every off-diagonal non-edge entry vanishes. -/
def IsSupportedOnGraph (S : Matrix V V R) (G : SimpleGraph V) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj i j → S i j = 0

theorem isSupportedOnGraph_def (S : Matrix V V R) (G : SimpleGraph V) :
    IsSupportedOnGraph S G ↔ ∀ i j, i ≠ j → ¬ G.Adj i j → S i j = 0 := Iff.rfl

@[grind =]
theorem isSupportedOnGraph_iff {S : Matrix V V R} {G : SimpleGraph V} :
    IsSupportedOnGraph S G ↔ ∀ i j, i ≠ j → ¬ G.Adj i j → S i j = 0 := Iff.rfl

/-- `IsSupportedOnGraph` is monotone with respect to graph inclusion. -/
theorem IsSupportedOnGraph.mono {S : Matrix V V R} {G H : SimpleGraph V}
    (hle : G ≤ H) (hS : IsSupportedOnGraph S G) : IsSupportedOnGraph S H :=
  fun i j hij hnadj ↦ hS i j hij (fun hadj ↦ hnadj (hle hadj))

@[simp]
theorem isSupportedOnGraph_diagonal [DecidableEq V] (d : V → R) (G : SimpleGraph V) :
    IsSupportedOnGraph (Matrix.diagonal d) G := fun _ _ hij _ ↦ Matrix.diagonal_apply_ne d hij

/-- The undirected off-diagonal support graph of `P`, with an edge between distinct `i, j` iff
`P i j ≠ 0` or `P j i ≠ 0`. -/
@[expose] def offDiagSupportGraph (P : Matrix V V R) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (P i j ≠ 0 ∨ P j i ≠ 0)
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem offDiagSupportGraph_def (P : Matrix V V R) (i j : V) :
    (offDiagSupportGraph P).Adj i j ↔ i ≠ j ∧ (P i j ≠ 0 ∨ P j i ≠ 0) := Iff.rfl

@[simp, grind =]
theorem offDiagSupportGraph_adj {P : Matrix V V R} {i j : V} :
    (offDiagSupportGraph P).Adj i j ↔ i ≠ j ∧ (P i j ≠ 0 ∨ P j i ≠ 0) := Iff.rfl

/-- Every square matrix `P` is supported on its own off-diagonal support graph. -/
theorem isSupportedOnGraph_offDiagSupportGraph (P : Matrix V V R) :
    IsSupportedOnGraph P (offDiagSupportGraph P) :=
  fun _ _ hij hnadj ↦ by_contra fun hne ↦ hnadj ⟨hij, Or.inl hne⟩

/-- `offDiagSupportGraph P ≤ G` holds iff every distinct non-edge `(i, j)` has `P i j = 0` and
`P j i = 0`. -/
theorem offDiagSupportGraph_le_iff {P : Matrix V V R} {G : SimpleGraph V} :
    offDiagSupportGraph P ≤ G ↔ ∀ i j, i ≠ j → ¬ G.Adj i j → P i j = 0 ∧ P j i = 0 :=
  ⟨fun hle _ _ hij hnadj ↦
    ⟨by_contra fun hne ↦ hnadj (hle ⟨hij, Or.inl hne⟩),
      by_contra fun hne ↦ hnadj (hle ⟨hij, Or.inr hne⟩)⟩,
   fun h i j ⟨hij, hor⟩ ↦ by_contra fun hnadj ↦
    hor.elim (fun h1 ↦ h1 (h i j hij hnadj).1) (fun h2 ↦ h2 (h i j hij hnadj).2)⟩

/-- For symmetric `S`, `IsSupportedOnGraph S G` is equivalent to `offDiagSupportGraph S ≤ G`. -/
theorem isSupportedOnGraph_iff_offDiagSupportGraph_le_of_isSymm {S : Matrix V V R}
    {G : SimpleGraph V} (hS : S.IsSymm) :
    IsSupportedOnGraph S G ↔ offDiagSupportGraph S ≤ G := by
  rw [isSupportedOnGraph_iff, offDiagSupportGraph_le_iff]
  refine ⟨fun h i j hij hnadj ↦ ⟨h i j hij hnadj, ?_⟩, fun h i j hij hnadj ↦ (h i j hij hnadj).1⟩
  rw [hS.apply i j]; exact h i j hij hnadj

end SupportGraphs

/-- When `∀ i, 0 < π i`, `reversibleSymmetrize P π` preserves `offDiagSupportGraph`. -/
theorem offDiagSupportGraph_reversibleSymmetrize {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) {π : n → ℝ} (hπ : ∀ i, 0 < π i) :
    offDiagSupportGraph (reversibleSymmetrize P π) = offDiagSupportGraph P := by
  ext i j
  simp only [offDiagSupportGraph_adj, ne_eq, reversibleSymmetrize_apply_eq_zero_iff P _ _ hπ]

/-- Hadamard-product characterization: `(J - I - A_G) ⊙ S = 0` iff `IsSupportedOnGraph S G`. -/
theorem hadamard_allOnes_sub_one_sub_adjMatrix_eq_zero_iff {V R : Type*} [DecidableEq V]
    [Ring R] {S : Matrix V V R} {G : SimpleGraph V} [DecidableRel G.Adj] :
    (Matrix.of (fun _ _ : V ↦ (1 : R)) - 1 - G.adjMatrix R) ⊙ S = 0 ↔
      IsSupportedOnGraph S G := by
  refine ⟨fun h i j hij hnadj ↦ ?_, fun hS ↦ ?_⟩
  · simpa [Matrix.one_apply, hij, SimpleGraph.adjMatrix_apply, hnadj] using congr_fun₂ h i j
  · ext i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hadj : G.Adj i j <;>
        simp [hij, SimpleGraph.adjMatrix_apply, hadj, hS i j hij]

/-- The off-diagonal support graph of a tridiagonal `n × n` matrix is contained in `pathGraph n`. -/
theorem offDiagSupportGraph_le_pathGraph_of_isTridiagonal {R : Type*} [Zero R] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) R} (hP : P.IsTridiagonal) :
    offDiagSupportGraph P ≤ SimpleGraph.pathGraph n := by
  rw [offDiagSupportGraph_le_iff]; intro i j hij hnadj
  rw [SimpleGraph.pathGraph_adj] at hnadj
  have hne_val : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
  have hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
  exact ⟨hP i j hfar, hP j i hfar.symm⟩

/-- Explicit parity `2`-coloring `i ↦ i.val % 2` of `SimpleGraph.pathGraph n`. -/
@[expose] def pathGraphParityColoring (n : ℕ) : (SimpleGraph.pathGraph n).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) fun {i j} hadj heq ↦ by
    have hmod : i.val % 2 = j.val % 2 := congrArg Fin.val heq
    rw [SimpleGraph.pathGraph_adj] at hadj; omega

@[simp, grind =]
theorem pathGraphParityColoring_apply {n : ℕ} (i : Fin n) :
    pathGraphParityColoring n i = ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Every path graph `SimpleGraph.pathGraph n` is bipartite via its even/odd index coloring. -/
theorem isBipartite_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).IsBipartite :=
  ⟨pathGraphParityColoring n⟩

/-- The matching number `(SimpleGraph.pathGraph n).maxMatchingSize` equals `n / 2`. -/
@[simp]
theorem maxMatchingSize_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).maxMatchingSize = n / 2 := by
  refine le_antisymm ?_ ?_
  · have h2 := (SimpleGraph.pathGraph n).two_mul_maxMatchingSize_le_card
    rw [Fintype.card_fin] at h2; omega
  · let f : Fin (n / 2) ↪ Sym2 (Fin n) :=
      { toFun := fun k ↦ s(⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩)
        inj' := fun k₁ k₂ heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have hk : 2 * k₁.1 = 2 * k₂.1 := congrArg Fin.val h1; exact Fin.ext (by omega)
          · have hk : 2 * k₁.1 = 2 * k₂.1 + 1 := congrArg Fin.val h1; omega }
    let M : Finset (Sym2 (Fin n)) := Finset.univ.map f
    have hM : (SimpleGraph.pathGraph n).IsMatchingSet (M : Set (Sym2 (Fin n))) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp he
        exact (SimpleGraph.pathGraph n).mem_edgeSet.mpr
          (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
      · obtain ⟨k₁, -, rfl⟩ := Finset.mem_map.mp he₁
        obtain ⟨k₂, -, rfl⟩ := Finset.mem_map.mp he₂
        have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg f h)
        have h1 : v.1 = 2 * k₁.1 ∨ v.1 = 2 * k₁.1 + 1 := by
          rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> simp
        have h2 : v.1 = 2 * k₂.1 ∨ v.1 = 2 * k₂.1 + 1 := by
          rcases Sym2.mem_iff.mp hv₂ with rfl | rfl <;> simp
        exact hk (Fin.ext (by omega))
    simpa [M] using hM.card_le_maxMatchingSize

/-- Every tridiagonal `n × n` matrix has a bipartite off-diagonal support graph. -/
theorem isBipartite_offDiagSupportGraph_of_isTridiagonal {R : Type*} [Zero R] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) R} (hP : P.IsTridiagonal) :
    (offDiagSupportGraph P).IsBipartite := by
  obtain ⟨c⟩ := isBipartite_pathGraph n
  exact ⟨c.comp (SimpleGraph.Hom.ofLE (offDiagSupportGraph_le_pathGraph_of_isTridiagonal hP))⟩

/-! ### 2. Example 2.2: One-Way Off-Diagonal Support on `pathGraph 4` -/

section SupportGraphExample

/-- Concrete `4 × 4` tridiagonal row-stochastic matrix whose off-diagonal support graph is
`SimpleGraph.pathGraph 4` despite having a one-way transition (`P 1 2 = 1 / 3`, `P 2 1 = 0`). -/
@[expose] noncomputable def exSupportGraphMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 1 / 2
    | 1, 0 => 1 / 3 | 1, 1 => 1 / 3 | 1, 2 => 1 / 3
    | 2, 2 => 1 / 2 | 2, 3 => 1 / 2
    | 3, 2 => 1 / 4 | 3, 3 => 3 / 4
    | _, _ => 0

theorem exSupportGraphMatrix_def :
    exSupportGraphMatrix = Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => 1 / 2 | 0, 1 => 1 / 2
      | 1, 0 => 1 / 3 | 1, 1 => 1 / 3 | 1, 2 => 1 / 3
      | 2, 2 => 1 / 2 | 2, 3 => 1 / 2
      | 3, 2 => 1 / 4 | 3, 3 => 3 / 4
      | _, _ => 0 := rfl

/-- `exSupportGraphMatrix` is row-stochastic. -/
theorem exSupportGraphMatrix_mem_rowStochastic :
    exSupportGraphMatrix ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [exSupportGraphMatrix]
  · fin_cases i <;> simp [Fin.sum_univ_four, exSupportGraphMatrix] <;> norm_num

/-- The off-diagonal support graph of `exSupportGraphMatrix` is `SimpleGraph.pathGraph 4`. -/
theorem offDiagSupportGraph_exSupportGraphMatrix :
    offDiagSupportGraph exSupportGraphMatrix = SimpleGraph.pathGraph 4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj, exSupportGraphMatrix]

/-- `exSupportGraphMatrix` has `0 < P 1 2` and `P 2 1 = 0`. -/
theorem exSupportGraphMatrix_one_two_pos_and_two_one_zero :
    0 < exSupportGraphMatrix 1 2 ∧ exSupportGraphMatrix 2 1 = 0 := by
  norm_num [exSupportGraphMatrix]

end SupportGraphExample

/-! ### 3. Bipartite Support Graphs, Term Rank, and Eq. (2.1) -/

section BipartiteSupportGraph

variable {X Y R : Type*} [Zero R]

/-- The canonical bipartite support graph `G_B` of an `X × Y` matrix `B` on `X ⊕ Y`, with edges
between `Sum.inl x` and `Sum.inr y` iff `B x y ≠ 0`. -/
@[expose] def bipartiteSupportGraph (B : Matrix X Y R) : SimpleGraph (X ⊕ Y) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr y => B x y ≠ 0
    | Sum.inr y, Sum.inl x => B x y ≠ 0
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (x₁ | y₁) (x₂ | y₂) h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

theorem bipartiteSupportGraph_def (B : Matrix X Y R) (u v : X ⊕ Y) :
    (bipartiteSupportGraph B).Adj u v ↔
      match u, v with
      | Sum.inl x, Sum.inr y => B x y ≠ 0
      | Sum.inr y, Sum.inl x => B x y ≠ 0
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False := Iff.rfl

@[simp, grind =]
theorem bipartiteSupportGraph_adj_inl_inr (B : Matrix X Y R) (x : X) (y : Y) :
    (bipartiteSupportGraph B).Adj (Sum.inl x) (Sum.inr y) ↔ B x y ≠ 0 := Iff.rfl

@[simp, grind =]
theorem bipartiteSupportGraph_adj_inr_inl (B : Matrix X Y R) (y : Y) (x : X) :
    (bipartiteSupportGraph B).Adj (Sum.inr y) (Sum.inl x) ↔ B x y ≠ 0 := Iff.rfl

@[simp]
theorem bipartiteSupportGraph_adj_inl_inl (B : Matrix X Y R) (x₁ x₂ : X) :
    ¬ (bipartiteSupportGraph B).Adj (Sum.inl x₁) (Sum.inl x₂) := id

@[simp]
theorem bipartiteSupportGraph_adj_inr_inr (B : Matrix X Y R) (y₁ y₂ : Y) :
    ¬ (bipartiteSupportGraph B).Adj (Sum.inr y₁) (Sum.inr y₂) := id

/-- The bipartite support graph `bipartiteSupportGraph B` is canonically bipartite. -/
theorem isBipartite_bipartiteSupportGraph (B : Matrix X Y R) :
    (bipartiteSupportGraph B).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))) <| by
    rintro (x₁ | y₁) (x₂ | y₂) hadj <;> simp at hadj ⊢⟩

end BipartiteSupportGraph

private def pairToBipartiteEdge {X Y : Type*} : X × Y ↪ Sym2 (X ⊕ Y) where
  toFun p := s(Sum.inl p.1, Sum.inr p.2)
  inj' p q heq := by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact (Sum.inl_ne_inr h1).elim

section TermRank

variable {X Y R : Type*} [Fintype X] [Fintype Y] [Zero R]

/-- The term rank of a finite `X × Y` matrix `B`: maximum cardinality of a set of nonzero entries
in distinct rows and columns. -/
@[expose] noncomputable def termRank (B : Matrix X Y R) : ℕ := by
  classical
  exact ((Finset.univ : Finset (X × Y)).powerset.filter fun S : Finset (X × Y) ↦
    (∀ p ∈ S, B p.1 p.2 ≠ 0) ∧
      (S : Set (X × Y)).Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2).sup Finset.card

theorem termRank_def (B : Matrix X Y R)
    [DecidablePred fun S : Finset (X × Y) ↦
      (∀ p ∈ S, B p.1 p.2 ≠ 0) ∧
        (S : Set (X × Y)).Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2] :
    termRank B =
      ((Finset.univ : Finset (X × Y)).powerset.filter fun S : Finset (X × Y) ↦
        (∀ p ∈ S, B p.1 p.2 ≠ 0) ∧
          (S : Set (X × Y)).Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2).sup Finset.card := by
  classical rw [termRank]; congr 1; ext S; simp

/-- `termRank B ≤ k` iff every transversal of nonzero entries of `B` has size at most `k`. -/
theorem termRank_le_iff {B : Matrix X Y R} {k : ℕ} :
    termRank B ≤ k ↔
      ∀ S : Finset (X × Y),
        (∀ p ∈ S, B p.1 p.2 ≠ 0) →
        ((S : Set (X × Y)).Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2) → S.card ≤ k := by
  classical
  rw [termRank_def]
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, and_imp]

/-- `k ≤ termRank B` iff `B` admits a transversal of nonzero entries of size at least `k`. -/
theorem le_termRank_iff {B : Matrix X Y R} {k : ℕ} :
    k ≤ termRank B ↔
      ∃ S : Finset (X × Y),
        (∀ p ∈ S, B p.1 p.2 ≠ 0) ∧
        ((S : Set (X × Y)).Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧ k ≤ S.card := by
  classical
  rw [termRank_def]
  let fam : Finset (Finset (X × Y)) :=
    (Finset.univ : Finset (X × Y)).powerset.filter fun S : Finset (X × Y) ↦
      (∀ p ∈ S, B p.1 p.2 ≠ 0) ∧
        (S : Set (X × Y)).Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2
  change k ≤ fam.sup Finset.card ↔ _
  have hempty : ∅ ∈ fam := by simp [fam]
  refine ⟨fun hk ↦ ?_, fun ⟨S, hnz, hpair, hk⟩ ↦ ?_⟩
  · obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup fam ⟨∅, hempty⟩ Finset.card
    rcases Finset.mem_filter.mp hS with ⟨-, hnz, hpair⟩
    exact ⟨S, hnz, hpair, hmax ▸ hk⟩
  · exact hk.trans (Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hnz, hpair⟩))

/-- The term rank of an `X × Y` matrix is at most `Fintype.card X`. -/
theorem termRank_le_card_left (B : Matrix X Y R) : termRank B ≤ Fintype.card X := by
  classical
  refine termRank_le_iff.mpr fun S _ hpair ↦ ?_
  have hinj : (S : Set (X × Y)).InjOn Prod.fst :=
    fun p hp q hq heq ↦ by_contra fun hne ↦ (hpair hp hq hne).1 heq
  rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_univ _

/-- The term rank of `B` coincides with the matching number of `bipartiteSupportGraph B`. -/
theorem termRank_eq_maxMatchingSize_bipartiteSupportGraph (B : Matrix X Y R) :
    termRank B = (bipartiteSupportGraph B).maxMatchingSize := by
  classical
  refine le_antisymm ?_ ?_
  · refine termRank_le_iff.mpr fun S hnz hpair ↦ ?_
    let M : Finset (Sym2 (X ⊕ Y)) := S.map pairToBipartiteEdge
    have hM : (bipartiteSupportGraph B).IsMatchingSet (M : Set (Sym2 (X ⊕ Y))) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp he
        exact (bipartiteSupportGraph B).mem_edgeSet.mpr (hnz p hp)
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp he₁
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp he₂
        have hpq : p ≠ q := fun h ↦ hne (congrArg pairToBipartiteEdge h)
        rcases v with x | y
        · have hx₁ : x = p.1 :=
            (Sym2.mem_iff.mp hv₁).elim Sum.inl.inj fun h ↦ (Sum.inl_ne_inr h).elim
          have hx₂ : x = q.1 :=
            (Sym2.mem_iff.mp hv₂).elim Sum.inl.inj fun h ↦ (Sum.inl_ne_inr h).elim
          exact (hpair hp hq hpq).1 (hx₁.symm.trans hx₂)
        · have hy₁ : y = p.2 :=
            (Sym2.mem_iff.mp hv₁).elim (fun h ↦ (Sum.inr_ne_inl h).elim) Sum.inr.inj
          have hy₂ : y = q.2 :=
            (Sym2.mem_iff.mp hv₂).elim (fun h ↦ (Sum.inr_ne_inl h).elim) Sum.inr.inj
          exact (hpair hp hq hpq).2 (hy₁.symm.trans hy₂)
    simpa [M] using hM.card_le_maxMatchingSize
  · refine SimpleGraph.maxMatchingSize_le_iff.mpr fun M hM ↦ ?_
    let S : Finset (X × Y) := Finset.univ.filter fun p ↦ pairToBipartiteEdge p ∈ M
    have hmap : S.map pairToBipartiteEdge = M := by
      ext e
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hp, heq⟩ ↦ heq ▸ hp, fun heM ↦ ?_⟩
      induction e using Sym2.ind with | _ u v =>
      have hadj : (bipartiteSupportGraph B).Adj u v :=
        (bipartiteSupportGraph B).mem_edgeSet.mp (hM.1 heM)
      rcases u with x | y <;> rcases v with x' | y'
      · exact False.elim hadj
      · exact ⟨(x, y'), heM, rfl⟩
      · have hswap : pairToBipartiteEdge (x', y) = s(Sum.inr y, Sum.inl x') := Sym2.eq_swap
        exact ⟨(x', y), hswap.symm ▸ heM, hswap⟩
      · exact False.elim hadj
    rw [show M.card = S.card by rw [← hmap, Finset.card_map]]
    refine le_termRank_iff.mpr ⟨S, fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_, le_rfl⟩
    · exact (bipartiteSupportGraph B).mem_edgeSet.mp (hM.1 (Finset.mem_filter.mp hp).2)
    · have hdisj := hM.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
        (pairToBipartiteEdge.injective.ne hpq)
      exact ⟨fun hx ↦ Set.disjoint_left.mp hdisj
          (Sym2.mem_mk_left (Sum.inl p.1) (Sum.inr p.2))
          (hx ▸ Sym2.mem_mk_left (Sum.inl q.1) (Sum.inr q.2)),
        fun hy ↦ Set.disjoint_left.mp hdisj
          (Sym2.mem_mk_right (Sum.inl p.1) (Sum.inr p.2))
          (hy ▸ Sym2.mem_mk_right (Sum.inl q.1) (Sum.inr q.2))⟩

end TermRank

section RankTermRankBound

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]

/-- **Rank--term-rank bound**: for every finite `X × Y` matrix `B` over a field `K`,
`B.rank ≤ termRank B`. -/
theorem rank_le_termRank (B : Matrix X Y K) : B.rank ≤ termRank B := by
  obtain ⟨r, c, hdet⟩ := (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := B)).mp le_rfl
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hprod : ∏ i : Fin B.rank, B (r (σ i)) (c i) ≠ 0 := fun h0 ↦ hterm (by simp [h0])
  have hnz_idx : ∀ i : Fin B.rank, B (r (σ i)) (c i) ≠ 0 :=
    fun i ↦ (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
  let emb : Fin B.rank ↪ X × Y :=
    { toFun := fun i ↦ (r (σ i), c i)
      inj' := fun i j heq ↦ c.injective (congrArg Prod.snd heq) }
  let S : Finset (X × Y) := Finset.univ.map emb
  refine le_termRank_iff.mpr ⟨S, fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_, by simp [S]⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp; exact hnz_idx i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hq
    have hij : i ≠ j := fun h ↦ hpq (congrArg emb h)
    exact ⟨r.injective.ne (σ.injective.ne hij), c.injective.ne hij⟩

/-- For every finite `X × Y` matrix `B` over a field `K`, `B.rank` is at most the matching number
of `bipartiteSupportGraph B`. -/
theorem rank_le_maxMatchingSize_bipartiteSupportGraph (B : Matrix X Y K) :
    B.rank ≤ (bipartiteSupportGraph B).maxMatchingSize := by
  rw [← termRank_eq_maxMatchingSize_bipartiteSupportGraph]; exact rank_le_termRank B

end RankTermRankBound

section BipartiteExample

/-- Concrete `2 × 3` matrix with rows `(1, 0, 2)` and `(0, 3, 0)` attaining equality in the
rank--term-rank bound (Example 2.3). -/
@[expose] noncomputable def exBipartiteMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 2 => 2 | 1, 1 => 3 | _, _ => 0

theorem exBipartiteMatrix_def :
    exBipartiteMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (1 : ℝ) | 0, 2 => 2 | 1, 1 => 3 | _, _ => 0 := rfl

/-- `exBipartiteMatrix` has rank `2`. -/
theorem rank_exBipartiteMatrix : exBipartiteMatrix.rank = 2 := by
  refine le_antisymm (by simpa using exBipartiteMatrix.rank_le_card_height) ?_
  refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨Function.Embedding.refl (Fin 2), Fin.castLEEmb (by decide), ?_⟩
  rw [Matrix.det_fin_two]; norm_num [exBipartiteMatrix]

/-- `exBipartiteMatrix` has term rank `2`. -/
theorem termRank_exBipartiteMatrix : termRank exBipartiteMatrix = 2 := by
  refine le_antisymm (by simpa using termRank_le_card_left exBipartiteMatrix) ?_
  calc
    2 = exBipartiteMatrix.rank := rank_exBipartiteMatrix.symm
    _ ≤ termRank exBipartiteMatrix := rank_le_termRank exBipartiteMatrix

/-- The bipartite support graph of `exBipartiteMatrix` has matching number `2`. -/
theorem maxMatchingSize_bipartiteSupportGraph_exBipartiteMatrix :
    (bipartiteSupportGraph exBipartiteMatrix).maxMatchingSize = 2 := by
  rw [← termRank_eq_maxMatchingSize_bipartiteSupportGraph, termRank_exBipartiteMatrix]

end BipartiteExample

end Papers.arxiv_2606_21122

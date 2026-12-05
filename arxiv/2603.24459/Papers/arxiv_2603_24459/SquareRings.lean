module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maike C. de Jongh, Richard J. Boucherie, M.
   N. M. van Lieshout, "Optimal local interventions in the two-dimensional Abelian sandpile
   model", arXiv:2603.24459, https://arxiv.org/abs/2603.24459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Prod

/-!
# Square Subsets, Concentric Rings, and Punctured Connectivity on Finite Grids

This module formalizes the discrete geometry of $N \times N$ square subsets of the finite $L \times
L$ grid $\mathrm{Fin}\,L \times \mathrm{Fin}\,L$ equipped with the unit-step rectangular grid graph
`Combinatorics.Grid.rectGridGraph` $L$ $L$, developing their boundaries, corners, interiors,
concentric rings, degree profiles, and induced connectivity (both intact and singly punctured) in
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2603_24459.ceilHalf`: integer half-ceiling $\lceil N / 2 \rceil = (N + 1) / 2$
  and parity/shift identities.
- `Papers.arxiv_2603_24459.squareSet`, `Papers.arxiv_2603_24459.IsSquareSet`,
  `Papers.arxiv_2603_24459.IsInteriorSquare`: $N \times N$ square subsets of
  $\mathrm{Fin}\,L \times \mathrm{Fin}\,L$, exact $N^2$ cardinality, nonemptiness, and anchor
  uniqueness.
- `Papers.arxiv_2603_24459.internalDegree`, `Papers.arxiv_2603_24459.outsideLatticeDegree`,
  `Papers.arxiv_2603_24459.innerBoundary`, `Papers.arxiv_2603_24459.squareCorners`,
  `Papers.arxiv_2603_24459.squareInterior`, `Papers.arxiv_2603_24459.outerBoundary`:
  ambient $\mathbb{Z}^2$-lattice (wired-lattice) neighbor counts and the decomposition into inner
  boundary $\delta^{\mathrm{in}}(A)$, corners $C(A)$, interior $\mathrm{int}(A)$, and outer
  boundary $\delta^{\mathrm{out}}(A)$, together with literal box-restricted counterparts
  (`boxOutsideDegree`, `boxInnerBoundary`, `boxCorners`, `boxInterior`) and exact coincidence on
  interior squares.
- `Papers.arxiv_2603_24459.peelLayers`, `Papers.arxiv_2603_24459.squareRing`,
  `Papers.arxiv_2603_24459.squareRing_top`, `Papers.arxiv_2603_24459.squareRing_mid`,
  `Papers.arxiv_2603_24459.squareRing_one`: concentric rings $R_1(A), \dots, R_{\lceil N/2
  \rceil}(A)$, recursive peeling identities, concentric subsquare unions, and ring partitions.
- `Papers.arxiv_2603_24459.connected_of_isSquareSet`,
  `Papers.arxiv_2603_24459.connected_erase_of_isSquareSet`: connectedness of induced grid
  subgraphs on $N \times N$ squares ($N \ge 1$) and singly punctured $N \times N$ squares
  ($N \ge 2$).

## Source correspondence
- `20260316.tex` (`arXiv:2603.24459v1`), Section 4 (lines 437–450):
  definitions of $\delta^{\mathrm{in}}(A)$, $C(A)$, $\mathrm{int}(A)$, $\delta^{\mathrm{out}}(A)$,
  and concentric rings $R_1(A), \dots, R_{\lceil N/2 \rceil}(A)$ for $N \times N$ square subsets,
  together with the geometric peeling and punctured-square connectivity properties used in Section 4
  and the Appendix.
-/

@[expose] public section

namespace Papers.arxiv_2603_24459

open Combinatorics.Grid

/-! ### Half-ceiling and $N \times N$ square subsets -/

/-- The integer half-ceiling $\lceil N / 2 \rceil = (N + 1) / 2$, giving the number of concentric
rings of an $N \times N$ square. -/
def ceilHalf (N : ℕ) : ℕ := (N + 1) / 2

/-- Definitional unfolding of `ceilHalf`. -/
lemma ceilHalf_def (N : ℕ) : ceilHalf N = (N + 1) / 2 := rfl

/-- Evaluation of `ceilHalf` at $0$. -/
@[simp, grind =] lemma ceilHalf_zero : ceilHalf 0 = 0 := rfl

/-- Evaluation of `ceilHalf` at $1$. -/
@[simp, grind =] lemma ceilHalf_one : ceilHalf 1 = 1 := rfl

/-- Evaluation of `ceilHalf` at $2$. -/
@[simp, grind =] lemma ceilHalf_two : ceilHalf 2 = 1 := rfl

/-- Evaluation of `ceilHalf` at $3$. -/
@[simp, grind =] lemma ceilHalf_three : ceilHalf 3 = 2 := rfl

/-- Evaluation of `ceilHalf` at $4$. -/
@[simp, grind =] lemma ceilHalf_four : ceilHalf 4 = 2 := rfl

/-- Increasing $N$ by $2$ increments `ceilHalf` by $1$. -/
@[simp, grind =] lemma ceilHalf_add_two (N : ℕ) : ceilHalf (N + 2) = ceilHalf N + 1 := by
  rw [ceilHalf_def, ceilHalf_def]; omega

/-- For $N \ge 1$, `ceilHalf` $N \ge 1$. -/
lemma one_le_ceilHalf {N : ℕ} (hN : 1 ≤ N) : 1 ≤ ceilHalf N := by
  rw [ceilHalf_def]; omega

/-- For $N \ge 3$, `ceilHalf` $N \ge 2$. -/
lemma two_le_ceilHalf {N : ℕ} (hN : 3 ≤ N) : 2 ≤ ceilHalf N := by
  rw [ceilHalf_def]; omega

/-- For $N \ge 5$, `ceilHalf` $N \ge 3$. -/
lemma three_le_ceilHalf {N : ℕ} (hN : 5 ≤ N) : 3 ≤ ceilHalf N := by
  rw [ceilHalf_def]; omega

/-- Monotonicity of `ceilHalf`. -/
lemma ceilHalf_mono {M N : ℕ} (h : M ≤ N) : ceilHalf M ≤ ceilHalf N := by
  rw [ceilHalf_def, ceilHalf_def]; omega

/-- When $N$ is odd, $2 \lceil N / 2 \rceil = N + 1$. -/
lemma two_mul_ceilHalf_of_odd {N : ℕ} (hN : Odd N) : 2 * ceilHalf N = N + 1 := by
  rcases hN with ⟨k, rfl⟩
  rw [ceilHalf_def]; omega

/-- When $N$ is even, $2 \lceil N / 2 \rceil = N$. -/
lemma two_mul_ceilHalf_of_even {N : ℕ} (hN : Even N) : 2 * ceilHalf N = N := by
  rcases hN with ⟨k, rfl⟩
  rw [ceilHalf_def]; omega

/-- The $N \times N$ axis-aligned square subset $[r_0, r_0 + N) \times [c_0, c_0 + N)$ inside
$\mathrm{Fin}\,L \times \mathrm{Fin}\,L$. -/
def squareSet (L r₀ c₀ N : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun v ↦ r₀ ≤ v.1.1 ∧ v.1.1 < r₀ + N ∧ c₀ ≤ v.2.1 ∧ v.2.1 < c₀ + N

/-- Definitional unfolding of `squareSet`. -/
lemma squareSet_def (L r₀ c₀ N : ℕ) :
    squareSet L r₀ c₀ N =
      Finset.univ.filter fun v ↦ r₀ ≤ v.1.1 ∧ v.1.1 < r₀ + N ∧ c₀ ≤ v.2.1 ∧ v.2.1 < c₀ + N := rfl

/-- Coordinatewise membership characterization for `squareSet`. -/
@[simp, grind =] lemma mem_squareSet {L r₀ c₀ N : ℕ} {v : Fin L × Fin L} :
    v ∈ squareSet L r₀ c₀ N ↔ r₀ ≤ v.1.1 ∧ v.1.1 < r₀ + N ∧ c₀ ≤ v.2.1 ∧ v.2.1 < c₀ + N := by
  simp [squareSet_def]

/-- Empty side length gives the empty square subset. -/
@[simp, grind =] lemma squareSet_zero (L r₀ c₀ : ℕ) : squareSet L r₀ c₀ 0 = ∅ := by
  ext v; simp [mem_squareSet]

private def finIntervalMap (L a N : ℕ) (h : a + N ≤ L) : Fin N ↪ Fin L where
  toFun i := ⟨a + i.1, by omega⟩
  inj' i j hij := by
    have hv : a + i.1 = a + j.1 := congrArg Fin.val hij
    exact Fin.ext (by omega)

@[simp] private lemma val_finIntervalMap {L a N : ℕ} (h : a + N ≤ L) (i : Fin N) :
    (finIntervalMap L a N h i).1 = a + i.1 := rfl

private lemma filter_fin_interval_eq_map (L a N : ℕ) (h : a + N ≤ L) :
    (Finset.univ.filter fun x : Fin L ↦ a ≤ x.1 ∧ x.1 < a + N) =
      Finset.univ.map (finIntervalMap L a N h) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨x.1 - a, by omega⟩, Fin.ext ?_⟩
    rw [val_finIntervalMap]
    dsimp only
    omega
  · rintro ⟨i, rfl⟩
    rw [val_finIntervalMap]
    omega

/-- An $N \times N$ square subset contained within $\mathrm{Fin}\,L \times \mathrm{Fin}\,L$ has
cardinality $N^2$. -/
theorem card_squareSet {L r₀ c₀ N : ℕ} (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L) :
    (squareSet L r₀ c₀ N).card = N ^ 2 := by
  have hprod :
      squareSet L r₀ c₀ N =
        (Finset.univ.filter fun x : Fin L ↦ r₀ ≤ x.1 ∧ x.1 < r₀ + N) ×ˢ
          (Finset.univ.filter fun y : Fin L ↦ c₀ ≤ y.1 ∧ y.1 < c₀ + N) := by
    ext ⟨x, y⟩
    simp [mem_squareSet, and_assoc]
  rw [hprod, Finset.card_product, filter_fin_interval_eq_map L r₀ N hr,
    filter_fin_interval_eq_map L c₀ N hc, Finset.card_map, Finset.card_map, Finset.card_fin, sq]

/-- Predicate asserting that $A \subseteq \mathrm{Fin}\,L \times \mathrm{Fin}\,L$ is a nonempty
$N \times N$ square subset ($N \ge 1$) fitting within the $L \times L$ grid. -/
def IsSquareSet {L : ℕ} (N : ℕ) (A : Finset (Fin L × Fin L)) : Prop :=
  1 ≤ N ∧ ∃ r₀ c₀ : ℕ, r₀ + N ≤ L ∧ c₀ + N ≤ L ∧ A = squareSet L r₀ c₀ N

/-- Definitional unfolding of `IsSquareSet`. -/
lemma isSquareSet_def {L : ℕ} (N : ℕ) (A : Finset (Fin L × Fin L)) :
    IsSquareSet N A =
      (1 ≤ N ∧ ∃ r₀ c₀ : ℕ, r₀ + N ≤ L ∧ c₀ + N ≤ L ∧ A = squareSet L r₀ c₀ N) := rfl

/-- Predicate asserting that $A \subseteq \mathrm{Fin}\,L \times \mathrm{Fin}\,L$ is a nonempty
$N \times N$ square subset lying strictly in the interior of the $L \times L$ grid (disjoint from
row/column $0$ and $L - 1$). -/
def IsInteriorSquare {L : ℕ} (N : ℕ) (A : Finset (Fin L × Fin L)) : Prop :=
  1 ≤ N ∧ ∃ r₀ c₀ : ℕ, 1 ≤ r₀ ∧ r₀ + N < L ∧ 1 ≤ c₀ ∧ c₀ + N < L ∧ A = squareSet L r₀ c₀ N

/-- Definitional unfolding of `IsInteriorSquare`. -/
lemma isInteriorSquare_def {L : ℕ} (N : ℕ) (A : Finset (Fin L × Fin L)) :
    IsInteriorSquare N A =
      (1 ≤ N ∧ ∃ r₀ c₀ : ℕ,
        1 ≤ r₀ ∧ r₀ + N < L ∧ 1 ≤ c₀ ∧ c₀ + N < L ∧ A = squareSet L r₀ c₀ N) := rfl

/-- Every interior $N \times N$ square is an $N \times N$ square subset. -/
lemma IsInteriorSquare.isSquareSet {L : ℕ} {N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsInteriorSquare N A) : IsSquareSet N A := by
  rcases hA with ⟨hN, r₀, c₀, _, hr, _, hc, rfl⟩
  exact ⟨hN, r₀, c₀, hr.le, hc.le, rfl⟩

/-- Every $N \times N$ square subset has cardinality $N^2$. -/
lemma IsSquareSet.card {L : ℕ} {N : ℕ} {A : Finset (Fin L × Fin L)} (hA : IsSquareSet N A) :
    A.card = N ^ 2 := by
  rcases hA with ⟨_, r₀, c₀, hr, hc, rfl⟩
  exact card_squareSet hr hc

/-- Every $N \times N$ square subset ($N \ge 1$) is nonempty. -/
lemma IsSquareSet.nonempty {L : ℕ} {N : ℕ} {A : Finset (Fin L × Fin L)} (hA : IsSquareSet N A) :
    A.Nonempty := by
  have hN : 1 ≤ N := hA.1
  rw [← Finset.card_pos, hA.card]
  exact pow_pos (by omega) 2

/-- The anchor coordinates $(r_0, c_0)$ of a nonempty $N \times N$ square inside
$\mathrm{Fin}\,L \times \mathrm{Fin}\,L$ are uniquely determined by the underlying finset. -/
theorem squareSet_inj {L r₀ c₀ r₁ c₁ N : ℕ} (hN : 1 ≤ N)
    (hr₀ : r₀ + N ≤ L) (hc₀ : c₀ + N ≤ L) (hr₁ : r₁ + N ≤ L) (hc₁ : c₁ + N ≤ L)
    (h : squareSet L r₀ c₀ N = squareSet L r₁ c₁ N) : r₀ = r₁ ∧ c₀ = c₁ := by
  have hmem₀ : (⟨r₀, by omega⟩, ⟨c₀, by omega⟩) ∈ squareSet L r₁ c₁ N := by
    rw [← h, mem_squareSet]; dsimp only; omega
  have hmem₁ : (⟨r₁, by omega⟩, ⟨c₁, by omega⟩) ∈ squareSet L r₀ c₀ N := by
    rw [h, mem_squareSet]; dsimp only; omega
  rw [mem_squareSet] at hmem₀ hmem₁
  dsimp only at hmem₀ hmem₁
  omega

/-! ### Ambient $\mathbb{Z}^2$-lattice vs box-restricted boundaries, corners, interior, and rings -/

/-- Number of grid neighbors of $v$ inside $A$ in `Combinatorics.Grid.rectGridGraph` $L$ $L$. -/
def internalDegree {L : ℕ} (A : Finset (Fin L × Fin L)) (v : Fin L × Fin L) : ℕ :=
  ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v ∩ A).card

/-- Definitional unfolding of `internalDegree`. -/
lemma internalDegree_def {L : ℕ} (A : Finset (Fin L × Fin L)) (v : Fin L × Fin L) :
    internalDegree A v = ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v ∩ A).card := rfl

/-- Number of ambient $\mathbb{Z}^2$-lattice (wired-lattice) neighbors of $v$ lying outside $A$,
including edges from boundary vertices of $\mathrm{Fin}\,L \times \mathrm{Fin}\,L$ to the sink. -/
def outsideLatticeDegree {L : ℕ} (A : Finset (Fin L × Fin L)) (v : Fin L × Fin L) : ℕ :=
  4 - internalDegree A v

/-- Definitional unfolding of `outsideLatticeDegree`. -/
lemma outsideLatticeDegree_def {L : ℕ} (A : Finset (Fin L × Fin L)) (v : Fin L × Fin L) :
    outsideLatticeDegree A v = 4 - internalDegree A v := rfl

/-- The ambient $\mathbb{Z}^2$ neighbors of `rectGridToZ2Embedding L L v` lying inside the embedded
image of $A$ correspond bijectively to `(rectGridGraph L L).neighborFinset v ∩ A`. -/
lemma gridGraphZ2_neighborFinset_inter_map {L : ℕ} (A : Finset (Fin L × Fin L))
    (v : Fin L × Fin L) :
    Combinatorics.Grid.gridGraphZ2.neighborFinset
        (Combinatorics.Grid.rectGridToZ2Embedding L L v) ∩
      A.map (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding =
    ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v ∩ A).map
      (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding := by
  ext z
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_map,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨hadj, u, huA, rfl⟩
    rw [(Combinatorics.Grid.rectGridToZ2Embedding L L).map_rel_iff] at hadj
    exact ⟨u, ⟨hadj, huA⟩, rfl⟩
  · rintro ⟨u, ⟨hadj, huA⟩, rfl⟩
    refine ⟨?_, u, huA, rfl⟩
    exact (Combinatorics.Grid.rectGridToZ2Embedding L L).map_rel_iff.mpr hadj

/-- Every vertex has at most $4$ neighbors in $A$. -/
lemma internalDegree_le_four {L : ℕ} (A : Finset (Fin L × Fin L)) (v : Fin L × Fin L) :
    internalDegree A v ≤ 4 := by
  have hcard :
      internalDegree A v =
        (Combinatorics.Grid.gridGraphZ2.neighborFinset
            (Combinatorics.Grid.rectGridToZ2Embedding L L v) ∩
          A.map (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding).card := by
    rw [gridGraphZ2_neighborFinset_inter_map, Finset.card_map, internalDegree_def]
  rw [hcard]
  calc
    (Combinatorics.Grid.gridGraphZ2.neighborFinset
        (Combinatorics.Grid.rectGridToZ2Embedding L L v) ∩
      A.map (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding).card
      ≤ (Combinatorics.Grid.gridGraphZ2.neighborFinset
          (Combinatorics.Grid.rectGridToZ2Embedding L L v)).card :=
        Finset.card_le_card Finset.inter_subset_left
    _ = 4 := by
        rw [Combinatorics.Grid.gridGraphZ2_neighborFinset, Combinatorics.Grid.card_gridNeighbors]

private lemma card_neighborFinset_le_four {L : ℕ} (v : Fin L × Fin L) :
    ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v).card ≤ 4 := by
  simpa [internalDegree_def] using internalDegree_le_four Finset.univ v

/-- `internalDegree` and `outsideLatticeDegree` always sum to $4$. -/
lemma internalDegree_add_outsideLatticeDegree {L : ℕ} (A : Finset (Fin L × Fin L))
    (v : Fin L × Fin L) : internalDegree A v + outsideLatticeDegree A v = 4 := by
  have hle := internalDegree_le_four A v
  rw [outsideLatticeDegree_def]
  omega

/-- `outsideLatticeDegree A v` equals the exact number of $\mathbb{Z}^2$-lattice neighbors of
`rectGridToZ2Embedding L L v` in `gridGraphZ2` that do not belong to the embedded image of $A$. -/
theorem outsideLatticeDegree_eq_card_gridGraphZ2_sdiff {L : ℕ} (A : Finset (Fin L × Fin L))
    (v : Fin L × Fin L) :
    outsideLatticeDegree A v =
      (Combinatorics.Grid.gridGraphZ2.neighborFinset
          (Combinatorics.Grid.rectGridToZ2Embedding L L v) \
        A.map (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding).card := by
  have hsum := Finset.card_sdiff_add_card_inter
    (Combinatorics.Grid.gridGraphZ2.neighborFinset
      (Combinatorics.Grid.rectGridToZ2Embedding L L v))
    (A.map (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding)
  have hNz : (Combinatorics.Grid.gridGraphZ2.neighborFinset
      (Combinatorics.Grid.rectGridToZ2Embedding L L v)).card = 4 := by
    rw [Combinatorics.Grid.gridGraphZ2_neighborFinset, Combinatorics.Grid.card_gridNeighbors]
  have hinter : (Combinatorics.Grid.gridGraphZ2.neighborFinset
      (Combinatorics.Grid.rectGridToZ2Embedding L L v) ∩
      A.map (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding).card =
      internalDegree A v := by
    rw [gridGraphZ2_neighborFinset_inter_map, Finset.card_map, internalDegree_def]
  rw [outsideLatticeDegree_def]
  omega

/-- Monotonicity of `internalDegree` in the vertex set $A$. -/
lemma internalDegree_mono {L : ℕ} {A B : Finset (Fin L × Fin L)} (hAB : A ⊆ B)
    (v : Fin L × Fin L) : internalDegree A v ≤ internalDegree B v :=
  Finset.card_le_card (Finset.inter_subset_inter_left hAB)

/-- The inner boundary $\delta^{\mathrm{in}}(A)$ consisting of vertices in $A$ with exactly one
ambient $\mathbb{Z}^2$-lattice neighbor outside $A$. -/
def innerBoundary {L : ℕ} (A : Finset (Fin L × Fin L)) : Finset (Fin L × Fin L) :=
  A.filter fun v ↦ outsideLatticeDegree A v = 1

/-- The corner set $C(A)$ consisting of vertices in $A$ with exactly two ambient
$\mathbb{Z}^2$-lattice neighbors outside $A$. -/
def squareCorners {L : ℕ} (A : Finset (Fin L × Fin L)) : Finset (Fin L × Fin L) :=
  A.filter fun v ↦ outsideLatticeDegree A v = 2

/-- The interior $\mathrm{int}(A)$ consisting of vertices in $A$ with zero ambient
$\mathbb{Z}^2$-lattice neighbors outside $A$ (all four lattice neighbors lie in $A$). -/
def squareInterior {L : ℕ} (A : Finset (Fin L × Fin L)) : Finset (Fin L × Fin L) :=
  A.filter fun v ↦ outsideLatticeDegree A v = 0

/-- The outer boundary $\delta^{\mathrm{out}}(A)$ inside $\mathrm{Fin}\,L \times \mathrm{Fin}\,L$,
consisting of grid vertices outside $A$ adjacent to at least one vertex of $A$. -/
def outerBoundary {L : ℕ} (A : Finset (Fin L × Fin L)) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun v ↦ v ∉ A ∧ ∃ w ∈ A, (Combinatorics.Grid.rectGridGraph L L).Adj v w

/-- Definitional unfolding of `innerBoundary`. -/
lemma innerBoundary_def {L : ℕ} (A : Finset (Fin L × Fin L)) :
    innerBoundary A = A.filter fun v ↦ outsideLatticeDegree A v = 1 := rfl

/-- Definitional unfolding of `squareCorners`. -/
lemma squareCorners_def {L : ℕ} (A : Finset (Fin L × Fin L)) :
    squareCorners A = A.filter fun v ↦ outsideLatticeDegree A v = 2 := rfl

/-- Definitional unfolding of `squareInterior`. -/
lemma squareInterior_def {L : ℕ} (A : Finset (Fin L × Fin L)) :
    squareInterior A = A.filter fun v ↦ outsideLatticeDegree A v = 0 := rfl

/-- Definitional unfolding of `outerBoundary`. -/
lemma outerBoundary_def {L : ℕ} (A : Finset (Fin L × Fin L)) :
    outerBoundary A =
      Finset.univ.filter fun v ↦
        v ∉ A ∧ ∃ w ∈ A, (Combinatorics.Grid.rectGridGraph L L).Adj v w := rfl

/-- Membership in `innerBoundary`. -/
@[simp, grind =] lemma mem_innerBoundary {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} : v ∈ innerBoundary A ↔ v ∈ A ∧ outsideLatticeDegree A v = 1 :=
  Finset.mem_filter

/-- Membership in `squareCorners`. -/
@[simp, grind =] lemma mem_squareCorners {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} : v ∈ squareCorners A ↔ v ∈ A ∧ outsideLatticeDegree A v = 2 :=
  Finset.mem_filter

/-- Membership in `squareInterior`. -/
@[simp, grind =] lemma mem_squareInterior {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} : v ∈ squareInterior A ↔ v ∈ A ∧ outsideLatticeDegree A v = 0 :=
  Finset.mem_filter

/-- Membership in `outerBoundary`. -/
@[simp, grind =] lemma mem_outerBoundary {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} :
    v ∈ outerBoundary A ↔
      v ∉ A ∧ ∃ w ∈ A, (Combinatorics.Grid.rectGridGraph L L).Adj v w := by
  simp [outerBoundary_def]

/-- Characterization of `outsideLatticeDegree A v = 0` via `internalDegree A v = 4`. -/
lemma outsideLatticeDegree_eq_zero_iff {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} : outsideLatticeDegree A v = 0 ↔ internalDegree A v = 4 := by
  have h := internalDegree_le_four A v
  rw [outsideLatticeDegree_def]; omega

/-- Characterization of `outsideLatticeDegree A v = 1` via `internalDegree A v = 3`. -/
lemma outsideLatticeDegree_eq_one_iff {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} : outsideLatticeDegree A v = 1 ↔ internalDegree A v = 3 := by
  have h := internalDegree_le_four A v
  rw [outsideLatticeDegree_def]; omega

/-- Characterization of `outsideLatticeDegree A v = 2` via `internalDegree A v = 2`. -/
lemma outsideLatticeDegree_eq_two_iff {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} : outsideLatticeDegree A v = 2 ↔ internalDegree A v = 2 := by
  have h := internalDegree_le_four A v
  rw [outsideLatticeDegree_def]; omega

/-- `innerBoundary A` is a subset of $A$. -/
lemma innerBoundary_subset {L : ℕ} (A : Finset (Fin L × Fin L)) : innerBoundary A ⊆ A :=
  Finset.filter_subset _ _

/-- `squareCorners A` is a subset of $A$. -/
lemma squareCorners_subset {L : ℕ} (A : Finset (Fin L × Fin L)) : squareCorners A ⊆ A :=
  Finset.filter_subset _ _

/-- `squareInterior A` is a subset of $A$. -/
lemma squareInterior_subset {L : ℕ} (A : Finset (Fin L × Fin L)) : squareInterior A ⊆ A :=
  Finset.filter_subset _ _

/-- `innerBoundary A` and `squareCorners A` are disjoint. -/
lemma disjoint_innerBoundary_squareCorners {L : ℕ} (A : Finset (Fin L × Fin L)) :
    Disjoint (innerBoundary A) (squareCorners A) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_innerBoundary] at hv1
  rw [mem_squareCorners] at hv2
  omega

/-- `squareInterior A` and `innerBoundary A` are disjoint. -/
lemma disjoint_squareInterior_innerBoundary {L : ℕ} (A : Finset (Fin L × Fin L)) :
    Disjoint (squareInterior A) (innerBoundary A) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_squareInterior] at hv1
  rw [mem_innerBoundary] at hv2
  omega

/-- `squareInterior A` and `squareCorners A` are disjoint. -/
lemma disjoint_squareInterior_squareCorners {L : ℕ} (A : Finset (Fin L × Fin L)) :
    Disjoint (squareInterior A) (squareCorners A) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_squareInterior] at hv1
  rw [mem_squareCorners] at hv2
  omega

/-- `outerBoundary A` is disjoint from $A$. -/
lemma disjoint_outerBoundary_self {L : ℕ} (A : Finset (Fin L × Fin L)) :
    Disjoint (outerBoundary A) A := by
  rw [Finset.disjoint_left]
  intro v hv hA
  exact (mem_outerBoundary.mp hv).1 hA

/-- Number of neighbors of $v$ in `Combinatorics.Grid.rectGridGraph` $L$ $L$ lying outside $A$
(literal box-restricted outside degree). -/
def boxOutsideDegree {L : ℕ} (A : Finset (Fin L × Fin L)) (v : Fin L × Fin L) : ℕ :=
  ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v \ A).card

/-- Definitional unfolding of `boxOutsideDegree`. -/
lemma boxOutsideDegree_def {L : ℕ} (A : Finset (Fin L × Fin L)) (v : Fin L × Fin L) :
    boxOutsideDegree A v = ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v \ A).card := rfl

/-- Literal box-restricted inner boundary: vertices in $A$ with exactly one grid neighbor in
$\mathrm{Fin}\,L \times \mathrm{Fin}\,L$ lying outside $A$. -/
def boxInnerBoundary {L : ℕ} (A : Finset (Fin L × Fin L)) : Finset (Fin L × Fin L) :=
  A.filter fun v ↦ boxOutsideDegree A v = 1

/-- Literal box-restricted corner set: vertices in $A$ with exactly two grid neighbors in
$\mathrm{Fin}\,L \times \mathrm{Fin}\,L$ lying outside $A$. -/
def boxCorners {L : ℕ} (A : Finset (Fin L × Fin L)) : Finset (Fin L × Fin L) :=
  A.filter fun v ↦ boxOutsideDegree A v = 2

/-- Literal box-restricted interior: vertices in $A$ with zero grid neighbors in
$\mathrm{Fin}\,L \times \mathrm{Fin}\,L$ lying outside $A$. -/
def boxInterior {L : ℕ} (A : Finset (Fin L × Fin L)) : Finset (Fin L × Fin L) :=
  A.filter fun v ↦ boxOutsideDegree A v = 0

/-- Membership in `boxInterior A` holds if and only if $v \in A$ and every grid neighbor $w$ of $v$
in $\mathrm{Fin}\,L \times \mathrm{Fin}\,L$ belongs to $A$. -/
theorem mem_boxInterior_iff {L : ℕ} {A : Finset (Fin L × Fin L)} {v : Fin L × Fin L} :
    v ∈ boxInterior A ↔
      v ∈ A ∧ ∀ w : Fin L × Fin L, (Combinatorics.Grid.rectGridGraph L L).Adj v w → w ∈ A := by
  simp only [boxInterior, Finset.mem_filter, boxOutsideDegree_def, Finset.card_eq_zero,
    Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff, SimpleGraph.mem_neighborFinset]

/-- Every strictly interior grid vertex $v$ ($0 < v_1$, $v_1 + 1 < L$, $0 < v_2$, $v_2 + 1 < L$)
has degree $4$ in `Combinatorics.Grid.rectGridGraph` $L$ $L$. -/
lemma card_neighborFinset_eq_four_of_interior {L : ℕ} {v : Fin L × Fin L}
    (hv : 0 < v.1.1 ∧ v.1.1 + 1 < L ∧ 0 < v.2.1 ∧ v.2.1 + 1 < L) :
    ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v).card = 4 := by
  have hsub :
      Combinatorics.Grid.gridGraphZ2.neighborFinset
          (Combinatorics.Grid.rectGridToZ2Embedding L L v) ⊆
        Finset.univ.map (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding := by
    intro z hz
    rw [Combinatorics.Grid.gridGraphZ2_neighborFinset, Combinatorics.Grid.mem_gridNeighbors_iff]
      at hz
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
      Combinatorics.Grid.rectGridToZ2Embedding_apply] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨(⟨v.1.1 + 1, by omega⟩, v.2), by ext <;> simp⟩
    · refine ⟨(⟨v.1.1 - 1, by omega⟩, v.2), Prod.ext ?_ rfl⟩
      dsimp only; omega
    · exact ⟨(v.1, ⟨v.2.1 + 1, by omega⟩), by ext <;> simp⟩
    · refine ⟨(v.1, ⟨v.2.1 - 1, by omega⟩), Prod.ext rfl ?_⟩
      dsimp only; omega
  have heq := gridGraphZ2_neighborFinset_inter_map (L := L) Finset.univ v
  rw [Finset.inter_eq_left.mpr hsub, Finset.inter_univ] at heq
  have hcard := congrArg Finset.card heq
  rw [Finset.card_map, Combinatorics.Grid.gridGraphZ2_neighborFinset,
    Combinatorics.Grid.card_gridNeighbors] at hcard
  exact hcard.symm

/-- At any strictly interior grid vertex $v$, `boxOutsideDegree` coincides with
`outsideLatticeDegree`. -/
lemma boxOutsideDegree_eq_outsideLatticeDegree_of_interior_vertex {L : ℕ}
    (A : Finset (Fin L × Fin L)) {v : Fin L × Fin L}
    (hv : 0 < v.1.1 ∧ v.1.1 + 1 < L ∧ 0 < v.2.1 ∧ v.2.1 + 1 < L) :
    boxOutsideDegree A v = outsideLatticeDegree A v := by
  have hsum := Finset.card_sdiff_add_card_inter
    ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v) A
  have hdeg := card_neighborFinset_eq_four_of_interior hv
  rw [boxOutsideDegree_def, outsideLatticeDegree_def, internalDegree_def]
  omega

/-- If every vertex of $A$ lies strictly inside the $L \times L$ grid, `boxOutsideDegree A v`
coincides with `outsideLatticeDegree A v` for all $v \in A$. -/
theorem boxOutsideDegree_eq_outsideLatticeDegree {L : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : ∀ u ∈ A, 0 < u.1.1 ∧ u.1.1 + 1 < L ∧ 0 < u.2.1 ∧ u.2.1 + 1 < L)
    {v : Fin L × Fin L} (hv : v ∈ A) :
    boxOutsideDegree A v = outsideLatticeDegree A v :=
  boxOutsideDegree_eq_outsideLatticeDegree_of_interior_vertex A (hA v hv)

/-- If every vertex of $A$ lies strictly inside the $L \times L$ grid, `boxInnerBoundary A`
coincides with `innerBoundary A`. -/
theorem boxInnerBoundary_eq_innerBoundary {L : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : ∀ v ∈ A, 0 < v.1.1 ∧ v.1.1 + 1 < L ∧ 0 < v.2.1 ∧ v.2.1 + 1 < L) :
    boxInnerBoundary A = innerBoundary A :=
  Finset.filter_congr fun v hv ↦ by
    rw [boxOutsideDegree_eq_outsideLatticeDegree hA hv]

/-- If every vertex of $A$ lies strictly inside the $L \times L$ grid, `boxCorners A` coincides
with `squareCorners A`. -/
theorem boxCorners_eq_squareCorners {L : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : ∀ v ∈ A, 0 < v.1.1 ∧ v.1.1 + 1 < L ∧ 0 < v.2.1 ∧ v.2.1 + 1 < L) :
    boxCorners A = squareCorners A :=
  Finset.filter_congr fun v hv ↦ by
    rw [boxOutsideDegree_eq_outsideLatticeDegree hA hv]

/-- If every vertex of $A$ lies strictly inside the $L \times L$ grid, `boxInterior A` coincides
with `squareInterior A`. -/
theorem boxInterior_eq_squareInterior {L : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : ∀ v ∈ A, 0 < v.1.1 ∧ v.1.1 + 1 < L ∧ 0 < v.2.1 ∧ v.2.1 + 1 < L) :
    boxInterior A = squareInterior A :=
  Finset.filter_congr fun v hv ↦ by
    rw [boxOutsideDegree_eq_outsideLatticeDegree hA hv]

/-- Every vertex of an `IsInteriorSquare` lies strictly inside the $L \times L$ grid. -/
lemma IsInteriorSquare.interior_coords {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsInteriorSquare N A) :
    ∀ v ∈ A, 0 < v.1.1 ∧ v.1.1 + 1 < L ∧ 0 < v.2.1 ∧ v.2.1 + 1 < L := by
  rcases hA with ⟨_, r₀, c₀, hr0, hrL, hc0, hcL, rfl⟩
  intro v hv
  rw [mem_squareSet] at hv
  omega

/-- On an `IsInteriorSquare`, `boxInnerBoundary` coincides with `innerBoundary`. -/
lemma IsInteriorSquare.boxInnerBoundary_eq {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsInteriorSquare N A) : boxInnerBoundary A = innerBoundary A :=
  boxInnerBoundary_eq_innerBoundary hA.interior_coords

/-- On an `IsInteriorSquare`, `boxCorners` coincides with `squareCorners`. -/
lemma IsInteriorSquare.boxCorners_eq {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsInteriorSquare N A) : boxCorners A = squareCorners A :=
  boxCorners_eq_squareCorners hA.interior_coords

/-- On an `IsInteriorSquare`, `boxInterior` coincides with `squareInterior`. -/
lemma IsInteriorSquare.boxInterior_eq {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsInteriorSquare N A) : boxInterior A = squareInterior A :=
  boxInterior_eq_squareInterior hA.interior_coords

/-- Iterated outer peeling operator removing `innerBoundary B ∪ squareCorners B` $t$ times. -/
def peelLayers {L : ℕ} : ℕ → Finset (Fin L × Fin L) → Finset (Fin L × Fin L)
  | 0, B => B
  | t + 1, B => peelLayers t (B \ (innerBoundary B ∪ squareCorners B))

/-- Zero peeling steps leave $B$ unchanged. -/
@[simp, grind =] lemma peelLayers_zero {L : ℕ} (B : Finset (Fin L × Fin L)) :
    peelLayers 0 B = B := rfl

/-- Step-first recursion for `peelLayers`. -/
lemma peelLayers_succ {L : ℕ} (t : ℕ) (B : Finset (Fin L × Fin L)) :
    peelLayers (t + 1) B = peelLayers t (B \ (innerBoundary B ∪ squareCorners B)) := rfl

/-- Step-last recursion for `peelLayers`. -/
lemma peelLayers_succ' {L : ℕ} (t : ℕ) (B : Finset (Fin L × Fin L)) :
    peelLayers (t + 1) B =
      peelLayers t B \ (innerBoundary (peelLayers t B) ∪ squareCorners (peelLayers t B)) := by
  induction t generalizing B with
  | zero => rfl
  | succ t ih => exact ih (B \ (innerBoundary B ∪ squareCorners B))

/-- `peelLayers t B` is always a subset of $B$. -/
lemma peelLayers_subset {L : ℕ} (t : ℕ) (B : Finset (Fin L × Fin L)) :
    peelLayers t B ⊆ B := by
  induction t generalizing B with
  | zero => exact Finset.Subset.refl B
  | succ t ih => exact (ih _).trans Finset.sdiff_subset

/-- The $j$-th concentric ring $R_j(A)$ ($1 \le j \le \lceil N / 2 \rceil$) of an $N \times N$
square $A$, indexed from the innermost center ring $R_1(A)$ outward to $R_{\lceil N / 2 \rceil}(A)
= \delta^{\mathrm{in}}(A) \cup C(A)$ (and empty outside $[1, \lceil N / 2 \rceil]$). -/
def squareRing {L : ℕ} (N : ℕ) (A : Finset (Fin L × Fin L)) (j : ℕ) : Finset (Fin L × Fin L) :=
  if j = 0 ∨ ceilHalf N < j then ∅
  else if j = 1 then peelLayers (ceilHalf N - 1) A
  else innerBoundary (peelLayers (ceilHalf N - j) A) ∪
    squareCorners (peelLayers (ceilHalf N - j) A)

/-- Definitional unfolding of `squareRing`. -/
lemma squareRing_def {L : ℕ} (N : ℕ) (A : Finset (Fin L × Fin L)) (j : ℕ) :
    squareRing N A j =
      if j = 0 ∨ ceilHalf N < j then ∅
      else if j = 1 then peelLayers (ceilHalf N - 1) A
      else innerBoundary (peelLayers (ceilHalf N - j) A) ∪
        squareCorners (peelLayers (ceilHalf N - j) A) := rfl

/-- `squareRing N A 0` is empty. -/
@[simp, grind =] lemma squareRing_zero {L : ℕ} (N : ℕ) (A : Finset (Fin L × Fin L)) :
    squareRing N A 0 = ∅ := by simp [squareRing_def]

/-- `squareRing N A j` is empty for $j > \lceil N / 2 \rceil$. -/
lemma squareRing_of_gt {L : ℕ} {N j : ℕ} (A : Finset (Fin L × Fin L)) (hj : ceilHalf N < j) :
    squareRing N A j = ∅ := by simp [squareRing_def, hj]

/-- Every concentric ring `squareRing N A j` is a subset of $A$. -/
lemma squareRing_subset {L : ℕ} (N : ℕ) (A : Finset (Fin L × Fin L)) (j : ℕ) :
    squareRing N A j ⊆ A := by
  rw [squareRing_def]
  split_ifs with h0 h1
  · exact Finset.empty_subset A
  · exact peelLayers_subset _ A
  · exact Finset.union_subset
      ((innerBoundary_subset _).trans (peelLayers_subset _ A))
      ((squareCorners_subset _).trans (peelLayers_subset _ A))

/-- Iterated peeling identity: for $t < \lceil N / 2 \rceil$, `peelLayers t A` equals $A$ minus the
union of the outer $t$ rings $R_{\lceil N/2 \rceil + 1 - t}(A), \dots, R_{\lceil N/2 \rceil}(A)$. -/
lemma peelLayers_eq_sdiff_biUnion {L N : ℕ} (A : Finset (Fin L × Fin L)) :
    ∀ {t : ℕ}, t < ceilHalf N →
      peelLayers t A = A \ (Finset.Icc (ceilHalf N + 1 - t) (ceilHalf N)).biUnion (squareRing N A)
  | 0, _ => by simp
  | t + 1, ht => by
    have ih := peelLayers_eq_sdiff_biUnion A (Nat.lt_of_succ_lt ht)
    set j := ceilHalf N - t
    have hnot0 : ¬ (j = 0 ∨ ceilHalf N < j) := by omega
    have hne1 : j ≠ 1 := by omega
    have hsub : ceilHalf N - j = t := by omega
    have hring : squareRing N A j =
        innerBoundary (peelLayers t A) ∪ squareCorners (peelLayers t A) := by
      rw [squareRing_def]; simp [hnot0, hne1, hsub]
    have hIcc : Finset.Icc (ceilHalf N + 1 - (t + 1)) (ceilHalf N) =
        insert j (Finset.Icc (ceilHalf N + 1 - t) (ceilHalf N)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [peelLayers_succ', ← hring, ih, hIcc, Finset.biUnion_insert]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

/-- Outermost ring identity ($j = \lceil N / 2 \rceil$ for $N \ge 3$):
$R_{\lceil N / 2 \rceil}(A) = \delta^{\mathrm{in}}(A) \cup C(A)$. -/
theorem squareRing_top {L N : ℕ} (hN : 3 ≤ N) (A : Finset (Fin L × Fin L)) :
    squareRing N A (ceilHalf N) = innerBoundary A ∪ squareCorners A := by
  have hm : 2 ≤ ceilHalf N := two_le_ceilHalf hN
  have hne0 : ceilHalf N ≠ 0 := by omega
  have hne1 : ceilHalf N ≠ 1 := by omega
  rw [squareRing_def]; simp [hne0, hne1]

/-- Intermediate ring identity ($2 \le j < \lceil N / 2 \rceil$ for $N \ge 3$):
$R_j(A) = \delta^{\mathrm{in}}(A \setminus \bigcup_{k = j + 1}^{\lceil N / 2 \rceil} R_k(A))
\cup C(A \setminus \bigcup_{k = j + 1}^{\lceil N / 2 \rceil} R_k(A))$. -/
theorem squareRing_mid {L N : ℕ} (hN : 3 ≤ N) (A : Finset (Fin L × Fin L)) {j : ℕ}
    (hj2 : 2 ≤ j) (hjm : j < ceilHalf N) :
    squareRing N A j =
      innerBoundary (A \ (Finset.Icc (j + 1) (ceilHalf N)).biUnion (squareRing N A)) ∪
        squareCorners (A \ (Finset.Icc (j + 1) (ceilHalf N)).biUnion (squareRing N A)) := by
  have hm : 2 ≤ ceilHalf N := two_le_ceilHalf hN
  have ht : ceilHalf N - j < ceilHalf N := Nat.sub_lt (by omega) (by omega)
  have hpeel := peelLayers_eq_sdiff_biUnion (N := N) A ht
  have hidx : ceilHalf N + 1 - (ceilHalf N - j) = j + 1 := by omega
  rw [hidx] at hpeel
  have hnot0 : ¬ (j = 0 ∨ ceilHalf N < j) := by omega
  have hne1 : j ≠ 1 := by omega
  rw [squareRing_def]; simp [hnot0, hne1, hpeel]

/-- Center ring identity ($j = 1$ for $N \ge 1$):
$R_1(A) = A \setminus \bigcup_{k = 2}^{\lceil N / 2 \rceil} R_k(A)$. -/
theorem squareRing_one {L N : ℕ} (hN : 1 ≤ N) (A : Finset (Fin L × Fin L)) :
    squareRing N A 1 = A \ (Finset.Icc 2 (ceilHalf N)).biUnion (squareRing N A) := by
  have hm : 1 ≤ ceilHalf N := one_le_ceilHalf hN
  have ht : ceilHalf N - 1 < ceilHalf N := by omega
  have hpeel := peelLayers_eq_sdiff_biUnion (N := N) A ht
  have hidx : ceilHalf N + 1 - (ceilHalf N - 1) = 2 := by omega
  rw [hidx] at hpeel
  have hnot : ¬ ceilHalf N < 1 := by omega
  rw [squareRing_def]; simp [hnot, hpeel]

/-- Box-restricted iterated peeling operator removing `boxInnerBoundary B ∪ boxCorners B`
$t$ times. -/
def boxPeelLayers {L : ℕ} : ℕ → Finset (Fin L × Fin L) → Finset (Fin L × Fin L)
  | 0, B => B
  | t + 1, B => boxPeelLayers t (B \ (boxInnerBoundary B ∪ boxCorners B))

/-- Box-restricted concentric ring $R_j^{\mathrm{box}}(A)$ defined using `boxInnerBoundary` and
`boxCorners`. -/
def boxSquareRing {L : ℕ} (N : ℕ) (A : Finset (Fin L × Fin L)) (j : ℕ) : Finset (Fin L × Fin L) :=
  if j = 0 ∨ ceilHalf N < j then ∅
  else if j = 1 then boxPeelLayers (ceilHalf N - 1) A
  else boxInnerBoundary (boxPeelLayers (ceilHalf N - j) A) ∪
    boxCorners (boxPeelLayers (ceilHalf N - j) A)

/-- If every vertex of $A$ lies strictly inside the $L \times L$ grid, `boxPeelLayers t A`
coincides with `peelLayers t A` for all $t$. -/
lemma boxPeelLayers_eq_peelLayers {L : ℕ} :
    ∀ (t : ℕ) {A : Finset (Fin L × Fin L)},
      (∀ v ∈ A, 0 < v.1.1 ∧ v.1.1 + 1 < L ∧ 0 < v.2.1 ∧ v.2.1 + 1 < L) →
        boxPeelLayers t A = peelLayers t A
  | 0, _, _ => rfl
  | t + 1, A, hA => by
    rw [boxPeelLayers, peelLayers_succ, boxInnerBoundary_eq_innerBoundary hA,
      boxCorners_eq_squareCorners hA]
    exact boxPeelLayers_eq_peelLayers t fun v hv ↦ hA v (Finset.sdiff_subset hv)

/-- On an interior square (`IsInteriorSquare N A`), `boxSquareRing` coincides identically with
`squareRing` for every ring index $j$. -/
theorem boxSquareRing_eq_squareRing_of_isInteriorSquare {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsInteriorSquare N A) (j : ℕ) :
    boxSquareRing N A j = squareRing N A j := by
  have hint := hA.interior_coords
  rw [boxSquareRing, squareRing_def]
  split_ifs with h0 h1
  · rfl
  · exact boxPeelLayers_eq_peelLayers _ hint
  · have hpeel := boxPeelLayers_eq_peelLayers (ceilHalf N - j) hint
    have hint' : ∀ v ∈ peelLayers (ceilHalf N - j) A,
        0 < v.1.1 ∧ v.1.1 + 1 < L ∧ 0 < v.2.1 ∧ v.2.1 + 1 < L :=
      fun v hv ↦ hint v (peelLayers_subset _ A hv)
    rw [hpeel, boxInnerBoundary_eq_innerBoundary hint', boxCorners_eq_squareCorners hint']

/-! ### Exact geometry, peeling, degrees, and connectedness of `squareSet` -/

private lemma mem_map_squareSet_iff {L r₀ c₀ N : ℕ} (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L)
    {z : ℤ × ℤ} :
    z ∈ (squareSet L r₀ c₀ N).map (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding ↔
      (r₀ : ℤ) ≤ z.1 ∧ z.1 < (r₀ : ℤ) + N ∧ (c₀ : ℤ) ≤ z.2 ∧ z.2 < (c₀ : ℤ) + N := by
  simp only [Finset.mem_map, mem_squareSet, RelEmbedding.coe_toEmbedding,
    Combinatorics.Grid.rectGridToZ2Embedding_apply]
  constructor
  · rintro ⟨u, ⟨h1, h2, h3, h4⟩, rfl⟩; dsimp only; omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(⟨z.1.toNat, by omega⟩, ⟨z.2.toNat, by omega⟩), by dsimp only; omega, ?_⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

private lemma card_gridNeighbors_filter (z : ℤ × ℤ) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    ((Combinatorics.Grid.gridNeighbors z).filter P).card =
      (if P (z.1 - 1, z.2) then 1 else 0) + (if P (z.1 + 1, z.2) then 1 else 0) +
        (if P (z.1, z.2 - 1) then 1 else 0) + (if P (z.1, z.2 + 1) then 1 else 0) := by
  rw [Combinatorics.Grid.gridNeighbors_def]
  have h1 : (z.1 + 1, z.2) ∉ ({(z.1 - 1, z.2), (z.1, z.2 + 1), (z.1, z.2 - 1)} : Finset (ℤ × ℤ)) :=
    by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega
  have h2 : (z.1 - 1, z.2) ∉ ({(z.1, z.2 + 1), (z.1, z.2 - 1)} : Finset (ℤ × ℤ)) :=
    by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega
  have h3 : (z.1, z.2 + 1) ∉ ({(z.1, z.2 - 1)} : Finset (ℤ × ℤ)) :=
    by simp only [Finset.mem_singleton, Prod.ext_iff]; omega
  rw [Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  omega

private lemma internalDegree_squareSet_raw {L r₀ c₀ N : ℕ} (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L)
    (v : Fin L × Fin L) :
    internalDegree (squareSet L r₀ c₀ N) v =
      (if r₀ ≤ (v.1 : ℤ) - 1 ∧ (v.1 : ℤ) - 1 < r₀ + N ∧
          (c₀ : ℤ) ≤ v.2 ∧ (v.2 : ℤ) < c₀ + N then 1 else 0) +
      (if (r₀ : ℤ) ≤ v.1 + 1 ∧ (v.1 : ℤ) + 1 < r₀ + N ∧
          (c₀ : ℤ) ≤ v.2 ∧ (v.2 : ℤ) < c₀ + N then 1 else 0) +
      (if (r₀ : ℤ) ≤ v.1 ∧ (v.1 : ℤ) < r₀ + N ∧
          c₀ ≤ (v.2 : ℤ) - 1 ∧ (v.2 : ℤ) - 1 < c₀ + N then 1 else 0) +
      (if (r₀ : ℤ) ≤ v.1 ∧ (v.1 : ℤ) < r₀ + N ∧
          (c₀ : ℤ) ≤ v.2 + 1 ∧ (v.2 : ℤ) + 1 < c₀ + N then 1 else 0) := by
  have hcard : internalDegree (squareSet L r₀ c₀ N) v =
      ((Combinatorics.Grid.gridNeighbors
          (Combinatorics.Grid.rectGridToZ2Embedding L L v)).filter
        (· ∈ (squareSet L r₀ c₀ N).map
          (Combinatorics.Grid.rectGridToZ2Embedding L L).toEmbedding)).card := by
    rw [Finset.filter_mem_eq_inter, ← Combinatorics.Grid.gridGraphZ2_neighborFinset,
      gridGraphZ2_neighborFinset_inter_map, Finset.card_map, internalDegree_def]
  rw [hcard, card_gridNeighbors_filter]
  simp only [mem_map_squareSet_iff hr hc, Combinatorics.Grid.rectGridToZ2Embedding_apply]

/-- Boundary-indicator formula for `internalDegree (squareSet L r₀ c₀ N) v` at any vertex
$v \in \mathrm{squareSet}\,L\,r_0\,c_0\,N$. -/
theorem internalDegree_squareSet {L r₀ c₀ N : ℕ} (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L)
    {v : Fin L × Fin L} (hv : v ∈ squareSet L r₀ c₀ N) :
    internalDegree (squareSet L r₀ c₀ N) v =
      (if v.1.1 = r₀ then 0 else 1) + (if v.1.1 + 1 = r₀ + N then 0 else 1) +
        (if v.2.1 = c₀ then 0 else 1) + (if v.2.1 + 1 = c₀ + N then 0 else 1) := by
  rw [mem_squareSet] at hv
  rw [internalDegree_squareSet_raw hr hc v]
  have h1 : (if r₀ ≤ (v.1 : ℤ) - 1 ∧ (v.1 : ℤ) - 1 < r₀ + N ∧
      (c₀ : ℤ) ≤ v.2 ∧ (v.2 : ℤ) < c₀ + N then 1 else 0) =
      if v.1.1 = r₀ then 0 else 1 := by split_ifs <;> omega
  have h2 : (if (r₀ : ℤ) ≤ v.1 + 1 ∧ (v.1 : ℤ) + 1 < r₀ + N ∧
      (c₀ : ℤ) ≤ v.2 ∧ (v.2 : ℤ) < c₀ + N then 1 else 0) =
      if v.1.1 + 1 = r₀ + N then 0 else 1 := by split_ifs <;> omega
  have h3 : (if (r₀ : ℤ) ≤ v.1 ∧ (v.1 : ℤ) < r₀ + N ∧
      c₀ ≤ (v.2 : ℤ) - 1 ∧ (v.2 : ℤ) - 1 < c₀ + N then 1 else 0) =
      if v.2.1 = c₀ then 0 else 1 := by split_ifs <;> omega
  have h4 : (if (r₀ : ℤ) ≤ v.1 ∧ (v.1 : ℤ) < r₀ + N ∧
      (c₀ : ℤ) ≤ v.2 + 1 ∧ (v.2 : ℤ) + 1 < c₀ + N then 1 else 0) =
      if v.2.1 + 1 = c₀ + N then 0 else 1 := by split_ifs <;> omega
  rw [h1, h2, h3, h4]

/-- Boundary-indicator formula for `outsideLatticeDegree (squareSet L r₀ c₀ N) v` at any vertex
$v \in \mathrm{squareSet}\,L\,r_0\,c_0\,N$. -/
theorem outsideLatticeDegree_squareSet {L r₀ c₀ N : ℕ} (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L)
    {v : Fin L × Fin L} (hv : v ∈ squareSet L r₀ c₀ N) :
    outsideLatticeDegree (squareSet L r₀ c₀ N) v =
      (if v.1.1 = r₀ then 1 else 0) + (if v.1.1 + 1 = r₀ + N then 1 else 0) +
        (if v.2.1 = c₀ then 1 else 0) + (if v.2.1 + 1 = c₀ + N then 1 else 0) := by
  rw [outsideLatticeDegree_def, internalDegree_squareSet hr hc hv]
  split_ifs <;> omega

/-- Every vertex outside `squareSet L r₀ c₀ N` has at most one neighbor inside the square. -/
lemma internalDegree_squareSet_le_one_of_notMem {L r₀ c₀ N : ℕ}
    (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L) {v : Fin L × Fin L}
    (hv : v ∉ squareSet L r₀ c₀ N) :
    internalDegree (squareSet L r₀ c₀ N) v ≤ 1 := by
  rw [mem_squareSet] at hv; rw [internalDegree_squareSet_raw hr hc v]; split_ifs <;> omega

/-- Every vertex outside an $N \times N$ square $A$ (`IsSquareSet N A`) has
`internalDegree A v ≤ 1`. -/
theorem internalDegree_le_one_of_notMem {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) {v : Fin L × Fin L} (hv : v ∉ A) :
    internalDegree A v ≤ 1 := by
  rcases hA with ⟨_, r₀, c₀, hr, hc, rfl⟩
  exact internalDegree_squareSet_le_one_of_notMem hr hc hv

/-- Every vertex in `outerBoundary A` of an $N \times N$ square $A$ (`IsSquareSet N A`) has
`internalDegree A v = 1`. -/
theorem internalDegree_outerBoundary_eq_one {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) {v : Fin L × Fin L} (hv : v ∈ outerBoundary A) :
    internalDegree A v = 1 := by
  rcases mem_outerBoundary.mp hv with ⟨hnotMem, w, hwA, hadj⟩
  have hle : internalDegree A v ≤ 1 := internalDegree_le_one_of_notMem hA hnotMem
  have hpos : 1 ≤ internalDegree A v := by
    rw [internalDegree_def]
    exact Finset.one_le_card.mpr ⟨w, Finset.mem_inter.mpr ⟨by simpa using hadj, hwA⟩⟩
  omega

/-- For any square `squareSet L r₀ c₀ N` inside $\mathrm{Fin}\,L \times \mathrm{Fin}\,L$,
`squareInterior (squareSet L r₀ c₀ N)` is the concentric $(N - 2) \times (N - 2)$ square anchored
at $(r_0 + 1, c_0 + 1)$. -/
theorem squareInterior_squareSet {L r₀ c₀ N : ℕ} (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L) :
    squareInterior (squareSet L r₀ c₀ N) = squareSet L (r₀ + 1) (c₀ + 1) (N - 2) := by
  ext v; constructor
  · intro hv
    rcases mem_squareInterior.mp hv with ⟨hvA, hdeg⟩
    rw [outsideLatticeDegree_squareSet hr hc hvA] at hdeg
    rw [mem_squareSet] at hvA ⊢; split_ifs at hdeg <;> omega
  · intro hv
    rw [mem_squareSet] at hv
    have hvA : v ∈ squareSet L r₀ c₀ N := by rw [mem_squareSet]; omega
    rw [mem_squareInterior, outsideLatticeDegree_squareSet hr hc hvA]
    refine ⟨hvA, ?_⟩; split_ifs <;> omega

/-- A $1 \times 1$ square has empty `squareInterior`. -/
@[simp] lemma squareInterior_squareSet_one {L r₀ c₀ : ℕ} (hr : r₀ + 1 ≤ L) (hc : c₀ + 1 ≤ L) :
    squareInterior (squareSet L r₀ c₀ 1) = ∅ := by
  rw [squareInterior_squareSet hr hc, Nat.sub_eq_zero_of_le (by omega), squareSet_zero]

/-- A $2 \times 2$ square has empty `squareInterior`. -/
@[simp] lemma squareInterior_squareSet_two {L r₀ c₀ : ℕ} (hr : r₀ + 2 ≤ L) (hc : c₀ + 2 ≤ L) :
    squareInterior (squareSet L r₀ c₀ 2) = ∅ := by
  rw [squareInterior_squareSet hr hc, Nat.sub_self, squareSet_zero]

/-- Every vertex of a $2 \times 2$ square is a corner: `squareCorners A = A`. -/
lemma squareCorners_squareSet_two {L r₀ c₀ : ℕ} (hr : r₀ + 2 ≤ L) (hc : c₀ + 2 ≤ L) :
    squareCorners (squareSet L r₀ c₀ 2) = squareSet L r₀ c₀ 2 := by
  ext v; simp only [mem_squareCorners, and_iff_left_iff_imp]; intro hv
  rw [outsideLatticeDegree_squareSet hr hc hv]; rw [mem_squareSet] at hv
  have h1 : v.1.1 = r₀ ∨ v.1.1 + 1 = r₀ + 2 := by omega
  have h2 : v.2.1 = c₀ ∨ v.2.1 + 1 = c₀ + 2 := by omega
  split_ifs <;> omega

/-- A $2 \times 2$ square has empty `innerBoundary`. -/
@[simp] lemma innerBoundary_squareSet_two {L r₀ c₀ : ℕ} (hr : r₀ + 2 ≤ L) (hc : c₀ + 2 ≤ L) :
    innerBoundary (squareSet L r₀ c₀ 2) = ∅ := by
  ext v; simp only [mem_innerBoundary, Finset.notMem_empty, iff_false, not_and]; intro hv h1
  have hc2 : v ∈ squareCorners (squareSet L r₀ c₀ 2) := by rwa [squareCorners_squareSet_two hr hc]
  rw [mem_squareCorners] at hc2; omega

/-- For $N = 1$, the single ring `squareRing 1 A 1` equals $A$. -/
@[simp] lemma squareRing_one_one {L : ℕ} (A : Finset (Fin L × Fin L)) :
    squareRing 1 A 1 = A := by simp [squareRing_def]

/-- For $N = 2$, the single ring `squareRing 2 A 1` equals $A$. -/
@[simp] lemma squareRing_two_one {L : ℕ} (A : Finset (Fin L × Fin L)) :
    squareRing 2 A 1 = A := by simp [squareRing_def]

/-- For $N \ge 3$, the interior of an $N \times N$ square (`IsSquareSet N A`) is an
$(N - 2) \times (N - 2)$ square (`IsSquareSet (N - 2) (squareInterior A)`). -/
theorem IsSquareSet.squareInterior {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) (hN : 3 ≤ N) :
    IsSquareSet (N - 2) (squareInterior A) := by
  rcases hA with ⟨_, r₀, c₀, hr, hc, rfl⟩
  exact ⟨by omega, r₀ + 1, c₀ + 1, by omega, by omega, squareInterior_squareSet hr hc⟩

/-- For $N \ge 2$, every vertex of `squareSet L r₀ c₀ N` has `outsideLatticeDegree ≤ 2`, so $A$
is partitioned into `squareInterior A`, `innerBoundary A`, and `squareCorners A`. -/
theorem squareInterior_union_innerBoundary_union_squareCorners {L r₀ c₀ N : ℕ}
    (hN : 2 ≤ N) (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L) :
    squareInterior (squareSet L r₀ c₀ N) ∪
        innerBoundary (squareSet L r₀ c₀ N) ∪
        squareCorners (squareSet L r₀ c₀ N) =
      squareSet L r₀ c₀ N := by
  ext v; simp only [Finset.mem_union, mem_squareInterior, mem_innerBoundary, mem_squareCorners]
  constructor
  · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  · intro hv
    have hdeg := outsideLatticeDegree_squareSet hr hc hv
    have hv' := mem_squareSet.mp hv
    have hle : outsideLatticeDegree (squareSet L r₀ c₀ N) v ≤ 2 := by rw [hdeg]; split_ifs <;> omega
    rcases (by omega : outsideLatticeDegree (squareSet L r₀ c₀ N) v = 0 ∨
        outsideLatticeDegree (squareSet L r₀ c₀ N) v = 1 ∨
        outsideLatticeDegree (squareSet L r₀ c₀ N) v = 2) with h0 | h1 | h2
    · exact Or.inl (Or.inl ⟨hv, h0⟩)
    · exact Or.inl (Or.inr ⟨hv, h1⟩)
    · exact Or.inr ⟨hv, h2⟩

/-- For $N \ge 2$, removing `innerBoundary A ∪ squareCorners A` from an $N \times N$ square $A$
leaves `squareInterior A`. -/
theorem sdiff_innerBoundary_union_squareCorners {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hN : 2 ≤ N) (hA : IsSquareSet N A) :
    A \ (innerBoundary A ∪ squareCorners A) = squareInterior A := by
  rcases hA with ⟨_, r₀, c₀, hr, hc, rfl⟩
  have hunion := squareInterior_union_innerBoundary_union_squareCorners hN hr hc
  have hd1 := disjoint_squareInterior_innerBoundary (squareSet L r₀ c₀ N)
  have hd2 := disjoint_squareInterior_squareCorners (squareSet L r₀ c₀ N)
  ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
  · rintro ⟨hvA, hnot⟩
    rw [← hunion, Finset.mem_union, Finset.mem_union] at hvA
    rcases hvA with (hi | hb) | hc'
    · exact hi
    · exact False.elim (hnot (Or.inl hb))
    · exact False.elim (hnot (Or.inr hc'))
  · intro hi
    refine ⟨squareInterior_subset _ hi, ?_⟩
    rintro (hb | hc')
    · exact Finset.disjoint_left.mp hd1 hi hb
    · exact Finset.disjoint_left.mp hd2 hi hc'

/-- Coordinate characterization of `squareCorners (squareSet L r₀ c₀ N)` for $N \ge 2$. -/
lemma mem_squareCorners_squareSet_iff {L r₀ c₀ N : ℕ} (hN : 2 ≤ N)
    (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L) {v : Fin L × Fin L} :
    v ∈ squareCorners (squareSet L r₀ c₀ N) ↔
      (v.1.1 = r₀ ∨ v.1.1 = r₀ + N - 1) ∧ (v.2.1 = c₀ ∨ v.2.1 = c₀ + N - 1) := by
  constructor
  · intro hv
    rcases mem_squareCorners.mp hv with ⟨hvA, hdeg⟩
    rw [outsideLatticeDegree_squareSet hr hc hvA] at hdeg
    rw [mem_squareSet] at hvA; split_ifs at hdeg <;> omega
  · intro h
    have hvA : v ∈ squareSet L r₀ c₀ N := by rw [mem_squareSet]; omega
    rw [mem_squareCorners, outsideLatticeDegree_squareSet hr hc hvA]
    refine ⟨hvA, ?_⟩; split_ifs <;> omega

/-- For $N \ge 2$, `squareCorners (squareSet L r₀ c₀ N)` has cardinality $4$. -/
theorem card_squareCorners_squareSet {L r₀ c₀ N : ℕ} (hN : 2 ≤ N)
    (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L) :
    (squareCorners (squareSet L r₀ c₀ N)).card = 4 := by
  let tl : Fin L × Fin L := (⟨r₀, by omega⟩, ⟨c₀, by omega⟩)
  let tr : Fin L × Fin L := (⟨r₀, by omega⟩, ⟨c₀ + N - 1, by omega⟩)
  let bl : Fin L × Fin L := (⟨r₀ + N - 1, by omega⟩, ⟨c₀, by omega⟩)
  let br : Fin L × Fin L := (⟨r₀ + N - 1, by omega⟩, ⟨c₀ + N - 1, by omega⟩)
  have heq : squareCorners (squareSet L r₀ c₀ N) = {tl, tr, bl, br} := by
    ext ⟨⟨r, hrL⟩, ⟨c, hcL⟩⟩; rw [mem_squareCorners_squareSet_iff hN hr hc]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, tl, tr, bl, br]
    omega
  have h1 : tl ∉ ({tr, bl, br} : Finset (Fin L × Fin L)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, tl, tr, bl, br]
    omega
  have h2 : tr ∉ ({bl, br} : Finset (Fin L × Fin L)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, tr, bl, br]
    omega
  have h3 : bl ∉ ({br} : Finset (Fin L × Fin L)) := by
    simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, bl, br]; omega
  rw [heq, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- For $N \ge 3$, `innerBoundary (squareSet L r₀ c₀ N)` has cardinality $4 (N - 2)$. -/
theorem card_innerBoundary_squareSet {L r₀ c₀ N : ℕ} (hN : 3 ≤ N)
    (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L) :
    (innerBoundary (squareSet L r₀ c₀ N)).card = 4 * (N - 2) := by
  have hN2 : 2 ≤ N := by omega
  have hunion := congrArg Finset.card
    (squareInterior_union_innerBoundary_union_squareCorners hN2 hr hc)
  have hd_int_ib := disjoint_squareInterior_innerBoundary (squareSet L r₀ c₀ N)
  have hd_left_c :
      Disjoint (squareInterior (squareSet L r₀ c₀ N) ∪ innerBoundary (squareSet L r₀ c₀ N))
        (squareCorners (squareSet L r₀ c₀ N)) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_squareInterior_squareCorners (squareSet L r₀ c₀ N),
        disjoint_innerBoundary_squareCorners (squareSet L r₀ c₀ N)⟩
  rw [Finset.card_union_of_disjoint hd_left_c, Finset.card_union_of_disjoint hd_int_ib,
    card_squareSet hr hc, squareInterior_squareSet hr hc,
    card_squareSet (by omega) (by omega), card_squareCorners_squareSet hN2 hr hc] at hunion
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hsub : m + 3 - 2 = m + 1 := by omega
  rw [hsub] at hunion ⊢
  have hring : (m + 3) ^ 2 = (m + 1) ^ 2 + 4 * (m + 1) + 4 := by ring
  omega

/-- Iterated peeling on `squareSet L r₀ c₀ N` for $2 t \le N$: removing $t$ outer layers yields the
concentric $(N - 2 t) \times (N - 2 t)$ square anchored at $(r_0 + t, c_0 + t)$. -/
theorem peelLayers_squareSet {L : ℕ} :
    ∀ (t : ℕ) {r₀ c₀ N : ℕ}, 2 * t ≤ N → r₀ + N ≤ L → c₀ + N ≤ L →
      peelLayers t (squareSet L r₀ c₀ N) = squareSet L (r₀ + t) (c₀ + t) (N - 2 * t)
  | 0, r₀, c₀, N, _, _, _ => by simp
  | t + 1, r₀, c₀, N, htN, hr, hc => by
    have hA : IsSquareSet N (squareSet L r₀ c₀ N) := ⟨by omega, r₀, c₀, hr, hc, rfl⟩
    rw [peelLayers_succ, sdiff_innerBoundary_union_squareCorners (by omega) hA,
      squareInterior_squareSet hr hc, peelLayers_squareSet t (by omega) (by omega) (by omega)]
    have hr' : r₀ + 1 + t = r₀ + (t + 1) := by omega
    have hc' : c₀ + 1 + t = c₀ + (t + 1) := by omega
    have hN' : N - 2 - 2 * t = N - 2 * (t + 1) := by omega
    rw [hr', hc', hN']

/-- Peeling ring shift: for $N \ge 3$ and $1 \le j \le \lceil N / 2 \rceil - 1$, the $j$-th ring of
an $N \times N$ square $A$ coincides with the $j$-th ring of its $(N - 2) \times (N - 2)$ interior
`squareInterior A`. -/
theorem squareRing_eq_squareRing_squareInterior {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) (hN : 3 ≤ N) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ ceilHalf N - 1) :
    squareRing N A j = squareRing (N - 2) (squareInterior A) j := by
  have hceil : ceilHalf N = ceilHalf (N - 2) + 1 := by
    have h2 : N - 2 + 2 = N := by omega
    rw [← ceilHalf_add_two (N - 2), h2]
  have hsdiff := sdiff_innerBoundary_union_squareCorners (by omega) hA
  have hnot0_N : ¬ (j = 0 ∨ ceilHalf N < j) := by omega
  have hnot0_sub : ¬ (j = 0 ∨ ceilHalf (N - 2) < j) := by omega
  by_cases hj_one : j = 1
  · subst hj_one
    have hstep : ceilHalf N - 1 = (ceilHalf (N - 2) - 1) + 1 := by omega
    have hn1 : ¬ ceilHalf N < 1 := by omega
    have hn2 : ¬ ceilHalf (N - 2) < 1 := by omega
    rw [squareRing_def, squareRing_def]; simp [hn1, hn2, hstep, peelLayers_succ, hsdiff]
  · have hstep : ceilHalf N - j = (ceilHalf (N - 2) - j) + 1 := by omega
    rw [squareRing_def, squareRing_def]
    simp [hnot0_N, hnot0_sub, hj_one, hstep, peelLayers_succ, hsdiff]

/-- Concentric subsquare union formula: for $1 \le k \le \lceil N / 2 \rceil$ (with $N \ge 1$), the
union $\bigcup_{j = 1}^k R_j(A)$ of the innermost $k$ rings of `squareSet L r₀ c₀ N` is the
concentric square of side length $N - 2 (\lceil N / 2 \rceil - k)$ anchored at
$(r_0 + (\lceil N / 2 \rceil - k), c_0 + (\lceil N / 2 \rceil - k))$. -/
theorem biUnion_squareRing_squareSet {L r₀ c₀ N k : ℕ} (hN : 1 ≤ N)
    (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L) (hk1 : 1 ≤ k) (hkm : k ≤ ceilHalf N) :
    (Finset.Icc 1 k).biUnion (squareRing N (squareSet L r₀ c₀ N)) =
      squareSet L (r₀ + (ceilHalf N - k)) (c₀ + (ceilHalf N - k))
        (N - 2 * (ceilHalf N - k)) := by
  set A := squareSet L r₀ c₀ N
  have ht_lt : ceilHalf N - k < ceilHalf N := by omega
  have h2t : 2 * (ceilHalf N - k) ≤ N := by
    have hkm' := hkm; rw [ceilHalf_def] at hkm' ⊢; omega
  rw [← peelLayers_squareSet (ceilHalf N - k) h2t hr hc,
    peelLayers_eq_sdiff_biUnion (N := N) A ht_lt]
  have hidx : ceilHalf N + 1 - (ceilHalf N - k) = k + 1 := by omega
  rw [hidx]
  have hr1 := squareRing_one hN A
  have hIcc_split :
      Finset.Icc 2 (ceilHalf N) = Finset.Icc 2 k ∪ Finset.Icc (k + 1) (ceilHalf N) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_one : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsub_lower : (Finset.Icc 2 k).biUnion (squareRing N A) ⊆ A :=
    Finset.biUnion_subset.mpr fun j _ ↦ squareRing_subset N A j
  have hdisj_rings :
      Disjoint ((Finset.Icc 2 k).biUnion (squareRing N A))
        ((Finset.Icc (k + 1) (ceilHalf N)).biUnion (squareRing N A)) := by
    rw [Finset.disjoint_left]
    intro v hv_low hv_up
    rcases Finset.mem_biUnion.mp hv_low with ⟨j, hj_mem, hvj⟩
    rcases Finset.mem_biUnion.mp hv_up with ⟨m, hm_mem, hvm⟩
    rw [Finset.mem_Icc] at hj_mem hm_mem
    have hj_lt : j < ceilHalf N := lt_of_lt_of_le (by omega : j < m) hm_mem.2
    have hN3 : 3 ≤ N := by rw [ceilHalf_def] at hj_lt; omega
    rw [squareRing_mid hN3 A hj_mem.1 hj_lt] at hvj
    have hv_sdiff : v ∈ A \ (Finset.Icc (j + 1) (ceilHalf N)).biUnion (squareRing N A) := by
      rcases Finset.mem_union.mp hvj with hb | hc'
      · exact innerBoundary_subset _ hb
      · exact squareCorners_subset _ hc'
    exact (Finset.mem_sdiff.mp hv_sdiff).2
      (Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, hm_mem.2⟩, hvm⟩)
  rw [hIcc_one, Finset.biUnion_insert, hr1, hIcc_split, Finset.union_biUnion]
  ext v
  have hA_low : v ∈ (Finset.Icc 2 k).biUnion (squareRing N A) → v ∈ A := fun h ↦ hsub_lower h
  have hdisj_v :
      v ∈ (Finset.Icc 2 k).biUnion (squareRing N A) →
        v ∉ (Finset.Icc (k + 1) (ceilHalf N)).biUnion (squareRing N A) :=
    fun h ↦ Finset.disjoint_left.mp hdisj_rings h
  simp only [Finset.mem_union, Finset.mem_sdiff]; tauto

/-- Side-length lower bound for concentric subsquares: when $1 \le k \le \lceil N / 2 \rceil$,
$1 \le N - 2 (\lceil N / 2 \rceil - k)$. -/
lemma one_le_subsquare_side {N k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ ceilHalf N) :
    1 ≤ N - 2 * (ceilHalf N - k) := by rw [ceilHalf_def] at hkm ⊢; omega

/-- Side-length lower bound for $k \ge 2$: when $2 \le k \le \lceil N / 2 \rceil$, the concentric
subsquare side length satisfies $3 \le N - 2 (\lceil N / 2 \rceil - k)$. -/
lemma three_le_subsquare_side {N k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N) :
    3 ≤ N - 2 * (ceilHalf N - k) := by rw [ceilHalf_def] at hkm ⊢; omega

/-- Odd-$N$ formula for the $k$-th concentric subsquare side length ($2 k - 1$). -/
lemma subsquare_side_of_odd {N k : ℕ} (hN : Odd N) (hkm : k ≤ ceilHalf N) :
    N - 2 * (ceilHalf N - k) = 2 * k - 1 := by have h2 := two_mul_ceilHalf_of_odd hN; omega

/-- Even-$N$ formula for the $k$-th concentric subsquare side length ($2 k$). -/
lemma subsquare_side_of_even {N k : ℕ} (hN : Even N) (hkm : k ≤ ceilHalf N) :
    N - 2 * (ceilHalf N - k) = 2 * k := by have h2 := two_mul_ceilHalf_of_even hN; omega

/-- For any $N \times N$ square $A$ (`IsSquareSet N A`) and $1 \le k \le \lceil N / 2 \rceil$,
$\bigcup_{j = 1}^k R_j(A)$ is an $(N - 2 (\lceil N / 2 \rceil - k)) \times
(N - 2 (\lceil N / 2 \rceil - k))$ square. -/
theorem IsSquareSet.biUnion_squareRing {L N k : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) (hk1 : 1 ≤ k) (hkm : k ≤ ceilHalf N) :
    IsSquareSet (N - 2 * (ceilHalf N - k)) ((Finset.Icc 1 k).biUnion (squareRing N A)) := by
  rcases hA with ⟨hN, r₀, c₀, hr, hc, rfl⟩
  refine ⟨one_le_subsquare_side hk1 hkm,
    r₀ + (ceilHalf N - k), c₀ + (ceilHalf N - k), ?_, ?_,
    biUnion_squareRing_squareSet hN hr hc hk1 hkm⟩ <;>
  · rw [ceilHalf_def] at hkm ⊢; omega

/-- For $2 \le k \le \lceil N / 2 \rceil$, the corners of the $k$-th concentric subsquare
$\bigcup_{j = 1}^k R_j(A)$ lie in the $k$-th ring $R_k(A)$. -/
theorem squareCorners_biUnion_subset_squareRing {L N k : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N) :
    squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A)) ⊆ squareRing N A k := by
  rcases hA with ⟨hN, r₀, c₀, hr, hc, rfl⟩
  have h2t : 2 * (ceilHalf N - k) ≤ N := by
    have hkm' := hkm; rw [ceilHalf_def] at hkm' ⊢; omega
  rw [biUnion_squareRing_squareSet hN hr hc (by omega) hkm,
    ← peelLayers_squareSet (ceilHalf N - k) h2t hr hc]
  have hnot0 : ¬ (k = 0 ∨ ceilHalf N < k) := by omega
  have hne1 : k ≠ 1 := by omega
  rw [squareRing_def]; simp [hnot0, hne1]

/-- Partition union identity: for any $N \times N$ square $A$ (`IsSquareSet N A`), the rings
$R_1(A), \dots, R_{\lceil N / 2 \rceil}(A)$ cover $A$. -/
theorem biUnion_squareRing_eq_self {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) :
    (Finset.Icc 1 (ceilHalf N)).biUnion (squareRing N A) = A := by
  rcases hA with ⟨hN, r₀, c₀, hr, hc, rfl⟩
  rw [biUnion_squareRing_squareSet hN hr hc (one_le_ceilHalf hN) le_rfl]; simp

/-- Pairwise disjointness of `squareRing N A j` across all $j \in [1, \lceil N / 2 \rceil]$. -/
theorem pairwiseDisjoint_squareRing {L N : ℕ} (A : Finset (Fin L × Fin L)) :
    (Finset.Icc 1 (ceilHalf N) : Set ℕ).PairwiseDisjoint (squareRing N A) := by
  have haux : ∀ {i j : ℕ}, 1 ≤ i → i < j → j ≤ ceilHalf N →
      Disjoint (squareRing N A i) (squareRing N A j) := by
    intro i j hi1 hij hjm
    have hN1 : 1 ≤ N := by rw [ceilHalf_def] at hjm; omega
    have hsub_i :
        squareRing N A i ⊆ A \ (Finset.Icc (i + 1) (ceilHalf N)).biUnion (squareRing N A) := by
      by_cases hi_one : i = 1
      · subst hi_one; rw [squareRing_one hN1 A]
      · have hN3 : 3 ≤ N := by rw [ceilHalf_def] at hjm; omega
        rw [squareRing_mid hN3 A (by omega) (by omega)]
        exact Finset.union_subset (innerBoundary_subset _) (squareCorners_subset _)
    have hsub_j :
        squareRing N A j ⊆ (Finset.Icc (i + 1) (ceilHalf N)).biUnion (squareRing N A) :=
      Finset.subset_biUnion_of_mem (squareRing N A) (Finset.mem_Icc.mpr ⟨by omega, hjm⟩)
    rw [Finset.disjoint_left]
    exact fun v hvi hvj ↦ (Finset.mem_sdiff.mp (hsub_i hvi)).2 (hsub_j hvj)
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact haux hi.1 hlt hj.2
  · exact (haux hj.1 hgt hi.2).symm

/-- Three-way classification of vertices in an $N \times N$ square $A$: every $v \in A$ belongs
either to the center ring $R_1(A)$, to a non-corner ring side
$R_k(A) \setminus C(\bigcup_{j = 1}^k R_j(A))$ for some $2 \le k \le \lceil N / 2 \rceil$, or to a
subsquare corner set $C(\bigcup_{j = 1}^k R_j(A))$ for some $2 \le k \le \lceil N / 2 \rceil$. -/
theorem mem_squareSet_ring_trichotomy {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) {v : Fin L × Fin L} (hv : v ∈ A) :
    v ∈ squareRing N A 1 ∨
      (∃ k ∈ Finset.Icc 2 (ceilHalf N),
        v ∈ squareRing N A k \
          squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) ∨
      (∃ k ∈ Finset.Icc 2 (ceilHalf N),
        v ∈ squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) := by
  rw [← biUnion_squareRing_eq_self hA, Finset.mem_biUnion] at hv
  rcases hv with ⟨k, hk_mem, hvk⟩
  rw [Finset.mem_Icc] at hk_mem
  by_cases hk1 : k = 1
  · subst hk1; exact Or.inl hvk
  · have hkIcc : k ∈ Finset.Icc 2 (ceilHalf N) := Finset.mem_Icc.mpr ⟨by omega, hk_mem.2⟩
    by_cases hvc : v ∈ squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))
    · exact Or.inr (Or.inr ⟨k, hkIcc, hvc⟩)
    · exact Or.inr (Or.inl ⟨k, hkIcc, Finset.mem_sdiff.mpr ⟨hvk, hvc⟩⟩)

/-- Every corner vertex $v \in C(A)$ has `internalDegree A v = 2`. -/
lemma internalDegree_eq_two_of_mem_squareCorners {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} (hv : v ∈ squareCorners A) :
    internalDegree A v = 2 :=
  outsideLatticeDegree_eq_two_iff.mp (mem_squareCorners.mp hv).2

/-- Every inner-boundary vertex $v \in \delta^{\mathrm{in}}(A)$ has `internalDegree A v = 3`. -/
lemma internalDegree_eq_three_of_mem_innerBoundary {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} (hv : v ∈ innerBoundary A) :
    internalDegree A v = 3 :=
  outsideLatticeDegree_eq_one_iff.mp (mem_innerBoundary.mp hv).2

/-- Every interior vertex $v \in \mathrm{int}(A)$ has `internalDegree A v = 4`. -/
lemma internalDegree_eq_four_of_mem_squareInterior {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} (hv : v ∈ squareInterior A) :
    internalDegree A v = 4 :=
  outsideLatticeDegree_eq_zero_iff.mp (mem_squareInterior.mp hv).2

/-- Every grid neighbor of an interior vertex $v \in \mathrm{int}(A)$ belongs to $A$. -/
theorem neighborFinset_subset_of_mem_squareInterior {L : ℕ} {A : Finset (Fin L × Fin L)}
    {v : Fin L × Fin L} (hv : v ∈ squareInterior A) :
    (Combinatorics.Grid.rectGridGraph L L).neighborFinset v ⊆ A := by
  have hdeg := internalDegree_eq_four_of_mem_squareInterior hv
  have hle := card_neighborFinset_le_four v
  have hsum := Finset.card_sdiff_add_card_inter
    ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v) A
  rw [internalDegree_def] at hdeg
  exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))

/-- For an $N \times N$ square $A$ ($N \ge 3$), no corner vertex $v \in C(A)$ is adjacent to any
vertex of `squareInterior A`. -/
theorem disjoint_neighborFinset_squareInterior_of_mem_squareCorners {L N : ℕ}
    {A : Finset (Fin L × Fin L)} (hA : IsSquareSet N A) (hN : 3 ≤ N)
    {v : Fin L × Fin L} (hv : v ∈ squareCorners A) :
    Disjoint ((Combinatorics.Grid.rectGridGraph L L).neighborFinset v) (squareInterior A) := by
  rcases hA with ⟨_, r₀, c₀, hr, hc, rfl⟩
  rw [mem_squareCorners_squareSet_iff (by omega) hr hc] at hv
  rw [squareInterior_squareSet hr hc, Finset.disjoint_left]
  intro u hadj hu_int
  rw [SimpleGraph.mem_neighborFinset, Combinatorics.Grid.rectGridGraph_adj,
    Combinatorics.Grid.rectGridDist_def] at hadj
  rw [mem_squareSet] at hu_int; omega

/-- Coordinate characterization of `innerBoundary (squareSet L r₀ c₀ N)` for $N \ge 3$. -/
lemma mem_innerBoundary_squareSet_iff {L r₀ c₀ N : ℕ} (hN : 3 ≤ N)
    (hr : r₀ + N ≤ L) (hc : c₀ + N ≤ L) {v : Fin L × Fin L} :
    v ∈ innerBoundary (squareSet L r₀ c₀ N) ↔
      ((v.1.1 = r₀ ∨ v.1.1 = r₀ + N - 1) ∧ c₀ + 1 ≤ v.2.1 ∧ v.2.1 < c₀ + N - 1) ∨
      ((v.2.1 = c₀ ∨ v.2.1 = c₀ + N - 1) ∧ r₀ + 1 ≤ v.1.1 ∧ v.1.1 < r₀ + N - 1) := by
  constructor
  · intro hv
    rcases mem_innerBoundary.mp hv with ⟨hvA, hdeg⟩
    rw [outsideLatticeDegree_squareSet hr hc hvA] at hdeg
    rw [mem_squareSet] at hvA; split_ifs at hdeg <;> omega
  · intro h
    have hvA : v ∈ squareSet L r₀ c₀ N := by rw [mem_squareSet]; omega
    rw [mem_innerBoundary, outsideLatticeDegree_squareSet hr hc hvA]
    refine ⟨hvA, ?_⟩; split_ifs <;> omega

/-- For an $N \times N$ square $A$ ($N \ge 3$), every inner-boundary vertex
$v \in \delta^{\mathrm{in}}(A)$ has a unique neighbor $u$ inside `squareInterior A`. -/
theorem existsUnique_neighbor_mem_squareInterior_of_mem_innerBoundary {L N : ℕ}
    {A : Finset (Fin L × Fin L)} (hA : IsSquareSet N A) (hN : 3 ≤ N)
    {v : Fin L × Fin L} (hv : v ∈ innerBoundary A) :
    ∃! u, u ∈ (Combinatorics.Grid.rectGridGraph L L).neighborFinset v ∩ squareInterior A := by
  rcases hA with ⟨_, r₀, c₀, hr, hc, rfl⟩
  rw [squareInterior_squareSet hr hc]
  rw [mem_innerBoundary_squareSet_iff hN hr hc] at hv
  have hchar : ∀ {w u : Fin L × Fin L},
      u ∈ (Combinatorics.Grid.rectGridGraph L L).neighborFinset w ∩
          squareSet L (r₀ + 1) (c₀ + 1) (N - 2) ↔
        ((w.1 : ℤ) - u.1).natAbs + ((w.2 : ℤ) - u.2).natAbs = 1 ∧
          r₀ + 1 ≤ u.1.1 ∧ u.1.1 < r₀ + 1 + (N - 2) ∧
          c₀ + 1 ≤ u.2.1 ∧ u.2.1 < c₀ + 1 + (N - 2) := by
    intro w u
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Combinatorics.Grid.rectGridGraph_adj,
      Combinatorics.Grid.rectGridDist_def, mem_squareSet]
  rcases hv with ⟨hrv | hrv, hc1, hc2⟩ | ⟨hcv | hcv, hr1, hr2⟩
  · refine ⟨(⟨r₀ + 1, by omega⟩, v.2), hchar.mpr (by dsimp only; omega), fun u hu ↦ ?_⟩
    have hu' := hchar.mp hu
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only at hu' ⊢ <;> omega
  · refine ⟨(⟨r₀ + N - 2, by omega⟩, v.2), hchar.mpr (by dsimp only; omega), fun u hu ↦ ?_⟩
    have hu' := hchar.mp hu
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only at hu' ⊢ <;> omega
  · refine ⟨(v.1, ⟨c₀ + 1, by omega⟩), hchar.mpr (by dsimp only; omega), fun u hu ↦ ?_⟩
    have hu' := hchar.mp hu
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only at hu' ⊢ <;> omega
  · refine ⟨(v.1, ⟨c₀ + N - 2, by omega⟩), hchar.mpr (by dsimp only; omega), fun u hu ↦ ?_⟩
    have hu' := hchar.mp hu
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only at hu' ⊢ <;> omega

/-- When $N \ge 4$ and $v \in \delta^{\mathrm{in}}(A)$, any neighbor $u$ of $v$ lying in
`squareInterior A` lies on the outer layer
`innerBoundary (squareInterior A) ∪ squareCorners (squareInterior A)` of `squareInterior A` and
satisfies `2 ≤ internalDegree (squareInterior A) u`. -/
theorem mem_outerLayer_squareInterior_of_adj_innerBoundary {L N : ℕ}
    {A : Finset (Fin L × Fin L)} (hA : IsSquareSet N A) (hN : 4 ≤ N)
    {v u : Fin L × Fin L} (hv : v ∈ innerBoundary A)
    (hu : u ∈ (Combinatorics.Grid.rectGridGraph L L).neighborFinset v ∩ squareInterior A) :
    u ∈ innerBoundary (squareInterior A) ∪ squareCorners (squareInterior A) ∧
      2 ≤ internalDegree (squareInterior A) u := by
  have hInt : IsSquareSet (N - 2) (squareInterior A) := hA.squareInterior (by omega)
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
  rcases hu with ⟨hadj, hu_int⟩
  have hu_not_int2 : u ∉ squareInterior (squareInterior A) := by
    intro hu2
    have hv_mem : v ∈ (Combinatorics.Grid.rectGridGraph L L).neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm
    have hv_in : v ∈ squareInterior A := neighborFinset_subset_of_mem_squareInterior hu2 hv_mem
    exact Finset.disjoint_left.mp (disjoint_squareInterior_innerBoundary A) hv_in hv
  have hsdiff := sdiff_innerBoundary_union_squareCorners (by omega : 2 ≤ N - 2) hInt
  have hu_outer : u ∈ innerBoundary (squareInterior A) ∪ squareCorners (squareInterior A) := by
    by_contra hnot
    have hmem : u ∈ squareInterior A \
        (innerBoundary (squareInterior A) ∪ squareCorners (squareInterior A)) :=
      Finset.mem_sdiff.mpr ⟨hu_int, hnot⟩
    rw [hsdiff] at hmem; exact hu_not_int2 hmem
  refine ⟨hu_outer, ?_⟩
  rcases Finset.mem_union.mp hu_outer with hb | hc'
  · have h3 := internalDegree_eq_three_of_mem_innerBoundary hb; omega
  · have h2 := internalDegree_eq_two_of_mem_squareCorners hc'; omega

/-! ### Connectedness of squares and $1$-punctured squares -/

private lemma reachable_induce_row {L : ℕ} {S : Finset (Fin L × Fin L)} :
    ∀ (d : ℕ) {r c₁ c₂ : ℕ} (hr : r < L) (hc₁ : c₁ < L) (hc₂ : c₂ < L),
      c₁ ≤ c₂ → c₂ - c₁ = d →
      (∀ c, c₁ ≤ c → c ≤ c₂ → ∀ hc : c < L, (⟨r, hr⟩, ⟨c, hc⟩) ∈ S) →
      (hu : (⟨r, hr⟩, ⟨c₁, hc₁⟩) ∈ S) → (hv : (⟨r, hr⟩, ⟨c₂, hc₂⟩) ∈ S) →
      ((Combinatorics.Grid.rectGridGraph L L).induce (S : Set (Fin L × Fin L))).Reachable
        ⟨(⟨r, hr⟩, ⟨c₁, hc₁⟩), hu⟩ ⟨(⟨r, hr⟩, ⟨c₂, hc₂⟩), hv⟩
  | 0, r, c₁, c₂, hr, hc₁, hc₂, hle, hd, _, hu, hv => by
    have heq : c₁ = c₂ := by omega
    subst heq; exact SimpleGraph.Reachable.refl _
  | d + 1, r, c₁, c₂, hr, hc₁, hc₂, hle, hd, hS, hu, hv => by
    have hc1_lt : c₁ + 1 < L := by omega
    have hm : (⟨r, hr⟩, ⟨c₁ + 1, hc1_lt⟩) ∈ S := hS (c₁ + 1) (by omega) (by omega) hc1_lt
    have hadj : ((Combinatorics.Grid.rectGridGraph L L).induce (S : Set (Fin L × Fin L))).Adj
        ⟨(⟨r, hr⟩, ⟨c₁, hc₁⟩), hu⟩ ⟨(⟨r, hr⟩, ⟨c₁ + 1, hc1_lt⟩), hm⟩ :=
      Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩
    exact hadj.reachable.trans (reachable_induce_row d hr hc1_lt hc₂ (by omega) (by omega)
      (fun c h1 h2 hcL ↦ hS c (by omega) h2 hcL) hm hv)

private lemma reachable_induce_row_any {L : ℕ} {S : Finset (Fin L × Fin L)}
    {r c₁ c₂ : ℕ} (hr : r < L) (hc₁ : c₁ < L) (hc₂ : c₂ < L)
    (hS : ∀ c, min c₁ c₂ ≤ c → c ≤ max c₁ c₂ → ∀ hc : c < L, (⟨r, hr⟩, ⟨c, hc⟩) ∈ S)
    (hu : (⟨r, hr⟩, ⟨c₁, hc₁⟩) ∈ S) (hv : (⟨r, hr⟩, ⟨c₂, hc₂⟩) ∈ S) :
    ((Combinatorics.Grid.rectGridGraph L L).induce (S : Set (Fin L × Fin L))).Reachable
      ⟨(⟨r, hr⟩, ⟨c₁, hc₁⟩), hu⟩ ⟨(⟨r, hr⟩, ⟨c₂, hc₂⟩), hv⟩ := by
  rcases le_total c₁ c₂ with hle | hge
  · exact reachable_induce_row (c₂ - c₁) hr hc₁ hc₂ hle rfl
      (fun c h1 h2 hcL ↦ hS c (by omega) (by omega) hcL) hu hv
  · exact (reachable_induce_row (c₁ - c₂) hr hc₂ hc₁ hge rfl
      (fun c h1 h2 hcL ↦ hS c (by omega) (by omega) hcL) hv hu).symm

private lemma reachable_induce_col {L : ℕ} {S : Finset (Fin L × Fin L)} :
    ∀ (d : ℕ) {r₁ r₂ c : ℕ} (hr₁ : r₁ < L) (hr₂ : r₂ < L) (hc : c < L),
      r₁ ≤ r₂ → r₂ - r₁ = d →
      (∀ r, r₁ ≤ r → r ≤ r₂ → ∀ hr : r < L, (⟨r, hr⟩, ⟨c, hc⟩) ∈ S) →
      (hu : (⟨r₁, hr₁⟩, ⟨c, hc⟩) ∈ S) → (hv : (⟨r₂, hr₂⟩, ⟨c, hc⟩) ∈ S) →
      ((Combinatorics.Grid.rectGridGraph L L).induce (S : Set (Fin L × Fin L))).Reachable
        ⟨(⟨r₁, hr₁⟩, ⟨c, hc⟩), hu⟩ ⟨(⟨r₂, hr₂⟩, ⟨c, hc⟩), hv⟩
  | 0, r₁, r₂, c, hr₁, hr₂, hc, hle, hd, _, hu, hv => by
    have heq : r₁ = r₂ := by omega
    subst heq; exact SimpleGraph.Reachable.refl _
  | d + 1, r₁, r₂, c, hr₁, hr₂, hc, hle, hd, hS, hu, hv => by
    have hr1_lt : r₁ + 1 < L := by omega
    have hm : (⟨r₁ + 1, hr1_lt⟩, ⟨c, hc⟩) ∈ S := hS (r₁ + 1) (by omega) (by omega) hr1_lt
    have hadj : ((Combinatorics.Grid.rectGridGraph L L).induce (S : Set (Fin L × Fin L))).Adj
        ⟨(⟨r₁, hr₁⟩, ⟨c, hc⟩), hu⟩ ⟨(⟨r₁ + 1, hr1_lt⟩, ⟨c, hc⟩), hm⟩ :=
      Combinatorics.Grid.IsDownStep.adj ⟨rfl, rfl⟩
    exact hadj.reachable.trans (reachable_induce_col d hr1_lt hr₂ hc (by omega) (by omega)
      (fun r h1 h2 hrL ↦ hS r (by omega) h2 hrL) hm hv)

private lemma reachable_induce_col_any {L : ℕ} {S : Finset (Fin L × Fin L)}
    {r₁ r₂ c : ℕ} (hr₁ : r₁ < L) (hr₂ : r₂ < L) (hc : c < L)
    (hS : ∀ r, min r₁ r₂ ≤ r → r ≤ max r₁ r₂ → ∀ hr : r < L, (⟨r, hr⟩, ⟨c, hc⟩) ∈ S)
    (hu : (⟨r₁, hr₁⟩, ⟨c, hc⟩) ∈ S) (hv : (⟨r₂, hr₂⟩, ⟨c, hc⟩) ∈ S) :
    ((Combinatorics.Grid.rectGridGraph L L).induce (S : Set (Fin L × Fin L))).Reachable
      ⟨(⟨r₁, hr₁⟩, ⟨c, hc⟩), hu⟩ ⟨(⟨r₂, hr₂⟩, ⟨c, hc⟩), hv⟩ := by
  rcases le_total r₁ r₂ with hle | hge
  · exact reachable_induce_col (r₂ - r₁) hr₁ hr₂ hc hle rfl
      (fun r h1 h2 hrL ↦ hS r (by omega) (by omega) hrL) hu hv
  · exact (reachable_induce_col (r₁ - r₂) hr₂ hr₁ hc hge rfl
      (fun r h1 h2 hrL ↦ hS r (by omega) (by omega) hrL) hv hu).symm

/-- Every $N \times N$ square (`IsSquareSet N A`) induces a connected subgraph of
`Combinatorics.Grid.rectGridGraph` $L$ $L$. -/
theorem connected_of_isSquareSet {L N : ℕ} {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) :
    ((Combinatorics.Grid.rectGridGraph L L).induce (A : Set (Fin L × Fin L))).Connected := by
  rcases hA with ⟨hN, r₀, c₀, hr, hc, rfl⟩
  let base : Fin L × Fin L := (⟨r₀, by omega⟩, ⟨c₀, by omega⟩)
  have hbase : base ∈ squareSet L r₀ c₀ N := by rw [mem_squareSet]; dsimp only [base]; omega
  have : Nonempty (squareSet L r₀ c₀ N : Set (Fin L × Fin L)) := ⟨⟨base, hbase⟩⟩
  refine ⟨?_⟩
  have hreach_base : ∀ x : (squareSet L r₀ c₀ N : Set (Fin L × Fin L)),
      ((Combinatorics.Grid.rectGridGraph L L).induce
        (squareSet L r₀ c₀ N : Set (Fin L × Fin L))).Reachable x ⟨base, hbase⟩ := by
    rintro ⟨⟨⟨r, hrL⟩, ⟨c, hcL⟩⟩, hx⟩
    have hx' := mem_squareSet.mp hx; dsimp only at hx'
    have hmid : (⟨r, hrL⟩, ⟨c₀, by omega⟩) ∈ squareSet L r₀ c₀ N := by
      rw [mem_squareSet]; dsimp only; omega
    exact (reachable_induce_row_any hrL hcL (by omega)
      (fun c' _ _ _ ↦ by rw [mem_squareSet]; dsimp only; omega) hx hmid).trans
      (reachable_induce_col_any hrL (by omega) (by omega)
      (fun r' _ _ _ ↦ by rw [mem_squareSet]; dsimp only; omega) hmid hbase)
  exact fun x y ↦ (hreach_base x).trans (hreach_base y).symm

/-- Removing any single vertex $v \in A$ from an $N \times N$ square $A$ with $N \ge 2$ leaves a
connected induced subgraph of `Combinatorics.Grid.rectGridGraph` $L$ $L$. -/
theorem connected_erase_of_isSquareSet {L N : ℕ} (hN : 2 ≤ N) {A : Finset (Fin L × Fin L)}
    (hA : IsSquareSet N A) {v : Fin L × Fin L} (hv : v ∈ A) :
    ((Combinatorics.Grid.rectGridGraph L L).induce
      ((A.erase v : Finset (Fin L × Fin L)) : Set (Fin L × Fin L))).Connected := by
  rcases hA with ⟨_, r₀, c₀, hr, hc, rfl⟩
  set S := (squareSet L r₀ c₀ N).erase v
  let r_star : ℕ := if v.1.1 = r₀ then r₀ + 1 else r₀
  let c_star : ℕ := if v.2.1 = c₀ then c₀ + 1 else c₀
  have hr_star_in : r₀ ≤ r_star ∧ r_star < r₀ + N := by dsimp only [r_star]; split_ifs <;> omega
  have hc_star_in : c₀ ≤ c_star ∧ c_star < c₀ + N := by dsimp only [c_star]; split_ifs <;> omega
  have hr_star_ne : r_star ≠ v.1.1 := by dsimp only [r_star]; split_ifs <;> omega
  have hc_star_ne : c_star ≠ v.2.1 := by dsimp only [c_star]; split_ifs <;> omega
  have hr_star_L : r_star < L := by omega
  have hc_star_L : c_star < L := by omega
  let hub : Fin L × Fin L := (⟨r_star, hr_star_L⟩, ⟨c_star, hc_star_L⟩)
  have hhub : hub ∈ S := by
    rw [Finset.mem_erase, mem_squareSet]
    exact ⟨fun heq ↦ hr_star_ne (congrArg (fun p ↦ p.1.1) heq), by dsimp only [hub]; omega⟩
  have : Nonempty (S : Set (Fin L × Fin L)) := ⟨⟨hub, hhub⟩⟩
  refine ⟨?_⟩
  have hreach_hub : ∀ x : (S : Set (Fin L × Fin L)),
      ((Combinatorics.Grid.rectGridGraph L L).induce (S : Set (Fin L × Fin L))).Reachable
        x ⟨hub, hhub⟩ := by
    rintro ⟨⟨⟨r, hrL⟩, ⟨c, hcL⟩⟩, hx⟩
    have hx_mem : (⟨r, hrL⟩, ⟨c, hcL⟩) ∈ S := hx
    obtain ⟨hne_v, hx_sq⟩ := Finset.mem_erase.mp hx_mem
    have hx_bounds := mem_squareSet.mp hx_sq; dsimp only at hx_bounds
    by_cases hc_ne : c ≠ v.2.1
    · have hmid : (⟨r_star, hr_star_L⟩, ⟨c, hcL⟩) ∈ S := by
        rw [Finset.mem_erase, mem_squareSet]
        exact ⟨fun heq ↦ hc_ne (congrArg (fun p ↦ p.2.1) heq), by dsimp only; omega⟩
      exact (reachable_induce_col_any hrL hr_star_L hcL
        (fun r' _ _ _ ↦ by
          rw [Finset.mem_erase, mem_squareSet]
          exact ⟨fun heq ↦ hc_ne (congrArg (fun p ↦ p.2.1) heq), by dsimp only; omega⟩)
        hx_mem hmid).trans
        (reachable_induce_row_any hr_star_L hcL hc_star_L
        (fun c' _ _ _ ↦ by
          rw [Finset.mem_erase, mem_squareSet]
          exact ⟨fun heq ↦ hr_star_ne (congrArg (fun p ↦ p.1.1) heq), by dsimp only; omega⟩)
        hmid hhub)
    · push Not at hc_ne
      have hr_ne : r ≠ v.1.1 := fun hr_eq ↦
        hne_v (Prod.ext (Fin.ext hr_eq) (Fin.ext hc_ne))
      have hmid : (⟨r, hrL⟩, ⟨c_star, hc_star_L⟩) ∈ S := by
        rw [Finset.mem_erase, mem_squareSet]
        exact ⟨fun heq ↦ hr_ne (congrArg (fun p ↦ p.1.1) heq), by dsimp only; omega⟩
      exact (reachable_induce_row_any hrL hcL hc_star_L
        (fun c' _ _ _ ↦ by
          rw [Finset.mem_erase, mem_squareSet]
          exact ⟨fun heq ↦ hr_ne (congrArg (fun p ↦ p.1.1) heq), by dsimp only; omega⟩)
        hx_mem hmid).trans
        (reachable_induce_col_any hrL hr_star_L hc_star_L
        (fun r' _ _ _ ↦ by
          rw [Finset.mem_erase, mem_squareSet]
          exact ⟨fun heq ↦ hc_star_ne (congrArg (fun p ↦ p.2.1) heq), by dsimp only; omega⟩)
        hmid hhub)
  exact fun x y ↦ (hreach_hub x).trans (hreach_hub y).symm

end Papers.arxiv_2603_24459

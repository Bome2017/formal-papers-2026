module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aida Abiad and Nichola Castriota, "Spectral and Additive Combinatorial Methods for Cycles and
Absorbing Sets in Lifted-Product Quantum LDPC Codes", arXiv:2607.13666 (v1),
https://arxiv.org/abs/2607.13666. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2607_13666/README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.FourCycleTrace
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Hamming

/-!
# Tanner Graphs, Bipartite Walk Traces, and Parity-Check Matrices

This module formalizes bipartite adjacency and biadjacency block decompositions, bipartite
closed-walk traces, the bipartite $4$-cycle trace formula, and LDPC parity-check matrices and their
Tanner graphs from `main.tex` (`arXiv:2607.13666v1`), proved under
standard Lean axioms.

## Main declarations

- **Real entry lifting & biadjacency**: `zmodTwoToReal`, `toRealMatrix`, `bipartiteBiadjMatrix`,
  `adjMatrix_eq_fromBlocks_bipartiteBiadjMatrix`, `ofBiadjMatrix`, `isBipartiteWith_ofBiadjMatrix`,
  `bipartiteBiadjMatrix_ofBiadjMatrix_real`, `adjMatrix_ofBiadjMatrix_real`.
- **Bipartite walk traces**: `adjMatrix_sq_eq_fromBlocks`, `adjMatrix_pow_two_mul_eq_fromBlocks`,
  `bipartite_mul_transpose_pow_apply_eq_card_walk`,
  `transpose_mul_bipartite_pow_apply_eq_card_walk`,
  `trace_bipartite_mul_transpose_pow_eq_card_closedWalks`,
  `trace_transpose_mul_bipartite_pow_eq_card_closedWalks`,
  `trace_bipartite_mul_transpose_pow_eq_trace_transpose_mul`,
  `sum_card_closedWalks_left_eq_right`, `trace_adjMatrix_pow_two_mul_eq_two_mul_bipartite`.
- **Bipartite $4$-cycle trace**: `four_mul_cycleCount_four_eq_bipartite_trace`,
  `cycleCount_four_eq_bipartite_trace`, `four_mul_cycleCount_four_eq_bipartite_trace_int`.
- **Tanner graphs, biregularity & LDPC**: `tannerGraph`, `tannerGraphIsoOfBiadjMatrix`,
  `IsBiregular`, `IsBiregular.mul_card_eq`, `four_mul_cycleCount_four_tannerGraph`,
  `cycleCount_four_tannerGraph`, `four_mul_cycleCount_four_tannerGraph_int`, `colWeight`,
  `rowWeight`, `IsRegularParityCheck`, `IsLDPCMatrix`, `IsLDPCFamily`, `IsAsymptoticLDPCFamily`,
  `isRegularParityCheck_iff_isBiregular_tannerGraph`, `mem_checkedBy_iff_even_tannerGraph`,
  `hammingMinDist_checkedBy_eq_sInf`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13666v1`):
- `\label{def:adj}` (§2.1): `bipartiteBiadjMatrix`, `adjMatrix_eq_fromBlocks_bipartiteBiadjMatrix`,
  `ofBiadjMatrix`.
- `\label{thm:tr-walks}`, `\label{lem:bipartite-trace}` (§2.1, §2.4.3): bridges
  `SimpleGraph.adjMatrix_pow_apply_eq_card_walk` and
  `SimpleGraph.trace_adjMatrix_pow_eq_card_closedWalks` via `adjMatrix_sq_eq_fromBlocks`,
  `adjMatrix_pow_two_mul_eq_fromBlocks`, `bipartite_mul_transpose_pow_apply_eq_card_walk`,
  `transpose_mul_bipartite_pow_apply_eq_card_walk`,
  `trace_bipartite_mul_transpose_pow_eq_card_closedWalks`,
  `trace_transpose_mul_bipartite_pow_eq_card_closedWalks`,
  `trace_bipartite_mul_transpose_pow_eq_trace_transpose_mul`.
- `\label{lem:4cycle-trace}` (§4.3): `four_mul_cycleCount_four_eq_bipartite_trace`,
  `cycleCount_four_eq_bipartite_trace`, `four_mul_cycleCount_four_eq_bipartite_trace_int`,
  `four_mul_cycleCount_four_tannerGraph`, `cycleCount_four_tannerGraph`,
  `four_mul_cycleCount_four_tannerGraph_int`.
- `\label{def:ldpc}`, `\label{def:tanner}` (§2.2): `colWeight`, `rowWeight`,
  `IsRegularParityCheck`, `IsLDPCMatrix`, `IsLDPCFamily`, `IsAsymptoticLDPCFamily`, `tannerGraph`,
  `IsBiregular`, `mem_checkedBy_iff_even_tannerGraph`, `hammingMinDist_checkedBy_eq_sInf`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_13666

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Real Entry Lifting for Binary Matrices -/

private lemma zmodTwo_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Lift a scalar in `ZMod 2` to `ℝ`, sending `1` to `1` and `0` to `0`. -/
def zmodTwoToReal (x : ZMod 2) : ℝ := if x = 1 then 1 else 0

theorem zmodTwoToReal_def (x : ZMod 2) : zmodTwoToReal x = if x = 1 then 1 else 0 := by rfl

@[simp, grind =] theorem zmodTwoToReal_zero : zmodTwoToReal 0 = 0 := by simp [zmodTwoToReal_def]
@[simp, grind =] theorem zmodTwoToReal_one : zmodTwoToReal 1 = 1 := by simp [zmodTwoToReal_def]

@[simp, grind =] theorem zmodTwoToReal_eq_one_iff {x : ZMod 2} :
    zmodTwoToReal x = 1 ↔ x = 1 := by rcases zmodTwo_cases x with rfl | rfl <;> simp

@[simp, grind =] theorem zmodTwoToReal_eq_zero_iff {x : ZMod 2} :
    zmodTwoToReal x = 0 ↔ x = 0 := by rcases zmodTwo_cases x with rfl | rfl <;> simp

theorem zmodTwoToReal_nonneg (x : ZMod 2) : 0 ≤ zmodTwoToReal x := by
  rcases zmodTwo_cases x with rfl | rfl <;> norm_num

@[simp] theorem zmodTwoToReal_sq (x : ZMod 2) : zmodTwoToReal x ^ 2 = zmodTwoToReal x := by
  rcases zmodTwo_cases x with rfl | rfl <;> norm_num

/-- Real `0`-`1` biadjacency matrix associated with a binary matrix over `ZMod 2`. -/
def toRealMatrix {W V : Type*} (H : Matrix W V (ZMod 2)) : Matrix W V ℝ := H.map zmodTwoToReal

theorem toRealMatrix_def {W V : Type*} (H : Matrix W V (ZMod 2)) :
    toRealMatrix H = H.map zmodTwoToReal := by rfl

@[simp, grind =] theorem toRealMatrix_apply {W V : Type*} (H : Matrix W V (ZMod 2))
    (c : W) (v : V) : toRealMatrix H c v = zmodTwoToReal (H c v) := by rfl

@[simp] theorem toRealMatrix_transpose {W V : Type*} (H : Matrix W V (ZMod 2)) :
    toRealMatrix Hᵀ = (toRealMatrix H)ᵀ := by
  ext v c; simp [toRealMatrix_apply]

/-! ### 2. Bipartite Biadjacency Matrices and Graph Realization -/

section Biadjacency

variable {V_L V_R : Type*}

/-- The biadjacency matrix of a simple graph on `V_L ⊕ V_R` over `R`, with `(i, j)` entry `1` if
`.inl i` is adjacent to `.inr j` and `0` otherwise. -/
def bipartiteBiadjMatrix (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] : Matrix V_L V_R R :=
  Matrix.of fun i j ↦ if G.Adj (.inl i) (.inr j) then (1 : R) else 0

theorem bipartiteBiadjMatrix_def (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] : bipartiteBiadjMatrix G R =
      Matrix.of fun i j ↦ if G.Adj (.inl i) (.inr j) then (1 : R) else 0 := by rfl

@[simp, grind =] theorem bipartiteBiadjMatrix_apply (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (R : Type*) [Zero R] [One R] (i : V_L) (j : V_R) :
    bipartiteBiadjMatrix G R i j = if G.Adj (.inl i) (.inr j) then (1 : R) else 0 := by rfl

/-- Mapping `bipartiteBiadjMatrix G R` along a zero- and one-preserving map gives
`bipartiteBiadjMatrix G S`. -/
theorem bipartiteBiadjMatrix_map (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    {R S F : Type*} [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F) :
    (bipartiteBiadjMatrix G R).map f = bipartiteBiadjMatrix G S := by
  ext i j; simp only [Matrix.map_apply, bipartiteBiadjMatrix_apply]
  split_ifs <;> simp [map_one, map_zero]

private lemma not_adj_inl_inl_of_isBipartiteWith {G : SimpleGraph (V_L ⊕ V_R)}
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (i j : V_L) :
    ¬ G.Adj (.inl i) (.inl j) := by
  intro hadj; obtain ⟨_, h⟩ := hB.mem_of_mem_adj ⟨i, rfl⟩ hadj; cases h

private lemma not_adj_inr_inr_of_isBipartiteWith {G : SimpleGraph (V_L ⊕ V_R)}
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (i j : V_R) :
    ¬ G.Adj (.inr i) (.inr j) := by
  intro hadj; obtain ⟨_, h⟩ := hB.mem_of_mem_adj' ⟨j, rfl⟩ hadj; cases h

/-- If `G` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`, its full
adjacency matrix decomposes as `Matrix.fromBlocks 0 B Bᵀ 0` for `B = bipartiteBiadjMatrix G R`. -/
theorem adjMatrix_eq_fromBlocks_bipartiteBiadjMatrix (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [Zero R] [One R] : G.adjMatrix R =
      Matrix.fromBlocks 0 (bipartiteBiadjMatrix G R) (bipartiteBiadjMatrix G R)ᵀ 0 := by
  ext (i | i) (j | j)
  · simp [not_adj_inl_inl_of_isBipartiteWith hB i j]
  · simp
  · simp [adj_comm]
  · simp [not_adj_inr_inr_of_isBipartiteWith hB i j]

section FiniteDegrees

variable [Fintype V_L] [Fintype V_R]

/-- Left-vertex neighborhood in a bipartite graph on `V_L ⊕ V_R`. -/
theorem filter_inl_neighborFinset_eq {G : SimpleGraph (V_L ⊕ V_R)} [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (i : V_L) :
    G.neighborFinset (.inl i) = (Finset.univ.filter fun j : V_R ↦ G.Adj (.inl i) (.inr j)).map
      ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext (x | x) <;> [simp [not_adj_inl_inl_of_isBipartiteWith hB i x]; simp]

/-- Right-vertex neighborhood in a bipartite graph on `V_L ⊕ V_R`. -/
theorem filter_inr_neighborFinset_eq {G : SimpleGraph (V_L ⊕ V_R)} [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (j : V_R) :
    G.neighborFinset (.inr j) = (Finset.univ.filter fun i : V_L ↦ G.Adj (.inl i) (.inr j)).map
      ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext (x | x) <;> [simp [adj_comm]; simp [not_adj_inr_inr_of_isBipartiteWith hB j x]]

/-- Row sums of `bipartiteBiadjMatrix G R` equal degrees of left vertices. -/
theorem sum_bipartiteBiadjMatrix_row (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [AddCommMonoidWithOne R] (i : V_L) :
    ∑ j : V_R, bipartiteBiadjMatrix G R i j = (G.degree (.inl i) : R) := by
  rw [← G.card_neighborFinset_eq_degree, filter_inl_neighborFinset_eq hB i,
    Finset.card_map, Finset.card_filter]; simp

/-- Column sums of `bipartiteBiadjMatrix G R` equal degrees of right vertices. -/
theorem sum_bipartiteBiadjMatrix_col (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [AddCommMonoidWithOne R] (j : V_R) :
    ∑ i : V_L, bipartiteBiadjMatrix G R i j = (G.degree (.inr j) : R) := by
  rw [← G.card_neighborFinset_eq_degree, filter_inr_neighborFinset_eq hB j,
    Finset.card_map, Finset.card_filter]; simp

/-- The `(u, v)` entry of `B * Bᵀ` counts common right neighbors of `.inl u` and `.inl v`. -/
theorem bipartiteBiadjMatrix_mul_transpose_apply (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [NonAssocSemiring R] [DecidableEq V_L] [DecidableEq V_R] (u v : V_L) :
    (bipartiteBiadjMatrix G R * (bipartiteBiadjMatrix G R)ᵀ) u v =
      (#(G.neighborFinset (.inl u) ∩ G.neighborFinset (.inl v)) : R) := by
  have hcard : #(G.neighborFinset (.inl u) ∩ G.neighborFinset (.inl v)) =
      #(Finset.univ.filter fun j : V_R ↦ G.Adj (.inl u) (.inr j) ∧ G.Adj (.inl v) (.inr j)) := by
    rw [filter_inl_neighborFinset_eq hB u, filter_inl_neighborFinset_eq hB v,
      ← Finset.map_inter, Finset.card_map]; congr 1; ext j; simp
  rw [hcard, Finset.card_filter, Nat.cast_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : G.Adj (.inl u) (.inr j) <;> by_cases h2 : G.Adj (.inl v) (.inr j) <;>
    simp [h1, h2]

/-- The `(u, v)` entry of `Bᵀ * B` counts common left neighbors of `.inr u` and `.inr v`. -/
theorem transpose_mul_bipartiteBiadjMatrix_apply (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [NonAssocSemiring R] [DecidableEq V_L] [DecidableEq V_R] (u v : V_R) :
    ((bipartiteBiadjMatrix G R)ᵀ * bipartiteBiadjMatrix G R) u v =
      (#(G.neighborFinset (.inr u) ∩ G.neighborFinset (.inr v)) : R) := by
  have hcard : #(G.neighborFinset (.inr u) ∩ G.neighborFinset (.inr v)) =
      #(Finset.univ.filter fun i : V_L ↦ G.Adj (.inl i) (.inr u) ∧ G.Adj (.inl i) (.inr v)) := by
    rw [filter_inr_neighborFinset_eq hB u, filter_inr_neighborFinset_eq hB v,
      ← Finset.map_inter, Finset.card_map]; congr 1; ext i; simp
  rw [hcard, Finset.card_filter, Nat.cast_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : G.Adj (.inl i) (.inr u) <;> by_cases h2 : G.Adj (.inl i) (.inr v) <;>
    simp [h1, h2]

end FiniteDegrees

end Biadjacency

section OfBiadjMatrix

variable {V_L V_R : Type*}

/-- The simple bipartite graph on `V_L ⊕ V_R` determined by a binary biadjacency matrix
`H : Matrix V_L V_R (ZMod 2)`, where `.inl i` and `.inr j` are adjacent iff `H i j = 1`. -/
def ofBiadjMatrix (H : Matrix V_L V_R (ZMod 2)) : SimpleGraph (V_L ⊕ V_R) where
  Adj u v := match u, v with
    | .inl i, .inr j => H i j = 1
    | .inr j, .inl i => H i j = 1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

theorem ofBiadjMatrix_def (H : Matrix V_L V_R (ZMod 2)) :
    ofBiadjMatrix H = {
      Adj := fun u v ↦ match u, v with
        | .inl i, .inr j => H i j = 1
        | .inr j, .inl i => H i j = 1
        | _, _ => False
      symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
      loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := by rfl

/-- Decidability of adjacency in `ofBiadjMatrix H`. -/
instance instDecidableRelOfBiadjMatrixAdj (H : Matrix V_L V_R (ZMod 2)) :
    DecidableRel (ofBiadjMatrix H).Adj
  | .inl i, .inr j => inferInstanceAs (Decidable (H i j = 1))
  | .inr j, .inl i => inferInstanceAs (Decidable (H i j = 1))
  | .inl _, .inl _ | .inr _, .inr _ => inferInstanceAs (Decidable False)

@[simp, grind =] theorem ofBiadjMatrix_adj_inl_inr (H : Matrix V_L V_R (ZMod 2)) (i : V_L)
    (j : V_R) : (ofBiadjMatrix H).Adj (.inl i) (.inr j) ↔ H i j = 1 := by
  simp [ofBiadjMatrix_def]

@[simp, grind =] theorem ofBiadjMatrix_adj_inr_inl (H : Matrix V_L V_R (ZMod 2)) (j : V_R)
    (i : V_L) : (ofBiadjMatrix H).Adj (.inr j) (.inl i) ↔ H i j = 1 := by
  simp [ofBiadjMatrix_def]

@[simp] theorem ofBiadjMatrix_adj_inl_inl (H : Matrix V_L V_R (ZMod 2)) (i i' : V_L) :
    ¬ (ofBiadjMatrix H).Adj (.inl i) (.inl i') := by
  simp [ofBiadjMatrix_def]

@[simp] theorem ofBiadjMatrix_adj_inr_inr (H : Matrix V_L V_R (ZMod 2)) (j j' : V_R) :
    ¬ (ofBiadjMatrix H).Adj (.inr j) (.inr j') := by
  simp [ofBiadjMatrix_def]

theorem ofBiadjMatrix_adj_iff (H : Matrix V_L V_R (ZMod 2)) (u v : V_L ⊕ V_R) :
    (ofBiadjMatrix H).Adj u v ↔ (∃ i j, u = .inl i ∧ v = .inr j ∧ H i j = 1) ∨
      (∃ i j, u = .inr j ∧ v = .inl i ∧ H i j = 1) := by cases u <;> cases v <;> simp

/-- `ofBiadjMatrix H` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_ofBiadjMatrix (H : Matrix V_L V_R (ZMod 2)) :
    (ofBiadjMatrix H).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.isCompl_range_inl_range_inr.disjoint
  mem_of_adj := by
    rintro (i | j) (i' | j') hadj
    · exact False.elim (ofBiadjMatrix_adj_inl_inl H i i' hadj)
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact False.elim (ofBiadjMatrix_adj_inr_inr H j j' hadj)

/-- `ofBiadjMatrix H` is bipartite. -/
theorem isBipartite_ofBiadjMatrix (H : Matrix V_L V_R (ZMod 2)) :
    (ofBiadjMatrix H).IsBipartite := (isBipartiteWith_ofBiadjMatrix H).isBipartite

@[simp] theorem bipartiteBiadjMatrix_ofBiadjMatrix_real (H : Matrix V_L V_R (ZMod 2)) :
    bipartiteBiadjMatrix (ofBiadjMatrix H) ℝ = toRealMatrix H := by
  ext i j
  simp [bipartiteBiadjMatrix_apply, toRealMatrix_apply, zmodTwoToReal_def]

/-- Block decomposition of the real adjacency matrix of `ofBiadjMatrix H`. -/
theorem adjMatrix_ofBiadjMatrix_real (H : Matrix V_L V_R (ZMod 2)) :
    (ofBiadjMatrix H).adjMatrix ℝ =
      Matrix.fromBlocks 0 (toRealMatrix H) (toRealMatrix H)ᵀ 0 := by
  rw [adjMatrix_eq_fromBlocks_bipartiteBiadjMatrix _ (isBipartiteWith_ofBiadjMatrix H) ℝ,
    bipartiteBiadjMatrix_ofBiadjMatrix_real]

end OfBiadjMatrix

/-! ### 3. Bipartite Walk Counts and Side-Restricted Trace Identities -/

section BipartiteWalkTraces

variable {V_L V_R R : Type*} [Fintype V_L] [Fintype V_R] [DecidableEq V_L] [DecidableEq V_R]

private lemma transpose_mul_pow_mul_transpose_comm [Semiring R] (B : Matrix V_L V_R R) (m : ℕ) :
    Bᵀ * (B * Bᵀ) ^ m = (Bᵀ * B) ^ m * Bᵀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc Bᵀ * (B * Bᵀ) ^ (m + 1) = (Bᵀ * (B * Bᵀ) ^ m) * (B * Bᵀ) := by
          rw [pow_succ, Matrix.mul_assoc]
      _ = ((Bᵀ * B) ^ m * Bᵀ) * (B * Bᵀ) := by rw [ih]
      _ = (Bᵀ * B) ^ m * (Bᵀ * B) * Bᵀ := by simp [Matrix.mul_assoc]
      _ = (Bᵀ * B) ^ (m + 1) * Bᵀ := by rw [← pow_succ]

/-- For a bipartite graph `G` with `B = bipartiteBiadjMatrix G R`, `(G.adjMatrix R) ^ 2` is
block-diagonal with blocks `B * Bᵀ` and `Bᵀ * B`. -/
theorem adjMatrix_sq_eq_fromBlocks (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [Semiring R] : G.adjMatrix R ^ 2 =
      Matrix.fromBlocks (bipartiteBiadjMatrix G R * (bipartiteBiadjMatrix G R)ᵀ) 0 0
        ((bipartiteBiadjMatrix G R)ᵀ * bipartiteBiadjMatrix G R) := by
  rw [sq, adjMatrix_eq_fromBlocks_bipartiteBiadjMatrix G hB R, Matrix.fromBlocks_multiply]; simp

/-- For all `k : ℕ`, `(G.adjMatrix R) ^ (2 * k)` is block-diagonal with blocks `(B * Bᵀ) ^ k`
and `(Bᵀ * B) ^ k`. -/
theorem adjMatrix_pow_two_mul_eq_fromBlocks (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [Semiring R] (k : ℕ) : G.adjMatrix R ^ (2 * k) =
      Matrix.fromBlocks ((bipartiteBiadjMatrix G R * (bipartiteBiadjMatrix G R)ᵀ) ^ k) 0 0
        (((bipartiteBiadjMatrix G R)ᵀ * bipartiteBiadjMatrix G R) ^ k) := by
  rw [pow_mul, adjMatrix_sq_eq_fromBlocks G hB R, Matrix.fromBlocks_diagonal_pow]

/-- Diagonal entry `((B * Bᵀ) ^ k) u u` counts closed walks of length `2 * k` at `.inl u`. -/
theorem bipartite_mul_transpose_pow_apply_eq_card_walk (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [Semiring R] (k : ℕ) (u : V_L) :
    ((bipartiteBiadjMatrix G R * (bipartiteBiadjMatrix G R)ᵀ) ^ k) u u =
      (Fintype.card {w : G.Walk (.inl u) (.inl u) // w.length = 2 * k} : R) := by
  have hpow := congrArg (fun M : Matrix (V_L ⊕ V_R) (V_L ⊕ V_R) R ↦ M (.inl u) (.inl u))
    (adjMatrix_pow_two_mul_eq_fromBlocks G hB R k)
  simp only [Matrix.fromBlocks_apply₁₁] at hpow
  rw [← hpow, adjMatrix_pow_apply_eq_card_walk]; rfl

/-- Diagonal entry `((Bᵀ * B) ^ k) v v` counts closed walks of length `2 * k` at `.inr v`. -/
theorem transpose_mul_bipartite_pow_apply_eq_card_walk (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [Semiring R] (k : ℕ) (v : V_R) :
    (((bipartiteBiadjMatrix G R)ᵀ * bipartiteBiadjMatrix G R) ^ k) v v =
      (Fintype.card {w : G.Walk (.inr v) (.inr v) // w.length = 2 * k} : R) := by
  have hpow := congrArg (fun M : Matrix (V_L ⊕ V_R) (V_L ⊕ V_R) R ↦ M (.inr v) (.inr v))
    (adjMatrix_pow_two_mul_eq_fromBlocks G hB R k)
  simp only [Matrix.fromBlocks_apply₂₂] at hpow
  rw [← hpow, adjMatrix_pow_apply_eq_card_walk]; rfl

/-- `((B * Bᵀ) ^ k).trace` counts closed walks of length `2 * k` starting in `V_L`. -/
theorem trace_bipartite_mul_transpose_pow_eq_card_closedWalks (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [Semiring R] (k : ℕ) :
    ((bipartiteBiadjMatrix G R * (bipartiteBiadjMatrix G R)ᵀ) ^ k).trace =
      ((∑ u : V_L, Fintype.card {w : G.Walk (.inl u) (.inl u) // w.length = 2 * k} : ℕ) : R) := by
  rw [Matrix.trace, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ bipartite_mul_transpose_pow_apply_eq_card_walk G hB R k u

/-- `((Bᵀ * B) ^ k).trace` counts closed walks of length `2 * k` starting in `V_R`. -/
theorem trace_transpose_mul_bipartite_pow_eq_card_closedWalks (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [Semiring R] (k : ℕ) :
    (((bipartiteBiadjMatrix G R)ᵀ * bipartiteBiadjMatrix G R) ^ k).trace =
      ((∑ v : V_R, Fintype.card {w : G.Walk (.inr v) (.inr v) // w.length = 2 * k} : ℕ) : R) := by
  rw [Matrix.trace, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ transpose_mul_bipartite_pow_apply_eq_card_walk G hB R k v

/-- Cyclic invariance of trace: `((B * Bᵀ) ^ k).trace = ((Bᵀ * B) ^ k).trace` for `k ≥ 1`. -/
theorem trace_bipartite_mul_transpose_pow_eq_trace_transpose_mul [CommSemiring R]
    (B : Matrix V_L V_R R) {k : ℕ} (hk : 1 ≤ k) :
    ((B * Bᵀ) ^ k).trace = ((Bᵀ * B) ^ k).trace := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨m, rfl⟩
  calc ((B * Bᵀ) ^ (m + 1)).trace
      = (B * (Bᵀ * (B * Bᵀ) ^ m)).trace := by rw [pow_succ', Matrix.mul_assoc]
    _ = ((Bᵀ * (B * Bᵀ) ^ m) * B).trace := Matrix.trace_mul_comm _ _
    _ = ((Bᵀ * B) ^ m * Bᵀ * B).trace := by rw [transpose_mul_pow_mul_transpose_comm]
    _ = ((Bᵀ * B) ^ (m + 1)).trace := by rw [Matrix.mul_assoc, ← pow_succ]

/-- For `k ≥ 1`, closed walks of length `2 * k` starting in `V_L` and `V_R` are equinumerous. -/
theorem sum_card_closedWalks_left_eq_right (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) {k : ℕ} (hk : 1 ≤ k) :
    ∑ u : V_L, Fintype.card {w : G.Walk (.inl u) (.inl u) // w.length = 2 * k} =
      ∑ v : V_R, Fintype.card {w : G.Walk (.inr v) (.inr v) // w.length = 2 * k} := by
  have hL := trace_bipartite_mul_transpose_pow_eq_card_closedWalks G hB ℕ k
  have hR := trace_transpose_mul_bipartite_pow_eq_card_closedWalks G hB ℕ k
  have htr := trace_bipartite_mul_transpose_pow_eq_trace_transpose_mul (bipartiteBiadjMatrix G ℕ) hk
  simpa using hL.symm.trans (htr.trans hR)

/-- For `k ≥ 1`, `((G.adjMatrix R) ^ (2 * k)).trace = 2 * ((B * Bᵀ) ^ k).trace`. -/
theorem trace_adjMatrix_pow_two_mul_eq_two_mul_bipartite (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [CommSemiring R] {k : ℕ} (hk : 1 ≤ k) : (G.adjMatrix R ^ (2 * k)).trace =
      2 * ((bipartiteBiadjMatrix G R * (bipartiteBiadjMatrix G R)ᵀ) ^ k).trace := by
  rw [adjMatrix_pow_two_mul_eq_fromBlocks G hB R k]
  have hfrom : ∀ (A : Matrix V_L V_L R) (D : Matrix V_R V_R R),
      (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := fun _ _ ↦ by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [hfrom, ← trace_bipartite_mul_transpose_pow_eq_trace_transpose_mul
    (bipartiteBiadjMatrix G R) hk, two_mul]

end BipartiteWalkTraces

/-! ### 4. Bipartite 4-Cycle Trace Formula -/

section FourCycleBipartite

variable {V_L V_R : Type*} [Fintype V_L] [Fintype V_R]

private lemma isBipartiteWith_finset_parts (G : SimpleGraph (V_L ⊕ V_R))
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) : G.IsBipartiteWith
      ((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (V_L ⊕ V_R)) : Set (V_L ⊕ V_R))
      ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V_L ⊕ V_R)) : Set (V_L ⊕ V_R)) := by
  simpa [Finset.coe_map, Finset.coe_univ, Set.image_univ] using hB

/-- Sum of left-vertex degrees in a bipartite graph on `V_L ⊕ V_R` equals `#G.edgeFinset`. -/
theorem isBipartiteWith_sum_degrees_inl_eq_card_edges (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    ∑ i : V_L, G.degree (.inl i) = #G.edgeFinset := by
  have h := isBipartiteWith_sum_degrees_eq_card_edges (isBipartiteWith_finset_parts G hB)
  simpa [Finset.sum_map] using h

/-- Sum of right-vertex degrees in a bipartite graph on `V_L ⊕ V_R` equals `#G.edgeFinset`. -/
theorem isBipartiteWith_sum_degrees_inr_eq_card_edges (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    ∑ v : V_R, G.degree (.inr v) = #G.edgeFinset := by
  have h := isBipartiteWith_sum_degrees_eq_card_edges' (isBipartiteWith_finset_parts G hB)
  simpa [Finset.sum_map] using h

private lemma nat_sq_eq_add_two_mul_choose_two (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rcases n with _ | n
  · rfl
  · simp only [Nat.add_sub_cancel]; ring

/-- Cleared-denominator bipartite $4$-cycle trace formula:
`4 * c_4(G) = Tr((B * Bᵀ)^2) - ∑ i, d(.inl i)^2 - ∑ v, d(.inr v) * (d(.inr v) - 1)`. -/
theorem four_mul_cycleCount_four_eq_bipartite_trace (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    [DecidableEq V_L] : 4 * (G.cycleCount 4 : ℝ) =
      ((bipartiteBiadjMatrix G ℝ * (bipartiteBiadjMatrix G ℝ)ᵀ) ^ 2).trace -
        (∑ i : V_L, (G.degree (.inl i) : ℝ) ^ 2) -
        ∑ v : V_R, (G.degree (.inr v) : ℝ) * ((G.degree (.inr v) : ℝ) - 1) := by
  classical
  have htr4 := G.trace_adjMatrix_pow_four_eq
  have hbip := trace_adjMatrix_pow_two_mul_eq_two_mul_bipartite G hB ℝ (k := 2) (by decide)
  rw [show (2 * 2 : ℕ) = 4 from rfl] at hbip
  have hedgeL : (∑ i : V_L, (G.degree (.inl i) : ℝ)) = (#G.edgeFinset : ℝ) := by
    exact_mod_cast isBipartiteWith_sum_degrees_inl_eq_card_edges G hB
  have hsqL : ∑ i : V_L, (G.degree (.inl i) : ℝ) ^ 2 =
      (#G.edgeFinset : ℝ) + 2 * ∑ i : V_L, ((G.degree (.inl i)).choose 2 : ℝ) := by
    have hnat : ∑ i : V_L, G.degree (.inl i) ^ 2 =
        (∑ i : V_L, G.degree (.inl i)) + 2 * ∑ i : V_L, (G.degree (.inl i)).choose 2 := by
      simp_rw [nat_sq_eq_add_two_mul_choose_two, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcast : ∑ i : V_L, (G.degree (.inl i) : ℝ) ^ 2 = (∑ i : V_L, (G.degree (.inl i) : ℝ)) +
        2 * ∑ i : V_L, ((G.degree (.inl i)).choose 2 : ℝ) := by exact_mod_cast hnat
    linarith [hcast, hedgeL]
  have hchR : 2 * ∑ v : V_R, ((G.degree (.inr v)).choose 2 : ℝ) =
      ∑ v : V_R, (G.degree (.inr v) : ℝ) * ((G.degree (.inr v) : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hnat : 2 * (G.degree (.inr v)).choose 2 = G.degree (.inr v) * (G.degree (.inr v) - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    rcases hn : G.degree (.inr v) with _ | n
    · simp
    · have hreal : (2 * (n + 1).choose 2 : ℝ) = ((n + 1 : ℕ) : ℝ) * (((n + 1 - 1 : ℕ) : ℝ)) := by
        exact_mod_cast (by simpa [hn] using hnat)
      simpa [Nat.cast_add, Nat.cast_one] using hreal
  have hsplit : ∑ w : V_L ⊕ V_R, ((G.degree w).choose 2 : ℝ) =
      (∑ i : V_L, ((G.degree (.inl i)).choose 2 : ℝ)) +
        (∑ v : V_R, ((G.degree (.inr v)).choose 2 : ℝ)) := Fintype.sum_sum_type _
  linarith

/-- Normalized bipartite $4$-cycle trace formula over `ℝ`. -/
theorem cycleCount_four_eq_bipartite_trace (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) [DecidableEq V_L] :
    (G.cycleCount 4 : ℝ) = (1 / 4 : ℝ) *
      (((bipartiteBiadjMatrix G ℝ * (bipartiteBiadjMatrix G ℝ)ᵀ) ^ 2).trace -
        (∑ i : V_L, (G.degree (.inl i) : ℝ) ^ 2) -
        ∑ v : V_R, (G.degree (.inr v) : ℝ) * ((G.degree (.inr v) : ℝ) - 1)) := by
  linarith [four_mul_cycleCount_four_eq_bipartite_trace G hB]

/-- Exact integer form of the bipartite $4$-cycle trace formula. -/
theorem four_mul_cycleCount_four_eq_bipartite_trace_int (G : SimpleGraph (V_L ⊕ V_R))
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    [DecidableEq V_L] : 4 * (G.cycleCount 4 : ℤ) =
      ((bipartiteBiadjMatrix G ℤ * (bipartiteBiadjMatrix G ℤ)ᵀ) ^ 2).trace -
        (∑ i : V_L, (G.degree (.inl i) : ℤ) ^ 2) -
        ∑ v : V_R, (G.degree (.inr v) : ℤ) * ((G.degree (.inr v) : ℤ) - 1) := by
  have hreal := four_mul_cycleCount_four_eq_bipartite_trace G hB
  have hmap : bipartiteBiadjMatrix G ℝ = (bipartiteBiadjMatrix G ℤ).map Int.cast :=
    (bipartiteBiadjMatrix_map G (Int.castRingHom ℝ)).symm
  have htr : ((bipartiteBiadjMatrix G ℝ * (bipartiteBiadjMatrix G ℝ)ᵀ) ^ 2).trace =
      (((bipartiteBiadjMatrix G ℤ * (bipartiteBiadjMatrix G ℤ)ᵀ) ^ 2).trace : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, Matrix.transpose_apply,
      hmap, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [htr] at hreal
  exact_mod_cast hreal

end FourCycleBipartite

/-! ### 5. Tanner Graphs, Biregularity, and LDPC Parity-Check Matrices -/

section TannerGraph

variable {W V : Type*}

/-- The Tanner graph of a binary parity-check matrix `H : Matrix W V (ZMod 2)`, with variable
nodes `Sum.inl v` (`v : V`) and check nodes `Sum.inr c` (`c : W`), adjacent iff `H c v = 1`. -/
def tannerGraph (H : Matrix W V (ZMod 2)) : SimpleGraph (V ⊕ W) where
  Adj u v := match u, v with
    | .inl a, .inr c => H c a = 1
    | .inr c, .inl a => H c a = 1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

theorem tannerGraph_def (H : Matrix W V (ZMod 2)) :
    tannerGraph H = {
      Adj := fun u v ↦ match u, v with
        | .inl a, .inr c => H c a = 1
        | .inr c, .inl a => H c a = 1
        | _, _ => False
      symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
      loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := by rfl

/-- Decidability of adjacency in `tannerGraph H`. -/
instance instDecidableRelTannerGraphAdj (H : Matrix W V (ZMod 2)) :
    DecidableRel (tannerGraph H).Adj
  | .inl v, .inr c => inferInstanceAs (Decidable (H c v = 1))
  | .inr c, .inl v => inferInstanceAs (Decidable (H c v = 1))
  | .inl _, .inl _ | .inr _, .inr _ => inferInstanceAs (Decidable False)

@[simp, grind =] theorem tannerGraph_adj_inl_inr (H : Matrix W V (ZMod 2)) (v : V) (c : W) :
    (tannerGraph H).Adj (.inl v) (.inr c) ↔ H c v = 1 := by
  simp [tannerGraph_def]

@[simp, grind =] theorem tannerGraph_adj_inr_inl (H : Matrix W V (ZMod 2)) (c : W) (v : V) :
    (tannerGraph H).Adj (.inr c) (.inl v) ↔ H c v = 1 := by
  simp [tannerGraph_def]

@[simp] theorem tannerGraph_adj_inl_inl (H : Matrix W V (ZMod 2)) (u v : V) :
    ¬ (tannerGraph H).Adj (.inl u) (.inl v) := by
  simp [tannerGraph_def]

@[simp] theorem tannerGraph_adj_inr_inr (H : Matrix W V (ZMod 2)) (c d : W) :
    ¬ (tannerGraph H).Adj (.inr c) (.inr d) := by
  simp [tannerGraph_def]

theorem tannerGraph_adj_iff (H : Matrix W V (ZMod 2)) (x y : V ⊕ W) :
    (tannerGraph H).Adj x y ↔ (∃ v c, x = .inl v ∧ y = .inr c ∧ H c v = 1) ∨
      (∃ v c, x = .inr c ∧ y = .inl v ∧ H c v = 1) := by cases x <;> cases y <;> simp

/-- `tannerGraph H` is bipartite with variable part `Set.range Sum.inl` and check part
`Set.range Sum.inr`. -/
theorem isBipartiteWith_tannerGraph (H : Matrix W V (ZMod 2)) :
    (tannerGraph H).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.isCompl_range_inl_range_inr.disjoint
  mem_of_adj := by
    rintro (v | c) (v' | c') hadj
    · exact False.elim (tannerGraph_adj_inl_inl H v v' hadj)
    · exact Or.inl ⟨⟨v, rfl⟩, ⟨c', rfl⟩⟩
    · exact Or.inr ⟨⟨c, rfl⟩, ⟨v', rfl⟩⟩
    · exact False.elim (tannerGraph_adj_inr_inr H c c' hadj)

/-- `tannerGraph H` is bipartite. -/
theorem isBipartite_tannerGraph (H : Matrix W V (ZMod 2)) : (tannerGraph H).IsBipartite :=
  (isBipartiteWith_tannerGraph H).isBipartite

/-- Canonical graph isomorphism between `tannerGraph H : SimpleGraph (V ⊕ W)` and
`ofBiadjMatrix H : SimpleGraph (W ⊕ V)` given by `Equiv.sumComm V W`. -/
def tannerGraphIsoOfBiadjMatrix (H : Matrix W V (ZMod 2)) :
    tannerGraph H ≃g ofBiadjMatrix H where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by rintro (v | c) (v' | c') <;> simp

@[simp] theorem tannerGraphIsoOfBiadjMatrix_apply (H : Matrix W V (ZMod 2)) (x : V ⊕ W) :
    tannerGraphIsoOfBiadjMatrix H x = Equiv.sumComm V W x := by rfl

@[simp] theorem tannerGraphIsoOfBiadjMatrix_symm_apply (H : Matrix W V (ZMod 2)) (y : W ⊕ V) :
    (tannerGraphIsoOfBiadjMatrix H).symm y = Equiv.sumComm W V y := by rfl

@[simp] theorem bipartiteBiadjMatrix_tannerGraph_real (H : Matrix W V (ZMod 2)) :
    bipartiteBiadjMatrix (tannerGraph H) ℝ = (toRealMatrix H)ᵀ := by
  ext v c
  simp [bipartiteBiadjMatrix_apply, toRealMatrix_apply, zmodTwoToReal_def]

/-- Block decomposition of the real adjacency matrix of `tannerGraph H`. -/
theorem adjMatrix_tannerGraph_real (H : Matrix W V (ZMod 2)) :
    (tannerGraph H).adjMatrix ℝ =
      Matrix.fromBlocks 0 (toRealMatrix H)ᵀ (toRealMatrix H) 0 := by
  rw [adjMatrix_eq_fromBlocks_bipartiteBiadjMatrix _ (isBipartiteWith_tannerGraph H) ℝ,
    bipartiteBiadjMatrix_tannerGraph_real, Matrix.transpose_transpose]

section TannerTraces

variable [Fintype W] [Fintype V]

/-- For `H_ℝ = toRealMatrix H`, `((H_ℝ * H_ℝᵀ) ^ k) c c` counts closed walks of length `2 * k`
in `tannerGraph H` starting and ending at check node `.inr c`. -/
theorem tannerGraph_mul_transpose_pow_apply_eq_card_walk [DecidableEq W] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) (k : ℕ) (c : W) :
    ((toRealMatrix H * (toRealMatrix H)ᵀ) ^ k) c c =
      (Fintype.card {w : (tannerGraph H).Walk (.inr c) (.inr c) // w.length = 2 * k} : ℝ) := by
  simpa using transpose_mul_bipartite_pow_apply_eq_card_walk (tannerGraph H)
    (isBipartiteWith_tannerGraph H) ℝ k c

/-- For `H_ℝ = toRealMatrix H`, `((H_ℝ * H_ℝᵀ) ^ k).trace` counts closed walks of length `2 * k`
in `tannerGraph H` starting at check nodes. -/
theorem trace_tannerGraph_mul_transpose_pow_eq_card_closedWalks [DecidableEq W] [DecidableEq V]
    (H : Matrix W V (ZMod 2)) (k : ℕ) :
    ((toRealMatrix H * (toRealMatrix H)ᵀ) ^ k).trace =
      ((∑ c : W, Fintype.card
        {w : (tannerGraph H).Walk (.inr c) (.inr c) // w.length = 2 * k} : ℕ) : ℝ) := by
  simpa using trace_transpose_mul_bipartite_pow_eq_card_closedWalks (tannerGraph H)
    (isBipartiteWith_tannerGraph H) ℝ k

private lemma tannerGraph_degree_inr (H : Matrix W V (ZMod 2)) (c : W) :
    (ofBiadjMatrix H).degree (.inl c) = (tannerGraph H).degree (.inr c) :=
  (tannerGraphIsoOfBiadjMatrix H).degree_eq (.inr c)

private lemma tannerGraph_degree_inl (H : Matrix W V (ZMod 2)) (v : V) :
    (ofBiadjMatrix H).degree (.inr v) = (tannerGraph H).degree (.inl v) :=
  (tannerGraphIsoOfBiadjMatrix H).degree_eq (.inl v)

/-- Cleared-denominator $4$-cycle trace formula for `tannerGraph H` via `toRealMatrix H`. -/
theorem four_mul_cycleCount_four_tannerGraph [DecidableEq W] (H : Matrix W V (ZMod 2)) :
    4 * ((tannerGraph H).cycleCount 4 : ℝ) =
      ((toRealMatrix H * (toRealMatrix H)ᵀ) ^ 2).trace -
        (∑ c : W, ((tannerGraph H).degree (.inr c) : ℝ) ^ 2) -
        ∑ v : V, ((tannerGraph H).degree (.inl v) : ℝ) *
          (((tannerGraph H).degree (.inl v) : ℝ) - 1) := by
  have hcyc : (tannerGraph H).cycleCount 4 = (ofBiadjMatrix H).cycleCount 4 :=
    (tannerGraphIsoOfBiadjMatrix H).cycleCount_eq 4
  have h4 := four_mul_cycleCount_four_eq_bipartite_trace (ofBiadjMatrix H)
    (isBipartiteWith_ofBiadjMatrix H)
  simpa [hcyc, tannerGraph_degree_inr H, tannerGraph_degree_inl H] using h4

/-- Normalized $4$-cycle trace formula for `tannerGraph H` over `ℝ`. -/
theorem cycleCount_four_tannerGraph [DecidableEq W] (H : Matrix W V (ZMod 2)) :
    ((tannerGraph H).cycleCount 4 : ℝ) = (1 / 4 : ℝ) *
      (((toRealMatrix H * (toRealMatrix H)ᵀ) ^ 2).trace -
        (∑ c : W, ((tannerGraph H).degree (.inr c) : ℝ) ^ 2) -
        ∑ v : V, ((tannerGraph H).degree (.inl v) : ℝ) *
          (((tannerGraph H).degree (.inl v) : ℝ) - 1)) := by
  linarith [four_mul_cycleCount_four_tannerGraph H]

/-- Integer form of the $4$-cycle trace formula for `tannerGraph H`. -/
theorem four_mul_cycleCount_four_tannerGraph_int [DecidableEq W] (H : Matrix W V (ZMod 2)) :
    4 * ((tannerGraph H).cycleCount 4 : ℤ) =
      (((bipartiteBiadjMatrix (ofBiadjMatrix H) ℤ) *
          (bipartiteBiadjMatrix (ofBiadjMatrix H) ℤ)ᵀ) ^ 2).trace -
        (∑ c : W, ((tannerGraph H).degree (.inr c) : ℤ) ^ 2) -
        ∑ v : V, ((tannerGraph H).degree (.inl v) : ℤ) *
          (((tannerGraph H).degree (.inl v) : ℤ) - 1) := by
  have hcyc : (tannerGraph H).cycleCount 4 = (ofBiadjMatrix H).cycleCount 4 :=
    (tannerGraphIsoOfBiadjMatrix H).cycleCount_eq 4
  have h4 := four_mul_cycleCount_four_eq_bipartite_trace_int (ofBiadjMatrix H)
    (isBipartiteWith_ofBiadjMatrix H)
  simpa [hcyc, tannerGraph_degree_inr H, tannerGraph_degree_inl H] using h4

end TannerTraces

end TannerGraph

section Biregular

variable {V_L V_R : Type*} [Fintype V_L] [Fintype V_R]

/-- A bipartite graph on `V_L ⊕ V_R` is `(dL, dR)`-biregular if every left vertex has degree `dL`
and every right vertex has degree `dR`. -/
def IsBiregular (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj] (dL dR : ℕ) : Prop :=
  G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
    (∀ u : V_L, G.degree (.inl u) = dL) ∧ (∀ v : V_R, G.degree (.inr v) = dR)

theorem isBiregular_def (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj] (dL dR : ℕ) :
    IsBiregular G dL dR = (G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (∀ u : V_L, G.degree (.inl u) = dL) ∧ (∀ v : V_R, G.degree (.inr v) = dR)) := by rfl

@[simp, grind =] theorem isBiregular_iff (G : SimpleGraph (V_L ⊕ V_R)) [DecidableRel G.Adj]
    (dL dR : ℕ) : IsBiregular G dL dR ↔ G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (∀ u : V_L, G.degree (.inl u) = dL) ∧ (∀ v : V_R, G.degree (.inr v) = dR) := by rfl

theorem IsBiregular.isBipartiteWith {G : SimpleGraph (V_L ⊕ V_R)} [DecidableRel G.Adj]
    {dL dR : ℕ} (h : IsBiregular G dL dR) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := h.1

theorem IsBiregular.degree_inl {G : SimpleGraph (V_L ⊕ V_R)} [DecidableRel G.Adj]
    {dL dR : ℕ} (h : IsBiregular G dL dR) (u : V_L) : G.degree (.inl u) = dL := h.2.1 u

theorem IsBiregular.degree_inr {G : SimpleGraph (V_L ⊕ V_R)} [DecidableRel G.Adj]
    {dL dR : ℕ} (h : IsBiregular G dL dR) (v : V_R) : G.degree (.inr v) = dR := h.2.2 v

/-- In a `(dL, dR)`-biregular graph on `V_L ⊕ V_R`, `#G.edgeFinset = dL * Fintype.card V_L`. -/
theorem IsBiregular.card_edgeFinset_eq_left {G : SimpleGraph (V_L ⊕ V_R)} [DecidableRel G.Adj]
    {dL dR : ℕ} (h : IsBiregular G dL dR) : #G.edgeFinset = dL * Fintype.card V_L := by
  rw [← isBipartiteWith_sum_degrees_inl_eq_card_edges G h.isBipartiteWith]
  simp [h.degree_inl, mul_comm]

/-- In a `(dL, dR)`-biregular graph on `V_L ⊕ V_R`, `#G.edgeFinset = dR * Fintype.card V_R`. -/
theorem IsBiregular.card_edgeFinset_eq_right {G : SimpleGraph (V_L ⊕ V_R)} [DecidableRel G.Adj]
    {dL dR : ℕ} (h : IsBiregular G dL dR) : #G.edgeFinset = dR * Fintype.card V_R := by
  rw [← isBipartiteWith_sum_degrees_inr_eq_card_edges G h.isBipartiteWith]
  simp [h.degree_inr, mul_comm]

/-- Double-counting edge incidences: `dL * Fintype.card V_L = dR * Fintype.card V_R`. -/
theorem IsBiregular.mul_card_eq {G : SimpleGraph (V_L ⊕ V_R)} [DecidableRel G.Adj]
    {dL dR : ℕ} (h : IsBiregular G dL dR) : dL * Fintype.card V_L = dR * Fintype.card V_R :=
  h.card_edgeFinset_eq_left.symm.trans h.card_edgeFinset_eq_right

end Biregular

/-! ### 6. LDPC Parity-Check Matrices and Codeword Distance -/

section ParityCheckWeights

variable {W V F : Type*} [Zero F] [DecidableEq F]

/-- The column weight of column `v` in a matrix `H`, counting nonzero entries. -/
def colWeight [Fintype W] (H : Matrix W V F) (v : V) : ℕ :=
  (Finset.univ.filter fun c : W ↦ H c v ≠ 0).card

theorem colWeight_def [Fintype W] (H : Matrix W V F) (v : V) :
    colWeight H v = (Finset.univ.filter fun c : W ↦ H c v ≠ 0).card := by rfl

/-- The row weight of row `c` in a matrix `H`, counting nonzero entries. -/
def rowWeight [Fintype V] (H : Matrix W V F) (c : W) : ℕ :=
  (Finset.univ.filter fun v : V ↦ H c v ≠ 0).card

theorem rowWeight_def [Fintype V] (H : Matrix W V F) (c : W) :
    rowWeight H c = (Finset.univ.filter fun v : V ↦ H c v ≠ 0).card := by rfl

/-- A matrix `H` is `(γ, k)`-regular if every column has weight `γ` and every row has weight `k`.
-/
def IsRegularParityCheck [Fintype W] [Fintype V] (H : Matrix W V F) (γ k : ℕ) : Prop :=
  (∀ v : V, colWeight H v = γ) ∧ (∀ c : W, rowWeight H c = k)

theorem isRegularParityCheck_def [Fintype W] [Fintype V] (H : Matrix W V F) (γ k : ℕ) :
    IsRegularParityCheck H γ k = ((∀ v : V, colWeight H v = γ) ∧ (∀ c : W, rowWeight H c = k)) := by
  rfl

@[simp, grind =] theorem isRegularParityCheck_iff [Fintype W] [Fintype V]
    (H : Matrix W V F) (γ k : ℕ) : IsRegularParityCheck H γ k ↔
      (∀ v : V, colWeight H v = γ) ∧ (∀ c : W, rowWeight H c = k) := by rfl

/-- Decidability of `IsRegularParityCheck H γ k`. -/
instance instDecidableIsRegularParityCheck [Fintype W] [Fintype V] (H : Matrix W V F)
    (γ k : ℕ) : Decidable (IsRegularParityCheck H γ k) :=
  decidable_of_iff _ (isRegularParityCheck_iff H γ k).symm

/-- A matrix `H` is `(γMax, kMax)`-sparse (finite-length LDPC) if column weights are `≤ γMax`
and row weights are `≤ kMax`. -/
def IsLDPCMatrix [Fintype W] [Fintype V] (H : Matrix W V F) (γMax kMax : ℕ) : Prop :=
  (∀ v : V, colWeight H v ≤ γMax) ∧ (∀ c : W, rowWeight H c ≤ kMax)

theorem isLDPCMatrix_def [Fintype W] [Fintype V] (H : Matrix W V F) (γMax kMax : ℕ) :
    IsLDPCMatrix H γMax kMax =
      ((∀ v : V, colWeight H v ≤ γMax) ∧ (∀ c : W, rowWeight H c ≤ kMax)) := by rfl

@[simp, grind =] theorem isLDPCMatrix_iff [Fintype W] [Fintype V]
    (H : Matrix W V F) (γMax kMax : ℕ) : IsLDPCMatrix H γMax kMax ↔
      (∀ v : V, colWeight H v ≤ γMax) ∧ (∀ c : W, rowWeight H c ≤ kMax) := by rfl

/-- Decidability of `IsLDPCMatrix H γMax kMax`. -/
instance instDecidableIsLDPCMatrix [Fintype W] [Fintype V] (H : Matrix W V F)
    (γMax kMax : ℕ) : Decidable (IsLDPCMatrix H γMax kMax) :=
  decidable_of_iff _ (isLDPCMatrix_iff H γMax kMax).symm

theorem IsRegularParityCheck.isLDPCMatrix [Fintype W] [Fintype V] {H : Matrix W V F} {γ k : ℕ}
    (h : IsRegularParityCheck H γ k) : IsLDPCMatrix H γ k :=
  ⟨fun v ↦ (h.1 v).le, fun c ↦ (h.2 c).le⟩

/-- A family `(H i)` is a bounded-degree LDPC family if uniform constants bound all column and
row weights across the family. -/
def IsLDPCFamily {ι : Type*} {W V : ι → Type*} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
    (H : ∀ i, Matrix (W i) (V i) F) : Prop :=
  ∃ γMax kMax : ℕ, ∀ i : ι, IsLDPCMatrix (H i) γMax kMax

theorem isLDPCFamily_def {ι : Type*} {W V : ι → Type*} [∀ i, Fintype (W i)]
    [∀ i, Fintype (V i)] (H : ∀ i, Matrix (W i) (V i) F) :
    IsLDPCFamily H = ∃ γMax kMax : ℕ, ∀ i : ι, IsLDPCMatrix (H i) γMax kMax := by rfl

@[simp] theorem isLDPCFamily_iff {ι : Type*} {W V : ι → Type*} [∀ i, Fintype (W i)]
    [∀ i, Fintype (V i)] (H : ∀ i, Matrix (W i) (V i) F) :
    IsLDPCFamily H ↔ ∃ γMax kMax : ℕ, ∀ i : ι, IsLDPCMatrix (H i) γMax kMax := by rfl

/-- An asymptotic sequence `(H n)` is sublinearly sparse if normalized column and row weights
tend to `0` relative to the block length `|V n|`. -/
def IsAsymptoticLDPCFamily {W V : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Fintype (V n)]
    (H : ∀ n, Matrix (W n) (V n) F) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ v : V n,
    (colWeight (H n) v : ℝ) ≤ ε * Fintype.card (V n)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ c : W n,
      (rowWeight (H n) c : ℝ) ≤ ε * Fintype.card (V n))

theorem isAsymptoticLDPCFamily_def {W V : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Fintype (V n)]
    (H : ∀ n, Matrix (W n) (V n) F) : IsAsymptoticLDPCFamily H =
      ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ v : V n,
        (colWeight (H n) v : ℝ) ≤ ε * Fintype.card (V n)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ c : W n,
          (rowWeight (H n) c : ℝ) ≤ ε * Fintype.card (V n))) := by rfl

/-- Any bounded-degree LDPC family whose block lengths tend to infinity is asymptotically sparse.
-/
theorem IsLDPCFamily.isAsymptoticLDPCFamily {W V : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, Fintype (V n)] {H : ∀ n, Matrix (W n) (V n) F} (hH : IsLDPCFamily H)
    (hlen : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop) :
    IsAsymptoticLDPCFamily H := by
  obtain ⟨γMax, kMax, hbound⟩ := hH
  have haux : ∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
      (M : ℝ) ≤ ε * Fintype.card (V n) := by
    intro M ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlen.eventually_ge_atTop (Nat.ceil ((M : ℝ) / ε)))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hceil : (M : ℝ) / ε ≤ (Nat.ceil ((M : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have hn' : (Nat.ceil ((M : ℝ) / ε) : ℝ) ≤ (Fintype.card (V n) : ℝ) := by
      exact_mod_cast hN n hn
    exact (div_le_iff₀' hε).mp (hceil.trans hn')
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [haux γMax ε hε] with n hn v
    exact (Nat.cast_le.mpr ((hbound n).1 v)).trans hn
  · filter_upwards [haux kMax ε hε] with n hn c
    exact (Nat.cast_le.mpr ((hbound n).2 c)).trans hn

end ParityCheckWeights

section BinaryTannerCoding

variable {W V : Type*}

private lemma zmodTwo_ne_zero_iff_eq_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmodTwo_cases x with rfl | rfl <;> decide

/-- Column weight `colWeight H v` equals variable-node degree `(tannerGraph H).degree (.inl v)`.
-/
theorem colWeight_eq_degree_tannerGraph [Fintype W] [Fintype V] (H : Matrix W V (ZMod 2))
    (v : V) : colWeight H v = (tannerGraph H).degree (.inl v) := by
  have h1 : (Finset.univ.filter fun c : W ↦ H c v ≠ 0) =
      (Finset.univ.filter fun c : W ↦ (tannerGraph H).Adj (.inl v) (.inr c)) := by
    ext c; simp [zmodTwo_ne_zero_iff_eq_one]
  rw [colWeight_def, h1, ← (tannerGraph H).card_neighborFinset_eq_degree]
  have hnbr : (tannerGraph H).neighborFinset (.inl v) =
      (Finset.univ.filter fun c : W ↦ (tannerGraph H).Adj (.inl v) (.inr c)).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (x | x) <;> [simp; simp]
  rw [hnbr, Finset.card_map]

/-- Row weight `rowWeight H c` equals check-node degree `(tannerGraph H).degree (.inr c)`. -/
theorem rowWeight_eq_degree_tannerGraph [Fintype W] [Fintype V] (H : Matrix W V (ZMod 2))
    (c : W) : rowWeight H c = (tannerGraph H).degree (.inr c) := by
  have h1 : (Finset.univ.filter fun v : V ↦ H c v ≠ 0) =
      (Finset.univ.filter fun v : V ↦ (tannerGraph H).Adj (.inl v) (.inr c)) := by
    ext v; simp [zmodTwo_ne_zero_iff_eq_one]
  rw [rowWeight_def, h1, ← (tannerGraph H).card_neighborFinset_eq_degree]
  have hnbr : (tannerGraph H).neighborFinset (.inr c) =
      (Finset.univ.filter fun v : V ↦ (tannerGraph H).Adj (.inl v) (.inr c)).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (x | x) <;> [simp [SimpleGraph.adj_comm]; simp]
  rw [hnbr, Finset.card_map]

/-- `H` is `(γ, k)`-regular iff `tannerGraph H` is `(γ, k)`-biregular. -/
theorem isRegularParityCheck_iff_isBiregular_tannerGraph [Fintype W] [Fintype V]
    (H : Matrix W V (ZMod 2)) (γ k : ℕ) :
    IsRegularParityCheck H γ k ↔ IsBiregular (tannerGraph H) γ k := by
  rw [isRegularParityCheck_iff, isBiregular_iff]
  simp only [colWeight_eq_degree_tannerGraph, rowWeight_eq_degree_tannerGraph,
    isBipartiteWith_tannerGraph H, true_and]

theorem IsRegularParityCheck.tannerGraph_degree_inl [Fintype W] [Fintype V]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (h : IsRegularParityCheck H γ k) (v : V) :
    (tannerGraph H).degree (.inl v) = γ :=
  (isRegularParityCheck_iff_isBiregular_tannerGraph H γ k).mp h |>.degree_inl v

theorem IsRegularParityCheck.tannerGraph_degree_inr [Fintype W] [Fintype V]
    {H : Matrix W V (ZMod 2)} {γ k : ℕ} (h : IsRegularParityCheck H γ k) (c : W) :
    (tannerGraph H).degree (.inr c) = k :=
  (isRegularParityCheck_iff_isBiregular_tannerGraph H γ k).mp h |>.degree_inr c

/-- Double-counting for a `(γ, k)`-regular binary parity-check matrix:
`γ * Fintype.card V = k * Fintype.card W`. -/
theorem IsRegularParityCheck.mul_card_eq [Fintype W] [Fintype V] {H : Matrix W V (ZMod 2)}
    {γ k : ℕ} (h : IsRegularParityCheck H γ k) : γ * Fintype.card V = k * Fintype.card W :=
  ((isRegularParityCheck_iff_isBiregular_tannerGraph H γ k).mp h).mul_card_eq

private lemma mulVec_apply_zmodTwo [Fintype V] (H : Matrix W V (ZMod 2)) (x : V → ZMod 2)
    (c : W) : (H *ᵥ x) c = ((Finset.univ.filter fun v : V ↦
      x v ≠ 0 ∧ (tannerGraph H).Adj (.inl v) (.inr c)).card : ZMod 2) := by
  rw [Matrix.mulVec, dotProduct, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases zmodTwo_cases (x v) with hxv | hxv <;> rcases zmodTwo_cases (H c v) with hcv | hcv <;>
    simp [hxv, hcv]

/-- **Tanner-graph codeword characterization**: `x ∈ H.checkedBy` iff for every check `c`,
the number of nonzero coordinates of `x` adjacent to `c` in `tannerGraph H` is even. -/
theorem mem_checkedBy_iff_even_tannerGraph [Fintype V] (H : Matrix W V (ZMod 2))
    (x : V → ZMod 2) : x ∈ H.checkedBy ↔ ∀ c : W, Even (Finset.univ.filter fun v : V ↦
      x v ≠ 0 ∧ (tannerGraph H).Adj (.inl v) (.inr c)).card := by
  rw [Matrix.mem_checkedBy_iff]
  constructor
  · intro hx c; have hc : (H *ᵥ x) c = 0 := congrFun hx c
    rw [mulVec_apply_zmodTwo, ZMod.natCast_eq_zero_iff] at hc; exact even_iff_two_dvd.mpr hc
  · intro h; ext c; rw [mulVec_apply_zmodTwo, Pi.zero_apply, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp (h c)

/-- Indicator binary word `V → ZMod 2` of a variable subset `S : Finset V`. -/
def indicatorWord [DecidableEq V] (S : Finset V) : V → ZMod 2 := fun v ↦ if v ∈ S then 1 else 0

theorem indicatorWord_def [DecidableEq V] (S : Finset V) :
    indicatorWord S = fun v ↦ if v ∈ S then 1 else 0 := by rfl

@[simp, grind =] theorem indicatorWord_apply [DecidableEq V] (S : Finset V) (v : V) :
    indicatorWord S v = if v ∈ S then 1 else 0 := by rfl

@[simp] theorem hammingNorm_indicatorWord [Fintype V] [DecidableEq V] (S : Finset V) :
    hammingNorm (indicatorWord S) = S.card := by
  have h : Finset.univ.filter (fun v : V ↦ indicatorWord S v ≠ 0) = S := by
    ext v; simp [indicatorWord_apply]
  rw [hammingNorm, h]

@[simp] theorem indicatorWord_ne_zero_iff [DecidableEq V] (S : Finset V) :
    indicatorWord S ≠ 0 ↔ S.Nonempty := by
  constructor
  · intro h; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact h (funext fun v ↦ by simp [hemp])
  · rintro ⟨v, hv⟩ h0; have hv0 := congrFun h0 v; simp [hv] at hv0

theorem indicatorWord_filter_ne_zero_eq [Fintype V] [DecidableEq V] (x : V → ZMod 2) :
    indicatorWord (Finset.univ.filter fun v : V ↦ x v ≠ 0) = x := by
  ext v; rcases zmodTwo_cases (x v) with hv | hv <;> simp [hv]

/-- **Tanner-graph distance characterization**: `hammingMinDist H.checkedBy` equals the infimum
size of a nonempty variable subset `S` whose check-node neighborhoods in `S` all have even
cardinality. -/
theorem hammingMinDist_checkedBy_eq_sInf [Fintype V] (H : Matrix W V (ZMod 2)) :
    Set.hammingMinDist (H.checkedBy : Set (V → ZMod 2)) =
      sInf {d : ℕ | ∃ S : Finset V, S.Nonempty ∧
        (∀ c : W, Even (S.filter fun v ↦ (tannerGraph H).Adj (.inl v) (.inr c)).card) ∧
        S.card = d} := by
  classical
  rw [← Submodule.coe_toAddSubgroup, Set.hammingMinDist_eq_sInf_hammingNorm]
  congr 1; ext d; constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    rw [Submodule.mem_toAddSubgroup] at hx
    let S := Finset.univ.filter fun v : V ↦ x v ≠ 0
    refine ⟨S, ?_, ?_, ?_⟩
    · rw [← indicatorWord_ne_zero_iff S, indicatorWord_filter_ne_zero_eq x]; exact hx0
    · intro c
      have hc := (mem_checkedBy_iff_even_tannerGraph H x).mp hx c
      simpa [S, Finset.filter_filter] using hc
    · simp only [S, hammingNorm]
  · rintro ⟨S, hSne, hSev, rfl⟩
    refine ⟨indicatorWord S, ?_, (indicatorWord_ne_zero_iff S).mpr hSne,
      hammingNorm_indicatorWord S⟩
    rw [Submodule.mem_toAddSubgroup, mem_checkedBy_iff_even_tannerGraph]
    intro c
    have hfilt : (Finset.univ.filter fun v : V ↦
        indicatorWord S v ≠ 0 ∧ (tannerGraph H).Adj (.inl v) (.inr c)) =
      S.filter fun v ↦ (tannerGraph H).Adj (.inl v) (.inr c) := by
      ext v; simp [indicatorWord_apply]
    rw [hfilt]; exact hSev c

end BinaryTannerCoding

end Papers.arxiv_2607_13666

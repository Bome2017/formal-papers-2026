module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, "Non-Adaptive Learning of Sparse
   Erdős--Rényi Graphs via Affine Splitting", arXiv:2609.33704 (v1),
   https://arxiv.org/abs/2609.33704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Block Hierarchy, Level Graphs, and Typical Sparse Graphs

This module formalizes the combinatorial setup and deterministic structural bounds for
non-adaptive graph learning via binary splitting (`arXiv:2609.33704v1`), under standard Lean
axioms:

1. **Edge-detecting queries**: `edgeQuery` on `Set V` and `edgeQueryFinset` on `Finset V`,
   including `{0, 1}`-valuedness, monotonicity, and empty-set evaluation.
2. **Power-of-two block hierarchy and padding**: base block exponent `baseBlockExp`, block
   counts `numBlocks`, hierarchy depth `numLevels`, power-of-two vertex padding `paddedExp` and
   `paddedSize`, vertex blocks `blockFinset`, vertex-to-block projection `blockOfVertex`, binary
   children `leftChild` and `rightChild`, and singleton leaves at the final level.
3. **Level graphs and edge-count invariants**: defective blocks `IsDefectiveBlock`, defective
   pairs `IsDefectivePair` and `IsDefectiveSym2`, level graphs `levelGraph`, internal edge
   counts `internalEdgeCount`, defective pair counts `defectivePairCount`, maximum crossing
   degrees `maxCrossingDegree`, monotonicity of internal edges across levels, and the
   deterministic bound `defectivePairCount_le`.
4. **Typical graphs**: `IsTypicalGraph`, the cumulative defective-pair bound
   `sum_defectivePairCount_le_of_isTypicalGraph`, and an explicit non-vacuity witness on `8`
   vertices.

## Main declarations

- `Papers.arxiv_2609_33704.edgeQuery`, `edgeQuery_eq_one_iff`, `edgeQuery_eq_zero_iff`,
  `edgeQuery_le_one`, `edgeQuery_mono`, `edgeQuery_empty`, `edgeQueryFinset`,
  `edgeQueryFinset_eq_edgeQuery`
- `Papers.arxiv_2609_33704.baseBlockExp`, `baseBlockExp_eq_ceil_logb`, `numBlocks`,
  `numBlocks_pos`, `numBlocks_succ`, `numLevels`, `hierarchy_range`
- `Papers.arxiv_2609_33704.paddedExp`, `paddedSize`, `le_paddedSize`, `paddedSize_lt_two_mul`,
  `paddedSize_eq_self_of_pow_two`
- `Papers.arxiv_2609_33704.blockSize`, `blockFinset`, `blockOfVertex`, `mem_blockFinset_iff`,
  `card_blockFinset`, `disjoint_blockFinset`, `biUnion_blockFinset`,
  `mem_blockFinset_iff_blockOfVertex_eq`, `leftChild`, `rightChild`, `leftChild_ne_rightChild`,
  `blockFinset_eq_union_children`, `disjoint_blockFinset_children`, `blockFinset_numLevels`
- `Papers.arxiv_2609_33704.IsDefectiveBlock`, `IsDefectivePair`, `IsDefectiveSym2`,
  `levelGraph`, `internalEdgeCount`, `defectivePairCount`, `maxCrossingDegree`,
  `internalEdgeCount_antitone`, `internalEdgeCount_le_base`, `internalEdgeCount_numLevels`,
  `levelGraph_numLevels_iso`, `defectivePairCount_numLevels`, `defectivePairCount_le`
- `Papers.arxiv_2609_33704.IsTypicalGraph`, `sum_defectivePairCount_le_of_isTypicalGraph`,
  `exampleGraph_isTypicalGraph`, `exampleGraph_defectivePairCount_le`,
  `exampleGraph_sum_defectivePairCount_le`, `exampleGraph_hierarchy_range`

## Source correspondence

Corresponds to `main.tex`, Section 2 (`sec:prelim`, `sec:problem`,
`sec:blocks`, `sec:structure`):
- `eq:edge-query`: `edgeQuery`, `edgeQueryFinset`, and basic query properties.
- `sec:problem` (power-of-two padding): `paddedExp`, `paddedSize`, `le_paddedSize`,
  `paddedSize_lt_two_mul`, `paddedSize_eq_self_of_pow_two`.
- `eq:g-levels`, `eq:g0-range`: `baseBlockExp`, `baseBlockExp_eq_ceil_logb`, `numBlocks`,
  `numLevels`, `hierarchy_range`, `blockSize`, `blockFinset`, `blockOfVertex`, `leftChild`,
  `rightChild`, and partition lemmas.
- `def:defective`, `eq:Hg-def`, `eq:Dg-def`, `eq:cross-def`: `IsDefectiveBlock`,
  `IsDefectivePair`, `IsDefectiveSym2`, `levelGraph`, `internalEdgeCount`,
  `defectivePairCount`, `maxCrossingDegree`.
- `lem:Dg-det` (`eq:Dg-bound`): `defectivePairCount_le`.
- `def:typical` (`eq:struct-edges`--`eq:struct-weighted`), `eq:sum-Dg`: `IsTypicalGraph`,
  `sum_defectivePairCount_le_of_isTypicalGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2609_33704

/-! ### Edge-Detecting Queries -/

/-- Edge-detecting query on a vertex subset `S`: returns `1` if the induced subgraph on `S`
contains at least one edge of `G`, and `0` otherwise. -/
noncomputable def edgeQuery {V : Type*} (G : SimpleGraph V) (S : Set V) : ℕ := by
  classical exact if ∃ x ∈ S, ∃ y ∈ S, G.Adj x y then 1 else 0

/-- An edge-detecting query returns `1` if and only if `S` spans at least one edge of `G`. -/
@[simp, grind =]
theorem edgeQuery_eq_one_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    edgeQuery G S = 1 ↔ ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
  classical
  unfold edgeQuery
  split_ifs with h
  · simp [h]
  · simp [h]

/-- An edge-detecting query returns `0` if and only if `S` is an independent set in `G`. -/
@[simp, grind =]
theorem edgeQuery_eq_zero_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    edgeQuery G S = 0 ↔ ¬ ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
  classical
  unfold edgeQuery
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Every edge-detecting query outcome is at most `1`. -/
theorem edgeQuery_le_one {V : Type*} (G : SimpleGraph V) (S : Set V) :
    edgeQuery G S ≤ 1 := by
  classical
  unfold edgeQuery
  split_ifs <;> omega

/-- Edge-detecting queries are monotone under subset inclusion. -/
theorem edgeQuery_mono {V : Type*} (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    edgeQuery G S ≤ edgeQuery G T := by
  classical
  unfold edgeQuery
  split_ifs with hS hT
  · exact le_rfl
  · exfalso
    rcases hS with ⟨x, hx, y, hy, hxy⟩
    exact hT ⟨x, hST hx, y, hST hy, hxy⟩
  · exact Nat.zero_le _
  · exact le_rfl

/-- An edge-detecting query on the empty vertex set returns `0`. -/
@[simp]
theorem edgeQuery_empty {V : Type*} (G : SimpleGraph V) :
    edgeQuery G (∅ : Set V) = 0 := by
  simp [edgeQuery_eq_zero_iff]

/-- Finite-set version of the edge-detecting query on `S : Finset V`. -/
noncomputable def edgeQueryFinset {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical exact if ∃ x ∈ S, ∃ y ∈ S, G.Adj x y then 1 else 0

/-- `edgeQueryFinset` agrees with `edgeQuery` on the coerced set `(S : Set V)`. -/
theorem edgeQueryFinset_eq_edgeQuery {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    edgeQueryFinset G S = edgeQuery G (S : Set V) := by
  classical
  unfold edgeQueryFinset edgeQuery
  simp only [Finset.mem_coe]

/-- `edgeQueryFinset` returns `1` iff `S` contains endpoints of an edge of `G`. -/
@[simp, grind =]
theorem edgeQueryFinset_eq_one_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    edgeQueryFinset G S = 1 ↔ ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
  rw [edgeQueryFinset_eq_edgeQuery, edgeQuery_eq_one_iff]
  simp only [Finset.mem_coe]

/-- `edgeQueryFinset` returns `0` iff `S` spans no edge of `G`. -/
@[simp, grind =]
theorem edgeQueryFinset_eq_zero_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    edgeQueryFinset G S = 0 ↔ ¬ ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
  rw [edgeQueryFinset_eq_edgeQuery, edgeQuery_eq_zero_iff]
  simp only [Finset.mem_coe]

/-- Every `edgeQueryFinset` outcome is at most `1`. -/
theorem edgeQueryFinset_le_one {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    edgeQueryFinset G S ≤ 1 := by
  rw [edgeQueryFinset_eq_edgeQuery]
  exact edgeQuery_le_one G (S : Set V)

/-- `edgeQueryFinset` is monotone under finset inclusion. -/
theorem edgeQueryFinset_mono {V : Type*} (G : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T) :
    edgeQueryFinset G S ≤ edgeQueryFinset G T := by
  rw [edgeQueryFinset_eq_edgeQuery, edgeQueryFinset_eq_edgeQuery]
  exact edgeQuery_mono G (Finset.coe_subset.mpr hST)

/-- `edgeQueryFinset` vanishes on the empty finset. -/
@[simp]
theorem edgeQueryFinset_empty {V : Type*} (G : SimpleGraph V) :
    edgeQueryFinset G (∅ : Finset V) = 0 := by
  simp

/-! ### Power-of-Two Hierarchy and Vertex Padding -/

/-- Base-level block exponent `m₀ = ⌈log₂ √kbar⌉` encoded via `Nat.clog 2 ⌈√kbar⌉₊`. -/
noncomputable def baseBlockExp (kbar : ℝ) : ℕ :=
  Nat.clog 2 ⌈√kbar⌉₊

/-- Definitional unfolding of `baseBlockExp`. -/
theorem baseBlockExp_def (kbar : ℝ) : baseBlockExp kbar = Nat.clog 2 ⌈√kbar⌉₊ := rfl

/-- For `1 ≤ kbar`, `baseBlockExp kbar` equals `⌈log₂ √kbar⌉` as an integer. -/
theorem baseBlockExp_eq_ceil_logb {kbar : ℝ} (hk : 1 ≤ kbar) :
    (baseBlockExp kbar : ℤ) = ⌈Real.logb 2 √kbar⌉ := by
  have hx1 : 1 ≤ √kbar := Real.one_le_sqrt.mpr hk
  have hx0 : 0 < √kbar := lt_of_lt_of_le zero_lt_one hx1
  have hlog0 : 0 ≤ Real.logb 2 √kbar := Real.logb_nonneg one_lt_two hx1
  have hnat : baseBlockExp kbar = ⌈Real.logb 2 √kbar⌉₊ := by
    apply le_antisymm
    · rw [baseBlockExp, Nat.clog_le_iff_le_pow one_lt_two, Nat.ceil_le]
      have h1 : Real.logb 2 √kbar ≤ (⌈Real.logb 2 √kbar⌉₊ : ℝ) := Nat.le_ceil _
      rw [Real.logb_le_iff_le_rpow one_lt_two hx0, Real.rpow_natCast] at h1
      exact_mod_cast h1
    · rw [Nat.ceil_le, Real.logb_le_iff_le_rpow one_lt_two hx0, Real.rpow_natCast]
      have h1 : ⌈√kbar⌉₊ ≤ 2 ^ baseBlockExp kbar := Nat.le_pow_clog one_lt_two _
      have h2 : √kbar ≤ (⌈√kbar⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ((⌈√kbar⌉₊ : ℕ) : ℝ) ≤ ((2 ^ baseBlockExp kbar : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h3
      exact le_trans h2 h3
  rw [hnat]
  exact Int.natCast_ceil_eq_ceil hlog0

/-- Number of blocks at level `j`: `g_j = 2 ^ (baseBlockExp kbar + j)`. -/
noncomputable def numBlocks (kbar : ℝ) (j : ℕ) : ℕ :=
  2 ^ (baseBlockExp kbar + j)

/-- Every level has strictly positive block count. -/
theorem numBlocks_pos (kbar : ℝ) (j : ℕ) : 0 < numBlocks kbar j := by
  unfold numBlocks
  positivity

/-- Block count doubles at each level: `g_{j + 1} = 2 * g_j`. -/
theorem numBlocks_succ (kbar : ℝ) (j : ℕ) :
    numBlocks kbar (j + 1) = 2 * numBlocks kbar j := by
  unfold numBlocks
  rw [← Nat.add_assoc, pow_succ']

/-- Number of refinement levels `L = m - baseBlockExp kbar` for `n = 2 ^ m` vertices. -/
noncomputable def numLevels (m : ℕ) (kbar : ℝ) : ℕ :=
  m - baseBlockExp kbar

/-- Definitional unfolding of `numLevels`. -/
theorem numLevels_def (m : ℕ) (kbar : ℝ) : numLevels m kbar = m - baseBlockExp kbar := rfl

/-- At the base level `j = 0`, the block count is at least `√kbar`. -/
theorem sqrt_le_numBlocks_zero (kbar : ℝ) : √kbar ≤ (numBlocks kbar 0 : ℝ) := by
  unfold numBlocks baseBlockExp
  rw [add_zero]
  have h1 : √kbar ≤ (⌈√kbar⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ⌈√kbar⌉₊ ≤ 2 ^ Nat.clog 2 ⌈√kbar⌉₊ := Nat.le_pow_clog one_lt_two _
  have h3 : ((⌈√kbar⌉₊ : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈√kbar⌉₊ : ℕ) : ℝ) := by exact_mod_cast h2
  exact le_trans h1 h3

/-- For `1 ≤ kbar`, the base block count satisfies `g_0 < 2 * √kbar`. -/
theorem numBlocks_zero_lt_two_mul_sqrt {kbar : ℝ} (hk : 1 ≤ kbar) :
    (numBlocks kbar 0 : ℝ) < 2 * √kbar := by
  unfold numBlocks baseBlockExp
  rw [add_zero]
  have hx1 : 1 ≤ √kbar := Real.one_le_sqrt.mpr hk
  by_cases hceil : ⌈√kbar⌉₊ ≤ 1
  · have hclog : Nat.clog 2 ⌈√kbar⌉₊ = 0 := by
      rw [← Nat.le_zero, Nat.clog_le_iff_le_pow one_lt_two, pow_zero]
      exact hceil
    rw [hclog, pow_zero, Nat.cast_one]
    linarith
  · have hceil_gt : 1 < ⌈√kbar⌉₊ := Nat.lt_of_not_ge hceil
    have hclog_ne : Nat.clog 2 ⌈√kbar⌉₊ ≠ 0 := by
      intro h0
      have hle : ⌈√kbar⌉₊ ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow one_lt_two).mp (by rw [h0])
      omega
    have hpow_lt : 2 ^ (Nat.clog 2 ⌈√kbar⌉₊ - 1) < ⌈√kbar⌉₊ := by
      by_contra! hle
      have hclog_le : Nat.clog 2 ⌈√kbar⌉₊ ≤ Nat.clog 2 ⌈√kbar⌉₊ - 1 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
      omega
    have hlt_sqrt : ((2 ^ (Nat.clog 2 ⌈√kbar⌉₊ - 1) : ℕ) : ℝ) < √kbar := by
      by_contra! hle
      have hceil_le : ⌈√kbar⌉₊ ≤ 2 ^ (Nat.clog 2 ⌈√kbar⌉₊ - 1) := Nat.ceil_le.mpr hle
      omega
    have hexp : Nat.clog 2 ⌈√kbar⌉₊ = (Nat.clog 2 ⌈√kbar⌉₊ - 1) + 1 := by omega
    rw [hexp, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    linarith

/-- Under `1 ≤ kbar` and `2 * √kbar < 2 ^ m`, the base block exponent is strictly below `m`. -/
theorem baseBlockExp_lt_of_two_mul_sqrt_lt {m : ℕ} {kbar : ℝ}
    (hk : 1 ≤ kbar) (hm : 2 * √kbar < (2 ^ m : ℝ)) :
    baseBlockExp kbar < m := by
  have hg0 : (numBlocks kbar 0 : ℝ) < (2 ^ m : ℝ) :=
    lt_trans (numBlocks_zero_lt_two_mul_sqrt hk) hm
  unfold numBlocks at hg0
  rw [add_zero] at hg0
  have hnat : 2 ^ baseBlockExp kbar < 2 ^ m := by exact_mod_cast hg0
  exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hnat

/-- At the final level `L = numLevels m kbar`, the number of blocks equals `2 ^ m`. -/
theorem numBlocks_numLevels {m : ℕ} {kbar : ℝ} (hm : baseBlockExp kbar ≤ m) :
    numBlocks kbar (numLevels m kbar) = 2 ^ m := by
  unfold numBlocks numLevels
  rw [Nat.add_sub_of_le hm]

/-- For `j ≤ numLevels m kbar`, `numBlocks kbar j` divides `2 ^ m` with quotient
`2 ^ (numLevels m kbar - j)`. -/
theorem numBlocks_dvd_and_div {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) :
    numBlocks kbar j ∣ 2 ^ m ∧ 2 ^ m / numBlocks kbar j = 2 ^ (numLevels m kbar - j) := by
  have hexp : baseBlockExp kbar + j + (numLevels m kbar - j) = m := by
    unfold numLevels at hj ⊢
    omega
  have hmul : 2 ^ m = numBlocks kbar j * 2 ^ (numLevels m kbar - j) := by
    unfold numBlocks
    rw [← pow_add, hexp]
  refine ⟨⟨2 ^ (numLevels m kbar - j), hmul⟩, ?_⟩
  rw [hmul, Nat.mul_div_right _ (numBlocks_pos kbar j)]

/-- Combined range and divisibility properties of the block hierarchy when `1 ≤ kbar` and
`2 * √kbar < 2 ^ m`. -/
theorem hierarchy_range {m : ℕ} {kbar : ℝ} (hk : 1 ≤ kbar) (hm : 2 * √kbar < (2 ^ m : ℝ)) :
    √kbar ≤ (numBlocks kbar 0 : ℝ) ∧
    (numBlocks kbar 0 : ℝ) < 2 * √kbar ∧
    baseBlockExp kbar < m ∧
    1 ≤ numLevels m kbar ∧
    numBlocks kbar (numLevels m kbar) = 2 ^ m ∧
    ∀ j ≤ numLevels m kbar,
      numBlocks kbar j ∣ 2 ^ m ∧
      2 ^ m / numBlocks kbar j = 2 ^ (numLevels m kbar - j) := by
  have hlt : baseBlockExp kbar < m := baseBlockExp_lt_of_two_mul_sqrt_lt hk hm
  have hle : baseBlockExp kbar ≤ m := le_of_lt hlt
  refine ⟨sqrt_le_numBlocks_zero kbar, numBlocks_zero_lt_two_mul_sqrt hk, hlt, ?_,
    numBlocks_numLevels hle, fun j hj ↦ numBlocks_dvd_and_div hle hj⟩
  unfold numLevels
  omega

/-- Exponent `⌈log₂ n⌉` for padding `n` vertices to a power of two. -/
def paddedExp (n : ℕ) : ℕ :=
  Nat.clog 2 n

/-- Padded vertex count `N = 2 ^ ⌈log₂ n⌉`. -/
def paddedSize (n : ℕ) : ℕ :=
  2 ^ paddedExp n

/-- Every `n` is at most its padded power-of-two size `paddedSize n`. -/
theorem le_paddedSize (n : ℕ) : n ≤ paddedSize n :=
  Nat.le_pow_clog one_lt_two n

/-- For `1 ≤ n`, the padded size satisfies `paddedSize n < 2 * n`. -/
theorem paddedSize_lt_two_mul {n : ℕ} (hn : 1 ≤ n) : paddedSize n < 2 * n := by
  unfold paddedSize paddedExp
  by_cases hn1 : n ≤ 1
  · have h0 : Nat.clog 2 n = 0 := by
      rw [← Nat.le_zero, Nat.clog_le_iff_le_pow one_lt_two, pow_zero]
      exact hn1
    rw [h0, pow_zero]
    omega
  · have hclog_ne : Nat.clog 2 n ≠ 0 := by
      intro h0
      have hle : n ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow one_lt_two).mp (by rw [h0])
      omega
    have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra! hle
      have hclog_le : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
      omega
    have hexp : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
    rw [hexp, pow_succ']
    omega

/-- When `n = 2 ^ m` is already a power of two, `paddedSize (2 ^ m) = 2 ^ m`. -/
@[simp]
theorem paddedSize_eq_self_of_pow_two (m : ℕ) : paddedSize (2 ^ m) = 2 ^ m := by
  unfold paddedSize paddedExp
  have h : Nat.clog 2 (2 ^ m) = m := Nat.clog_pow 2 m one_lt_two
  rw [h]

/-! ### Block Partitions and Binary Refinement -/

/-- Number of vertices in each level-`j` block: `2 ^ m / numBlocks kbar j`. -/
noncomputable def blockSize (m : ℕ) (kbar : ℝ) (j : ℕ) : ℕ :=
  2 ^ m / numBlocks kbar j

/-- Explicit formula `blockSize m kbar j = 2 ^ (numLevels m kbar - j)` for
`j ≤ numLevels m kbar`. -/
theorem blockSize_eq_pow {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) :
    blockSize m kbar j = 2 ^ (numLevels m kbar - j) :=
  (numBlocks_dvd_and_div hm hj).2

/-- Every block at level `j ≤ numLevels m kbar` is nonempty when `baseBlockExp kbar ≤ m`. -/
theorem blockSize_pos {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) :
    0 < blockSize m kbar j := by
  rw [blockSize_eq_pow hm hj]
  positivity

/-- Product of block count and block size equals `2 ^ m` for `j ≤ numLevels m kbar`. -/
theorem numBlocks_mul_blockSize {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) :
    numBlocks kbar j * blockSize m kbar j = 2 ^ m :=
  Nat.mul_div_cancel' (numBlocks_dvd_and_div hm hj).1

/-- Finset of vertices belonging to block `u` at level `j`. -/
noncomputable def blockFinset (m : ℕ) (kbar : ℝ) (j : ℕ) (u : Fin (numBlocks kbar j)) :
    Finset (Fin (2 ^ m)) :=
  Finset.univ.filter (fun x ↦ x.val / blockSize m kbar j = u.val)

/-- Membership in `blockFinset m kbar j u` characterized by integer division. -/
@[simp]
theorem mem_blockFinset_iff {m : ℕ} {kbar : ℝ} {j : ℕ}
    (u : Fin (numBlocks kbar j)) (x : Fin (2 ^ m)) :
    x ∈ blockFinset m kbar j u ↔ x.val / blockSize m kbar j = u.val := by
  simp [blockFinset]

/-- The unique level-`j` block containing vertex `x : Fin (2 ^ m)`. -/
noncomputable def blockOfVertex (m : ℕ) (kbar : ℝ) (j : ℕ)
    (hj : j ≤ numLevels m kbar) (hm : baseBlockExp kbar ≤ m) (x : Fin (2 ^ m)) :
    Fin (numBlocks kbar j) :=
  ⟨x.val / blockSize m kbar j, by
    have hs : 0 < blockSize m kbar j := blockSize_pos hm hj
    rw [Nat.div_lt_iff_lt_mul hs, numBlocks_mul_blockSize hm hj]
    exact x.isLt⟩

/-- Underlying index of `blockOfVertex`. -/
@[simp]
theorem val_blockOfVertex {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hj : j ≤ numLevels m kbar) (hm : baseBlockExp kbar ≤ m) (x : Fin (2 ^ m)) :
    (blockOfVertex m kbar j hj hm x).val = x.val / blockSize m kbar j :=
  rfl

/-- Vertex `x` lies in `blockFinset m kbar j u` iff `blockOfVertex` maps `x` to `u`. -/
theorem mem_blockFinset_iff_blockOfVertex_eq {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hj : j ≤ numLevels m kbar) (hm : baseBlockExp kbar ≤ m)
    (u : Fin (numBlocks kbar j)) (x : Fin (2 ^ m)) :
    x ∈ blockFinset m kbar j u ↔ blockOfVertex m kbar j hj hm x = u := by
  rw [mem_blockFinset_iff, Fin.ext_iff, val_blockOfVertex]

/-- Every level-`j` block has cardinality `blockSize m kbar j`. -/
theorem card_blockFinset {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hj : j ≤ numLevels m kbar) (hm : baseBlockExp kbar ≤ m) (u : Fin (numBlocks kbar j)) :
    #(blockFinset m kbar j u) = blockSize m kbar j := by
  set s := blockSize m kbar j
  have hs : 0 < s := blockSize_pos hm hj
  have hmul : numBlocks kbar j * s = 2 ^ m := numBlocks_mul_blockSize hm hj
  have hbound : (u.val + 1) * s ≤ 2 ^ m := by
    rw [← hmul]
    exact Nat.mul_le_mul_right s u.isLt
  have hmul_add : u.val * s + s = (u.val + 1) * s := by ring
  let f : Fin s → Fin (2 ^ m) := fun k ↦ ⟨u.val * s + k.val, by have hk := k.isLt; omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    ext
    have hval : u.val * s + a.val = u.val * s + b.val := congrArg Fin.val hab
    omega
  have himg : blockFinset m kbar j u = Finset.univ.image f := by
    ext x
    simp only [mem_blockFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hdiv
      have hx_ge : u.val * s ≤ x.val := by
        rw [← hdiv]
        exact Nat.div_mul_le_self x.val s
      have hx_lt : x.val < u.val * s + s := by
        have hlt := Nat.lt_div_mul_add hs (a := x.val)
        rw [hdiv] at hlt
        exact hlt
      refine ⟨⟨x.val - u.val * s, by omega⟩, Fin.ext ?_⟩
      dsimp [f]
      omega
    · rintro ⟨k, rfl⟩
      dsimp [f]
      rw [Nat.add_comm (u.val * s) k.val, Nat.add_mul_div_right _ _ hs,
        Nat.div_eq_of_lt k.isLt, Nat.zero_add]
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Distinct blocks at the same level are disjoint. -/
theorem disjoint_blockFinset {m : ℕ} {kbar : ℝ} {j : ℕ}
    {u v : Fin (numBlocks kbar j)} (huv : u ≠ v) :
    Disjoint (blockFinset m kbar j u) (blockFinset m kbar j v) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  rw [mem_blockFinset_iff] at hxu hxv
  exact huv (Fin.ext (hxu.symm.trans hxv))

/-- The level-`j` blocks partition the entire vertex set `Fin (2 ^ m)`. -/
theorem biUnion_blockFinset {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hj : j ≤ numLevels m kbar) (hm : baseBlockExp kbar ≤ m) :
    Finset.univ.biUnion (blockFinset m kbar j) = (Finset.univ : Finset (Fin (2 ^ m))) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_blockFinset_iff, iff_true]
  exact ⟨blockOfVertex m kbar j hj hm x, rfl⟩

/-- Left child `2 * u` of block `u` at level `j + 1`. -/
noncomputable def leftChild (kbar : ℝ) (j : ℕ) (u : Fin (numBlocks kbar j)) :
    Fin (numBlocks kbar (j + 1)) :=
  ⟨2 * u.val, by rw [numBlocks_succ]; omega⟩

/-- Right child `2 * u + 1` of block `u` at level `j + 1`. -/
noncomputable def rightChild (kbar : ℝ) (j : ℕ) (u : Fin (numBlocks kbar j)) :
    Fin (numBlocks kbar (j + 1)) :=
  ⟨2 * u.val + 1, by rw [numBlocks_succ]; omega⟩

/-- Underlying index of `leftChild`. -/
@[simp]
theorem val_leftChild (kbar : ℝ) (j : ℕ) (u : Fin (numBlocks kbar j)) :
    (leftChild kbar j u).val = 2 * u.val :=
  rfl

/-- Underlying index of `rightChild`. -/
@[simp]
theorem val_rightChild (kbar : ℝ) (j : ℕ) (u : Fin (numBlocks kbar j)) :
    (rightChild kbar j u).val = 2 * u.val + 1 :=
  rfl

/-- The left and right children of any block are distinct. -/
theorem leftChild_ne_rightChild (kbar : ℝ) (j : ℕ) (u : Fin (numBlocks kbar j)) :
    leftChild kbar j u ≠ rightChild kbar j u := by
  intro h
  have hv : (leftChild kbar j u).val = (rightChild kbar j u).val := congrArg Fin.val h
  simp only [val_leftChild, val_rightChild] at hv
  omega

/-- Each block at level `j < numLevels m kbar` is the union of its two children at
level `j + 1`. -/
theorem blockFinset_eq_union_children {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hj : j < numLevels m kbar) (hm : baseBlockExp kbar ≤ m) (u : Fin (numBlocks kbar j)) :
    blockFinset m kbar j u =
      blockFinset m kbar (j + 1) (leftChild kbar j u) ∪
      blockFinset m kbar (j + 1) (rightChild kbar j u) := by
  have hj1 : j + 1 ≤ numLevels m kbar := hj
  have hj0 : j ≤ numLevels m kbar := le_of_lt hj
  have hs0 : blockSize m kbar j = 2 * blockSize m kbar (j + 1) := by
    rw [blockSize_eq_pow hm hj0, blockSize_eq_pow hm hj1]
    have hexp : numLevels m kbar - j = (numLevels m kbar - (j + 1)) + 1 := by omega
    rw [hexp, pow_succ']
  ext x
  simp only [Finset.mem_union, mem_blockFinset_iff, val_leftChild, val_rightChild]
  rw [hs0, Nat.mul_comm 2 (blockSize m kbar (j + 1)), ← Nat.div_div_eq_div_mul]
  omega

/-- The left and right child blocks of any block are disjoint. -/
theorem disjoint_blockFinset_children (m : ℕ) (kbar : ℝ) (j : ℕ)
    (u : Fin (numBlocks kbar j)) :
    Disjoint
      (blockFinset m kbar (j + 1) (leftChild kbar j u))
      (blockFinset m kbar (j + 1) (rightChild kbar j u)) :=
  disjoint_blockFinset (leftChild_ne_rightChild kbar j u)

/-- At the final level `L = numLevels m kbar`, every block is a singleton `{u.cast ...}`. -/
theorem blockFinset_numLevels {m : ℕ} {kbar : ℝ} (hm : baseBlockExp kbar ≤ m)
    (u : Fin (numBlocks kbar (numLevels m kbar))) :
    blockFinset m kbar (numLevels m kbar) u =
      {u.cast (numBlocks_numLevels hm)} := by
  have hs : blockSize m kbar (numLevels m kbar) = 1 := by
    rw [blockSize_eq_pow hm le_rfl, Nat.sub_self, pow_zero]
  ext x
  simp only [mem_blockFinset_iff, hs, Nat.div_one, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]

/-! ### Level Graphs and Defective Pair Counts -/

/-- A level-`j` block `u` is defective if its vertex finset spans at least one edge of `G`. -/
def IsDefectiveBlock (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u : Fin (numBlocks kbar j)) : Prop :=
  ∃ x ∈ blockFinset m kbar j u, ∃ y ∈ blockFinset m kbar j u, G.Adj x y

/-- Characterization of `IsDefectiveBlock` in terms of `edgeQueryFinset`. -/
theorem isDefectiveBlock_iff_edgeQueryFinset (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u : Fin (numBlocks kbar j)) :
    IsDefectiveBlock m kbar j G u ↔ edgeQueryFinset G (blockFinset m kbar j u) = 1 :=
  (edgeQueryFinset_eq_one_iff G (blockFinset m kbar j u)).symm

/-- An unordered pair of distinct level-`j` blocks `{u, v}` is defective if `G` has an edge
contained in `blockFinset m kbar j u ∪ blockFinset m kbar j v`. -/
def IsDefectivePair (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u v : Fin (numBlocks kbar j)) : Prop :=
  u ≠ v ∧
    ∃ x ∈ blockFinset m kbar j u ∪ blockFinset m kbar j v,
    ∃ y ∈ blockFinset m kbar j u ∪ blockFinset m kbar j v, G.Adj x y

/-- Symmetry of `IsDefectivePair`. -/
theorem isDefectivePair_symm (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) :
    Std.Symm (IsDefectivePair m kbar j G) := by
  refine ⟨fun u v ⟨huv, x, hx, y, hy, hxy⟩ ↦ ?_⟩
  rw [Finset.union_comm] at hx hy
  exact ⟨huv.symm, x, hx, y, hy, hxy⟩

/-- Decomposition of a defective block pair into internal defectiveness or a crossing edge. -/
theorem isDefectivePair_iff (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u v : Fin (numBlocks kbar j)) :
    IsDefectivePair m kbar j G u v ↔
      u ≠ v ∧
        (IsDefectiveBlock m kbar j G u ∨
         IsDefectiveBlock m kbar j G v ∨
         ∃ x ∈ blockFinset m kbar j u, ∃ y ∈ blockFinset m kbar j v, G.Adj x y) := by
  constructor
  · rintro ⟨huv, x, hx, y, hy, hxy⟩
    refine ⟨huv, ?_⟩
    rcases Finset.mem_union.mp hx with hxu | hxv <;>
      rcases Finset.mem_union.mp hy with hyu | hyv
    · exact Or.inl ⟨x, hxu, y, hyu, hxy⟩
    · exact Or.inr (Or.inr ⟨x, hxu, y, hyv, hxy⟩)
    · exact Or.inr (Or.inr ⟨y, hyu, x, hxv, (G.adj_comm x y).mp hxy⟩)
    · exact Or.inr (Or.inl ⟨x, hxv, y, hyv, hxy⟩)
  · rintro ⟨huv, h⟩
    refine ⟨huv, ?_⟩
    rcases h with ⟨x, hxu, y, hyu, hxy⟩ | ⟨x, hxv, y, hyv, hxy⟩ | ⟨x, hxu, y, hyv, hxy⟩
    · exact ⟨x, Finset.mem_union_left _ hxu, y, Finset.mem_union_left _ hyu, hxy⟩
    · exact ⟨x, Finset.mem_union_right _ hxv, y, Finset.mem_union_right _ hyv, hxy⟩
    · exact ⟨x, Finset.mem_union_left _ hxu, y, Finset.mem_union_right _ hyv, hxy⟩

/-- Defectiveness predicate on unordered pairs `Sym2 (Fin (numBlocks kbar j))`. -/
def IsDefectiveSym2 (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) : Sym2 (Fin (numBlocks kbar j)) → Prop :=
  Sym2.lift ⟨IsDefectivePair m kbar j G,
    fun u v ↦ propext ⟨fun h ↦ (isDefectivePair_symm m kbar j G).symm u v h,
      fun h ↦ (isDefectivePair_symm m kbar j G).symm v u h⟩⟩

/-- Evaluation of `IsDefectiveSym2` on an explicit pair `s(u, v)`. -/
@[simp]
theorem isDefectiveSym2_mk (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u v : Fin (numBlocks kbar j)) :
    IsDefectiveSym2 m kbar j G s(u, v) ↔ IsDefectivePair m kbar j G u v :=
  Iff.rfl

/-- The level graph on `Fin (numBlocks kbar j)` whose edges are the defective block pairs. -/
def levelGraph (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) : SimpleGraph (Fin (numBlocks kbar j)) where
  Adj := IsDefectivePair m kbar j G
  symm := isDefectivePair_symm m kbar j G
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `levelGraph` is `IsDefectivePair`. -/
@[simp]
theorem levelGraph_adj (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u v : Fin (numBlocks kbar j)) :
    (levelGraph m kbar j G).Adj u v ↔ IsDefectivePair m kbar j G u v :=
  Iff.rfl

/-- Number of edges of `G` whose endpoints lie in the same level-`j` block (`H_{g_j}`). -/
noncomputable def internalEdgeCount (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) : ℕ := by
  classical
  exact #(G.edgeFinset.filter fun e ↦
    ∃ u : Fin (numBlocks kbar j), ∀ x ∈ e, x ∈ blockFinset m kbar j u)

/-- `internalEdgeCount` agrees with filtering `G.edgeFinset` under any `DecidableRel G.Adj`. -/
theorem internalEdgeCount_eq_card_filter (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) [DecidableRel G.Adj] :
    internalEdgeCount m kbar j G =
      #(G.edgeFinset.filter fun e ↦
        ∃ u : Fin (numBlocks kbar j), ∀ x ∈ e, x ∈ blockFinset m kbar j u) := by
  unfold internalEdgeCount
  congr 1
  ext e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]

/-- Number of defective block pairs at level `j` (`D_{g_j}`). -/
noncomputable def defectivePairCount (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) : ℕ := by
  classical
  exact #(levelGraph m kbar j G).edgeFinset

/-- Number of edges of `G` with exactly one endpoint in block `u` at level `j`. -/
noncomputable def crossingEdgeCount (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u : Fin (numBlocks kbar j)) : ℕ := by
  classical
  exact #(G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun x y ↦ Xor (x ∈ blockFinset m kbar j u) (y ∈ blockFinset m kbar j u),
      fun _ _ ↦ propext (by dsimp only; rw [xor_comm])⟩ e)

/-- Maximum number of edges crossing the boundary of any single level-`j` block (`Δ_{g_j}^×`). -/
noncomputable def maxCrossingDegree (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) : ℕ :=
  Finset.univ.sup (crossingEdgeCount m kbar j G)

/-- Every block's crossing edge count is bounded above by `maxCrossingDegree`. -/
theorem crossingEdgeCount_le_maxCrossingDegree (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u : Fin (numBlocks kbar j)) :
    crossingEdgeCount m kbar j G u ≤ maxCrossingDegree m kbar j G :=
  Finset.le_sup (Finset.mem_univ u)

/-- `maxCrossingDegree` is bounded above by the total number of edges of `G`. -/
theorem maxCrossingDegree_le_card_edgeFinset (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) [DecidableRel G.Adj] :
    maxCrossingDegree m kbar j G ≤ #G.edgeFinset := by
  have hcard :
      @Finset.card (Sym2 (Fin (2 ^ m)))
        (@SimpleGraph.edgeFinset (Fin (2 ^ m)) G
          (@SimpleGraph.fintypeEdgeSet (Fin (2 ^ m)) G Sym2.instFintype
            (Classical.decRel G.Adj))) =
      #G.edgeFinset := by
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
  rw [← hcard]
  refine Finset.sup_le fun u _ ↦ ?_
  classical
  unfold crossingEdgeCount
  exact Finset.card_filter_le _ _

/-- Internal edge counts are antitone across refinement levels: `H_{g_{j + 1}} ≤ H_{g_j}`. -/
theorem internalEdgeCount_antitone {m : ℕ} {kbar : ℝ} {j : ℕ}
    (G : SimpleGraph (Fin (2 ^ m))) (hj : j < numLevels m kbar) (hm : baseBlockExp kbar ≤ m) :
    internalEdgeCount m kbar (j + 1) G ≤ internalEdgeCount m kbar j G := by
  classical
  unfold internalEdgeCount
  refine Finset.card_le_card fun e he ↦ ?_
  rw [Finset.mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  rcases he.2 with ⟨v, hv⟩
  have hv_lt : v.val < 2 * numBlocks kbar j := by
    rw [← numBlocks_succ]
    exact v.isLt
  have hu_lt : v.val / 2 < numBlocks kbar j := by omega
  let u : Fin (numBlocks kbar j) := ⟨v.val / 2, hu_lt⟩
  refine ⟨u, fun x hx ↦ ?_⟩
  have hmem : x ∈ blockFinset m kbar (j + 1) v := hv x hx
  rw [blockFinset_eq_union_children hj hm u, Finset.mem_union]
  have hv_cases : v = leftChild kbar j u ∨ v = rightChild kbar j u := by
    have hdiv := Nat.div_add_mod v.val 2
    have hlt2 : v.val % 2 < 2 := Nat.mod_lt v.val two_pos
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt2 with h0 | h1
    · left
      have h0' : v.val % 2 = 0 := Nat.lt_one_iff.mp h0
      apply Fin.ext
      rw [val_leftChild]
      change v.val = 2 * (v.val / 2)
      rw [h0', add_zero] at hdiv
      exact hdiv.symm
    · right
      apply Fin.ext
      rw [val_rightChild]
      change v.val = 2 * (v.val / 2) + 1
      rw [h1] at hdiv
      exact hdiv.symm
  rcases hv_cases with hv_eq | hv_eq <;> rw [hv_eq] at hmem
  · exact Or.inl hmem
  · exact Or.inr hmem

/-- Every level `j ≤ numLevels m kbar` has at most `H_{g_0}` internal edges. -/
theorem internalEdgeCount_le_base {m : ℕ} {kbar : ℝ} {j : ℕ}
    (G : SimpleGraph (Fin (2 ^ m))) (hj : j ≤ numLevels m kbar) (hm : baseBlockExp kbar ≤ m) :
    internalEdgeCount m kbar j G ≤ internalEdgeCount m kbar 0 G := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact le_trans (internalEdgeCount_antitone G hj hm) (ih (Nat.le_of_succ_le hj))

/-- At the final singleton level `L = numLevels m kbar`, there are no internal edges
(`H_{g_L} = 0`). -/
theorem internalEdgeCount_numLevels {m : ℕ} {kbar : ℝ}
    (G : SimpleGraph (Fin (2 ^ m))) (hm : baseBlockExp kbar ≤ m) :
    internalEdgeCount m kbar (numLevels m kbar) G = 0 := by
  classical
  unfold internalEdgeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rintro ⟨u, hu⟩
    have hx : x ∈ blockFinset m kbar (numLevels m kbar) u := hu x (by simp)
    have hy : y ∈ blockFinset m kbar (numLevels m kbar) u := hu y (by simp)
    rw [blockFinset_numLevels hm u, Finset.mem_singleton] at hx hy
    exact G.ne_of_adj he (hx.trans hy.symm)

/-- Deterministic bound `D_{g_j} ≤ |E| + g_j * H_{g_j}` relating defective block pairs to total
edges and internal edges at level `j`. -/
theorem defectivePairCount_le {m : ℕ} {kbar : ℝ} {j : ℕ}
    (G : SimpleGraph (Fin (2 ^ m))) [DecidableRel G.Adj]
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) :
    defectivePairCount m kbar j G ≤
      #G.edgeFinset + numBlocks kbar j * internalEdgeCount m kbar j G := by
  classical
  let L := levelGraph m kbar j G
  let defBlocks : Finset (Fin (numBlocks kbar j)) :=
    Finset.univ.filter (fun u ↦ IsDefectiveBlock m kbar j G u)
  let mapBlock : Sym2 (Fin (2 ^ m)) → Sym2 (Fin (numBlocks kbar j)) :=
    Sym2.map (blockOfVertex m kbar j hj hm)
  let S₁ : Finset (Sym2 (Fin (numBlocks kbar j))) := G.edgeFinset.image mapBlock
  let S₂ : Finset (Sym2 (Fin (numBlocks kbar j))) :=
    defBlocks.biUnion (fun u ↦ Finset.univ.image (fun v : Fin (numBlocks kbar j) ↦ s(u, v)))
  have hsub : L.edgeFinset ⊆ S₁ ∪ S₂ := by
    intro p hp
    induction p using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, levelGraph_adj,
        isDefectivePair_iff] at hp
      rcases hp with ⟨_, hu | hv | ⟨x, hxu, y, hyv, hxy⟩⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, Sym2.eq_swap⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(x, y), ?_, ?_⟩)
        · exact SimpleGraph.mem_edgeFinset.mpr hxy
        · rw [mem_blockFinset_iff_blockOfVertex_eq hj hm u x] at hxu
          rw [mem_blockFinset_iff_blockOfVertex_eq hj hm v y] at hyv
          simp [mapBlock, hxu, hyv]
  have hS₁ : #S₁ ≤ #G.edgeFinset := Finset.card_image_le
  have hS₂ : #S₂ ≤ numBlocks kbar j * #defBlocks := by
    calc #S₂
        ≤ ∑ u ∈ defBlocks,
            #(Finset.univ.image (fun v : Fin (numBlocks kbar j) ↦ s(u, v))) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ defBlocks, #(Finset.univ : Finset (Fin (numBlocks kbar j))) :=
          Finset.sum_le_sum fun u _ ↦ Finset.card_image_le
      _ = #defBlocks * numBlocks kbar j := by simp
      _ = numBlocks kbar j * #defBlocks := Nat.mul_comm _ _
  let blockEdges : Fin (numBlocks kbar j) → Finset (Sym2 (Fin (2 ^ m))) := fun u ↦
    G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ blockFinset m kbar j u)
  have hdisj : Set.PairwiseDisjoint (defBlocks : Set (Fin (numBlocks kbar j))) blockEdges := by
    intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e heu hev
    rw [Finset.mem_filter] at heu hev
    induction e using Sym2.ind with
    | _ x y =>
      have hxu : x ∈ blockFinset m kbar j u := heu.2 x (by simp)
      have hxv : x ∈ blockFinset m kbar j v := hev.2 x (by simp)
      exact Finset.disjoint_left.mp (disjoint_blockFinset huv) hxu hxv
  have hdef_le : #defBlocks ≤ internalEdgeCount m kbar j G := by
    calc #defBlocks
        = ∑ _u ∈ defBlocks, 1 := by simp
      _ ≤ ∑ u ∈ defBlocks, #(blockEdges u) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [Finset.mem_filter] at hu
          rcases hu.2 with ⟨x, hxu, y, hyu, hxy⟩
          refine Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr ⟨?_, fun z hz ↦ ?_⟩⟩
          · exact SimpleGraph.mem_edgeFinset.mpr hxy
          · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      _ = #(defBlocks.biUnion blockEdges) := (Finset.card_biUnion hdisj).symm
      _ ≤ internalEdgeCount m kbar j G := by
          rw [internalEdgeCount_eq_card_filter]
          refine Finset.card_le_card fun e he ↦ ?_
          rcases Finset.mem_biUnion.mp he with ⟨u, _, heu⟩
          rw [Finset.mem_filter] at heu ⊢
          exact ⟨heu.1, ⟨u, heu.2⟩⟩
  have hmain : #L.edgeFinset ≤ #G.edgeFinset + numBlocks kbar j * internalEdgeCount m kbar j G :=
    calc #L.edgeFinset
        ≤ #(S₁ ∪ S₂) := Finset.card_le_card hsub
      _ ≤ #S₁ + #S₂ := Finset.card_union_le _ _
      _ ≤ #G.edgeFinset + numBlocks kbar j * #defBlocks := Nat.add_le_add hS₁ hS₂
      _ ≤ #G.edgeFinset + numBlocks kbar j * internalEdgeCount m kbar j G :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hdef_le) _
  have hdefPair : defectivePairCount m kbar j G = #L.edgeFinset := rfl
  rw [hdefPair]
  exact hmain

/-- At the final singleton level `L = numLevels m kbar`, `levelGraph` is isomorphic to `G`. -/
noncomputable def levelGraph_numLevels_iso {m : ℕ} {kbar : ℝ}
    (G : SimpleGraph (Fin (2 ^ m))) (hm : baseBlockExp kbar ≤ m) :
    levelGraph m kbar (numLevels m kbar) G ≃g G where
  toEquiv :=
    { toFun := Fin.cast (numBlocks_numLevels hm)
      invFun := Fin.cast (numBlocks_numLevels hm).symm
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro u v
    change G.Adj (u.cast (numBlocks_numLevels hm)) (v.cast (numBlocks_numLevels hm)) ↔
      IsDefectivePair m kbar (numLevels m kbar) G u v
    simp only [IsDefectivePair, blockFinset_numLevels hm,
      Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro hxy
      refine ⟨fun h ↦ G.ne_of_adj hxy (by subst h; rfl), ?_⟩
      exact ⟨u.cast (numBlocks_numLevels hm), Or.inl rfl,
        v.cast (numBlocks_numLevels hm), Or.inr rfl, hxy⟩
    · rintro ⟨_, x, rfl | rfl, y, rfl | rfl, hxy⟩
      · exact absurd rfl (G.ne_of_adj hxy)
      · exact hxy
      · exact (G.adj_comm _ _).mp hxy
      · exact absurd rfl (G.ne_of_adj hxy)

/-- At the final singleton level `L = numLevels m kbar`, `D_{g_L} = |E|`. -/
theorem defectivePairCount_numLevels {m : ℕ} {kbar : ℝ}
    (G : SimpleGraph (Fin (2 ^ m))) [DecidableRel G.Adj] (hm : baseBlockExp kbar ≤ m) :
    defectivePairCount m kbar (numLevels m kbar) G = #G.edgeFinset := by
  let G_cl : Finset (Sym2 (Fin (2 ^ m))) :=
    @SimpleGraph.edgeFinset (Fin (2 ^ m)) G
      (@SimpleGraph.fintypeEdgeSet (Fin (2 ^ m)) G Sym2.instFintype (Classical.decRel G.Adj))
  have hcard_eq : #G_cl = #G.edgeFinset := by
    congr 1
    ext e
    simp only [G_cl, SimpleGraph.mem_edgeFinset]
  have hmem_cl : ∀ {e : Sym2 (Fin (2 ^ m))}, e ∈ G_cl ↔ e ∈ G.edgeSet :=
    fun {e} ↦ @SimpleGraph.mem_edgeFinset (Fin (2 ^ m)) G e
      (@SimpleGraph.fintypeEdgeSet (Fin (2 ^ m)) G Sym2.instFintype (Classical.decRel G.Adj))
  have hcard_cl : defectivePairCount m kbar (numLevels m kbar) G = #G_cl := by
    classical
    unfold defectivePairCount
    have hiso := levelGraph_numLevels_iso G hm
    refine Finset.card_bij (fun e _ ↦ Sym2.map hiso e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rw [Sym2.map_mk, hmem_cl, SimpleGraph.mem_edgeSet]
        exact (hiso.map_rel_iff).mpr he
    · intro e₁ _ e₂ _ h
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hiso.injective h1, hiso.injective h2]
          · rw [hiso.injective h1, hiso.injective h2, Sym2.eq_swap]
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [hmem_cl, SimpleGraph.mem_edgeSet] at he
        refine ⟨s(hiso.symm x, hiso.symm y), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ← hiso.map_rel_iff]
          simpa using he
        · simp
  exact hcard_cl.trans hcard_eq

/-! ### Typical Graphs and Cumulative Defective-Pair Bound -/

/-- A graph `G` on `2 ^ m` vertices is `ε`-typical with respect to edge probability `q` (and
expected edge count `kbar = q * C(2 ^ m, 2)`) if it satisfies the four structural bounds:
(i) total edge count within `(1 ± ε) * kbar`;
(ii) base-level internal edge count at most `3 * √kbar`;
(iii) maximum crossing degree across all levels `0 ≤ j ≤ L` at most `24 * √kbar`;
(iv) weighted sum of internal edge counts over `0 ≤ j < L` at most `3 * kbar * m`. -/
def IsTypicalGraph (m : ℕ) (q ε : ℝ) (G : SimpleGraph (Fin (2 ^ m))) : Prop :=
  let kbar : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
  let edgeCount : ℝ := by classical exact (#G.edgeFinset : ℝ)
  ((1 - ε) * kbar ≤ edgeCount ∧ edgeCount ≤ (1 + ε) * kbar) ∧
  (internalEdgeCount m kbar 0 G : ℝ) ≤ 3 * √kbar ∧
  (∀ j ≤ numLevels m kbar, (maxCrossingDegree m kbar j G : ℝ) ≤ 24 * √kbar) ∧
  (∑ j ∈ Finset.range (numLevels m kbar),
    (numBlocks kbar j : ℝ) * (internalEdgeCount m kbar j G : ℝ)) ≤ 3 * kbar * (m : ℝ)

/-- Decidable-relation characterization of `IsTypicalGraph`. -/
theorem isTypicalGraph_iff (m : ℕ) (q ε : ℝ)
    (G : SimpleGraph (Fin (2 ^ m))) [DecidableRel G.Adj] :
    IsTypicalGraph m q ε G ↔
      let kbar : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
      ((1 - ε) * kbar ≤ (#G.edgeFinset : ℝ) ∧ (#G.edgeFinset : ℝ) ≤ (1 + ε) * kbar) ∧
      (internalEdgeCount m kbar 0 G : ℝ) ≤ 3 * √kbar ∧
      (∀ j ≤ numLevels m kbar, (maxCrossingDegree m kbar j G : ℝ) ≤ 24 * √kbar) ∧
      (∑ j ∈ Finset.range (numLevels m kbar),
        (numBlocks kbar j : ℝ) * (internalEdgeCount m kbar j G : ℝ)) ≤ 3 * kbar * (m : ℝ) := by
  have hcard :
      (@Finset.card (Sym2 (Fin (2 ^ m)))
        (@SimpleGraph.edgeFinset (Fin (2 ^ m)) G
          (@SimpleGraph.fintypeEdgeSet (Fin (2 ^ m)) G Sym2.instFintype
            (Classical.decRel G.Adj))) : ℝ) = (#G.edgeFinset : ℝ) := by
    congr 2
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
  unfold IsTypicalGraph
  dsimp only
  rw [hcard]

/-- Cumulative defective-pair bound across all non-final levels for any `ε`-typical graph with
`ε ≤ 1` and `baseBlockExp kbar ≤ m`: `∑_{j=0}^{L-1} D_{g_j} ≤ 5 * kbar * m`. -/
theorem sum_defectivePairCount_le_of_isTypicalGraph {m : ℕ} {q ε : ℝ}
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hm : baseBlockExp (q * ((2 ^ m : ℕ).choose 2 : ℝ)) ≤ m) :
    (∑ j ∈ Finset.range (numLevels m (q * ((2 ^ m : ℕ).choose 2 : ℝ))),
      (defectivePairCount m (q * ((2 ^ m : ℕ).choose 2 : ℝ)) j G : ℝ)) ≤
      5 * (q * ((2 ^ m : ℕ).choose 2 : ℝ)) * (m : ℝ) := by
  classical
  set kbar : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
  set L : ℕ := numLevels m kbar
  rcases hG with ⟨⟨_, hedge_ub⟩, _, _, hweighted⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hk0 : kbar = 0 := by simp [kbar]
    have hL0 : L = 0 := by simp [L, numLevels]
    simp [hL0, hk0]
  · have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hsum_nonneg :
        0 ≤ ∑ j ∈ Finset.range L,
          (numBlocks kbar j : ℝ) * (internalEdgeCount m kbar j G : ℝ) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      positivity
    have hk_nonneg : 0 ≤ kbar := by
      have h3km : 0 ≤ 3 * kbar * (m : ℝ) := le_trans hsum_nonneg hweighted
      nlinarith
    have hedge_le_two : (#G.edgeFinset : ℝ) ≤ 2 * kbar := by
      have h1 : (1 + ε) * kbar ≤ 2 * kbar := by nlinarith
      exact le_trans hedge_ub h1
    have hL_le : (L : ℝ) ≤ (m : ℝ) := by
      have hL_nat : L ≤ m := Nat.sub_le m (baseBlockExp kbar)
      exact_mod_cast hL_nat
    have hstep :
        ∀ j ∈ Finset.range L,
          (defectivePairCount m kbar j G : ℝ) ≤
            (#G.edgeFinset : ℝ) +
              (numBlocks kbar j : ℝ) * (internalEdgeCount m kbar j G : ℝ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hnat := defectivePairCount_le G hm (le_of_lt hj)
      exact_mod_cast hnat
    calc
      (∑ j ∈ Finset.range L, (defectivePairCount m kbar j G : ℝ))
          ≤ ∑ j ∈ Finset.range L,
              ((#G.edgeFinset : ℝ) +
                (numBlocks kbar j : ℝ) * (internalEdgeCount m kbar j G : ℝ)) :=
            Finset.sum_le_sum hstep
      _ = (L : ℝ) * (#G.edgeFinset : ℝ) +
            ∑ j ∈ Finset.range L,
              (numBlocks kbar j : ℝ) * (internalEdgeCount m kbar j G : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (2 * kbar) + 3 * kbar * (m : ℝ) := by
          refine add_le_add ?_ hweighted
          exact mul_le_mul hL_le hedge_le_two (Nat.cast_nonneg _) (le_of_lt hm_real_pos)
      _ = 5 * kbar * (m : ℝ) := by ring

/-! ### Concrete Non-Vacuity Check on `m = 3` (`n = 8`) -/

/-- Adjacency predicate for the 4-edge sparse witness graph on `2 ^ 3 = 8` vertices. -/
def exampleAdj (x y : Fin (2 ^ 3)) : Bool :=
  (x.val == 0 && y.val == 1) || (x.val == 1 && y.val == 0) ||
  (x.val == 0 && y.val == 4) || (x.val == 4 && y.val == 0) ||
  (x.val == 2 && y.val == 6) || (x.val == 6 && y.val == 2) ||
  (x.val == 5 && y.val == 7) || (x.val == 7 && y.val == 5)

/-- Explicit 4-edge sparse graph on `Fin (2 ^ 3)` (`n = 8`) witnessing non-vacuity of
`IsTypicalGraph` and `defectivePairCount_le` with non-zero internal edges
(`H_{g_0} = 2`, `H_{g_1} = 1`). -/
def exampleGraph : SimpleGraph (Fin (2 ^ 3)) where
  Adj x y := exampleAdj x y = true
  symm := ⟨fun a b ↦ by revert a b; decide⟩
  loopless := ⟨fun a ↦ by revert a; decide⟩

/-- Decidable adjacency instance for `exampleGraph`. -/
instance instDecidableRelExampleGraphAdj : DecidableRel exampleGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (exampleAdj x y = true))

private lemma exampleGraph_edgeFinset :
    exampleGraph.edgeFinset = {s(0, 1), s(0, 4), s(2, 6), s(5, 7)} := by
  have h : ∀ a b : Fin (2 ^ 3),
      exampleGraph.Adj a b ↔
        (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∨
        (a = 0 ∧ b = 4 ∨ a = 4 ∧ b = 0) ∨
        (a = 2 ∧ b = 6 ∨ a = 6 ∧ b = 2) ∨
        (a = 5 ∧ b = 7 ∨ a = 7 ∧ b = 5) := by
    decide
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    simpa [or_assoc] using h x y

private def internalEdgeCountAux (m g s : ℕ) (edges : Finset (Sym2 (Fin (2 ^ m)))) : ℕ :=
  #(edges.filter fun e ↦
    (List.range g).any fun u ↦
      Sym2.lift ⟨fun x y ↦ decide (x.val / s = u ∧ y.val / s = u),
        fun x y ↦ by simp [and_comm]⟩ e)

private lemma internalEdgeCount_eq_aux (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) [DecidableRel G.Adj] :
    internalEdgeCount m kbar j G =
      internalEdgeCountAux m (numBlocks kbar j) (blockSize m kbar j) G.edgeFinset := by
  rw [internalEdgeCount_eq_card_filter]
  unfold internalEdgeCountAux
  congr 1
  ext e
  simp only [Finset.mem_filter, List.any_eq_true, List.mem_range, mem_blockFinset_iff]
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk, decide_eq_true_eq]
    constructor
    · rintro ⟨he, u, hu⟩
      refine ⟨he, u.val, u.isLt, hu x (by simp), hu y (by simp)⟩
    · rintro ⟨he, u, hu, hx, hy⟩
      refine ⟨he, ⟨u, hu⟩, fun z hz ↦ ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption

private lemma example_kbar : (1 / 7 : ℝ) * ((2 ^ 3 : ℕ).choose 2 : ℝ) = 4 := by
  have hc : (2 ^ 3 : ℕ).choose 2 = 28 := by decide
  rw [hc]
  norm_num

private lemma example_sqrt : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma example_baseBlockExp : baseBlockExp 4 = 1 := by
  have hceil : ⌈(2 : ℝ)⌉₊ = 2 := by norm_num
  unfold baseBlockExp
  rw [example_sqrt, hceil]
  decide

private lemma example_numLevels : numLevels 3 4 = 2 := by
  unfold numLevels
  rw [example_baseBlockExp]

private lemma example_numBlocks (j : ℕ) : numBlocks 4 j = 2 ^ (1 + j) := by
  unfold numBlocks
  rw [example_baseBlockExp]

private lemma example_blockSize (j : ℕ) : blockSize 3 4 j = 8 / 2 ^ (1 + j) := by
  unfold blockSize
  rw [example_numBlocks]
  norm_num

/-- Non-vacuity witness: `exampleGraph` on `2 ^ 3 = 8` vertices is `(1 / 2)`-typical with
edge probability `q = 1 / 7` (`kbar = 4`). -/
theorem exampleGraph_isTypicalGraph :
    IsTypicalGraph 3 (1 / 7) (1 / 2) exampleGraph := by
  rw [isTypicalGraph_iff]
  dsimp only
  rw [example_kbar]
  have hcard : #exampleGraph.edgeFinset = 4 := by
    rw [exampleGraph_edgeFinset]
    decide
  have hH0 : internalEdgeCount 3 4 0 exampleGraph = 2 := by
    rw [internalEdgeCount_eq_aux, exampleGraph_edgeFinset, example_numBlocks, example_blockSize]
    decide
  have hH1 : internalEdgeCount 3 4 1 exampleGraph = 1 := by
    rw [internalEdgeCount_eq_aux, exampleGraph_edgeFinset, example_numBlocks, example_blockSize]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcard]
    norm_num
  · rw [hH0, example_sqrt]
    norm_num
  · intro j _
    have hle : maxCrossingDegree 3 4 j exampleGraph ≤ #exampleGraph.edgeFinset :=
      maxCrossingDegree_le_card_edgeFinset 3 4 j exampleGraph
    rw [hcard] at hle
    have hle_real : (maxCrossingDegree 3 4 j exampleGraph : ℝ) ≤ 4 := by exact_mod_cast hle
    rw [example_sqrt]
    linarith
  · rw [example_numLevels, Finset.sum_range_succ, Finset.sum_range_one,
      example_numBlocks 0, example_numBlocks 1, hH0, hH1]
    norm_num

/-- Non-vacuity witness for `defectivePairCount_le` on `exampleGraph` at all hierarchy levels
`j ≤ 2` (`kbar = 4`). -/
theorem exampleGraph_defectivePairCount_le (j : ℕ) (hj : j ≤ numLevels 3 4) :
    defectivePairCount 3 4 j exampleGraph ≤
      #exampleGraph.edgeFinset + numBlocks 4 j * internalEdgeCount 3 4 j exampleGraph :=
  defectivePairCount_le exampleGraph (by rw [example_baseBlockExp]; omega) hj

/-- Non-vacuity witness for `sum_defectivePairCount_le_of_isTypicalGraph` on `exampleGraph`. -/
theorem exampleGraph_sum_defectivePairCount_le :
    (∑ j ∈ Finset.range (numLevels 3 ((1 / 7 : ℝ) * ((2 ^ 3 : ℕ).choose 2 : ℝ))),
      (defectivePairCount 3 ((1 / 7 : ℝ) * ((2 ^ 3 : ℕ).choose 2 : ℝ)) j exampleGraph : ℝ)) ≤
      5 * ((1 / 7 : ℝ) * ((2 ^ 3 : ℕ).choose 2 : ℝ)) * (3 : ℝ) :=
  sum_defectivePairCount_le_of_isTypicalGraph exampleGraph_isTypicalGraph
    (by norm_num) (by rw [example_kbar, example_baseBlockExp]; omega)

/-- Non-vacuity witness for `hierarchy_range` at `m = 3` and `kbar = 4`. -/
theorem exampleGraph_hierarchy_range :
    √4 ≤ (numBlocks 4 0 : ℝ) ∧
    (numBlocks 4 0 : ℝ) < 2 * √4 ∧
    baseBlockExp 4 < 3 ∧
    1 ≤ numLevels 3 4 ∧
    numBlocks 4 (numLevels 3 4) = 2 ^ 3 ∧
    ∀ j ≤ numLevels 3 4,
      numBlocks 4 j ∣ 2 ^ 3 ∧
      2 ^ 3 / numBlocks 4 j = 2 ^ (numLevels 3 4 - j) :=
  hierarchy_range (by norm_num) (by rw [example_sqrt]; norm_num)

end Papers.arxiv_2609_33704

end

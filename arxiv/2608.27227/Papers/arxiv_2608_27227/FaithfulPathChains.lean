module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Fei, Jiangying Luo, "Rank-Three
   Projections and Minimal Multiplicity Bipartitions of Path Complements", arXiv:2608.27227
   (v1), https://arxiv.org/abs/2608.27227v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MinimumRank
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Faithful Path Chains in Three Dimensions

This module formalizes Section 3 ("Faithful path chains in three dimensions") of Jintao Fei and
Jiangying Luo, *"Rank-Three Projections and Minimal Multiplicity Bipartitions of Path
Complements"* (`arXiv:2608.27227v1`).

## Main declarations

- **Faithful path chains, nonparallelism, and integrality in `ℝ³`**:
  - `IsFaithfulPathChain`, `isFaithfulPathChain_def`, `isFaithfulPathChain_iff`,
    `isFaithfulPathChain_iff_natAbs`, `isFaithfulPathChain_iff_add_one`: nonzero vectors
    `d : Fin k → Fin 3 → ℝ` whose pairwise dot products vanish on off-diagonal pairs `(i, j)`
    if and only if `i` and `j` are adjacent in `SimpleGraph.pathGraph k` (`|i - j| = 1`).
  - `gram_toLp_apply`, `IsFaithfulPathChain.gram_mem_symmPattern`: using Mathlib's canonical
    `Matrix.gram ℝ`, the Gram matrix `[d_iᵀ d_j]` of a faithful path chain belongs to
    `((SimpleGraph.pathGraph k)ᶜ).symmPattern ℝ`.
  - `IsPairwiseNonparallel`, `isPairwiseNonparallel_def`, `isPairwiseNonparallel_iff`,
    `isPairwiseNonparallel_iff_linearIndependent`: pairwise non-vanishing cross products
    `crossProduct (d i) (d j) ≠ 0` (equivalently, pairwise linear independence) for `i ≠ j`.
  - `IsIntegralChain`, `isIntegralChain_def`, `isIntegralChain_iff`: vector chains with integer
    coordinates.
- **Finite-avoidance extension and inductive path-chain extension**:
  - `lastIdx`, `prevIdx`, `prev2Idx`, `extBase`, `extDir`, `extVec`: the one-parameter affine
    extension family `v(t) = d_{k-1} + t (d_{k-1} × d_k)` for `k ≥ 3`.
  - `extVec_newlast_spec`: equation `(3.2)` (`v(t)ᵀ d_k = 0` and
    `v(t)ᵀ d_{k-1} = ‖d_{k-1}‖² ≠ 0`).
  - `prev2_dot_extDir_ne_zero`: equation `(3.3)` (`d_{k-2}ᵀ (d_{k-1} × d_k) ≠ 0`).
  - `extVec_dot_eq_zero_unique`, `extVec_cross_eq_zero_unique`: for each `j < k - 1`, at most one
    `t : ℝ` gives `d_j ⬝ᵥ v(t) = 0`, and for each `j < k`, at most one `t : ℝ` gives
    `v(t) × d_j = 0`.
  - `exists_int_extension_param`, `exists_faithfulPathChain_extension`,
    `exists_integral_faithfulPathChain_extension`: **Lemma 3.1**,
    one-step finite-avoidance extension of a pairwise nonparallel faithful path chain of length
    `k ≥ 3`, preserving integer coordinates.
  - `exists_faithfulPathChain_extension_le`, `exists_integral_faithfulPathChain_extension_le`:
    **Corollary 3.2**, inductive extension from any length `k` (including
    `k = 0, 1, 2` as well as `k ≥ 3`) to any `N ≥ k`, preserving integrality and initial vectors.

## Source correspondence

- Section 3, equation `(3.1)`: `IsFaithfulPathChain`,
  `isFaithfulPathChain_iff_natAbs`, `IsFaithfulPathChain.gram_mem_symmPattern`.
- Section 3, Lemma 3.1, equations `(3.2)` and
  `(3.3)`: `extVec_newlast_spec`, `prev2_dot_extDir_ne_zero`,
  `exists_int_extension_param`, `exists_faithfulPathChain_extension`,
  `exists_integral_faithfulPathChain_extension`.
- Section 3, Corollary 3.2: `exists_faithfulPathChain_extension_le`,
  `exists_integral_faithfulPathChain_extension_le`.

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_27227

/-! ### 1. Three-Dimensional Vector Calculus Helpers -/

private lemma vec3_dot_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [vec3_dotProduct]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma vec3_dot_self_eq_zero_iff {v : Fin 3 → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [vec3_dotProduct] at h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma vec3_dot_self_pos_iff {v : Fin 3 → ℝ} : 0 < v ⬝ᵥ v ↔ v ≠ 0 := by
  refine ⟨fun h hv ↦ ?_, fun hv ↦ ?_⟩
  · subst hv
    simp at h
  · exact lt_of_le_of_ne (vec3_dot_self_nonneg v) (Ne.symm (vec3_dot_self_eq_zero_iff.not.mpr hv))

private lemma vec3_dot_self_ne_zero_iff {v : Fin 3 → ℝ} : v ⬝ᵥ v ≠ 0 ↔ v ≠ 0 :=
  vec3_dot_self_eq_zero_iff.not

/-! ### 2. Faithful Path Chains, Pairwise Nonparallelism, and Integrality -/

/-- A family of vectors `d : Fin k → Fin 3 → ℝ` is a **faithful path chain** if every vector is
nonzero and, for distinct indices `i ≠ j`, the inner product `d i ⬝ᵥ d j` vanishes if and only if
`i` and `j` are adjacent in the path graph `SimpleGraph.pathGraph k`. -/
@[expose] def IsFaithfulPathChain {k : ℕ} (d : Fin k → Fin 3 → ℝ) : Prop :=
  (∀ i, d i ≠ 0) ∧ ∀ i j : Fin k, i ≠ j → (d i ⬝ᵥ d j = 0 ↔ (SimpleGraph.pathGraph k).Adj i j)

/-- Definitional expansion of `IsFaithfulPathChain`. -/
theorem isFaithfulPathChain_def {k : ℕ} (d : Fin k → Fin 3 → ℝ) :
    IsFaithfulPathChain d =
      ((∀ i, d i ≠ 0) ∧
        ∀ i j : Fin k, i ≠ j → (d i ⬝ᵥ d j = 0 ↔ (SimpleGraph.pathGraph k).Adj i j)) :=
  rfl

/-- Simp characterization of `IsFaithfulPathChain`. -/
@[simp, grind =]
theorem isFaithfulPathChain_iff {k : ℕ} {d : Fin k → Fin 3 → ℝ} :
    IsFaithfulPathChain d ↔
      (∀ i, d i ≠ 0) ∧
        ∀ i j : Fin k, i ≠ j → (d i ⬝ᵥ d j = 0 ↔ (SimpleGraph.pathGraph k).Adj i j) :=
  Iff.rfl

/-- Two vertices `i j : Fin k` are adjacent in `SimpleGraph.pathGraph k` if and only if
`|i - j| = 1`. -/
theorem pathGraph_adj_iff_natAbs_sub_eq_one {k : ℕ} (i j : Fin k) :
    (SimpleGraph.pathGraph k).Adj i j ↔ ((i : ℤ) - (j : ℤ)).natAbs = 1 := by
  rw [SimpleGraph.pathGraph_adj]
  omega

/-- Characterization of `IsFaithfulPathChain` via the consecutive-index condition
`((i : ℤ) - (j : ℤ)).natAbs = 1`. -/
theorem isFaithfulPathChain_iff_natAbs {k : ℕ} {d : Fin k → Fin 3 → ℝ} :
    IsFaithfulPathChain d ↔
      (∀ i, d i ≠ 0) ∧
        ∀ i j : Fin k, i ≠ j → (d i ⬝ᵥ d j = 0 ↔ ((i : ℤ) - (j : ℤ)).natAbs = 1) := by
  simp only [isFaithfulPathChain_iff, pathGraph_adj_iff_natAbs_sub_eq_one]

/-- Characterization of `IsFaithfulPathChain` via
`(i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)`. -/
theorem isFaithfulPathChain_iff_add_one {k : ℕ} {d : Fin k → Fin 3 → ℝ} :
    IsFaithfulPathChain d ↔
      (∀ i, d i ≠ 0) ∧
        ∀ i j : Fin k, i ≠ j →
          (d i ⬝ᵥ d j = 0 ↔ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by
  simp only [isFaithfulPathChain_iff, SimpleGraph.pathGraph_adj]

/-- Every vector in a faithful path chain is nonzero. -/
theorem IsFaithfulPathChain.ne_zero {k : ℕ} {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (i : Fin k) : d i ≠ 0 :=
  hd.1 i

/-- Every vector in a faithful path chain has strictly positive squared norm `d i ⬝ᵥ d i > 0`. -/
theorem IsFaithfulPathChain.self_dot_pos {k : ℕ} {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (i : Fin k) : 0 < d i ⬝ᵥ d i :=
  vec3_dot_self_pos_iff.mpr (hd.ne_zero i)

/-- Every vector in a faithful path chain has nonzero squared norm `d i ⬝ᵥ d i ≠ 0`. -/
theorem IsFaithfulPathChain.self_dot_ne_zero {k : ℕ} {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (i : Fin k) : d i ⬝ᵥ d i ≠ 0 :=
  (hd.self_dot_pos i).ne'

/-- For distinct indices in a faithful path chain, the dot product vanishes if and only if the
indices are adjacent in the path graph. -/
theorem IsFaithfulPathChain.dot_eq_zero_iff {k : ℕ} {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) {i j : Fin k} (hij : i ≠ j) :
    d i ⬝ᵥ d j = 0 ↔ (SimpleGraph.pathGraph k).Adj i j :=
  hd.2 i j hij

/-- For distinct indices in a faithful path chain, the dot product is nonzero if and only if the
indices are adjacent in the path complement `(SimpleGraph.pathGraph k)ᶜ`. -/
theorem IsFaithfulPathChain.dot_ne_zero_iff_compl_adj {k : ℕ} {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) {i j : Fin k} (hij : i ≠ j) :
    d i ⬝ᵥ d j ≠ 0 ↔ ((SimpleGraph.pathGraph k)ᶜ).Adj i j := by
  rw [SimpleGraph.compl_adj, and_iff_right hij, not_iff_not]
  exact hd.dot_eq_zero_iff hij

/-- Entrywise evaluation of Mathlib's `Matrix.gram ℝ` on `fun i ↦ WithLp.toLp 2 (d i)` as the
Euclidean dot product `d i ⬝ᵥ d j`. -/
theorem gram_toLp_apply {k r : ℕ} (d : Fin k → Fin r → ℝ) (i j : Fin k) :
    Matrix.gram ℝ (fun m ↦ WithLp.toLp 2 (d m)) i j = d i ⬝ᵥ d j := by
  simp [Matrix.gram_apply, PiLp.inner_apply, dotProduct, mul_comm]

/-- The canonical Gram matrix `Matrix.gram ℝ (fun i ↦ WithLp.toLp 2 (d i))` of a faithful path
chain belongs to the symmetric pattern class of the path complement `(SimpleGraph.pathGraph k)ᶜ`. -/
theorem IsFaithfulPathChain.gram_mem_symmPattern {k : ℕ} {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) :
    Matrix.gram ℝ (fun i ↦ WithLp.toLp 2 (d i)) ∈ ((SimpleGraph.pathGraph k)ᶜ).symmPattern ℝ := by
  rw [SimpleGraph.mem_symmPattern_iff]
  refine ⟨Matrix.IsSymm.ext fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [gram_toLp_apply, dotProduct_comm]
  · rw [gram_toLp_apply]
    exact hd.dot_ne_zero_iff_compl_adj hij

/-- A family of vectors `d : Fin k → Fin 3 → ℝ` is **pairwise nonparallel** if the cross product
`crossProduct (d i) (d j)` is nonzero for all distinct indices `i ≠ j`. -/
@[expose] def IsPairwiseNonparallel {k : ℕ} (d : Fin k → Fin 3 → ℝ) : Prop :=
  ∀ i j : Fin k, i ≠ j → crossProduct (d i) (d j) ≠ 0

/-- Definitional expansion of `IsPairwiseNonparallel`. -/
theorem isPairwiseNonparallel_def {k : ℕ} (d : Fin k → Fin 3 → ℝ) :
    IsPairwiseNonparallel d = ∀ i j : Fin k, i ≠ j → crossProduct (d i) (d j) ≠ 0 :=
  rfl

/-- Simp characterization of `IsPairwiseNonparallel`. -/
@[simp, grind =]
theorem isPairwiseNonparallel_iff {k : ℕ} {d : Fin k → Fin 3 → ℝ} :
    IsPairwiseNonparallel d ↔ ∀ i j : Fin k, i ≠ j → crossProduct (d i) (d j) ≠ 0 :=
  Iff.rfl

/-- `IsPairwiseNonparallel d` holds if and only if every pair of distinct vectors `d i, d j` is
linearly independent over `ℝ`. -/
theorem isPairwiseNonparallel_iff_linearIndependent {k : ℕ} {d : Fin k → Fin 3 → ℝ} :
    IsPairwiseNonparallel d ↔ ∀ i j : Fin k, i ≠ j → LinearIndependent ℝ ![d i, d j] := by
  simp only [isPairwiseNonparallel_iff, crossProduct_ne_zero_iff_linearIndependent]

/-- `IsPairwiseNonparallel d` is equivalent to checking `crossProduct (d i) (d j) ≠ 0` only for
strictly ordered pairs `i < j`. -/
theorem isPairwiseNonparallel_iff_lt {k : ℕ} {d : Fin k → Fin 3 → ℝ} :
    IsPairwiseNonparallel d ↔ ∀ i j : Fin k, i < j → crossProduct (d i) (d j) ≠ 0 := by
  refine ⟨fun h i j hij ↦ h i j hij.ne, fun h i j hij ↦ ?_⟩
  rcases hij.lt_or_gt with hlt | hgt
  · exact h i j hlt
  · intro hzero
    apply h j i hgt
    rw [← cross_anticomm, hzero, neg_zero]

/-- `IsPairwiseNonparallel d` holds if and only if the squared cross-product norm
`(d i ⨯₃ d j) ⬝ᵥ (d i ⨯₃ d j)` is strictly positive for all `i ≠ j`. -/
theorem isPairwiseNonparallel_iff_cross_dot_pos {k : ℕ} {d : Fin k → Fin 3 → ℝ} :
    IsPairwiseNonparallel d ↔
      ∀ i j : Fin k, i ≠ j → 0 < crossProduct (d i) (d j) ⬝ᵥ crossProduct (d i) (d j) := by
  simp only [isPairwiseNonparallel_iff, vec3_dot_self_pos_iff]

/-- A vector family `d : Fin k → Fin 3 → ℝ` is an **integral chain** if every coordinate `d i m` is
in the image of `Int.cast : ℤ → ℝ`. -/
@[expose] def IsIntegralChain {k : ℕ} (d : Fin k → Fin 3 → ℝ) : Prop :=
  ∀ i m, ∃ z : ℤ, d i m = (z : ℝ)

/-- Definitional expansion of `IsIntegralChain`. -/
theorem isIntegralChain_def {k : ℕ} (d : Fin k → Fin 3 → ℝ) :
    IsIntegralChain d = ∀ i m, ∃ z : ℤ, d i m = (z : ℝ) :=
  rfl

/-- Simp characterization of `IsIntegralChain`. -/
@[simp, grind =]
theorem isIntegralChain_iff {k : ℕ} {d : Fin k → Fin 3 → ℝ} :
    IsIntegralChain d ↔ ∀ i m, ∃ z : ℤ, d i m = (z : ℝ) :=
  Iff.rfl

private def IsIntegralVec (v : Fin 3 → ℝ) : Prop :=
  ∀ m, ∃ z : ℤ, v m = (z : ℝ)

private lemma isIntegralVec_add {u v : Fin 3 → ℝ}
    (hu : IsIntegralVec u) (hv : IsIntegralVec v) : IsIntegralVec (u + v) := by
  intro m
  obtain ⟨zu, hzu⟩ := hu m
  obtain ⟨zv, hzv⟩ := hv m
  exact ⟨zu + zv, by simp [hzu, hzv]⟩

private lemma isIntegralVec_neg {v : Fin 3 → ℝ} (hv : IsIntegralVec v) : IsIntegralVec (-v) := by
  intro m
  obtain ⟨zv, hzv⟩ := hv m
  exact ⟨-zv, by simp [hzv]⟩

private lemma isIntegralVec_intCast_smul (t : ℤ) {v : Fin 3 → ℝ} (hv : IsIntegralVec v) :
    IsIntegralVec ((t : ℝ) • v) := by
  intro m
  obtain ⟨zv, hzv⟩ := hv m
  exact ⟨t * zv, by simp [hzv]⟩

private lemma isIntegralVec_crossProduct {u v : Fin 3 → ℝ}
    (hu : IsIntegralVec u) (hv : IsIntegralVec v) : IsIntegralVec (crossProduct u v) := by
  obtain ⟨u0, hu0⟩ := hu 0
  obtain ⟨u1, hu1⟩ := hu 1
  obtain ⟨u2, hu2⟩ := hu 2
  obtain ⟨v0, hv0⟩ := hv 0
  obtain ⟨v1, hv1⟩ := hv 1
  obtain ⟨v2, hv2⟩ := hv 2
  intro m
  fin_cases m
  · exact ⟨u1 * v2 - u2 * v1, by simp [cross_apply, hu1, hu2, hv1, hv2]⟩
  · exact ⟨u2 * v0 - u0 * v2, by simp [cross_apply, hu0, hu2, hv0, hv2]⟩
  · exact ⟨u0 * v1 - u1 * v0, by simp [cross_apply, hu0, hu1, hv0, hv1]⟩

/-! ### 3. Finite-Avoidance Extension of Faithful Path Chains (Lemma 3.1) -/

/-- The last index `k - 1` of `Fin k` when `3 ≤ k`. -/
@[expose] def lastIdx {k : ℕ} (hk : 3 ≤ k) : Fin k := ⟨k - 1, by omega⟩

/-- Value of `lastIdx`. -/
@[simp]
theorem lastIdx_val {k : ℕ} (hk : 3 ≤ k) : (lastIdx hk : ℕ) = k - 1 := rfl

/-- The second-to-last index `k - 2` of `Fin k` when `3 ≤ k`. -/
@[expose] def prevIdx {k : ℕ} (hk : 3 ≤ k) : Fin k := ⟨k - 2, by omega⟩

/-- Value of `prevIdx`. -/
@[simp]
theorem prevIdx_val {k : ℕ} (hk : 3 ≤ k) : (prevIdx hk : ℕ) = k - 2 := rfl

/-- The third-to-last index `k - 3` of `Fin k` when `3 ≤ k`. -/
@[expose] def prev2Idx {k : ℕ} (hk : 3 ≤ k) : Fin k := ⟨k - 3, by omega⟩

/-- Value of `prev2Idx`. -/
@[simp]
theorem prev2Idx_val {k : ℕ} (hk : 3 ≤ k) : (prev2Idx hk : ℕ) = k - 3 := rfl

/-- The base vector `b = d_{k-1}` of the one-step extension family. -/
@[expose] def extBase {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 3 → ℝ) : Fin 3 → ℝ :=
  d (prevIdx hk)

/-- Definitional expansion of `extBase`. -/
theorem extBase_def {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 3 → ℝ) :
    extBase hk d = d (prevIdx hk) := rfl

/-- The direction vector `c = d_{k-1} × d_k` of the one-step extension family. -/
@[expose] def extDir {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 3 → ℝ) : Fin 3 → ℝ :=
  crossProduct (d (prevIdx hk)) (d (lastIdx hk))

/-- Definitional expansion of `extDir`. -/
theorem extDir_def {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 3 → ℝ) :
    extDir hk d = crossProduct (d (prevIdx hk)) (d (lastIdx hk)) := rfl

/-- The affine extension candidate `v(t) = d_{k-1} + t • (d_{k-1} × d_k)`. -/
@[expose] def extVec {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  extBase hk d + t • extDir hk d

/-- Definitional expansion of `extVec`. -/
theorem extVec_def {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 3 → ℝ) (t : ℝ) :
    extVec hk d t = extBase hk d + t • extDir hk d := rfl

private lemma prevIdx_ne_lastIdx {k : ℕ} (hk : 3 ≤ k) : prevIdx hk ≠ lastIdx hk := by
  intro h
  have hval := congrArg Fin.val h
  simp only [prevIdx_val, lastIdx_val] at hval
  omega

private lemma prev2Idx_ne_prevIdx {k : ℕ} (hk : 3 ≤ k) : prev2Idx hk ≠ prevIdx hk := by
  intro h
  have hval := congrArg Fin.val h
  simp only [prev2Idx_val, prevIdx_val] at hval
  omega

private lemma prev2Idx_ne_lastIdx {k : ℕ} (hk : 3 ≤ k) : prev2Idx hk ≠ lastIdx hk := by
  intro h
  have hval := congrArg Fin.val h
  simp only [prev2Idx_val, lastIdx_val] at hval
  omega

private lemma pathGraph_adj_prevIdx_lastIdx {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.pathGraph k).Adj (prevIdx hk) (lastIdx hk) := by
  rw [SimpleGraph.pathGraph_adj]
  simp only [prevIdx_val, lastIdx_val]
  omega

private lemma pathGraph_adj_prev2Idx_prevIdx {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.pathGraph k).Adj (prev2Idx hk) (prevIdx hk) := by
  rw [SimpleGraph.pathGraph_adj]
  simp only [prev2Idx_val, prevIdx_val]
  omega

/-- The vectors `b = d_{k-1}` and `d_k` in a faithful path chain are orthogonal. -/
theorem extBase_dot_last {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) :
    extBase hk d ⬝ᵥ d (lastIdx hk) = 0 :=
  (hd.dot_eq_zero_iff (prevIdx_ne_lastIdx hk)).mpr (pathGraph_adj_prevIdx_lastIdx hk)

/-- The vectors `d_{k-2}` and `b = d_{k-1}` in a faithful path chain are orthogonal. -/
theorem prev2_dot_extBase {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) :
    d (prev2Idx hk) ⬝ᵥ extBase hk d = 0 :=
  (hd.dot_eq_zero_iff (prev2Idx_ne_prevIdx hk)).mpr (pathGraph_adj_prev2Idx_prevIdx hk)

/-- In a faithful path chain, `c = d_{k-1} × d_k` is nonzero because `d_{k-1}` and `d_k` are
nonzero and orthogonal. -/
theorem extDir_ne_zero {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) :
    extDir hk d ≠ 0 := by
  rw [← vec3_dot_self_ne_zero_iff, extDir_def, cross_dot_cross,
    (hd.dot_eq_zero_iff (prevIdx_ne_lastIdx hk)).mpr (pathGraph_adj_prevIdx_lastIdx hk),
    zero_mul, sub_zero]
  exact mul_ne_zero (hd.self_dot_ne_zero (prevIdx hk)) (hd.self_dot_ne_zero (lastIdx hk))

/-- The base vector `b = d_{k-1}` and the cross-product direction `c = d_{k-1} × d_k` are
orthogonal. -/
@[simp]
theorem extBase_dot_extDir {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 3 → ℝ) :
    extBase hk d ⬝ᵥ extDir hk d = 0 :=
  dot_self_cross (d (prevIdx hk)) (d (lastIdx hk))

/-- The cross-product direction `c = d_{k-1} × d_k` is orthogonal to `d_k`. -/
@[simp]
theorem last_dot_extDir {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 3 → ℝ) :
    d (lastIdx hk) ⬝ᵥ extDir hk d = 0 :=
  dot_cross_self (d (prevIdx hk)) (d (lastIdx hk))

/-- For every parameter `t : ℝ`, the candidate extension vector `v(t) = b + t • c` is orthogonal
to `d_k`. -/
theorem extVec_dot_last {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (t : ℝ) :
    extVec hk d t ⬝ᵥ d (lastIdx hk) = 0 := by
  rw [extVec_def, add_dotProduct, smul_dotProduct, extBase_dot_last hk hd,
    dotProduct_comm (extDir hk d) (d (lastIdx hk)), last_dot_extDir, smul_eq_mul, mul_zero,
    add_zero]

/-- For every parameter `t : ℝ`, the dot product `v(t) ⬝ᵥ d_{k-1}` equals `d_{k-1} ⬝ᵥ d_{k-1}`. -/
theorem extVec_dot_prev {k : ℕ} (hk : 3 ≤ k) (d : Fin k → Fin 3 → ℝ) (t : ℝ) :
    extVec hk d t ⬝ᵥ d (prevIdx hk) = d (prevIdx hk) ⬝ᵥ d (prevIdx hk) := by
  change (extBase hk d + t • extDir hk d) ⬝ᵥ extBase hk d = extBase hk d ⬝ᵥ extBase hk d
  rw [add_dotProduct, smul_dotProduct, dotProduct_comm (extDir hk d) (extBase hk d),
    extBase_dot_extDir, smul_eq_mul, mul_zero, add_zero]

/-- For every parameter `t : ℝ`, `v(t) ⬝ᵥ d_{k-1} ≠ 0`. -/
theorem extVec_dot_prev_ne_zero {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (t : ℝ) :
    extVec hk d t ⬝ᵥ d (prevIdx hk) ≠ 0 := by
  rw [extVec_dot_prev]
  exact hd.self_dot_ne_zero (prevIdx hk)

/-- For every parameter `t : ℝ`, the candidate extension vector `v(t)` is nonzero. -/
theorem extVec_ne_zero {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (t : ℝ) :
    extVec hk d t ≠ 0 := by
  intro hzero
  apply extVec_dot_prev_ne_zero hk hd t
  rw [hzero, zero_dotProduct]

/-- Combined terminal orthogonality and penultimate non-orthogonality identities for `v(t)`. -/
theorem extVec_newlast_spec {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (t : ℝ) :
    extVec hk d t ⬝ᵥ d (lastIdx hk) = 0 ∧
      extVec hk d t ⬝ᵥ d (prevIdx hk) = d (prevIdx hk) ⬝ᵥ d (prevIdx hk) ∧
      d (prevIdx hk) ⬝ᵥ d (prevIdx hk) ≠ 0 :=
  ⟨extVec_dot_last hk hd t, extVec_dot_prev hk d t, hd.self_dot_ne_zero (prevIdx hk)⟩

/-- In a pairwise nonparallel faithful path chain of length `k ≥ 3`, the scalar triple product
`d_{k-2} ⬝ᵥ (d_{k-1} × d_k)` is nonzero: since `d_{k-1}` is orthogonal to both `d_{k-2}` and
`d_k`, vanishing of the triple product would force `d_{k-2}` and `d_k` to be parallel. -/
theorem prev2_dot_extDir_ne_zero {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d) :
    d (prev2Idx hk) ⬝ᵥ extDir hk d ≠ 0 := by
  set u := d (prevIdx hk)
  set v := d (prev2Idx hk)
  set w := d (lastIdx hk)
  change v ⬝ᵥ (u ⨯₃ w) ≠ 0
  have huv : u ⬝ᵥ v = 0 := by
    rw [dotProduct_comm]
    exact prev2_dot_extBase hk hd
  have hwu : w ⬝ᵥ u = 0 := by
    rw [dotProduct_comm]
    exact extBase_dot_last hk hd
  have hcross : u ⨯₃ (w ⨯₃ v) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', huv, hwu, zero_smul, zero_smul, sub_self]
  have hbinet := cross_dot_cross u (w ⨯₃ v) u (w ⨯₃ v)
  rw [hcross, zero_dotProduct, dotProduct_comm (w ⨯₃ v) u] at hbinet
  have htrip : v ⬝ᵥ (u ⨯₃ w) = u ⬝ᵥ (w ⨯₃ v) := triple_product_permutation v u w
  intro hzero
  rw [htrip] at hzero
  rw [hzero, mul_zero, sub_zero] at hbinet
  have hu_ne : u ⬝ᵥ u ≠ 0 := hd.self_dot_ne_zero (prevIdx hk)
  have hwv_ne : (w ⨯₃ v) ⬝ᵥ (w ⨯₃ v) ≠ 0 :=
    vec3_dot_self_ne_zero_iff.mpr (hnp (lastIdx hk) (prev2Idx hk) (prev2Idx_ne_lastIdx hk).symm)
  exact mul_ne_zero hu_ne hwv_ne hbinet.symm

/-- For every index `j ≠ k - 1`, either `d j ⬝ᵥ b ≠ 0` or `d j ⬝ᵥ c ≠ 0`, so the affine function
`t ↦ d j ⬝ᵥ v(t)` does not vanish identically. -/
theorem dot_extBase_ne_zero_or_dot_extDir_ne_zero {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d)
    {j : Fin k} (hj : j ≠ lastIdx hk) :
    d j ⬝ᵥ extBase hk d ≠ 0 ∨ d j ⬝ᵥ extDir hk d ≠ 0 := by
  by_cases hj_prev : j = prevIdx hk
  · left
    rw [hj_prev]
    exact hd.self_dot_ne_zero (prevIdx hk)
  by_cases hj_prev2 : j = prev2Idx hk
  · right
    rw [hj_prev2]
    exact prev2_dot_extDir_ne_zero hk hd hnp
  · left
    intro hdot
    have hadj : (SimpleGraph.pathGraph k).Adj j (prevIdx hk) :=
      (hd.dot_eq_zero_iff hj_prev).mp hdot
    rw [SimpleGraph.pathGraph_adj] at hadj
    have hj_ne1 : j.val ≠ k - 1 := fun h ↦ hj (Fin.ext h)
    have hj_ne2 : j.val ≠ k - 2 := fun h ↦ hj_prev (Fin.ext h)
    have hj_ne3 : j.val ≠ k - 3 := fun h ↦ hj_prev2 (Fin.ext h)
    simp only [prevIdx_val] at hadj
    omega

/-- For every `j ≠ k - 1`, at most one real parameter `t` satisfies `d j ⬝ᵥ v(t) = 0`. -/
theorem extVec_dot_eq_zero_unique {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d)
    {j : Fin k} (hj : j ≠ lastIdx hk) {t₁ t₂ : ℝ}
    (ht₁ : d j ⬝ᵥ extVec hk d t₁ = 0) (ht₂ : d j ⬝ᵥ extVec hk d t₂ = 0) :
    t₁ = t₂ := by
  simp only [extVec_def, dotProduct_add, dotProduct_smul, smul_eq_mul] at ht₁ ht₂
  have hsub : (t₁ - t₂) * (d j ⬝ᵥ extDir hk d) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with hdiff | hdir
  · linarith
  · rw [hdir, mul_zero, add_zero] at ht₁
    rcases dot_extBase_ne_zero_or_dot_extDir_ne_zero hk hd hnp hj with hne | hne
    · exact False.elim (hne ht₁)
    · exact False.elim (hne hdir)

/-- For every index `j : Fin k`, at most one real parameter `t` satisfies
`crossProduct (v(t)) (d j) = 0`. -/
theorem extVec_cross_eq_zero_unique {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (j : Fin k) {t₁ t₂ : ℝ}
    (ht₁ : crossProduct (extVec hk d t₁) (d j) = 0)
    (ht₂ : crossProduct (extVec hk d t₂) (d j) = 0) :
    t₁ = t₂ := by
  by_contra hne
  set b := extBase hk d
  set c := extDir hk d
  change (b + t₁ • c) ⨯₃ d j = 0 at ht₁
  change (b + t₂ • c) ⨯₃ d j = 0 at ht₂
  rw [LinearMap.map_add₂, LinearMap.map_smul₂] at ht₁ ht₂
  have hsub : (t₁ - t₂) • (c ⨯₃ d j) = 0 := by
    rw [sub_smul, sub_eq_zero]
    calc
      t₁ • (c ⨯₃ d j) = (b ⨯₃ d j + t₁ • (c ⨯₃ d j)) - b ⨯₃ d j := by abel
      _ = (b ⨯₃ d j + t₂ • (c ⨯₃ d j)) - b ⨯₃ d j := by rw [ht₁, ht₂]
      _ = t₂ • (c ⨯₃ d j) := by abel
  have hcd : c ⨯₃ d j = 0 := (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hbd : b ⨯₃ d j = 0 := by
    simpa [hcd] using ht₁
  have htriple := cross_cross_eq_smul_sub_smul' c b (d j)
  rw [hbd, map_zero, extBase_dot_extDir hk d, zero_smul, sub_zero] at htriple
  have hcd_dot : c ⬝ᵥ d j = 0 :=
    (smul_eq_zero.mp htriple.symm).resolve_right (hd.ne_zero (prevIdx hk))
  have hbinet := cross_dot_cross c (d j) c (d j)
  rw [hcd, zero_dotProduct, hcd_dot, zero_mul, sub_zero] at hbinet
  have hc_ne : c ⬝ᵥ c ≠ 0 := vec3_dot_self_ne_zero_iff.mpr (extDir_ne_zero hk hd)
  have hdj_ne : d j ⬝ᵥ d j ≠ 0 := hd.self_dot_ne_zero j
  exact mul_ne_zero hc_ne hdj_ne hbinet.symm

/-- For any real parameter `t` avoiding the finitely many forbidden inner-product and
parallelism roots, appending `v(t)` via `Fin.snoc` produces a pairwise nonparallel faithful path
chain of length `k + 1`. -/
theorem isFaithfulPathChain_and_nonparallel_snoc_extVec {k : ℕ} (hk : 3 ≤ k)
    {d : Fin k → Fin 3 → ℝ} (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d)
    {t : ℝ} (hdot : ∀ j : Fin k, j ≠ lastIdx hk → d j ⬝ᵥ extVec hk d t ≠ 0)
    (hcross : ∀ j : Fin k, crossProduct (extVec hk d t) (d j) ≠ 0) :
    IsFaithfulPathChain (Fin.snoc d (extVec hk d t)) ∧
      IsPairwiseNonparallel (Fin.snoc d (extVec hk d t)) := by
  set v := extVec hk d t
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
    · simpa using hd.ne_zero i₀
    · simpa using extVec_ne_zero hk hd t
  · intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        have hij₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
        have hadj_cast :
            (SimpleGraph.pathGraph (k + 1)).Adj i₀.castSucc j₀.castSucc ↔
              (SimpleGraph.pathGraph k).Adj i₀ j₀ := by
          simp [SimpleGraph.pathGraph_adj]
        rw [hadj_cast]
        exact hd.dot_eq_zero_iff hij₀
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hadj_iff : (SimpleGraph.pathGraph (k + 1)).Adj i₀.castSucc (Fin.last k) ↔
            i₀ = lastIdx hk := by
          rw [SimpleGraph.pathGraph_adj, Fin.ext_iff]
          simp only [Fin.val_castSucc, Fin.val_last, lastIdx_val]
          omega
        rw [hadj_iff]
        refine ⟨fun hzero ↦ by_contra fun hne ↦ hdot i₀ hne hzero, fun hlast ↦ ?_⟩
        rw [hlast, dotProduct_comm]
        exact extVec_dot_last hk hd t
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have hadj_iff : (SimpleGraph.pathGraph (k + 1)).Adj (Fin.last k) j₀.castSucc ↔
            j₀ = lastIdx hk := by
          rw [SimpleGraph.pathGraph_adj, Fin.ext_iff]
          simp only [Fin.val_last, Fin.val_castSucc, lastIdx_val]
          omega
        rw [hadj_iff, dotProduct_comm v (d j₀)]
        refine ⟨fun hzero ↦ by_contra fun hne ↦ hdot j₀ hne hzero, fun hlast ↦ ?_⟩
        rw [hlast, dotProduct_comm]
        exact extVec_dot_last hk hd t
      · exact False.elim (hij rfl)
  · intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact hnp i₀ j₀ fun h ↦ hij (congrArg Fin.castSucc h)
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        intro hzero
        apply hcross i₀
        rw [← cross_anticomm, hzero, neg_zero]
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact hcross j₀
      · exact False.elim (hij rfl)

/-- If `d` is an integral chain of length `k ≥ 3`, then for every integer `t : ℤ`, appending
`v(t)` via `Fin.snoc` produces an integral chain of length `k + 1`. -/
theorem isIntegralChain_snoc_extVec {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hint : IsIntegralChain d) (t : ℤ) :
    IsIntegralChain (Fin.snoc d (extVec hk d (t : ℝ))) := by
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]
    exact hint i₀
  · simp only [Fin.snoc_last, extVec_def, extBase_def, extDir_def]
    exact isIntegralVec_add (hint (prevIdx hk))
      (isIntegralVec_intCast_smul t
        (isIntegralVec_crossProduct (hint (prevIdx hk)) (hint (lastIdx hk))))

/-- There exists an integer parameter `t : ℤ` such that `v(t)` avoids all forbidden inner-product
and parallelism values, extending `d` to a pairwise nonparallel faithful path chain of length
`k + 1`. -/
theorem exists_int_extension_param {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d) :
    ∃ t : ℤ,
      IsFaithfulPathChain (Fin.snoc d (extVec hk d (t : ℝ))) ∧
        IsPairwiseNonparallel (Fin.snoc d (extVec hk d (t : ℝ))) := by
  let S₁ : {j : Fin k // j ≠ lastIdx hk} → Set ℤ :=
    fun j ↦ {t : ℤ | d j.1 ⬝ᵥ extVec hk d (t : ℝ) = 0}
  let S₂ : Fin k → Set ℤ :=
    fun j ↦ {t : ℤ | crossProduct (extVec hk d (t : ℝ)) (d j) = 0}
  have hS₁ : ∀ j, (S₁ j).Finite := by
    intro j
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
    exact_mod_cast extVec_dot_eq_zero_unique hk hd hnp j.2 ht₁ ht₂
  have hS₂ : ∀ j, (S₂ j).Finite := by
    intro j
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
    exact_mod_cast extVec_cross_eq_zero_unique hk hd j ht₁ ht₂
  have hbad : ((⋃ j, S₁ j) ∪ (⋃ j, S₂ j)).Finite :=
    (Set.finite_iUnion hS₁).union (Set.finite_iUnion hS₂)
  obtain ⟨t, ht⟩ := hbad.exists_notMem
  simp only [Set.mem_union, Set.mem_iUnion, S₁, S₂, Set.mem_ofPred_eq, not_or,
    not_exists] at ht
  refine ⟨t, isFaithfulPathChain_and_nonparallel_snoc_extVec hk hd hnp ?_ ht.2⟩
  intro j hj
  exact ht.1 ⟨j, hj⟩

/-- **Finite-avoidance extension**: every pairwise nonparallel faithful path chain of length
`k ≥ 3` in `ℝ³` extends by one vector `v ∈ ℝ³` to a pairwise nonparallel faithful path chain of
length `k + 1`. -/
theorem exists_faithfulPathChain_extension {k : ℕ} (hk : 3 ≤ k) {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d) :
    ∃ v : Fin 3 → ℝ,
      IsFaithfulPathChain (Fin.snoc d v) ∧ IsPairwiseNonparallel (Fin.snoc d v) := by
  obtain ⟨t, ht1, ht2⟩ := exists_int_extension_param hk hd hnp
  exact ⟨extVec hk d (t : ℝ), ht1, ht2⟩

/-- **Integral finite-avoidance extension**: every integral pairwise nonparallel faithful path
chain of length `k ≥ 3` in `ℝ³` extends by an integral vector `v ∈ ℝ³` to an integral pairwise
nonparallel faithful path chain of length `k + 1`. -/
theorem exists_integral_faithfulPathChain_extension {k : ℕ} (hk : 3 ≤ k)
    {d : Fin k → Fin 3 → ℝ} (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d)
    (hint : IsIntegralChain d) :
    ∃ v : Fin 3 → ℝ,
      IsFaithfulPathChain (Fin.snoc d v) ∧
        IsPairwiseNonparallel (Fin.snoc d v) ∧
        IsIntegralChain (Fin.snoc d v) := by
  obtain ⟨t, ht1, ht2⟩ := exists_int_extension_param hk hd hnp
  exact ⟨extVec hk d (t : ℝ), ht1, ht2, isIntegralChain_snoc_extVec hk hint t⟩

/-! ### 4. Inductive Path-Chain Extension for All `k ≤ N` (Corollary 3.2) -/

private lemma isFaithfulPathChain_castLE {m n : ℕ} (hmn : m ≤ n)
    {d : Fin n → Fin 3 → ℝ} (hd : IsFaithfulPathChain d) :
    IsFaithfulPathChain (fun i : Fin m ↦ d (Fin.castLE hmn i)) := by
  refine ⟨fun i ↦ hd.ne_zero _, fun i j hij ↦ ?_⟩
  have hij' : Fin.castLE hmn i ≠ Fin.castLE hmn j :=
    fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
  rw [hd.dot_eq_zero_iff hij', SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  rfl

private lemma isPairwiseNonparallel_castLE {m n : ℕ} (hmn : m ≤ n)
    {d : Fin n → Fin 3 → ℝ} (hnp : IsPairwiseNonparallel d) :
    IsPairwiseNonparallel (fun i : Fin m ↦ d (Fin.castLE hmn i)) := by
  intro i j hij
  exact hnp _ _ (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))

private lemma isIntegralChain_castLE {m n : ℕ} (hmn : m ≤ n)
    {d : Fin n → Fin 3 → ℝ} (hint : IsIntegralChain d) :
    IsIntegralChain (fun i : Fin m ↦ d (Fin.castLE hmn i)) :=
  fun i ↦ hint (Fin.castLE hmn i)

private lemma exists_ortho_integral_of_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ u ⬝ᵥ v = 0 ∧ (IsIntegralVec u → IsIntegralVec v) := by
  by_cases h0 : u 0 ≠ 0
  · refine ⟨![-u 1, u 0, 0], ?_, ?_, ?_⟩
    · intro hv
      have hv1 : (![-u 1, u 0, 0] : Fin 3 → ℝ) 1 = 0 := congrFun hv 1
      exact h0 (by simpa using hv1)
    · simp [dotProduct, Fin.sum_univ_three]
      ring
    · intro hiu m
      fin_cases m
      · exact isIntegralVec_neg hiu 1
      · exact hiu 0
      · exact ⟨0, by norm_num⟩
  · by_cases h1 : u 1 ≠ 0
    · refine ⟨![0, -u 2, u 1], ?_, ?_, ?_⟩
      · intro hv
        have hv2 : (![0, -u 2, u 1] : Fin 3 → ℝ) 2 = 0 := congrFun hv 2
        exact h1 (by simpa using hv2)
      · simp [dotProduct, Fin.sum_univ_three]
        ring
      · intro hiu m
        fin_cases m
        · exact ⟨0, by norm_num⟩
        · exact isIntegralVec_neg hiu 2
        · exact hiu 1
    · have h2 : u 2 ≠ 0 := by
        intro h2z
        apply hu
        ext i
        fin_cases i
        · exact not_ne_iff.mp h0
        · exact not_ne_iff.mp h1
        · exact h2z
      refine ⟨![u 2, 0, -u 0], ?_, ?_, ?_⟩
      · intro hv
        have hv0 : (![u 2, 0, -u 0] : Fin 3 → ℝ) 0 = 0 := congrFun hv 0
        exact h2 (by simpa using hv0)
      · simp [dotProduct, Fin.sum_univ_three]
        ring
      · intro hiu m
        fin_cases m
        · exact hiu 2
        · exact ⟨0, by norm_num⟩
        · exact isIntegralVec_neg hiu 0

private lemma cross_ne_zero_of_orth {u v : Fin 3 → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ⬝ᵥ v = 0) :
    crossProduct u v ≠ 0 := by
  rw [← vec3_dot_self_ne_zero_iff, cross_dot_cross, huv, zero_mul, sub_zero]
  exact mul_ne_zero (vec3_dot_self_ne_zero_iff.mpr hu) (vec3_dot_self_ne_zero_iff.mpr hv)

private lemma exists_extend_fin_two_to_three {d : Fin 2 → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d) :
    ∃ v : Fin 3 → ℝ,
      IsFaithfulPathChain (Fin.snoc d v) ∧
        IsPairwiseNonparallel (Fin.snoc d v) ∧
        (IsIntegralChain d → IsIntegralVec v) := by
  set u₀ := d 0
  set u₁ := d 1
  have hu₀ : u₀ ≠ 0 := hd.ne_zero 0
  have hu₁ : u₁ ≠ 0 := hd.ne_zero 1
  have h01 : u₀ ⬝ᵥ u₁ = 0 :=
    (hd.dot_eq_zero_iff (by decide)).mpr (by rw [SimpleGraph.pathGraph_adj]; decide)
  let v := u₀ + crossProduct u₀ u₁
  have hv0 : v ⬝ᵥ u₀ = u₀ ⬝ᵥ u₀ := by
    dsimp [v]
    rw [add_dotProduct, dotProduct_comm (u₀ ⨯₃ u₁) u₀, dot_self_cross, add_zero]
  have hv0_ne : v ⬝ᵥ u₀ ≠ 0 := by
    rw [hv0]
    exact hd.self_dot_ne_zero 0
  have hv_ne : v ≠ 0 := by
    intro hzero
    apply hv0_ne
    rw [hzero, zero_dotProduct]
  have hv1 : v ⬝ᵥ u₁ = 0 := by
    dsimp [v]
    rw [add_dotProduct, h01, dotProduct_comm (u₀ ⨯₃ u₁) u₁, dot_cross_self, add_zero]
  have hcross0 : crossProduct v u₀ ≠ 0 := by
    have heq : crossProduct v u₀ = (u₀ ⬝ᵥ u₀) • u₁ := by
      dsimp [v]
      rw [LinearMap.map_add₂, cross_self, zero_add, ← cross_anticomm,
        cross_cross_eq_smul_sub_smul', h01, zero_smul, zero_sub, neg_neg]
    rw [heq]
    exact smul_ne_zero (hd.self_dot_ne_zero 0) hu₁
  have hcross1 : crossProduct v u₁ ≠ 0 := cross_ne_zero_of_orth hv_ne hu₁ hv1
  refine ⟨v, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc]
      exact hd.ne_zero i₀
    · rw [Fin.snoc_last]
      exact hv_ne
  · intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        have hij₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
        have hpath : (SimpleGraph.pathGraph 3).Adj i₀.castSucc j₀.castSucc ↔
            (SimpleGraph.pathGraph 2).Adj i₀ j₀ := by
          simp [SimpleGraph.pathGraph_adj]
        rw [hpath]
        exact hd.dot_eq_zero_iff hij₀
      · have hadj : (SimpleGraph.pathGraph 3).Adj i₀.castSucc (Fin.last 2) ↔ i₀ = 1 := by
          rw [SimpleGraph.pathGraph_adj, Fin.ext_iff]
          simp only [Fin.val_castSucc, Fin.val_last, Fin.isValue, Fin.coe_ofNat_eq_mod,
            Nat.mod_succ]
          omega
        rw [Fin.snoc_castSucc, Fin.snoc_last, hadj]
        refine ⟨fun hz ↦ by_contra fun hne ↦ ?_, fun h1 ↦ ?_⟩
        · have h0 : i₀ = 0 := by omega
          subst h0
          rw [dotProduct_comm] at hz
          exact hv0_ne hz
        · subst h1
          rw [dotProduct_comm]
          exact hv1
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
      · have hadj : (SimpleGraph.pathGraph 3).Adj (Fin.last 2) j₀.castSucc ↔ j₀ = 1 := by
          rw [SimpleGraph.pathGraph_adj, Fin.ext_iff]
          simp only [Fin.val_last, Fin.val_castSucc, Fin.isValue, Fin.coe_ofNat_eq_mod,
            Nat.mod_succ]
          omega
        rw [Fin.snoc_last, Fin.snoc_castSucc, hadj]
        refine ⟨fun hz ↦ by_contra fun hne ↦ ?_, fun h1 ↦ ?_⟩
        · have h0 : j₀ = 0 := by omega
          subst h0
          exact hv0_ne hz
        · subst h1
          exact hv1
      · exact False.elim (hij rfl)
  · intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact hnp i₀ j₀ fun h ↦ hij (congrArg Fin.castSucc h)
      · rw [Fin.snoc_castSucc, Fin.snoc_last]
        intro hz
        rw [← cross_anticomm] at hz
        have hc : crossProduct v (d i₀) = 0 := neg_eq_zero.mp hz
        fin_cases i₀
        · exact hcross0 hc
        · exact hcross1 hc
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
      · rw [Fin.snoc_last, Fin.snoc_castSucc]
        fin_cases j₀
        · exact hcross0
        · exact hcross1
      · exact False.elim (hij rfl)
  · intro hint
    exact isIntegralVec_add (hint 0) (isIntegralVec_crossProduct (hint 0) (hint 1))

private lemma exists_extend_to_max_three {k : ℕ} {d : Fin k → Fin 3 → ℝ}
    (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d) :
    ∃ d₃ : Fin (max k 3) → Fin 3 → ℝ,
      IsFaithfulPathChain d₃ ∧
        IsPairwiseNonparallel d₃ ∧
        (IsIntegralChain d → IsIntegralChain d₃) ∧
        ∀ i : Fin k, d₃ (Fin.castLE (le_max_left k 3) i) = d i := by
  by_cases hk3 : 3 ≤ k
  · have hmax : max k 3 = k := max_eq_left hk3
    refine ⟨fun i ↦ d (Fin.cast hmax i), ?_, ?_, ?_, fun i ↦ ?_⟩
    · refine ⟨fun i ↦ hd.ne_zero _, fun i j hij ↦ ?_⟩
      have hij' : Fin.cast hmax i ≠ Fin.cast hmax j :=
        fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      rw [hd.dot_eq_zero_iff hij', SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
      rfl
    · intro i j hij
      exact hnp _ _ (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · intro hint i
      exact hint (Fin.cast hmax i)
    · exact congrArg d (Fin.ext rfl)
  · have hlt : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hlt with rfl | rfl | rfl
    · let c : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
      refine ⟨c, ⟨?_, ?_⟩, ?_, ?_, fun i ↦ Fin.elim0 i⟩
      · intro i
        fin_cases i
        · intro h; have h0 := congrFun h 0; simp [c] at h0
        · intro h; have h1 := congrFun h 1; simp [c] at h1
        · intro h; have h0 := congrFun h 0; simp [c] at h0
      · intro i j hij
        revert hij
        fin_cases i <;> fin_cases j <;>
          simp [c, dotProduct, Fin.sum_univ_three, SimpleGraph.pathGraph_adj]
      · intro i j hij
        revert hij
        fin_cases i <;> fin_cases j
        · exact fun hij ↦ False.elim (hij rfl)
        · intro _ hcr; have h2 := congrFun hcr 2; simp [c, cross_apply] at h2
        · intro _ hcr; have h1 := congrFun hcr 1; simp [c, cross_apply] at h1
        · intro _ hcr; have h2 := congrFun hcr 2; norm_num [c, cross_apply] at h2
        · exact fun hij ↦ False.elim (hij rfl)
        · intro _ hcr; have h0 := congrFun hcr 0; simp [c, cross_apply] at h0
        · intro _ hcr; have h1 := congrFun hcr 1; norm_num [c, cross_apply] at h1
        · intro _ hcr; have h0 := congrFun hcr 0; norm_num [c, cross_apply] at h0
        · exact fun hij ↦ False.elim (hij rfl)
      · intro _ i m
        fin_cases i <;> fin_cases m
        · exact ⟨1, by norm_num [c]⟩
        · exact ⟨0, by norm_num [c]⟩
        · exact ⟨0, by norm_num [c]⟩
        · exact ⟨0, by norm_num [c]⟩
        · exact ⟨1, by norm_num [c]⟩
        · exact ⟨0, by norm_num [c]⟩
        · exact ⟨1, by norm_num [c]⟩
        · exact ⟨0, by norm_num [c]⟩
        · exact ⟨1, by norm_num [c]⟩
    · obtain ⟨v₁, hv₁_ne, hdot01, hv₁_int⟩ := exists_ortho_integral_of_ne_zero (hd.ne_zero 0)
      let d₂ : Fin 2 → Fin 3 → ℝ := Fin.snoc d v₁
      have hd₂0 : d₂ 0 = d 0 := by
        dsimp only [d₂]
        rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc]
      have hd₂1 : d₂ 1 = v₁ := by
        dsimp only [d₂]
        rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
      have hd₂ : IsFaithfulPathChain d₂ := by
        refine ⟨?_, ?_⟩
        · intro i
          fin_cases i
          · change d₂ 0 ≠ 0; rw [hd₂0]; exact hd.ne_zero 0
          · change d₂ 1 ≠ 0; rw [hd₂1]; exact hv₁_ne
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact False.elim (hij rfl)
          · change d₂ 0 ⬝ᵥ d₂ 1 = 0 ↔ (pathGraph 2).Adj 0 1
            rw [hd₂0, hd₂1]; simp [hdot01, SimpleGraph.pathGraph_adj]
          · change d₂ 1 ⬝ᵥ d₂ 0 = 0 ↔ (pathGraph 2).Adj 1 0
            rw [hd₂1, hd₂0, dotProduct_comm]; simp [hdot01, SimpleGraph.pathGraph_adj]
          · exact False.elim (hij rfl)
      have hnp₂ : IsPairwiseNonparallel d₂ := by
        intro i j hij
        have hc := cross_ne_zero_of_orth (hd.ne_zero 0) hv₁_ne hdot01
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · change crossProduct (d₂ 0) (d₂ 1) ≠ 0; rw [hd₂0, hd₂1]; exact hc
        · change crossProduct (d₂ 1) (d₂ 0) ≠ 0; rw [hd₂1, hd₂0]
          intro hz
          apply hc
          rw [← cross_anticomm, hz, neg_zero]
        · exact False.elim (hij rfl)
      obtain ⟨v₂, hd₃, hnp₃, hv₂_int⟩ := exists_extend_fin_two_to_three hd₂ hnp₂
      refine ⟨Fin.snoc d₂ v₂, hd₃, hnp₃, fun hint i ↦ ?_, fun i ↦ ?_⟩
      · have hint₂ : IsIntegralChain d₂ := by
          intro j
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
          · dsimp only [d₂]; rw [Fin.snoc_castSucc]; exact hint j₀
          · dsimp only [d₂]; rw [Fin.snoc_last]; exact hv₁_int (hint 0)
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j₀, rfl⟩ | rfl
        · rw [Fin.snoc_castSucc]; exact hint₂ j₀
        · rw [Fin.snoc_last]; exact hv₂_int hint₂
      · obtain rfl : i = 0 := Fin.eq_zero i
        have hcast0 : Fin.castLE (le_max_left 1 3) (0 : Fin 1) = (0 : Fin 2).castSucc := rfl
        rw [hcast0, Fin.snoc_castSucc, hd₂0]
    · obtain ⟨v₂, hd₃, hnp₃, hv₂_int⟩ := exists_extend_fin_two_to_three hd hnp
      refine ⟨Fin.snoc d v₂, hd₃, hnp₃, fun hint i ↦ ?_, fun i ↦ ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
        · rw [Fin.snoc_castSucc]; exact hint i₀
        · rw [Fin.snoc_last]; exact hv₂_int hint
      · rw [show Fin.castLE (le_max_left 2 3) i = i.castSucc from rfl, Fin.snoc_castSucc]

private lemma exists_faithfulPathChain_extension_le_of_three_le {k N : ℕ} (hk : 3 ≤ k)
    (hN : k ≤ N) {d : Fin k → Fin 3 → ℝ} (hd : IsFaithfulPathChain d)
    (hnp : IsPairwiseNonparallel d) :
    ∃ d' : Fin N → Fin 3 → ℝ,
      IsFaithfulPathChain d' ∧
        IsPairwiseNonparallel d' ∧
        (IsIntegralChain d → IsIntegralChain d') ∧
        ∀ i : Fin k, d' (Fin.castLE hN i) = d i := by
  induction N, hN using Nat.le_induction with
  | base =>
    exact ⟨d, hd, hnp, id, fun _ ↦ rfl⟩
  | succ m hkm ih =>
    obtain ⟨d', hd', hnp', hint', hinit⟩ := ih
    have hm : 3 ≤ m := hk.trans hkm
    obtain ⟨t, ht_faith, ht_np⟩ := exists_int_extension_param hm hd' hnp'
    refine ⟨Fin.snoc d' (extVec hm d' (t : ℝ)), ht_faith, ht_np, ?_, fun i ↦ ?_⟩
    · intro hint
      exact isIntegralChain_snoc_extVec hm (hint' hint) t
    · have hcast : Fin.castLE (Nat.le_succ_of_le hkm) i = (Fin.castLE hkm i).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc, hinit i]

/-- Inductive extension of any pairwise nonparallel faithful path chain from any length `k`
(including `k = 0, 1, 2` as well as `k ≥ 3`) to any length `N ≥ k`, preserving the initial `k`
vectors. -/
theorem exists_faithfulPathChain_extension_le {k N : ℕ} (hN : k ≤ N)
    {d : Fin k → Fin 3 → ℝ} (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d) :
    ∃ d' : Fin N → Fin 3 → ℝ,
      IsFaithfulPathChain d' ∧
        IsPairwiseNonparallel d' ∧
        ∀ i : Fin k, d' (Fin.castLE hN i) = d i := by
  obtain ⟨d₃, hd₃, hnp₃, _, hinit₃⟩ := exists_extend_to_max_three hd hnp
  have hmax_le : max k 3 ≤ max N 3 := max_le_max_right 3 hN
  obtain ⟨dM, hdM, hnpM, _, hinitM⟩ :=
    exists_faithfulPathChain_extension_le_of_three_le (le_max_right k 3) hmax_le hd₃ hnp₃
  refine ⟨fun j : Fin N ↦ dM (Fin.castLE (le_max_left N 3) j),
    isFaithfulPathChain_castLE (le_max_left N 3) hdM,
    isPairwiseNonparallel_castLE (le_max_left N 3) hnpM, fun i ↦ ?_⟩
  have hcast :
      Fin.castLE (le_max_left N 3) (Fin.castLE hN i) =
        Fin.castLE hmax_le (Fin.castLE (le_max_left k 3) i) := rfl
  dsimp only
  rw [hcast, hinitM, hinit₃]

/-- Inductive extension of any integral pairwise nonparallel faithful path chain from any length
`k` (including `k = 0, 1, 2` as well as `k ≥ 3`) to any length `N ≥ k`, preserving integrality
and the initial `k` vectors. -/
theorem exists_integral_faithfulPathChain_extension_le {k N : ℕ} (hN : k ≤ N)
    {d : Fin k → Fin 3 → ℝ} (hd : IsFaithfulPathChain d) (hnp : IsPairwiseNonparallel d)
    (hint : IsIntegralChain d) :
    ∃ d' : Fin N → Fin 3 → ℝ,
      IsFaithfulPathChain d' ∧
        IsPairwiseNonparallel d' ∧
        IsIntegralChain d' ∧
        ∀ i : Fin k, d' (Fin.castLE hN i) = d i := by
  obtain ⟨d₃, hd₃, hnp₃, hint₃, hinit₃⟩ := exists_extend_to_max_three hd hnp
  have hmax_le : max k 3 ≤ max N 3 := max_le_max_right 3 hN
  obtain ⟨dM, hdM, hnpM, hintM, hinitM⟩ :=
    exists_faithfulPathChain_extension_le_of_three_le (le_max_right k 3) hmax_le hd₃ hnp₃
  refine ⟨fun j : Fin N ↦ dM (Fin.castLE (le_max_left N 3) j),
    isFaithfulPathChain_castLE (le_max_left N 3) hdM,
    isPairwiseNonparallel_castLE (le_max_left N 3) hnpM,
    isIntegralChain_castLE (le_max_left N 3) (hintM (hint₃ hint)), fun i ↦ ?_⟩
  have hcast :
      Fin.castLE (le_max_left N 3) (Fin.castLE hN i) =
        Fin.castLE hmax_le (Fin.castLE (le_max_left k 3) i) := rfl
  dsimp only
  rw [hcast, hinitM, hinit₃]

end Papers.arxiv_2608_27227

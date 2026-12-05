module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank I: Amata-Crupi monomial modules, Kozlov
   polytopes, and r-vectors of simplicial complexes", arXiv:2609.23605,
   https://arxiv.org/abs/2609.23605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23605.SimplicialComplex
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Extremal Tensor, Vertex Criterion, Three Regimes, and All-Ones Extremal Matrix

Formalization of Section 9 (Introduction, 9.1, 9.2) and Appendix A (A.1, A.2, A.3) of
`arXiv:2609.23605` (`exterior-convex_article1_latest.tex`):

1. **Extremal tensor and rank-2 extremal matrix (`def-extten`)**: `extremalTensor`,
   `extremalTensorEntry`, `rankTwoShifts`, `firstLegVertex`, `secondLegVertex`, `extremalMatrix`,
   and `extremalMatrixEntry`.
2. **Vertex criterion (`lem-exposed-vertex`, `lem-vertexdecomp`, `eq:no-support-functions`)**:
   `tfae_exposed_vertex` (repaired with `x ∈ convexHull ℝ S`), the `N = 1` counterexample
   `counterexample_exposed_vertex_without_mem` without `x ∈ convexHull ℝ S`, Minkowski-sum
   decomposition `mem_extremePoints_sum_iff_unique_max` and `eq_of_sum_eq_of_mem_extremePoints_sum`,
   coordinate-functional characterization `extremalMatrix_iff_exists_weights`, and extreme-point
   bijection `extremePoints_rightAnglePolytope_rankTwo_eq_image`.
3. **Three regimes (`prop-regimes-tie`, `prop-regimes-disjoint`, `prop-regimes-boundary`)**:
   tied shifts (`d = 0`), disjoint windows (`n ≤ d`) with explicit `AffineEquiv` onto the
   coordinate subspace, and one shared coordinate (`d = n - 1`) with explicit `AffineEquiv`
   from an ambient affine hyperplane containing `rasimp(a) × rasimp(a)` onto `ℝ^(n + (n - 1))`
   carrying `rasimp(a) × rasimp(a)` onto `RA(a; 0, n - 1)`.
4. **All-ones extremal matrix (`thm-ones`, `rem-digraph-collapses`, `ex-digraph`)**:
   inequality digraph `ineqDigraph`, equivalence of strict decreasing functions, acyclicity, and
   2-cycle avoidance (`exists_strict_decreasing_ineqDigraph_iff`), the all-ones theorem `thm_ones`,
   vertex count `ncard_extremePoints_onesVec`, and the `n = 4, d = 1` digraph example `ex_digraph`.

## Main declarations

- `extremalTensor`, `extremalTensorEntry`, `rankTwoShifts`, `firstLegVertex`, `secondLegVertex`,
  `extremalMatrix`, `extremalMatrixEntry`
- `tfae_exposed_vertex`, `counterexample_exposed_vertex_without_mem`,
  `mem_extremePoints_sum_iff_unique_max`, `eq_of_sum_eq_of_mem_extremePoints_sum`,
  `extremalTensor_iff_exists_linearMap`, `extremalMatrix_iff_exists_linearMap`,
  `extremalMatrix_iff_exists_weights`, `extremalMatrix_vertex_inj`,
  `extremePoints_rightAnglePolytope_rankTwo_eq_image`
- `rightAnglePolytope_tie_eq_two_smul`, `extremalMatrix_tie_iff`, `extremalMatrix_disjoint`,
  `rightAnglePolytope_disjoint_affineEquiv`, `extremalMatrix_boundary`,
  `ncard_extremePoints_boundary`, `rightAnglePolytope_boundary_affineEquiv`
- `ineqDigraph`, `exists_strict_decreasing_ineqDigraph_iff`, `thm_ones`,
  `ncard_extremePoints_onesVec`, `ex_digraph`

## Formalization Notes

- Lemma `lem-exposed-vertex` (Appendix A.1) omits the hypothesis `x ∈ conv(S)` for `(3) ⇒ (1)`;
  `counterexample_exposed_vertex_without_mem` exhibits the `N = 1` counterexample `S = {0, 1}`,
  `x = 2`, and `tfae_exposed_vertex` proves the repaired equivalence under `x ∈ convexHull ℝ S`.
-/

public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_23605

/-! ### 1. Extremal Tensor and Rank-2 Extremal Matrix -/

section ExtremalTensor

/-- The **extremal tensor** predicate (`def-extten`): `j` selects a vertex of
`rightAnglePolytope a d N hN`. -/
def extremalTensor {n r : ℕ} (a : Fin n → ℝ) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ p, d p + n ≤ N) (j : Fin r → Fin n) : Prop :=
  (∑ p : Fin r, shiftLinearMap (d p) (hN p) (legVertex a (j p))) ∈
    (rightAnglePolytope a d N hN).extremePoints ℝ
theorem extremalTensor_def {n r : ℕ} (a : Fin n → ℝ) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ p, d p + n ≤ N) (j : Fin r → Fin n) :
    extremalTensor a d N hN j =
      ((∑ p : Fin r, shiftLinearMap (d p) (hN p) (legVertex a (j p))) ∈
        (rightAnglePolytope a d N hN).extremePoints ℝ) := by unfold extremalTensor; rfl

/-- The `0`/`1`-valued entry of the extremal tensor (`def-extten`). -/
noncomputable def extremalTensorEntry {n r : ℕ} (a : Fin n → ℝ) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ p, d p + n ≤ N) (j : Fin r → Fin n) : ℕ := by
  classical exact if extremalTensor a d N hN j then 1 else 0
@[simp] theorem extremalTensorEntry_eq_one_iff {n r : ℕ} (a : Fin n → ℝ) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ p, d p + n ≤ N) (j : Fin r → Fin n) :
    extremalTensorEntry a d N hN j = 1 ↔ extremalTensor a d N hN j := by
  classical simp [extremalTensorEntry]
@[simp] theorem extremalTensorEntry_eq_zero_iff {n r : ℕ} (a : Fin n → ℝ) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ p, d p + n ≤ N) (j : Fin r → Fin n) :
    extremalTensorEntry a d N hN j = 0 ↔ ¬ extremalTensor a d N hN j := by
  classical simp [extremalTensorEntry]
theorem extremalTensorEntry_eq_zero_or_one {n r : ℕ} (a : Fin n → ℝ) (d : Fin r → ℕ) (N : ℕ)
    (hN : ∀ p, d p + n ≤ N) (j : Fin r → Fin n) :
    extremalTensorEntry a d N hN j = 0 ∨ extremalTensorEntry a d N hN j = 1 := by
  classical unfold extremalTensorEntry; split_ifs <;> simp

/-- Rank-2 shift vector `![0, d]`. -/
@[expose] def rankTwoShifts (d : ℕ) : Fin 2 → ℕ := ![0, d]
theorem rankTwoShifts_def (d : ℕ) : rankTwoShifts d = ![0, d] := rfl
@[simp] theorem rankTwoShifts_zero (d : ℕ) : rankTwoShifts d 0 = 0 := rfl
@[simp] theorem rankTwoShifts_one (d : ℕ) : rankTwoShifts d 1 = d := rfl
/-- Coordinate bound for the rank-2 shifts `![0, d]` in dimension `n + d`. -/
theorem rankTwoShifts_bound (n d : ℕ) : ∀ p : Fin 2, rankTwoShifts d p + n ≤ n + d := by
  intro p; fin_cases p <;> simp [rankTwoShifts]; omega

/-- The `i`-th vertex of the unshifted summand `shift^0(rasimp(a))` in `ℝ^(n + d)`. -/
noncomputable def firstLegVertex {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin (n + d)) :=
  shiftLinearMap 0 (by omega : 0 + n ≤ n + d) (legVertex a i)
theorem firstLegVertex_def {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i : Fin n) :
    firstLegVertex a d i = shiftLinearMap 0 (by omega : 0 + n ≤ n + d) (legVertex a i) := by
  unfold firstLegVertex; rfl
@[simp] theorem firstLegVertex_apply {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i : Fin n)
    (c : Fin (n + d)) :
    firstLegVertex a d i c =
      if hc : c.val < n then (if c.val ≤ i.val then a ⟨c.val, hc⟩ else 0) else 0 := by
  rw [firstLegVertex_def, shiftLinearMap_apply]
  by_cases hc : c.val < n
  · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩, dite_eq_left hc, legVertex_apply]; rfl
  · rw [dite_eq_right (fun h ↦ hc (by omega)), dite_eq_right hc]
theorem firstLegVertex_apply_fin {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i k : Fin n) :
    firstLegVertex a d i ⟨k.val, by omega⟩ = if k ≤ i then a k else 0 := by
  rw [firstLegVertex_apply, dite_eq_left k.isLt]; rfl
theorem firstLegVertex_apply_ge {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i : Fin n)
    {c : Fin (n + d)} (hc : n ≤ c.val) : firstLegVertex a d i c = 0 := by simp [Nat.not_lt.mpr hc]

/-- The `j`-th vertex of the shifted summand `shift^d(rasimp(a))` in `ℝ^(n + d)`. -/
noncomputable def secondLegVertex {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (j : Fin n) :
    EuclideanSpace ℝ (Fin (n + d)) :=
  shiftLinearMap d (by omega : d + n ≤ n + d) (legVertex a j)
theorem secondLegVertex_def {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (j : Fin n) :
    secondLegVertex a d j = shiftLinearMap d (by omega : d + n ≤ n + d) (legVertex a j) := by
  unfold secondLegVertex; rfl
@[simp] theorem secondLegVertex_apply {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (j : Fin n)
    (c : Fin (n + d)) :
    secondLegVertex a d j c =
      if hc : d ≤ c.val then (if c.val - d ≤ j.val then a ⟨c.val - d, by omega⟩ else 0) else 0 :=
  by
  rw [secondLegVertex_def, shiftLinearMap_apply]
  by_cases hc : d ≤ c.val
  · rw [dite_eq_left ⟨hc, by omega⟩, dite_eq_left hc, legVertex_apply]; rfl
  · rw [dite_eq_right (fun h ↦ hc h.1), dite_eq_right hc]
theorem secondLegVertex_apply_add {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (j k : Fin n) :
    secondLegVertex a d j ⟨d + k.val, by omega⟩ = if k ≤ j then a k else 0 := by
  rw [secondLegVertex_apply, dite_eq_left (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]; rfl
theorem secondLegVertex_apply_lt {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (j : Fin n)
    {c : Fin (n + d)} (hc : c.val < d) : secondLegVertex a d j c = 0 := by simp [Nat.not_le.mpr hc]

/-- Rank-2 right-angle polytope as a binary Minkowski sum. -/
theorem rightAnglePolytope_rankTwo_eq_add {n : ℕ} (a : Fin n → ℝ) (d : ℕ) :
    rightAnglePolytope a (rankTwoShifts d) (n + d) (rankTwoShifts_bound n d) =
      shiftLinearMap 0 (by omega : 0 + n ≤ n + d) '' rightAngleSimplex a +
        shiftLinearMap d (by omega : d + n ≤ n + d) '' rightAngleSimplex a := by
  rw [rightAnglePolytope_def, Fin.sum_univ_two]; rfl

/-- The rank-2 **extremal matrix** predicate (`def-extten`): `(i, j)` selects an extreme point of
`RA(a; 0, d)`. -/
def extremalMatrix {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) : Prop :=
  (firstLegVertex a d i + secondLegVertex a d j) ∈
    (rightAnglePolytope a (rankTwoShifts d) (n + d) (rankTwoShifts_bound n d)).extremePoints ℝ
theorem extremalMatrix_def {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) :
    extremalMatrix a d i j =
      ((firstLegVertex a d i + secondLegVertex a d j) ∈
        (rightAnglePolytope a (rankTwoShifts d) (n + d) (rankTwoShifts_bound n d)).extremePoints
          ℝ) := by unfold extremalMatrix; rfl
theorem extremalMatrix_iff_extremalTensor {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) :
    extremalMatrix a d i j ↔
      extremalTensor a (rankTwoShifts d) (n + d) (rankTwoShifts_bound n d) ![i, j] := by
  rw [extremalMatrix_def, extremalTensor_def, Fin.sum_univ_two, firstLegVertex_def,
    secondLegVertex_def]; rfl

/-- The `0`/`1`-valued entry of the rank-2 extremal matrix (`def-extten`). -/
noncomputable def extremalMatrixEntry {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) : ℕ := by
  classical exact if extremalMatrix a d i j then 1 else 0
@[simp] theorem extremalMatrixEntry_eq_one_iff {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) :
    extremalMatrixEntry a d i j = 1 ↔ extremalMatrix a d i j := by
  classical simp [extremalMatrixEntry]
@[simp] theorem extremalMatrixEntry_eq_zero_iff {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) :
    extremalMatrixEntry a d i j = 0 ↔ ¬ extremalMatrix a d i j := by
  classical simp [extremalMatrixEntry]
theorem extremalMatrixEntry_eq_extremalTensorEntry {n : ℕ} (a : Fin n → ℝ) (d : ℕ) (i j : Fin n) :
    extremalMatrixEntry a d i j =
      extremalTensorEntry a (rankTwoShifts d) (n + d) (rankTwoShifts_bound n d) ![i, j] := by
  classical simp only [extremalMatrixEntry, extremalTensorEntry, extremalMatrix_iff_extremalTensor]

end ExtremalTensor

/-! ### 2. Appendix A.1: The Vertex Criterion -/

section VertexCriterion

/-- Repaired Lemma `lem-exposed-vertex`: for `x ∈ convexHull ℝ S`, `x` is extreme iff
`x ∈ S` and `x ∉ convexHull ℝ (S \ {x})` iff some linear functional strictly maximizes on `S`
at `x`. -/
theorem tfae_exposed_vertex {N : ℕ} {S : Finset (EuclideanSpace ℝ (Fin N))}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin N)))) :
    [ x ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin N)))).extremePoints ℝ,
      x ∈ (S : Set (EuclideanSpace ℝ (Fin N))) ∧
        x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin N))) \ {x}),
      ∃ φ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ, ∀ y ∈ S, y ≠ x → φ y < φ x ].TFAE :=
  Convex.tfae_mem_extremePoints_convexHull_finset hx

/-- Erratum #1 counterexample to Lemma `lem-exposed-vertex` without `x ∈ conv(S)`: at `N = 1`,
`S = {0, 1}`, `x = 2`, and `φ = id` (coordinate `0`) satisfy `(3)` strictly while `x ∉ conv(S)` and
`x` is not a vertex of `conv(S)`. -/
theorem counterexample_exposed_vertex_without_mem :
    let S : Finset (EuclideanSpace ℝ (Fin 1)) :=
      {WithLp.toLp 2 (![0] : Fin 1 → ℝ), WithLp.toLp 2 (![1] : Fin 1 → ℝ)}
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (![2] : Fin 1 → ℝ)
    let φ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    S.Nonempty ∧ (∀ y ∈ S, y ≠ x → φ y < φ x) ∧
      x ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1))) ∧
      x ∉ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1)))).extremePoints ℝ := by
  intro S x φ
  have hφ : ∀ v : EuclideanSpace ℝ (Fin 1), φ v = v 0 := fun _ ↦ rfl
  have hS : ∀ y ∈ S, y = WithLp.toLp 2 (![0] : Fin 1 → ℝ) ∨ y = WithLp.toLp 2 (![1] : Fin 1 → ℝ) :=
    fun y hy ↦ by simpa [S] using hy
  have hmax : ∀ y ∈ S, y ≠ x → φ y < φ x := fun y hy _ ↦ by
    rcases hS y hy with rfl | rfl <;> (simp only [hφ, x, Matrix.cons_val_zero]; norm_num)
  have hxnot : x ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1))) := fun hx ↦ by
    have hle : φ x ≤ 1 := convexHull_min (fun y hy ↦ by
      rcases hS y hy with rfl | rfl <;>
        (simp only [Set.mem_preimage, Set.mem_Iic, hφ, Matrix.cons_val_zero]; norm_num))
      ((convex_Iic (1 : ℝ)).linear_preimage φ) hx
    have hx2 : φ x = 2 := by simp [hφ, x]
    linarith
  exact ⟨⟨WithLp.toLp 2 (![0] : Fin 1 → ℝ), by simp [S]⟩, hmax, hxnot,
    fun hext ↦ hxnot (extremePoints_subset hext)⟩

/-- Lemma `lem-vertexdecomp`(1): extremality of a Minkowski sum of finite convex hulls is
characterized by a single linear functional uniquely maximizing on each summand. -/
theorem mem_extremePoints_sum_iff_unique_max {r N : ℕ}
    {V : Fin r → Finset (EuclideanSpace ℝ (Fin N))} {x : Fin r → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ p : Fin r, x p ∈ convexHull ℝ (V p : Set (EuclideanSpace ℝ (Fin N)))) :
    (∑ p : Fin r, x p) ∈
        (∑ p : Fin r, convexHull ℝ (V p : Set (EuclideanSpace ℝ (Fin N)))).extremePoints ℝ ↔
      ∃ φ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ,
        ∀ p : Fin r, ∀ y ∈ convexHull ℝ (V p : Set (EuclideanSpace ℝ (Fin N))),
          y ≠ x p → φ y < φ (x p) := by
  simpa using Convex.sum_mem_extremePoints_sum_iff (s := Finset.univ) (V := V) (x := x)
    (fun p _ ↦ hx p)

/-- Lemma `lem-vertexdecomp`(2): uniqueness of Minkowski-sum decomposition at an extreme point. -/
theorem eq_of_sum_eq_of_mem_extremePoints_sum {r N : ℕ}
    {P : Fin r → Set (EuclideanSpace ℝ (Fin N))} {x x' : Fin r → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ p : Fin r, x p ∈ P p) (hx' : ∀ p : Fin r, x' p ∈ P p)
    (hsum : (∑ p : Fin r, x p) ∈ (∑ p : Fin r, P p).extremePoints ℝ)
    (heq : ∑ p : Fin r, x' p = ∑ p : Fin r, x p) : ∀ p : Fin r, x' p = x p := fun p ↦
  Convex.eq_of_sum_eq_of_mem_extremePoints_sum (s := Finset.univ) (P := P)
    (fun q _ ↦ hx q) (fun q _ ↦ hx' q) hsum heq p (Finset.mem_univ p)

/-- Whenever `a k ≠ 0` for all `k > 0`, the leg vertices `legVertex a` are pairwise distinct. -/
theorem injective_legVertex {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < k.val → a k ≠ 0) :
    Function.Injective (legVertex a) := fun i j hij ↦ by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hij
    simp only [legVertex_apply, le_rfl, ite_true, hlt.not_ge, ite_false] at hcoord
    exact ha j (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) hcoord.symm
  · have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hij
    simp only [legVertex_apply, le_rfl, ite_true, hlt.not_ge, ite_false] at hcoord
    exact ha i (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) hcoord

private lemma shiftLinearMap_image_rightAngleSimplex {n N : ℕ} (a : Fin n → ℝ) (d : ℕ)
    (hN : d + n ≤ N) :
    shiftLinearMap d hN '' rightAngleSimplex a =
      convexHull ℝ
        ((Finset.univ.image fun k : Fin n ↦ shiftLinearMap d hN (legVertex a k) :
          Finset (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N))) := by
  rw [rightAngleSimplex_def, (shiftLinearMap d hN).image_convexHull]
  congr 1; ext z; simp [Set.mem_image, Set.mem_range]

/-- Equation `eq:no-support-functions`: `extremalTensor a d N hN j` holds iff some linear
functional strictly maximizes over each shifted right-angle simplex at `j p`. -/
theorem extremalTensor_iff_exists_linearMap {n r : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < k.val → a k ≠ 0) (d : Fin r → ℕ) (N : ℕ) (hN : ∀ p, d p + n ≤ N)
    (j : Fin r → Fin n) :
    extremalTensor a d N hN j ↔
      ∃ φ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ,
        ∀ p : Fin r, ∀ k : Fin n, k ≠ j p →
          φ (shiftLinearMap (d p) (hN p) (legVertex a k)) <
            φ (shiftLinearMap (d p) (hN p) (legVertex a (j p))) := by
  classical
  let V : Fin r → Finset (EuclideanSpace ℝ (Fin N)) :=
    fun p ↦ Finset.univ.image fun k : Fin n ↦ shiftLinearMap (d p) (hN p) (legVertex a k)
  have hpoly : rightAnglePolytope a d N hN =
      ∑ p : Fin r, convexHull ℝ (V p : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [rightAnglePolytope_def]
    exact Finset.sum_congr rfl fun p _ ↦ shiftLinearMap_image_rightAngleSimplex a (d p) (hN p)
  have hx : ∀ p : Fin r, shiftLinearMap (d p) (hN p) (legVertex a (j p)) ∈
      convexHull ℝ (V p : Set (EuclideanSpace ℝ (Fin N))) := fun p ↦
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  rw [extremalTensor_def, hpoly,
    Convex.sum_mem_extremePoints_sum_iff_mem_finset (s := Finset.univ) (V := V) (fun p _ ↦ hx p)]
  refine ⟨fun ⟨_, φ, hφ⟩ ↦ ⟨φ, fun p k hne ↦ hφ p (Finset.mem_univ p) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      fun heq ↦ hne (injective_legVertex ha (injective_shiftLinearMap (d p) (hN p) heq))⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨fun p _ ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      φ, fun p _ y hy hne ↦ by
        rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩; exact hφ p k fun hk ↦ hne (hk ▸ rfl)⟩⟩

/-- Linear-functional characterization of the rank-2 extremal matrix (`eq:no-support-functions`).
-/
theorem extremalMatrix_iff_exists_linearMap {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < k.val → a k ≠ 0) (d : ℕ) (i j : Fin n) :
    extremalMatrix a d i j ↔
      ∃ φ : EuclideanSpace ℝ (Fin (n + d)) →ₗ[ℝ] ℝ,
        (∀ i' : Fin n, i' ≠ i → φ (firstLegVertex a d i') < φ (firstLegVertex a d i)) ∧
        (∀ j' : Fin n, j' ≠ j → φ (secondLegVertex a d j') < φ (secondLegVertex a d j)) := by
  rw [extremalMatrix_iff_extremalTensor, extremalTensor_iff_exists_linearMap ha]
  refine exists_congr fun φ ↦ ?_
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, firstLegVertex_def,
    secondLegVertex_def]; rfl

/-- Linear functional on `EuclideanSpace ℝ (Fin N)` induced by coordinate weights `w : Fin N → ℝ`.
-/
noncomputable def weightLinearMap {N : ℕ} (w : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ where
  toFun x := ∑ c : Fin N, w c * x c
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem weightLinearMap_apply {N : ℕ} (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    weightLinearMap w x = ∑ c : Fin N, w c * x c := by unfold weightLinearMap; rfl

theorem linearMap_eq_weightLinearMap {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ) :
    φ = weightLinearMap (fun c : Fin N ↦ φ (EuclideanSpace.single c 1)) := by
  ext x
  have hx : x = ∑ c : Fin N, x c • EuclideanSpace.single c (1 : ℝ) := by
    ext k; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq]; simp
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, weightLinearMap_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem weightLinearMap_firstLegVertex {n d : ℕ} (w : Fin (n + d) → ℝ) (a : Fin n → ℝ)
    (i : Fin n) :
    weightLinearMap w (firstLegVertex a d i) = ∑ k ∈ Finset.Iic i, w ⟨k.val, by omega⟩ * a k := by
  rw [weightLinearMap_apply, Fin.sum_univ_add]
  have hzero : ∑ k : Fin d, w (Fin.natAdd n k) * firstLegVertex a d i (Fin.natAdd n k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [firstLegVertex_apply_ge a d i (by simp), mul_zero]
  rw [hzero, add_zero]
  calc ∑ k : Fin n, w (Fin.castAdd d k) * firstLegVertex a d i (Fin.castAdd d k)
      = ∑ k : Fin n, if k ≤ i then w ⟨k.val, by omega⟩ * a k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            change w ⟨k.val, by omega⟩ * firstLegVertex a d i ⟨k.val, by omega⟩ = _
            rw [firstLegVertex_apply_fin]; split_ifs <;> simp
    _ = ∑ k ∈ Finset.Iic i, w ⟨k.val, by omega⟩ * a k := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1; ext k; simp [Finset.mem_Iic]

theorem weightLinearMap_secondLegVertex {n d : ℕ} (w : Fin (n + d) → ℝ) (a : Fin n → ℝ)
    (j : Fin n) :
    weightLinearMap w (secondLegVertex a d j) =
      ∑ k ∈ Finset.Iic j, w ⟨d + k.val, by omega⟩ * a k := by
  rw [weightLinearMap_apply]
  let e : Fin (d + n) ≃ Fin (n + d) := finCongr (Nat.add_comm d n)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have hzero : ∑ k : Fin d, w (e (Fin.castAdd n k)) *
      secondLegVertex a d j (e (Fin.castAdd n k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [secondLegVertex_apply_lt a d j (by simp [e]), mul_zero]
  rw [hzero, zero_add]
  calc ∑ k : Fin n, w (e (Fin.natAdd d k)) * secondLegVertex a d j (e (Fin.natAdd d k))
      = ∑ k : Fin n, if k ≤ j then w ⟨d + k.val, by omega⟩ * a k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            have he : e (Fin.natAdd d k) = ⟨d + k.val, by omega⟩ :=
              Fin.ext (by simp [e, Nat.add_comm])
            rw [he, secondLegVertex_apply_add]; split_ifs <;> simp
    _ = ∑ k ∈ Finset.Iic j, w ⟨d + k.val, by omega⟩ * a k := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1; ext k; simp [Finset.mem_Iic]

/-- Coordinate-functional characterization of `extremalMatrix a d i j` (`eq:no-support-functions`):
existence of coordinate weights `φ : Fin (n + d) → ℝ` strictly maximizing both partial sums at `i`
and `j`. -/
theorem extremalMatrix_iff_exists_weights {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < k.val → a k ≠ 0) (d : ℕ) (i j : Fin n) :
    extremalMatrix a d i j ↔
      ∃ φ : Fin (n + d) → ℝ,
        (∀ i' : Fin n, i' ≠ i →
          ∑ k ∈ Finset.Iic i', φ ⟨k.val, by omega⟩ * a k <
            ∑ k ∈ Finset.Iic i, φ ⟨k.val, by omega⟩ * a k) ∧
        (∀ j' : Fin n, j' ≠ j →
          ∑ k ∈ Finset.Iic j', φ ⟨d + k.val, by omega⟩ * a k <
            ∑ k ∈ Finset.Iic j, φ ⟨d + k.val, by omega⟩ * a k) := by
  rw [extremalMatrix_iff_exists_linearMap ha]
  refine ⟨fun ⟨φ, h1, h2⟩ ↦ ?_, fun ⟨w, h1, h2⟩ ↦ ⟨weightLinearMap w, ?_, ?_⟩⟩
  · let w : Fin (n + d) → ℝ := fun c ↦ φ (EuclideanSpace.single c 1)
    have hφw : φ = weightLinearMap w := linearMap_eq_weightLinearMap φ
    refine ⟨w, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
    · rw [← weightLinearMap_firstLegVertex w a i', ← weightLinearMap_firstLegVertex w a i, ← hφw]
      exact h1 i' hi'
    · rw [← weightLinearMap_secondLegVertex w a j', ← weightLinearMap_secondLegVertex w a j, ← hφw]
      exact h2 j' hj'
  · intro i' hi'; rw [weightLinearMap_firstLegVertex, weightLinearMap_firstLegVertex]
    exact h1 i' hi'
  · intro j' hj'; rw [weightLinearMap_secondLegVertex, weightLinearMap_secondLegVertex]
    exact h2 j' hj'

/-- Distinct pairs `(i, j)` yielding extreme points of `RA(a; 0, d)` give distinct points. -/
theorem extremalMatrix_vertex_inj {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < k.val → a k ≠ 0) (d : ℕ) {i₁ j₁ i₂ j₂ : Fin n}
    (h1 : extremalMatrix a d i₁ j₁)
    (heq : firstLegVertex a d i₁ + secondLegVertex a d j₁ =
      firstLegVertex a d i₂ + secondLegVertex a d j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  rw [extremalMatrix_def, rightAnglePolytope_rankTwo_eq_add] at h1
  have hmem1 : ∀ k : Fin n, firstLegVertex a d k ∈
      shiftLinearMap 0 (by omega : 0 + n ≤ n + d) '' rightAngleSimplex a := fun k ↦
    ⟨legVertex a k, subset_convexHull ℝ _ ⟨k, rfl⟩, rfl⟩
  have hmem2 : ∀ k : Fin n, secondLegVertex a d k ∈
      shiftLinearMap d (by omega : d + n ≤ n + d) '' rightAngleSimplex a := fun k ↦
    ⟨legVertex a k, subset_convexHull ℝ _ ⟨k, rfl⟩, rfl⟩
  obtain ⟨hi, hj⟩ := Convex.eq_of_add_eq_of_mem_extremePoints_add
    (hmem1 i₁) (hmem2 j₁) (hmem1 i₂) (hmem2 j₂) h1 heq.symm
  rw [firstLegVertex_def, firstLegVertex_def] at hi
  rw [secondLegVertex_def, secondLegVertex_def] at hj
  exact ⟨(injective_legVertex ha (injective_shiftLinearMap 0 _ hi)).symm,
    (injective_legVertex ha (injective_shiftLinearMap d _ hj)).symm⟩

/-- Extreme points of `RA(a; 0, d)` are precisely the images of pairs `(i, j)` with
`extremalMatrix a d i j`. -/
theorem extremePoints_rightAnglePolytope_rankTwo_eq_image {n : ℕ} (a : Fin n → ℝ) (d : ℕ) :
    (rightAnglePolytope a (rankTwoShifts d) (n + d) (rankTwoShifts_bound n d)).extremePoints ℝ =
      (fun p : Fin n × Fin n ↦ firstLegVertex a d p.1 + secondLegVertex a d p.2) ''
        {p : Fin n × Fin n | extremalMatrix a d p.1 p.2} := by
  classical
  ext x; refine ⟨fun hx ↦ ?_, fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp⟩
  let V : Fin 2 → Finset (EuclideanSpace ℝ (Fin (n + d))) := fun p ↦
    Finset.univ.image fun k : Fin n ↦
      shiftLinearMap (rankTwoShifts d p) (rankTwoShifts_bound n d p) (legVertex a k)
  have hpoly : rightAnglePolytope a (rankTwoShifts d) (n + d) (rankTwoShifts_bound n d) =
      convexHull ℝ ((V 0 + V 1 : Finset (EuclideanSpace ℝ (Fin (n + d)))) :
        Set (EuclideanSpace ℝ (Fin (n + d)))) := by
    rw [Finset.coe_add, convexHull_add, rightAnglePolytope_rankTwo_eq_add]
    congr 1
    · exact shiftLinearMap_image_rightAngleSimplex a 0 (by omega : 0 + n ≤ n + d)
    · exact shiftLinearMap_image_rightAngleSimplex a d (by omega : d + n ≤ n + d)
  rcases Finset.mem_add.mp (Finset.mem_coe.mp (extremePoints_convexHull_subset (hpoly ▸ hx))) with
    ⟨_, hu, _, hv, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩; rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
  exact ⟨(i, j), hx, rfl⟩

/-- The number of extreme points of `RA(a; 0, d)` equals the number of `1`-entries in the extremal
matrix. -/
theorem ncard_extremePoints_rightAnglePolytope_rankTwo {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < k.val → a k ≠ 0) (d : ℕ) :
    ((rightAnglePolytope a (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard =
      ({p : Fin n × Fin n | extremalMatrix a d p.1 p.2}).ncard := by
  rw [extremePoints_rightAnglePolytope_rankTwo_eq_image]
  refine Set.InjOn.ncard_image fun ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ _ heq ↦ ?_
  obtain ⟨rfl, rfl⟩ := extremalMatrix_vertex_inj ha d h1 heq; rfl

end VertexCriterion

/-! ### 3. Section 9.1 and Appendix A.2: The Three Regimes -/

section ThreeRegimes

private lemma exists_weights_strict_max_legVertex {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < a k) (i : Fin n) :
    ∃ w : Fin n → ℝ, ∀ k : Fin n, k ≠ i →
      ∑ c ∈ Finset.Iic k, w c * a c < ∑ c ∈ Finset.Iic i, w c * a c := by
  refine ⟨fun c ↦ if c ≤ i then 1 else -1, fun k hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hlt.le)]
    have hpos : 0 < ∑ c ∈ Finset.Iic i \ Finset.Iic k, (if c ≤ i then 1 else -1) * a c :=
      Finset.sum_pos (fun c hc ↦ by
        simp only [Finset.mem_Iic.mp (Finset.mem_sdiff.mp hc).1, ite_true, one_mul]; exact ha c)
        ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl,
          fun h ↦ hlt.not_ge (Finset.mem_Iic.mp h)⟩⟩
    linarith
  · rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hlt.le)]
    have hneg : ∑ c ∈ Finset.Iic k \ Finset.Iic i, (if c ≤ i then 1 else -1) * a c < 0 :=
      Finset.sum_neg (fun c hc ↦ by
        have hnot : ¬ c ≤ i := fun hle ↦ (Finset.mem_sdiff.mp hc).2 (Finset.mem_Iic.mpr hle)
        simp only [hnot, ite_false, neg_mul, one_mul, Left.neg_neg_iff]; exact ha c)
        ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl,
          fun h ↦ hlt.not_ge (Finset.mem_Iic.mp h)⟩⟩
    linarith

/-- Proposition `prop-regimes-tie` (part 1): at `d = 0`, `RA(a; 0, 0) = 2 • rasimp(a)`. -/
theorem rightAnglePolytope_tie_eq_two_smul {n : ℕ} (a : Fin n → ℝ) :
    rightAnglePolytope a (rankTwoShifts 0) (n + 0) (rankTwoShifts_bound n 0) =
      (2 : ℝ) • rightAngleSimplex a := by
  rw [rightAnglePolytope_rankTwo_eq_add, shiftLinearMap_zero, LinearMap.id_coe, Set.image_id]
  have hadd := (convex_convexHull ℝ (Set.range (legVertex a))).add_smul
    (p := (1 : ℝ)) (q := (1 : ℝ)) (by norm_num) (by norm_num)
  simpa [rightAngleSimplex_def, one_smul, one_add_one_eq_two] using hadd.symm

/-- Proposition `prop-regimes-tie` (part 2): at `d = 0`, `extremalMatrix a 0` is the `n × n`
identity matrix (`extremalMatrix a 0 i j ↔ i = j`). -/
theorem extremalMatrix_tie_iff {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k : Fin n, 0 < a k) (i j : Fin n) :
    extremalMatrix a 0 i j ↔ i = j := by
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ (ha k).ne')]
  refine ⟨fun ⟨φ, h1, h2⟩ ↦ by_contra fun hne ↦ ?_, ?_⟩
  · have heq : ∀ r : Fin n, ∑ k ∈ Finset.Iic r, φ ⟨0 + k.val, by omega⟩ * a k =
        ∑ k ∈ Finset.Iic r, φ ⟨k.val, by omega⟩ * a k := fun _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp
    have hlt2 := h2 i hne; rw [heq i, heq j] at hlt2; linarith [h1 j (Ne.symm hne)]
  · rintro rfl; obtain ⟨w, hw⟩ := exists_weights_strict_max_legVertex ha i
    refine ⟨w, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩ <;> simpa using hw _ ‹_›

/-- Proposition `prop-regimes-disjoint` (part 1): for `n ≤ d`, every pair `(i, j)` gives an
extreme point of `RA(a; 0, d)`. -/
theorem extremalMatrix_disjoint {n d : ℕ} (hd : n ≤ d) {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < a k) (i j : Fin n) : extremalMatrix a d i j := by
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ (ha k).ne')]
  obtain ⟨w₁, hw₁⟩ := exists_weights_strict_max_legVertex ha i
  obtain ⟨w₂, hw₂⟩ := exists_weights_strict_max_legVertex ha j
  let φ : Fin (n + d) → ℝ := fun c ↦
    if h1 : c.val < n then w₁ ⟨c.val, h1⟩
    else if h2 : d ≤ c.val then w₂ ⟨c.val - d, by omega⟩ else 0
  refine ⟨φ, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
  · have hsimp : ∀ r : Fin n, ∑ k ∈ Finset.Iic r, φ ⟨k.val, by omega⟩ * a k =
        ∑ k ∈ Finset.Iic r, w₁ k * a k := fun _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp [φ, k.isLt]
    rw [hsimp i', hsimp i]; exact hw₁ i' hi'
  · have hsimp : ∀ r : Fin n, ∑ k ∈ Finset.Iic r, φ ⟨d + k.val, by omega⟩ * a k =
        ∑ k ∈ Finset.Iic r, w₂ k * a k := fun _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      have hnot : ¬ (d + k.val < n) := by omega
      simp [φ, hnot]
    rw [hsimp j', hsimp j]; exact hw₂ j' hj'

/-- Vertex count in the disjoint-windows regime `n ≤ d`: `n ^ 2`. -/
theorem ncard_extremePoints_disjoint {n d : ℕ} (hd : n ≤ d) {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < a k) :
    ((rightAnglePolytope a (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard = n ^ 2 := by
  rw [ncard_extremePoints_rightAnglePolytope_rankTwo (fun k _ ↦ (ha k).ne')]
  have huniv : {p : Fin n × Fin n | extremalMatrix a d p.1 p.2} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p ↦ extremalMatrix_disjoint hd ha p.1 p.2
  rw [huniv, Set.ncard_univ, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, sq]

/-- Coordinate support subspace `{z : ℝ^(n + d) | ∀ c, n ≤ c < d → z c = 0}` for disjoint windows
`n ≤ d`. -/
noncomputable def disjointSupportSubspace (n d : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + d))) where
  carrier := {z | ∀ c : Fin (n + d), n ≤ c.val → c.val < d → z c = 0}
  add_mem' hx hy c hc1 hc2 := by simp [hx c hc1 hc2, hy c hc1 hc2]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hx c hc1 hc2 := by simp [hx c hc1 hc2]

/-- Proposition `prop-regimes-disjoint` (part 2): for `n ≤ d`, the disjoint-support sum map
`(x, y) ↦ shift^0 x + shift^d y` is an affine isomorphism from `ℝ^n × ℝ^n` onto the supported
coordinate subspace carrying `rasimp(a) × rasimp(a)` onto `RA(a; 0, d)`. -/
theorem rightAnglePolytope_disjoint_affineEquiv {n d : ℕ} (hd : n ≤ d) (a : Fin n → ℝ) :
    ∃ e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵃ[ℝ]
        disjointSupportSubspace n d,
      (∀ x y, (e (x, y) : EuclideanSpace ℝ (Fin (n + d))) =
        shiftLinearMap 0 (by omega : 0 + n ≤ n + d) x +
          shiftLinearMap d (by omega : d + n ≤ n + d) y) ∧
      Subtype.val '' (e '' (rightAngleSimplex a ×ˢ rightAngleSimplex a)) =
        rightAnglePolytope a (rankTwoShifts d) (n + d) (rankTwoShifts_bound n d) := by
  let h0 : 0 + n ≤ n + d := by omega
  let h1 : d + n ≤ n + d := by omega
  let f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      disjointSupportSubspace n d :=
    { toFun := fun p ↦ ⟨shiftLinearMap 0 h0 p.1 + shiftLinearMap d h1 p.2, fun c hc1 hc2 ↦ by
        rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply_ge 0 h0 p.1 (by omega),
          shiftLinearMap_apply_lt d h1 p.2 hc2, add_zero]⟩
      map_add' := fun p q ↦ Subtype.ext <| by
        change shiftLinearMap 0 h0 (p.1 + q.1) + shiftLinearMap d h1 (p.2 + q.2) =
          (shiftLinearMap 0 h0 p.1 + shiftLinearMap d h1 p.2) +
            (shiftLinearMap 0 h0 q.1 + shiftLinearMap d h1 q.2)
        simp only [map_add]; abel
      map_smul' := fun r p ↦ Subtype.ext <| by
        change shiftLinearMap 0 h0 (r • p.1) + shiftLinearMap d h1 (r • p.2) =
          r • (shiftLinearMap 0 h0 p.1 + shiftLinearMap d h1 p.2)
        simp only [map_smul, smul_add] }
  let g : disjointSupportSubspace n d →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun z ↦ (WithLp.toLp 2 fun k : Fin n ↦ z.1 ⟨k.val, by omega⟩,
        WithLp.toLp 2 fun k : Fin n ↦ z.1 ⟨d + k.val, by omega⟩)
      map_add' := fun _ _ ↦ by ext k <;> simp
      map_smul' := fun _ _ ↦ by ext k <;> simp }
  have hfg : f.comp g = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨z, hz⟩; apply Subtype.ext; ext c
    change (shiftLinearMap 0 h0 (WithLp.toLp 2 fun k : Fin n ↦ z ⟨k.val, by omega⟩) +
      shiftLinearMap d h1 (WithLp.toLp 2 fun k : Fin n ↦ z ⟨d + k.val, by omega⟩)) c = z c
    rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply, shiftLinearMap_apply]
    by_cases hc1 : c.val < n
    · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩, dite_eq_right (fun h ↦ by omega), add_zero]
      exact congrArg z.ofLp (Fin.ext (by dsimp only; omega))
    · by_cases hc2 : d ≤ c.val
      · rw [dite_eq_right (fun h ↦ hc1 (by omega)), dite_eq_left ⟨hc2, by omega⟩, zero_add]
        exact congrArg z.ofLp (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right (fun h ↦ hc1 (by omega)), dite_eq_right (fun h ↦ hc2 h.1), add_zero]
        exact (hz c (Nat.le_of_not_lt hc1) (Nat.lt_of_not_le hc2)).symm
  have hgf : g.comp f = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext <;> ext k
    · change (shiftLinearMap 0 h0 x + shiftLinearMap d h1 y) ⟨k.val, by omega⟩ = x k
      rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply_lt d h1 y (by dsimp only; omega),
        add_zero, show (⟨k.val, by omega⟩ : Fin (n + d)) = ⟨0 + k.val, by omega⟩ from
          Fin.ext (by simp), shiftLinearMap_apply_add 0 h0 x k]
    · change (shiftLinearMap 0 h0 x + shiftLinearMap d h1 y) ⟨d + k.val, by omega⟩ = y k
      rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply_ge 0 h0 x (by dsimp only; omega),
        zero_add, shiftLinearMap_apply_add d h1 y k]
  refine ⟨(LinearEquiv.ofLinearMap f g hfg hgf).toAffineEquiv, fun _ _ ↦ rfl, ?_⟩
  rw [rightAnglePolytope_rankTwo_eq_add]; ext z
  simp only [Set.mem_image, Set.mem_prod, Set.mem_add, Prod.exists, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨x, y, ⟨hx, hy⟩, hxy⟩, hzw⟩ ↦
      ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (congrArg Subtype.val hxy).trans hzw⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨_, (f (x, y)).2, ⟨x, y, ⟨hx, hy⟩, rfl⟩, h⟩⟩

/-- Every point of `rightAngleSimplex a` has coordinate `0` equal to `a 0` when `1 ≤ n`. -/
theorem rightAngleSimplex_coord_zero {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rightAngleSimplex a) : x ⟨0, hn⟩ = a ⟨0, hn⟩ := by
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | z ⟨0, hn⟩ = a ⟨0, hn⟩} :=
    fun u hu v hv s t _ _ hst ↦ by
      change (s • u + t • v) ⟨0, hn⟩ = a ⟨0, hn⟩
      have hu' : u ⟨0, hn⟩ = a ⟨0, hn⟩ := hu; have hv' : v ⟨0, hn⟩ = a ⟨0, hn⟩ := hv
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        hu', hv']; rw [← add_mul, hst, one_mul]
  refine convexHull_min (fun _ h ↦ ?_) hconv hx; rcases h with ⟨k, rfl⟩
  change legVertex a k ⟨0, hn⟩ = a ⟨0, hn⟩
  rw [legVertex_apply, ite_eq_left (Fin.le_def.mpr (Nat.zero_le k.val))]

/-- Proposition `prop-regimes-boundary` (part 1): at `d = n - 1` (`2 ≤ n`), every pair `(i, j)`
gives an extreme point of `RA(a; 0, n - 1)`. -/
theorem extremalMatrix_boundary {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < a k) (i j : Fin n) : extremalMatrix a (n - 1) i j := by
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ (ha k).ne')]
  obtain ⟨w₁, hw₁⟩ := exists_weights_strict_max_legVertex ha i
  obtain ⟨w₂, hw₂⟩ := exists_weights_strict_max_legVertex ha j
  let φ : Fin (n + (n - 1)) → ℝ := fun c ↦
    if h1 : c.val < n then w₁ ⟨c.val, h1⟩ else w₂ ⟨c.val - (n - 1), by omega⟩
  refine ⟨φ, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
  · have hsimp : ∀ r : Fin n, ∑ k ∈ Finset.Iic r, φ ⟨k.val, by omega⟩ * a k =
        ∑ k ∈ Finset.Iic r, w₁ k * a k := fun _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp [φ, k.isLt]
    rw [hsimp i', hsimp i]; exact hw₁ i' hi'
  · have hdiff : ∀ r : Fin n, (∑ k ∈ Finset.Iic r, φ ⟨(n - 1) + k.val, by omega⟩ * a k) -
        (∑ k ∈ Finset.Iic r, w₂ k * a k) =
        (φ ⟨n - 1, by omega⟩ - w₂ ⟨0, by omega⟩) * a ⟨0, by omega⟩ := fun r ↦ by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun k _ hkne ↦ by
          have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hkne (Fin.ext h0)
          have hnotlt : ¬ ((n - 1) + k.val < n) := by omega
          simp [φ, hnotlt]) (fun hnot ↦ False.elim (hnot (Finset.mem_Iic.mpr (Nat.zero_le r.val))))]
      simp [sub_mul]
    linarith [hdiff j', hdiff j, hw₂ j' hj']

/-- Proposition `prop-regimes-boundary` (part 2): at `d = n - 1` (`2 ≤ n`), `RA(a; 0, n - 1)` has
exactly `n ^ 2` vertices. -/
theorem ncard_extremePoints_boundary {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < a k) :
    ((rightAnglePolytope a (rankTwoShifts (n - 1)) (n + (n - 1))
        (rankTwoShifts_bound n (n - 1))).extremePoints ℝ).ncard = n ^ 2 := by
  rw [ncard_extremePoints_rightAnglePolytope_rankTwo (fun k _ ↦ (ha k).ne')]
  have huniv : {p : Fin n × Fin n | extremalMatrix a (n - 1) p.1 p.2} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p ↦ extremalMatrix_boundary hn ha p.1 p.2
  rw [huniv, Set.ncard_univ, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, sq]

/-- Ambient affine hyperplane `ℝ^n × {y ∈ ℝ^n | y 0 = a 0}` containing
`rightAngleSimplex a ×ˢ rightAngleSimplex a` (`prop-regimes-boundary`). -/
noncomputable def boundaryProductHyperplane {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  AffineSubspace.mk' (0, EuclideanSpace.single ⟨0, hn⟩ (a ⟨0, hn⟩))
    { carrier := {v | v.2 ⟨0, hn⟩ = 0}
      add_mem' := fun {u w} hu hw ↦ by
        have hu' : u.2 ⟨0, hn⟩ = 0 := hu; have hw' : w.2 ⟨0, hn⟩ = 0 := hw
        change (u.2 + w.2) ⟨0, hn⟩ = 0; simp [hu', hw']
      zero_mem' := rfl
      smul_mem' := fun r {u} hu ↦ by
        have hu' : u.2 ⟨0, hn⟩ = 0 := hu
        change (r • u.2) ⟨0, hn⟩ = 0; simp [hu'] }

noncomputable instance instNonemptyBoundaryProductHyperplane {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → ℝ) : Nonempty (boundaryProductHyperplane hn a) :=
  ⟨⟨(0, EuclideanSpace.single ⟨0, hn⟩ (a ⟨0, hn⟩)), AffineSubspace.self_mem_mk' _ _⟩⟩

@[simp] theorem mem_boundaryProductHyperplane_iff {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    p ∈ boundaryProductHyperplane hn a ↔ p.2 ⟨0, hn⟩ = a ⟨0, hn⟩ := by
  unfold boundaryProductHyperplane
  rw [AffineSubspace.mem_mk']
  change (p.2 - EuclideanSpace.single (⟨0, hn⟩ : Fin n) (a ⟨0, hn⟩)) ⟨0, hn⟩ = 0 ↔ _
  simp [sub_eq_zero]

theorem rightAngleSimplex_prod_subset_boundaryProductHyperplane {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → ℝ) :
    rightAngleSimplex a ×ˢ rightAngleSimplex a ⊆ (boundaryProductHyperplane hn a : Set _) :=
  fun _ hp ↦ (mem_boundaryProductHyperplane_iff hn a _).mpr (rightAngleSimplex_coord_zero hn hp.2)

/-- Proposition `prop-regimes-boundary` (part 3): at `d = n - 1` (`2 ≤ n`), on the ambient affine
hyperplane `boundaryProductHyperplane` containing `rasimp(a) × rasimp(a)`, subtracting the
constant coordinate `a 0 · e_{n - 1}` of the shifted summand yields an explicit affine isomorphism
`e : boundaryProductHyperplane ≃ᵃ[ℝ] ℝ^(n + (n - 1))` agreeing with
`(x, y) ↦ shift^0 x + shift^(n - 1) y` and carrying `rasimp(a) × rasimp(a)` onto
`RA(a; 0, n - 1)`. -/
theorem rightAnglePolytope_boundary_affineEquiv {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    ∃ e : boundaryProductHyperplane (by omega : 1 ≤ n) a ≃ᵃ[ℝ]
        EuclideanSpace ℝ (Fin (n + (n - 1))),
      (∀ p : boundaryProductHyperplane (by omega : 1 ≤ n) a, e p =
        shiftLinearMap 0 (by omega : 0 + n ≤ n + (n - 1)) p.1.1 +
          shiftLinearMap (n - 1) (by omega : (n - 1) + n ≤ n + (n - 1)) p.1.2) ∧
      e '' {p : boundaryProductHyperplane (by omega : 1 ≤ n) a |
          p.1 ∈ rightAngleSimplex a ×ˢ rightAngleSimplex a} =
        rightAnglePolytope a (rankTwoShifts (n - 1)) (n + (n - 1))
          (rankTwoShifts_bound n (n - 1)) := by
  let h0 : 0 + n ≤ n + (n - 1) := by omega
  let h1 : (n - 1) + n ≤ n + (n - 1) := by omega
  let hn1 : 1 ≤ n := by omega
  let S := boundaryProductHyperplane hn1 a
  have hdir : ∀ v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      v ∈ S.direction ↔ v.2 ⟨0, hn1⟩ = 0 := fun v ↦ by
    change v ∈ (AffineSubspace.mk' _ _).direction ↔ _
    rw [AffineSubspace.direction_mk']; rfl
  let L : S.direction →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + (n - 1))) :=
    { toFun := fun v ↦ shiftLinearMap 0 h0 v.1.1 + shiftLinearMap (n - 1) h1 v.1.2
      map_add' := fun u v ↦ by
        change shiftLinearMap 0 h0 (u.1.1 + v.1.1) + shiftLinearMap (n - 1) h1 (u.1.2 + v.1.2) =
          (shiftLinearMap 0 h0 u.1.1 + shiftLinearMap (n - 1) h1 u.1.2) +
            (shiftLinearMap 0 h0 v.1.1 + shiftLinearMap (n - 1) h1 v.1.2)
        simp only [map_add]; abel
      map_smul' := fun r v ↦ by
        change shiftLinearMap 0 h0 (r • v.1.1) + shiftLinearMap (n - 1) h1 (r • v.1.2) =
          r • (shiftLinearMap 0 h0 v.1.1 + shiftLinearMap (n - 1) h1 v.1.2)
        simp only [map_smul, smul_add] }
  let LInv : EuclideanSpace ℝ (Fin (n + (n - 1))) →ₗ[ℝ] S.direction :=
    { toFun := fun z ↦
        ⟨(WithLp.toLp 2 fun k : Fin n ↦ z ⟨k.val, by omega⟩,
          WithLp.toLp 2 fun k : Fin n ↦
            if k.val = 0 then 0 else z ⟨(n - 1) + k.val, by omega⟩),
          (hdir _).mpr (by simp)⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext <| Prod.ext (by ext k; simp)
        (by ext k; by_cases hk : k.val = 0 <;> simp [hk])
      map_smul' := fun r z ↦ Subtype.ext <| Prod.ext (by ext k; simp)
        (by ext k; by_cases hk : k.val = 0 <;> simp [hk]) }
  have hLL : L.comp LInv = LinearMap.id := by
    apply LinearMap.ext; intro z; ext c
    change (shiftLinearMap 0 h0 (LInv z).1.1 + shiftLinearMap (n - 1) h1 (LInv z).1.2) c = z c
    rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply, shiftLinearMap_apply]
    by_cases hc : c.val < n
    · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩]
      by_cases hcn : c.val = n - 1
      · rw [dite_eq_left ⟨by omega, by omega⟩]
        have h0' : (LInv z).1.2 ⟨c.val - (n - 1), by omega⟩ = 0 := by
          change (if c.val - (n - 1) = 0 then (0 : ℝ) else _) = 0; simp [by omega]
        rw [h0', add_zero]; exact congrArg z.ofLp (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right (fun h ↦ by omega), add_zero]
        exact congrArg z.ofLp (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right (fun h ↦ hc (by omega)), zero_add, dite_eq_left ⟨by omega, by omega⟩]
      have hne : c.val - (n - 1) ≠ 0 := by omega
      change (if c.val - (n - 1) = 0 then (0 : ℝ) else z ⟨(n - 1) + (c.val - (n - 1)), _⟩) = z c
      rw [ite_eq_right hne]; exact congrArg z.ofLp (Fin.ext (by dsimp only; omega))
  have hLInvL : LInv.comp L = LinearMap.id := by
    apply LinearMap.ext; intro v; apply Subtype.ext; apply Prod.ext <;> ext k
    · change (shiftLinearMap 0 h0 v.1.1 + shiftLinearMap (n - 1) h1 v.1.2)
        ⟨k.val, by omega⟩ = v.1.1 k
      rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply 0 h0,
        dite_eq_left ⟨Nat.zero_le _, by dsimp only; omega⟩, shiftLinearMap_apply (n - 1) h1]
      have hv0 : v.1.2 ⟨0, hn1⟩ = 0 := (hdir v.1).mp v.2
      by_cases hk : k.val = n - 1
      · rw [dite_eq_left ⟨by dsimp only; omega, by dsimp only; omega⟩]
        have hzero : v.1.2 ⟨k.val - (n - 1), by omega⟩ = 0 := by
          convert hv0 using 2; exact Fin.ext (by dsimp only; omega)
        rw [hzero, add_zero]; exact congrArg v.1.1.ofLp (Fin.ext (by simp))
      · rw [dite_eq_right (fun h ↦ by dsimp only at h; omega), add_zero]
        exact congrArg v.1.1.ofLp (Fin.ext (by simp))
    · change (if k.val = 0 then (0 : ℝ) else
        (shiftLinearMap 0 h0 v.1.1 + shiftLinearMap (n - 1) h1 v.1.2)
          ⟨(n - 1) + k.val, by omega⟩) = v.1.2 k
      split_ifs with hk0
      · exact ((hdir v.1).mp v.2).symm.trans (congrArg v.1.2.ofLp (Fin.ext hk0.symm))
      · rw [WithLp.ofLp_add, Pi.add_apply,
          shiftLinearMap_apply_ge 0 h0 v.1.1 (by dsimp only; omega),
          zero_add, shiftLinearMap_apply_add (n - 1) h1 v.1.2 k]
  let invF : EuclideanSpace ℝ (Fin (n + (n - 1))) → S := fun z ↦
    ⟨(WithLp.toLp 2 fun k : Fin n ↦
        if k.val = n - 1 then z ⟨n - 1, by omega⟩ - a ⟨0, hn1⟩ else z ⟨k.val, by omega⟩,
      WithLp.toLp 2 fun k : Fin n ↦
        if k.val = 0 then a ⟨0, hn1⟩ else z ⟨(n - 1) + k.val, by omega⟩),
      (mem_boundaryProductHyperplane_iff hn1 a _).mpr (by simp)⟩
  let e : S ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + (n - 1))) :=
    { toFun := fun p ↦ shiftLinearMap 0 h0 p.1.1 + shiftLinearMap (n - 1) h1 p.1.2
      invFun := invF
      linear := LinearEquiv.ofLinearMap L LInv hLL hLInvL
      left_inv := fun p ↦ Subtype.ext <| Prod.ext (by
        ext k
        change (if k.val = n - 1 then
          (shiftLinearMap 0 h0 p.1.1 + shiftLinearMap (n - 1) h1 p.1.2) ⟨n - 1, by omega⟩ -
            a ⟨0, hn1⟩
          else (shiftLinearMap 0 h0 p.1.1 + shiftLinearMap (n - 1) h1 p.1.2) ⟨k.val, by omega⟩) =
          p.1.1 k
        have hp0 : p.1.2 ⟨0, hn1⟩ = a ⟨0, hn1⟩ := (mem_boundaryProductHyperplane_iff hn1 a _).mp p.2
        split_ifs with hk
        · rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply 0 h0,
            dite_eq_left ⟨Nat.zero_le _, by dsimp only; omega⟩, shiftLinearMap_apply (n - 1) h1,
            dite_eq_left ⟨by dsimp only; omega, by dsimp only; omega⟩]
          have h1' : p.1.1 ⟨n - 1 - 0, by omega⟩ = p.1.1 k :=
            congrArg p.1.1.ofLp (Fin.ext (by dsimp only; omega))
          have h2' : p.1.2 ⟨n - 1 - (n - 1), by omega⟩ = a ⟨0, hn1⟩ := by
            convert hp0 using 2; exact Fin.ext (by dsimp only; omega)
          rw [h1', h2', add_sub_cancel_right]
        · rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply 0 h0,
            dite_eq_left ⟨Nat.zero_le _, by dsimp only; omega⟩, shiftLinearMap_apply_lt (n - 1) h1
              p.1.2 (by dsimp only; omega), add_zero]
          exact congrArg p.1.1.ofLp (Fin.ext (by simp))) (by
        ext k
        change (if k.val = 0 then a ⟨0, hn1⟩ else
          (shiftLinearMap 0 h0 p.1.1 + shiftLinearMap (n - 1) h1 p.1.2)
            ⟨(n - 1) + k.val, by omega⟩) = p.1.2 k
        have hp0 : p.1.2 ⟨0, hn1⟩ = a ⟨0, hn1⟩ := (mem_boundaryProductHyperplane_iff hn1 a _).mp p.2
        split_ifs with hk0
        · exact hp0.symm.trans (congrArg p.1.2.ofLp (Fin.ext hk0.symm))
        · rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply_ge 0 h0 p.1.1
            (by dsimp only; omega), zero_add, shiftLinearMap_apply_add (n - 1) h1 p.1.2 k])
      right_inv := fun z ↦ by
        ext c
        change (shiftLinearMap 0 h0 (invF z).1.1 + shiftLinearMap (n - 1) h1 (invF z).1.2) c = z c
        rw [WithLp.ofLp_add, Pi.add_apply, shiftLinearMap_apply, shiftLinearMap_apply]
        by_cases hc : c.val < n
        · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩]
          by_cases hcn : c.val = n - 1
          · rw [dite_eq_left ⟨by omega, by omega⟩]
            have h1' : (invF z).1.1 ⟨c.val - 0, by omega⟩ =
                z ⟨n - 1, by omega⟩ - a ⟨0, hn1⟩ := by
              change (if c.val - 0 = n - 1 then _ else _) = _; rw [ite_eq_left (by omega)]
            have h2' : (invF z).1.2 ⟨c.val - (n - 1), by omega⟩ = a ⟨0, hn1⟩ := by
              change (if c.val - (n - 1) = 0 then _ else _) = _; rw [ite_eq_left (by omega)]
            rw [h1', h2', sub_add_cancel]; exact congrArg z.ofLp (Fin.ext hcn.symm)
          · rw [dite_eq_right (fun h ↦ by omega), add_zero]
            change (if c.val - 0 = n - 1 then _ else z ⟨c.val - 0, by omega⟩) = z c
            rw [ite_eq_right (by omega)]; exact congrArg z.ofLp (Fin.ext (by dsimp only; omega))
        · rw [dite_eq_right (fun h ↦ hc (by omega)), zero_add, dite_eq_left ⟨by omega, by omega⟩]
          change (if c.val - (n - 1) = 0 then _ else z ⟨(n - 1) + (c.val - (n - 1)), _⟩) = z c
          rw [ite_eq_right (by omega)]; exact congrArg z.ofLp (Fin.ext (by dsimp only; omega))
      map_vadd' := fun p v ↦ by
        change shiftLinearMap 0 h0 (v.1.1 + p.1.1) + shiftLinearMap (n - 1) h1 (v.1.2 + p.1.2) =
          (shiftLinearMap 0 h0 v.1.1 + shiftLinearMap (n - 1) h1 v.1.2) +
            (shiftLinearMap 0 h0 p.1.1 + shiftLinearMap (n - 1) h1 p.1.2)
        simp only [map_add]; abel }
  refine ⟨e, fun _ ↦ rfl, ?_⟩
  rw [rightAnglePolytope_rankTwo_eq_add]; ext z
  simp only [Set.mem_image, mem_ofPred_eq, Set.mem_prod, Set.mem_add, Subtype.exists, Prod.exists]
  exact ⟨fun ⟨x, y, _, ⟨hx, hy⟩, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
      ⟨x, y, rightAngleSimplex_prod_subset_boundaryProductHyperplane hn1 a ⟨hx, hy⟩, ⟨hx, hy⟩, h⟩⟩

end ThreeRegimes

/-! ### 4. Section 9.2 and Appendix A.3: All-Ones Extremal Matrix -/

section AllOnes

/-- The inequality digraph `D` on node type `α` (`sec-app-ones`): `u → v` iff `u = m₁` and
`v ∈ W₁ \ {m₁}`, or `u = m₂` and `v ∈ W₂ \ {m₂}`. -/
def ineqDigraph {α : Type*} (W₁ W₂ : Finset α) (m₁ m₂ : α) (u v : α) : Prop :=
  (u = m₁ ∧ v ∈ W₁ ∧ v ≠ m₁) ∨ (u = m₂ ∧ v ∈ W₂ ∧ v ≠ m₂)
theorem ineqDigraph_def {α : Type*} (W₁ W₂ : Finset α) (m₁ m₂ u v : α) :
    ineqDigraph W₁ W₂ m₁ m₂ u v =
      ((u = m₁ ∧ v ∈ W₁ ∧ v ≠ m₁) ∨ (u = m₂ ∧ v ∈ W₂ ∧ v ≠ m₂)) := by unfold ineqDigraph; rfl
@[simp] theorem ineqDigraph_iff {α : Type*} (W₁ W₂ : Finset α) (m₁ m₂ u v : α) :
    ineqDigraph W₁ W₂ m₁ m₂ u v ↔
      (u = m₁ ∧ v ∈ W₁ ∧ v ≠ m₁) ∨ (u = m₂ ∧ v ∈ W₂ ∧ v ≠ m₂) := by rw [ineqDigraph_def]

private lemma transGen_ineqDigraph_strict_gt {α : Type*} {W₁ W₂ : Finset α} {m₁ m₂ : α}
    {Φ : α → ℝ} (hΦ : ∀ u v, ineqDigraph W₁ W₂ m₁ m₂ u v → Φ v < Φ u) {u v : α}
    (h : Relation.TransGen (ineqDigraph W₁ W₂ m₁ m₂) u v) : Φ v < Φ u := by
  induction h with
  | single huv => exact hΦ _ _ huv
  | tail _ hbc ih => exact (hΦ _ _ hbc).trans ih

/-- Equivalence of strict decreasing potentials, acyclicity, and absence of the 2-cycle
`m₁ ↔ m₂` on `ineqDigraph W₁ W₂ m₁ m₂` (`sec-app-ones` and `rem-digraph-collapses`). -/
theorem exists_strict_decreasing_ineqDigraph_iff {α : Type*} (W₁ W₂ : Finset α) (m₁ m₂ : α) :
    [ ∃ Φ : α → ℝ, ∀ u v, ineqDigraph W₁ W₂ m₁ m₂ u v → Φ v < Φ u,
      ∀ u, ¬ Relation.TransGen (ineqDigraph W₁ W₂ m₁ m₂) u u,
      ¬ (m₁ ≠ m₂ ∧ m₂ ∈ W₁ ∧ m₁ ∈ W₂) ].TFAE := by
  classical
  tfae_have 1 → 2 := fun ⟨Φ, hΦ⟩ u hu ↦ lt_irrefl (Φ u) (transGen_ineqDigraph_strict_gt hΦ hu)
  tfae_have 2 → 3 := fun hacyc ⟨hne, hm2, hm1⟩ ↦
    hacyc m₁ (Relation.TransGen.tail (Relation.TransGen.single (Or.inl ⟨rfl, hm2, hne.symm⟩))
      (Or.inr ⟨rfl, hm1, hne⟩))
  tfae_have 3 → 1 := fun hno ↦ by
    by_cases heq : m₁ = m₂
    · subst heq; refine ⟨fun x ↦ if x = m₁ then 1 else 0, fun u v huv ↦ ?_⟩
      rcases (ineqDigraph_iff ..).mp huv with ⟨rfl, _, hne⟩ | ⟨rfl, _, hne⟩ <;> simp [hne]
    · have hne21 : m₂ ≠ m₁ := Ne.symm heq
      by_cases hm2 : m₂ ∈ W₁
      · have hm1 : m₁ ∉ W₂ := fun h ↦ hno ⟨heq, hm2, h⟩
        refine ⟨fun x ↦ if x = m₁ then 2 else if x = m₂ then 1 else 0, fun u v huv ↦ ?_⟩
        rcases (ineqDigraph_iff ..).mp huv with ⟨rfl, _, hne⟩ | ⟨rfl, hvW2, hne⟩
        · by_cases hvm2 : v = m₂ <;> simp [hne, hvm2, hne21]
        · have hvm1 : v ≠ m₁ := fun h ↦ hm1 (h ▸ hvW2); simp [hne21, hvm1, hne]
      · refine ⟨fun x ↦ if x = m₂ then 2 else if x = m₁ then 1 else 0, fun u v huv ↦ ?_⟩
        rcases (ineqDigraph_iff ..).mp huv with ⟨rfl, hvW1, hne⟩ | ⟨rfl, _, hne⟩
        · have hvm2 : v ≠ m₂ := fun h ↦ hm2 (h ▸ hvW1); simp [heq, hvm2, hne]
        · by_cases hvm1 : v = m₁ <;> simp [hne, hvm1, heq]
  tfae_finish

private lemma sum_Iic_first_ones {n d : ℕ} (φ : Fin (n + d) → ℝ) (r : Fin n) :
    ∑ k ∈ Finset.Iic r, φ ⟨k.val, by omega⟩ * onesVec n k =
      ∑ t ∈ Finset.Iic (⟨r.val, by omega⟩ : Fin (n + d)), φ t := by
  let f : Fin n → Fin (n + d) := fun k ↦ ⟨k.val, by omega⟩
  have hmap : (Finset.Iic r).image f = Finset.Iic (f r) := by
    ext c; simp only [f, Finset.mem_image, Finset.mem_Iic, Fin.le_def]
    exact ⟨fun ⟨_, hk, hkc⟩ ↦ hkc ▸ hk,
      fun hc ↦ ⟨⟨c.val, lt_of_le_of_lt hc r.isLt⟩, hc, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; exact this)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [f]

private lemma sum_Iic_second_ones {n d : ℕ} (φ : Fin (n + d) → ℝ) (r : Fin n) :
    ∑ k ∈ Finset.Iic r, φ ⟨d + k.val, by omega⟩ * onesVec n k =
      (∑ t ∈ Finset.Iic (⟨d + r.val, by omega⟩ : Fin (n + d)), φ t) -
        ∑ t ∈ Finset.univ.filter (fun t : Fin (n + d) ↦ t.val < d), φ t := by
  let g : Fin n → Fin (n + d) := fun k ↦ ⟨d + k.val, by omega⟩
  let img := (Finset.Iic r).image g
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin (n + d) ↦ t.val < d) img := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rcases Finset.mem_image.mp ht2 with ⟨_, _, rfl⟩
    have := (Finset.mem_filter.mp ht1).2; dsimp only [g] at this; omega
  have hunion : (Finset.univ.filter fun t : Fin (n + d) ↦ t.val < d) ∪ img =
      Finset.Iic ⟨d + r.val, by omega⟩ := by
    ext c; simp only [img, g, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_Iic, Fin.le_def]
    constructor
    · rintro (hlt | ⟨k, hk, rfl⟩) <;> [omega; (dsimp only; omega)]
    · intro hle; by_cases hlt : c.val < d
      · exact Or.inl hlt
      · exact Or.inr ⟨⟨c.val - d, by omega⟩, by dsimp only; omega, Fin.ext (by dsimp only; omega)⟩
  have hinj : Set.InjOn g (Finset.Iic r : Set (Fin n)) := fun _ _ _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp only [g] at this; omega)
  have himg : ∑ k ∈ Finset.Iic r, φ ⟨d + k.val, by omega⟩ * onesVec n k = ∑ t ∈ img, φ t := by
    rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [g]
  rw [himg, eq_sub_iff_add_eq', ← Finset.sum_union hdisj, hunion]

private lemma sum_Iic_diff_telescope {N : ℕ} (Φ : Fin N → ℝ) (c : Fin N) :
    ∑ t ∈ Finset.Iic c, (if t.val = 0 then Φ t else Φ t - Φ ⟨t.val - 1, by omega⟩) = Φ c := by
  let φ : Fin N → ℝ := fun t ↦ if t.val = 0 then Φ t else Φ t - Φ ⟨t.val - 1, by omega⟩
  change ∑ t ∈ Finset.Iic c, φ t = Φ c
  have hind : ∀ k : ℕ, ∀ (hk : k < N), ∑ t ∈ Finset.Iic (⟨k, hk⟩ : Fin N), φ t = Φ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
      intro hk
      rw [show Finset.Iic (⟨0, hk⟩ : Fin N) = {⟨0, hk⟩} by
        ext t; simp [Finset.mem_Iic, Fin.ext_iff, Fin.le_def], Finset.sum_singleton]; simp [φ]
    | succ k ih =>
      intro hk
      rw [show Finset.Iic (⟨k + 1, hk⟩ : Fin N) =
          insert ⟨k + 1, hk⟩ (Finset.Iic (⟨k, by omega⟩ : Fin N)) by
        ext t; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]; omega,
        Finset.sum_insert (by simp [Finset.mem_Iic, Fin.le_def]), ih (by omega)]; simp [φ]
  exact hind c.val c.isLt

/-- Connection between `extremalMatrix (onesVec n) d i j` and acyclicity of
`ineqDigraph W₁ W₂ (i.val) (d + j.val)` on `Fin (n + d)`. -/
theorem extremalMatrix_onesVec_iff_ineqDigraph {n d : ℕ} (i j : Fin n) :
    let W₁ : Finset (Fin (n + d)) := Finset.univ.filter fun c : Fin (n + d) ↦ c.val < n
    let W₂ : Finset (Fin (n + d)) := Finset.univ.filter fun c : Fin (n + d) ↦ d ≤ c.val
    let m₁ : Fin (n + d) := ⟨i.val, by omega⟩
    let m₂ : Fin (n + d) := ⟨d + j.val, by omega⟩
    extremalMatrix (onesVec n) d i j ↔
      ∀ u, ¬ Relation.TransGen (ineqDigraph W₁ W₂ m₁ m₂) u u := by
  intro W₁ W₂ m₁ m₂
  have h12 : (∃ Φ : Fin (n + d) → ℝ, ∀ u v, ineqDigraph W₁ W₂ m₁ m₂ u v → Φ v < Φ u) ↔
      ∀ u, ¬ Relation.TransGen (ineqDigraph W₁ W₂ m₁ m₂) u u :=
    (exists_strict_decreasing_ineqDigraph_iff W₁ W₂ m₁ m₂).out 1 2
  rw [extremalMatrix_iff_exists_weights (fun k _ ↦ by simp), ← h12]
  constructor
  · rintro ⟨φ, h1, h2⟩
    refine ⟨fun c ↦ ∑ t ∈ Finset.Iic c, φ t, fun u v huv ↦ ?_⟩
    rcases (ineqDigraph_iff ..).mp huv with ⟨rfl, hvW1, hne⟩ | ⟨rfl, hvW2, hne⟩
    · let i' : Fin n := ⟨v.val, (Finset.mem_filter.mp hvW1).2⟩
      have hlt := h1 i' fun h ↦ hne (Fin.ext (congrArg Fin.val h : v.val = i.val))
      rw [sum_Iic_first_ones, sum_Iic_first_ones] at hlt; exact hlt
    · have hvge : d ≤ v.val := (Finset.mem_filter.mp hvW2).2
      let j' : Fin n := ⟨v.val - d, by omega⟩
      have hlt := h2 j' fun h ↦ hne (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [j', m₂] at this ⊢; omega))
      rw [sum_Iic_second_ones, sum_Iic_second_ones] at hlt
      have hv_eq : (⟨d + j'.val, by omega⟩ : Fin (n + d)) = v := Fin.ext (by dsimp only [j']; omega)
      rw [hv_eq] at hlt; linarith
  · rintro ⟨Φ, hΦ⟩
    let φ : Fin (n + d) → ℝ := fun t ↦ if t.val = 0 then Φ t else Φ t - Φ ⟨t.val - 1, by omega⟩
    refine ⟨φ, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
    · rw [sum_Iic_first_ones, sum_Iic_first_ones, sum_Iic_diff_telescope, sum_Iic_diff_telescope]
      exact hΦ m₁ ⟨i'.val, by omega⟩ (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        i'.isLt⟩, fun h ↦ hi' (Fin.ext (by have := congrArg Fin.val h; exact this))⟩)
    · rw [sum_Iic_second_ones, sum_Iic_second_ones, sum_Iic_diff_telescope, sum_Iic_diff_telescope]
      have hlt : Φ ⟨d + j'.val, by omega⟩ < Φ m₂ :=
        hΦ m₂ ⟨d + j'.val, by omega⟩ (Or.inr ⟨rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.le_add_right _ _⟩, fun h ↦ hj' (Fin.ext (by
            have := congrArg Fin.val h; dsimp only [m₂] at this; omega))⟩)
      linarith

/-- Theorem `thm-ones` (predicate form): for `2 ≤ n` and `1 ≤ d ≤ n - 1`, `(i, j)` fails to give an
extreme point of `RA(onesVec n; 0, d)` iff `d ≤ i.val`, `j.val < n - d`, and `i.val ≠ d + j.val`.
-/
theorem thm_ones {n d : ℕ} (_hn : 2 ≤ n) (_hd1 : 1 ≤ d) (_hd2 : d ≤ n - 1) (i j : Fin n) :
    ¬ extremalMatrix (onesVec n) d i j ↔ d ≤ i.val ∧ j.val < n - d ∧ i.val ≠ d + j.val := by
  let W₁ : Finset (Fin (n + d)) := Finset.univ.filter fun c : Fin (n + d) ↦ c.val < n
  let W₂ : Finset (Fin (n + d)) := Finset.univ.filter fun c : Fin (n + d) ↦ d ≤ c.val
  let m₁ : Fin (n + d) := ⟨i.val, by omega⟩; let m₂ : Fin (n + d) := ⟨d + j.val, by omega⟩
  have h1 := extremalMatrix_onesVec_iff_ineqDigraph (n := n) (d := d) i j; dsimp only at h1
  have h23 : (∀ u, ¬ Relation.TransGen (ineqDigraph W₁ W₂ m₁ m₂) u u) ↔
      ¬ (m₁ ≠ m₂ ∧ m₂ ∈ W₁ ∧ m₁ ∈ W₂) :=
    (exists_strict_decreasing_ineqDigraph_iff W₁ W₂ m₁ m₂).out 2 3
  rw [h1, h23, not_not]
  simp only [W₁, W₂, m₁, m₂, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
  exact ⟨fun ⟨hne, hlt, hge⟩ ↦ ⟨hge, by omega, hne⟩, fun ⟨hge, hlt, hne⟩ ↦ ⟨hne, by omega, hge⟩⟩

/-- Theorem `thm-ones` (`0`/`1` entry form): `extremalMatrixEntry (onesVec n) d i j = 0` iff
`(i, j)` lies off the diagonal inside the `(n - d) × (n - d)` overlap block. -/
theorem extremalMatrixEntry_onesVec_eq_zero_iff {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd2 : d ≤ n - 1) (i j : Fin n) :
    extremalMatrixEntry (onesVec n) d i j = 0 ↔
      d ≤ i.val ∧ j.val < n - d ∧ i.val ≠ d + j.val := by
  rw [extremalMatrixEntry_eq_zero_iff, thm_ones hn hd1 hd2]

/-- Theorem `thm-ones` (vertex count): for `2 ≤ n` and `1 ≤ d ≤ n - 1`, `RA(onesVec n; 0, d)` has
exactly `n ^ 2 - (n - d) * (n - d - 1)` vertices. -/
theorem ncard_extremePoints_onesVec {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    ((rightAnglePolytope (onesVec n) (rankTwoShifts d) (n + d)
        (rankTwoShifts_bound n d)).extremePoints ℝ).ncard =
      n ^ 2 - (n - d) * (n - d - 1) := by
  classical
  rw [ncard_extremePoints_rightAnglePolytope_rankTwo (fun k _ ↦ by simp)]
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ extremalMatrix (onesVec n) d p.1 p.2
  let Z : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ d ≤ p.1.val ∧ p.2.val < n - d ∧ p.1.val ≠ d + p.2.val
  rw [show ({p : Fin n × Fin n | extremalMatrix (onesVec n) d p.1 p.2} : Set (Fin n × Fin n)) =
      (S : Set (Fin n × Fin n)) by ext p; simp [S], Set.ncard_coe_finset,
    show S = Zᶜ by
      ext p; simp only [S, Z, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      rw [← thm_ones hn hd1 hd2 p.1 p.2, not_not],
    Finset.card_compl, Fintype.card_prod, Fintype.card_fin, ← sq]
  congr 1
  let B : Finset (Fin (n - d) × Fin (n - d)) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
  have hcardZ : Z.card = B.card :=
    Finset.card_bij (fun p hp ↦ (⟨p.1.val - d, by have := (Finset.mem_filter.mp hp).2; omega⟩,
        ⟨p.2.val, (Finset.mem_filter.mp hp).2.2.1⟩))
      (fun p hp ↦ by
        have := (Finset.mem_filter.mp hp).2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]; omega)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
        have hfst := congrArg (fun q : Fin (n - d) × Fin (n - d) ↦ q.1.val) heq
        have hsnd := congrArg (fun q : Fin (n - d) × Fin (n - d) ↦ q.2.val) heq
        dsimp only at hfst hsnd; exact Prod.ext (Fin.ext (by omega)) (Fin.ext hsnd))
      (fun q hq ↦ ⟨(⟨d + q.1.val, by omega⟩, ⟨q.2.val, by omega⟩),
        by simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
           exact ⟨Nat.le_add_right _ _, q.2.isLt,
             fun h ↦ (Finset.mem_filter.mp hq).2 (Fin.ext (by omega))⟩,
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)⟩)
  have hcardB : B.card = (n - d) * (n - d - 1) := by
    let D : Finset (Fin (n - d) × Fin (n - d)) := Finset.univ.filter fun q ↦ q.1 = q.2
    have hcardD : D.card = n - d :=
      (Finset.card_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun q₁ hq₁ q₂ hq₂ h ↦ Prod.ext h
          ((Finset.mem_filter.mp hq₁).2.symm.trans (h.trans (Finset.mem_filter.mp hq₂).2)))
        (fun x _ ↦ ⟨(x, x), by simp [D], rfl⟩)).trans (by simp)
    rw [show B = Dᶜ by ext q; simp [B, D], Finset.card_compl, Fintype.card_prod, Fintype.card_fin,
      hcardD]
    cases h : n - d with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  exact hcardZ.trans hcardB

/-- Example `ex-digraph`: for `n = 4`, `d = 1`, `j = 0` (1-based `j = 1`),
at `i = 1` (1-based `i = 2`) the digraph `D` is acyclic and `extremalMatrix (onesVec 4) 1 1 0`
holds, while at `i = 2` (1-based `i = 3`) the digraph `D` has the 2-cycle `2 ↔ 1` (1-based `3 ↔ 2`)
and `¬ extremalMatrix (onesVec 4) 1 2 0`. -/
theorem ex_digraph :
    let W₁ : Finset (Fin 5) := Finset.univ.filter fun c : Fin 5 ↦ c.val < 4
    let W₂ : Finset (Fin 5) := Finset.univ.filter fun c : Fin 5 ↦ 1 ≤ c.val
    (∀ u, ¬ Relation.TransGen (ineqDigraph W₁ W₂ 1 1) u u) ∧
      extremalMatrix (onesVec 4) 1 1 0 ∧
      ineqDigraph W₁ W₂ 2 1 2 1 ∧ ineqDigraph W₁ W₂ 2 1 1 2 ∧
      Relation.TransGen (ineqDigraph W₁ W₂ 2 1) 2 2 ∧
      ¬ extremalMatrix (onesVec 4) 1 2 0 := by
  intro W₁ W₂
  have hacyc : ∀ u, ¬ Relation.TransGen (ineqDigraph W₁ W₂ 1 1) u u :=
    ((exists_strict_decreasing_ineqDigraph_iff W₁ W₂ 1 1).out 3 2).mp (by simp)
  have hv1 : extremalMatrix (onesVec 4) 1 1 0 := by
    by_contra hnot
    have := (thm_ones (n := 4) (d := 1) (by omega) (by omega) (by omega) 1 0).mp hnot; omega
  have he21 : ineqDigraph W₁ W₂ 2 1 2 1 := Or.inl ⟨rfl, by simp [W₁], by decide⟩
  have he12 : ineqDigraph W₁ W₂ 2 1 1 2 := Or.inr ⟨rfl, by simp [W₂], by decide⟩
  exact ⟨hacyc, hv1, he21, he12, Relation.TransGen.tail (Relation.TransGen.single he21) he12,
    (thm_ones (n := 4) (d := 1) (by omega) (by omega) (by omega) 2 0).mpr (by decide)⟩

end AllOnes

end Papers.arxiv_2609_23605

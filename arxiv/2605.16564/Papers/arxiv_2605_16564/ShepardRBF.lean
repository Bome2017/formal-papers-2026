module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kapil Chawla, Sanghyun Lee, and Yeonjong Shin, "A Parallel and Adaptive Mesh-Free Method for
Discontinuous Coefficient Fields in Heterogeneous Porous Media", arXiv:2605.16564 (v1),
https://arxiv.org/abs/2605.16564v1. Original paper copyright (c) 2026 Kapil Chawla, Sanghyun Lee,
and Yeonjong Shin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.PartitionOfUnity
public import Papers.arxiv_2605_16564.GaussianRBF

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Shepard Partition-of-Unity Normalization, Feature Matrices, and 2D Benchmark

This module formalizes Shepard normalization, smooth partition-of-unity RBF weights, convex-hull
stability bounds, row-normalized feature matrices, and the two-dimensional three-center Gaussian
benchmark on $[0, 1]^2$ from Section 3.2 of Kapil Chawla, Sanghyun Lee, and Yeonjong Shin,
*A Parallel and Adaptive Mesh-Free Method for Discontinuous Coefficient Fields in Heterogeneous
Porous Media* (`arXiv:2605.16564v1`).

## Main declarations

* **Shepard normalization and convex-hull stability**:
  `shepardWeight`, `gaussianShepardWeight`, `gaussianShepardPartitionOfUnity`,
  `sum_shepardWeight_eq_one`, `rbfSurrogate_shepardWeight_const`,
  `inf'_le_rbfSurrogate_shepardWeight`, `rbfSurrogate_shepardWeight_le_sup'`,
  `sum_gaussianRBF_pos`, `gaussianShepardWeight_pos`, `gaussianShepardWeight_lt_one`,
  `sum_gaussianShepardWeight_eq_one`, `contDiff_gaussianShepardWeight`,
  `inf'_le_rbfSurrogate_gaussianShepardWeight`, `rbfSurrogate_gaussianShepardWeight_le_sup'`.
* **Row-normalized Shepard feature matrices**:
  `shepardFeatureMatrix`, `shepardFeatureMatrix_featureMatrix`,
  `rbfSurrogate_shepardWeight_pts_eq_mulVec`, `sum_shepardFeatureMatrix_row_eq_one`,
  `sum_shepardFeatureMatrix_gaussianRBF_row_eq_one`.
* **Two-dimensional three-center Gaussian benchmark on $[0, 1]^2$**:
  `example3Center`, `example3Width`, `example3Width_pos`, `example3_gaussianShepardWeight_pos`,
  `example3_gaussianShepardWeight_lt_one`, `example3_sum_gaussianShepardWeight_eq_one`,
  `example3_contDiff_gaussianShepardWeight`, `example3_rbfSurrogate_gaussianShepardWeight_bounds`,
  `one_lt_example3_unnormalized_rbfSurrogate`, `example3_shepard_rbfSurrogate_const_one`,
  `example3_overshoot_vs_shepard_unity`.

## Source correspondence

* Section 3.2 (`\label{subsec:shepard}`, Definition 1 Shepard Normalization): `shepardWeight`,
  `gaussianShepardWeight`,
  `gaussianShepardPartitionOfUnity`, `sum_shepardWeight_eq_one`,
  `sum_gaussianShepardWeight_eq_one`, `contDiff_gaussianShepardWeight`,
  `inf'_le_rbfSurrogate_shepardWeight`, `rbfSurrogate_shepardWeight_le_sup'`,
  `shepardFeatureMatrix`, `shepardFeatureMatrix_featureMatrix`,
  `sum_shepardFeatureMatrix_row_eq_one`.
* Section 3.2 three-center 2D Gaussian example on $[0, 1]^2$: `example3Center`, `example3Width`,
  `example3_rbfSurrogate_gaussianShepardWeight_bounds`,
  `one_lt_example3_unnormalized_rbfSurrogate`, `example3_overshoot_vs_shepard_unity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16564

open Matrix

/-! ### 1. Shepard Normalization and Partition-of-Unity RBFs -/

/-- Pointwise Shepard-normalized weight
$w_m(\mathbf{x}) = \varphi_m(\mathbf{x}) / \sum_{k \in M} \varphi_k(\mathbf{x})$ associated to a
finite basis family `φ : M → α → ℝ`. -/
noncomputable def shepardWeight {α M : Type*} [Fintype M] (φ : M → α → ℝ) (m : M) (x : α) : ℝ :=
  φ m x / ∑ k : M, φ k x

theorem shepardWeight_def {α M : Type*} [Fintype M] (φ : M → α → ℝ) (m : M) (x : α) :
    shepardWeight φ m x = φ m x / ∑ k : M, φ k x := by rfl

/-- Nonnegativity of `shepardWeight φ m x` whenever all basis evaluations `φ k x` are
nonnegative. -/
theorem shepardWeight_nonneg {α M : Type*} [Fintype M] {φ : M → α → ℝ} {x : α}
    (hφ : ∀ k, 0 ≤ φ k x) (m : M) :
    0 ≤ shepardWeight φ m x :=
  div_nonneg (hφ m) (Finset.sum_nonneg fun k _ ↦ hφ k)

/-- Strict positivity of `shepardWeight φ m x` when all basis evaluations at `x` are nonnegative
and `0 < φ m x`. -/
theorem shepardWeight_pos {α M : Type*} [Fintype M] {φ : M → α → ℝ} {m : M} {x : α}
    (hφ : ∀ k, 0 ≤ φ k x) (hm : 0 < φ m x) :
    0 < shepardWeight φ m x :=
  div_pos hm (Finset.sum_pos' (fun k _ ↦ hφ k) ⟨m, Finset.mem_univ m, hm⟩)

/-- Upper bound `shepardWeight φ m x ≤ 1` whenever all basis evaluations `φ k x` are
nonnegative. -/
theorem shepardWeight_le_one {α M : Type*} [Fintype M] {φ : M → α → ℝ} {x : α}
    (hφ : ∀ k, 0 ≤ φ k x) (m : M) :
    shepardWeight φ m x ≤ 1 := by
  rw [shepardWeight_def]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hφ k) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (Finset.single_le_sum (fun k _ ↦ hφ k) (Finset.mem_univ m))

/-- Strict upper bound `shepardWeight φ m x < 1` whenever all basis evaluations at `x` are
nonnegative and some distinct basis index `k ≠ m` satisfies `0 < φ k x`. -/
theorem shepardWeight_lt_one {α M : Type*} [Fintype M] {φ : M → α → ℝ} {m k : M} {x : α}
    (hφ : ∀ j, 0 ≤ φ j x) (hkm : k ≠ m) (hk : 0 < φ k x) :
    shepardWeight φ m x < 1 := by
  classical
  have hrest : 0 < ∑ j ∈ Finset.univ.erase m, φ j x :=
    Finset.sum_pos' (fun j _ ↦ hφ j) ⟨k, Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩, hk⟩
  have hdecomp : ∑ j : M, φ j x = φ m x + ∑ j ∈ Finset.univ.erase m, φ j x :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ φ j x) (Finset.mem_univ m)).symm
  have hpos : 0 < ∑ j : M, φ j x := by linarith [hφ m]
  rw [shepardWeight_def, div_lt_one hpos]
  linarith

/-- Partition-of-unity identity: whenever $\sum_{k \in M} \varphi_k(\mathbf{x}) > 0$, the Shepard
weights sum to $1$. -/
theorem sum_shepardWeight_eq_one {α M : Type*} [Fintype M] {φ : M → α → ℝ} {x : α}
    (hpos : 0 < ∑ k : M, φ k x) :
    ∑ m : M, shepardWeight φ m x = 1 := by
  simp_rw [shepardWeight_def, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Constant reproduction of Shepard-normalized RBF surrogates whenever
$\sum_{k \in M} \varphi_k(\mathbf{x}) > 0$. -/
theorem rbfSurrogate_shepardWeight_const {α M : Type*} [Fintype M] {φ : M → α → ℝ} {x : α}
    (hpos : 0 < ∑ k : M, φ k x) (c₀ : ℝ) :
    rbfSurrogate (shepardWeight φ) (fun _ ↦ c₀) x = c₀ := by
  rw [rbfSurrogate_def, ← Finset.mul_sum, sum_shepardWeight_eq_one hpos, mul_one]

/-- Lower convex-hull stability bound $\min_m \beta_m \le \sum_m \beta_m w_m(\mathbf{x})$ for
nonnegative basis evaluations with positive total weight. -/
theorem inf'_le_rbfSurrogate_shepardWeight {α M : Type*} [Fintype M] [Nonempty M]
    {φ : M → α → ℝ} {x : α} (hφ : ∀ k, 0 ≤ φ k x) (hpos : 0 < ∑ k : M, φ k x) (β : M → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty β ≤ rbfSurrogate (shepardWeight φ) β x := by
  calc
    Finset.univ.inf' Finset.univ_nonempty β
      = rbfSurrogate (shepardWeight φ) (fun _ ↦ Finset.univ.inf' Finset.univ_nonempty β) x :=
        (rbfSurrogate_shepardWeight_const hpos _).symm
    _ ≤ rbfSurrogate (shepardWeight φ) β x := by
        rw [rbfSurrogate_def, rbfSurrogate_def]
        exact Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le β (Finset.mem_univ m))
            (shepardWeight_nonneg hφ m)

/-- Upper convex-hull stability bound $\sum_m \beta_m w_m(\mathbf{x}) \le \max_m \beta_m$ for
nonnegative basis evaluations with positive total weight. -/
theorem rbfSurrogate_shepardWeight_le_sup' {α M : Type*} [Fintype M] [Nonempty M]
    {φ : M → α → ℝ} {x : α} (hφ : ∀ k, 0 ≤ φ k x) (hpos : 0 < ∑ k : M, φ k x) (β : M → ℝ) :
    rbfSurrogate (shepardWeight φ) β x ≤ Finset.univ.sup' Finset.univ_nonempty β := by
  calc
    rbfSurrogate (shepardWeight φ) β x
      ≤ rbfSurrogate (shepardWeight φ) (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty β) x := by
        rw [rbfSurrogate_def, rbfSurrogate_def]
        exact Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' β (Finset.mem_univ m))
            (shepardWeight_nonneg hφ m)
    _ = Finset.univ.sup' Finset.univ_nonempty β :=
        rbfSurrogate_shepardWeight_const hpos _

/-- Continuity of `shepardWeight φ m` when each `φ k` is continuous and the denominator sum never
vanishes. -/
theorem continuous_shepardWeight {α M : Type*} [TopologicalSpace α] [Fintype M] {φ : M → α → ℝ}
    (hφ : ∀ k, Continuous (φ k)) (hsum : ∀ x, ∑ k : M, φ k x ≠ 0) (m : M) :
    Continuous (shepardWeight φ m) := by
  rw [show shepardWeight φ m = fun x ↦ φ m x / ∑ k : M, φ k x from rfl]
  exact (hφ m).div (by fun_prop) hsum

/-- $C^n$ smoothness of `shepardWeight φ m` when each `φ k` is $C^n$ smooth and the denominator
sum never vanishes. -/
theorem contDiff_shepardWeight {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype M]
    {n : WithTop ℕ∞} {φ : M → E → ℝ} (hφ : ∀ k, ContDiff ℝ n (φ k))
    (hsum : ∀ x, ∑ k : M, φ k x ≠ 0) (m : M) :
    ContDiff ℝ n (shepardWeight φ m) :=
  (hφ m).div (ContDiff.sum fun k _ ↦ hφ k) hsum

/-- Shepard-normalized Gaussian RBF weight
$w_m(\mathbf{x}) = \exp(-\|\mathbf{x} - \mathbf{c}_m\|_2^2 / (2\sigma_m^2)) /
\sum_{k \in M} \exp(-\|\mathbf{x} - \mathbf{c}_k\|_2^2 / (2\sigma_k^2))$
associated to centers `c : M → EuclideanSpace ℝ (Fin d)` and widths `σ : M → ℝ`. -/
noncomputable def gaussianShepardWeight {d : ℕ} {M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  shepardWeight (fun k ↦ gaussianRBF (c k) (σ k)) m x

theorem gaussianShepardWeight_def {d : ℕ} {M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianShepardWeight c σ m x =
      shepardWeight (fun k ↦ gaussianRBF (c k) (σ k)) m x := by rfl

/-- Explicit quotient formula for `gaussianShepardWeight`. -/
theorem gaussianShepardWeight_eq_div {d : ℕ} {M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianShepardWeight c σ m x =
      gaussianRBF (c m) (σ m) x / ∑ k : M, gaussianRBF (c k) (σ k) x := by
  rw [gaussianShepardWeight_def, shepardWeight_def]

/-- Unconditional strict positivity of the denominator sum for any nonempty finite family of
Gaussian RBFs. -/
theorem sum_gaussianRBF_pos {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ k : M, gaussianRBF (c k) (σ k) x :=
  Finset.sum_pos (fun k _ ↦ gaussianRBF_pos (c k) (σ k) x) Finset.univ_nonempty

/-- Strict positivity `0 < gaussianShepardWeight c σ m x` at every point `x`. -/
theorem gaussianShepardWeight_pos {d : ℕ} {M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianShepardWeight c σ m x :=
  shepardWeight_pos (fun k ↦ gaussianRBF_nonneg (c k) (σ k) x) (gaussianRBF_pos (c m) (σ m) x)

/-- Nonnegativity `0 ≤ gaussianShepardWeight c σ m x` at every point `x`. -/
theorem gaussianShepardWeight_nonneg {d : ℕ} {M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianShepardWeight c σ m x :=
  (gaussianShepardWeight_pos c σ m x).le

/-- Upper bound `gaussianShepardWeight c σ m x ≤ 1` at every point `x`. -/
theorem gaussianShepardWeight_le_one {d : ℕ} {M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianShepardWeight c σ m x ≤ 1 :=
  shepardWeight_le_one (fun k ↦ gaussianRBF_nonneg (c k) (σ k) x) m

/-- Strict upper bound `gaussianShepardWeight c σ m x < 1` whenever the index set `M` has at least
two distinct elements. -/
theorem gaussianShepardWeight_lt_one {d : ℕ} {M : Type*} [Fintype M] [Nontrivial M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianShepardWeight c σ m x < 1 := by
  obtain ⟨k, hkm⟩ := exists_ne m
  exact shepardWeight_lt_one (fun j ↦ gaussianRBF_nonneg (c j) (σ j) x) hkm
    (gaussianRBF_pos (c k) (σ k) x)

/-- Unconditional partition-of-unity identity $\sum_{m \in M} w_m(\mathbf{x}) = 1$ for any
nonempty finite family of Gaussian Shepard weights. -/
@[simp]
theorem sum_gaussianShepardWeight_eq_one {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ m : M, gaussianShepardWeight c σ m x = 1 :=
  sum_shepardWeight_eq_one (sum_gaussianRBF_pos c σ x)

/-- Unconditional constant reproduction for nonempty Gaussian Shepard surrogates. -/
@[simp]
theorem rbfSurrogate_gaussianShepardWeight_const {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (c₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rbfSurrogate (gaussianShepardWeight c σ) (fun _ ↦ c₀) x = c₀ :=
  rbfSurrogate_shepardWeight_const (sum_gaussianRBF_pos c σ x) c₀

/-- Global $C^\infty$ smoothness of every Gaussian Shepard weight `gaussianShepardWeight c σ m`. -/
theorem contDiff_gaussianShepardWeight {d : ℕ} {M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M) :
    ContDiff ℝ ⊤ (gaussianShepardWeight c σ m) := by
  have : Nonempty M := ⟨m⟩
  exact contDiff_shepardWeight (fun k ↦ contDiff_gaussianRBF (c k) (σ k))
    (fun x ↦ (sum_gaussianRBF_pos c σ x).ne') m

/-- Global continuity of every Gaussian Shepard weight `gaussianShepardWeight c σ m`. -/
theorem continuous_gaussianShepardWeight {d : ℕ} {M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M) :
    Continuous (gaussianShepardWeight c σ m) :=
  (contDiff_gaussianShepardWeight c σ m).continuous

/-- Bundled `PartitionOfUnity` on `EuclideanSpace ℝ (Fin d)` formed by a nonempty finite family of
Shepard-normalized Gaussian RBF weights. -/
noncomputable def gaussianShepardPartitionOfUnity {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) :
    PartitionOfUnity M (EuclideanSpace ℝ (Fin d)) Set.univ where
  toFun m := ⟨gaussianShepardWeight c σ m, continuous_gaussianShepardWeight c σ m⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' m x := gaussianShepardWeight_nonneg c σ m x
  sum_eq_one' x _ := by
    rw [finsum_eq_sum_of_fintype]
    exact sum_gaussianShepardWeight_eq_one c σ x
  sum_le_one' x := by
    rw [finsum_eq_sum_of_fintype]
    simp only [ContinuousMap.coe_mk, sum_gaussianShepardWeight_eq_one, le_refl]

@[simp, grind =]
theorem gaussianShepardPartitionOfUnity_apply {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (m : M)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianShepardPartitionOfUnity c σ m x = gaussianShepardWeight c σ m x := by rfl

/-- Global $C^\infty$ smoothness of any Gaussian Shepard surrogate
`rbfSurrogate (gaussianShepardWeight c σ) β`. -/
theorem contDiff_rbfSurrogate_gaussianShepardWeight {d : ℕ} {M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (β : M → ℝ) :
    ContDiff ℝ ⊤ (rbfSurrogate (gaussianShepardWeight c σ) β) :=
  contDiff_rbfSurrogate (fun m ↦ contDiff_gaussianShepardWeight c σ m) β

/-- Lower convex-hull enclosure $\min_{m \in M} \beta_m \le K^*(\mathbf{x})$ for any nonempty
Gaussian Shepard surrogate. -/
theorem inf'_le_rbfSurrogate_gaussianShepardWeight {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (β : M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.inf' Finset.univ_nonempty β ≤
      rbfSurrogate (gaussianShepardWeight c σ) β x :=
  inf'_le_rbfSurrogate_shepardWeight (fun k ↦ gaussianRBF_nonneg (c k) (σ k) x)
    (sum_gaussianRBF_pos c σ x) β

/-- Upper convex-hull enclosure $K^*(\mathbf{x}) \le \max_{m \in M} \beta_m$ for any nonempty
Gaussian Shepard surrogate. -/
theorem rbfSurrogate_gaussianShepardWeight_le_sup' {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (β : M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rbfSurrogate (gaussianShepardWeight c σ) β x ≤
      Finset.univ.sup' Finset.univ_nonempty β :=
  rbfSurrogate_shepardWeight_le_sup' (fun k ↦ gaussianRBF_nonneg (c k) (σ k) x)
    (sum_gaussianRBF_pos c σ x) β

/-! ### 2. Row-Normalized Shepard Feature Matrix -/

/-- Row-wise Shepard normalization $W \in \mathbb{R}^{N \times M}$ of a feature matrix
$\Phi \in \mathbb{R}^{N \times M}$, with entries $W_{j,m} = \Phi_{j,m} / \sum_{k \in M} \Phi_{j,k}$.
-/
noncomputable def shepardFeatureMatrix {N M : Type*} [Fintype M] (Φ : Matrix N M ℝ) :
    Matrix N M ℝ :=
  Matrix.of fun j m ↦ Φ j m / ∑ k : M, Φ j k

theorem shepardFeatureMatrix_def {N M : Type*} [Fintype M] (Φ : Matrix N M ℝ) :
    shepardFeatureMatrix Φ = Matrix.of fun j m ↦ Φ j m / ∑ k : M, Φ j k := by rfl

@[simp, grind =]
theorem shepardFeatureMatrix_apply {N M : Type*} [Fintype M] (Φ : Matrix N M ℝ) (j : N) (m : M) :
    shepardFeatureMatrix Φ j m = Φ j m / ∑ k : M, Φ j k := by rfl

/-- Row-normalizing the sampled feature matrix `featureMatrix φ pts` commutes with pointwise
Shepard normalization `shepardWeight φ`. -/
theorem shepardFeatureMatrix_featureMatrix {α N M : Type*} [Fintype M] (φ : M → α → ℝ)
    (pts : N → α) :
    shepardFeatureMatrix (featureMatrix φ pts) = featureMatrix (shepardWeight φ) pts := by
  ext j m
  simp [shepardFeatureMatrix_apply, shepardWeight_def]

/-- Evaluating a Shepard-normalized surrogate `rbfSurrogate (shepardWeight φ) β` at `pts` equals
the matrix-vector product `shepardFeatureMatrix (featureMatrix φ pts) *ᵥ β`. -/
theorem rbfSurrogate_shepardWeight_pts_eq_mulVec {α N M : Type*} [Fintype M] (φ : M → α → ℝ)
    (β : M → ℝ) (pts : N → α) :
    (fun j ↦ rbfSurrogate (shepardWeight φ) β (pts j)) =
      shepardFeatureMatrix (featureMatrix φ pts) *ᵥ β := by
  rw [shepardFeatureMatrix_featureMatrix, rbfSurrogate_pts_eq_mulVec]

/-- Nonnegativity of row-normalized entries when row `j` of `Φ` is nonnegative. -/
theorem shepardFeatureMatrix_nonneg {N M : Type*} [Fintype M] {Φ : Matrix N M ℝ} {j : N}
    (hΦ : ∀ k, 0 ≤ Φ j k) (m : M) :
    0 ≤ shepardFeatureMatrix Φ j m :=
  div_nonneg (hΦ m) (Finset.sum_nonneg fun k _ ↦ hΦ k)

/-- Upper bound `shepardFeatureMatrix Φ j m ≤ 1` when row `j` of `Φ` is nonnegative. -/
theorem shepardFeatureMatrix_le_one {N M : Type*} [Fintype M] {Φ : Matrix N M ℝ} {j : N}
    (hΦ : ∀ k, 0 ≤ Φ j k) (m : M) :
    shepardFeatureMatrix Φ j m ≤ 1 := by
  rw [shepardFeatureMatrix_apply]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hΦ k) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (Finset.single_le_sum (fun k _ ↦ hΦ k) (Finset.mem_univ m))

/-- Row-stochasticity: row `j` of `shepardFeatureMatrix Φ` sums to $1$ whenever its raw row sum is
strictly positive. -/
theorem sum_shepardFeatureMatrix_row_eq_one {N M : Type*} [Fintype M] {Φ : Matrix N M ℝ} {j : N}
    (hpos : 0 < ∑ k : M, Φ j k) :
    ∑ m : M, shepardFeatureMatrix Φ j m = 1 := by
  simp_rw [shepardFeatureMatrix_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Constant-vector fixed-point identity `shepardFeatureMatrix Φ *ᵥ (fun _ ↦ c₀) = fun _ ↦ c₀`
whenever every row of `Φ` has strictly positive sum. -/
theorem mulVec_shepardFeatureMatrix_const {N M : Type*} [Fintype M] {Φ : Matrix N M ℝ}
    (hpos : ∀ j, 0 < ∑ k : M, Φ j k) (c₀ : ℝ) :
    shepardFeatureMatrix Φ *ᵥ (fun _ ↦ c₀) = fun _ ↦ c₀ := by
  ext j
  simp only [mulVec, dotProduct]
  simp_rw [mul_comm _ c₀, ← Finset.mul_sum, sum_shepardFeatureMatrix_row_eq_one (hpos j), mul_one]

/-- Strict positivity of every entry of the Shepard-normalized Gaussian RBF feature matrix. -/
theorem shepardFeatureMatrix_gaussianRBF_pos {d : ℕ} {N M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (pts : N → EuclideanSpace ℝ (Fin d))
    (j : N) (m : M) :
    0 < shepardFeatureMatrix (featureMatrix (fun k ↦ gaussianRBF (c k) (σ k)) pts) j m := by
  rw [shepardFeatureMatrix_featureMatrix, featureMatrix_apply]
  exact gaussianShepardWeight_pos c σ m (pts j)

/-- Upper bound `≤ 1` on every entry of the Shepard-normalized Gaussian RBF feature matrix. -/
theorem shepardFeatureMatrix_gaussianRBF_le_one {d : ℕ} {N M : Type*} [Fintype M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (pts : N → EuclideanSpace ℝ (Fin d))
    (j : N) (m : M) :
    shepardFeatureMatrix (featureMatrix (fun k ↦ gaussianRBF (c k) (σ k)) pts) j m ≤ 1 := by
  rw [shepardFeatureMatrix_featureMatrix, featureMatrix_apply]
  exact gaussianShepardWeight_le_one c σ m (pts j)

/-- Unconditional row-stochasticity: for any nonempty Gaussian RBF dictionary, every row of the
Shepard-normalized feature matrix sums to $1$. -/
theorem sum_shepardFeatureMatrix_gaussianRBF_row_eq_one {d : ℕ} {N M : Type*} [Fintype M]
    [Nonempty M] (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ)
    (pts : N → EuclideanSpace ℝ (Fin d)) (j : N) :
    ∑ m : M, shepardFeatureMatrix
      (featureMatrix (fun k ↦ gaussianRBF (c k) (σ k)) pts) j m = 1 := by
  refine sum_shepardFeatureMatrix_row_eq_one ?_
  simp only [featureMatrix_apply]
  exact sum_gaussianRBF_pos c σ (pts j)

/-! ### 3. Concrete Three-Center 2D Gaussian Benchmark on $[0, 1]^2$ -/

/-- The three two-dimensional Gaussian RBF centers $\mathbf{c}_1 = (0.3, 0.3)$,
$\mathbf{c}_2 = (0.7, 0.4)$, and $\mathbf{c}_3 = (0.5, 0.75)$ in the unit square $[0, 1]^2$. -/
noncomputable def example3Center : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0.3, 0.3]
  | 1 => WithLp.toLp 2 ![0.7, 0.4]
  | 2 => WithLp.toLp 2 ![0.5, 0.75]

@[simp, grind =]
theorem example3Center_zero : example3Center 0 = WithLp.toLp 2 ![0.3, 0.3] := by rfl

@[simp, grind =]
theorem example3Center_one : example3Center 1 = WithLp.toLp 2 ![0.7, 0.4] := by rfl

@[simp, grind =]
theorem example3Center_two : example3Center 2 = WithLp.toLp 2 ![0.5, 0.75] := by rfl

/-- Every coordinate of `example3Center m` lies in the closed unit interval $[0, 1]$. -/
theorem example3Center_mem_unitSquare (m : Fin 3) (i : Fin 2) :
    example3Center m i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases m <;> fin_cases i <;> norm_num [example3Center]

/-- The three 2D benchmark centers `example3Center` are pairwise distinct. -/
theorem injective_example3Center : Function.Injective example3Center := by
  intro i j hij
  have h0 : example3Center i 0 = example3Center j 0 := congrArg (fun v ↦ v 0) hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [example3Center] at h0)

/-- The three Gaussian width parameters $\sigma_1 = 0.10$, $\sigma_2 = 0.15$, and $\sigma_3 = 0.07$
for the two-dimensional benchmark on $[0, 1]^2$. -/
noncomputable def example3Width : Fin 3 → ℝ := ![0.10, 0.15, 0.07]

theorem example3Width_def : example3Width = ![0.10, 0.15, 0.07] := by rfl

@[simp, grind =]
theorem example3Width_zero : example3Width 0 = 0.10 := by rfl

@[simp, grind =]
theorem example3Width_one : example3Width 1 = 0.15 := by rfl

@[simp, grind =]
theorem example3Width_two : example3Width 2 = 0.07 := by rfl

/-- Each of the three benchmark width parameters `example3Width m` is strictly positive. -/
theorem example3Width_pos (m : Fin 3) : 0 < example3Width m := by
  fin_cases m <;> norm_num

/-- Each Shepard weight in the three-center 2D Gaussian benchmark is strictly positive everywhere
on $\mathbb{R}^2$. -/
theorem example3_gaussianShepardWeight_pos (m : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussianShepardWeight example3Center example3Width m x :=
  gaussianShepardWeight_pos example3Center example3Width m x

/-- Each Shepard weight in the three-center 2D Gaussian benchmark is strictly less than $1$
everywhere on $\mathbb{R}^2$. -/
theorem example3_gaussianShepardWeight_lt_one (m : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianShepardWeight example3Center example3Width m x < 1 :=
  gaussianShepardWeight_lt_one example3Center example3Width m x

/-- The three Shepard weights in the 2D Gaussian benchmark sum to $1$ at every point
$\mathbf{x} \in \mathbb{R}^2$. -/
theorem example3_sum_gaussianShepardWeight_eq_one (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ m : Fin 3, gaussianShepardWeight example3Center example3Width m x = 1 :=
  sum_gaussianShepardWeight_eq_one example3Center example3Width x

/-- Each Shepard weight in the three-center 2D Gaussian benchmark is globally $C^\infty$ smooth. -/
theorem example3_contDiff_gaussianShepardWeight (m : Fin 3) :
    ContDiff ℝ ⊤ (gaussianShepardWeight example3Center example3Width m) :=
  contDiff_gaussianShepardWeight example3Center example3Width m

/-- Convex-hull enclosure $\min_m \beta_m \le \sum_{m=1}^3 \beta_m w_m(\mathbf{x}) \le
\max_m \beta_m$ for the three-center 2D Shepard-normalized Gaussian surrogate. -/
theorem example3_rbfSurrogate_gaussianShepardWeight_bounds (β : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Finset.univ.inf' Finset.univ_nonempty β ≤
        rbfSurrogate (gaussianShepardWeight example3Center example3Width) β x ∧
      rbfSurrogate (gaussianShepardWeight example3Center example3Width) β x ≤
        Finset.univ.sup' Finset.univ_nonempty β :=
  ⟨inf'_le_rbfSurrogate_gaussianShepardWeight example3Center example3Width β x,
   rbfSurrogate_gaussianShepardWeight_le_sup' example3Center example3Width β x⟩

/-- **Amplitude amplification of the unnormalized three-center superposition**: for unit weights
$\beta = (1, 1, 1)$, the raw Gaussian superposition $\sum_{m=1}^3 \varphi_m(\mathbf{c}_1)$ at the
first center $\mathbf{c}_1 = (0.3, 0.3)$ strictly exceeds $1$. -/
theorem one_lt_example3_unnormalized_rbfSurrogate :
    1 < rbfSurrogate (fun m ↦ gaussianRBF (example3Center m) (example3Width m))
      (fun _ ↦ 1) (example3Center 0) := by
  rw [rbfSurrogate_def, Fin.sum_univ_three]
  simp only [one_mul, gaussianRBF_self]
  linarith [gaussianRBF_pos (example3Center 1) (example3Width 1) (example3Center 0),
    gaussianRBF_pos (example3Center 2) (example3Width 2) (example3Center 0)]

/-- Under unit weights $\beta = (1, 1, 1)$, the Shepard-normalized three-center Gaussian
reconstruction equals $1$ at every point $\mathbf{x} \in \mathbb{R}^2$. -/
theorem example3_shepard_rbfSurrogate_const_one (x : EuclideanSpace ℝ (Fin 2)) :
    rbfSurrogate (gaussianShepardWeight example3Center example3Width) (fun _ ↦ 1) x = 1 :=
  rbfSurrogate_gaussianShepardWeight_const example3Center example3Width 1 x

/-- Direct contrast between unnormalized overlap amplification above $\max_m \beta_m = 1$ at
`example3Center 0` and exact unit reconstruction everywhere under Shepard normalization. -/
theorem example3_overshoot_vs_shepard_unity :
    Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 3 ↦ (1 : ℝ)) <
        rbfSurrogate (fun m ↦ gaussianRBF (example3Center m) (example3Width m))
          (fun _ ↦ 1) (example3Center 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        rbfSurrogate (gaussianShepardWeight example3Center example3Width) (fun _ ↦ 1) x = 1 := by
  refine ⟨?_, example3_shepard_rbfSurrogate_const_one⟩
  rw [Finset.sup'_const Finset.univ_nonempty]
  exact one_lt_example3_unnormalized_rbfSurrogate

end Papers.arxiv_2605_16564

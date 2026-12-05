module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixia Lin, Ziyang Zeng, Yangjing Zhang,
   "Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data",
   arXiv:2602.14480 (2026-02-16), https://arxiv.org/abs/2602.14480v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14480/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2602_14480.Model

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Operator Reformulation, Laplacians, and Kronecker Linear Systems for MultiGGFL

This module formalizes the compact operator reformulation,
three-block constrained reformulation, temporal and spatial graph
Laplacians `L_P = Pᵀ P` and `L_Q = B Bᵀ` (bridged to `SimpleGraph.lapMatrix`), and the matrix
and Kronecker-vectorized linear systems (`\label{eq: linear system}` and
`\label{eq: vec linear system}`, bridged to `Matrix.vecLinearEquiv`) from Section 4
(`\label{sec: alg}`, lines 454–535 and 755–800 of `GGFL_arxiv.tex`)
of `arXiv:2602.14480v1`.

## Main declarations

* **Difference operators & regularizers**: `tempDiffMatrix`, `tempDiffOp`, `tempReg`,
  `tempReg_tempDiffOp`, `spatialEdgeOfFin`, `incidenceMatrix`, `spatialDiffOp`, `spatialReg`,
  `spatialReg_spatialDiffOp`, `quadLoss`, `gradQuadLoss`, `hasGradientAt_quadLoss`,
  `sparseGroupReg`.
* **Compact & constrained reformulations**: `multiGgflReforUnconsObj`,
  `multiGgflReforUnconsObj_eq_multiGgflObj`, `multiGgflConstrainedObj`,
  `multiGgflConstrainedObj_eq_of_feasible`.
* **Laplacians & Step-1 linear systems**: `tempLaplacian`, `tempLaplacian_apply`,
  `spatialLaplacian`, `spatialLaplacian_apply`, `spatialLaplacian_eq_lapMatrix`, `step1LinOp`,
  `step1LinEquiv`, `matVecEquiv`, `matVecEquiv_ofLp`, `matVecEquiv_symm_eq`,
  `kroneckerSystemMatrix`, `matVecEquiv_step1LinOp`.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`, Section `\label{sec: alg}`:
* Compact reformulation `\label{eq: prob-multi-refor-uncons}`: `tempDiffMatrix`, `tempDiffOp`,
  `tempReg`, `incidenceMatrix`, `spatialDiffOp`, `spatialReg`, `quadLoss`, `sparseGroupReg`,
  `multiGgflReforUnconsObj_eq_multiGgflObj`.
* Constrained reformulation `\label{prob-multi-refor}`: `multiGgflConstrainedObj`,
  `multiGgflConstrainedObj_eq_of_feasible`.
* Laplacians & linear systems `\label{eq: linear system}`, `\label{eq: vec linear system}`:
  `tempLaplacian`, `tempLaplacian_apply`, `spatialLaplacian`, `spatialLaplacian_apply`,
  `step1LinOp`, `step1LinEquiv`, `matVecEquiv`, `kroneckerSystemMatrix`,
  `matVecEquiv_step1LinOp`. In Section 4.2 (`GGFL_arxiv.tex`, lines 764 and 774), the spatial
  incidence matrix is written `Q` (reusing the letter of `\mathcal{Q}`), whereas Section 4.1
  (line 493) calls the same node-arc incidence matrix `B`; both are formalized via
  `incidenceMatrix G`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix.Norms.Frobenius Papers.arxiv_2602_14480 Matrix Kronecker ENNReal NNReal
  InnerProductSpace

/-! ### 1. Temporal Difference Matrix `P`, Incidence Matrix `B`, and Block Operators -/

/-- The `(t - 1) × t` first-order temporal difference matrix `P` with `P_{i, i} = 1` and
`P_{i, i + 1} = -1`. -/
def tempDiffMatrix (t : ℕ) : Matrix (Fin (t - 1)) (Fin t) ℝ :=
  Matrix.of fun i j ↦ if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0

/-- Definitional expansion of `tempDiffMatrix`. -/
theorem tempDiffMatrix_def (t : ℕ) :
    tempDiffMatrix t =
      Matrix.of fun i j ↦ if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0 := rfl

/-- Entrywise evaluation of `tempDiffMatrix`. -/
@[simp, grind =]
theorem tempDiffMatrix_apply (t : ℕ) (i : Fin (t - 1)) (j : Fin t) :
    tempDiffMatrix t i j = if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0 := rfl

/-- Left-multiplication by `tempDiffMatrix t` computes row differences `tempDiffRow`. -/
theorem tempDiffMatrix_mul_apply {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ)
    (i : Fin (t - 1)) (j : Fin s) :
    (tempDiffMatrix t * θ) i j = tempDiffRow θ i j := by
  have hi0 : i.1 < t := by omega
  have hi1 : i.1 + 1 < t := by omega
  let k₀ : Fin t := ⟨i.1, hi0⟩
  let k₁ : Fin t := ⟨i.1 + 1, hi1⟩
  have hne : k₀ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
  rw [Matrix.mul_apply, tempDiffRow_apply,
    Finset.sum_eq_add k₀ k₁ hne (fun k _ hk ↦ by
      have h0 : k.1 ≠ i.1 := fun h ↦ hk.1 (Fin.ext h)
      have h1 : k.1 ≠ i.1 + 1 := fun h ↦ hk.2 (Fin.ext h)
      simp [h0, h1])
      (fun h ↦ absurd (Finset.mem_univ k₀) h) (fun h ↦ absurd (Finset.mem_univ k₁) h)]
  simp [k₀, k₁, sub_eq_add_neg]

private lemma frobenius_norm_mul_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hnn : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg A) (norm_nonneg B)
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, mul_pow, ← sq]
    calc ∑ i : Fin m, ∑ j : Fin n, ((A * B) i j) ^ 2
        ≤ ∑ i : Fin m, ∑ j : Fin n,
            (∑ l : Fin k, A i l ^ 2) * (∑ l : Fin k, B l j ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Matrix.mul_apply]
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l ↦ A i l) (fun l ↦ B l j)
      _ = (∑ i : Fin m, ∑ l : Fin k, A i l ^ 2) * (∑ l : Fin k, ∑ j : Fin n, B l j ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1; exact Finset.sum_comm
  exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Linear temporal difference operator `𝒫 : ℝ^{t × s × m} →L[ℝ] ℝ^{(t - 1) × s × m}` acting
slice-by-slice via `Θ^{(r)} ↦ P * Θ^{(r)}`. -/
noncomputable def tempDiffOp (t s m : ℕ) :
    MultiTensor t s m →L[ℝ] MultiTensor (t - 1) s m :=
  ({ toFun := fun Θ ↦ WithLp.toLp 2 fun r ↦ tempDiffMatrix t * Θ r
     map_add' := fun Θ₁ Θ₂ ↦ by ext r i j; simp [Matrix.mul_add]
     map_smul' := fun c Θ ↦ by ext r i j; simp [Matrix.mul_smul] } :
    MultiTensor t s m →ₗ[ℝ] MultiTensor (t - 1) s m).mkContinuous
    ‖tempDiffMatrix t‖ fun Θ ↦ by
      have hnn : 0 ≤ ‖tempDiffMatrix t‖ * ‖Θ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : ‖WithLp.toLp 2 (fun r : Fin m ↦ tempDiffMatrix t * Θ r)‖ ^ 2 ≤
          (‖tempDiffMatrix t‖ * ‖Θ‖) ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2, mul_pow, Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        calc ‖tempDiffMatrix t * Θ r‖ ^ 2
            ≤ (‖tempDiffMatrix t‖ * ‖Θ r‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul_le _ _) 2
          _ = ‖tempDiffMatrix t‖ ^ 2 * ‖Θ r‖ ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Definitional expansion of `tempDiffOp`. -/
theorem tempDiffOp_def (t s m : ℕ) (Θ : MultiTensor t s m) :
    tempDiffOp t s m Θ = WithLp.toLp 2 fun r ↦ tempDiffMatrix t * Θ r := rfl

/-- Slice evaluation of `tempDiffOp`. -/
@[simp, grind =]
theorem tempDiffOp_apply (t s m : ℕ) (Θ : MultiTensor t s m) (r : Fin m) :
    tempDiffOp t s m Θ r = tempDiffMatrix t * Θ r := rfl

/-- Adjoint formula `(𝒫^* W)^{(r)} = Pᵀ * W^{(r)}` for `tempDiffOp`. -/
@[simp]
theorem tempDiffOp_adjoint_apply (t s m : ℕ) (W : MultiTensor (t - 1) s m) (r : Fin m) :
    (tempDiffOp t s m).adjoint W r = (tempDiffMatrix t)ᵀ * W r := by
  apply ext_inner_left ℝ; intro θ
  let Θ : MultiTensor t s m := WithLp.toLp 2 fun r' ↦ if r' = r then θ else 0
  have h1 : ⟪Θ, (tempDiffOp t s m).adjoint W⟫_ℝ = ⟪θ, (tempDiffOp t s m).adjoint W r⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single r]
    · simp [Θ]
    · intro r' _ hr'; simp [Θ, hr']
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have h2 : ⟪tempDiffOp t s m Θ, W⟫_ℝ = ⟪tempDiffMatrix t * θ, W r⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single r]
    · simp [Θ]
    · intro r' _ hr'; simp [Θ, hr']
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have hadj : ⟪Θ, (tempDiffOp t s m).adjoint W⟫_ℝ = ⟪tempDiffOp t s m Θ, W⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right (tempDiffOp t s m) Θ W
  rw [← h1, hadj, h2]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
  have hL : (∑ i : Fin (t - 1), ∑ j : Fin s,
      (∑ k : Fin t, tempDiffMatrix t i k * θ k j) * W r i j) =
      ∑ i : Fin (t - 1), ∑ j : Fin s, ∑ k : Fin t, tempDiffMatrix t i k * θ k j * W r i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
  have hR : (∑ k : Fin t, ∑ j : Fin s, θ k j * ∑ i : Fin (t - 1), tempDiffMatrix t i k * W r i j) =
      ∑ k : Fin t, ∑ j : Fin s, ∑ i : Fin (t - 1), θ k j * (tempDiffMatrix t i k * W r i j) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  rw [hL, hR, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Temporal regularizer `Ω(W) = λ_t ∑_{r, i} ‖W^{(r)}_{i·}‖_p` on slack tensor `W`. -/
noncomputable def tempReg {t s m : ℕ} (p : ℝ≥0∞) (lamt : ℝ)
    (W : MultiTensor (t - 1) s m) : ℝ :=
  lamt * ∑ r : Fin m, ∑ i : Fin (t - 1), ‖WithLp.toLp p (fun j : Fin s ↦ W r i j)‖

/-- Definitional expansion of `tempReg`. -/
theorem tempReg_def {t s m : ℕ} (p : ℝ≥0∞) (lamt : ℝ) (W : MultiTensor (t - 1) s m) :
    tempReg p lamt W =
      lamt * ∑ r : Fin m, ∑ i : Fin (t - 1), ‖WithLp.toLp p (fun j : Fin s ↦ W r i j)‖ := rfl

/-- Evaluating `tempReg` on `tempDiffOp t s m Θ` recovers the temporal penalty in `multiGgflObj`. -/
@[simp]
theorem tempReg_tempDiffOp {t s m : ℕ} (p : ℝ≥0∞) (lamt : ℝ) (Θ : MultiTensor t s m) :
    tempReg p lamt (tempDiffOp t s m Θ) =
      lamt * ∑ r : Fin m, ∑ i : Fin (t - 1), ‖WithLp.toLp p (tempDiffRow (Θ r) i)‖ := by
  simp only [tempReg_def, tempDiffOp_apply]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; ext j; exact tempDiffMatrix_mul_apply (Θ r) i j

/-- Canonical `Fin |ℰ|` indexing of oriented spatial edges `(j, j')` (`j < j'`, `G.Adj j j'`). -/
noncomputable def spatialEdgeOfFin {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] :
    Fin (Fintype.card (SpatialEdge G)) ≃ SpatialEdge G :=
  (Fintype.equivFin (SpatialEdge G)).symm

/-- Oriented node-arc incidence matrix `B ∈ ℝ^{s × |ℰ|}` of a simple graph `G` on `Fin s`,
with `B_{j, e} = 1`, `B_{j', e} = -1` for `e = (j, j')` (`j < j'`), and `0` elsewhere. -/
noncomputable def incidenceMatrix {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] :
    Matrix (Fin s) (Fin (Fintype.card (SpatialEdge G))) ℝ :=
  Matrix.of fun k idx ↦
    let e := spatialEdgeOfFin G idx
    if k = e.1.1 then 1 else if k = e.1.2 then -1 else 0

/-- Definitional expansion of `incidenceMatrix`. -/
theorem incidenceMatrix_def {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] :
    incidenceMatrix G =
      Matrix.of fun k idx ↦
        let e := spatialEdgeOfFin G idx
        if k = e.1.1 then 1 else if k = e.1.2 then -1 else 0 := rfl

/-- Entrywise evaluation of `incidenceMatrix`. -/
@[simp, grind =]
theorem incidenceMatrix_apply {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (k : Fin s) (idx : Fin (Fintype.card (SpatialEdge G))) :
    incidenceMatrix G k idx =
      if k = (spatialEdgeOfFin G idx).1.1 then 1
      else if k = (spatialEdgeOfFin G idx).1.2 then -1
      else 0 := rfl

/-- Right-multiplication by `incidenceMatrix G` computes column differences `spatialDiffCol`. -/
theorem mul_incidenceMatrix_apply {t s : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (θ : Matrix (Fin t) (Fin s) ℝ) (i : Fin t) (idx : Fin (Fintype.card (SpatialEdge G))) :
    (θ * incidenceMatrix G) i idx =
      spatialDiffCol θ (spatialEdgeOfFin G idx).1.1 (spatialEdgeOfFin G idx).1.2 i := by
  let e := spatialEdgeOfFin G idx
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
  rw [Matrix.mul_apply, spatialDiffCol_apply,
    Finset.sum_eq_add e.1.1 e.1.2 hne (fun k _ hk ↦ by simp [e, hk.1, hk.2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [e, hne.symm, sub_eq_add_neg]

/-- Linear spatial graph-difference operator `𝒬 : ℝ^{t × s × m} →L[ℝ] ℝ^{t × |ℰ| × m}` acting
slice-by-slice via `Θ^{(r)} ↦ Θ^{(r)} * B`. -/
noncomputable def spatialDiffOp {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (t m : ℕ) : MultiTensor t s m →L[ℝ] MultiTensor t (Fintype.card (SpatialEdge G)) m :=
  ({ toFun := fun Θ ↦ WithLp.toLp 2 fun r ↦ Θ r * incidenceMatrix G
     map_add' := fun Θ₁ Θ₂ ↦ by ext r i idx; simp [Matrix.add_mul]
     map_smul' := fun c Θ ↦ by ext r i idx; simp [Matrix.smul_mul] } :
    MultiTensor t s m →ₗ[ℝ] MultiTensor t (Fintype.card (SpatialEdge G)) m).mkContinuous
    ‖incidenceMatrix G‖ fun Θ ↦ by
      have hnn : 0 ≤ ‖incidenceMatrix G‖ * ‖Θ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : ‖WithLp.toLp 2 (fun r : Fin m ↦ Θ r * incidenceMatrix G)‖ ^ 2 ≤
          (‖incidenceMatrix G‖ * ‖Θ‖) ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2, mul_pow, Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        calc ‖Θ r * incidenceMatrix G‖ ^ 2
            ≤ (‖Θ r‖ * ‖incidenceMatrix G‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul_le _ _) 2
          _ = ‖incidenceMatrix G‖ ^ 2 * ‖Θ r‖ ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Definitional expansion of `spatialDiffOp`. -/
theorem spatialDiffOp_def {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (t m : ℕ) (Θ : MultiTensor t s m) :
    spatialDiffOp G t m Θ = WithLp.toLp 2 fun r ↦ Θ r * incidenceMatrix G := rfl

/-- Slice evaluation of `spatialDiffOp`. -/
@[simp, grind =]
theorem spatialDiffOp_apply {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (t m : ℕ) (Θ : MultiTensor t s m) (r : Fin m) :
    spatialDiffOp G t m Θ r = Θ r * incidenceMatrix G := rfl

/-- Adjoint formula `(𝒬^* Z)^{(r)} = Z^{(r)} * Bᵀ` for `spatialDiffOp`. -/
@[simp]
theorem spatialDiffOp_adjoint_apply {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (t m : ℕ) (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m) (r : Fin m) :
    (spatialDiffOp G t m).adjoint Z r = Z r * (incidenceMatrix G)ᵀ := by
  apply ext_inner_left ℝ; intro θ
  let Θ : MultiTensor t s m := WithLp.toLp 2 fun r' ↦ if r' = r then θ else 0
  have h1 : ⟪Θ, (spatialDiffOp G t m).adjoint Z⟫_ℝ =
      ⟪θ, (spatialDiffOp G t m).adjoint Z r⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single r]
    · simp [Θ]
    · intro r' _ hr'; simp [Θ, hr']
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have h2 : ⟪spatialDiffOp G t m Θ, Z⟫_ℝ = ⟪θ * incidenceMatrix G, Z r⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single r]
    · simp [Θ]
    · intro r' _ hr'; simp [Θ, hr']
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have hadj : ⟪Θ, (spatialDiffOp G t m).adjoint Z⟫_ℝ = ⟪spatialDiffOp G t m Θ, Z⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right (spatialDiffOp G t m) Θ Z
  rw [← h1, hadj, h2]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Spatial graph regularizer `Φ(Z) = λ_g ∑_{r, e} w_e ‖Z^{(r)}_{·e}‖_q` on slack tensor `Z`. -/
noncomputable def spatialReg {t s m : ℕ} (q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (lamg : ℝ)
    (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m) : ℝ :=
  lamg * ∑ r : Fin m, ∑ idx : Fin (Fintype.card (SpatialEdge G)),
    w (spatialEdgeOfFin G idx) * ‖WithLp.toLp q (fun i : Fin t ↦ Z r i idx)‖

/-- Definitional expansion of `spatialReg`. -/
theorem spatialReg_def {t s m : ℕ} (q : ℝ≥0∞) (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (lamg : ℝ) (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m) :
    spatialReg q G w lamg Z =
      lamg * ∑ r : Fin m, ∑ idx : Fin (Fintype.card (SpatialEdge G)),
        w (spatialEdgeOfFin G idx) * ‖WithLp.toLp q (fun i : Fin t ↦ Z r i idx)‖ := rfl

/-- Evaluating `spatialReg` on `spatialDiffOp G t m Θ` recovers the spatial penalty in
`multiGgflObj`. -/
@[simp]
theorem spatialReg_spatialDiffOp {t s m : ℕ} (q : ℝ≥0∞) (G : SimpleGraph (Fin s))
    [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (lamg : ℝ) (Θ : MultiTensor t s m) :
    spatialReg q G w lamg (spatialDiffOp G t m Θ) =
      lamg * ∑ r : Fin m, ∑ e : SpatialEdge G,
        w e * ‖WithLp.toLp q (spatialDiffCol (Θ r) e.1.1 e.1.2)‖ := by
  simp only [spatialReg_def]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Fintype.sum_equiv (spatialEdgeOfFin G) _ _ fun idx ↦ ?_
  congr 2; ext i; exact mul_incidenceMatrix_apply (Θ r) i idx

/-! ### 2. Smooth Loss, Cross-Task Regularizer, and Reformulation Equivalences -/

/-- Smooth multi-task least-squares loss `ℓ(Θ) = (1 / 2) ∑_r ‖y^{(r)} - 𝒳(Θ^{(r)})‖₂²`. -/
noncomputable def quadLoss {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (Θ : MultiTensor t s m) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin m, ‖y r - predOp X (Θ r)‖ ^ 2

/-- Definitional expansion of `quadLoss`. -/
theorem quadLoss_def {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (Θ : MultiTensor t s m) :
    quadLoss X y Θ = (1 / 2 : ℝ) * ∑ r : Fin m, ‖y r - predOp X (Θ r)‖ ^ 2 := rfl

/-- Exact Hilbert-space gradient `∇ℓ(Θ)` with `r`-th slice `𝒳^*(𝒳(Θ^{(r)}) - y^{(r)})`. -/
noncomputable def gradQuadLoss {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (Θ : MultiTensor t s m) : MultiTensor t s m :=
  WithLp.toLp 2 fun r ↦ (predOp X).adjoint (predOp X (Θ r) - y r)

/-- Definitional expansion of `gradQuadLoss`. -/
theorem gradQuadLoss_def {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (Θ : MultiTensor t s m) :
    gradQuadLoss X y Θ = WithLp.toLp 2 fun r ↦ (predOp X).adjoint (predOp X (Θ r) - y r) := rfl

/-- Slice evaluation of `gradQuadLoss`. -/
@[simp, grind =]
theorem gradQuadLoss_apply {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (Θ : MultiTensor t s m) (r : Fin m) :
    gradQuadLoss X y Θ r = (predOp X).adjoint (predOp X (Θ r) - y r) := rfl

/-- Exact Fréchet gradient `HasGradientAt (quadLoss X y) (gradQuadLoss X y Θ) Θ`. -/
theorem hasGradientAt_quadLoss {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (Θ : MultiTensor t s m) :
    HasGradientAt (quadLoss X y) (gradQuadLoss X y Θ) Θ := by
  rw [hasGradientAt_iff_isLittleO]
  have hrem (Θ' : MultiTensor t s m) :
      quadLoss X y Θ' - quadLoss X y Θ - ⟪gradQuadLoss X y Θ, Θ' - Θ⟫_ℝ =
        (1 / 2 : ℝ) * ∑ r : Fin m, ‖predOp X (Θ' r - Θ r)‖ ^ 2 := by
    simp only [quadLoss_def, PiLp.inner_apply, gradQuadLoss_apply]
    have hterm (r : Fin m) :
        (1 / 2 : ℝ) * ‖y r - predOp X (Θ' r)‖ ^ 2 - (1 / 2 : ℝ) * ‖y r - predOp X (Θ r)‖ ^ 2 -
          ⟪(predOp X).adjoint (predOp X (Θ r) - y r), (Θ' - Θ) r⟫_ℝ =
        (1 / 2 : ℝ) * ‖predOp X (Θ' r - Θ r)‖ ^ 2 := by
      have hadj : ⟪(predOp X).adjoint (predOp X (Θ r) - y r), (Θ' - Θ) r⟫_ℝ =
          ⟪predOp X (Θ r) - y r, predOp X (Θ' r - Θ r)⟫_ℝ := by
        simp only [predOp_adjoint_apply, Matrix.frobenius_real_inner_eq_sum_mul,
          PiLp.inner_apply, predOp_apply, RCLike.inner_apply, conj_trivial]
        have hsum_ij (i : Fin t) (j : Fin s) :
            (∑ k : Fin n, (predOp X (Θ r) - y r) k • X k) i j =
              ∑ k : Fin n, (predOp X (Θ r) - y r) k * X k i j := by
          rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ rfl
        simp_rw [hsum_ij, Finset.sum_mul]
        calc ∑ i : Fin t, ∑ j : Fin s, ∑ k : Fin n,
                (predOp X (Θ r) - y r) k * X k i j * (Θ' - Θ) r i j
            = ∑ i : Fin t, ∑ k : Fin n, ∑ j : Fin s,
                (predOp X (Θ r) - y r) k * X k i j * (Θ' - Θ) r i j :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ k : Fin n, (predOp X (Θ r) - y r) k *
                ∑ i : Fin t, ∑ j : Fin s, X k i j * (Θ'.ofLp r - Θ.ofLp r) i j := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              change (predOp X (Θ r) - y r) k * X k i j * (Θ' - Θ).ofLp r i j =
                (predOp X (Θ r) - y r) k * (X k i j * (Θ' - Θ).ofLp r i j)
              ring
          _ = ∑ k : Fin n, ∑ i : Fin t, ∑ j : Fin s,
                X k i j * (Θ'.ofLp r - Θ.ofLp r) i j * (predOp X (Θ r) - y r) k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hdiff : y r - predOp X (Θ' r) =
          (y r - predOp X (Θ r)) - predOp X (Θ' r - Θ r) := by
        rw [map_sub]; abel
      have hnorm : ‖y r - predOp X (Θ' r)‖ ^ 2 =
          ‖y r - predOp X (Θ r)‖ ^ 2 -
            2 * ⟪y r - predOp X (Θ r), predOp X (Θ' r - Θ r)⟫_ℝ +
            ‖predOp X (Θ' r - Θ r)‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real]
      have hneg : ⟪y r - predOp X (Θ r), predOp X (Θ' r - Θ r)⟫_ℝ =
          -⟪predOp X (Θ r) - y r, predOp X (Θ' r - Θ r)⟫_ℝ := by
        rw [← inner_neg_left, neg_sub]
      rw [hadj, hnorm, hneg]; ring
    calc (1 / 2 : ℝ) * ∑ r : Fin m, ‖y r - predOp X (Θ' r)‖ ^ 2 -
          (1 / 2 : ℝ) * ∑ r : Fin m, ‖y r - predOp X (Θ r)‖ ^ 2 -
          ∑ r : Fin m, ⟪(predOp X).adjoint (predOp X (Θ r) - y r), (Θ' - Θ) r⟫_ℝ
        = ∑ r : Fin m, ((1 / 2 : ℝ) * ‖y r - predOp X (Θ' r)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖y r - predOp X (Θ r)‖ ^ 2 -
            ⟪(predOp X).adjoint (predOp X (Θ r) - y r), (Θ' - Θ) r⟫_ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ r : Fin m, (1 / 2 : ℝ) * ‖predOp X (Θ' r - Θ r)‖ ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = (1 / 2 : ℝ) * ∑ r : Fin m, ‖predOp X (Θ' r - Θ r)‖ ^ 2 := by
          rw [Finset.mul_sum]
  let gramNormSq : ℝ := ∑ k : Fin n, ‖X k‖ ^ 2
  let C : ℝ := (1 / 2 : ℝ) * (m : ℝ) * gramNormSq
  have hbound (Θ' : MultiTensor t s m) :
      ‖quadLoss X y Θ' - quadLoss X y Θ - ⟪gradQuadLoss X y Θ, Θ' - Θ⟫_ℝ‖ ≤
        C * ‖Θ' - Θ‖ * ‖Θ' - Θ‖ := by
    rw [hrem, Real.norm_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    have hsum : ∑ r : Fin m, ‖predOp X (Θ' r - Θ r)‖ ^ 2 ≤
        (m : ℝ) * (gramNormSq * ‖Θ' - Θ‖ ^ 2) := by
      calc ∑ r : Fin m, ‖predOp X (Θ' r - Θ r)‖ ^ 2
          ≤ ∑ _r : Fin m, gramNormSq * ‖Θ' - Θ‖ ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hr_le : ‖Θ' r - Θ r‖ ≤ ‖Θ' - Θ‖ := PiLp.norm_apply_le (Θ' - Θ) r
            calc ‖predOp X (Θ' r - Θ r)‖ ^ 2
                = ∑ k : Fin n, ‖⟪X k, Θ' r - Θ r⟫_ℝ‖ ^ 2 := by
                  simp only [PiLp.norm_sq_eq_of_L2, predOp_apply]
              _ ≤ ∑ k : Fin n, (‖X k‖ * ‖Θ' - Θ‖) ^ 2 := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  have hcs : ‖⟪X k, Θ' r - Θ r⟫_ℝ‖ ≤ ‖X k‖ * ‖Θ' - Θ‖ :=
                    (abs_real_inner_le_norm _ _).trans
                      (mul_le_mul_of_nonneg_left hr_le (norm_nonneg _))
                  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
              _ = gramNormSq * ‖Θ' - Θ‖ ^ 2 := by
                  simp_rw [mul_pow, ← Finset.sum_mul, gramNormSq]
        _ = (m : ℝ) * (gramNormSq * ‖Θ' - Θ‖ ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (1 / 2 : ℝ) * ∑ r : Fin m, ‖predOp X (Θ' r - Θ r)‖ ^ 2
        ≤ (1 / 2 : ℝ) * ((m : ℝ) * (gramNormSq * ‖Θ' - Θ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = C * ‖Θ' - Θ‖ * ‖Θ' - Θ‖ := by dsimp [C]; ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hC0 : C = 0
  · refine Filter.Eventually.of_forall fun Θ' ↦ ?_
    have hb := hbound Θ'
    rw [hC0, zero_mul, zero_mul] at hb
    exact hb.trans (mul_nonneg hc.le (norm_nonneg _))
  · have hCpos : 0 < C := lt_of_le_of_ne (by dsimp [C, gramNormSq]; positivity) (Ne.symm hC0)
    filter_upwards [Metric.ball_mem_nhds Θ (div_pos hc hCpos)] with Θ' hΘ'
    rw [Metric.mem_ball, dist_eq_norm] at hΘ'
    have hle : C * ‖Θ' - Θ‖ ≤ c := by
      have := (lt_div_iff₀ hCpos).mp hΘ'
      linarith
    calc ‖quadLoss X y Θ' - quadLoss X y Θ - ⟪gradQuadLoss X y Θ, Θ' - Θ⟫_ℝ‖
        ≤ C * ‖Θ' - Θ‖ * ‖Θ' - Θ‖ := hbound Θ'
      _ ≤ c * ‖Θ' - Θ‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Cross-task sparse group Lasso regularizer
`Ψ(U) = ∑_{i, j} (λ₁ ‖U_{[ij]}‖₁ + λ₂ ‖U_{[ij]}‖₂)`. -/
noncomputable def sparseGroupReg {t s m : ℕ} (lam1 lam2 : ℝ) (U : MultiTensor t s m) : ℝ :=
  ∑ i : Fin t, ∑ j : Fin s,
    (lam1 * ‖WithLp.toLp 1 (taskTube U i j).ofLp‖ + lam2 * ‖taskTube U i j‖)

/-- Definitional expansion of `sparseGroupReg`. -/
theorem sparseGroupReg_def {t s m : ℕ} (lam1 lam2 : ℝ) (U : MultiTensor t s m) :
    sparseGroupReg lam1 lam2 U =
      ∑ i : Fin t, ∑ j : Fin s,
        (lam1 * ‖WithLp.toLp 1 (taskTube U i j).ofLp‖ + lam2 * ‖taskTube U i j‖) := rfl

/-- Compact unconstrained composite objective `ℓ(Θ) + Ω(𝒫Θ) + Φ(𝒬Θ) + Ψ(Θ)` in
`\label{eq: prob-multi-refor-uncons}`. -/
noncomputable def multiGgflReforUnconsObj {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (Θ : MultiTensor t s m) : ℝ :=
  quadLoss X y Θ + tempReg p lamt (tempDiffOp t s m Θ) +
    spatialReg q G w lamg (spatialDiffOp G t m Θ) + sparseGroupReg lam1 lam2 Θ

/-- Definitional expansion of `multiGgflReforUnconsObj`. -/
theorem multiGgflReforUnconsObj_def {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (Θ : MultiTensor t s m) :
    multiGgflReforUnconsObj p q G w X y lam1 lam2 lamt lamg Θ =
      quadLoss X y Θ + tempReg p lamt (tempDiffOp t s m Θ) +
        spatialReg q G w lamg (spatialDiffOp G t m Θ) + sparseGroupReg lam1 lam2 Θ := rfl

/-- Exact equality between `\label{eq: prob-multi-refor-uncons}` and `multiGgflObj`. -/
theorem multiGgflReforUnconsObj_eq_multiGgflObj {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (Θ : MultiTensor t s m) :
    multiGgflReforUnconsObj p q G w X y lam1 lam2 lamt lamg Θ =
      multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ := by
  rw [multiGgflReforUnconsObj_def, quadLoss_def, tempReg_tempDiffOp, spatialReg_spatialDiffOp,
    sparseGroupReg_def, multiGgflObj_eq_combined]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Three-block separable objective `F(Θ, W, Z, U) = ℓ(Θ) + Ω(W) + Φ(Z) + Ψ(U)` in
`\label{prob-multi-refor}`. -/
noncomputable def multiGgflConstrainedObj {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (Θ : MultiTensor t s m)
    (W : MultiTensor (t - 1) s m) (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m)
    (U : MultiTensor t s m) : ℝ :=
  quadLoss X y Θ + tempReg p lamt W + spatialReg q G w lamg Z + sparseGroupReg lam1 lam2 U

/-- Definitional expansion of `multiGgflConstrainedObj`. -/
theorem multiGgflConstrainedObj_def {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (Θ : MultiTensor t s m)
    (W : MultiTensor (t - 1) s m) (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m)
    (U : MultiTensor t s m) :
    multiGgflConstrainedObj p q G w X y lam1 lam2 lamt lamg Θ W Z U =
      quadLoss X y Θ + tempReg p lamt W + spatialReg q G w lamg Z +
        sparseGroupReg lam1 lam2 U := rfl

/-- On the feasible affine subspace `𝒫Θ = W`, `𝒬Θ = Z`, `Θ = U`, `multiGgflConstrainedObj`
coincides with `multiGgflObj`. -/
theorem multiGgflConstrainedObj_eq_of_feasible {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) {Θ : MultiTensor t s m}
    {W : MultiTensor (t - 1) s m} {Z : MultiTensor t (Fintype.card (SpatialEdge G)) m}
    {U : MultiTensor t s m}
    (hW : tempDiffOp t s m Θ = W) (hZ : spatialDiffOp G t m Θ = Z) (hU : Θ = U) :
    multiGgflConstrainedObj p q G w X y lam1 lam2 lamt lamg Θ W Z U =
      multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ := by
  rw [← hW, ← hZ, ← hU]
  exact multiGgflReforUnconsObj_eq_multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ

/-! ### 3. Temporal and Spatial Laplacians and Step-1 Linear Systems -/

/-- Temporal chain Laplacian `L_P = Pᵀ P ∈ ℝ^{t × t}`. -/
def tempLaplacian (t : ℕ) : Matrix (Fin t) (Fin t) ℝ :=
  (tempDiffMatrix t)ᵀ * tempDiffMatrix t

/-- Definitional expansion of `tempLaplacian`. -/
theorem tempLaplacian_def (t : ℕ) :
    tempLaplacian t = (tempDiffMatrix t)ᵀ * tempDiffMatrix t := rfl

/-- Explicit tridiagonal entry formula for `L_P = Pᵀ P` (lines 776–781 of `GGFL_arxiv.tex`). -/
theorem tempLaplacian_apply (t : ℕ) (i i' : Fin t) :
    tempLaplacian t i i' =
      if i = i' then (if t ≤ 1 then 0 else if i.1 = 0 ∨ i.1 = t - 1 then 1 else 2)
      else if Int.natAbs ((i : ℤ) - i') = 1 then -1
      else 0 := by
  rw [tempLaplacian_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, tempDiffMatrix_apply]
  by_cases h_eq : i = i'
  · subst h_eq; simp only [↓reduceIte]
    by_cases ht : t ≤ 1
    · simp only [ht, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ absurd k.2 (by omega)
    · simp only [ht, ↓reduceIte]
      have hterm (k : Fin (t - 1)) :
          (if i.1 = k.1 then (1 : ℝ) else if i.1 = k.1 + 1 then -1 else 0) *
            (if i.1 = k.1 then (1 : ℝ) else if i.1 = k.1 + 1 then -1 else 0) =
          (if k.1 = i.1 then (1 : ℝ) else 0) + (if k.1 + 1 = i.1 then (1 : ℝ) else 0) := by
        split_ifs <;> first | omega | norm_num
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : (∑ k : Fin (t - 1), if k.1 = i.1 then (1 : ℝ) else 0) =
          if i.1 = t - 1 then 0 else 1 := by
        by_cases hi_last : i.1 = t - 1
        · simp only [hi_last, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ by omega
        · simp only [hi_last, ↓reduceIte]
          let k₀ : Fin (t - 1) := ⟨i.1, by omega⟩
          rw [Finset.sum_eq_single k₀]
          · simp [k₀]
          · intro k _ hk; exact ite_eq_right fun h ↦ hk (Fin.ext h)
          · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
      have hs2 : (∑ k : Fin (t - 1), if k.1 + 1 = i.1 then (1 : ℝ) else 0) =
          if i.1 = 0 then 0 else 1 := by
        by_cases hi_zero : i.1 = 0
        · simp only [hi_zero, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ by omega
        · simp only [hi_zero, ↓reduceIte]
          let k₁ : Fin (t - 1) := ⟨i.1 - 1, by omega⟩
          rw [Finset.sum_eq_single k₁]
          · simp [k₁]; omega
          · intro k _ hk
            exact ite_eq_right fun h ↦ hk (Fin.ext (by dsimp [k₁]; omega))
          · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
      rw [hs1, hs2]; split_ifs <;> first | omega | norm_num
  · simp only [h_eq, ↓reduceIte]
    by_cases hadj : Int.natAbs ((i : ℤ) - i') = 1
    · simp only [hadj, ↓reduceIte]
      have hdir : i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1 := by omega
      rcases hdir with h1 | h2
      · let k₀ : Fin (t - 1) := ⟨i.1, by omega⟩
        rw [Finset.sum_eq_single k₀]
        · simp [k₀, ← h1]
        · intro k _ hk
          have hk_ne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
          have hk1_ne : k.1 + 1 ≠ i'.1 := by omega
          split_ifs <;> first | omega | ring
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
      · let k₁ : Fin (t - 1) := ⟨i'.1, by omega⟩
        rw [Finset.sum_eq_single k₁]
        · simp [k₁, ← h2]
        · intro k _ hk
          have hk_ne : k.1 ≠ i'.1 := fun h ↦ hk (Fin.ext h)
          have hk1_ne : k.1 + 1 ≠ i.1 := by omega
          split_ifs <;> first | omega | ring
        · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> first | omega | ring

/-- Spatial graph Laplacian `L_Q = B Bᵀ ∈ ℝ^{s × s}`. -/
noncomputable def spatialLaplacian {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] :
    Matrix (Fin s) (Fin s) ℝ :=
  incidenceMatrix G * (incidenceMatrix G)ᵀ

/-- Definitional expansion of `spatialLaplacian`. -/
theorem spatialLaplacian_def {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] :
    spatialLaplacian G = incidenceMatrix G * (incidenceMatrix G)ᵀ := rfl

/-- Explicit combinatorial Laplacian entry formula `(L_Q)_{j, j'} = deg(j)` on the diagonal,
`-1` on edges, and `0` elsewhere (lines 783–787 of `GGFL_arxiv.tex`). -/
theorem spatialLaplacian_apply {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (j j' : Fin s) :
    spatialLaplacian G j j' =
      if j = j' then ((Finset.univ.filter (G.Adj j)).card : ℝ)
      else if G.Adj j j' then -1 else 0 := by
  rw [spatialLaplacian_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, incidenceMatrix_apply]
  by_cases h_eq : j = j'
  · subst h_eq; simp only [↓reduceIte]
    have hterm (idx : Fin (Fintype.card (SpatialEdge G))) :
        (if j = (spatialEdgeOfFin G idx).1.1 then (1 : ℝ)
          else if j = (spatialEdgeOfFin G idx).1.2 then -1 else 0) *
        (if j = (spatialEdgeOfFin G idx).1.1 then (1 : ℝ)
          else if j = (spatialEdgeOfFin G idx).1.2 then -1 else 0) =
        if j ∈ s((spatialEdgeOfFin G idx).1.1, (spatialEdgeOfFin G idx).1.2) then 1 else 0 := by
      set e := spatialEdgeOfFin G idx
      have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
      simp only [Sym2.mem_iff]
      by_cases hj1 : j = e.1.1
      · subst hj1; simp [hne]
      · by_cases hj2 : j = e.1.2
        · subst hj2; simp [hj1]
        · simp [hj1, hj2]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij
      (fun (idx : Fin (Fintype.card (SpatialEdge G))) _ ↦
        if (spatialEdgeOfFin G idx).1.1 = j then (spatialEdgeOfFin G idx).1.2
        else (spatialEdgeOfFin G idx).1.1)
      (fun idx hidx ↦ ?_) (fun idx₁ hidx₁ idx₂ hidx₂ h ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hidx ⊢
      set e := spatialEdgeOfFin G idx
      rcases hidx with rfl | rfl
      · simp [e.2.2]
      · simp [ne_of_lt e.2.1, e.2.2.symm]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hidx₁ hidx₂
      apply (spatialEdgeOfFin G).injective
      apply (spatialEdgeEquivEdgeSet G).injective; apply Subtype.ext
      set e₁ := spatialEdgeOfFin G idx₁
      set e₂ := spatialEdgeOfFin G idx₂
      change s(e₁.1.1, e₁.1.2) = s(e₂.1.1, e₂.1.2)
      rcases hidx₁ with h1 | h1 <;> rcases hidx₂ with h2 | h2
      · simp only [h1.symm, h2.symm, ↓reduceIte] at h
        rw [Sym2.eq_iff]; exact Or.inl ⟨h1.symm.trans h2, h⟩
      · have h2ne : e₂.1.1 ≠ j := by rw [h2]; exact ne_of_lt e₂.2.1
        simp only [h1.symm, h2ne, ↓reduceIte] at h
        rw [Sym2.eq_iff]; exact Or.inr ⟨h1.symm.trans h2, h⟩
      · have h1ne : e₁.1.1 ≠ j := by rw [h1]; exact ne_of_lt e₁.2.1
        simp only [h1ne, h2.symm, ↓reduceIte] at h
        rw [Sym2.eq_iff]; exact Or.inr ⟨h, h1.symm.trans h2⟩
      · have h1ne : e₁.1.1 ≠ j := by rw [h1]; exact ne_of_lt e₁.2.1
        have h2ne : e₂.1.1 ≠ j := by rw [h2]; exact ne_of_lt e₂.2.1
        simp only [h1ne, h2ne, ↓reduceIte] at h
        rw [Sym2.eq_iff]; exact Or.inl ⟨h, h1.symm.trans h2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hne : j ≠ k := G.ne_of_adj hk
      let e : SpatialEdge G := (spatialEdgeEquivEdgeSet G).symm ⟨s(j, k), G.mem_edgeSet.mpr hk⟩
      let idx := (spatialEdgeOfFin G).symm e
      have hidx_e : spatialEdgeOfFin G idx = e := (spatialEdgeOfFin G).apply_symm_apply e
      have he_pair : s(e.1.1, e.1.2) = s(j, k) :=
        congrArg Subtype.val
          ((spatialEdgeEquivEdgeSet G).apply_symm_apply ⟨s(j, k), G.mem_edgeSet.mpr hk⟩)
      have hj_mem : j ∈ s((spatialEdgeOfFin G idx).1.1, (spatialEdgeOfFin G idx).1.2) := by
        rw [hidx_e, he_pair]; exact Sym2.mem_mk_left j k
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_mem⟩, ?_⟩
      rw [hidx_e]
      rw [Sym2.eq_iff] at he_pair
      rcases he_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, hne.symm]
  · simp only [h_eq, ↓reduceIte]
    by_cases hadj : G.Adj j j'
    · simp only [hadj, ↓reduceIte]
      let e₀ : SpatialEdge G := (spatialEdgeEquivEdgeSet G).symm ⟨s(j, j'), G.mem_edgeSet.mpr hadj⟩
      let idx₀ := (spatialEdgeOfFin G).symm e₀
      have hidx₀ : spatialEdgeOfFin G idx₀ = e₀ := (spatialEdgeOfFin G).apply_symm_apply e₀
      have he₀_pair : s(e₀.1.1, e₀.1.2) = s(j, j') :=
        congrArg Subtype.val
          ((spatialEdgeEquivEdgeSet G).apply_symm_apply ⟨s(j, j'), G.mem_edgeSet.mpr hadj⟩)
      rw [Finset.sum_eq_single idx₀]
      · rw [hidx₀]
        rcases lt_or_gt_of_ne h_eq with hlt | hgt
        · have he₀ : e₀ = ⟨(j, j'), hlt, hadj⟩ :=
            spatialEdgeEquivEdgeSet_symm_apply G hlt hadj
          simp [he₀, Ne.symm h_eq]
        · have he₀ : e₀ = ⟨(j', j), hgt, hadj.symm⟩ := by
            have hsym : (⟨s(j, j'), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) =
                ⟨s(j', j), G.mem_edgeSet.mpr hadj.symm⟩ := Subtype.ext Sym2.eq_swap
            dsimp [e₀]; rw [hsym]
            exact spatialEdgeEquivEdgeSet_symm_apply G hgt hadj.symm
          simp [he₀, h_eq]
      · intro idx _ hidx
        let e := spatialEdgeOfFin G idx
        have hsne : s(e.1.1, e.1.2) ≠ s(j, j') := by
          intro hs; apply hidx; apply (spatialEdgeOfFin G).injective
          rw [hidx₀]; apply (spatialEdgeEquivEdgeSet G).injective
          apply Subtype.ext; change s(e.1.1, e.1.2) = s(e₀.1.1, e₀.1.2); rw [hs, he₀_pair]
        have h1 : ¬ (j = e.1.1 ∧ j' = e.1.2) := by
          rintro ⟨rfl, rfl⟩; exact hsne rfl
        have h2 : ¬ (j = e.1.2 ∧ j' = e.1.1) := by
          rintro ⟨rfl, rfl⟩; exact hsne Sym2.eq_swap
        change (if j = e.1.1 then (1 : ℝ) else if j = e.1.2 then -1 else 0) *
          (if j' = e.1.1 then (1 : ℝ) else if j' = e.1.2 then -1 else 0) = 0
        split_ifs <;> simp_all
      · intro hmem; exact absurd (Finset.mem_univ idx₀) hmem
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      let e := spatialEdgeOfFin G idx
      have h1 : ¬ (j = e.1.1 ∧ j' = e.1.2) := by rintro ⟨rfl, rfl⟩; exact hadj e.2.2
      have h2 : ¬ (j = e.1.2 ∧ j' = e.1.1) := by rintro ⟨rfl, rfl⟩; exact hadj e.2.2.symm
      change (if j = e.1.1 then (1 : ℝ) else if j = e.1.2 then -1 else 0) *
        (if j' = e.1.1 then (1 : ℝ) else if j' = e.1.2 then -1 else 0) = 0
      split_ifs <;> simp_all

/-- Canonical bridge identifying `spatialLaplacian G = B Bᵀ` with Mathlib's combinatorial graph
Laplacian `G.lapMatrix ℝ`. -/
@[simp]
theorem spatialLaplacian_eq_lapMatrix {s : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] :
    spatialLaplacian G = G.lapMatrix ℝ := by
  ext j j'
  rw [spatialLaplacian_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hjj' : j = j'
  · subst hjj'
    simp only [↓reduceIte, G.loopless.irrefl, sub_zero, SimpleGraph.degree,
      SimpleGraph.neighborFinset, Nat.cast_inj]
    congr 1; ext u; simp
  · by_cases hadj : G.Adj j j' <;> simp [hjj', hadj]

/-- Step-1 Sylvester-type positive definite linear operator
`𝒜_σ(θ) = 𝒳^*(𝒳(θ)) + σ (I_t + L_P) θ + σ θ L_Q` in `\label{eq: linear system}`. -/
noncomputable def step1LinOp {t s n : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (σ : ℝ) :
    Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ :=
  ({ toFun := fun θ ↦
       (predOp X).adjoint (predOp X θ) + σ • ((1 + tempLaplacian t) * θ + θ * spatialLaplacian G)
     map_add' := fun θ₁ θ₂ ↦ by
       simp [map_add, Matrix.mul_add, Matrix.add_mul, smul_add]; abel
     map_smul' := fun c θ ↦ by
       simp [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_comm c σ] } :
    Matrix (Fin t) (Fin s) ℝ →ₗ[ℝ] Matrix (Fin t) (Fin s) ℝ).toContinuousLinearMap

/-- Evaluation of `step1LinOp`. -/
@[simp, grind =]
theorem step1LinOp_apply {t s n : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (σ : ℝ) (θ : Matrix (Fin t) (Fin s) ℝ) :
    step1LinOp G X σ θ =
      (predOp X).adjoint (predOp X θ) + σ • ((1 + tempLaplacian t) * θ + θ * spatialLaplacian G) :=
  rfl

/-- Symmetry and quadratic lower bound `σ ‖θ‖² ≤ ⟪θ, 𝒜_σ(θ)⟫` for `step1LinOp` when `0 ≤ σ`. -/
theorem step1LinOp_symm_and_lower {t s n : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (∀ θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ,
        ⟪step1LinOp G X σ θ₁, θ₂⟫_ℝ = ⟪θ₁, step1LinOp G X σ θ₂⟫_ℝ) ∧
      ∀ θ : Matrix (Fin t) (Fin s) ℝ, σ * ‖θ‖ ^ 2 ≤ ⟪θ, step1LinOp G X σ θ⟫_ℝ := by
  have hX_adj (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) :
      ⟪(predOp X).adjoint (predOp X θ₁), θ₂⟫_ℝ = ⟪predOp X θ₁, predOp X θ₂⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (predOp X) θ₂ (predOp X θ₁)
  have hadj_X (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) :
      ⟪θ₁, (predOp X).adjoint (predOp X θ₂)⟫_ℝ = ⟪predOp X θ₁, predOp X θ₂⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right (predOp X) θ₁ (predOp X θ₂)
  have hP_adj (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) :
      ⟪tempLaplacian t * θ₁, θ₂⟫_ℝ = ⟪tempDiffMatrix t * θ₁, tempDiffMatrix t * θ₂⟫_ℝ := by
    simp only [tempLaplacian_def, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.mul_apply, Matrix.transpose_apply]
    have hL : (∑ i : Fin t, ∑ j : Fin s,
        (∑ x : Fin t, (∑ k : Fin (t - 1), tempDiffMatrix t k i * tempDiffMatrix t k x) * θ₁ x j) *
          θ₂ i j) =
        ∑ i : Fin t, ∑ j : Fin s, ∑ x : Fin t, ∑ k : Fin (t - 1),
          tempDiffMatrix t k i * tempDiffMatrix t k x * θ₁ x j * θ₂ i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.sum_mul, Finset.sum_mul]
    have hR : (∑ k : Fin (t - 1), ∑ j : Fin s,
        (∑ x : Fin t, tempDiffMatrix t k x * θ₁ x j) *
          (∑ i : Fin t, tempDiffMatrix t k i * θ₂ i j)) =
        ∑ k : Fin (t - 1), ∑ j : Fin s, ∑ x : Fin t, ∑ i : Fin t,
          (tempDiffMatrix t k x * θ₁ x j) * (tempDiffMatrix t k i * θ₂ i j) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
    rw [hL, hR]
    calc ∑ i : Fin t, ∑ j : Fin s, ∑ x : Fin t, ∑ k : Fin (t - 1),
            tempDiffMatrix t k i * tempDiffMatrix t k x * θ₁ x j * θ₂ i j
        = ∑ j : Fin s, ∑ i : Fin t, ∑ x : Fin t, ∑ k : Fin (t - 1),
            tempDiffMatrix t k i * tempDiffMatrix t k x * θ₁ x j * θ₂ i j := Finset.sum_comm
      _ = ∑ j : Fin s, ∑ x : Fin t, ∑ i : Fin t, ∑ k : Fin (t - 1),
            tempDiffMatrix t k i * tempDiffMatrix t k x * θ₁ x j * θ₂ i j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin s, ∑ x : Fin t, ∑ k : Fin (t - 1), ∑ i : Fin t,
            tempDiffMatrix t k i * tempDiffMatrix t k x * θ₁ x j * θ₂ i j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ j : Fin s, ∑ k : Fin (t - 1), ∑ x : Fin t, ∑ i : Fin t,
            tempDiffMatrix t k i * tempDiffMatrix t k x * θ₁ x j * θ₂ i j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (t - 1), ∑ j : Fin s, ∑ x : Fin t, ∑ i : Fin t,
            (tempDiffMatrix t k x * θ₁ x j) * (tempDiffMatrix t k i * θ₂ i j) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring
  have hQ_adj (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) :
      ⟪θ₁ * spatialLaplacian G, θ₂⟫_ℝ =
        ⟪θ₁ * incidenceMatrix G, θ₂ * incidenceMatrix G⟫_ℝ := by
    simp only [spatialLaplacian_def, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL : (∑ j : Fin s,
        (∑ y : Fin s, θ₁ i y * ∑ idx : Fin (Fintype.card (SpatialEdge G)),
          incidenceMatrix G y idx * incidenceMatrix G j idx) * θ₂ i j) =
        ∑ j : Fin s, ∑ y : Fin s, ∑ idx : Fin (Fintype.card (SpatialEdge G)),
          θ₁ i y * (incidenceMatrix G y idx * incidenceMatrix G j idx) * θ₂ i j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.mul_sum, Finset.sum_mul]
    have hR : (∑ idx : Fin (Fintype.card (SpatialEdge G)),
        (∑ y : Fin s, θ₁ i y * incidenceMatrix G y idx) *
          (∑ j : Fin s, θ₂ i j * incidenceMatrix G j idx)) =
        ∑ idx : Fin (Fintype.card (SpatialEdge G)), ∑ y : Fin s, ∑ j : Fin s,
          (θ₁ i y * incidenceMatrix G y idx) * (θ₂ i j * incidenceMatrix G j idx) :=
      Finset.sum_congr rfl fun idx _ ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ Finset.mul_sum _ _ _
    rw [hL, hR]
    calc ∑ j : Fin s, ∑ y : Fin s, ∑ idx : Fin (Fintype.card (SpatialEdge G)),
            θ₁ i y * (incidenceMatrix G y idx * incidenceMatrix G j idx) * θ₂ i j
        = ∑ y : Fin s, ∑ j : Fin s, ∑ idx : Fin (Fintype.card (SpatialEdge G)),
            θ₁ i y * (incidenceMatrix G y idx * incidenceMatrix G j idx) * θ₂ i j := Finset.sum_comm
      _ = ∑ y : Fin s, ∑ idx : Fin (Fintype.card (SpatialEdge G)), ∑ j : Fin s,
            θ₁ i y * (incidenceMatrix G y idx * incidenceMatrix G j idx) * θ₂ i j :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
      _ = ∑ idx : Fin (Fintype.card (SpatialEdge G)), ∑ y : Fin s, ∑ j : Fin s,
            (θ₁ i y * incidenceMatrix G y idx) * (θ₂ i j * incidenceMatrix G j idx) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun θ₁ θ₂ ↦ ?_, fun θ ↦ ?_⟩
  · simp only [step1LinOp_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hX_adj, hadj_X, Matrix.add_mul, Matrix.one_mul, hP_adj, hQ_adj]
    rw [real_inner_comm (tempLaplacian t * θ₂) θ₁,
      real_inner_comm (θ₂ * spatialLaplacian G) θ₁, hP_adj, hQ_adj,
      real_inner_comm (tempDiffMatrix t * θ₂) (tempDiffMatrix t * θ₁),
      real_inner_comm (θ₂ * incidenceMatrix G) (θ₁ * incidenceMatrix G)]
  · simp only [step1LinOp_apply, inner_add_right, real_inner_smul_right, hadj_X, Matrix.add_mul,
      Matrix.one_mul]
    rw [real_inner_comm (tempLaplacian t * θ) θ,
      real_inner_comm (θ * spatialLaplacian G) θ, hP_adj, hQ_adj]
    simp only [real_inner_self_eq_norm_sq]
    have h1 : 0 ≤ ‖predOp X θ‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖tempDiffMatrix t * θ‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖θ * incidenceMatrix G‖ ^ 2 := sq_nonneg _
    nlinarith

/-- Continuous linear automorphism `(step1LinOp G X σ)⁻¹` solving `\label{eq: linear system}`
uniquely for any `σ > 0`. -/
noncomputable def step1LinEquiv {t s n : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Matrix (Fin t) (Fin s) ℝ ≃L[ℝ] Matrix (Fin t) (Fin s) ℝ :=
  let linEq : Matrix (Fin t) (Fin s) ℝ ≃ₗ[ℝ] Matrix (Fin t) (Fin s) ℝ :=
    { toLinearMap := (step1LinOp G X σ).toLinearMap
      invFun := Function.invFun (step1LinOp G X σ)
      left_inv := Function.leftInverse_invFun fun θ₁ θ₂ h ↦ by
        have hsub : step1LinOp G X σ (θ₁ - θ₂) = 0 := by
          rw [map_sub (step1LinOp G X σ) θ₁ θ₂]
          exact sub_eq_zero.mpr h
        have hbd := (step1LinOp_symm_and_lower G X hσ.le).2 (θ₁ - θ₂)
        rw [hsub, inner_zero_right] at hbd
        have hsq0 : ‖θ₁ - θ₂‖ ^ 2 ≤ 0 := by nlinarith
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
      right_inv := Function.rightInverse_invFun
        ((LinearMap.injective_iff_surjective).mp fun θ₁ θ₂ h ↦ by
          have hsub : step1LinOp G X σ (θ₁ - θ₂) = 0 := by
            rw [map_sub (step1LinOp G X σ) θ₁ θ₂]
            exact sub_eq_zero.mpr h
          have hbd := (step1LinOp_symm_and_lower G X hσ.le).2 (θ₁ - θ₂)
          rw [hsub, inner_zero_right] at hbd
          have hsq0 : ‖θ₁ - θ₂‖ ^ 2 ≤ 0 := by nlinarith
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
            (le_antisymm hsq0 (sq_nonneg _))))) }
  { toLinearEquiv := linEq
    continuous_toFun := (step1LinOp G X σ).continuous
    continuous_invFun := linEq.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Applying `step1LinOp G X σ` to `(step1LinEquiv G X hσ).symm b` yields `b`. -/
theorem step1LinOp_step1LinEquiv_symm {t s n : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (b : Matrix (Fin t) (Fin s) ℝ) :
    step1LinOp G X σ ((step1LinEquiv G X hσ).symm b) = b :=
  (step1LinEquiv G X hσ).apply_symm_apply b

/-- Column-major matrix vectorization isometry `vec : ℝ^{t × s} ≃ₗᵢ[ℝ] ℝ^{s × t}` wrapping
`Matrix.vecLinearEquiv ℝ (Fin t) (Fin s)` (for Kronecker system `\label{eq: vec linear system}`). -/
noncomputable def matVecEquiv (t s : ℕ) :
    Matrix (Fin t) (Fin s) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin s × Fin t) where
  toFun θ := WithLp.toLp 2 (Matrix.vecLinearEquiv ℝ (Fin t) (Fin s) θ)
  invFun v := (Matrix.vecLinearEquiv ℝ (Fin t) (Fin s)).symm v.ofLp
  map_add' θ₁ θ₂ := by ext ⟨j, i⟩; simp
  map_smul' c θ := by ext ⟨j, i⟩; simp
  left_inv θ := (Matrix.vecLinearEquiv ℝ (Fin t) (Fin s)).symm_apply_apply θ
  right_inv v :=
    WithLp.ofLp_injective 2 ((Matrix.vecLinearEquiv ℝ (Fin t) (Fin s)).apply_symm_apply v.ofLp)
  norm_map' θ := by
    have hsq : ‖WithLp.toLp 2 (Matrix.vecLinearEquiv ℝ (Fin t) (Fin s) θ)‖ ^ 2 = ‖θ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm,
        ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [Matrix.vecLinearEquiv_apply, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Underlying coordinate map of `matVecEquiv` agrees with `Matrix.vecLinearEquiv`. -/
@[simp, grind =]
theorem matVecEquiv_ofLp {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) :
    (matVecEquiv t s θ).ofLp = Matrix.vecLinearEquiv ℝ (Fin t) (Fin s) θ := rfl

/-- Inverse of `matVecEquiv` agrees with `(Matrix.vecLinearEquiv ℝ (Fin t) (Fin s)).symm`. -/
theorem matVecEquiv_symm_eq {t s : ℕ} (v : EuclideanSpace ℝ (Fin s × Fin t)) :
    (matVecEquiv t s).symm v = (Matrix.vecLinearEquiv ℝ (Fin t) (Fin s)).symm v.ofLp := rfl

/-- Evaluation of `matVecEquiv t s θ` at `(j, i)` equals `θ i j`. -/
@[simp, grind =]
theorem matVecEquiv_apply {t s : ℕ} (θ : Matrix (Fin t) (Fin s) ℝ) (p : Fin s × Fin t) :
    matVecEquiv t s θ p = θ p.2 p.1 :=
  Matrix.vecLinearEquiv_apply θ p

/-- Evaluation of `(matVecEquiv t s).symm v` at `(i, j)` equals `v (j, i)`. -/
@[simp, grind =]
theorem matVecEquiv_symm_apply {t s : ℕ} (v : EuclideanSpace ℝ (Fin s × Fin t))
    (i : Fin t) (j : Fin s) :
    (matVecEquiv t s).symm v i j = v (j, i) :=
  Matrix.vecLinearEquiv_symm_apply v.ofLp i j

/-- Vectorized `ts × ts` system matrix
`Xᵀ X + σ (I_s ⊗ (I_t + L_P) + L_Q ⊗ I_t)` in `\label{eq: vec linear system}`. -/
noncomputable def kroneckerSystemMatrix {t s n : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (σ : ℝ) :
    Matrix (Fin s × Fin t) (Fin s × Fin t) ℝ :=
  let Xmat : Matrix (Fin n) (Fin s × Fin t) ℝ := Matrix.of fun k p ↦ X k p.2 p.1
  Xmatᵀ * Xmat +
    σ • ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ (1 + tempLaplacian t) +
      spatialLaplacian G ⊗ₖ (1 : Matrix (Fin t) (Fin t) ℝ))

/-- Exact Kronecker vectorization identity `\label{eq: vec linear system}`:
`vec(𝒜_σ(θ)) = (Xᵀ X + σ I_s ⊗ (I_t + L_P) + σ L_Q ⊗ I_t) vec(θ)`. -/
theorem matVecEquiv_step1LinOp {t s n : ℕ} (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (σ : ℝ) (θ : Matrix (Fin t) (Fin s) ℝ) :
    matVecEquiv t s (step1LinOp G X σ θ) =
      WithLp.toLp 2 (kroneckerSystemMatrix G X σ *ᵥ (matVecEquiv t s θ).ofLp) := by
  ext ⟨j, i⟩
  simp only [matVecEquiv_apply, step1LinOp_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, kroneckerSystemMatrix, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [predOp_adjoint_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      predOp_apply, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type]; dsimp only
    simp_rw [Finset.sum_mul]
    calc ∑ k : Fin n, ∑ i' : Fin t, ∑ j' : Fin s, X k i' j' * θ i' j' * X k i j
        = ∑ i' : Fin t, ∑ k : Fin n, ∑ j' : Fin s, X k i' j' * θ i' j' * X k i j := Finset.sum_comm
      _ = ∑ i' : Fin t, ∑ j' : Fin s, ∑ k : Fin n, X k i' j' * θ i' j' * X k i j :=
          Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
      _ = ∑ j' : Fin s, ∑ i' : Fin t, ∑ k : Fin n, X k i j * X k i' j' * θ i' j' := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
          refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · simp_rw [mul_assoc]; rw [← Finset.mul_sum]; congr 1
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]; dsimp only
    have hP : (∑ j' : Fin s, ∑ i' : Fin t,
        (if j = j' then (1 : ℝ) else 0) * ((1 + tempLaplacian t) i i') * θ i' j') =
        (((1 + tempLaplacian t) * θ : Matrix (Fin t) (Fin s) ℝ) i j) := by
      rw [Finset.sum_eq_single j]
      · rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i' _ ↦ by simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have hQ_symm (j' : Fin s) : spatialLaplacian G j j' = spatialLaplacian G j' j := by
      rw [spatialLaplacian_apply, spatialLaplacian_apply]
      by_cases hjj' : j = j'
      · subst hjj'; simp
      · simp [hjj', Ne.symm hjj', G.adj_comm]
    have hQ : (∑ j' : Fin s, ∑ i' : Fin t,
        spatialLaplacian G j j' * (if i = i' then (1 : ℝ) else 0) * θ i' j') =
        ((θ * spatialLaplacian G : Matrix (Fin t) (Fin s) ℝ) i j) := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [hQ_symm j', mul_comm]
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hP, hQ]

end Papers.arxiv_2602_14480

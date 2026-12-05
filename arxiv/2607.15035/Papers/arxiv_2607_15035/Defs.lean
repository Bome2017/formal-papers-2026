module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, and Chenghua Liu,
   "A Correlation-Gap Bound for Nonlinear Gaussian PCA",
   arXiv:2607.15035 (v1), https://arxiv.org/abs/2607.15035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Calculus.InvertibleMap.NormalizingFlow
public import PaperLib.Probability.Gaussian.MallatZeitouni
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Problem Setup and Gaussian PCA Functionals for Nonlinear Gaussian PCA

This module formalizes the paper-specific matrix and Gaussian PCA definitions from Section 2
(Preliminaries) and Section 3 (Threshold relaxation) of *A Correlation-Gap Bound for Nonlinear
Gaussian PCA* (`arXiv:2607.15035v1`, `main.tex`), built directly on
the canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* `PosPart.posPart` (`x⁺`) for $x_+ := \max\{x, 0\}$;
* `TauCeti.decSort` for the non-increasing rearrangement $a_{[1]} \ge \cdots \ge a_{[p]}$;
* `ProbabilityTheory.topEnergy` and `ProbabilityTheory.tailEnergy` for $\mathrm{Top}_d(a)$ and
  $\sum_{j=d+1}^p a_{[j]}$;
* `TauCeti.MajorizedBy` for majorization $x \preceq y$;
* `Matroid.unif` (`(Matroid.unif d r).finsetRk`) for uniform-matroid rank $\rho_d(S) = \min(d,|S|)$;
* `Analysis.stdGaussianPiMeasure` for $N(0, I_p)$.

## Main declarations

* `Papers.arxiv_2607_15035.symmPart`, `Papers.arxiv_2607_15035.sortedEigenvalues`,
  `Papers.arxiv_2607_15035.rank_eq_card_pos_sortedEigenvalues`: sorted eigenvalues
  $\lambda_1 \ge \cdots \ge \lambda_p \ge 0$ of a covariance matrix $\Sigma$ and characterization
  of $r = \mathrm{rank}(\Sigma)$.
* `Papers.arxiv_2607_15035.sqProjVec`, `Papers.arxiv_2607_15035.retainedEnergy`,
  `Papers.arxiv_2607_15035.optRetainedEnergy`, `Papers.arxiv_2607_15035.klRetainedEnergyVec`,
  `Papers.arxiv_2607_15035.klRetainedEnergy`: nonlinear retained $d$-term energy
  $\mathcal{R}_d(V; \Sigma)$, optimal retained energy $\mathrm{OPT}_d(\Sigma)$, and
  Karhunen--Loève retained energy $\mathrm{KL}_d(\Sigma)$.
* `Papers.arxiv_2607_15035.hingeGaussianExpectation`,
  `Papers.arxiv_2607_15035.thresholdRelaxationObj`,
  `Papers.arxiv_2607_15035.thresholdRelaxation`: the one-dimensional hinge expectation
  $h_\tau(u) = \mathbb{E}(u Z^2 - \tau)_+$ and the deterministic threshold relaxation
  $\mathsf{U}_d(\lambda)$.

## Source correspondence

* `main.tex` lines 277--310: $\mathcal{R}_d(V; \Sigma)$, $\mathrm{OPT}_d(\Sigma)$, eigenvalues
  $\lambda_1 \ge \cdots \ge \lambda_p \ge 0$, rank $r = \mathrm{rank}(\Sigma)$, and
  $\mathrm{KL}_d(\Sigma)$.
* `main.tex` lines 399--409, 456: $h_\tau(u)$ and $\mathsf{U}_d(\lambda)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15035

open PaperLib
open MeasureTheory Matrix Finset Function ProbabilityTheory
open scoped BigOperators RealInnerProductSpace NNReal MatrixOrder

/-! ### Sorted eigenvalues $\lambda_1 \ge \cdots \ge \lambda_p \ge 0$ and matrix rank -/

/-- The symmetric part $\frac{1}{2}(\Sigma + \Sigma^\top)$ of a real square matrix $\Sigma$. -/
noncomputable def symmPart {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 2 : ℝ) • (S + Sᵀ)

/-- Defining equation for `symmPart`. -/
theorem symmPart_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    symmPart S = (1 / 2 : ℝ) • (S + Sᵀ) := by rw [symmPart]

/-- The symmetric part of any real square matrix is Hermitian (symmetric). -/
theorem isHermitian_symmPart {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    (symmPart S).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  ext i j
  simp only [symmPart, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- A real symmetric (Hermitian) matrix coincides with its symmetric part. -/
theorem symmPart_eq_self {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsHermitian) :
    symmPart S = S := by
  have hsymm : Sᵀ = S := by simpa using hS.eq
  ext i j
  simp only [symmPart, hsymm, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- The decreasingly sorted eigenvalues $\lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_p$ of the
symmetric part of a real $p \times p$ matrix $\Sigma$. -/
noncomputable def sortedEigenvalues {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) : Fin p → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symmPart S)).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p))

/-- Defining equation for `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    sortedEigenvalues S =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symmPart S)).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p)) := by rw [sortedEigenvalues]

/-- For a Hermitian matrix $\Sigma$, `sortedEigenvalues Σ` coincides with the sorted eigenvalues
of the symmetric operator `Σ.toEuclideanLin`. -/
theorem sortedEigenvalues_eq_eigenvalues {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsHermitian) :
    sortedEigenvalues S =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p)) := by
  rw [sortedEigenvalues]
  exact LinearMap.IsSymmetric.eigenvalues_congr (by rw [symmPart_eq_self hS])
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symmPart S))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p))

/-- For a Hermitian matrix $\Sigma$, `sortedEigenvalues Σ` agrees with `hS.eigenvalues₀` across
`Fin.cast (Fintype.card_fin p).symm`. -/
theorem sortedEigenvalues_eq_eigenvalues₀ {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsHermitian) (i : Fin p) :
    sortedEigenvalues S i = hS.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm i) := by
  rw [sortedEigenvalues_eq_eigenvalues hS]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues_cast
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p)) finrank_euclideanSpace
    (Fintype.card_fin p).symm i

/-- The sorted eigenvalues $\lambda_1 \ge \cdots \ge \lambda_p$ are antitone. -/
theorem antitone_sortedEigenvalues {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Antitone (sortedEigenvalues S) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symmPart S)).eigenvalues_antitone
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p))

/-- Every sorted eigenvalue of a positive-semidefinite matrix is nonnegative. -/
theorem sortedEigenvalues_nonneg {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i : Fin p) : 0 ≤ sortedEigenvalues S i := by
  rw [sortedEigenvalues_eq_eigenvalues₀ hS.isHermitian]
  exact hS.eigenvalues₀_nonneg _

/-- The sorted eigenvalues of a Hermitian matrix sum to its trace. -/
theorem sum_sortedEigenvalues_eq_trace {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsHermitian) : ∑ i : Fin p, sortedEigenvalues S i = S.trace := by
  have h1 := hS.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
  rw [h1]
  let e : Fin p ≃ Fin (Fintype.card (Fin p)) := finCongr (Fintype.card_fin p).symm
  let σ : Fin p ≃ Fin p :=
    e.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p))))
  rw [← Equiv.sum_comp σ hS.eigenvalues]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sortedEigenvalues_eq_eigenvalues₀ hS]
  simp [σ, e]

/-- For a positive-semidefinite matrix $\Sigma$, its rank equals the number of strictly positive
sorted eigenvalues: $r = \mathrm{rank}(\Sigma) = |\{i : \lambda_i > 0\}|$. -/
theorem rank_eq_card_pos_sortedEigenvalues {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) : S.rank = #{i : Fin p | 0 < sortedEigenvalues S i} := by
  rw [hS.isHermitian.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  let e : Fin (Fintype.card (Fin p)) ≃ Fin p := finCongr (Fintype.card_fin p)
  refine Finset.card_equiv e fun j ↦ ?_
  simp only [mem_filter, mem_univ, true_and]
  have heq : sortedEigenvalues S (e j) = hS.isHermitian.eigenvalues₀ j := by
    rw [sortedEigenvalues_eq_eigenvalues₀ hS.isHermitian]
    congr 1
  rw [heq]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hS.eigenvalues₀_nonneg j) (Ne.symm hne), ne_of_gt⟩

/-- The $i$-th sorted eigenvalue of a positive-semidefinite matrix $\Sigma$ is strictly positive
if and only if $i < \mathrm{rank}(\Sigma)$ (0-indexed). -/
theorem sortedEigenvalues_pos_iff_val_lt_rank {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (i : Fin p) : 0 < sortedEigenvalues S i ↔ i.val < S.rank := by
  rw [rank_eq_card_pos_sortedEigenvalues hS]
  exact (Tuple.lt_card_gt_iff_apply_gt_of_antitone (antitone_sortedEigenvalues S)).symm

/-- The $i$-th sorted eigenvalue of a positive-semidefinite matrix $\Sigma$ vanishes if and only
if $\mathrm{rank}(\Sigma) \le i$ (0-indexed). -/
theorem sortedEigenvalues_eq_zero_iff_rank_le_val {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (i : Fin p) : sortedEigenvalues S i = 0 ↔ S.rank ≤ i.val := by
  have hnn := sortedEigenvalues_nonneg hS i
  rw [← not_lt, ← sortedEigenvalues_pos_iff_val_lt_rank hS i]
  exact ⟨fun h0 hpos ↦ ne_of_gt hpos h0, fun hle ↦ le_antisymm (not_lt.1 hle) hnn⟩

/-! ### Nonlinear retained energy $\mathcal{R}_d(V; \Sigma)$, $\mathrm{OPT}_d(\Sigma)$,
$\mathrm{KL}_d(\Sigma)$, and threshold relaxation $\mathsf{U}_d(\lambda)$ -/

/-- The vector of squared projections $((v_1^\top g)^2, \ldots, (v_p^\top g)^2)$ of
$g \in \mathbb{R}^p$ onto the columns $v_1, \ldots, v_p$ of a matrix
$V \in \mathbb{R}^{p \times p}$. -/
def sqProjVec {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (g : EuclideanSpace ℝ (Fin p))
    (i : Fin p) : ℝ := ((Vᵀ *ᵥ g.ofLp) i) ^ 2

/-- Defining equation for `sqProjVec`. -/
theorem sqProjVec_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (g : EuclideanSpace ℝ (Fin p)) :
    sqProjVec V g = fun i ↦ ((Vᵀ *ᵥ g.ofLp) i) ^ 2 := by ext i; rw [sqProjVec]

/-- Coordinate evaluation of `sqProjVec`. -/
@[simp, grind =]
theorem sqProjVec_apply {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (g : EuclideanSpace ℝ (Fin p))
    (i : Fin p) : sqProjVec V g i = ((Vᵀ *ᵥ g.ofLp) i) ^ 2 := by rw [sqProjVec]

/-- Every coordinate of `sqProjVec V g` is nonnegative. -/
theorem sqProjVec_nonneg {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (g : EuclideanSpace ℝ (Fin p))
    (i : Fin p) : 0 ≤ sqProjVec V g i := sq_nonneg _

/-- `sqProjVec V` is continuous in `g`. -/
theorem continuous_sqProjVec {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (sqProjVec V) := by
  refine continuous_pi fun i ↦ ?_
  simp only [sqProjVec_apply, mulVec, dotProduct]
  fun_prop

/-- The nonlinear retained $d$-term energy
$$\mathcal{R}_d(V; \Sigma) := \mathbb{E}_{g \sim N(0, \Sigma)}
  \mathrm{Top}_d\bigl((v_1^\top g)^2, \ldots, (v_p^\top g)^2\bigr)$$
associated with a basis matrix $V \in \mathbb{R}^{p \times p}$. -/
noncomputable def retainedEnergy {p : ℕ} (d : ℕ) (V : Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∫ g, topEnergy d (sqProjVec V g) ∂multivariateGaussian 0 S

/-- Defining equation for `retainedEnergy`. -/
theorem retainedEnergy_def {p : ℕ} (d : ℕ) (V : Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    retainedEnergy d V S = ∫ g, topEnergy d (sqProjVec V g) ∂multivariateGaussian 0 S := by
  rw [retainedEnergy]

/-- The optimal nonlinear retained $d$-term energy over all orthonormal bases
$$\mathrm{OPT}_d(\Sigma) := \sup_{V \in O(p)} \mathcal{R}_d(V; \Sigma).$$ -/
noncomputable def optRetainedEnergy {p : ℕ} (d : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ⨆ V : Matrix.orthogonalGroup (Fin p) ℝ, retainedEnergy d V.1 S

/-- Defining equation for `optRetainedEnergy`. -/
theorem optRetainedEnergy_def {p : ℕ} (d : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) :
    optRetainedEnergy d S =
      ⨆ V : Matrix.orthogonalGroup (Fin p) ℝ, retainedEnergy d V.1 S := by
  rw [optRetainedEnergy]

/-- The Karhunen--Loève retained $d$-term energy for a variance vector $\lambda \in \mathbb{R}^p$:
$$\mathbb{E}_{Z \sim N(0, I_p)} \mathrm{Top}_d(\lambda_1 Z_1^2, \ldots, \lambda_p Z_p^2).$$ -/
noncomputable def klRetainedEnergyVec {p : ℕ} (d : ℕ) (lam : Fin p → ℝ) : ℝ :=
  ∫ z, topEnergy d (fun i ↦ lam i * z i ^ 2) ∂Analysis.stdGaussianPiMeasure p

/-- Defining equation for `klRetainedEnergyVec`. -/
theorem klRetainedEnergyVec_def {p : ℕ} (d : ℕ) (lam : Fin p → ℝ) :
    klRetainedEnergyVec d lam =
      ∫ z, topEnergy d (fun i ↦ lam i * z i ^ 2) ∂Analysis.stdGaussianPiMeasure p := by
  rw [klRetainedEnergyVec]

/-- The Karhunen--Loève retained $d$-term energy $\mathrm{KL}_d(\Sigma)$ of a covariance
matrix $\Sigma$, evaluated at its sorted eigenvalues $\lambda_1 \ge \cdots \ge \lambda_p$. -/
noncomputable def klRetainedEnergy {p : ℕ} (d : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  klRetainedEnergyVec d (sortedEigenvalues S)

/-- Defining equation for `klRetainedEnergy`. -/
theorem klRetainedEnergy_def {p : ℕ} (d : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) :
    klRetainedEnergy d S = klRetainedEnergyVec d (sortedEigenvalues S) := by rw [klRetainedEnergy]

/-- The one-dimensional hinge Gaussian expectation
$h_\tau(u) := \mathbb{E}_{Z \sim N(0, 1)}[(u Z^2 - \tau)_+]$. -/
noncomputable def hingeGaussianExpectation (τ u : ℝ) : ℝ :=
  ∫ z : ℝ, (u * z ^ 2 - τ)⁺ ∂gaussianReal 0 1

/-- Defining equation for `hingeGaussianExpectation`. -/
theorem hingeGaussianExpectation_def (τ u : ℝ) :
    hingeGaussianExpectation τ u = ∫ z : ℝ, (u * z ^ 2 - τ)⁺ ∂gaussianReal 0 1 := by
  rw [hingeGaussianExpectation]

/-- The threshold relaxation objective
$d\tau + \sum_{i=1}^p \mathbb{E}(\lambda_i Z_i^2 - \tau)_+$ for a variance vector
$\lambda \in \mathbb{R}^p$ and threshold $\tau \in \mathbb{R}$. -/
noncomputable def thresholdRelaxationObj {p : ℕ} (d : ℕ) (lam : Fin p → ℝ) (τ : ℝ) : ℝ :=
  (d : ℝ) * τ + ∑ i : Fin p, hingeGaussianExpectation τ (lam i)

/-- Defining equation for `thresholdRelaxationObj`. -/
theorem thresholdRelaxationObj_def {p : ℕ} (d : ℕ) (lam : Fin p → ℝ) (τ : ℝ) :
    thresholdRelaxationObj d lam τ =
      (d : ℝ) * τ + ∑ i : Fin p, hingeGaussianExpectation τ (lam i) := by
  rw [thresholdRelaxationObj]

/-- The deterministic threshold relaxation
$$\mathsf{U}_d(\lambda) := \inf_{\tau \ge 0}
  \left\{ d\tau + \sum_{i=1}^p \mathbb{E}(\lambda_i Z_i^2 - \tau)_+ \right\}.$$ -/
noncomputable def thresholdRelaxation {p : ℕ} (d : ℕ) (lam : Fin p → ℝ) : ℝ :=
  sInf (thresholdRelaxationObj d lam '' Set.Ici 0)

/-- Defining equation for `thresholdRelaxation`. -/
theorem thresholdRelaxation_def {p : ℕ} (d : ℕ) (lam : Fin p → ℝ) :
    thresholdRelaxation d lam = sInf (thresholdRelaxationObj d lam '' Set.Ici 0) := by
  rw [thresholdRelaxation]

end Papers.arxiv_2607_15035

end

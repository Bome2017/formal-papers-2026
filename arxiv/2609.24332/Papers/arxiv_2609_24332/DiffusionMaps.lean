module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Della Pia, Lucia Russo, Ioannis
   Kevrekidis, Constantinos Siettos, "Autoencoders vs. Numerical Analysis--Informed Manifold
   Learning for Navier--Stokes Flows", arXiv:2609.24332, https://arxiv.org/abs/2609.24332v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Diffusion Maps, Spectral Diffusion Distance, and Nyström Out-of-Sample Extension

Formalization of the Diffusion Maps manifold-learning operator pipeline, reversible Markov-chain
spectral theory, exact spectral diffusion distance identity, truncated coordinate embeddings, and
Nyström out-of-sample extension on $\mathbb{R}^N$, proved under standard Lean axioms.

Given a snapshot cloud $X : \mathrm{Fin}\,M \to \mathbb{R}^N$ and kernel scale $\epsilon \in
\mathbb{R}$, this module establishes:
1. **Gaussian kernel and affinity matrix**: $k_\epsilon(\mathbf{x}, \mathbf{y}) =
   \exp(-\|\mathbf{x} - \mathbf{y}\|_2^2 / \epsilon^2)$ and $\mathbf{F}_{ij} =
   k_\epsilon(\mathbf{x}_i, \mathbf{x}_j)$, proving unconditional positive semidefiniteness, strict
   positive definiteness whenever $\epsilon \ne 0$ and $X$ is injective (via power-series expansion
   of $\exp(2 c \langle \mathbf{x}_i, \mathbf{x}_j \rangle)$ and coordinate-hyperplane polynomial
   separation), and coincident-point sharpness.
2. **Degrees, Markov transition matrix, and symmetric similarity**: $\mathrm{deg}(\mathbf{x}_i) =
   \sum_{j=1}^M \mathbf{F}_{ij} \ge 1$, $\mathbf{M} = \mathbf{D}^{-1}\mathbf{F}$ (row-stochastic,
   reversible for $\mathrm{deg}$, with normalized degree stationary probability distribution for
   $M \ge 1$), and $\hat{\mathbf{M}} = \mathbf{D}^{-1/2}\mathbf{F}\mathbf{D}^{-1/2}$ bridged to
   `Matrix.symmetrizedMarkov` with real spectrum invariance, positive (semi)definiteness, and
   eigenvalue bounds $0 \le \lambda_r \le 1$ ($0 < \lambda_r$ when $\epsilon \ne 0$ and $X$ is
   injective).
3. **Diffusion distance, spectral identity, coordinate embedding, and Nyström extension**: right
   eigenvectors $\mathbf{u}_r = \mathbf{D}^{-1/2}\boldsymbol{\psi}_r$ ($\mathbf{M}\mathbf{u}_r =
   \lambda_r \mathbf{u}_r$, $\ell^2(\mathrm{deg})$-orthonormal), $t$-step diffusion distance
   $D_t(\mathbf{x}_i, \mathbf{x}_j)$ with metric laws and exact spectral identity
   $D_t^2(\mathbf{x}_i, \mathbf{x}_j) = \sum_{r=1}^M \lambda_r^{2t}(u_{r,i} - u_{r,j})^2$, the
   Diffusion Maps coordinate map $\Phi_M(\mathbf{x}_m) = (\lambda_1 u_{1,m}, \dots,
   \lambda_d u_{d,m})$ with $t = 1$ full-spectrum isometric identity and truncated lower bound, and
   the Nyström out-of-sample map with exact in-sample reproduction and $C^\infty$ smoothness.

## Main declarations

* **Gaussian kernel & affinity**: `gaussianKernel`, `gaussianAffinityMatrix`,
  `posSemidef_gaussianAffinityMatrix`, `posDef_gaussianAffinityMatrix`,
  `not_posDef_gaussianAffinityMatrix_of_eq`.
* **Markov & symmetrized operators**: `dmDegree`, `dmMarkovMatrix`,
  `isStochasticMatrix_dmMarkovMatrix`, `isReversibleMeasure_dmMarkovMatrix_dmDegree`,
  `dmStationaryDist`, `isProbDist_dmStationaryDist`,
  `isStationaryMeasure_dmMarkovMatrix_dmStationaryDist`, `dmSymMarkovMatrix`,
  `dmSymMarkovMatrix_eq_symmetrizedMarkov`, `posSemidef_dmSymMarkovMatrix`,
  `posDef_dmSymMarkovMatrix`, `not_posDef_dmSymMarkovMatrix_of_eq`, `dmEigenvalue`,
  `dmEigenvalue_nonneg`, `dmEigenvalue_pos`, `dmEigenvalue_le_one`.
* **Diffusion distance, embedding & Nyström**: `dmRightEigenvector`,
  `dmMarkovMatrix_mulVec_dmRightEigenvector`, `l2Inner_dmDegree_dmRightEigenvector`,
  `diffusionDistSq`, `diffusionDist`, `diffusionDist_triangle`,
  `diffusionDistSq_eq_sum_eigenvalues_pow`, `dmEmbedding`,
  `diffusionDistSq_one_eq_norm_sq_fullEmbedding`, `norm_sq_dmEmbedding_sub_le_diffusionDistSq_one`,
  `nystromKernel`, `nystromCoord`, `nystromMap`, `nystromKernel_inSample`,
  `nystromCoord_inSample_eq`, `contDiff_nystromCoord`, `contDiff_nystromMap`.

## Source correspondence

* `paper.tex` (`arXiv:2609.24332v1`):
  - `\label{subsec:manifold}`, `\label{eq:HD2LDmap}` (Section 2.1, Nyström out-of-sample map):
    `nystromKernel`, `nystromCoord`, `nystromMap`, `nystromKernel_inSample`,
    `nystromCoord_inSample_eq`, `contDiff_nystromCoord`, `contDiff_nystromMap`.
  - `\label{subsec:meth_PDMs}`, `\label{eq:affinity_matrix}` (Section 2.4, Gaussian affinity):
    `gaussianKernel`, `gaussianAffinityMatrix`, `posSemidef_gaussianAffinityMatrix`,
    `posDef_gaussianAffinityMatrix`, `not_posDef_gaussianAffinityMatrix_of_eq`.
  - `\label{eq:Markovian_matrix}`, `\label{eq:Markov}` (Section 2.4, Markov & symmetrized matrices):
    `dmDegree`, `dmMarkovMatrix`, `isStochasticMatrix_dmMarkovMatrix`,
    `isReversibleMeasure_dmMarkovMatrix_dmDegree`, `dmStationaryDist`,
    `isProbDist_dmStationaryDist`, `isStationaryMeasure_dmMarkovMatrix_dmStationaryDist`,
    `dmSymMarkovMatrix`, `dmSymMarkovMatrix_eq_symmetrizedMarkov`, `posSemidef_dmSymMarkovMatrix`,
    `posDef_dmSymMarkovMatrix`, `dmEigenvalue`, `dmRightEigenvector`,
    `dmMarkovMatrix_mulVec_dmRightEigenvector`, `l2Inner_dmDegree_dmRightEigenvector`.
  - `\label{eq:DMsmap}` (Section 2.4, diffusion distance $D_t^2$ and Diffusion Maps embedding):
    `diffusionDistSq`, `diffusionDist`, `diffusionDist_triangle`,
    `diffusionDistSq_eq_sum_eigenvalues_pow`, `dmEmbedding`,
    `diffusionDistSq_one_eq_norm_sq_fullEmbedding`,
    `norm_sq_dmEmbedding_sub_le_diffusionDistSq_one`.

## Formalization Notes

* Section 2.4 refers informally to $\hat{\mathbf{M}} =
  \mathbf{D}^{-1/2}\mathbf{F}\mathbf{D}^{-1/2}$ as symmetric positive-definite without stating
  distinctness of snapshots or $\epsilon \ne 0$: in general $\mathbf{F}$ and $\hat{\mathbf{M}}$ are
  symmetric positive semidefinite (`posSemidef_gaussianAffinityMatrix`,
  `posSemidef_dmSymMarkovMatrix`), strictly positive definite when $\epsilon \ne 0$ and $X$ is
  injective (`posDef_gaussianAffinityMatrix`, `posDef_dmSymMarkovMatrix`), and fail strict positive
  definiteness whenever $X_i = X_j$ for $i \ne j$ (`not_posDef_gaussianAffinityMatrix_of_eq`,
  `not_posDef_dmSymMarkovMatrix_of_eq`).
-/

public section

namespace Papers.arxiv_2609_24332

noncomputable section

open Finset Function Matrix ProbabilityTheory
open scoped BigOperators ContDiff Matrix RealInnerProductSpace Topology

/-! ### 1. Gaussian Kernel and Affinity Matrix -/

section GaussianKernel
variable {N : ℕ}

/-- Radial Gaussian kernel $k_\epsilon(\mathbf{x}, \mathbf{y}) =
\exp(-\|\mathbf{x} - \mathbf{y}\|_2^2 / \epsilon^2)$ on $\mathbb{R}^N$. -/
def gaussianKernel (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (-(‖x - y‖ ^ 2 / ε ^ 2))
lemma gaussianKernel_def :
    gaussianKernel (N := N) = fun ε x y ↦ Real.exp (-(‖x - y‖ ^ 2 / ε ^ 2)) := by rfl
@[simp, grind =] lemma gaussianKernel_apply (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel ε x y = Real.exp (-(‖x - y‖ ^ 2 / ε ^ 2)) := by rfl

/-- Symmetry $k_\epsilon(\mathbf{x}, \mathbf{y}) = k_\epsilon(\mathbf{y}, \mathbf{x})$. -/
lemma gaussianKernel_symm (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel ε x y = gaussianKernel ε y x := by simp only [gaussianKernel_apply, norm_sub_rev]

/-- Unit self-similarity $k_\epsilon(\mathbf{x}, \mathbf{x}) = 1$. -/
lemma gaussianKernel_self (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel ε x x = 1 := by simp [gaussianKernel_apply]

/-- Strict positivity $0 < k_\epsilon(\mathbf{x}, \mathbf{y})$. -/
lemma gaussianKernel_pos (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    0 < gaussianKernel ε x y := Real.exp_pos _

/-- Upper bound $k_\epsilon(\mathbf{x}, \mathbf{y}) \le 1$ for all points and scales. -/
lemma gaussianKernel_le_one (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel ε x y ≤ 1 := by
  rw [gaussianKernel_apply, Real.exp_le_one_iff, neg_nonpos]; positivity

/-- Smoothness ($C^\infty$) of the Gaussian kernel in its first argument on $\mathbb{R}^N$. -/
lemma contDiff_gaussianKernel_left (ε : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ ∞ (fun x ↦ gaussianKernel ε x y) := by
  simp only [gaussianKernel_apply, div_eq_mul_inv]
  exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).mul contDiff_const).neg.exp

private lemma sum_pow_eq_sum_pi (f : Fin N → ℝ) :
    ∀ n : ℕ, (∑ a : Fin N, f a) ^ n = ∑ α : Fin n → Fin N, ∏ r : Fin n, f (α r)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', sum_pow_eq_sum_pi f n, sum_mul]; simp_rw [mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin N)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun α _ ↦ ?_
    simpa only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ] using
      (Fin.prod_univ_succ fun r : Fin (n + 1) ↦ f (@Fin.cons n (fun _ ↦ Fin N) a α r)).symm

end GaussianKernel

section AffinityAndMarkov
variable {M N : ℕ}

/-- Gaussian affinity matrix $\mathbf{F}_{ij} = k_\epsilon(\mathbf{x}_i, \mathbf{x}_j)$ of an
$M$-snapshot point cloud $X : \mathrm{Fin}\,M \to \mathbb{R}^N$. -/
def gaussianAffinityMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ gaussianKernel ε (X i) (X j)
lemma gaussianAffinityMatrix_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    gaussianAffinityMatrix X ε = Matrix.of fun i j ↦ gaussianKernel ε (X i) (X j) := by rfl
@[simp, grind =] lemma gaussianAffinityMatrix_apply (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ε : ℝ) (i j : Fin M) : gaussianAffinityMatrix X ε i j = gaussianKernel ε (X i) (X j) := by rfl

/-- Symmetry of the Gaussian affinity matrix $\mathbf{F}$. -/
theorem isSymm_gaussianAffinityMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    (gaussianAffinityMatrix X ε).IsSymm := by
  ext i j; simp only [transpose_apply, gaussianAffinityMatrix_apply]
  exact gaussianKernel_symm ε (X j) (X i)

/-- The real Gaussian affinity matrix $\mathbf{F}$ is Hermitian. -/
theorem isHermitian_gaussianAffinityMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    (gaussianAffinityMatrix X ε).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_gaussianAffinityMatrix X ε)

/-- Unit diagonal entries $\mathbf{F}_{ii} = 1$ of the Gaussian affinity matrix. -/
lemma gaussianAffinityMatrix_diag (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i : Fin M) :
    gaussianAffinityMatrix X ε i i = 1 := gaussianKernel_self ε (X i)

/-- Every entry of the Gaussian affinity matrix $\mathbf{F}$ is strictly positive. -/
lemma gaussianAffinityMatrix_pos (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i j : Fin M) :
    0 < gaussianAffinityMatrix X ε i j := gaussianKernel_pos ε (X i) (X j)

/-- Every entry of the Gaussian affinity matrix $\mathbf{F}$ is at most $1$. -/
lemma gaussianAffinityMatrix_le_one (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i j : Fin M) :
    gaussianAffinityMatrix X ε i j ≤ 1 := gaussianKernel_le_one ε (X i) (X j)

/-- Unconditional positive semidefiniteness of the Gaussian affinity matrix $\mathbf{F}$ for every
point cloud $X$ and scale parameter $\epsilon \in \mathbb{R}$. -/
theorem posSemidef_gaussianAffinityMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    (gaussianAffinityMatrix X ε).PosSemidef := by
  have heq : gaussianAffinityMatrix X ε =
      fun i j : Fin M ↦ Real.exp (-((ε ^ 2)⁻¹ * ‖X i - X j‖ ^ 2)) := by
    ext i j; simp only [gaussianAffinityMatrix_apply, gaussianKernel_apply, div_eq_inv_mul]
  rw [heq]
  exact Matrix.posSemidef_rexp_neg_mul_sq_norm_comp X (inv_nonneg.mpr (sq_nonneg ε))

private lemma sum_mul_inner_pow_eq_sum_sq (X : Fin M → EuclideanSpace ℝ (Fin N)) (w : Fin M → ℝ)
    (n : ℕ) : (∑ i : Fin M, ∑ j : Fin M, w i * w j * ⟪X i, X j⟫ ^ n) =
      ∑ α : Fin n → Fin N, (∑ i : Fin M, w i * ∏ r : Fin n, X i (α r)) ^ 2 := by
  have hinner (i j : Fin M) :
      ⟪X i, X j⟫ ^ n = ∑ α : Fin n → Fin N, (∏ r : Fin n, X i (α r)) * ∏ r : Fin n, X j (α r) := by
    rw [show ⟪X i, X j⟫ = ∑ a : Fin N, X i a * X j a by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; congr 1; ext a; ring]
    rw [sum_pow_eq_sum_pi]; exact sum_congr rfl fun _ _ ↦ prod_mul_distrib
  simp_rw [hinner, mul_sum]; rw [sum_comm]; conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun α _ ↦ ?_
  rw [sq, sum_mul]; refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

private lemma vanishing_moments_shift (X : Fin M → EuclideanSpace ℝ (Fin N)) (w : Fin M → ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ (n : ℕ) (α : Fin n → Fin N), ∑ i : Fin M, w i * (f (X i) * ∏ r : Fin n, X i (α r)) = 0)
    (a : Fin N) (t : ℝ) (n : ℕ) (α : Fin n → Fin N) :
    ∑ i : Fin M, w i * (((X i a - t) * f (X i)) * ∏ r : Fin n, X i (α r)) = 0 := by
  let β : Fin (n + 1) → Fin N := @Fin.cons n (fun _ ↦ Fin N) a α
  have hterm (i : Fin M) :
      w i * (((X i a - t) * f (X i)) * ∏ r : Fin n, X i (α r)) =
        w i * (f (X i) * ∏ r : Fin (n + 1), X i (β r)) -
          t * (w i * (f (X i) * ∏ r : Fin n, X i (α r))) := by
    rw [Fin.prod_univ_succ]; simp only [β, Fin.cons_zero, Fin.cons_succ]; ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum, hf (n + 1) β, hf n α]; ring

/-- **Strict positive definiteness of the Gaussian affinity matrix**: whenever $\epsilon \ne 0$ and
the snapshot cloud $X : \mathrm{Fin}\,M \to \mathbb{R}^N$ has pairwise distinct points, the
Gaussian affinity matrix $\mathbf{F}$ is strictly positive definite. -/
theorem posDef_gaussianAffinityMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε : ε ≠ 0)
    (hX : Injective X) : (gaussianAffinityMatrix X ε).PosDef := by
  classical
  have hpsd := posSemidef_gaussianAffinityMatrix X ε
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  refine lt_of_le_of_ne' (hpsd.dotProduct_mulVec_nonneg v) fun hzero ↦ ?_
  set c : ℝ := (ε ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_ne_zero hε)
  let w : Fin M → ℝ := fun i ↦ v i * Real.exp (-(c * ‖X i‖ ^ 2))
  have hw_sum : ∑ i : Fin M, ∑ j : Fin M, w i * w j * Real.exp (2 * c * ⟪X i, X j⟫) = 0 := by
    rw [← hzero]
    simp only [dotProduct, mulVec, star_trivial, gaussianAffinityMatrix_apply,
      gaussianKernel_apply, mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    have hexp : -(‖X i - X j‖ ^ 2 / ε ^ 2) =
        -(c * ‖X i‖ ^ 2) + 2 * c * ⟪X i, X j⟫ + -(c * ‖X j‖ ^ 2) := by
      rw [div_eq_inv_mul, norm_sub_sq_real]; ring
    rw [hexp, Real.exp_add, Real.exp_add]; simp only [w]; ring
  let term : ℕ → ℝ := fun n ↦ ((2 * c) ^ n / (n.factorial : ℝ)) *
    ∑ α : Fin n → Fin N, (∑ i : Fin M, w i * ∏ r : Fin n, X i (α r)) ^ 2
  have hhasSum : HasSum term 0 := by
    rw [← hw_sum]
    have hij (i j : Fin M) :
        HasSum (fun n : ℕ ↦ w i * w j * ((2 * c * ⟪X i, X j⟫) ^ n / (n.factorial : ℝ)))
          (w i * w j * Real.exp (2 * c * ⟪X i, X j⟫)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (2 * c * ⟪X i, X j⟫)).mul_left (w i * w j)
    refine (hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ hij i j).congr_fun fun n ↦ ?_
    simp only [term, ← sum_mul_inner_pow_eq_sum_sq, mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]; ring
  have hterm_nonneg (n : ℕ) : 0 ≤ term n :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmom (n : ℕ) (α : Fin n → Fin N) : ∑ i : Fin M, w i * ∏ r : Fin n, X i (α r) = 0 := by
    have ht0 : term n = 0 := le_antisymm (le_hasSum hhasSum n fun m _ ↦ hterm_nonneg m)
      (hterm_nonneg n)
    have hcf : (2 * c) ^ n / (n.factorial : ℝ) ≠ 0 := by positivity
    have hsq0 : ∑ α' : Fin n → Fin N, (∑ i : Fin M, w i * ∏ r : Fin n, X i (α' r)) ^ 2 = 0 :=
      (mul_eq_zero.mp ht0).resolve_left hcf
    exact sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 α (mem_univ α))
  obtain ⟨k, hvk⟩ : ∃ k : Fin M, v k ≠ 0 := Function.ne_iff.mp hv
  have hwk : w k ≠ 0 := mul_ne_zero hvk (Real.exp_ne_zero _)
  have hsep (j : {j : Fin M // j ≠ k}) : ∃ a : Fin N, X k a ≠ X j.1 a := by
    by_contra! hall; exact j.2 (hX (PiLp.ext fun a ↦ (hall a).symm))
  choose a ha using hsep
  have hpoly (s : Finset {j : Fin M // j ≠ k}) :
      ∀ (n : ℕ) (α : Fin n → Fin N),
        ∑ i : Fin M, w i * ((∏ j ∈ s, (X i (a j) - X j.1 (a j))) * ∏ r : Fin n, X i (α r)) = 0 := by
    induction s using Finset.induction_on with
    | empty => intro n α; simpa using hmom n α
    | insert j₀ s hj₀ ih =>
      intro n α
      simpa only [prod_insert hj₀] using
        vanishing_moments_shift X w (f := fun x ↦ ∏ j ∈ s, (x (a j) - X j.1 (a j)))
          ih (a j₀) (X j₀.1 (a j₀)) n α
  have heval := hpoly univ 0 Fin.elim0
  simp only [univ_eq_empty, prod_empty, mul_one] at heval
  have hsingle : (∑ i : Fin M, w i * ∏ j : {j : Fin M // j ≠ k}, (X i (a j) - X j.1 (a j))) =
      w k * ∏ j : {j : Fin M // j ≠ k}, (X k (a j) - X j.1 (a j)) := by
    refine sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ (hk (mem_univ k)).elim)
    rw [prod_eq_zero (mem_univ ⟨i, hik⟩) (sub_self _), mul_zero]
  rw [hsingle] at heval
  exact mul_ne_zero hwk (prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (ha j)) heval

/-- **Sharpness of injectivity**: when $i \ne j$ and $X_i = X_j$, $\mathbf{F}$ is not positive
definite. -/
theorem not_posDef_gaussianAffinityMatrix_of_eq (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    {i j : Fin M} (hij : i ≠ j) (hX : X i = X j) : ¬ (gaussianAffinityMatrix X ε).PosDef := by
  have heq : gaussianAffinityMatrix X ε =
      Matrix.of fun a b : Fin M ↦ Real.exp (-((ε ^ 2)⁻¹ * ‖X a - X b‖ ^ 2)) := by
    ext a b
    simp only [gaussianAffinityMatrix_apply, gaussianKernel_apply, of_apply, div_eq_inv_mul]
  rw [heq]
  exact Matrix.not_posDef_rexp_neg_mul_sq_norm_of_eq X hij hX (ε ^ 2)⁻¹

/-! ### 2. Degree, Markov Transition Matrix, and Symmetrized Operator -/

/-- Row-sum degree $\mathrm{deg}(\mathbf{x}_i) = \sum_{j=1}^M \mathbf{F}_{ij}$ of snapshot $i$. -/
def dmDegree (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i : Fin M) : ℝ :=
  ∑ j : Fin M, gaussianAffinityMatrix X ε i j
lemma dmDegree_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    dmDegree X ε = fun i ↦ ∑ j : Fin M, gaussianAffinityMatrix X ε i j := by rfl
@[simp, grind =] lemma dmDegree_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i : Fin M) :
    dmDegree X ε i = ∑ j : Fin M, gaussianAffinityMatrix X ε i j := by rfl

/-- Every snapshot degree satisfies $1 \le \mathrm{deg}(\mathbf{x}_i)$. -/
theorem dmDegree_ge_one (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i : Fin M) :
    1 ≤ dmDegree X ε i := by
  rw [dmDegree_apply, ← gaussianAffinityMatrix_diag X ε i]
  exact single_le_sum (fun j _ ↦ (gaussianAffinityMatrix_pos X ε i j).le) (mem_univ i)

/-- Every snapshot degree is strictly positive: $0 < \mathrm{deg}(\mathbf{x}_i)$. -/
theorem dmDegree_pos (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i : Fin M) :
    0 < dmDegree X ε i := zero_lt_one.trans_le (dmDegree_ge_one X ε i)

/-- For $M \ge 1$, total graph volume $\sum_{k=1}^M \mathrm{deg}(X_k)$ is strictly positive. -/
lemma sum_dmDegree_pos [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    0 < ∑ k : Fin M, dmDegree X ε k := sum_pos (fun k _ ↦ dmDegree_pos X ε k) univ_nonempty

/-- Diffusion Maps Markov transition matrix $\mathbf{M}_{ij} = \mathbf{F}_{ij} /
\mathrm{deg}(\mathbf{x}_i)$. -/
def dmMarkovMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ gaussianAffinityMatrix X ε i j / dmDegree X ε i
lemma dmMarkovMatrix_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    dmMarkovMatrix X ε = Matrix.of fun i j ↦ gaussianAffinityMatrix X ε i j / dmDegree X ε i := by
  rfl
@[simp, grind =] lemma dmMarkovMatrix_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (i j : Fin M) : dmMarkovMatrix X ε i j = gaussianAffinityMatrix X ε i j / dmDegree X ε i := by
  rfl

/-- Every transition probability $\mathbf{M}_{ij}$ is strictly positive. -/
lemma dmMarkovMatrix_pos (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i j : Fin M) :
    0 < dmMarkovMatrix X ε i j := div_pos (gaussianAffinityMatrix_pos X ε i j) (dmDegree_pos X ε i)

/-- Matrix factorization $\mathbf{M} = \mathbf{D}^{-1}\mathbf{F}$ with
$\mathbf{D} = \mathrm{diag}(\mathrm{deg})$. -/
theorem dmMarkovMatrix_eq_inv_diag_mul_affinity (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    dmMarkovMatrix X ε =
      Matrix.diagonal (fun i ↦ (dmDegree X ε i)⁻¹) * gaussianAffinityMatrix X ε := by
  ext i j; simp only [dmMarkovMatrix_apply, diagonal_mul, div_eq_inv_mul]

/-- The Diffusion Maps transition matrix $\mathbf{M}$ is row-stochastic. -/
theorem isStochasticMatrix_dmMarkovMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    IsStochasticMatrix (dmMarkovMatrix X ε) := by
  refine ⟨fun i j ↦ (dmMarkovMatrix_pos X ε i j).le, fun i ↦ ?_⟩
  rw [show (∑ j : Fin M, dmMarkovMatrix X ε i j) =
      (∑ j : Fin M, gaussianAffinityMatrix X ε i j) / dmDegree X ε i from
    by simp only [dmMarkovMatrix_apply, sum_div], ← dmDegree_apply]
  exact div_self (dmDegree_pos X ε i).ne'

/-- Constant vectors are right fixed points of $\mathbf{M}$: $\mathbf{M}\mathbf{1} = \mathbf{1}$. -/
theorem dmMarkovMatrix_mulVec_one (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    dmMarkovMatrix X ε *ᵥ (fun _ : Fin M ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  ext i; simp only [mulVec, dotProduct, mul_one]
  exact (isStochasticMatrix_dmMarkovMatrix X ε).row_sum i

/-- Detailed balance of $\mathbf{M}$ with respect to the unnormalized degree measure
$\mathrm{deg}$. -/
theorem isReversibleMeasure_dmMarkovMatrix_dmDegree (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    IsReversibleMeasure (dmMarkovMatrix X ε) (dmDegree X ε) := by
  intro i j
  rw [dmMarkovMatrix_apply, dmMarkovMatrix_apply,
    mul_div_cancel₀ _ (dmDegree_pos X ε i).ne', mul_div_cancel₀ _ (dmDegree_pos X ε j).ne']
  exact (isSymm_gaussianAffinityMatrix X ε).apply j i

/-- Unnormalized degree stationarity: $\mathrm{deg}^\top \mathbf{M} = \mathrm{deg}^\top$. -/
theorem isStationaryMeasure_dmMarkovMatrix_dmDegree (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    IsStationaryMeasure (dmMarkovMatrix X ε) (dmDegree X ε) :=
  (isReversibleMeasure_dmMarkovMatrix_dmDegree X ε).isStationaryMeasure
    (isStochasticMatrix_dmMarkovMatrix X ε)

/-- Normalized degree stationary probability distribution
$\pi_i = \mathrm{deg}(\mathbf{x}_i) / \sum_{k=1}^M \mathrm{deg}(\mathbf{x}_k)$. -/
def dmStationaryDist (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i : Fin M) : ℝ :=
  dmDegree X ε i / ∑ k : Fin M, dmDegree X ε k
lemma dmStationaryDist_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    dmStationaryDist X ε = fun i ↦ dmDegree X ε i / ∑ k : Fin M, dmDegree X ε k := by rfl
@[simp, grind =] lemma dmStationaryDist_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (i : Fin M) : dmStationaryDist X ε i = dmDegree X ε i / ∑ k : Fin M, dmDegree X ε k := by rfl

/-- For $M \ge 1$, the normalized degree vector $\pi$ is a valid finite probability distribution. -/
theorem isProbDist_dmStationaryDist [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    IsProbDist (dmStationaryDist X ε) := by
  have hsum := sum_dmDegree_pos X ε
  refine ⟨fun i ↦ div_nonneg (dmDegree_pos X ε i).le hsum.le, ?_⟩
  simp_rw [dmStationaryDist_apply, ← sum_div]; exact div_self hsum.ne'

/-- Detailed balance of $\mathbf{M}$ with respect to the normalized degree distribution $\pi$. -/
theorem isReversibleMeasure_dmMarkovMatrix_dmStationaryDist (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ε : ℝ) : IsReversibleMeasure (dmMarkovMatrix X ε) (dmStationaryDist X ε) := by
  intro i j
  rw [dmStationaryDist_apply, dmStationaryDist_apply, div_mul_eq_mul_div, div_mul_eq_mul_div,
    isReversibleMeasure_dmMarkovMatrix_dmDegree X ε i j]

/-- Stationarity $\pi^\top \mathbf{M} = \pi^\top$ of the normalized degree distribution $\pi$. -/
theorem isStationaryMeasure_dmMarkovMatrix_dmStationaryDist (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ε : ℝ) : IsStationaryMeasure (dmMarkovMatrix X ε) (dmStationaryDist X ε) :=
  (isReversibleMeasure_dmMarkovMatrix_dmStationaryDist X ε).isStationaryMeasure
    (isStochasticMatrix_dmMarkovMatrix X ε)

/-- Symmetric similarity matrix $\hat{\mathbf{M}}_{ij} = \mathbf{F}_{ij} /
(\sqrt{\mathrm{deg}(\mathbf{x}_i)}\,\sqrt{\mathrm{deg}(\mathbf{x}_j)})$. -/
def dmSymMarkovMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    gaussianAffinityMatrix X ε i j / (Real.sqrt (dmDegree X ε i) * Real.sqrt (dmDegree X ε j))
lemma dmSymMarkovMatrix_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    dmSymMarkovMatrix X ε = Matrix.of fun i j ↦
      gaussianAffinityMatrix X ε i j /
        (Real.sqrt (dmDegree X ε i) * Real.sqrt (dmDegree X ε j)) := by rfl
@[simp, grind =] lemma dmSymMarkovMatrix_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (i j : Fin M) : dmSymMarkovMatrix X ε i j =
      gaussianAffinityMatrix X ε i j /
        (Real.sqrt (dmDegree X ε i) * Real.sqrt (dmDegree X ε j)) := by rfl

/-- Matrix factorization $\hat{\mathbf{M}} = \mathbf{D}^{-1/2}\mathbf{F}\mathbf{D}^{-1/2}$. -/
theorem dmSymMarkovMatrix_eq_diag_mul_affinity_mul_diag (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ε : ℝ) : dmSymMarkovMatrix X ε =
      Matrix.diagonal (fun i ↦ (Real.sqrt (dmDegree X ε i))⁻¹) * gaussianAffinityMatrix X ε *
        Matrix.diagonal (fun i ↦ (Real.sqrt (dmDegree X ε i))⁻¹) := by
  ext i j; simp only [dmSymMarkovMatrix_apply, mul_diagonal, diagonal_mul]; ring

/-- Exact equality between $\hat{\mathbf{M}}$ and the canonical reversible symmetrization
`Matrix.symmetrizedMarkov (dmMarkovMatrix X ε) (dmDegree X ε)`. -/
theorem dmSymMarkovMatrix_eq_symmetrizedMarkov (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    dmSymMarkovMatrix X ε = Matrix.symmetrizedMarkov (dmMarkovMatrix X ε) (dmDegree X ε) := by
  ext i j
  simp only [dmSymMarkovMatrix_apply, symmetrizedMarkov_apply, dmMarkovMatrix_apply]
  have hsi : Real.sqrt (dmDegree X ε i) ≠ 0 := (Real.sqrt_pos.mpr (dmDegree_pos X ε i)).ne'
  have hsq : dmDegree X ε i = Real.sqrt (dmDegree X ε i) * Real.sqrt (dmDegree X ε i) :=
    (Real.mul_self_sqrt (dmDegree_pos X ε i).le).symm
  calc
    gaussianAffinityMatrix X ε i j / (Real.sqrt (dmDegree X ε i) * Real.sqrt (dmDegree X ε j))
      = (Real.sqrt (dmDegree X ε i) * gaussianAffinityMatrix X ε i j /
          (Real.sqrt (dmDegree X ε i) * Real.sqrt (dmDegree X ε i))) /
          Real.sqrt (dmDegree X ε j) := by rw [mul_div_mul_left _ _ hsi, div_div]
    _ = Real.sqrt (dmDegree X ε i) * (gaussianAffinityMatrix X ε i j / dmDegree X ε i) /
          Real.sqrt (dmDegree X ε j) := by rw [← hsq, mul_div_assoc]

/-- Symmetry of $\hat{\mathbf{M}} = \mathbf{D}^{-1/2}\mathbf{F}\mathbf{D}^{-1/2}$. -/
theorem isSymm_dmSymMarkovMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    (dmSymMarkovMatrix X ε).IsSymm := by
  rw [dmSymMarkovMatrix_eq_symmetrizedMarkov]
  exact isSymm_symmetrizedMarkov (isReversibleMeasure_dmMarkovMatrix_dmDegree X ε)
    (dmDegree_pos X ε)

/-- The real symmetric matrix $\hat{\mathbf{M}}$ is Hermitian. -/
theorem isHermitian_dmSymMarkovMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    (dmSymMarkovMatrix X ε).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_dmSymMarkovMatrix X ε)

private lemma conjTranspose_diagonal_real (d : Fin M → ℝ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Unconditional positive semidefiniteness of the symmetrized Markov matrix $\hat{\mathbf{M}}$. -/
theorem posSemidef_dmSymMarkovMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    (dmSymMarkovMatrix X ε).PosSemidef := by
  set D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (dmDegree X ε i))⁻¹
  have hD : Dᴴ = D := conjTranspose_diagonal_real _
  rw [dmSymMarkovMatrix_eq_diag_mul_affinity_mul_diag]
  change (D * gaussianAffinityMatrix X ε * D).PosSemidef
  nth_rw 1 [← hD]
  exact (posSemidef_gaussianAffinityMatrix X ε).conjTranspose_mul_mul_same D

/-- **Strict positive definiteness of $\hat{\mathbf{M}}$**: whenever $\epsilon \ne 0$ and the
snapshots $X$ are pairwise distinct, $\hat{\mathbf{M}}$ is strictly positive definite. -/
theorem posDef_dmSymMarkovMatrix (X : Fin M → EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε : ε ≠ 0)
    (hX : Injective X) : (dmSymMarkovMatrix X ε).PosDef := by
  set D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (dmDegree X ε i))⁻¹
  have hD : Dᴴ = D := conjTranspose_diagonal_real _
  have hD_inj : Injective D.mulVec := fun u v huv ↦ funext fun i ↦
    mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (dmDegree_pos X ε i)).ne')
      (by simpa only [D, mulVec_diagonal] using congrFun huv i)
  rw [dmSymMarkovMatrix_eq_diag_mul_affinity_mul_diag]
  change (D * gaussianAffinityMatrix X ε * D).PosDef
  nth_rw 1 [← hD]
  exact (posDef_gaussianAffinityMatrix X hε hX).conjTranspose_mul_mul_same hD_inj

/-- **Sharpness for $\hat{\mathbf{M}}$**: when $i \ne j$ and $X_i = X_j$, $\hat{\mathbf{M}}$ is not
strictly positive definite. -/
theorem not_posDef_dmSymMarkovMatrix_of_eq (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    {i j : Fin M} (hij : i ≠ j) (hX : X i = X j) : ¬ (dmSymMarkovMatrix X ε).PosDef := by
  intro hpd
  let S : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal fun k ↦ Real.sqrt (dmDegree X ε k)
  have hS_inj : Injective S.mulVec := fun u v huv ↦ funext fun k ↦
    mul_left_cancel₀ (Real.sqrt_pos.mpr (dmDegree_pos X ε k)).ne'
      (by simpa only [S, mulVec_diagonal] using congrFun huv k)
  have hF : Sᴴ * dmSymMarkovMatrix X ε * S = gaussianAffinityMatrix X ε := by
    rw [conjTranspose_diagonal_real]
    ext a b
    simp only [S, mul_diagonal, diagonal_mul, dmSymMarkovMatrix_apply]
    have hab : Real.sqrt (dmDegree X ε a) * Real.sqrt (dmDegree X ε b) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (dmDegree_pos X ε a)).ne'
        (Real.sqrt_pos.mpr (dmDegree_pos X ε b)).ne'
    calc
      Real.sqrt (dmDegree X ε a) *
          (gaussianAffinityMatrix X ε a b /
            (Real.sqrt (dmDegree X ε a) * Real.sqrt (dmDegree X ε b))) *
          Real.sqrt (dmDegree X ε b)
        = (gaussianAffinityMatrix X ε a b /
            (Real.sqrt (dmDegree X ε a) * Real.sqrt (dmDegree X ε b))) *
            (Real.sqrt (dmDegree X ε a) * Real.sqrt (dmDegree X ε b)) := by ring
      _ = gaussianAffinityMatrix X ε a b := div_mul_cancel₀ _ hab
  exact not_posDef_gaussianAffinityMatrix_of_eq X ε hij hX
    (hF ▸ hpd.conjTranspose_mul_mul_same hS_inj)

/-- Eigenvector equivalence between $\mathbf{M}\mathbf{u} = r\mathbf{u}$ and
$\hat{\mathbf{M}}(\mathbf{D}^{1/2}\mathbf{u}) = r(\mathbf{D}^{1/2}\mathbf{u})$. -/
theorem dmMarkovMatrix_mulVec_eq_smul_iff (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (u : Fin M → ℝ) (r : ℝ) :
    dmMarkovMatrix X ε *ᵥ u = r • u ↔
      dmSymMarkovMatrix X ε *ᵥ (fun i ↦ Real.sqrt (dmDegree X ε i) * u i) =
        r • (fun i ↦ Real.sqrt (dmDegree X ε i) * u i) := by
  rw [dmSymMarkovMatrix_eq_symmetrizedMarkov]
  exact mulVec_eq_smul_iff_symmetrizedMarkov (dmDegree_pos X ε) u r

/-- Equality of real spectra $\sigma_{\mathbb{R}}(\hat{\mathbf{M}}) =
\sigma_{\mathbb{R}}(\mathbf{M})$. -/
theorem spectrum_dmSymMarkovMatrix_real (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    spectrum ℝ (dmSymMarkovMatrix X ε) = spectrum ℝ (dmMarkovMatrix X ε) := by
  rw [dmSymMarkovMatrix_eq_symmetrizedMarkov]
  exact spectrum_symmetrizedMarkov_real (dmDegree_pos X ε)

/-- The $r$-th Diffusion Maps eigenvalue $\lambda_r \in \mathbb{R}$ from $\hat{\mathbf{M}}$. -/
def dmEigenvalue (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (r : Fin M) : ℝ :=
  (isHermitian_dmSymMarkovMatrix X ε).eigenvalues r
lemma dmEigenvalue_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    dmEigenvalue X ε = (isHermitian_dmSymMarkovMatrix X ε).eigenvalues := by rfl
@[simp, grind =] lemma dmEigenvalue_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (r : Fin M) : dmEigenvalue X ε r = (isHermitian_dmSymMarkovMatrix X ε).eigenvalues r := by rfl

/-- Every Diffusion Maps eigenvalue $\lambda_r$ lies in the real spectrum of $\mathbf{M}$. -/
theorem dmEigenvalue_mem_spectrum_real (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (r : Fin M) :
    dmEigenvalue X ε r ∈ spectrum ℝ (dmMarkovMatrix X ε) := by
  rw [← spectrum_dmSymMarkovMatrix_real, dmEigenvalue_apply]
  exact (isHermitian_dmSymMarkovMatrix X ε).eigenvalues_mem_spectrum_real r

/-- Every Diffusion Maps eigenvalue is nonnegative: $0 \le \lambda_r$. -/
theorem dmEigenvalue_nonneg (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (r : Fin M) :
    0 ≤ dmEigenvalue X ε r := (posSemidef_dmSymMarkovMatrix X ε).eigenvalues_nonneg r

/-- When $\epsilon \ne 0$ and snapshots $X$ are distinct, every eigenvalue satisfies
$0 < \lambda_r$. -/
theorem dmEigenvalue_pos (X : Fin M → EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε : ε ≠ 0)
    (hX : Injective X) (r : Fin M) : 0 < dmEigenvalue X ε r :=
  (posDef_dmSymMarkovMatrix X hε hX).eigenvalues_pos r

/-- Every Diffusion Maps eigenvalue is bounded above by $1$: $\lambda_r \le 1$. -/
theorem dmEigenvalue_le_one (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (r : Fin M) :
    dmEigenvalue X ε r ≤ 1 := by
  have hreal := dmEigenvalue_mem_spectrum_real X ε r
  have hroot : ((dmMarkovMatrix X ε).map Complex.ofReal).charpoly.IsRoot
      (dmEigenvalue X ε r : ℂ) := by
    rw [show ((dmMarkovMatrix X ε).map Complex.ofReal).charpoly =
        (dmMarkovMatrix X ε).charpoly.map Complex.ofRealHom from
      Matrix.charpoly_map (dmMarkovMatrix X ε) Complex.ofRealHom]
    exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hreal).map (f := Complex.ofRealHom)
  have hmem : (dmEigenvalue X ε r : ℂ) ∈ spectrum ℂ ((dmMarkovMatrix X ε).map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
  have hnorm := norm_le_one_of_mem_spectrum_of_isStochasticMatrix
    (isStochasticMatrix_dmMarkovMatrix X ε) hmem
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact (le_abs_self _).trans hnorm

/-! ### 3. Right Eigenvectors, Diffusion Distance, Embedding, and Nyström Extension -/

/-- The $r$-th right eigenvector $\mathbf{u}_r = \mathbf{D}^{-1/2}\boldsymbol{\psi}_r$ of
$\mathbf{M}$. -/
def dmRightEigenvector (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (r i : Fin M) : ℝ :=
  (isHermitian_dmSymMarkovMatrix X ε).eigenvectorBasis r i / Real.sqrt (dmDegree X ε i)
lemma dmRightEigenvector_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    dmRightEigenvector X ε = fun r i ↦
      (isHermitian_dmSymMarkovMatrix X ε).eigenvectorBasis r i /
        Real.sqrt (dmDegree X ε i) := by rfl
@[simp, grind =] lemma dmRightEigenvector_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (r i : Fin M) : dmRightEigenvector X ε r i =
      (isHermitian_dmSymMarkovMatrix X ε).eigenvectorBasis r i /
        Real.sqrt (dmDegree X ε i) := by rfl

/-- Scaling `dmRightEigenvector X ε r` by `√(dmDegree X ε i)` recovers the `r`-th orthonormal
eigenvector of `dmSymMarkovMatrix X ε`. -/
lemma sqrt_dmDegree_mul_dmRightEigenvector (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (r i : Fin M) : Real.sqrt (dmDegree X ε i) * dmRightEigenvector X ε r i =
      (isHermitian_dmSymMarkovMatrix X ε).eigenvectorBasis r i := by
  rw [dmRightEigenvector_apply]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (dmDegree_pos X ε i)).ne'

/-- Right eigenvalue equation $\mathbf{M}\mathbf{u}_r = \lambda_r \mathbf{u}_r$. -/
theorem dmMarkovMatrix_mulVec_dmRightEigenvector (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (r : Fin M) : dmMarkovMatrix X ε *ᵥ dmRightEigenvector X ε r =
      dmEigenvalue X ε r • dmRightEigenvector X ε r := by
  rw [dmMarkovMatrix_mulVec_eq_smul_iff]
  have hvec : (fun i ↦ Real.sqrt (dmDegree X ε i) * dmRightEigenvector X ε r i) =
      ⇑((isHermitian_dmSymMarkovMatrix X ε).eigenvectorBasis r) :=
    funext (sqrt_dmDegree_mul_dmRightEigenvector X ε r)
  rw [hvec, dmEigenvalue_apply]
  exact (isHermitian_dmSymMarkovMatrix X ε).mulVec_eigenvectorBasis r

/-- Iterated eigenvalue equation $\mathbf{M}^t\mathbf{u}_r = \lambda_r^t \mathbf{u}_r$. -/
theorem dmMarkovMatrix_pow_mulVec_dmRightEigenvector (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (t : ℕ) (r : Fin M) : (dmMarkovMatrix X ε ^ t) *ᵥ dmRightEigenvector X ε r =
      (dmEigenvalue X ε r ^ t) • dmRightEigenvector X ε r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, dmMarkovMatrix_mulVec_dmRightEigenvector,
      smul_smul, pow_succ', mul_comm]

/-- Orthonormality of right eigenvectors in $\ell^2(\mathrm{deg})$:
$\langle \mathbf{u}_r, \mathbf{u}_s \rangle_{\mathrm{deg}} = \delta_{rs}$. -/
theorem l2Inner_dmDegree_dmRightEigenvector (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (r s : Fin M) : l2Inner (dmDegree X ε) (dmRightEigenvector X ε r) (dmRightEigenvector X ε s) =
      if r = s then 1 else 0 := by
  let ψ := (isHermitian_dmSymMarkovMatrix X ε).eigenvectorBasis
  have hsum : l2Inner (dmDegree X ε) (dmRightEigenvector X ε r) (dmRightEigenvector X ε s) =
      ⟪ψ r, ψ s⟫ := by
    rw [l2Inner_def]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [dmRightEigenvector_apply, dmRightEigenvector_apply, div_mul_div_comm,
      Real.mul_self_sqrt (dmDegree_pos X ε i).le, mul_div_cancel₀ _ (dmDegree_pos X ε i).ne',
      mul_comm]
  rw [hsum]; exact ψ.inner_eq_ite r s

/-- Squared $t$-step diffusion distance
$D_t^2(\mathbf{x}_i, \mathbf{x}_j) = \sum_{k=1}^M ((\mathbf{M}^t)_{ik} - (\mathbf{M}^t)_{jk})^2 /
\mathrm{deg}(\mathbf{x}_k)$. -/
def diffusionDistSq (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) (i j : Fin M) : ℝ :=
  ∑ k : Fin M, ((dmMarkovMatrix X ε ^ t) i k - (dmMarkovMatrix X ε ^ t) j k) ^ 2 / dmDegree X ε k
lemma diffusionDistSq_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) :
    diffusionDistSq X ε t = fun i j ↦ ∑ k : Fin M,
      ((dmMarkovMatrix X ε ^ t) i k - (dmMarkovMatrix X ε ^ t) j k) ^ 2 / dmDegree X ε k := by rfl
@[simp, grind =] lemma diffusionDistSq_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (t : ℕ) (i j : Fin M) : diffusionDistSq X ε t i j = ∑ k : Fin M,
      ((dmMarkovMatrix X ε ^ t) i k - (dmMarkovMatrix X ε ^ t) j k) ^ 2 / dmDegree X ε k := by rfl

/-- The $t$-step diffusion distance $D_t(\mathbf{x}_i, \mathbf{x}_j) =
\sqrt{D_t^2(\mathbf{x}_i, \mathbf{x}_j)}$. -/
def diffusionDist (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) (i j : Fin M) : ℝ :=
  Real.sqrt (diffusionDistSq X ε t i j)
lemma diffusionDist_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) :
    diffusionDist X ε t = fun i j ↦ Real.sqrt (diffusionDistSq X ε t i j) := by rfl
@[simp, grind =] lemma diffusionDist_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ)
    (i j : Fin M) : diffusionDist X ε t i j = Real.sqrt (diffusionDistSq X ε t i j) := by rfl

/-- Nonnegativity $0 \le D_t^2(\mathbf{x}_i, \mathbf{x}_j)$. -/
lemma diffusionDistSq_nonneg (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ)
    (i j : Fin M) : 0 ≤ diffusionDistSq X ε t i j :=
  sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (dmDegree_pos X ε k).le

/-- Symmetry $D_t^2(\mathbf{x}_i, \mathbf{x}_j) = D_t^2(\mathbf{x}_j, \mathbf{x}_i)$. -/
lemma diffusionDistSq_symm (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) (i j : Fin M) :
    diffusionDistSq X ε t i j = diffusionDistSq X ε t j i := sum_congr rfl fun _ _ ↦ by ring

/-- Vanishing diagonal $D_t^2(\mathbf{x}_i, \mathbf{x}_i) = 0$. -/
lemma diffusionDistSq_self (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) (i : Fin M) :
    diffusionDistSq X ε t i i = 0 := by simp [diffusionDistSq_apply]

/-- Nonnegativity $0 \le D_t(\mathbf{x}_i, \mathbf{x}_j)$. -/
lemma diffusionDist_nonneg (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) (i j : Fin M) :
    0 ≤ diffusionDist X ε t i j := Real.sqrt_nonneg _

/-- Symmetry $D_t(\mathbf{x}_i, \mathbf{x}_j) = D_t(\mathbf{x}_j, \mathbf{x}_i)$. -/
lemma diffusionDist_symm (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) (i j : Fin M) :
    diffusionDist X ε t i j = diffusionDist X ε t j i := by
  rw [diffusionDist_apply, diffusionDist_apply, diffusionDistSq_symm]

/-- Vanishing diagonal $D_t(\mathbf{x}_i, \mathbf{x}_i) = 0$. -/
lemma diffusionDist_self (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) (i : Fin M) :
    diffusionDist X ε t i i = 0 := by rw [diffusionDist_apply, diffusionDistSq_self, Real.sqrt_zero]

private def dmScaledRow (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) (i : Fin M) :
    EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun k ↦ (dmMarkovMatrix X ε ^ t) i k / Real.sqrt (dmDegree X ε k)

private lemma diffusionDistSq_eq_norm_sq_dmScaledRow (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ε : ℝ) (t : ℕ) (i j : Fin M) :
    diffusionDistSq X ε t i j = ‖dmScaledRow X ε t i - dmScaledRow X ε t j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, diffusionDistSq_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [dmScaledRow, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← sub_div, div_pow,
    Real.sq_sqrt (dmDegree_pos X ε k).le]

private lemma diffusionDist_eq_norm_dmScaledRow (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (t : ℕ) (i j : Fin M) :
    diffusionDist X ε t i j = ‖dmScaledRow X ε t i - dmScaledRow X ε t j‖ := by
  rw [diffusionDist_apply, diffusionDistSq_eq_norm_sq_dmScaledRow, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality $D_t(\mathbf{x}_i, \mathbf{x}_l) \le D_t(\mathbf{x}_i, \mathbf{x}_j) +
D_t(\mathbf{x}_j, \mathbf{x}_l)$. -/
theorem diffusionDist_triangle (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ)
    (i j l : Fin M) :
    diffusionDist X ε t i l ≤ diffusionDist X ε t i j + diffusionDist X ε t j l := by
  simp only [diffusionDist_eq_norm_dmScaledRow]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private lemma dmSymMarkovMatrix_pow_mulVec_eigenvectorBasis
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (t : ℕ) (r : Fin M) :
    (dmSymMarkovMatrix X ε ^ t) *ᵥ ⇑((isHermitian_dmSymMarkovMatrix X ε).eigenvectorBasis r) =
      (dmEigenvalue X ε r ^ t) • ⇑((isHermitian_dmSymMarkovMatrix X ε).eigenvectorBasis r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul,
      (isHermitian_dmSymMarkovMatrix X ε).mulVec_eigenvectorBasis r, ← dmEigenvalue_apply,
      smul_smul, pow_succ', mul_comm]

/-- **Exact spectral diffusion distance identity**: for every point cloud $X$, scale $\epsilon$,
step count $t \in \mathbb{N}$, and snapshot indices $i, j$,
$D_t^2(\mathbf{x}_i, \mathbf{x}_j) = \sum_{r=1}^M \lambda_r^{2t}\,(u_{r,i} - u_{r,j})^2$. -/
theorem diffusionDistSq_eq_sum_eigenvalues_pow (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (t : ℕ) (i j : Fin M) :
    diffusionDistSq X ε t i j =
      ∑ r : Fin M,
        dmEigenvalue X ε r ^ (2 * t) *
          (dmRightEigenvector X ε r i - dmRightEigenvector X ε r j) ^ 2 := by
  let ψ := (isHermitian_dmSymMarkovMatrix X ε).eigenvectorBasis
  have hrow_rel (a k : Fin M) :
      (dmMarkovMatrix X ε ^ t) a k / Real.sqrt (dmDegree X ε k) =
        (dmSymMarkovMatrix X ε ^ t) a k / Real.sqrt (dmDegree X ε a) := by
    have hpow_eq : dmSymMarkovMatrix X ε ^ t =
        Matrix.symmetrizedMarkov (dmMarkovMatrix X ε ^ t) (dmDegree X ε) := by
      rw [dmSymMarkovMatrix_eq_symmetrizedMarkov]
      exact symmetrizedMarkov_pow (dmDegree_pos X ε) t
    rw [hpow_eq, symmetrizedMarkov_apply, mul_div_assoc,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (dmDegree_pos X ε a)).ne']
  have hinner_row (r a : Fin M) :
      ⟪ψ r, dmScaledRow X ε t a⟫ = dmEigenvalue X ε r ^ t * dmRightEigenvector X ε r a := by
    have heig := congrFun (dmSymMarkovMatrix_pow_mulVec_eigenvectorBasis X ε t r) a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    calc
      ⟪ψ r, dmScaledRow X ε t a⟫
        = ∑ k : Fin M, (dmSymMarkovMatrix X ε ^ t) a k * ψ r k / Real.sqrt (dmDegree X ε a) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dmScaledRow]
          exact sum_congr rfl fun k _ ↦ by rw [hrow_rel a k]; ring
      _ = (∑ k : Fin M, (dmSymMarkovMatrix X ε ^ t) a k * ψ r k) /
            Real.sqrt (dmDegree X ε a) := (sum_div ..).symm
      _ = (dmEigenvalue X ε r ^ t * ψ r a) / Real.sqrt (dmDegree X ε a) := by rw [heig]
      _ = dmEigenvalue X ε r ^ t * dmRightEigenvector X ε r a := by
          rw [dmRightEigenvector_apply, mul_div_assoc]
  rw [diffusionDistSq_eq_norm_sq_dmScaledRow, ← ψ.sum_sq_inner_right]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [inner_sub_right, hinner_row r i, hinner_row r j, ← mul_sub, mul_pow, ← pow_mul]; ring

end AffinityAndMarkov

section Embedding

/-- Diffusion Maps $d$-dimensional coordinate embedding
$\Phi_M(\mathbf{x}_m) = (\lambda_1 u_{1,m}, \dots, \lambda_d u_{d,m}) \in \mathbb{R}^d$. -/
def dmEmbedding {M d : ℕ} (lam : Fin d → ℝ) (u : Fin d → Fin M → ℝ) (m : Fin M) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun l ↦ lam l * u l m
lemma dmEmbedding_def {M d : ℕ} (lam : Fin d → ℝ) (u : Fin d → Fin M → ℝ) (m : Fin M) :
    dmEmbedding lam u m = WithLp.toLp 2 fun l ↦ lam l * u l m := by rfl
@[simp, grind =] lemma dmEmbedding_apply {M d : ℕ} (lam : Fin d → ℝ) (u : Fin d → Fin M → ℝ)
    (m : Fin M) (l : Fin d) : dmEmbedding lam u m l = lam l * u l m := by rfl

/-- Squared Euclidean distance between embedded snapshots equals
$\sum_{\ell=1}^d \lambda_\ell^2 (u_{\ell,i} - u_{\ell,j})^2$. -/
theorem norm_sq_dmEmbedding_sub {M d : ℕ} (lam : Fin d → ℝ) (u : Fin d → Fin M → ℝ)
    (i j : Fin M) : ‖dmEmbedding lam u i - dmEmbedding lam u j‖ ^ 2 =
      ∑ l : Fin d, lam l ^ 2 * (u l i - u l j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine sum_congr rfl fun l _ ↦ ?_
  simp only [PiLp.sub_apply, dmEmbedding_apply, Real.norm_eq_abs, sq_abs]; ring

/-- **Full-spectrum isometric identity at $t = 1$**: retaining all $M$ eigenpairs makes squared
Euclidean distance in the Diffusion Maps space coincide identically with $D_1^2(\mathbf{x}_i,
\mathbf{x}_j)$. -/
theorem diffusionDistSq_one_eq_norm_sq_fullEmbedding {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i j : Fin M) :
    ‖dmEmbedding (dmEigenvalue X ε) (dmRightEigenvector X ε) i -
        dmEmbedding (dmEigenvalue X ε) (dmRightEigenvector X ε) j‖ ^ 2 =
      diffusionDistSq X ε 1 i j := by
  rw [norm_sq_dmEmbedding_sub, diffusionDistSq_eq_sum_eigenvalues_pow]

/-- **Truncated embedding lower bound at $t = 1$**: for any injective selection
`sel : Fin d → Fin M` of $d$ distinct eigenmodes, squared Euclidean distance in the $d$-dimensional
Diffusion Maps coordinate space is bounded above by $D_1^2(\mathbf{x}_i, \mathbf{x}_j)$. -/
theorem norm_sq_dmEmbedding_sub_le_diffusionDistSq_one {M N d : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) {sel : Fin d → Fin M} (hsel : Injective sel)
    (i j : Fin M) :
    ‖dmEmbedding (dmEigenvalue X ε ∘ sel) (dmRightEigenvector X ε ∘ sel) i -
        dmEmbedding (dmEigenvalue X ε ∘ sel) (dmRightEigenvector X ε ∘ sel) j‖ ^ 2 ≤
      diffusionDistSq X ε 1 i j := by
  classical
  rw [norm_sq_dmEmbedding_sub, diffusionDistSq_eq_sum_eigenvalues_pow]
  simp only [Function.comp_apply, mul_one]
  let f : Fin M → ℝ := fun r ↦
    dmEigenvalue X ε r ^ 2 * (dmRightEigenvector X ε r i - dmRightEigenvector X ε r j) ^ 2
  calc
    ∑ l : Fin d, f (sel l) = ∑ r ∈ univ.image sel, f r :=
      (sum_image fun _ _ _ _ h ↦ hsel h).symm
    _ ≤ ∑ r : Fin M, f r :=
      sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact mode-truncation residual identity at $t = 1$: the discrepancy between $D_1^2$ and the
squared Euclidean distance of an injectively selected $d$-mode embedding equals the sum over the
discarded modes. -/
theorem diffusionDistSq_one_sub_norm_sq_dmEmbedding {M N d : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) {sel : Fin d → Fin M}
    (hsel : Injective sel) (i j : Fin M) :
    diffusionDistSq X ε 1 i j -
        ‖dmEmbedding (dmEigenvalue X ε ∘ sel) (dmRightEigenvector X ε ∘ sel) i -
            dmEmbedding (dmEigenvalue X ε ∘ sel) (dmRightEigenvector X ε ∘ sel) j‖ ^ 2 =
      ∑ r ∈ (univ.image sel)ᶜ,
        dmEigenvalue X ε r ^ 2 *
          (dmRightEigenvector X ε r i - dmRightEigenvector X ε r j) ^ 2 := by
  rw [norm_sq_dmEmbedding_sub, diffusionDistSq_eq_sum_eigenvalues_pow]
  simp only [Function.comp_apply, mul_one]
  let f : Fin M → ℝ := fun r ↦
    dmEigenvalue X ε r ^ 2 * (dmRightEigenvector X ε r i - dmRightEigenvector X ε r j) ^ 2
  change (∑ r : Fin M, f r) - (∑ l : Fin d, f (sel l)) = ∑ r ∈ (univ.image sel)ᶜ, f r
  rw [← sum_image (f := f) fun _ _ _ _ h ↦ hsel h]
  linarith [sum_add_sum_compl (univ.image sel) f]

end Embedding

section Nystrom
variable {M N : ℕ}

/-- Normalized out-of-sample Nyström kernel
$k_M(\mathbf{x}, \mathbf{x}_m) = k_\epsilon(\mathbf{x}, \mathbf{x}_m) /
\sum_{j=1}^M k_\epsilon(\mathbf{x}, \mathbf{x}_j)$. -/
def nystromKernel (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (m : Fin M) : ℝ := gaussianKernel ε x (X m) / ∑ j : Fin M, gaussianKernel ε x (X j)
lemma nystromKernel_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    nystromKernel X ε = fun x m ↦
      gaussianKernel ε x (X m) / ∑ j : Fin M, gaussianKernel ε x (X j) := by rfl
@[simp, grind =] lemma nystromKernel_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (m : Fin M) :
    nystromKernel X ε x m = gaussianKernel ε x (X m) / ∑ j : Fin M, gaussianKernel ε x (X j) := by
  rfl

/-- Strict positivity of the normalized Nyström kernel weights. -/
lemma nystromKernel_pos (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (m : Fin M) : 0 < nystromKernel X ε x m :=
  div_pos (gaussianKernel_pos ε x (X m))
    (sum_pos (fun j _ ↦ gaussianKernel_pos ε x (X j)) ⟨m, mem_univ m⟩)

/-- For $M \ge 1$, the Nyström kernel weights at any query point $\mathbf{x} \in \mathbb{R}^N$ form
a probability distribution over the $M$ training snapshots. -/
theorem isProbDist_nystromKernel [NeZero M] (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : IsProbDist (nystromKernel X ε x) := by
  have hden : 0 < ∑ j : Fin M, gaussianKernel ε x (X j) :=
    sum_pos (fun j _ ↦ gaussianKernel_pos ε x (X j)) univ_nonempty
  refine ⟨fun m ↦ (nystromKernel_pos X ε x m).le, ?_⟩
  simp_rw [nystromKernel_apply, ← sum_div]; exact div_self hden.ne'

/-- Single-mode Nyström out-of-sample coordinate extension
$\phi_M(\mathbf{x}) = \lambda^{-1} \sum_{m=1}^M k_M(\mathbf{x}, \mathbf{x}_m)\,u_m$. -/
def nystromCoord (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (lam : ℝ) (u : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ := lam⁻¹ * ∑ m : Fin M, nystromKernel X ε x m * u m
lemma nystromCoord_def (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (lam : ℝ) (u : Fin M → ℝ) :
    nystromCoord X ε lam u = fun x ↦ lam⁻¹ * ∑ m : Fin M, nystromKernel X ε x m * u m := by rfl
@[simp, grind =] lemma nystromCoord_apply (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (lam : ℝ)
    (u : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    nystromCoord X ε lam u x = lam⁻¹ * ∑ m : Fin M, nystromKernel X ε x m * u m := by rfl

/-- Vector-valued $d$-dimensional Nyström out-of-sample coordinate map
$\Phi_M(\mathbf{x}) = (\phi_{1,M}(\mathbf{x}), \dots, \phi_{d,M}(\mathbf{x})) \in \mathbb{R}^d$. -/
def nystromMap {d : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (lam : Fin d → ℝ)
    (u : Fin d → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun l ↦ nystromCoord X ε (lam l) (u l) x
lemma nystromMap_def {d : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (lam : Fin d → ℝ)
    (u : Fin d → Fin M → ℝ) :
    nystromMap X ε lam u = fun x ↦ WithLp.toLp 2 fun l ↦ nystromCoord X ε (lam l) (u l) x := by
  rfl
@[simp, grind =] lemma nystromMap_apply {d : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (lam : Fin d → ℝ) (u : Fin d → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) (l : Fin d) :
    nystromMap X ε lam u x l = nystromCoord X ε (lam l) (u l) x := by rfl

/-- Evaluating the normalized Nyström kernel at a training snapshot $\mathbf{x}_i$ recovers the
$(i, m)$ entry of the Markov transition matrix $\mathbf{M}$. -/
theorem nystromKernel_inSample (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (i m : Fin M) :
    nystromKernel X ε (X i) m = dmMarkovMatrix X ε i m := by
  rw [nystromKernel_apply, dmMarkovMatrix_apply, dmDegree_apply]
  simp only [gaussianAffinityMatrix_apply]

/-- **Exact in-sample reproduction of Nyström coordinates**: for any eigenpair $(\lambda,
\mathbf{u})$ of $\mathbf{M}$ with $\lambda \ne 0$, evaluating `nystromCoord` at training snapshot
$\mathbf{x}_i$ reproduces $u_i$ identically. -/
theorem nystromCoord_inSample_eq (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) {lam : ℝ}
    {u : Fin M → ℝ} (heig : dmMarkovMatrix X ε *ᵥ u = lam • u) (hlam : lam ≠ 0) (i : Fin M) :
    nystromCoord X ε lam u (X i) = u i := by
  rw [nystromCoord_apply]; simp_rw [nystromKernel_inSample]
  have hi := congrFun heig i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  rw [hi, inv_mul_cancel_left₀ hlam]

/-- Exact in-sample eigenvector reproduction for `dmRightEigenvector` on injective point clouds
with $\epsilon \ne 0$. -/
theorem nystromCoord_dmRightEigenvector_inSample (X : Fin M → EuclideanSpace ℝ (Fin N)) {ε : ℝ}
    (hε : ε ≠ 0) (hX : Injective X) (r i : Fin M) :
    nystromCoord X ε (dmEigenvalue X ε r) (dmRightEigenvector X ε r) (X i) =
      dmRightEigenvector X ε r i :=
  nystromCoord_inSample_eq X ε (dmMarkovMatrix_mulVec_dmRightEigenvector X ε r)
    (dmEigenvalue_pos X hε hX r).ne' i

/-- Smoothness ($C^\infty$) of the normalized Nyström kernel weight on $\mathbb{R}^N$. -/
theorem contDiff_nystromKernel (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (m : Fin M) :
    ContDiff ℝ ∞ (fun x ↦ nystromKernel X ε x m) := by
  simp only [nystromKernel_apply]
  refine (contDiff_gaussianKernel_left ε (X m)).div
    (ContDiff.sum fun j _ ↦ contDiff_gaussianKernel_left ε (X j)) fun x ↦ ?_
  exact (sum_pos (fun j _ ↦ gaussianKernel_pos ε x (X j)) ⟨m, mem_univ m⟩).ne'

/-- **Smoothness of Nyström coordinate extension**: `nystromCoord X ε lam u` is $C^\infty$ on the
entire ambient space $\mathbb{R}^N$. -/
theorem contDiff_nystromCoord (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε lam : ℝ)
    (u : Fin M → ℝ) : ContDiff ℝ ∞ (nystromCoord X ε lam u) := by
  rw [nystromCoord_def]
  exact contDiff_const.mul
    (ContDiff.sum fun m _ ↦ (contDiff_nystromKernel X ε m).mul contDiff_const)

/-- **Smoothness of the $d$-dimensional Nyström out-of-sample map**: `nystromMap X ε lam u` is
$C^\infty$ from $\mathbb{R}^N$ to $\mathbb{R}^d$. -/
theorem contDiff_nystromMap {d : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (lam : Fin d → ℝ) (u : Fin d → Fin M → ℝ) : ContDiff ℝ ∞ (nystromMap X ε lam u) := by
  rw [contDiff_piLp]; intro l
  simpa only [nystromMap_apply] using contDiff_nystromCoord X ε (lam l) (u l)

end Nystrom

end

end Papers.arxiv_2609_24332

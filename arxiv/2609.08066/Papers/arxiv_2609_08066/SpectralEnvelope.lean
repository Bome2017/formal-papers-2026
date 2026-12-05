module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.KrylovRecurrences
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ritz Residual Bounds and Common Spectral Convergence Envelopes

This module formalizes the computed Ritz-value residual bound and the common enlarged-model
convergence envelope for Hestenes–Stiefel conjugate gradient and direct Lanczos–Galerkin:

1. **A posteriori residual bound for computed Ritz values**: bounds the distance from any Ritz
   value $\theta$ of $T_k$ to the spectrum $\sigma(A)$ of symmetric positive definite $A$ in terms
   of $\|F_k\|_2 + \beta_{k+1} |e_k^T s| \|v_{k+1}\|_2$ divided by $\|V_k s\|_2$, and deduces
   positive definiteness of $T_k$ and unique solvability of its Galerkin system when this bound is
   strictly below $\lambda_{\min}(A)$.
2. **Common Chebyshev convergence bound for enlarged Lanczos models**: establishes the $A^{-1}$-norm
   and Euclidean-norm residual contraction bounds on any symmetric model matrix $\widehat A_\ell$
   with spectrum in $[\lambda_{\min}(A) - \delta, \lambda_{\max}(A) + \delta]$, proves the exact
   CG–Lanczos residual-norm product identity for the Jacobi matrix recovered from stored CG
   coefficients via its unit-bidiagonal Cholesky factorization, derives the stored CG residual
   transfer bound, and proves the direct Lanczos true-residual identity and transfer inequality.

## Main declarations

- `Papers.«arxiv-2609.08066».infDist_spectrum_mul_norm_le`,
  `Papers.«arxiv-2609.08066».ritz_lifted_residual_eq`,
  `Papers.«arxiv-2609.08066».ritz_residual_infDist_spectrum_le`,
  `Papers.«arxiv-2609.08066».ritz_posDef_and_unique_galerkin_of_lt_minEigenvalue`,
  `Papers.«arxiv-2609.08066».computed_ritz_residual_bound_and_posDef`.
- `Papers.«arxiv-2609.08066».chebyshevRate`,
  `Papers.«arxiv-2609.08066».exactCgResidual`,
  `Papers.«arxiv-2609.08066».cgRecoveredAlpha`,
  `Papers.«arxiv-2609.08066».cgRecoveredSubdiag`,
  `Papers.«arxiv-2609.08066».cgRecoveredTridiag`,
  `Papers.«arxiv-2609.08066».cgRecoveredNextBeta`.
- `Papers.«arxiv-2609.08066».enlarged_model_cg_residual_bounds`,
  `Papers.«arxiv-2609.08066».exactCgResidual_of_isArnoldiDecomp`,
  `Papers.«arxiv-2609.08066».exactCgResidual_sq_div_eq_prod_cgBeta`,
  `Papers.«arxiv-2609.08066».stored_cg_residual_ratio_le_enlarged_model`,
  `Papers.«arxiv-2609.08066».direct_lanczos_true_residual_eq`,
  `Papers.«arxiv-2609.08066».direct_lanczos_true_residual_norm_le_enlarged_model`,
  `Papers.«arxiv-2609.08066».spectral_envelope_fin_two_witness`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - Proposition `\label{prop:singular-T}` and `\label{eq:ritz-a-posteriori}`:
    `ritz_lifted_residual_eq`, `ritz_residual_infDist_spectrum_le`,
    `ritz_posDef_and_unique_galerkin_of_lt_minEigenvalue`,
    `computed_ritz_residual_bound_and_posDef`.
  - Section `\label{sec:envelope}`, Proposition `\label{prop:envelope}`:
    `chebyshevRate`, `exactCgResidual`, `cgRecoveredAlpha`, `cgRecoveredSubdiag`,
    `cgRecoveredTridiag`, `cgRecoveredNextBeta`, `enlarged_model_cg_residual_bounds`,
    `exactCgResidual_of_isArnoldiDecomp`, `exactCgResidual_sq_div_eq_prod_cgBeta`,
    `stored_cg_residual_ratio_le_enlarged_model`, `direct_lanczos_true_residual_eq`,
    `direct_lanczos_true_residual_norm_le_enlarged_model`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Residual bound for computed Ritz values -/

section ComputedRitzResidual

private lemma toEuclideanLin_apply_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := rfl

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  change (A * B) *ᵥ x.ofLp = A *ᵥ (B *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

private lemma one_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  change (1 : Matrix n n ℝ) *ᵥ x.ofLp = x.ofLp
  rw [Matrix.one_mulVec]

private lemma sub_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  rw [map_sub, LinearMap.sub_apply]

private lemma add_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  rw [map_add, LinearMap.add_apply]

private lemma smul_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  rw [map_smul, LinearMap.smul_apply]

private lemma vecMulVec_single_toEuclideanLin {n k : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (idx : Fin k) (s : EuclideanSpace ℝ (Fin k)) :
    (Matrix.vecMulVec v.ofLp (Pi.single idx (1 : ℝ))).toEuclideanLin s =
      (s.ofLp idx) • v := by
  apply WithLp.ofLp_injective 2
  ext i
  change (Matrix.vecMulVec v.ofLp (Pi.single idx (1 : ℝ)) *ᵥ s.ofLp) i = s.ofLp idx * v.ofLp i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single idx]
  · simp [Matrix.vecMulVec_apply, mul_comm]
  · intro j _ hj
    simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ idx))

private lemma norm_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  have hm := M.l2_opNorm_mulVec x
  have heq : (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ x.ofLp) = M.toEuclideanLin x := rfl
  rwa [heq] at hm

private lemma prod_sqrt_eq_sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]

private lemma toEuclideanLin_single_zero_eq_col {N k : ℕ} [NeZero k]
    (V : Matrix (Fin N) (Fin k) ℝ) :
    V.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ (1 : ℝ))) =
      WithLp.toLp 2 (fun r ↦ V r ⟨0, NeZero.pos k⟩) := by
  apply WithLp.ofLp_injective 2
  ext r
  change (V *ᵥ Pi.single ⟨0, NeZero.pos k⟩ (1 : ℝ)) r = V r ⟨0, NeZero.pos k⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, NeZero.pos k⟩]
  · simp
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma norm_col_of_conjTranspose_mul_eq_one {N k : ℕ} {V : Matrix (Fin N) (Fin k) ℝ}
    (hV : Vᴴ * V = 1) (idx : Fin k) :
    ‖(WithLp.toLp 2 (fun r ↦ V r idx) : EuclideanSpace ℝ (Fin N))‖ = 1 := by
  have hdiag := congrFun (congrFun hV idx) idx
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply_eq]
    at hdiag
  have hsq : ‖(WithLp.toLp 2 (fun r ↦ V r idx) : EuclideanSpace ℝ (Fin N))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs, sq] using hdiag
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun r ↦ V r idx) : EuclideanSpace ℝ (Fin N))]

/-- For any real symmetric matrix `A` on a nonempty finite index set, `‖(A - θ • 1) y‖` is bounded
below by `Metric.infDist θ (spectrum ℝ A) * ‖y‖`, and the spectral distance is attained at an
eigenvalue of `A`. -/
theorem infDist_spectrum_mul_norm_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (θ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist θ (spectrum ℝ A) * ‖y‖ ≤ ‖(A - θ • 1).toEuclideanLin y‖ ∧
      ∃ j : Fin n, |θ - hA.eigenvalues j| = Metric.infDist θ (spectrum ℝ A) := by
  have hspec_eq : spectrum ℝ A = Set.range hA.eigenvalues := hA.spectrum_real_eq_range_eigenvalues
  have hfin : (spectrum ℝ A).Finite := by rw [hspec_eq]; exact Set.finite_range _
  have hne : (spectrum ℝ A).Nonempty := by
    rw [hspec_eq]; exact ⟨hA.eigenvalues ⟨0, NeZero.pos n⟩, ⟨⟨0, NeZero.pos n⟩, rfl⟩⟩
  obtain ⟨lam, hlam_mem, hlam_dist⟩ := hfin.isCompact.exists_infDist_eq_dist hne θ
  rw [hspec_eq] at hlam_mem
  obtain ⟨j₀, rfl⟩ := hlam_mem
  refine ⟨?_, j₀, by rw [hlam_dist, Real.dist_eq]⟩
  let b := hA.eigenvectorBasis
  have hspec_b : ∀ j : Fin n,
      (A - θ • 1).toEuclideanLin (b j) = (hA.eigenvalues j - θ) • b j := fun j ↦ by
    have hbj : A.toEuclideanLin (b j) = hA.eigenvalues j • b j :=
      WithLp.ofLp_injective 2 (hA.mulVec_eigenvectorBasis j)
    rw [sub_toEuclideanLin_apply, smul_toEuclideanLin_apply, hbj, one_toEuclideanLin_apply,
      sub_smul]
  have hy_sq : ‖y‖ ^ 2 = ∑ j : Fin n, (b.repr y j) ^ 2 := by
    rw [← b.repr.norm_map y, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hAy_repr : ∀ j : Fin n,
      b.repr ((A - θ • 1).toEuclideanLin y) j = (hA.eigenvalues j - θ) * b.repr y j := fun j ↦ by
    have hsymm : (A - θ • 1).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isHermitian_iff_isSymm.mp hA).sub (Matrix.isSymm_one.smul θ))
    rw [b.repr_apply_apply, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hsymm.eq, hspec_b j,
      inner_smul_left, conj_trivial, ← b.repr_apply_apply]
  have hAy_sq : ‖(A - θ • 1).toEuclideanLin y‖ ^ 2 =
      ∑ j : Fin n, (θ - hA.eigenvalues j) ^ 2 * (b.repr y j) ^ 2 := by
    rw [← b.repr.norm_map ((A - θ • 1).toEuclideanLin y), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hAy_repr j, Real.norm_eq_abs, sq_abs]; ring
  have hd_nn : 0 ≤ Metric.infDist θ (spectrum ℝ A) := Metric.infDist_nonneg
  have hsq : (Metric.infDist θ (spectrum ℝ A) * ‖y‖) ^ 2 ≤
      ‖(A - θ • 1).toEuclideanLin y‖ ^ 2 := by
    rw [mul_pow, hy_sq, Finset.mul_sum, hAy_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_le : Metric.infDist θ (spectrum ℝ A) ≤ |θ - hA.eigenvalues j| := by
      simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem
        (show hA.eigenvalues j ∈ spectrum ℝ A by rw [hspec_eq]; exact ⟨j, rfl⟩)
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs (θ - hA.eigenvalues j)]; exact pow_le_pow_left₀ hd_nn hj_le 2)
      (sq_nonneg _)
  exact (sq_le_sq₀ (mul_nonneg hd_nn (norm_nonneg y)) (norm_nonneg _)).mp hsq

/-- Lifted Ritz residual identity `(A - θ • 1) (V s) = F s + (β_{k+1} * s_{k-1}) • v_{k+1}` for an
eigenpair `(θ, s)` of `T` under a perturbed Lanczos relation. -/
theorem ritz_lifted_residual_eq {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ) (β_next : ℝ)
    (v_next : EuclideanSpace ℝ (Fin n)) (F : Matrix (Fin n) (Fin k) ℝ)
    (hrel : A * V = V * T +
      β_next • Matrix.vecMulVec v_next.ofLp
        (Pi.single ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ 1) + F)
    {θ : ℝ} {s : EuclideanSpace ℝ (Fin k)} (heig : T.toEuclideanLin s = θ • s) :
    (A - θ • 1).toEuclideanLin (V.toEuclideanLin s) =
      F.toEuclideanLin s +
        (β_next * s.ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) • v_next := by
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
  have hAV : (A * V).toEuclideanLin s = A.toEuclideanLin (V.toEuclideanLin s) :=
    mul_toEuclideanLin_apply A V s
  have hVT : (V * T).toEuclideanLin s = θ • V.toEuclideanLin s := by
    rw [mul_toEuclideanLin_apply, heig, map_smul]
  have hdiff : A * V - V * T =
      β_next • Matrix.vecMulVec v_next.ofLp (Pi.single lastIdx 1) + F := by rw [hrel]; abel
  calc (A - θ • 1).toEuclideanLin (V.toEuclideanLin s)
      = A.toEuclideanLin (V.toEuclideanLin s) - θ • V.toEuclideanLin s := by
          rw [sub_toEuclideanLin_apply, smul_toEuclideanLin_apply, one_toEuclideanLin_apply]
    _ = (A * V - V * T).toEuclideanLin s := by rw [sub_toEuclideanLin_apply, hAV, hVT]
    _ = (β_next • Matrix.vecMulVec v_next.ofLp (Pi.single lastIdx 1) + F).toEuclideanLin s := by
          rw [hdiff]
    _ = F.toEuclideanLin s + (β_next * s.ofLp lastIdx) • v_next := by
          rw [add_toEuclideanLin_apply, smul_toEuclideanLin_apply,
            vecMulVec_single_toEuclideanLin, smul_smul, add_comm]

/-- A posteriori spectral distance bound for a unit-norm Ritz pair `(θ, s)` of `T` with nonzero
lifted vector `y = V s`. -/
theorem ritz_residual_infDist_spectrum_le {n k : ℕ} [NeZero n] [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {V : Matrix (Fin n) (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ} {β_next : ℝ} (hβ : 0 ≤ β_next)
    {v_next : EuclideanSpace ℝ (Fin n)} {F : Matrix (Fin n) (Fin k) ℝ}
    (hrel : A * V = V * T +
      β_next • Matrix.vecMulVec v_next.ofLp
        (Pi.single ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ 1) + F)
    {θ : ℝ} {s : EuclideanSpace ℝ (Fin k)} (heig : T.toEuclideanLin s = θ • s)
    (hs : ‖s‖ = 1) (hy : V.toEuclideanLin s ≠ 0) :
    Metric.infDist θ (spectrum ℝ A) ≤
      (‖F‖ + β_next * |s.ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩| * ‖v_next‖) /
        ‖V.toEuclideanLin s‖ := by
  set y := V.toEuclideanLin s
  rw [le_div_iff₀ (norm_pos_iff.mpr hy)]
  calc Metric.infDist θ (spectrum ℝ A) * ‖y‖
      ≤ ‖(A - θ • 1).toEuclideanLin y‖ := (infDist_spectrum_mul_norm_le hA θ y).1
    _ = ‖F.toEuclideanLin s +
          (β_next * s.ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) • v_next‖ := by
        rw [ritz_lifted_residual_eq A V T β_next v_next F hrel heig]
    _ ≤ ‖F.toEuclideanLin s‖ +
          ‖(β_next * s.ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) • v_next‖ :=
        norm_add_le _ _
    _ ≤ ‖F‖ + β_next * |s.ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩| * ‖v_next‖ := by
        have hFs : ‖F.toEuclideanLin s‖ ≤ ‖F‖ := by simpa [hs] using norm_toEuclideanLin_le F s
        have hsmul :
            ‖(β_next * s.ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) • v_next‖ =
              β_next * |s.ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩| * ‖v_next‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ, mul_assoc]
        linarith

/-- If an orthonormal eigenbasis `s` of symmetric `T` has nonzero lifted vectors `V (s i)` whose
a posteriori Ritz residual quotients are strictly smaller than `λ_min(A)` for SPD `A`, then `T` is
positive definite and its Galerkin linear system `T *ᵥ y = rhs` has a unique solution for every
right-hand side `rhs`. -/
theorem ritz_posDef_and_unique_galerkin_of_lt_minEigenvalue {n k : ℕ} [NeZero n] [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {V : Matrix (Fin n) (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsSymm)
    {β_next : ℝ} (hβ : 0 ≤ β_next)
    {v_next : EuclideanSpace ℝ (Fin n)} {F : Matrix (Fin n) (Fin k) ℝ}
    (hrel : A * V = V * T +
      β_next • Matrix.vecMulVec v_next.ofLp
        (Pi.single ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ 1) + F)
    {s : Fin k → EuclideanSpace ℝ (Fin k)} {θ : Fin k → ℝ}
    (horth : Orthonormal ℝ s) (heig : ∀ i : Fin k, T.toEuclideanLin (s i) = θ i • s i)
    (hVs : ∀ i : Fin k, V.toEuclideanLin (s i) ≠ 0)
    (hmax : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin k ↦
        (‖F‖ + β_next * |(s i).ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩| * ‖v_next‖) /
          ‖V.toEuclideanLin (s i)‖) < hA.isHermitian.minEigenvalue) :
    T.PosDef ∧ ∀ rhs : Fin k → ℝ, ∃! y : Fin k → ℝ, T *ᵥ y = rhs := by
  have hθ_pos : ∀ i : Fin k, 0 < θ i := fun i ↦ by
    have hdist_le := ritz_residual_infDist_spectrum_le hA.isHermitian hβ hrel (heig i) (horth.1 i)
      (hVs i)
    have hi_lt :
        (‖F‖ + β_next * |(s i).ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩| * ‖v_next‖) /
          ‖V.toEuclideanLin (s i)‖ < hA.isHermitian.minEigenvalue :=
      (Finset.le_sup' (f := fun i : Fin k ↦
        (‖F‖ + β_next * |(s i).ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩| * ‖v_next‖) /
          ‖V.toEuclideanLin (s i)‖) (Finset.mem_univ i)).trans_lt hmax
    obtain ⟨j, hj_eq⟩ := (infDist_spectrum_mul_norm_le hA.isHermitian (θ i) 0).2
    have habs_lt : |θ i - hA.isHermitian.eigenvalues j| < hA.isHermitian.minEigenvalue := by
      rw [hj_eq]; exact hdist_le.trans_lt hi_lt
    have hlam_ge := hA.isHermitian.minEigenvalue_le_eigenvalues j
    have hsub_lt : hA.isHermitian.eigenvalues j - θ i < hA.isHermitian.minEigenvalue :=
      (le_abs_self _).trans_lt (by rwa [abs_sub_comm])
    linarith
  have hT_herm : T.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hT
  have hcard : Fintype.card (Fin k) = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [finrank_euclideanSpace]
  let bT : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    OrthonormalBasis.mk horth (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card horth.linearIndependent).trans hcard)).ge
  have hbT_apply : ∀ i : Fin k, bT i = s i := fun i ↦ by simp [bT]
  have hT_pos : T.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hT_herm, fun x hx ↦ ?_⟩
    let xE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
    have hxE_ne : xE ≠ 0 := fun h ↦ hx (by simpa [xE] using congrArg WithLp.ofLp h)
    have hrepr_ne : bT.repr xE ≠ 0 := fun h0 ↦ hxE_ne (bT.repr.injective (by simp [h0]))
    have hexists : ∃ i : Fin k, bT.repr xE i ≠ 0 := by
      by_contra hall; push Not at hall; exact hrepr_ne (WithLp.ofLp_injective 2 (funext hall))
    obtain ⟨i₀, hi₀⟩ := hexists
    have hquad : star x ⬝ᵥ T *ᵥ x = ∑ i : Fin k, θ i * (bT.repr xE i) ^ 2 := by
      have h1 : star x ⬝ᵥ T *ᵥ x = ⟪xE, T.toEuclideanLin xE⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp only [star_trivial, RCLike.inner_apply', conj_trivial, dotProduct,
          toEuclideanLin_apply_ofLp, xE]
      rw [h1, ← bT.repr.inner_map_map xE (T.toEuclideanLin xE), PiLp.inner_apply]
      simp only [RCLike.inner_apply', conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomp : bT.repr (T.toEuclideanLin xE) i = θ i * bT.repr xE i := by
        rw [bT.repr_apply_apply, ← LinearMap.adjoint_inner_left,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hT_herm.eq, hbT_apply i, heig i,
          inner_smul_left, conj_trivial, ← hbT_apply i, ← bT.repr_apply_apply]
      rw [hcomp]; ring
    rw [hquad]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hθ_pos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hθ_pos i₀) (sq_pos_of_ne_zero hi₀)⟩
  refine ⟨hT_pos, fun rhs ↦ ?_⟩
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_pos.isUnit
  refine ⟨T⁻¹ *ᵥ rhs, ?_, fun y hy ↦ ?_⟩
  · change T *ᵥ (T⁻¹ *ᵥ rhs) = rhs
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hdet, Matrix.one_mulVec]
  · calc y = (T⁻¹ * T) *ᵥ y := by rw [Matrix.nonsing_inv_mul T hdet, Matrix.one_mulVec]
      _ = T⁻¹ *ᵥ (T *ᵥ y) := (Matrix.mulVec_mulVec y T⁻¹ T).symm
      _ = T⁻¹ *ᵥ rhs := by rw [hy]

/-- Combined residual distance bound and positive-definiteness / unique Galerkin solvability
criterion for computed Ritz values under `A * V = V * T + β_{k+1} v_{k+1} e_kᵀ + F`. -/
theorem computed_ritz_residual_bound_and_posDef {n k : ℕ} [NeZero n] [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {V : Matrix (Fin n) (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsSymm)
    {β_next : ℝ} (hβ : 0 ≤ β_next)
    {v_next : EuclideanSpace ℝ (Fin n)} {F : Matrix (Fin n) (Fin k) ℝ}
    (hrel : A * V = V * T +
      β_next • Matrix.vecMulVec v_next.ofLp
        (Pi.single ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ 1) + F) :
    (∀ (θ : ℝ) (s : EuclideanSpace ℝ (Fin k)),
      T.toEuclideanLin s = θ • s → ‖s‖ = 1 → V.toEuclideanLin s ≠ 0 →
        Metric.infDist θ (spectrum ℝ A) ≤
          (‖F‖ + β_next * |s.ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩| * ‖v_next‖) /
            ‖V.toEuclideanLin s‖) ∧
    (∀ (s : Fin k → EuclideanSpace ℝ (Fin k)) (θ : Fin k → ℝ),
      Orthonormal ℝ s → (∀ i : Fin k, T.toEuclideanLin (s i) = θ i • s i) →
        (∀ i : Fin k, V.toEuclideanLin (s i) ≠ 0) →
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin k ↦
            (‖F‖ +
                β_next * |(s i).ofLp ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩| * ‖v_next‖) /
              ‖V.toEuclideanLin (s i)‖) < hA.isHermitian.minEigenvalue →
        T.PosDef ∧ ∀ rhs : Fin k → ℝ, ∃! y : Fin k → ℝ, T *ᵥ y = rhs) :=
  ⟨fun _ _ heig hs hy ↦ ritz_residual_infDist_spectrum_le hA.isHermitian hβ hrel heig hs hy,
    fun _ _ horth heig hVs hmax ↦
      ritz_posDef_and_unique_galerkin_of_lt_minEigenvalue hA hT hβ hrel horth heig hVs hmax⟩

end ComputedRitzResidual

/-! ### Common spectral convergence bound for enlarged Lanczos models -/

section EnlargedModelEnvelope

/-- Chebyshev contraction factor `(√κ - 1) / (√κ + 1)` associated with condition ratio `κ`. -/
noncomputable def chebyshevRate (κ : ℝ) : ℝ :=
  (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

theorem chebyshevRate_def (κ : ℝ) :
    chebyshevRate κ = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by rfl

@[simp, grind =] theorem chebyshevRate_one : chebyshevRate 1 = 0 := by
  simp [chebyshevRate_def]

theorem chebyshevRate_nonneg {κ : ℝ} (hκ : 1 ≤ κ) : 0 ≤ chebyshevRate κ := by
  rw [chebyshevRate_def]
  have h1 : 1 ≤ Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ
  exact div_nonneg (sub_nonneg.mpr h1) (by linarith)

/-- Exact conjugate-gradient residual `b_hat - A_hat (cgIterate A_hat b_hat 0 j)` starting from
initial iterate `0`. -/
noncomputable def exactCgResidual {N : ℕ} (A_hat : Matrix (Fin N) (Fin N) ℝ)
    (b_hat : EuclideanSpace ℝ (Fin N)) (j : ℕ) : EuclideanSpace ℝ (Fin N) :=
  b_hat - A_hat.toEuclideanLin (A_hat.cgIterate b_hat 0 j)

theorem exactCgResidual_def {N : ℕ} (A_hat : Matrix (Fin N) (Fin N) ℝ)
    (b_hat : EuclideanSpace ℝ (Fin N)) (j : ℕ) :
    exactCgResidual A_hat b_hat j = b_hat - A_hat.toEuclideanLin (A_hat.cgIterate b_hat 0 j) := by
  rfl

@[simp, grind =] theorem exactCgResidual_zero {N : ℕ} (A_hat : Matrix (Fin N) (Fin N) ℝ)
    (b_hat : EuclideanSpace ℝ (Fin N)) :
    exactCgResidual A_hat b_hat 0 = b_hat := by
  simp [exactCgResidual_def]

/-- Common Chebyshev convergence bounds in both the `A_hat⁻¹`-energy norm and the Euclidean norm
for any symmetric enlarged model `A_hat` whose eigenvalues lie in
`[λ_min(A) - δ, λ_max(A) + δ]` with `0 ≤ δ < λ_min(A)`. -/
theorem enlarged_model_cg_residual_bounds {n N : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < hA.isHermitian.minEigenvalue)
    {A_hat : Matrix (Fin N) (Fin N) ℝ} (hA_hat_symm : A_hat.IsSymm)
    (hspec : ∀ i : Fin N, (Matrix.isHermitian_iff_isSymm.mpr hA_hat_symm).eigenvalues i ∈
      Set.Icc (hA.isHermitian.minEigenvalue - δ) (hA.isHermitian.maxEigenvalue + δ))
    {b_hat : EuclideanSpace ℝ (Fin N)} (hb_hat : b_hat ≠ 0) (j : ℕ) :
    let a_star := hA.isHermitian.minEigenvalue - δ
    let b_star := hA.isHermitian.maxEigenvalue + δ
    let κ_hat := b_star / a_star
    let q_star := chebyshevRate κ_hat
    A_hat.PosDef ∧
      invEnergyNorm A_hat (exactCgResidual A_hat b_hat j) /
          invEnergyNorm A_hat (exactCgResidual A_hat b_hat 0) ≤ 2 * q_star ^ j ∧
      ‖exactCgResidual A_hat b_hat j‖ / ‖exactCgResidual A_hat b_hat 0‖ ≤
        2 * Real.sqrt κ_hat * q_star ^ j := by
  dsimp only
  set a_star := hA.isHermitian.minEigenvalue - δ
  set b_star := hA.isHermitian.maxEigenvalue + δ
  set κ_hat := b_star / a_star
  set q_star := chebyshevRate κ_hat
  have ha_pos : 0 < a_star := sub_pos.mpr hδ
  have hab : a_star ≤ b_star := by linarith [hA.isHermitian.minEigenvalue_le_maxEigenvalue]
  have hq_nn : 0 ≤ q_star := chebyshevRate_nonneg ((one_le_div ha_pos).mpr hab)
  have hA_hat_herm : A_hat.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA_hat_symm
  have hA_hat_pos : A_hat.PosDef :=
    hA_hat_herm.posDef_iff_eigenvalues_pos.mpr fun i ↦ lt_of_lt_of_le ha_pos (hspec i).1
  have hN_ne : Nonempty (Fin N) := by
    by_contra hN; rw [not_nonempty_iff] at hN; exact hb_hat (Subsingleton.elim _ _)
  let x_star := A_hat⁻¹.toEuclideanLin b_hat
  have hAx_star : A_hat.toEuclideanLin x_star = b_hat := by
    rw [← mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv A_hat ((Matrix.isUnit_iff_isUnit_det A_hat).mp hA_hat_pos.isUnit),
      one_toEuclideanLin_apply]
  have hres_inv : ∀ m : ℕ, invEnergyNorm A_hat (exactCgResidual A_hat b_hat m) =
      A_hat.energyNorm (A_hat.cgIterate b_hat 0 m - x_star) := fun m ↦ by
    have heq : exactCgResidual A_hat b_hat m =
        -(A_hat.toEuclideanLin (A_hat.cgIterate b_hat 0 m - x_star)) := by
      rw [exactCgResidual_def, map_sub, hAx_star, neg_sub]
    rw [heq, invEnergyNorm_neg, invEnergyNorm_toEuclideanLin hA_hat_pos]
  have hinv_le : invEnergyNorm A_hat (exactCgResidual A_hat b_hat j) ≤
      2 * q_star ^ j * invEnergyNorm A_hat (exactCgResidual A_hat b_hat 0) := by
    rw [hres_inv j, hres_inv 0, Matrix.cgIterate_zero]
    exact A_hat.energyNorm_cgIterate_sub_le_chebyshev hA_hat_pos ha_pos hab hspec b_hat 0 j
  have hr0_inv_pos : 0 < invEnergyNorm A_hat (exactCgResidual A_hat b_hat 0) := by
    rw [exactCgResidual_zero]
    exact lt_of_le_of_ne (invEnergyNorm_nonneg A_hat b_hat)
      (Ne.symm ((invEnergyNorm_eq_zero_iff hA_hat_pos).not.mpr hb_hat))
  have hbound1 : invEnergyNorm A_hat (exactCgResidual A_hat b_hat j) /
      invEnergyNorm A_hat (exactCgResidual A_hat b_hat 0) ≤ 2 * q_star ^ j :=
    (div_le_iff₀ hr0_inv_pos).mpr hinv_le
  have hmax_le : hA_hat_pos.isHermitian.maxEigenvalue ≤ b_star := by
    obtain ⟨i_max, hi_max⟩ :=
      Set.mem_range.mp hA_hat_pos.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    exact hi_max ▸ (hspec i_max).2
  have hmin_ge : a_star ≤ hA_hat_pos.isHermitian.minEigenvalue := by
    obtain ⟨i_min, hi_min⟩ :=
      Set.mem_range.mp hA_hat_pos.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    exact hi_min ▸ (hspec i_min).1
  have hrj_l2 : ‖exactCgResidual A_hat b_hat j‖ ≤
      Real.sqrt b_star * invEnergyNorm A_hat (exactCgResidual A_hat b_hat j) :=
    (norm_le_sqrt_maxEigenvalue_mul_invEnergyNorm hA_hat_pos _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmax_le) (invEnergyNorm_nonneg _ _))
  have hr0_inv_le : invEnergyNorm A_hat (exactCgResidual A_hat b_hat 0) ≤
      (Real.sqrt a_star)⁻¹ * ‖exactCgResidual A_hat b_hat 0‖ :=
    (invEnergyNorm_le_inv_sqrt_minEigenvalue_mul_norm hA_hat_pos _).trans
      (mul_le_mul_of_nonneg_right
        (inv_anti₀ (Real.sqrt_pos.mpr ha_pos) (Real.sqrt_le_sqrt hmin_ge)) (norm_nonneg _))
  have hr0_pos : 0 < ‖exactCgResidual A_hat b_hat 0‖ := by
    rw [exactCgResidual_zero]; exact norm_pos_iff.mpr hb_hat
  refine ⟨hA_hat_pos, hbound1, (div_le_iff₀ hr0_pos).mpr ?_⟩
  calc ‖exactCgResidual A_hat b_hat j‖
      ≤ Real.sqrt b_star * (2 * q_star ^ j *
          invEnergyNorm A_hat (exactCgResidual A_hat b_hat 0)) :=
        hrj_l2.trans (mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt b_star * (2 * q_star ^ j *
          ((Real.sqrt a_star)⁻¹ * ‖exactCgResidual A_hat b_hat 0‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr0_inv_le (by positivity)) (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt b_star / Real.sqrt a_star) * q_star ^ j *
          ‖exactCgResidual A_hat b_hat 0‖ := by ring
    _ = 2 * Real.sqrt κ_hat * q_star ^ j * ‖exactCgResidual A_hat b_hat 0‖ := by
        rw [← Real.sqrt_div (ha_pos.le.trans hab)]

/-- Diagonal entries `ᾱ_1 = 1 / a_0`, `ᾱ_{i+1} = 1 / a_i + b_{i-1} / a_{i-1}` of the Jacobi
tridiagonal matrix recovered in exact arithmetic from stored CG coefficients. -/
noncomputable def cgRecoveredAlpha {k : ℕ} (a_cg b_cg : Fin k → ℝ) (i : Fin k) : ℝ :=
  if hi : i.val = 0 then 1 / a_cg i
  else 1 / a_cg i + b_cg ⟨i.val - 1, by omega⟩ / a_cg ⟨i.val - 1, by omega⟩

theorem cgRecoveredAlpha_def {k : ℕ} (a_cg b_cg : Fin k → ℝ) :
    cgRecoveredAlpha a_cg b_cg = fun i ↦
      if hi : i.val = 0 then 1 / a_cg i
      else 1 / a_cg i + b_cg ⟨i.val - 1, by omega⟩ / a_cg ⟨i.val - 1, by omega⟩ := by rfl

@[simp, grind =] theorem cgRecoveredAlpha_apply {k : ℕ} (a_cg b_cg : Fin k → ℝ) (i : Fin k) :
    cgRecoveredAlpha a_cg b_cg i =
      if hi : i.val = 0 then 1 / a_cg i
      else 1 / a_cg i + b_cg ⟨i.val - 1, by omega⟩ / a_cg ⟨i.val - 1, by omega⟩ := by rfl

/-- Subdiagonal/superdiagonal vector `0` at index `0` and `√b_{i-1} / a_{i-1}` at index `i ≥ 1`
for the Jacobi tridiagonal matrix recovered from stored CG coefficients. -/
noncomputable def cgRecoveredSubdiag {k : ℕ} (a_cg b_cg : Fin k → ℝ) (i : Fin k) : ℝ :=
  if hi : i.val = 0 then 0
  else Real.sqrt (b_cg ⟨i.val - 1, by omega⟩) / a_cg ⟨i.val - 1, by omega⟩

theorem cgRecoveredSubdiag_def {k : ℕ} (a_cg b_cg : Fin k → ℝ) :
    cgRecoveredSubdiag a_cg b_cg = fun i ↦
      if hi : i.val = 0 then 0
      else Real.sqrt (b_cg ⟨i.val - 1, by omega⟩) / a_cg ⟨i.val - 1, by omega⟩ := by rfl

@[simp, grind =] theorem cgRecoveredSubdiag_apply {k : ℕ} (a_cg b_cg : Fin k → ℝ) (i : Fin k) :
    cgRecoveredSubdiag a_cg b_cg i =
      if hi : i.val = 0 then 0
      else Real.sqrt (b_cg ⟨i.val - 1, by omega⟩) / a_cg ⟨i.val - 1, by omega⟩ := by rfl

/-- Symmetric `k × k` Jacobi tridiagonal matrix recovered from stored CG coefficients `a_cg` and
`b_cg`. -/
noncomputable def cgRecoveredTridiag {k : ℕ} (a_cg b_cg : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  lanczosTridiag (cgRecoveredAlpha a_cg b_cg) (cgRecoveredSubdiag a_cg b_cg)

theorem cgRecoveredTridiag_def {k : ℕ} (a_cg b_cg : Fin k → ℝ) :
    cgRecoveredTridiag a_cg b_cg =
      lanczosTridiag (cgRecoveredAlpha a_cg b_cg) (cgRecoveredSubdiag a_cg b_cg) := by rfl

/-- Next Lanczos coupling coefficient `β̄_{k+1} = √(b_{k-1}) / a_{k-1}` recovered from stored CG
coefficients after `k` steps (`k ≥ 1`). -/
noncomputable def cgRecoveredNextBeta {k : ℕ} [NeZero k] (a_cg b_cg : Fin k → ℝ) : ℝ :=
  let last : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
  Real.sqrt (b_cg last) / a_cg last

theorem cgRecoveredNextBeta_def {k : ℕ} [NeZero k] (a_cg b_cg : Fin k → ℝ) :
    cgRecoveredNextBeta a_cg b_cg =
      Real.sqrt (b_cg ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) /
        a_cg ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by rfl

/-- Every `lanczosTridiag` matrix is upper Hessenberg. -/
theorem isUpperHessenberg_lanczosTridiag {m : ℕ} (alpha beta : Fin m → ℝ) :
    (lanczosTridiag alpha beta).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  have h1 : i ≠ j := fun h ↦ by omega
  have h2 : ¬ j.val = i.val + 1 := by omega
  have h3 : ¬ i.val = j.val + 1 := by omega
  rw [lanczosTridiag_apply,
    ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (h3 h)]

/-- Restricting an exact `k`-step Lanczos decomposition `IsArnoldiDecomp` on `lanczosTridiag` to
its first `j` columns (`j ≤ k`) yields an exact `j`-step `IsArnoldiDecomp` whose next vector has
unit norm whenever `j < k` or `‖v_next‖ = 1`. -/
theorem isArnoldiDecomp_prefix_lanczosTridiag {N k : ℕ} {A_hat : Matrix (Fin N) (Fin N) ℝ}
    {V_hat : Matrix (Fin N) (Fin k) ℝ} {alpha beta : Fin k → ℝ} {beta_next : ℝ}
    {v_next : EuclideanSpace ℝ (Fin N)}
    (hArn : A_hat.IsArnoldiDecomp V_hat (lanczosTridiag alpha beta) beta_next v_next)
    {j : ℕ} (hj_le : j ≤ k) :
    let V_j : Matrix (Fin N) (Fin j) ℝ := V_hat.submatrix id (Fin.castLE hj_le)
    let T_j : Matrix (Fin j) (Fin j) ℝ :=
      lanczosTridiag (alpha ∘ Fin.castLE hj_le) (beta ∘ Fin.castLE hj_le)
    let β_j : ℝ := if hj_lt : j < k then beta ⟨j, hj_lt⟩ else beta_next
    let v_j : EuclideanSpace ℝ (Fin N) :=
      if hj_lt : j < k then WithLp.toLp 2 (fun r ↦ V_hat r ⟨j, hj_lt⟩) else v_next
    A_hat.IsArnoldiDecomp V_j T_j β_j v_j ∧
      ((j < k ∨ ‖v_next‖ = 1) → ‖v_j‖ = 1) := by
  dsimp only
  set V_j : Matrix (Fin N) (Fin j) ℝ := V_hat.submatrix id (Fin.castLE hj_le)
  set T_j : Matrix (Fin j) (Fin j) ℝ :=
    lanczosTridiag (alpha ∘ Fin.castLE hj_le) (beta ∘ Fin.castLE hj_le)
  set β_j : ℝ := if hj_lt : j < k then beta ⟨j, hj_lt⟩ else beta_next
  set v_j : EuclideanSpace ℝ (Fin N) :=
    if hj_lt : j < k then WithLp.toLp 2 (fun r ↦ V_hat r ⟨j, hj_lt⟩) else v_next
  rcases Matrix.isArnoldiDecomp_iff.mp hArn with ⟨hV_orth, hV_vnext, hv_norm, _, hAV⟩
  have hVj_orth : V_jᴴ * V_j = 1 := by
    ext r c
    simpa [V_j, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hV_orth (Fin.castLE hj_le r)) (Fin.castLE hj_le c)
  have hVj_vj : V_jᴴ.toEuclideanLin v_j = 0 := by
    apply WithLp.ofLp_injective 2
    ext c
    change (V_jᴴ *ᵥ v_j.ofLp) c = 0
    by_cases hj_lt : j < k
    · have hv_eq : v_j = WithLp.toLp 2 (fun r ↦ V_hat r ⟨j, hj_lt⟩) := by simp [v_j, hj_lt]
      rw [hv_eq]
      simp only [V_j, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, id_eq, star_trivial]
      have hne : Fin.castLE hj_le c ≠ ⟨j, hj_lt⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; simp only [Fin.val_castLE] at hv; omega
      simpa [Matrix.mul_apply, Matrix.one_apply, hne] using
        congrFun (congrFun hV_orth (Fin.castLE hj_le c)) ⟨j, hj_lt⟩
    · have hv_eq : v_j = v_next := by simp [v_j, hj_lt]
      rw [hv_eq]
      simp only [V_j, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, id_eq, star_trivial]
      have h0 : (V_hatᴴ *ᵥ v_next.ofLp) (Fin.castLE hj_le c) = 0 :=
        congrFun (congrArg WithLp.ofLp hV_vnext) (Fin.castLE hj_le c)
      simpa [Matrix.mulVec, dotProduct] using h0
  have hvj_norm : ‖v_j‖ = 0 ∨ ‖v_j‖ = 1 := by
    by_cases hj_lt : j < k
    · right
      simpa [v_j, hj_lt] using norm_col_of_conjTranspose_mul_eq_one hV_orth ⟨j, hj_lt⟩
    · simpa [v_j, hj_lt] using hv_norm
  have hAV_j : A_hat * V_j = V_j * T_j + Matrix.of fun r (c : Fin j) ↦
      if (c : ℕ) + 1 = j then β_j * v_j.ofLp r else 0 := by
    ext r c
    have hrc := congrFun (congrFun hAV r) (Fin.castLE hj_le c)
    have hmul_lhs : (A_hat * V_j) r c = (A_hat * V_hat) r (Fin.castLE hj_le c) := by
      simp [V_j, Matrix.mul_apply]
    rw [hmul_lhs, hrc]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.val_castLE]
    by_cases hj_lt : j < k
    · have hc_ne_k : (c : ℕ) + 1 ≠ k := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hc_ne_k h), add_zero]
      let emb : Fin j ↪ Fin k := ⟨Fin.castLE hj_le, fun a b hab ↦ Fin.ext (by
        simpa using congrArg Fin.val hab)⟩
      have hemb : ∀ s : Fin j, emb s = Fin.castLE hj_le s := fun _ ↦ rfl
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map emb)),
        Finset.sum_map Finset.univ emb]
      have hhead : ∑ s : Fin j,
          V_hat r (emb s) * lanczosTridiag alpha beta (emb s) (Fin.castLE hj_le c) =
          ∑ s : Fin j, V_j r s * T_j s c :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [hemb s]
          simp [V_j, T_j, lanczosTridiag_apply, Fin.ext_iff]
      rw [hhead, add_comm]
      congr 1
      by_cases hcj : (c : ℕ) + 1 = j
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcj), Finset.sum_eq_single ⟨j, hj_lt⟩]
        · have h1 : (⟨j, hj_lt⟩ : Fin k) ≠ Fin.castLE hj_le c := fun h ↦ by
            have hv := congrArg Fin.val h; simp only [Fin.val_castLE] at hv; omega
          have h2 : ¬ (Fin.castLE hj_le c).val = j + 1 := by simp only [Fin.val_castLE]; omega
          have h3 : j = (Fin.castLE hj_le c).val + 1 := by simp only [Fin.val_castLE]; omega
          have hβ_eq : β_j = beta ⟨j, hj_lt⟩ := by simp [β_j, hj_lt]
          have hv_eq : v_j = WithLp.toLp 2 (fun r ↦ V_hat r ⟨j, hj_lt⟩) := by simp [v_j, hj_lt]
          rw [hβ_eq, hv_eq, lanczosTridiag_apply,
            ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h h3)]
          exact mul_comm _ _
        · intro s hs hs_ne
          have hs_ge : j ≤ s.val := by
            by_contra hlt; push Not at hlt
            simp only [Finset.mem_sdiff, Finset.mem_map] at hs
            exact hs.2 ⟨⟨s.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          have hs_gt : j < s.val := lt_of_le_of_ne hs_ge fun h ↦ hs_ne (Fin.ext h.symm)
          have h1 : s ≠ Fin.castLE hj_le c := fun h ↦ by
            have hv := congrArg Fin.val h; simp only [Fin.val_castLE] at hv; omega
          have h2 : ¬ (Fin.castLE hj_le c).val = s.val + 1 := by simp only [Fin.val_castLE]; omega
          have h3 : ¬ s.val = (Fin.castLE hj_le c).val + 1 := by simp only [Fin.val_castLE]; omega
          rw [lanczosTridiag_apply,
            ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (h3 h), mul_zero]
        · intro hnot
          refine False.elim (hnot ?_)
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and, not_exists]
          intro a ha
          have hv := congrArg Fin.val ha
          rw [hemb a, Fin.val_castLE] at hv
          exact Nat.ne_of_lt a.isLt hv
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcj h)]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hs_ge : j ≤ s.val := by
          by_contra hlt; push Not at hlt
          simp only [Finset.mem_sdiff, Finset.mem_map] at hs
          exact hs.2 ⟨⟨s.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have h1 : s ≠ Fin.castLE hj_le c := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [Fin.val_castLE] at hv; omega
        have h2 : ¬ (Fin.castLE hj_le c).val = s.val + 1 := by simp only [Fin.val_castLE]; omega
        have h3 : ¬ s.val = (Fin.castLE hj_le c).val + 1 := by simp only [Fin.val_castLE]; omega
        rw [lanczosTridiag_apply,
          ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (h3 h), mul_zero]
    · have hjk : j = k := by omega
      subst hjk
      simp [V_j, T_j, β_j, v_j, Fin.castLE_rfl]
  refine ⟨Matrix.isArnoldiDecomp_iff.mpr
    ⟨hVj_orth, hVj_vj, hvj_norm, isUpperHessenberg_lanczosTridiag _ _, hAV_j⟩, ?_⟩
  intro hunit
  by_cases hj_lt : j < k
  · simpa [v_j, hj_lt] using norm_col_of_conjTranspose_mul_eq_one hV_orth ⟨j, hj_lt⟩
  · rcases hunit with hlt | hv1
    · exact False.elim (hj_lt hlt)
    · simpa [v_j, hj_lt] using hv1

private lemma aeval_toLin'_eq {j : ℕ} (T : Matrix (Fin j) (Fin j) ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (Matrix.toLin' T) p = Matrix.toLin' (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, map_smul]
    congr 1
    induction m with
    | zero => ext v; simp
    | succ m ihm =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Matrix.toLin'_mul, ihm]

/-- In an exact `j`-step Arnoldi/Lanczos decomposition `A_hat.IsArnoldiDecomp V_j T_j β_next v_next`
of an SPD matrix `A_hat`, the projected matrix `T_j` is SPD, the Galerkin iterate `V_j y` solving
`T_j *ᵥ y = c • e_0` equals `A_hat.cgIterate (c • V_j e_0) 0 j`, and the exact CG residual equals
`-(β_next * y_{j-1}) • v_next`. -/
theorem exactCgResidual_of_isArnoldiDecomp {N j : ℕ} [NeZero j]
    {A_hat : Matrix (Fin N) (Fin N) ℝ} (hA_hat : A_hat.PosDef)
    {V_j : Matrix (Fin N) (Fin j) ℝ} {T_j : Matrix (Fin j) (Fin j) ℝ}
    {β_next : ℝ} {v_next : EuclideanSpace ℝ (Fin N)}
    (hArn : A_hat.IsArnoldiDecomp V_j T_j β_next v_next) (c : ℝ) :
    let e0 : Fin j → ℝ := Pi.single ⟨0, NeZero.pos j⟩ 1
    let b_hat : EuclideanSpace ℝ (Fin N) := c • V_j.toEuclideanLin (WithLp.toLp 2 e0)
    T_j.PosDef ∧
      ∃! y : Fin j → ℝ, T_j *ᵥ y = c • e0 ∧
        A_hat.cgIterate b_hat 0 j = V_j.toEuclideanLin (WithLp.toLp 2 y) ∧
        exactCgResidual A_hat b_hat j =
          -(β_next * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) • v_next := by
  dsimp only
  set e0 : Fin j → ℝ := Pi.single ⟨0, NeZero.pos j⟩ 1
  set b_hat : EuclideanSpace ℝ (Fin N) := c • V_j.toEuclideanLin (WithLp.toLp 2 e0)
  have hArn_parts := Matrix.isArnoldiDecomp_iff.mp hArn
  have hTj_eq : V_jᴴ * A_hat * V_j = T_j := hArn.conjTranspose_mul_mul
  have hTj_herm : T_j.IsHermitian := by
    rw [← hTj_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA_hat.isHermitian.eq, Matrix.mul_assoc]
  have hTj_pos : T_j.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hTj_herm, fun x hx ↦ ?_⟩
    have hVx_ne : V_j *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc x = (1 : Matrix (Fin j) (Fin j) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (V_jᴴ * V_j) *ᵥ x := by rw [hArn_parts.1]
        _ = V_jᴴ *ᵥ (V_j *ᵥ x) := (Matrix.mulVec_mulVec x V_jᴴ V_j).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA_hat).2 hVx_ne
    have hquad : star x ⬝ᵥ T_j *ᵥ x = star (V_j *ᵥ x) ⬝ᵥ A_hat *ᵥ (V_j *ᵥ x) := by
      rw [← hTj_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star, Matrix.mulVec_mulVec]
    rwa [hquad]
  have hdet : IsUnit T_j.det := (Matrix.isUnit_iff_isUnit_det T_j).mp hTj_pos.isUnit
  let y : Fin j → ℝ := T_j⁻¹ *ᵥ (c • e0)
  have hy_sol : T_j *ᵥ y = c • e0 := by
    simp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T_j hdet, Matrix.one_mulVec]
  let fT : Module.End ℝ (Fin j → ℝ) := Matrix.toLin' T_j
  have hfT_unit : IsUnit fT := by
    refine ⟨⟨fT, Matrix.toLin' T_j⁻¹, ?_, ?_⟩, rfl⟩
    · apply LinearMap.ext; intro v
      change T_j *ᵥ (T_j⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T_j hdet, Matrix.one_mulVec]
    · apply LinearMap.ext; intro v
      change T_j⁻¹ *ᵥ (T_j *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T_j hdet, Matrix.one_mulVec]
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    Module.End.exists_apply_eq_self_mem_krylovSubspace_finrank hfT_unit (c • e0)
  have hu_y : u = y := by
    have hTu : T_j *ᵥ u = c • e0 := hu_eq
    calc u = (T_j⁻¹ * T_j) *ᵥ u := by rw [Matrix.nonsing_inv_mul T_j hdet, Matrix.one_mulVec]
      _ = T_j⁻¹ *ᵥ (T_j *ᵥ u) := (Matrix.mulVec_mulVec u T_j⁻¹ T_j).symm
      _ = y := by rw [hTu]
  have hy_krylov : y ∈ fT.krylovSubspace (c • e0) j :=
    Module.End.krylovSubspace_mono fT (c • e0)
      ((Submodule.finrank_le _).trans (by simp)) (hu_y ▸ hu_mem)
  obtain ⟨p, hp_deg, hp_eval⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hy_krylov
  have hp_T : (Polynomial.aeval T_j p) *ᵥ (c • e0) = y := by
    have hhom := aeval_toLin'_eq T_j p
    rw [← hp_eval, hhom]; rfl
  have hVy_eq : V_j.toEuclideanLin (WithLp.toLp 2 y) =
      (Polynomial.aeval A_hat.toEuclideanLin p) b_hat := by
    rw [Matrix.aeval_toEuclideanLin_eq]
    apply WithLp.ofLp_injective 2
    change V_j *ᵥ y = (Polynomial.aeval A_hat p) *ᵥ (c • (V_j *ᵥ e0))
    rw [← hp_T, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← hArn.aeval_mulVec_single_zero hp_deg, Matrix.mulVec_smul]
  have hx_mem : V_j.toEuclideanLin (WithLp.toLp 2 y) - 0 ∈
      Module.End.krylovSubspace A_hat.toEuclideanLin (b_hat - A_hat.toEuclideanLin 0) j := by
    simp only [sub_zero, map_zero]
    exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨p, hp_deg, hVy_eq.symm⟩
  have hres_y : b_hat - A_hat.toEuclideanLin (V_j.toEuclideanLin (WithLp.toLp 2 y)) =
      -(β_next * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) • v_next := by
    rw [← mul_toEuclideanLin_apply, hArn_parts.2.2.2.2, add_toEuclideanLin_apply,
      mul_toEuclideanLin_apply]
    have hTy : T_j.toEuclideanLin (WithLp.toLp 2 y) = c • WithLp.toLp 2 e0 :=
      WithLp.ofLp_injective 2 hy_sol
    have htail : (Matrix.of fun r (col : Fin j) ↦
        if (col : ℕ) + 1 = j then β_next * v_next.ofLp r else 0).toEuclideanLin
          (WithLp.toLp 2 y) =
        (β_next * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) • v_next := by
      apply WithLp.ofLp_injective 2
      ext r
      change (∑ col : Fin j,
        (if (col : ℕ) + 1 = j then β_next * v_next.ofLp r else 0) * y col) =
          β_next * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ * v_next.ofLp r
      rw [Finset.sum_eq_single ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩]
      · have hj1 : (⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ : Fin j).val + 1 = j :=
          Nat.sub_add_cancel (NeZero.pos j)
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hj1)]; ring
      · intro col _ hne
        have hcol_ne : (col : ℕ) + 1 ≠ j := fun h ↦ hne (Fin.ext (by
          change col.val = j - 1; omega))
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcol_ne h), zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hTy, map_smul, htail]
    change c • V_j.toEuclideanLin (WithLp.toLp 2 e0) -
      (c • V_j.toEuclideanLin (WithLp.toLp 2 e0) +
        (β_next * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) • v_next) = _
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
  have horth_res : ∀ w ∈ Module.End.krylovSubspace A_hat.toEuclideanLin
      (b_hat - A_hat.toEuclideanLin 0) j,
      ⟪b_hat - A_hat.toEuclideanLin (V_j.toEuclideanLin (WithLp.toLp 2 y)), w⟫_ℝ = 0 := by
    intro w hw
    simp only [map_zero, sub_zero] at hw
    obtain ⟨q, hq_deg, rfl⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hw
    have hqw : (Polynomial.aeval A_hat.toEuclideanLin q) b_hat =
        V_j.toEuclideanLin (WithLp.toLp 2 (c • ((Polynomial.aeval T_j q) *ᵥ e0))) := by
      rw [Matrix.aeval_toEuclideanLin_eq]
      apply WithLp.ofLp_injective 2
      change (Polynomial.aeval A_hat q) *ᵥ (c • (V_j *ᵥ e0)) =
        V_j *ᵥ (c • ((Polynomial.aeval T_j q) *ᵥ e0))
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hArn.aeval_mulVec_single_zero hq_deg]
    rw [hres_y, hqw, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, map_smul, hArn_parts.2.1, smul_zero,
      inner_zero_left]
  have hcg_eq : V_j.toEuclideanLin (WithLp.toLp 2 y) = A_hat.cgIterate b_hat 0 j :=
    ((A_hat.existsUnique_cgIterate_orthog hA_hat b_hat 0 j).2
      (V_j.toEuclideanLin (WithLp.toLp 2 y)) hx_mem).2.mp horth_res
  refine ⟨hTj_pos, y, ⟨hy_sol, hcg_eq.symm, ?_⟩, fun y' hy' ↦ ?_⟩
  · rw [exactCgResidual_def, ← hcg_eq, hres_y]
  · calc y' = (T_j⁻¹ * T_j) *ᵥ y' := by rw [Matrix.nonsing_inv_mul T_j hdet, Matrix.one_mulVec]
      _ = T_j⁻¹ *ᵥ (T_j *ᵥ y') := (Matrix.mulVec_mulVec y' T_j⁻¹ T_j).symm
      _ = y := by rw [hy'.1]

private noncomputable def cgUnitLowerBidiag {j : ℕ} (b_cg : Fin j → ℝ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun r c ↦
    if r = c then 1
    else if r.val = c.val + 1 then Real.sqrt (b_cg c)
    else 0

private lemma cgRecoveredTridiag_eq_bidiag_mul {j : ℕ} {a_cg b_cg : Fin j → ℝ}
    (hb : ∀ i, 0 ≤ b_cg i) :
    cgRecoveredTridiag a_cg b_cg =
      cgUnitLowerBidiag b_cg * Matrix.diagonal (fun i ↦ (a_cg i)⁻¹) *
        (cgUnitLowerBidiag b_cg)ᵀ := by
  ext r c
  rw [Matrix.mul_apply]
  have hinner : ∀ s : Fin j,
      (cgUnitLowerBidiag b_cg * Matrix.diagonal (fun i ↦ (a_cg i)⁻¹)) r s *
        (cgUnitLowerBidiag b_cg)ᵀ s c =
      cgUnitLowerBidiag b_cg r s * (a_cg s)⁻¹ * cgUnitLowerBidiag b_cg c s := fun s ↦ by
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp_rw [hinner]
  rw [cgRecoveredTridiag_def, lanczosTridiag_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), cgRecoveredAlpha_apply]
    by_cases hr0 : r.val = 0
    · rw [dite_eq_left_iff.mpr fun h ↦ False.elim (h hr0), Finset.sum_eq_single r]
      · simp [cgUnitLowerBidiag, div_eq_inv_mul]
      · intro s _ hs
        have h1 : r ≠ s := Ne.symm hs
        have h2 : ¬ r.val = s.val + 1 := by omega
        simp [cgUnitLowerBidiag, h1, h2]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ r))
    · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hr0 h)]
      let prev : Fin j := ⟨r.val - 1, by omega⟩
      have hne_prev : prev ≠ r := fun h ↦ by
        have hv := congrArg Fin.val h; simp only [prev] at hv; omega
      have hsum_pair : ∑ s : Fin j,
          cgUnitLowerBidiag b_cg r s * (a_cg s)⁻¹ * cgUnitLowerBidiag b_cg r s =
          cgUnitLowerBidiag b_cg r prev * (a_cg prev)⁻¹ * cgUnitLowerBidiag b_cg r prev +
            cgUnitLowerBidiag b_cg r r * (a_cg r)⁻¹ * cgUnitLowerBidiag b_cg r r := by
        let g : Fin j → ℝ := fun s ↦
          cgUnitLowerBidiag b_cg r s * (a_cg s)⁻¹ * cgUnitLowerBidiag b_cg r s
        change ∑ s : Fin j, g s = g prev + g r
        rw [← Finset.sum_pair hne_prev]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs_not ↦ ?_
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hs_not
        have h1 : r ≠ s := Ne.symm hs_not.2
        have h2 : ¬ r.val = s.val + 1 := fun h ↦ hs_not.1 (Fin.ext (by simp [prev]; omega))
        simp [g, cgUnitLowerBidiag, h1, h2]
      rw [hsum_pair]
      have hr_prev : r.val = prev.val + 1 := by simp [prev]; omega
      have hL_prev : cgUnitLowerBidiag b_cg r prev = Real.sqrt (b_cg prev) := by
        simp [cgUnitLowerBidiag, Ne.symm hne_prev, hr_prev]
      have hL_rr : cgUnitLowerBidiag b_cg r r = 1 := by simp [cgUnitLowerBidiag]
      rw [hL_prev, hL_rr]
      have hsq : Real.sqrt (b_cg prev) * (a_cg prev)⁻¹ * Real.sqrt (b_cg prev) =
          b_cg prev / a_cg prev := by
        calc Real.sqrt (b_cg prev) * (a_cg prev)⁻¹ * Real.sqrt (b_cg prev)
            = (Real.sqrt (b_cg prev)) ^ 2 * (a_cg prev)⁻¹ := by ring
          _ = b_cg prev / a_cg prev := by rw [Real.sq_sqrt (hb prev), div_eq_mul_inv]
      rw [hsq]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hrc h)]
    by_cases h1 : c.val = r.val + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h1), Finset.sum_eq_single r]
      · have hcr : c ≠ r := Ne.symm hrc
        have hL_rr : cgUnitLowerBidiag b_cg r r = 1 := by simp [cgUnitLowerBidiag]
        have hL_cr : cgUnitLowerBidiag b_cg c r = Real.sqrt (b_cg r) := by
          simp [cgUnitLowerBidiag, hcr, h1]
        rw [hL_rr, hL_cr, cgRecoveredSubdiag_apply,
          dite_eq_right_iff.mpr fun h ↦ False.elim ((by omega : c.val ≠ 0) h)]
        have hc_sub : (⟨c.val - 1, by omega⟩ : Fin j) = r := Fin.ext (by dsimp only; omega)
        rw [hc_sub]; ring
      · intro s _ hs
        by_cases hcs : c = s
        · subst hcs
          have hnr : ¬ r.val = c.val + 1 := by omega
          simp [cgUnitLowerBidiag, hrc, hnr]
        · have hnr : ¬ r.val = s.val + 1 ∨ ¬ c.val = s.val + 1 := by omega
          rcases hnr with hr_s | hc_s
          · simp [cgUnitLowerBidiag, Ne.symm hs, hr_s]
          · simp [cgUnitLowerBidiag, hcs, hc_s]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ r))
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)]
      by_cases h2 : r.val = c.val + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2), Finset.sum_eq_single c]
        · have hL_cc : cgUnitLowerBidiag b_cg c c = 1 := by simp [cgUnitLowerBidiag]
          have hL_rc : cgUnitLowerBidiag b_cg r c = Real.sqrt (b_cg c) := by
            simp [cgUnitLowerBidiag, hrc, h2]
          rw [hL_cc, hL_rc, cgRecoveredSubdiag_apply,
            dite_eq_right_iff.mpr fun h ↦ False.elim ((by omega : r.val ≠ 0) h)]
          have hr_sub : (⟨r.val - 1, by omega⟩ : Fin j) = c := Fin.ext (by dsimp only; omega)
          rw [hr_sub]; ring
        · intro s _ hs
          by_cases hrs : r = s
          · subst hrs
            have hnc : ¬ c.val = r.val + 1 := by omega
            simp [cgUnitLowerBidiag, Ne.symm hrc, hnc]
          · have hnr : ¬ r.val = s.val + 1 ∨ ¬ c.val = s.val + 1 := by omega
            rcases hnr with hr_s | hc_s
            · simp [cgUnitLowerBidiag, hrs, hr_s]
            · simp [cgUnitLowerBidiag, Ne.symm hs, hc_s]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ c))
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)]
        symm
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hzero : (r ≠ s ∧ ¬ r.val = s.val + 1) ∨ (c ≠ s ∧ ¬ c.val = s.val + 1) := by
          by_cases hrs : r = s
          · subst hrs; exact Or.inr ⟨Ne.symm hrc, h1⟩
          · by_cases hr_s : r.val = s.val + 1
            · exact Or.inr ⟨fun hcs ↦ h2 (by rw [hcs]; exact hr_s), by omega⟩
            · exact Or.inl ⟨hrs, hr_s⟩
        rcases hzero with ⟨hA1, hA2⟩ | ⟨hB1, hB2⟩
        · simp [cgUnitLowerBidiag, hA1, hA2]
        · simp [cgUnitLowerBidiag, hB1, hB2]

private lemma cgRecoveredTridiag_last_coord_abs {j : ℕ} [NeZero j] {a_cg b_cg : Fin j → ℝ}
    (ha : ∀ i, 0 < a_cg i) (hb : ∀ i, 0 ≤ b_cg i) {y : Fin j → ℝ} {c : ℝ}
    (hy : cgRecoveredTridiag a_cg b_cg *ᵥ y = c • Pi.single ⟨0, NeZero.pos j⟩ 1) :
    let last : Fin j := ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩
    cgRecoveredNextBeta a_cg b_cg * |y last| = |c| * Real.sqrt (∏ i : Fin j, b_cg i) := by
  dsimp only
  set last : Fin j := ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩
  let L := cgUnitLowerBidiag b_cg
  let D := Matrix.diagonal (fun i ↦ (a_cg i)⁻¹)
  let w : Fin j → ℝ := Lᵀ *ᵥ y
  let z : Fin j → ℝ := D *ᵥ w
  have hLz : L *ᵥ z = c • Pi.single ⟨0, NeZero.pos j⟩ 1 := by
    simp only [z, w]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← cgRecoveredTridiag_eq_bidiag_mul hb, hy]
  have hz_val : ∀ (m : ℕ) (hm : m < j),
      |z ⟨m, hm⟩| = |c| * ∏ i ∈ Finset.univ.filter (fun s : Fin j ↦ s.val < m),
        Real.sqrt (b_cg i) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := congrFun hLz ⟨0, hm⟩
      have hL0 : (L *ᵥ z) ⟨0, hm⟩ = z ⟨0, hm⟩ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hm⟩]
        · simp [L, cgUnitLowerBidiag]
        · intro s _ hs
          have h1 : (⟨0, hm⟩ : Fin j) ≠ s := Ne.symm hs
          have h2 : ¬ (0 : ℕ) = s.val + 1 := by omega
          rw [show L ⟨0, hm⟩ s = 0 by
            simp only [L, cgUnitLowerBidiag, Matrix.of_apply,
              ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
              ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)]]
          exact zero_mul _
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      have hrhs0 : (c • Pi.single (⟨0, NeZero.pos j⟩ : Fin j) (1 : ℝ)) ⟨0, hm⟩ = c := by simp
      rw [hL0, hrhs0] at h0
      have hemp : Finset.univ.filter (fun s : Fin j ↦ s.val < 0) = ∅ := by ext s; simp
      rw [h0, hemp, Finset.prod_empty, mul_one]
    | succ m ihm =>
      intro hm1
      have hm : m < j := Nat.lt_of_succ_lt hm1
      have hrow := congrFun hLz ⟨m + 1, hm1⟩
      have hrhs : (c • Pi.single (⟨0, NeZero.pos j⟩ : Fin j) (1 : ℝ)) ⟨m + 1, hm1⟩ = 0 := by
        have hne : (⟨m + 1, hm1⟩ : Fin j) ≠ ⟨0, NeZero.pos j⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv
        rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
      have hne_pair : (⟨m, hm⟩ : Fin j) ≠ ⟨m + 1, hm1⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv
      have hL_row : (L *ᵥ z) ⟨m + 1, hm1⟩ =
          Real.sqrt (b_cg ⟨m, hm⟩) * z ⟨m, hm⟩ + z ⟨m + 1, hm1⟩ := by
        rw [Matrix.mulVec, dotProduct]
        have hpair : ∑ s : Fin j, L ⟨m + 1, hm1⟩ s * z s =
            L ⟨m + 1, hm1⟩ ⟨m, hm⟩ * z ⟨m, hm⟩ + L ⟨m + 1, hm1⟩ ⟨m + 1, hm1⟩ * z ⟨m + 1, hm1⟩ := by
          let g : Fin j → ℝ := fun s ↦ L ⟨m + 1, hm1⟩ s * z s
          change ∑ s : Fin j, g s = g ⟨m, hm⟩ + g ⟨m + 1, hm1⟩
          rw [← Finset.sum_pair hne_pair]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs_not ↦ ?_
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hs_not
          have h1 : (⟨m + 1, hm1⟩ : Fin j) ≠ s := Ne.symm hs_not.2
          have h2 : ¬ m + 1 = s.val + 1 := fun h ↦ hs_not.1 (Fin.ext (Nat.succ.inj h.symm))
          change L ⟨m + 1, hm1⟩ s * z s = 0
          rw [show L ⟨m + 1, hm1⟩ s = 0 by
            simp only [L, cgUnitLowerBidiag, Matrix.of_apply,
              ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
              ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)]]
          exact zero_mul _
        rw [hpair]
        have h1 : L ⟨m + 1, hm1⟩ ⟨m, hm⟩ = Real.sqrt (b_cg ⟨m, hm⟩) := by
          simp [L, cgUnitLowerBidiag, Ne.symm hne_pair]
        have h2 : L ⟨m + 1, hm1⟩ ⟨m + 1, hm1⟩ = 1 := by simp [L, cgUnitLowerBidiag]
        rw [h1, h2]; ring
      rw [hL_row, hrhs] at hrow
      have hstep : z ⟨m + 1, hm1⟩ = -(Real.sqrt (b_cg ⟨m, hm⟩) * z ⟨m, hm⟩) := by linarith
      have hfilt : Finset.univ.filter (fun s : Fin j ↦ s.val < m + 1) =
          insert (⟨m, hm⟩ : Fin j) (Finset.univ.filter (fun s : Fin j ↦ s.val < m)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt hlt
      have hnot_in : (⟨m, hm⟩ : Fin j) ∉ Finset.univ.filter (fun s : Fin j ↦ s.val < m) := by simp
      rw [hstep, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ihm hm, hfilt,
        Finset.prod_insert hnot_in]
      ring
  have hw_last : w last = y last := by
    change (Lᵀ *ᵥ y) last = y last
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single last]
    · simp [L, cgUnitLowerBidiag]
    · intro s _ hs
      have h2 : ¬ s.val = last.val + 1 := by simp [last]; omega
      simp [L, cgUnitLowerBidiag, hs, h2]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hz_last : z last = (a_cg last)⁻¹ * y last := by
    change (D *ᵥ w) last = (a_cg last)⁻¹ * y last
    rw [Matrix.mulVec_diagonal, hw_last]
  have hy_abs : |y last| = a_cg last * |z last| := by
    have ha_pos := ha last
    have hmul : y last = a_cg last * z last := by
      rw [hz_last, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
    rw [hmul, abs_mul, abs_of_pos ha_pos]
  rw [cgRecoveredNextBeta_def, hy_abs, hz_val (j - 1) (Nat.sub_lt (NeZero.pos j) Nat.one_pos)]
  have hprod_sqrt :
      (∏ i ∈ Finset.univ.filter (fun s : Fin j ↦ s.val < j - 1), Real.sqrt (b_cg i)) *
        Real.sqrt (b_cg last) = Real.sqrt (∏ i : Fin j, b_cg i) := by
    have huniv : (Finset.univ : Finset (Fin j)) =
        insert last (Finset.univ.filter (fun s : Fin j ↦ s.val < j - 1)) := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases hs : s = last
      · exact Or.inl hs
      · right; have hne : s.val ≠ j - 1 := fun h ↦ hs (Fin.ext h); omega
    have hnot_in : last ∉ Finset.univ.filter (fun s : Fin j ↦ s.val < j - 1) := by simp [last]
    rw [prod_sqrt_eq_sqrt_prod _ _ (fun i _ ↦ hb i),
      ← Real.sqrt_mul (Finset.prod_nonneg fun i _ ↦ hb i), mul_comm _ (b_cg last),
      ← Finset.prod_insert hnot_in, ← huniv]
  calc Real.sqrt (b_cg last) / a_cg last *
        (a_cg last * (|c| * ∏ i ∈ Finset.univ.filter (fun s : Fin j ↦ s.val < j - 1),
          Real.sqrt (b_cg i)))
      = |c| * ((∏ i ∈ Finset.univ.filter (fun s : Fin j ↦ s.val < j - 1), Real.sqrt (b_cg i)) *
          Real.sqrt (b_cg last)) := by field_simp [(ha last).ne']
    _ = |c| * Real.sqrt (∏ i : Fin j, b_cg i) := by rw [hprod_sqrt]

/-- Exact CG–Lanczos residual-norm correspondence: when an SPD enlarged model `A_hat` reproduces
`cgRecoveredTridiag a_cg b_cg` and `cgRecoveredNextBeta a_cg b_cg` through `k` steps with unit
next vector `v_next`, the squared residual ratio at step `j ≤ k` equals `∏_{i < j} b_cg i`. -/
theorem exactCgResidual_sq_div_eq_prod_cgBeta {N k : ℕ} [NeZero k]
    {A_hat : Matrix (Fin N) (Fin N) ℝ} (hA_hat : A_hat.PosDef)
    {a_cg b_cg : Fin k → ℝ} (ha : ∀ i, 0 < a_cg i) (hb : ∀ i, 0 ≤ b_cg i)
    {V_hat : Matrix (Fin N) (Fin k) ℝ} {v_next : EuclideanSpace ℝ (Fin N)}
    (hArn : A_hat.IsArnoldiDecomp V_hat (cgRecoveredTridiag a_cg b_cg)
      (cgRecoveredNextBeta a_cg b_cg) v_next)
    (hv_next : ‖v_next‖ = 1) {c : ℝ} (hc : c ≠ 0) {j : ℕ} (hj_le : j ≤ k) :
    let v1 : EuclideanSpace ℝ (Fin N) :=
      V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ 1))
    let b_hat : EuclideanSpace ℝ (Fin N) := c • v1
    ‖exactCgResidual A_hat b_hat j‖ ^ 2 / ‖exactCgResidual A_hat b_hat 0‖ ^ 2 =
      ∏ i : Fin j, b_cg (Fin.castLE hj_le i) := by
  dsimp only
  set v1 : EuclideanSpace ℝ (Fin N) :=
    V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ 1))
  set b_hat : EuclideanSpace ℝ (Fin N) := c • v1
  have hv1_norm : ‖v1‖ = 1 := by
    change ‖V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ 1))‖ = 1
    rw [toEuclideanLin_single_zero_eq_col]
    exact norm_col_of_conjTranspose_mul_eq_one (Matrix.isArnoldiDecomp_iff.mp hArn).1 _
  have hr0_sq : ‖exactCgResidual A_hat b_hat 0‖ ^ 2 = c ^ 2 := by
    rw [exactCgResidual_zero, norm_smul, Real.norm_eq_abs, hv1_norm, mul_one, sq_abs]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [hr0_sq, div_self (pow_ne_zero 2 hc), Finset.univ_eq_empty, Finset.prod_empty]
  · have : NeZero j := ⟨hj_pos.ne'⟩
    rw [cgRecoveredTridiag_def] at hArn
    obtain ⟨hArn_j, hvj_norm_fn⟩ := isArnoldiDecomp_prefix_lanczosTridiag hArn hj_le
    have hvj_norm : ‖if hj_lt : j < k then WithLp.toLp 2 (fun r ↦ V_hat r ⟨j, hj_lt⟩)
        else v_next‖ = 1 := hvj_norm_fn (Or.inr hv_next)
    let a_j : Fin j → ℝ := a_cg ∘ Fin.castLE hj_le
    let b_j : Fin j → ℝ := b_cg ∘ Fin.castLE hj_le
    have halpha_eq : cgRecoveredAlpha a_cg b_cg ∘ Fin.castLE hj_le = cgRecoveredAlpha a_j b_j := by
      ext i
      simp only [Function.comp_apply, cgRecoveredAlpha_apply, Fin.val_castLE, a_j, b_j]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp only [dite_eq_right_iff.mpr fun h ↦ False.elim (hi0 h)]; rfl
    have hsub_eq : cgRecoveredSubdiag a_cg b_cg ∘ Fin.castLE hj_le =
        cgRecoveredSubdiag a_j b_j := by
      ext i
      simp only [Function.comp_apply, cgRecoveredSubdiag_apply, Fin.val_castLE, a_j, b_j]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp only [dite_eq_right_iff.mpr fun h ↦ False.elim (hi0 h)]; rfl
    have hbeta_j_eq : (if hj_lt : j < k then cgRecoveredSubdiag a_cg b_cg ⟨j, hj_lt⟩
        else cgRecoveredNextBeta a_cg b_cg) = cgRecoveredNextBeta a_j b_j := by
      by_cases hj_lt : j < k
      · simp only [hj_lt, ↓reduceDIte, cgRecoveredSubdiag_apply, cgRecoveredNextBeta_def,
          a_j, b_j, Function.comp_apply]
        simp only [hj_pos.ne', ↓reduceDIte]
        rfl
      · have hjk : j = k := by omega
        subst hjk
        simp [cgRecoveredNextBeta_def, a_j, b_j]
    rw [halpha_eq, hsub_eq, ← cgRecoveredTridiag_def, hbeta_j_eq] at hArn_j
    have hb_hat_eq : b_hat = c • (V_hat.submatrix id (Fin.castLE hj_le)).toEuclideanLin
        (WithLp.toLp 2 (Pi.single ⟨0, hj_pos⟩ 1)) := by
      change c • V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ 1)) = _
      rw [toEuclideanLin_single_zero_eq_col, toEuclideanLin_single_zero_eq_col]; rfl
    obtain ⟨_, y, ⟨hy_sol, _, hres_eq⟩, _⟩ := exactCgResidual_of_isArnoldiDecomp hA_hat hArn_j c
    rw [← hb_hat_eq] at hres_eq
    have hnorm_rj : ‖exactCgResidual A_hat b_hat j‖ = |c| * Real.sqrt (∏ i : Fin j, b_j i) := by
      rw [hres_eq, norm_smul, norm_neg, Real.norm_eq_abs, hvj_norm, mul_one, abs_mul]
      have hbeta_nn : 0 ≤ cgRecoveredNextBeta a_j b_j := by
        rw [cgRecoveredNextBeta_def]; exact div_nonneg (Real.sqrt_nonneg _) (ha _).le
      rw [abs_of_nonneg hbeta_nn]
      exact cgRecoveredTridiag_last_coord_abs (fun i ↦ ha _) (fun i ↦ hb _) hy_sol
    have hbj_nn : 0 ≤ ∏ i : Fin j, b_j i := Finset.prod_nonneg fun i _ ↦ hb _
    rw [hnorm_rj, hr0_sq, mul_pow, sq_abs, Real.sq_sqrt hbj_nn,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
    rfl

/-- Stored CG residual transfer bound: if each stored squared norm `d i` has relative error at most
`γ < 1`, each stored ratio `b_cg i` has relative division error at most `u < 1`, and `A_hat` is an
exact `k`-step enlarged Lanczos model for the recovered Jacobi coefficients, then for every
`0 ≤ j ≤ k`:
`‖r j‖ / ‖r 0‖ ≤ √((1 + γ) / (1 - γ)) * (1 - u) ^ (-j / 2) * (‖r̂_j‖ / ‖r̂_0‖)`. -/
theorem stored_cg_residual_ratio_le_enlarged_model {n N k : ℕ} [NeZero k]
    {A_hat : Matrix (Fin N) (Fin N) ℝ} (hA_hat : A_hat.PosDef)
    {r : Fin (k + 1) → EuclideanSpace ℝ (Fin n)} (hr_ne : ∀ i, r i ≠ 0)
    {d : Fin (k + 1) → ℝ} {γ u : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (_hu0 : 0 ≤ u) (hu1 : u < 1)
    (hd_err : ∀ i : Fin (k + 1), |d i - ‖r i‖ ^ 2| ≤ γ * ‖r i‖ ^ 2)
    {a_cg b_cg : Fin k → ℝ} (ha : ∀ i, 0 < a_cg i)
    (hb_err : ∀ i : Fin k, |b_cg i - d i.succ / d i.castSucc| ≤ u * (d i.succ / d i.castSucc))
    {V_hat : Matrix (Fin N) (Fin k) ℝ} {v_next : EuclideanSpace ℝ (Fin N)}
    (hArn : A_hat.IsArnoldiDecomp V_hat (cgRecoveredTridiag a_cg b_cg)
      (cgRecoveredNextBeta a_cg b_cg) v_next)
    (hv_next : ‖v_next‖ = 1) {c : ℝ} (hc : c ≠ 0) (j : Fin (k + 1)) :
    let b_hat : EuclideanSpace ℝ (Fin N) :=
      c • V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ 1))
    ‖r j‖ / ‖r 0‖ ≤
      Real.sqrt ((1 + γ) / (1 - γ)) * (1 - u) ^ (-(j.val : ℝ) / 2) *
        (‖exactCgResidual A_hat b_hat j.val‖ / ‖exactCgResidual A_hat b_hat 0‖) := by
  dsimp only
  set b_hat : EuclideanSpace ℝ (Fin N) :=
    c • V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ 1))
  have hd_bounds : ∀ i : Fin (k + 1),
      (1 - γ) * ‖r i‖ ^ 2 ≤ d i ∧ d i ≤ (1 + γ) * ‖r i‖ ^ 2 ∧ 0 < d i := fun i ↦ by
    have hri_pos : 0 < ‖r i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hr_ne i))
    have habs := abs_le.mp (hd_err i)
    exact ⟨by linarith, by linarith, by linarith [mul_pos (show 0 < 1 - γ by linarith) hri_pos]⟩
  have hb_lo : ∀ i : Fin k, (1 - u) * (d i.succ / d i.castSucc) ≤ b_cg i := fun i ↦ by
    linarith [(abs_le.mp (hb_err i)).1]
  have hb_nn : ∀ i : Fin k, 0 ≤ b_cg i := fun i ↦
    le_trans (mul_nonneg (by linarith)
      (div_nonneg (hd_bounds i.succ).2.2.le (hd_bounds i.castSucc).2.2.le)) (hb_lo i)
  have hj_le : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  have hprod_eq := exactCgResidual_sq_div_eq_prod_cgBeta hA_hat ha hb_nn hArn hv_next hc hj_le
  have htele : ∀ (m : ℕ) (hm : m ≤ k),
      (1 - u) ^ m * (d ⟨m, Nat.lt_succ_of_le hm⟩ / d 0) ≤
        ∏ i : Fin m, b_cg (Fin.castLE hm i) := by
    intro m
    induction m with
    | zero => intro _; simp [div_self (hd_bounds 0).2.2.ne']
    | succ m ihm =>
      intro hm1
      have hm : m ≤ k := Nat.le_of_succ_le hm1
      rw [Fin.prod_univ_castSucc]
      have hcast_eq : (∏ i : Fin m, b_cg (Fin.castLE hm1 i.castSucc)) =
          ∏ i : Fin m, b_cg (Fin.castLE hm i) := rfl
      rw [hcast_eq]
      have hd_prev_pos : 0 < d ⟨m, Nat.lt_succ_of_le hm⟩ := (hd_bounds _).2.2
      have hd_curr_pos : 0 < d ⟨m + 1, Nat.lt_succ_of_le hm1⟩ := (hd_bounds _).2.2
      calc (1 - u) ^ (m + 1) * (d ⟨m + 1, Nat.lt_succ_of_le hm1⟩ / d 0)
          = ((1 - u) ^ m * (d ⟨m, Nat.lt_succ_of_le hm⟩ / d 0)) *
              ((1 - u) * (d ⟨m + 1, Nat.lt_succ_of_le hm1⟩ / d ⟨m, Nat.lt_succ_of_le hm⟩)) := by
            rw [pow_succ]; field_simp [hd_prev_pos.ne', (hd_bounds 0).2.2.ne']
        _ ≤ (∏ i : Fin m, b_cg (Fin.castLE hm i)) * b_cg ⟨m, hm1⟩ :=
            mul_le_mul (ihm hm) (hb_lo ⟨m, hm1⟩)
              (mul_nonneg (by linarith) (div_nonneg hd_curr_pos.le hd_prev_pos.le))
              (Finset.prod_nonneg fun i _ ↦ hb_nn _)
  have hratio_d : (1 - γ) / (1 + γ) * (‖r j‖ ^ 2 / ‖r 0‖ ^ 2) ≤ d j / d 0 := by
    have hd0_pos : 0 < d 0 := (hd_bounds 0).2.2
    have hr0_pos : 0 < ‖r 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hr_ne 0))
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) hr0_pos) hd0_pos]
    calc (1 - γ) * ‖r j‖ ^ 2 * d 0
        ≤ d j * d 0 := mul_le_mul_of_nonneg_right (hd_bounds j).1 hd0_pos.le
      _ ≤ d j * ((1 + γ) * ‖r 0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hd_bounds 0).2.1 (hd_bounds j).2.2.le
  have h1u_pos : 0 < 1 - u := by linarith
  have h1γ_pos : 0 < 1 - γ := by linarith
  have h1γ_add_pos : 0 < 1 + γ := by linarith
  have hcomb : (1 - u) ^ j.val * ((1 - γ) / (1 + γ) * (‖r j‖ ^ 2 / ‖r 0‖ ^ 2)) ≤
      ‖exactCgResidual A_hat b_hat j.val‖ ^ 2 / ‖exactCgResidual A_hat b_hat 0‖ ^ 2 := by
    rw [hprod_eq]
    exact (mul_le_mul_of_nonneg_left hratio_d (pow_nonneg h1u_pos.le _)).trans (htele j.val hj_le)
  have hrpow_sq : ((1 - u) ^ (-(j.val : ℝ) / 2)) ^ 2 = ((1 - u) ^ j.val)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1u_pos.le]
    have hexp : -(j.val : ℝ) / 2 * (2 : ℕ) = -(j.val : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg h1u_pos.le, Real.rpow_natCast]
  have hsq_goal : (‖r j‖ / ‖r 0‖) ^ 2 ≤
      (Real.sqrt ((1 + γ) / (1 - γ)) * (1 - u) ^ (-(j.val : ℝ) / 2) *
        (‖exactCgResidual A_hat b_hat j.val‖ / ‖exactCgResidual A_hat b_hat 0‖)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg h1γ_add_pos.le h1γ_pos.le),
      hrpow_sq, div_pow]
    have hpow_pos : 0 < (1 - u) ^ j.val := pow_pos h1u_pos _
    have hfac_pos : 0 < (1 - u) ^ j.val * ((1 - γ) / (1 + γ)) :=
      mul_pos hpow_pos (div_pos h1γ_pos h1γ_add_pos)
    have hinv_eq : (1 + γ) / (1 - γ) * ((1 - u) ^ j.val)⁻¹ =
        ((1 - u) ^ j.val * ((1 - γ) / (1 + γ)))⁻¹ := by
      field_simp [hpow_pos.ne', h1γ_pos.ne', h1γ_add_pos.ne']
    rw [hinv_eq, inv_mul_eq_div, le_div_iff₀' hfac_pos]
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt ((1 + γ) / (1 - γ)) * (1 - u) ^ (-(j.val : ℝ) / 2) *
      (‖exactCgResidual A_hat b_hat j.val‖ / ‖exactCgResidual A_hat b_hat 0‖) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1u_pos.le _))
      (div_nonneg (norm_nonneg _) (norm_nonneg _))
  exact (sq_le_sq₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hrhs_nn).mp hsq_goal

/-- Physical true-residual identity for direct Lanczos–Galerkin: if
`A * V = V * T + β_{j+1} v_{j+1} e_{j-1}ᵀ + F`, `T *ᵥ y = β_1 • e_0`, and `x_j = x_0 + V y`,
then `b - A x_j = (b - A x_0 - β_1 v_1) - (β_{j+1} y_{j-1}) v_{j+1} - F y`. -/
theorem direct_lanczos_true_residual_eq {n j : ℕ} [NeZero j]
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin j) ℝ) (T : Matrix (Fin j) (Fin j) ℝ)
    (β1 β_next : ℝ) (v_next : EuclideanSpace ℝ (Fin n)) (F : Matrix (Fin n) (Fin j) ℝ)
    (hrel : A * V = V * T +
      β_next • Matrix.vecMulVec v_next.ofLp
        (Pi.single ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ 1) + F)
    {y : Fin j → ℝ} (hy : T *ᵥ y = β1 • Pi.single ⟨0, NeZero.pos j⟩ 1) :
    let r0_true := b - A.toEuclideanLin x0
    let v1 := V.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos j⟩ 1))
    let xj := x0 + V.toEuclideanLin (WithLp.toLp 2 y)
    b - A.toEuclideanLin xj =
      (r0_true - β1 • v1) -
        (β_next * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) • v_next -
        F.toEuclideanLin (WithLp.toLp 2 y) := by
  dsimp only
  have hTy : T.toEuclideanLin (WithLp.toLp 2 y) =
      β1 • WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos j⟩ 1) := WithLp.ofLp_injective 2 hy
  rw [map_add, ← mul_toEuclideanLin_apply, hrel, add_toEuclideanLin_apply,
    add_toEuclideanLin_apply, mul_toEuclideanLin_apply, hTy, map_smul,
    smul_toEuclideanLin_apply, vecMulVec_single_toEuclideanLin, smul_smul]
  abel

/-- Direct Lanczos true-residual transfer bound via an exact `k`-step enlarged Lanczos model:
for any `1 ≤ j ≤ k`, the projected matrix `T_j` is SPD, `T_j *ᵥ y_j = β_1 • e_0` has a unique
solution, and `‖b - A x_j‖ ≤ ‖r_0^{true} - β_1 v_1‖ + ‖v_{j+1}‖ * ‖r̂_j^{lan}‖ + ‖F_j y_j‖`. -/
theorem direct_lanczos_true_residual_norm_le_enlarged_model {n N k : ℕ} [NeZero k]
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : EuclideanSpace ℝ (Fin n))
    {A_hat : Matrix (Fin N) (Fin N) ℝ} (hA_hat : A_hat.PosDef)
    {alpha beta : Fin k → ℝ} {beta_next : ℝ}
    {V_hat : Matrix (Fin N) (Fin k) ℝ} {v_hat_next : EuclideanSpace ℝ (Fin N)}
    (hArn : A_hat.IsArnoldiDecomp V_hat (lanczosTridiag alpha beta) beta_next v_hat_next)
    (hunit_end : beta_next = 0 ∨ ‖v_hat_next‖ = 1)
    {β1 : ℝ} (hβ1 : 0 < β1) {j : ℕ} [NeZero j] (hj_le : j ≤ k)
    (V_j : Matrix (Fin n) (Fin j) ℝ) (v_next : EuclideanSpace ℝ (Fin n))
    (F_j : Matrix (Fin n) (Fin j) ℝ)
    (hrel : A * V_j =
      V_j * lanczosTridiag (alpha ∘ Fin.castLE hj_le) (beta ∘ Fin.castLE hj_le) +
        (if hj_lt : j < k then beta ⟨j, hj_lt⟩ else beta_next) •
          Matrix.vecMulVec v_next.ofLp
            (Pi.single ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ 1) + F_j) :
    let T_j := lanczosTridiag (alpha ∘ Fin.castLE hj_le) (beta ∘ Fin.castLE hj_le)
    let b_hat : EuclideanSpace ℝ (Fin N) :=
      β1 • V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ 1))
    let r0_true := b - A.toEuclideanLin x0
    let v1 := V_j.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos j⟩ 1))
    T_j.PosDef ∧ ‖exactCgResidual A_hat b_hat 0‖ = β1 ∧
      ∃! y : Fin j → ℝ, T_j *ᵥ y = β1 • Pi.single ⟨0, NeZero.pos j⟩ 1 ∧
        ‖b - A.toEuclideanLin (x0 + V_j.toEuclideanLin (WithLp.toLp 2 y))‖ ≤
          ‖r0_true - β1 • v1‖ + ‖v_next‖ * ‖exactCgResidual A_hat b_hat j‖ +
            ‖F_j.toEuclideanLin (WithLp.toLp 2 y)‖ := by
  dsimp only
  set T_j := lanczosTridiag (alpha ∘ Fin.castLE hj_le) (beta ∘ Fin.castLE hj_le)
  set β_j := if hj_lt : j < k then beta ⟨j, hj_lt⟩ else beta_next
  set v_hat_j : EuclideanSpace ℝ (Fin N) :=
    if hj_lt : j < k then WithLp.toLp 2 (fun r ↦ V_hat r ⟨j, hj_lt⟩) else v_hat_next
  set b_hat : EuclideanSpace ℝ (Fin N) :=
    β1 • V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ 1))
  have hv1_hat_norm :
      ‖V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ (1 : ℝ)))‖ = 1 := by
    rw [toEuclideanLin_single_zero_eq_col]
    exact norm_col_of_conjTranspose_mul_eq_one (Matrix.isArnoldiDecomp_iff.mp hArn).1 _
  have hr0_hat_norm : ‖exactCgResidual A_hat b_hat 0‖ = β1 := by
    rw [exactCgResidual_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hβ1, hv1_hat_norm, mul_one]
  obtain ⟨hArn_j, hvj_unit_fn⟩ := isArnoldiDecomp_prefix_lanczosTridiag hArn hj_le
  have hb_hat_eq : b_hat = β1 • (V_hat.submatrix id (Fin.castLE hj_le)).toEuclideanLin
      (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos j⟩ 1)) := by
    change β1 • V_hat.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos k⟩ 1)) = _
    rw [toEuclideanLin_single_zero_eq_col, toEuclideanLin_single_zero_eq_col]; rfl
  obtain ⟨hTj_pos, y, ⟨hy_sol, _, hres_hat⟩, _⟩ :=
    exactCgResidual_of_isArnoldiDecomp hA_hat hArn_j β1
  rw [← hb_hat_eq] at hres_hat
  have hhat_norm : |β_j * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩| =
      ‖exactCgResidual A_hat b_hat j‖ := by
    rw [hres_hat, norm_smul, norm_neg, Real.norm_eq_abs]
    by_cases hj_lt : j < k
    · have hv1 : ‖v_hat_j‖ = 1 := hvj_unit_fn (Or.inl hj_lt)
      rw [show (if hj_lt : j < k then WithLp.toLp 2 fun r ↦ V_hat r ⟨j, hj_lt⟩ else v_hat_next) =
          v_hat_j from rfl, hv1, mul_one]
    · rcases hunit_end with hb0 | hv1
      · have hβ0 : β_j = 0 := by simp [β_j, hj_lt, hb0]
        rw [show (if hj_lt : j < k then beta ⟨j, hj_lt⟩ else beta_next) = β_j from rfl, hβ0]
        simp
      · have hv1' : ‖v_hat_j‖ = 1 := hvj_unit_fn (Or.inr hv1)
        rw [show (if hj_lt : j < k then WithLp.toLp 2 fun r ↦ V_hat r ⟨j, hj_lt⟩ else v_hat_next) =
            v_hat_j from rfl, hv1', mul_one]
  have hid := direct_lanczos_true_residual_eq A b x0 V_j T_j β1 β_j v_next F_j hrel hy_sol
  have htri : ‖b - A.toEuclideanLin (x0 + V_j.toEuclideanLin (WithLp.toLp 2 y))‖ ≤
      ‖(b - A.toEuclideanLin x0) -
          β1 • V_j.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos j⟩ 1))‖ +
        ‖v_next‖ * ‖exactCgResidual A_hat b_hat j‖ +
        ‖F_j.toEuclideanLin (WithLp.toLp 2 y)‖ := by
    rw [hid]
    calc ‖((b - A.toEuclideanLin x0) -
              β1 • V_j.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos j⟩ 1))) -
            (β_j * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) • v_next -
            F_j.toEuclideanLin (WithLp.toLp 2 y)‖
        ≤ ‖((b - A.toEuclideanLin x0) -
              β1 • V_j.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos j⟩ 1))) -
            (β_j * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) • v_next‖ +
            ‖F_j.toEuclideanLin (WithLp.toLp 2 y)‖ := norm_sub_le _ _
      _ ≤ ‖(b - A.toEuclideanLin x0) -
              β1 • V_j.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos j⟩ 1))‖ +
            ‖(β_j * y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) • v_next‖ +
            ‖F_j.toEuclideanLin (WithLp.toLp 2 y)‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖(b - A.toEuclideanLin x0) -
              β1 • V_j.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos j⟩ 1))‖ +
            ‖v_next‖ * ‖exactCgResidual A_hat b_hat j‖ +
            ‖F_j.toEuclideanLin (WithLp.toLp 2 y)‖ := by
          rw [norm_smul, Real.norm_eq_abs, hhat_norm, mul_comm ‖v_next‖]
  refine ⟨hTj_pos, hr0_hat_norm, y, ⟨hy_sol, htri⟩, fun y' hy' ↦ ?_⟩
  have hdet : IsUnit T_j.det := (Matrix.isUnit_iff_isUnit_det T_j).mp hTj_pos.isUnit
  have hy_inv : y = T_j⁻¹ *ᵥ (β1 • Pi.single ⟨0, NeZero.pos j⟩ 1) := by
    calc y = (T_j⁻¹ * T_j) *ᵥ y := by rw [Matrix.nonsing_inv_mul T_j hdet, Matrix.one_mulVec]
      _ = T_j⁻¹ *ᵥ (T_j *ᵥ y) := (Matrix.mulVec_mulVec y T_j⁻¹ T_j).symm
      _ = T_j⁻¹ *ᵥ (β1 • Pi.single ⟨0, NeZero.pos j⟩ 1) := by rw [hy_sol]
  calc y' = (T_j⁻¹ * T_j) *ᵥ y' := by rw [Matrix.nonsing_inv_mul T_j hdet, Matrix.one_mulVec]
    _ = T_j⁻¹ *ᵥ (T_j *ᵥ y') := (Matrix.mulVec_mulVec y' T_j⁻¹ T_j).symm
    _ = y := by rw [hy'.1, hy_inv]

/-- Concrete `2 × 2` non-vacuity witness simultaneously instantiating the Ritz residual bound
and positive-definiteness criterion together with the enlarged-model Chebyshev residual
contraction. -/
theorem spectral_envelope_fin_two_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef)
      (V : Matrix (Fin 2) (Fin 1) ℝ) (T : Matrix (Fin 1) (Fin 1) ℝ)
      (v_next : EuclideanSpace ℝ (Fin 2)) (b_hat : EuclideanSpace ℝ (Fin 2)),
      T.IsSymm ∧ b_hat ≠ 0 ∧
      A * V = V * T + (1 : ℝ) • Matrix.vecMulVec v_next.ofLp (Pi.single 0 1) + 0 ∧
      T.PosDef ∧
      invEnergyNorm A (exactCgResidual A b_hat 1) /
        invEnergyNorm A (exactCgResidual A b_hat 0) ≤
          2 * chebyshevRate (hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 3]
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_herm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA_symm
  have hA_pos : A.PosDef := by
    rw [hA_herm.posDef_fin_two_iff_trace_pos_and_det_pos]
    norm_num [A, Matrix.trace_fin_two, Matrix.det_fin_two]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0] i
  let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3
  let v_next : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let b_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hT_symm : T.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hb_ne : b_hat ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [b_hat] at h0
  have hrel : A * V = V * T + (1 : ℝ) • Matrix.vecMulVec v_next.ofLp (Pi.single 0 1) + 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, V, T, v_next, Matrix.mul_apply, Matrix.vecMulVec]
  have hT_pos : T.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hT_symm, ?_⟩
    intro x hx
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
    have hq : star x ⬝ᵥ T *ᵥ x = 3 * (x 0) ^ 2 := by simp [T, Matrix.mulVec, dotProduct]; ring
    rw [hq]; positivity
  have hspec : ∀ i : Fin 2, hA_herm.eigenvalues i ∈
      Set.Icc (hA_pos.isHermitian.minEigenvalue - 0) (hA_pos.isHermitian.maxEigenvalue + 0) := by
    intro i
    simp only [sub_zero, add_zero, Set.mem_Icc]
    exact ⟨hA_herm.minEigenvalue_le_eigenvalues i, hA_herm.eigenvalues_le_maxEigenvalue i⟩
  have henv := (enlarged_model_cg_residual_bounds hA_pos le_rfl hA_pos.minEigenvalue_pos
    hA_symm hspec hb_ne 1).2.1
  simp only [sub_zero, add_zero, pow_one] at henv
  exact ⟨A, hA_pos, V, T, v_next, b_hat, hT_symm, hb_ne, hrel, hT_pos, henv⟩

end EnlargedModelEnvelope

end Papers.arxiv_2609_08066

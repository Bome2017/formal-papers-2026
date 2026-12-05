module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang,
   "Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition",
   arXiv:2605.17793, https://arxiv.org/abs/2605.17793. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17793.SubspaceAngles

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.FanDominance
import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Extreme Eigenvalue Approximation via Matrix Traces

Trace-maximization characterization of top-`k` Hermitian eigenspaces, Ky Fan trace upper bound,
spectral-gap subspace uniqueness, Lipschitz continuity of `traceMaxK`, and two-sided
trace-projection perturbation bounds (`eq:eig2max`).

## Main declarations

* `Papers.arxiv_2605_17793.traceMaxK`,
  `Papers.arxiv_2605_17793.IsTopEigenspaceBasis`,
  `Papers.arxiv_2605_17793.re_trace_le_traceMaxK`,
  `Papers.arxiv_2605_17793.exists_isTopEigenspaceBasis`,
  `Papers.arxiv_2605_17793.isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK`: variational Ky Fan
  characterization of invariant subspaces spanned by the `k` largest eigenvalues of a Hermitian
  matrix `H`.
* `Papers.arxiv_2605_17793.abs_traceMaxK_sub_le`,
  `Papers.arxiv_2605_17793.eigenvalue_max_sub_min_le_two_mul_norm`: perturbation Lipschitz bound
  for `traceMaxK` and spectral diameter bound `λmax(H) - λmin(H) ≤ 2 * ‖H‖_F`.
* `Papers.arxiv_2605_17793.maxtrace_proj_lower`,
  `Papers.arxiv_2605_17793.maxtrace_proj_upper`,
  `Papers.arxiv_2605_17793.lm_maxtrace_proj`: residual and trace-gap bounds for Frobenius
  `sin Θ` distance to the top-`k` eigenspace.

## Source correspondence

- Section `sec:angle-space` (`TDm.tex`, `arXiv:2605.17793`): `\label{lm:maxtrace-proj}`,
  `\label{eq:eig2max}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_17793

open Matrix Module
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder InnerProductSpace MatrixOrder

/-- Sum of the `k` largest eigenvalues of a Hermitian matrix `H`. -/
noncomputable def traceMaxK {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (k : ℕ) : ℝ :=
  ∑ i : Fin n with i.val < k, hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Definitional expansion of `traceMaxK`. -/
theorem traceMaxK_def {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (k : ℕ) :
    traceMaxK hH k =
      ∑ i : Fin n with i.val < k, hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  rfl

private lemma traceMaxK_eq_sum_fin {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hk : k ≤ n) :
    traceMaxK hH k =
      ∑ i : Fin k, hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk i)) := by
  rw [traceMaxK_def]
  refine Finset.sum_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp, rfl⟩)
    (fun _ _ ↦ rfl)

/-- `IsTopEigenspaceBasis hH P` holds when `P` has unitary columns, is `H`-invariant
(`H * P = P * (Pᴴ * H * P)`), and the sorted eigenvalues of `Pᴴ * H * P` equal the `k` largest
eigenvalues of `H`. -/
def IsTopEigenspaceBasis {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (P : Matrix (Fin n) (Fin k) ℂ) : Prop :=
  P.IsUnitaryCols ∧ H * P = P * (Pᴴ * H * P) ∧
    ∀ (hk : k ≤ n) (i : Fin k),
      (Matrix.isHermitian_conjTranspose_mul_mul P hH).eigenvalues₀
          (Fin.cast (Fintype.card_fin k).symm i) =
        hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk i))

/-- Characterization of `IsTopEigenspaceBasis`. -/
@[simp, grind =]
theorem isTopEigenspaceBasis_iff {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (P : Matrix (Fin n) (Fin k) ℂ) :
    IsTopEigenspaceBasis hH P ↔
      P.IsUnitaryCols ∧ H * P = P * (Pᴴ * H * P) ∧
        ∀ (hk : k ≤ n) (i : Fin k),
          (Matrix.isHermitian_conjTranspose_mul_mul P hH).eigenvalues₀
              (Fin.cast (Fintype.card_fin k).symm i) =
            hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk i)) := by
  exact Iff.rfl

/-- Any top-`k` eigenspace basis has unitary columns. -/
theorem IsTopEigenspaceBasis.isUnitaryCols {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {hH : H.IsHermitian} {P : Matrix (Fin n) (Fin k) ℂ} (hP : IsTopEigenspaceBasis hH P) :
    P.IsUnitaryCols :=
  hP.1

/-- Any top-`k` eigenspace basis satisfies `H * P = P * (Pᴴ * H * P)`. -/
theorem IsTopEigenspaceBasis.invariant {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {hH : H.IsHermitian} {P : Matrix (Fin n) (Fin k) ℂ} (hP : IsTopEigenspaceBasis hH P) :
    H * P = P * (Pᴴ * H * P) :=
  hP.2.1

/-- Sorted eigenvalues of `Pᴴ * H * P` for a top-`k` eigenspace basis equal the `k` largest
eigenvalues of `H`. -/
theorem IsTopEigenspaceBasis.eigenvalues₀_eq {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {hH : H.IsHermitian} {P : Matrix (Fin n) (Fin k) ℂ} (hP : IsTopEigenspaceBasis hH P)
    (hk : k ≤ n) (i : Fin k) :
    (Matrix.isHermitian_conjTranspose_mul_mul P hH).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm i) =
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk i)) :=
  hP.2.2 hk i

private noncomputable def orderedEigenbasis {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
    finrank_euclideanSpace).reindex (finCongr (Fintype.card_fin n))

private lemma toEuclideanLin_orderedEigenbasis {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (j : Fin n) :
    H.toEuclideanLin (orderedEigenbasis hH j) =
      (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) : ℂ) •
        orderedEigenbasis hH j := by
  have hj : orderedEigenbasis hH j =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
        finrank_euclideanSpace (Fin.cast (Fintype.card_fin n).symm j) := by
    simp [orderedEigenbasis, OrthonormalBasis.reindex_apply, finCongr]
  rw [hj]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis
    finrank_euclideanSpace (Fin.cast (Fintype.card_fin n).symm j)

private lemma traceMaxK_sub_re_trace_eq {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    let lam : Fin n → ℝ := fun j ↦ hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
    let c : Fin n → ℝ := fun j ↦ ‖(colSpace P).starProjection (orderedEigenbasis hH j)‖ ^ 2
    (∀ j, 0 ≤ c j ∧ c j ≤ 1) ∧ ∑ j : Fin n, c j = k ∧
      RCLike.re (Pᴴ * H * P).trace = ∑ j : Fin n, lam j * c j := by
  intro lam c
  let w := orderedEigenbasis hH
  have hcb (j : Fin n) : c j = ∑ i : Fin k,
      ‖⟪w j, P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i)⟫_ℂ‖ ^ 2 := by
    have hproj := starProjection_colSpace_eq hP
    have hsq : c j = RCLike.re ⟪(colSpace P).starProjection (w j),
        (colSpace P).starProjection (w j)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hsq, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr ((colSpace P).starProjection_apply_mem _),
      hproj]
    change RCLike.re ⟪w j, (P * Pᴴ).toEuclideanLin (w j)⟫_ℂ = _
    have hinner : ⟪w j, (P * Pᴴ).toEuclideanLin (w j)⟫_ℂ =
        ⟪Pᴴ.toEuclideanLin (w j), Pᴴ.toEuclideanLin (w j)⟫_ℂ := by
      have hcomp : (P * Pᴴ).toEuclideanLin (w j) = P.toEuclideanLin (Pᴴ.toEuclideanLin (w j)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hcomp, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hinner, inner_self_eq_norm_sq_to_K]
    simp only [← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Pᴴ.toEuclideanLin (w j)) i =
        ⟪P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i), w j⟫_ℂ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint P, ← LinearMap.adjoint_inner_right]
      simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    rw [hi, norm_inner_symm]
  refine ⟨fun j ↦ ⟨sq_nonneg _, ?_⟩, ?_, ?_⟩
  · have hle : ‖(colSpace P).starProjection (w j)‖ ≤ 1 := by
      simpa only [w.norm_eq_one j] using (colSpace P).norm_starProjection_apply_le (w j)
    simpa only [c, w, one_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  · simp_rw [hcb]
    rw [Finset.sum_comm]
    calc ∑ i : Fin k, ∑ j : Fin n,
          ‖⟪w j, P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i)⟫_ℂ‖ ^ 2
        = ∑ i : Fin k, ‖P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i)‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ w.sum_sq_norm_inner_right _
      _ = ∑ i : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
          rw [(AddMonoidHomClass.isometry_iff_norm _).mp
            (isometry_toEuclideanLin_of_isUnitaryCols hP)]
          simp
      _ = k := by simp
  · have htr : (Pᴴ * H * P).trace =
        ∑ i : Fin k, ⟪P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i),
          H.toEuclideanLin (P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i))⟫_ℂ := by
      let eK := EuclideanSpace.basisFun (Fin k) ℂ
      rw [trace_eq_trace_toEuclideanLin]
      have hlin : (Pᴴ * H * P).toEuclideanLin =
          Pᴴ.toEuclideanLin ∘ₗ H.toEuclideanLin ∘ₗ P.toEuclideanLin := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
      rw [hlin, LinearMap.trace_eq_sum_inner _ eK]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [htr, map_sum]
    simp_rw [inner_re_symm (𝕜 := ℂ) _ (H.toEuclideanLin _)]
    have hre (i : Fin k) : RCLike.re ⟪H.toEuclideanLin
        (P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i)),
        P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i)⟫_ℂ =
        ∑ j : Fin n, lam j * ‖⟪w j,
          P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i)⟫_ℂ‖ ^ 2 := by
      have hsymm := LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) finrank_euclideanSpace
        (P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i))
      rw [hsymm]
      refine Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun m ↦ ?_
      have hev : (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues
          finrank_euclideanSpace m = lam (finCongr (Fintype.card_fin n) m) := by
        simp only [lam, Matrix.IsHermitian.eigenvalues₀]
        congr 1
      have hvec : ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
          finrank_euclideanSpace m) = w (finCongr (Fintype.card_fin n) m) := by
        simp [w, orderedEigenbasis, OrthonormalBasis.reindex_apply]
      rw [hev, OrthonormalBasis.repr_apply_apply, hvec]
    simp_rw [hre]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcb j, Finset.mul_sum]

private lemma traceMaxK_sub_re_trace_split {n k : ℕ} (hk₀ : 0 < k) (hk : k ≤ n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    let lam : Fin n → ℝ := fun j ↦ hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
    let c : Fin n → ℝ := fun j ↦ ‖(colSpace P).starProjection (orderedEigenbasis hH j)‖ ^ 2
    let t : ℝ := lam ⟨k - 1, by omega⟩
    (∀ j, 0 ≤ c j ∧ c j ≤ 1) ∧
      (∑ j : Fin n with j.val < k, (1 - c j) = ∑ j : Fin n with k ≤ j.val, c j) ∧
      traceMaxK hH k - RCLike.re (Pᴴ * H * P).trace =
        ∑ j : Fin n with j.val < k, (lam j - t) * (1 - c j) +
          ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j ∧
      (0 ≤ ∑ j : Fin n with j.val < k, (lam j - t) * (1 - c j)) ∧
      (0 ≤ ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j) := by
  intro lam c t
  obtain ⟨hc, hsum, htr⟩ := traceMaxK_sub_re_trace_eq hH hP
  have hanti : ∀ i j : Fin n, i ≤ j → lam j ≤ lam i := fun i j hij ↦
    hH.eigenvalues₀_antitone (by rw [Fin.le_iff_val_le_val] at hij ⊢; simpa using hij)
  have huniv : ∑ j : Fin n, lam j * c j =
      ∑ j : Fin n with j.val < k, lam j * c j + ∑ j : Fin n with k ≤ j.val, lam j * c j := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin n ↦ j.val < k)]
    congr 1
    refine Finset.sum_congr (by ext j; simp [not_lt]) fun _ _ ↦ rfl
  have hsumc : ∑ j : Fin n with j.val < k, c j + ∑ j : Fin n with k ≤ j.val, c j = k := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin n ↦ j.val < k)]
    congr 1
    refine Finset.sum_congr (by ext j; simp [not_lt]) fun _ _ ↦ rfl
  have hcard : ((Finset.univ.filter fun j : Fin n ↦ j.val < k).card : ℝ) = k := by
    have hsub : (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k := by
      calc (Finset.univ.filter fun j : Fin n ↦ j.val < k).card
          = ∑ _i ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), 1 :=
            Finset.card_eq_sum_ones _
        _ = ∑ _i : Fin k, 1 :=
            Finset.sum_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
              (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp, rfl⟩)
              (fun _ _ ↦ rfl)
        _ = k := by simp
    exact_mod_cast hsub
  have hsum1 : ∑ j : Fin n with j.val < k, (1 - c j) = ∑ j : Fin n with k ≤ j.val, c j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    linarith [hsumc]
  have hsplit : traceMaxK hH k - RCLike.re (Pᴴ * H * P).trace =
      ∑ j : Fin n with j.val < k, (lam j - t) * (1 - c j) +
        ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j := by
    have hs1_exp : ∑ j : Fin n with j.val < k, (lam j - t) * (1 - c j) =
        (∑ j : Fin n with j.val < k, lam j) -
          (∑ j : Fin n with j.val < k, lam j * c j) -
          t * (∑ j : Fin n with j.val < k, (1 - c j)) := by
      have h1 : ∀ j : Fin n, (lam j - t) * (1 - c j) =
          (lam j - lam j * c j) - t * (1 - c j) := fun _ ↦ by ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs2_exp : ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j =
        t * (∑ j : Fin n with k ≤ j.val, c j) -
          ∑ j : Fin n with k ≤ j.val, lam j * c j := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs1_exp, hs2_exp, hsum1, traceMaxK_def, htr]
    dsimp only [lam, c] at huniv ⊢
    linarith [huniv]
  have hs1_nn : 0 ≤ ∑ j : Fin n with j.val < k, (lam j - t) * (1 - c j) :=
    Finset.sum_nonneg fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      have hj' : j.val < k := hj.2
      exact mul_nonneg (sub_nonneg.mpr (hanti _ _ (by rw [Fin.le_iff_val_le_val]; dsimp; omega)))
        (sub_nonneg.mpr (hc j).2)
  have hs2_nn : 0 ≤ ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j :=
    Finset.sum_nonneg fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      have hj' : k ≤ j.val := hj.2
      exact mul_nonneg (sub_nonneg.mpr (hanti _ _ (by rw [Fin.le_iff_val_le_val]; dsimp; omega)))
        (hc j).1
  exact ⟨hc, hsum1, hsplit, hs1_nn, hs2_nn⟩

/-- Ky Fan trace upper bound: for `P` with unitary columns,
`re tr(Pᴴ * H * P) ≤ traceMaxK hH k`. -/
theorem re_trace_le_traceMaxK {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    RCLike.re (Pᴴ * H * P).trace ≤ traceMaxK hH k := by
  have hk : k ≤ n := le_dim_of_isUnitaryCols hP
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [traceMaxK_def]
  · obtain ⟨_, _, hsplit, hs1, hs2⟩ := traceMaxK_sub_re_trace_split hk0 hk hH hP
    linarith

private lemma eigenvalues₀_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- For `k ≤ n`, there exists an orthonormal basis `PStar` of the top `k`-dimensional eigenspace
of `H`. -/
theorem exists_isTopEigenspaceBasis {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hk : k ≤ n) : ∃ P : Matrix (Fin n) (Fin k) ℂ, IsTopEigenspaceBasis hH P := by
  let b := orderedEigenbasis hH
  let P : Matrix (Fin n) (Fin k) ℂ :=
    Matrix.of fun i j ↦ b (Fin.castLE hk j) i
  have hPst : P.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext a b'
    have ho := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE hk a) (Fin.castLE hk b')
    have ho' : (∑ i : Fin n, star (b (Fin.castLE hk a) i) * b (Fin.castLE hk b') i) =
        if a = b' then 1 else 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply', Fin.ext_iff, mul_comm] using ho
    simpa [P, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using ho'
  have hcol (j : Fin k) : P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j) =
      b (Fin.castLE hk j) := by
    ext i
    simp [P, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hHcol (j : Fin k) : H.toEuclideanLin (b (Fin.castLE hk j)) =
      (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk j)) : ℂ) •
        b (Fin.castLE hk j) :=
    toEuclideanLin_orderedEigenbasis hH (Fin.castLE hk j)
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun j ↦
    (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk j)) : ℂ)
  have hHP : H * P = P * D := by
    apply Matrix.toEuclideanLin.injective
    refine (EuclideanSpace.basisFun (Fin k) ℂ).toBasis.ext fun j ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis]
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, LinearMap.comp_apply, ← Matrix.toEuclideanLin, ← Matrix.toEuclideanLin,
      ← Matrix.toEuclideanLin, hcol, hHcol]
    have hD : D.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j) =
        (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk j)) : ℂ) •
          EuclideanSpace.basisFun (Fin k) ℂ j := by
      ext m
      simp [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hD, map_smul, hcol]
  have hPHP : Pᴴ * H * P = D := by
    rw [Matrix.mul_assoc, hHP, ← Matrix.mul_assoc, Matrix.isUnitaryCols_iff.mp hPst, Matrix.one_mul]
  refine ⟨P, (isTopEigenspaceBasis_iff hH P).mpr ⟨hPst, by rw [hHP, hPHP], fun hk' i ↦ ?_⟩⟩
  have hD_herm : D.IsHermitian := by
    rw [← hPHP]
    exact Matrix.isHermitian_conjTranspose_mul_mul P hH
  rw [eigenvalues₀_congr (Matrix.isHermitian_conjTranspose_mul_mul P hH) hD_herm hPHP]
  let eK' : OrthonormalBasis (Fin (Fintype.card (Fin k))) ℂ (EuclideanSpace ℂ (Fin k)) :=
    (EuclideanSpace.basisFun (Fin k) ℂ).reindex (finCongr (Fintype.card_fin k)).symm
  let μ : Fin (Fintype.card (Fin k)) → ℝ := fun j ↦
    hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm
      (Fin.castLE hk (Fin.cast (Fintype.card_fin k) j)))
  have hsym := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis (μ := μ)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD_herm) finrank_euclideanSpace eK'
    (fun a b hab ↦ hH.eigenvalues₀_antitone (by
      rw [Fin.le_iff_val_le_val] at hab ⊢
      simpa using hab))
    (fun j ↦ by
      ext m
      simp [eK', μ, D, OrthonormalBasis.reindex_apply, finCongr, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply])
  have hval := congrFun hsym (Fin.cast (Fintype.card_fin k).symm i)
  simpa [Matrix.IsHermitian.eigenvalues₀, μ] using hval

/-- For `P` with unitary columns, `IsTopEigenspaceBasis hH P` holds if and only if
`re tr(Pᴴ * H * P) = traceMaxK hH k`. -/
theorem isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    IsTopEigenspaceBasis hH P ↔ RCLike.re (Pᴴ * H * P).trace = traceMaxK hH k := by
  have hk : k ≤ n := le_dim_of_isUnitaryCols hP
  rw [isTopEigenspaceBasis_iff]
  constructor
  · rintro ⟨-, -, heig⟩
    rw [traceMaxK_eq_sum_fin hH hk]
    have hPHP := Matrix.isHermitian_conjTranspose_mul_mul P hH
    rw [hPHP.trace_eq_sum_eigenvalues, map_sum]
    simp_rw [RCLike.ofReal_re]
    calc ∑ i : Fin k, hPHP.eigenvalues i
        = ∑ i : Fin (Fintype.card (Fin k)),
            hPHP.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))) i) :=
          (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))))
            _ _ fun _ ↦ rfl).symm
      _ = ∑ i : Fin (Fintype.card (Fin k)), hPHP.eigenvalues₀ i := by
          simp_rw [hPHP.eigenvalues_apply_equivOfCardEq]
      _ = ∑ i : Fin k, hPHP.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) :=
          Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun _ ↦ rfl
      _ = ∑ i : Fin k, hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk i)) :=
          Finset.sum_congr rfl fun i _ ↦ heig hk i
  · intro htrEq
    refine ⟨hP, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · ext i j; exact Fin.elim0 j
      · obtain ⟨hc, _, hsplit, hs1_nn, hs2_nn⟩ := traceMaxK_sub_re_trace_split hk0 hk hH hP
        let w := orderedEigenbasis hH
        let lam : Fin n → ℝ := fun j ↦ hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
        let c : Fin n → ℝ := fun j ↦ ‖(colSpace P).starProjection (w j)‖ ^ 2
        let t : ℝ := lam ⟨k - 1, by omega⟩
        have hanti : ∀ i j : Fin n, i ≤ j → lam j ≤ lam i := fun i j hij ↦
          hH.eigenvalues₀_antitone (by rw [Fin.le_iff_val_le_val] at hij ⊢; simpa using hij)
        have hzero : ∑ j : Fin n with j.val < k, (lam j - t) * (1 - c j) +
            ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j = 0 := by
          rw [← hsplit, htrEq, sub_self]
        have hs1 : ∀ j : Fin n, j.val < k → (lam j - t) * (1 - c j) = 0 := by
          have hz1 : ∑ j : Fin n with j.val < k, (lam j - t) * (1 - c j) = 0 := by linarith
          intro j hj
          exact (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦ by
            rw [Finset.mem_filter] at ha
            have ha' : a.val < k := ha.2
            exact mul_nonneg
              (sub_nonneg.mpr (hanti _ _ (by rw [Fin.le_iff_val_le_val]; dsimp; omega)))
              (sub_nonneg.mpr (hc a).2)).mp hz1 j (by simp [hj])
        have hs2 : ∀ j : Fin n, k ≤ j.val → (t - lam j) * c j = 0 := by
          have hz2 : ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j = 0 := by linarith
          intro j hj
          exact (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦ by
            rw [Finset.mem_filter] at ha
            have ha' : k ≤ a.val := ha.2
            exact mul_nonneg
              (sub_nonneg.mpr (hanti _ _ (by rw [Fin.le_iff_val_le_val]; dsimp; omega)))
              (hc a).1).mp hz2 j (by simp [hj])
        have hinv : ∀ x ∈ colSpace P, H.toEuclideanLin x ∈ colSpace P := by
          intro x hx
          let idN : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := LinearMap.id
          have hdiff : (H.toEuclideanLin - (t : ℂ) • idN) x ∈ colSpace P := by
            have hexp : x = ∑ j : Fin n, ⟪w j, x⟫_ℂ • w j :=
              (w.sum_repr' x).symm
            have hHx : (H.toEuclideanLin - (t : ℂ) • idN) x =
                ∑ j : Fin n, ((lam j - t : ℝ) : ℂ) • (⟪w j, x⟫_ℂ • w j) := by
              rw [LinearMap.sub_apply, LinearMap.smul_apply]
              dsimp only [idN]
              rw [LinearMap.id_apply]
              conv_lhs => rw [hexp]
              rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, toEuclideanLin_orderedEigenbasis hH, smul_smul, smul_smul, smul_smul,
                ← sub_smul]
              congr 1; dsimp [lam]; push_cast; ring
            rw [hHx]
            refine Submodule.sum_mem _ fun j _ ↦ ?_
            by_cases hlam : lam j = t
            · simp [hlam]
            · by_cases hjk : j.val < k
              · have hc1 : c j = 1 := by
                  have hmul0 := hs1 j hjk
                  have hne : lam j - t ≠ 0 := sub_ne_zero.mpr hlam
                  linarith [mul_eq_zero.mp hmul0 |>.resolve_left hne]
                have hmem : w j ∈ colSpace P := by
                  rw [Submodule.mem_iff_norm_starProjection]
                  have hsq : ‖(colSpace P).starProjection (w j)‖ ^ 2 = ‖w j‖ ^ 2 := by
                    change c j = _
                    rw [hc1, w.norm_eq_one j, one_pow]
                  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
                exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem)
              · have hkj : k ≤ j.val := not_lt.mp hjk
                have hc0 : c j = 0 := by
                  have hmul0 := hs2 j hkj
                  have hne : t - lam j ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
                  exact mul_eq_zero.mp hmul0 |>.resolve_left hne
                have horth : w j ∈ (colSpace P)ᗮ := by
                  rw [← Submodule.starProjection_apply_eq_zero_iff, ← norm_eq_zero,
                    ← sq_eq_zero_iff]
                  exact hc0
                have hinner0 : ⟪w j, x⟫_ℂ = 0 :=
                  Submodule.inner_left_of_mem_orthogonal hx horth
                simp [hinner0]
          have hres : H.toEuclideanLin x =
              (H.toEuclideanLin - (t : ℂ) • idN) x + (t : ℂ) • x := by simp [idN]
          rw [hres]
          exact Submodule.add_mem _ hdiff (Submodule.smul_mem _ _ hx)
        apply Matrix.toEuclideanLin.injective
        refine LinearMap.ext fun y ↦ ?_
        have hy : H.toEuclideanLin (P.toEuclideanLin y) ∈ colSpace P :=
          hinv _ ((colSpace_def P).symm ▸ LinearMap.mem_range_self _ y)
        have hproj : (colSpace P).starProjection (H.toEuclideanLin (P.toEuclideanLin y)) =
            H.toEuclideanLin (P.toEuclideanLin y) :=
          Submodule.starProjection_eq_self_iff.mpr hy
        rw [starProjection_colSpace_eq hP] at hproj
        change (P * Pᴴ).toEuclideanLin (H.toEuclideanLin (P.toEuclideanLin y)) = _ at hproj
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc] using hproj.symm
    · intro hk' i
      have hPHP := Matrix.isHermitian_conjTranspose_mul_mul P hH
      have hle (j : Fin k) :
          hPHP.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) ≤
            hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk' j)) := by
        have hcomp : (Pᴴ * H * P).toEuclideanLin =
            Pᴴ.toEuclideanLin ∘ₗ H.toEuclideanLin ∘ₗ P.toEuclideanLin := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
        have hcf := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH)
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hPHP)
          finrank_euclideanSpace finrank_euclideanSpace (unitaryColsLinearIsometry hP)
          (fun x ↦ by
            rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply,
              Matrix.toEuclideanLin_conjTranspose_eq_adjoint P, LinearMap.adjoint_inner_left,
              unitaryColsLinearIsometry_apply])
          (by simpa using hk') (Fin.cast (Fintype.card_fin k).symm j)
        have hidx : Fin.castLE (by simpa using hk') (Fin.cast (Fintype.card_fin k).symm j) =
            Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk' j) := by
          ext; simp
        rw [hidx] at hcf
        simpa [Matrix.IsHermitian.eigenvalues₀] using hcf
      have hsum_eq : ∑ j : Fin k, hPHP.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) =
          ∑ j : Fin k, hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk' j)) := by
        have htr_lhs : RCLike.re (Pᴴ * H * P).trace =
            ∑ j : Fin k, hPHP.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) := by
          rw [hPHP.trace_eq_sum_eigenvalues, map_sum]
          simp_rw [RCLike.ofReal_re]
          calc ∑ j : Fin k, hPHP.eigenvalues j
              = ∑ j : Fin (Fintype.card (Fin k)),
                  hPHP.eigenvalues
                    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))) j) :=
                (Fintype.sum_equiv
                  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))))
                  _ _ fun _ ↦ rfl).symm
            _ = ∑ j : Fin (Fintype.card (Fin k)), hPHP.eigenvalues₀ j := by
                simp_rw [hPHP.eigenvalues_apply_equivOfCardEq]
            _ = ∑ j : Fin k, hPHP.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) :=
                Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun _ ↦ rfl
        rw [← htr_lhs, htrEq, traceMaxK_eq_sum_fin hH hk']
      exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum_eq i (Finset.mem_univ i)

/-- Right multiplication by a square unitary matrix preserves `IsTopEigenspaceBasis`. -/
theorem IsTopEigenspaceBasis.mul_unitary {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {hH : H.IsHermitian} {P : Matrix (Fin n) (Fin k) ℂ} (hP : IsTopEigenspaceBasis hH P)
    {Q : Matrix (Fin k) (Fin k) ℂ} (hQ : Q.IsUnitaryCols) :
    IsTopEigenspaceBasis hH (P * Q) := by
  have hPst : P.IsUnitaryCols := hP.isUnitaryCols
  rw [isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK hH (hPst.mul hQ)]
  have htr : ((P * Q)ᴴ * H * (P * Q)).trace = (Pᴴ * H * P).trace := by
    calc ((P * Q)ᴴ * H * (P * Q)).trace
        = (Qᴴ * (Pᴴ * H * P * Q)).trace := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Pᴴ * H * P * Q * Qᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (Pᴴ * H * P).trace := by
          rw [Matrix.mul_assoc (Pᴴ * H * P), mul_conjTranspose_eq_one_of_isUnitaryCols hQ,
            Matrix.mul_one]
  rw [htr]
  exact (isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK hH hPst).mp hP

private lemma colSpace_isTopEigenspaceBasis_eq_span {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : IsTopEigenspaceBasis hH P)
    (hgap : 0 < hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k - 1, by omega⟩) -
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k, hk₂⟩)) :
    colSpace P = Submodule.span ℂ (Set.range fun j : Fin k ↦
      orderedEigenbasis hH (Fin.castLE hk₂.le j)) := by
  have hPst : P.IsUnitaryCols := hP.isUnitaryCols
  have htr := (isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK hH hPst).mp hP
  obtain ⟨hc, _, hsplit, hs1_nn, _⟩ := traceMaxK_sub_re_trace_split hk₁ hk₂.le hH hPst
  let w := orderedEigenbasis hH
  let lam : Fin n → ℝ := fun j ↦ hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
  let c : Fin n → ℝ := fun j ↦ ‖(colSpace P).starProjection (w j)‖ ^ 2
  let t : ℝ := lam ⟨k - 1, by omega⟩
  have hanti : ∀ i j : Fin n, i ≤ j → lam j ≤ lam i := fun i j hij ↦
    hH.eigenvalues₀_antitone (by rw [Fin.le_iff_val_le_val] at hij ⊢; simpa using hij)
  have hzero : ∑ j : Fin n with j.val < k, (lam j - t) * (1 - c j) +
      ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j = 0 := by
    rw [← hsplit, htr, sub_self]
  have hs2 : ∀ j : Fin n, k ≤ j.val → c j = 0 := by
    have hz2 : ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j = 0 := by linarith
    intro j hj
    have hterm : (t - lam j) * c j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦ by
        rw [Finset.mem_filter] at ha
        have ha' : k ≤ a.val := ha.2
        exact mul_nonneg (sub_nonneg.mpr (hanti _ _ (by rw [Fin.le_iff_val_le_val]; dsimp; omega)))
          (hc a).1).mp hz2 j (by simp [hj])
    have hgt : 0 < t - lam j := by
      have hle' : lam j ≤ lam ⟨k, hk₂⟩ := hanti _ _ (by rw [Fin.le_iff_val_le_val]; exact hj)
      linarith
    exact (mul_eq_zero.mp hterm).resolve_left hgt.ne'
  let S := Submodule.span ℂ (Set.range fun j : Fin k ↦ w (Fin.castLE hk₂.le j))
  let T := Submodule.span ℂ (Set.range fun j : {j : Fin n // k ≤ j.val} ↦ w j.1)
  have hSdim : Module.finrank ℂ S = k := by
    rw [finrank_span_eq_card]
    · simp
    · exact (w.orthonormal.comp _ (Fin.castLE_injective hk₂.le)).linearIndependent
  have hPorth : colSpace P ≤ Tᗮ := by
    have hTP : T ≤ (colSpace P)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, ← Submodule.starProjection_apply_eq_zero_iff, ← norm_eq_zero,
        ← sq_eq_zero_iff]
      exact hs2 j.1 j.2
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    exact Submodule.inner_left_of_mem_orthogonal hx (hTP hy)
  have hSorth : S = Tᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.span_induction
        (fun x hx ↦ by
          rcases hx with ⟨i, rfl⟩
          exact w.orthonormal.inner_eq_zero (by simp [Fin.ext_iff]; omega))
        (by simp)
        (fun _ _ _ _ h1 h2 ↦ by simp [inner_add_left, h1, h2])
        (fun a _ _ h1 ↦ by simp [inner_smul_left, h1]) hy
    · have hdim1 := Submodule.finrank_add_finrank_orthogonal T
      have hcard : Fintype.card {j : Fin n // k ≤ j.val} = n - k := by
        rw [Fintype.card_subtype]
        calc (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val).card
            = ∑ _i ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), 1 :=
              Finset.card_eq_sum_ones _
          _ = ∑ _i : Fin (n - k), 1 :=
              Finset.sum_bij (fun j hj ↦ (⟨j.val - k, by
                have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - k)))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun i₁ hi₁ i₂ hi₂ h ↦ by
                  have h1 := (Finset.mem_filter.mp hi₁).2
                  have h2 := (Finset.mem_filter.mp hi₂).2
                  have hv := congrArg (Fin.val (n := n - k)) h
                  dsimp at hv; ext; omega)
                (fun i _ ↦ ⟨⟨k + i.val, by omega⟩, by simp, by ext; simp⟩)
                (fun _ _ ↦ rfl)
          _ = n - k := by simp
      have hdim2 : Module.finrank ℂ T = n - k := by
        rw [finrank_span_eq_card]
        · exact hcard
        · exact (w.orthonormal.comp _ Subtype.val_injective).linearIndependent
      rw [hdim2, finrank_euclideanSpace_fin] at hdim1
      rw [hSdim]
      omega
  rw [← hSorth] at hPorth
  exact Submodule.eq_of_le_of_finrank_eq hPorth
    ((finrank_colSpace_of_isUnitaryCols hPst).trans hSdim.symm)

/-- Under a positive spectral gap `λ_{k-1} - λ_k > 0`, any two top-`k` eigenspace bases span the
same column space. -/
theorem colSpace_eq_of_isTopEigenspaceBasis_of_gap {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {P₁ P₂ : Matrix (Fin n) (Fin k) ℂ}
    (h1 : IsTopEigenspaceBasis hH P₁) (h2 : IsTopEigenspaceBasis hH P₂)
    (hgap : 0 < hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k - 1, by omega⟩) -
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k, hk₂⟩)) :
    colSpace P₁ = colSpace P₂ :=
  (colSpace_isTopEigenspaceBasis_eq_span hk₁ hk₂ hH h1 hgap).trans
    (colSpace_isTopEigenspaceBasis_eq_span hk₁ hk₂ hH h2 hgap).symm

/-- Lipschitz bound on `traceMaxK` under Hermitian perturbations:
`|traceMaxK hH₁ k - traceMaxK hH₂ k| ≤ √k * ‖H₁ - H₂‖_F`. -/
theorem abs_traceMaxK_sub_le {n k : ℕ} (hk : k ≤ n)
    {H₁ H₂ : Matrix (Fin n) (Fin n) ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    |traceMaxK hH₁ k - traceMaxK hH₂ k| ≤ √k * ‖H₁ - H₂‖ := by
  have hsingle {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
      traceMaxK hA k - traceMaxK hB k ≤ √k * ‖A - B‖ := by
    obtain ⟨P, hP⟩ := exists_isTopEigenspaceBasis hA hk
    have hPst : P.IsUnitaryCols := (isTopEigenspaceBasis_iff hA P).mp hP |>.1
    have htrA : traceMaxK hA k = RCLike.re (Pᴴ * A * P).trace :=
      ((isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK hA hPst).mp hP).symm
    have htrB : RCLike.re (Pᴴ * B * P).trace ≤ traceMaxK hB k := re_trace_le_traceMaxK hB hPst
    have hdiff : traceMaxK hA k - traceMaxK hB k ≤ RCLike.re (Pᴴ * (A - B) * P).trace := by
      have hmat : Pᴴ * (A - B) * P = Pᴴ * A * P - Pᴴ * B * P := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hmat, Matrix.trace_sub, map_sub]
      linarith
    have hcyc : (Pᴴ * (A - B) * P).trace = ⟪P * Pᴴ, A - B⟫_ℂ := by
      have hPP_herm : (P * Pᴴ)ᴴ = P * Pᴴ := by simp [Matrix.conjTranspose_mul]
      calc (Pᴴ * (A - B) * P).trace
          = (P * (Pᴴ * (A - B))).trace := Matrix.trace_mul_comm _ P
        _ = (P * Pᴴ * (A - B)).trace := by simp only [Matrix.mul_assoc]
        _ = ⟪P * Pᴴ, A - B⟫_ℂ := by
            rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hPP_herm]
    have hPP_norm : ‖P * Pᴴ‖ = √k := by
      have hsq_c : ((‖P * Pᴴ‖ ^ 2 : ℝ) : ℂ) = (k : ℂ) := by
        have hPP_herm : (P * Pᴴ)ᴴ = P * Pᴴ := by simp [Matrix.conjTranspose_mul]
        rw [frobenius_norm_sq_eq_trace, hPP_herm, Matrix.mul_assoc P Pᴴ,
          ← Matrix.mul_assoc Pᴴ P, Matrix.isUnitaryCols_iff.mp hPst, Matrix.one_mul,
          Matrix.trace_mul_comm, Matrix.isUnitaryCols_iff.mp hPst, Matrix.trace_one,
          Fintype.card_fin]
      have hsq : ‖P * Pᴴ‖ ^ 2 = k := by exact_mod_cast hsq_c
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hcs : RCLike.re (Pᴴ * (A - B) * P).trace ≤ √k * ‖A - B‖ := by
      rw [hcyc, ← hPP_norm]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm (P * Pᴴ) (A - B))
    exact hdiff.trans hcs
  refine abs_sub_le_iff.mpr ⟨hsingle hH₁ hH₂, ?_⟩
  simpa only [norm_sub_rev] using hsingle hH₂ hH₁

/-- Spectral diameter bound for a Hermitian matrix:
`λmax(H) - λmin(H) ≤ 2 * ‖H‖_F`. -/
theorem eigenvalue_max_sub_min_le_two_mul_norm {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ -
      hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn one_pos⟩ ≤
      2 * ‖H‖ := by
  have heig_sq (i : Fin (Fintype.card (Fin n))) : hH.eigenvalues₀ i ^ 2 ≤ ‖H‖ ^ 2 := by
    have htr_c : ((‖H‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin n, ((hH.eigenvalues j : ℝ) : ℂ) ^ 2 := by
      rw [frobenius_norm_sq_eq_trace, hH.eq, ← sq]
      exact hH.trace_pow_eq_sum_eigenvalues_pow 2
    have htr : ‖H‖ ^ 2 = ∑ j : Fin n, hH.eigenvalues j ^ 2 := by
      have hcast : ((‖H‖ ^ 2 : ℝ) : ℂ) = ((∑ j : Fin n, hH.eigenvalues j ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_sum, Complex.ofReal_pow] using htr_c
      exact Complex.ofReal_injective hcast
    rw [htr]
    let j : Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) i
    have hj : hH.eigenvalues j = hH.eigenvalues₀ i :=
      hH.eigenvalues_apply_equivOfCardEq i
    rw [← hj]
    exact Finset.single_le_sum (fun m _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have habs (i : Fin (Fintype.card (Fin n))) : |hH.eigenvalues₀ i| ≤ ‖H‖ :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using heig_sq i)
  have h0 := le_abs_self (hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩) |>.trans
    (habs _)
  have h1 := neg_le_abs (hH.eigenvalues₀ ⟨n - 1, by
    rw [Fintype.card_fin]; exact Nat.sub_lt hn one_pos⟩) |>.trans (habs _)
  linarith

/-- First inequality of the trace-projection perturbation bound, valid for any `k`-dimensional
`H`-invariant subspace `H * PStar = PStar * (PStarᴴ * H * PStar)`:
`‖H * P - P * (Pᴴ * H * P)‖_F ≤ (λmax(H) - λmin(H)) * sinThetaFrob P PStar`. -/
theorem maxtrace_proj_lower {n k : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {P PStar : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) (hPstar : PStar.IsUnitaryCols)
    (hinv : H * PStar = PStar * (PStarᴴ * H * PStar)) :
    ‖H * P - P * (Pᴴ * H * P)‖ ≤
      (hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ -
        hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn one_pos⟩) *
        sinThetaFrob P PStar := by
  let lamMax := hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩
  let lamMin := hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn one_pos⟩
  let c : ℝ := (lamMax + lamMin) / 2
  let H' : Matrix (Fin n) (Fin n) ℂ := H - (c : ℂ) • 1
  let U := colSpace P
  let V := colSpace PStar
  have hVinv : ∀ x ∈ V, H'.toEuclideanLin x ∈ V := by
    intro x hx
    rw [show V = LinearMap.range PStar.toEuclideanLin from colSpace_def PStar] at hx ⊢
    rcases hx with ⟨y, rfl⟩
    have h1 : H.toEuclideanLin (PStar.toEuclideanLin y) =
        PStar.toEuclideanLin ((PStarᴴ * H * PStar).toEuclideanLin y) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, Matrix.toEuclideanLin,
        ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, hinv]
    rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, h1, map_smul Matrix.toEuclideanLin,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
    exact Submodule.sub_mem _ (LinearMap.mem_range_self _ _)
      (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
  have hH'herm : H'.IsHermitian :=
    hH.sub (by simp [Matrix.isHermitian_iff_isSelfAdjoint, IsSelfAdjoint])
  have hH'symm : H'.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH'herm
  have hVinv' : ∀ x ∈ Vᗮ, H'.toEuclideanLin x ∈ Vᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← hH'symm u x]
    exact (Submodule.mem_orthogonal V x).mp hx _ (hVinv u hu)
  have hH'norm (x : EuclideanSpace ℂ (Fin n)) :
      ‖H'.toEuclideanLin x‖ ≤ ((lamMax - lamMin) / 2) * ‖x‖ := by
    let b := hH.eigenvectorBasis
    have hsq : ‖H'.toEuclideanLin x‖ ^ 2 ≤ (((lamMax - lamMin) / 2) * ‖x‖) ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (H'.toEuclideanLin x), mul_pow,
        ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcoord : ⟪b j, H'.toEuclideanLin x⟫_ℂ =
          ((hH.eigenvalues j - c : ℝ) : ℂ) * ⟪b j, x⟫_ℂ := by
        rw [← hH'symm (b j) x, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
          hH.toEuclideanLin_eigenvectorBasis, map_smul Matrix.toEuclideanLin,
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
          ← sub_smul, inner_smul_left]
        dsimp only [b]
        simp
      rw [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      let idx : Fin (Fintype.card (Fin n)) :=
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm j
      have hj_eq : hH.eigenvalues j = hH.eigenvalues₀ idx := by
        simp only [idx, Matrix.IsHermitian.eigenvalues]
      have hj0 : lamMin ≤ hH.eigenvalues j := by
        rw [hj_eq]
        exact hH.eigenvalues₀_antitone (by
          rw [Fin.le_iff_val_le_val]
          dsimp
          have hlt : idx.val < n := by
            simpa only [Fin.val_cast] using (Fin.cast (Fintype.card_fin n) idx).isLt
          omega)
      have hj1 : hH.eigenvalues j ≤ lamMax := by
        rw [hj_eq]
        exact hH.eigenvalues₀_antitone (by rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _)
      have hnn : 0 ≤ (lamMax - lamMin) / 2 := by
        have : lamMin ≤ lamMax := hH.eigenvalues₀_antitone
          (by rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _)
        linarith
      have habs : |hH.eigenvalues j - c| ≤ |(lamMax - lamMin) / 2| := by
        rw [abs_of_nonneg hnn]
        exact abs_le.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
      exact sq_le_sq.mpr habs
    have hnn : 0 ≤ (lamMax - lamMin) / 2 := by
      have : lamMin ≤ lamMax := hH.eigenvalues₀_antitone
        (by rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _)
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _)) two_ne_zero).mp hsq
  have hLHS : ‖H * P - P * (Pᴴ * H * P)‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ (Fin n))
        (EuclideanSpace ℂ (Fin n))
        (Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ U.starProjection.toLinearMap) := by
    have hmat : H * P - P * (Pᴴ * H * P) = (1 - P * Pᴴ) * H' * P := by
      have h1 : P * (Pᴴ * H * P) = P * Pᴴ * H * P := by simp only [Matrix.mul_assoc]
      have h2 : (1 - P * Pᴴ) * ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * P = 0 := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.isUnitaryCols_iff.mp hP, Matrix.mul_one, sub_self, smul_zero]
      dsimp only [H']
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, sub_zero, Matrix.sub_mul, Matrix.one_mul,
        Matrix.sub_mul, h1]
    rw [hmat, frobenius_norm_eq_uiFrobenius]
    have hlin : ((1 - P * Pᴴ) * H' * P).toEuclideanLin =
        Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ P.toEuclideanLin := by
      have hproj : (1 - P * Pᴴ).toEuclideanLin = Uᗮ.starProjection.toLinearMap := by
        ext w
        simp [U, Submodule.starProjection_orthogonal_val, starProjection_colSpace_eq hP]
      refine LinearMap.ext fun v ↦ ?_
      change ((1 - P * Pᴴ) * H' * P).toEuclideanLin v =
        Uᗮ.starProjection.toLinearMap (H'.toEuclideanLin (P.toEuclideanLin v))
      rw [← hproj]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hlin]
    have h1 : TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
          (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin n))
          (Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ P.toEuclideanLin) ≤
        TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
          (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))
          (Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ U.starProjection.toLinearMap) := by
      have hPU : Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ P.toEuclideanLin =
          (Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ U.starProjection.toLinearMap) ∘ₗ
            P.toEuclideanLin := by
        refine LinearMap.ext fun y ↦ ?_
        have hmem : P.toEuclideanLin y ∈ U := by
          rw [show U = LinearMap.range P.toEuclideanLin from colSpace_def P]
          exact LinearMap.mem_range_self _ y
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
        rw [Submodule.starProjection_eq_self_iff.mpr hmem]
      rw [hPU, ← TauCeti.UnitarilyInvariantSeminorm.schatten_two,
        ← TauCeti.UnitarilyInvariantSeminorm.schatten_two]
      simpa only [one_mul] using TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_right 2
        (Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ U.starProjection.toLinearMap)
        P.toEuclideanLin zero_le_one fun x ↦ by
          rw [one_mul, (AddMonoidHomClass.isometry_iff_norm _).mp
            (isometry_toEuclideanLin_of_isUnitaryCols hP)]
    have h2 : TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
          (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))
          (Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ U.starProjection.toLinearMap) ≤
        TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
          (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin n))
          (Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ P.toEuclideanLin) := by
      have hUP : Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ
          U.starProjection.toLinearMap =
          (Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ P.toEuclideanLin) ∘ₗ
            Pᴴ.toEuclideanLin := by
        have hproj : U.starProjection.toLinearMap = P.toEuclideanLin ∘ₗ Pᴴ.toEuclideanLin := by
          ext x
          simp [U, starProjection_colSpace_eq hP, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [hproj]
        rfl
      rw [hUP, ← TauCeti.UnitarilyInvariantSeminorm.schatten_two,
        ← TauCeti.UnitarilyInvariantSeminorm.schatten_two]
      simpa only [one_mul] using TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_right 2
        (Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ P.toEuclideanLin)
        Pᴴ.toEuclideanLin zero_le_one fun x ↦ by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          exact LinearMap.norm_adjoint_apply_le zero_le_one (fun z ↦ by
            rw [one_mul]; exact ((AddMonoidHomClass.isometry_iff_norm _).mp
              (isometry_toEuclideanLin_of_isUnitaryCols hP) z).le) x
    exact le_antisymm h1 h2
  have hsplit : Uᗮ.starProjection.toLinearMap ∘ₗ H'.toEuclideanLin ∘ₗ U.starProjection.toLinearMap =
      (Uᗮ.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) ∘ₗ H'.toEuclideanLin ∘ₗ
        (V.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap) +
      (Uᗮ.starProjection.toLinearMap ∘ₗ Vᗮ.starProjection.toLinearMap) ∘ₗ H'.toEuclideanLin ∘ₗ
        (Vᗮ.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap) := by
    refine LinearMap.ext fun x ↦ ?_
    have hVsplit (y : EuclideanSpace ℂ (Fin n)) :
        V.starProjection y + Vᗮ.starProjection y = y :=
      V.starProjection_add_starProjection_orthogonal y
    have hV1 : Vᗮ.starProjection (H'.toEuclideanLin (V.starProjection (U.starProjection x))) = 0 :=
      V.starProjection_orthogonal_apply_eq_zero (hVinv _ (V.starProjection_apply_mem _))
    have hV2 : V.starProjection (H'.toEuclideanLin (Vᗮ.starProjection (U.starProjection x))) = 0 :=
      (V.starProjection_apply_eq_zero_iff).mpr (hVinv' _ (Vᗮ.starProjection_apply_mem _))
    change Uᗮ.starProjection (H'.toEuclideanLin (U.starProjection x)) =
      Uᗮ.starProjection (V.starProjection (H'.toEuclideanLin (V.starProjection
        (U.starProjection x)))) +
      Uᗮ.starProjection (Vᗮ.starProjection (H'.toEuclideanLin (Vᗮ.starProjection
        (U.starProjection x))))
    calc Uᗮ.starProjection (H'.toEuclideanLin (U.starProjection x))
        = Uᗮ.starProjection (V.starProjection (H'.toEuclideanLin (V.starProjection
              (U.starProjection x) + Vᗮ.starProjection (U.starProjection x))) +
            Vᗮ.starProjection (H'.toEuclideanLin (V.starProjection (U.starProjection x) +
              Vᗮ.starProjection (U.starProjection x)))) := by
          rw [hVsplit, hVsplit]
      _ = Uᗮ.starProjection (V.starProjection (H'.toEuclideanLin (V.starProjection
              (U.starProjection x)))) +
          Uᗮ.starProjection (Vᗮ.starProjection (H'.toEuclideanLin (Vᗮ.starProjection
              (U.starProjection x)))) := by
          simp only [map_add, hV1, hV2, add_zero, zero_add]
  let N := TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
    (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))
  have hb1 : N ((Uᗮ.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) ∘ₗ
      H'.toEuclideanLin ∘ₗ (V.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap)) ≤
      ((lamMax - lamMin) / 2) * sinThetaFrob P PStar := by
    have hassoc : (Uᗮ.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) ∘ₗ
        H'.toEuclideanLin ∘ₗ (V.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap) =
        (V.sinThetaMap U : _ →ₗ[ℂ] _) ∘ₗ
          (H'.toEuclideanLin ∘ₗ
            (V.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap)) := by
      refine LinearMap.ext fun x ↦ ?_
      simp [Submodule.sinThetaMap_apply]
    rw [hassoc]
    have h1 := N.map_comp_le_right (V.sinThetaMap U : _ →ₗ[ℂ] _)
      (H'.toEuclideanLin ∘ₗ (V.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap))
      fun y ↦ by
        refine (hH'norm _).trans (mul_le_mul_of_nonneg_left ?_ ?_)
        · exact (V.norm_starProjection_apply_le _).trans (U.norm_starProjection_apply_le _)
        · have : lamMin ≤ lamMax := hH.eigenvalues₀_antitone
            (by rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _)
          linarith
    have hsin : N (V.sinThetaMap U : _ →ₗ[ℂ] _) = sinThetaFrob P PStar := by
      have hdim :=
        (finrank_colSpace_of_isUnitaryCols hPstar).trans (finrank_colSpace_of_isUnitaryCols hP).symm
      dsimp only [N]
      rw [← Submodule.sinThetaFrobenius_def, Submodule.sinThetaFrobenius_comm V U hdim]
      exact (sinThetaFrob_def P PStar).symm
    rw [hsin] at h1
    exact h1
  have hb2 : N ((Uᗮ.starProjection.toLinearMap ∘ₗ Vᗮ.starProjection.toLinearMap) ∘ₗ
      H'.toEuclideanLin ∘ₗ (Vᗮ.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap)) ≤
      ((lamMax - lamMin) / 2) * sinThetaFrob P PStar := by
    have hassoc : (Uᗮ.starProjection.toLinearMap ∘ₗ Vᗮ.starProjection.toLinearMap) ∘ₗ
        H'.toEuclideanLin ∘ₗ (Vᗮ.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap) =
        ((Uᗮ.starProjection.toLinearMap ∘ₗ Vᗮ.starProjection.toLinearMap) ∘ₗ H'.toEuclideanLin) ∘ₗ
          (U.sinThetaMap V : _ →ₗ[ℂ] _) := by
      refine LinearMap.ext fun x ↦ ?_
      simp [Submodule.sinThetaMap_apply]
    rw [hassoc]
    have h1 := N.map_comp_le_left
      ((Uᗮ.starProjection.toLinearMap ∘ₗ Vᗮ.starProjection.toLinearMap) ∘ₗ H'.toEuclideanLin)
      (U.sinThetaMap V : _ →ₗ[ℂ] _)
      fun y ↦ by
        refine le_trans ?_ (hH'norm y)
        exact (Uᗮ.norm_starProjection_apply_le _).trans (Vᗮ.norm_starProjection_apply_le _)
    have hsin : N (U.sinThetaMap V : _ →ₗ[ℂ] _) = sinThetaFrob P PStar := by
      dsimp only [N]
      rw [← Submodule.sinThetaFrobenius_def]
      exact (sinThetaFrob_def P PStar).symm
    rw [hsin] at h1
    exact h1
  rw [hLHS, hsplit]
  calc N _ ≤ _ := map_add_le_add N _ _
    _ ≤ ((lamMax - lamMin) / 2) * sinThetaFrob P PStar +
        ((lamMax - lamMin) / 2) * sinThetaFrob P PStar := add_le_add hb1 hb2
    _ = (lamMax - lamMin) * sinThetaFrob P PStar := by ring

/-- Divided form of `maxtrace_proj_lower` when `0 < λmax - λmin`. -/
theorem maxtrace_proj_lower_div {n k : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {P PStar : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) (hPstar : PStar.IsUnitaryCols)
    (hinv : H * PStar = PStar * (PStarᴴ * H * PStar))
    (hdiff : 0 < hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ -
      hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn one_pos⟩) :
    ‖H * P - P * (Pᴴ * H * P)‖ /
      (hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ -
        hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn one_pos⟩) ≤
      sinThetaFrob P PStar :=
  (div_le_iff₀' hdiff).mpr (maxtrace_proj_lower hn hH hP hPstar hinv)

/-- Second inequality of the trace-projection perturbation bound:
`(λ_{k-1} - λ_k) * sinThetaFrob P PStar ^ 2 ≤ re tr(PStarᴴ * H * PStar) - re tr(Pᴴ * H * P)`. -/
theorem maxtrace_proj_upper {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {P PStar : Matrix (Fin n) (Fin k) ℂ}
    (hPstar : IsTopEigenspaceBasis hH PStar) (hP : P.IsUnitaryCols) :
    (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k - 1, by omega⟩) -
        hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k, hk₂⟩)) *
      sinThetaFrob P PStar ^ 2 ≤
      RCLike.re (PStarᴴ * H * PStar).trace - RCLike.re (Pᴴ * H * P).trace := by
  have hPstar_st : PStar.IsUnitaryCols := hPstar.isUnitaryCols
  let w := orderedEigenbasis hH
  let lam : Fin n → ℝ := fun j ↦ hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
  let c : Fin n → ℝ := fun j ↦ ‖(colSpace P).starProjection (w j)‖ ^ 2
  let t : ℝ := lam ⟨k - 1, by omega⟩
  let δ := lam ⟨k - 1, by omega⟩ - lam ⟨k, hk₂⟩
  have htr_star : RCLike.re (PStarᴴ * H * PStar).trace = traceMaxK hH k :=
    (isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK hH hPstar_st).mp hPstar
  have hη_nn : 0 ≤ RCLike.re (PStarᴴ * H * PStar).trace - RCLike.re (Pᴴ * H * P).trace := by
    rw [htr_star]; linarith [re_trace_le_traceMaxK hH hP]
  rcases le_or_gt δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ (sq_nonneg _)).trans hη_nn
  · have hcol : colSpace PStar = Submodule.span ℂ (Set.range fun j : Fin k ↦
        w (Fin.castLE hk₂.le j)) :=
      colSpace_isTopEigenspaceBasis_eq_span hk₁ hk₂ hH hPstar hδ
    let v : Fin k → EuclideanSpace ℂ (Fin n) :=
      fun j ↦ w (Fin.castLE hk₂.le j)
    have hv_orth : Orthonormal ℂ v :=
      w.orthonormal.comp _ (Fin.castLE_injective hk₂.le)
    have hsin_sq : sinThetaFrob P PStar ^ 2 = ∑ j : Fin n with j.val < k, (1 - c j) := by
      rw [sinThetaFrob_comm hP hPstar_st, sinThetaFrob_def,
        (colSpace PStar).sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal (colSpace P) hv_orth
          hcol.symm]
      have hterm (j : Fin k) :
          ‖(colSpace P)ᗮ.starProjection (v j)‖ ^ 2 = 1 - c (Fin.castLE hk₂.le j) := by
        have horth : ⟪(colSpace P).starProjection (v j),
            (colSpace P)ᗮ.starProjection (v j)⟫_ℂ = 0 :=
          Submodule.inner_right_of_mem_orthogonal ((colSpace P).starProjection_apply_mem _)
            ((colSpace P)ᗮ.starProjection_apply_mem _)
        have hpyth : ‖(colSpace P).starProjection (v j)‖ ^ 2 +
            ‖(colSpace P)ᗮ.starProjection (v j)‖ ^ 2 = ‖v j‖ ^ 2 := by
          simp only [sq]
          rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth,
            (colSpace P).starProjection_add_starProjection_orthogonal (v j)]
        have hv1 : ‖v j‖ = 1 := w.norm_eq_one _
        rw [hv1, one_pow] at hpyth
        dsimp only [c, v, w] at hpyth ⊢
        linarith
      simp_rw [hterm]
      symm
      refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
        (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hk₂.le⟩, by simp, rfl⟩)
        (fun _ _ ↦ rfl)
    obtain ⟨hc, hsum1, hsplit, hs1_nn, _⟩ := traceMaxK_sub_re_trace_split hk₁ hk₂.le hH hP
    have hge_low : δ * (∑ j : Fin n with k ≤ j.val, c j) ≤
        ∑ j : Fin n with k ≤ j.val, (t - lam j) * c j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hle : lam j ≤ lam ⟨k, hk₂⟩ :=
        hH.eigenvalues₀_antitone (by rw [Fin.le_iff_val_le_val]; exact hj.2)
      exact mul_le_mul_of_nonneg_right (by dsimp [δ, t]; linarith) (hc j).1
    rw [hsin_sq, hsum1, htr_star, hsplit]
    dsimp only [δ, t, lam, c, w] at hge_low ⊢
    linarith

/-- Square-root form of `maxtrace_proj_upper` under a positive spectral gap `0 < δ`. -/
theorem maxtrace_proj_upper_sqrt {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {P PStar : Matrix (Fin n) (Fin k) ℂ}
    (hPstar : IsTopEigenspaceBasis hH PStar) (hP : P.IsUnitaryCols)
    (hgap : 0 < hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k - 1, by omega⟩) -
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k, hk₂⟩)) :
    sinThetaFrob P PStar ≤
      √((RCLike.re (PStarᴴ * H * PStar).trace - RCLike.re (Pᴴ * H * P).trace) /
        (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k - 1, by omega⟩) -
          hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k, hk₂⟩))) :=
  Real.le_sqrt_of_sq_le ((le_div_iff₀' hgap).mpr (maxtrace_proj_upper hk₁ hk₂ hH hPstar hP))

/-- Combined extreme-eigenvalue trace perturbation estimate bounding `sinThetaFrob P PStar`
between the normalized residual and `√(η / δ)`. -/
theorem lm_maxtrace_proj {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {P PStar : Matrix (Fin n) (Fin k) ℂ}
    (hPstar : IsTopEigenspaceBasis hH PStar) (hP : P.IsUnitaryCols)
    (hgap : 0 < hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k - 1, by omega⟩) -
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k, hk₂⟩)) :
    let lamMax := hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
    let lamMin := hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
    let δ := hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k - 1, by omega⟩) -
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k, hk₂⟩)
    let η := RCLike.re (PStarᴴ * H * PStar).trace - RCLike.re (Pᴴ * H * P).trace
    ‖H * P - P * (Pᴴ * H * P)‖ / (lamMax - lamMin) ≤ sinThetaFrob P PStar ∧
      sinThetaFrob P PStar ≤ √(η / δ) := by
  have hmaxmin : 0 < hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ -
      hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
    have h1 : hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k - 1, by omega⟩) ≤
        hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ :=
      hH.eigenvalues₀_antitone (by rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _)
    have h2 : hH.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ ≤
        hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k, hk₂⟩) :=
      hH.eigenvalues₀_antitone (by rw [Fin.le_iff_val_le_val]; simp; omega)
    linarith
  exact ⟨maxtrace_proj_lower_div (by omega) hH hP hPstar.isUnitaryCols hPstar.invariant hmaxmin,
    maxtrace_proj_upper_sqrt hk₁ hk₂ hH hPstar hP hgap⟩

end Papers.arxiv_2605_17793

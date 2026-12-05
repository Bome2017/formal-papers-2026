module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Alejandro Varela, "Best
   approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials",
   arXiv:2604.16041, https://arxiv.org/abs/2604.16041. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JointNumericalRange
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hermitian Trace Pairing, Affine Pencils, Extreme Eigenvalues, and Eigenspaces

Supporting spectral and real-pairing infrastructure for `arXiv:2604.16041` (Section 3):
- `hermitianTracePairing`: the real trace inner product on `selfAdjoint (Matrix ι ι ℂ)`.
- `affineMatrix`: affine Hermitian matrix pencils `A₀ + ∑ k, (x k : ℂ) • B k`.
- `maxEigenvalue`, `minEigenvalue`: Rayleigh quotient `sSup`/`sInf` definitions, eigenvalue-list
  identifications (`maxEigenvalue_eq_sup'_eigenvalues`, `minEigenvalue_eq_inf'_eigenvalues`),
  spectral-norm formula `l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue`, and convexity of
  `maxEigenvalue`.
- `maxEigenspace`, `minEigenspace`: maximal and minimal eigenspaces with unit-Rayleigh attainment
  characterizations and mutual orthogonality for nonzero balanced Hermitian matrices.

## Source correspondence

Corresponds to the Section 3 spectral and pairing setup of
`JNR_general_10_unificado.tex`.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2604_16041

/-! ### Hermitian Trace Pairing and Affine Matrix Pencils -/

section HermitianPairingAndAffine

/-- The real trace inner-product pairing on `selfAdjoint (Matrix ι ι ℂ)`. -/
def hermitianTracePairing (ι : Type*) [Fintype ι] :
    selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun U V ↦ (((U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)).trace).re)
    (fun U₁ U₂ V ↦ by
      simp [AddSubgroup.coe_add, add_mul, trace_add])
    (fun r U V ↦ by
      simp [selfAdjoint.val_smul, Complex.real_smul, smul_mul_assoc, trace_smul])
    (fun U V₁ V₂ ↦ by
      simp [AddSubgroup.coe_add, mul_add, trace_add])
    (fun r U V ↦ by
      simp [selfAdjoint.val_smul, Complex.real_smul, mul_smul_comm, trace_smul])

/-- Definitional unfolding of `hermitianTracePairing`. -/
theorem hermitianTracePairing_def {ι : Type*} [Fintype ι] (U V : selfAdjoint (Matrix ι ι ℂ)) :
    hermitianTracePairing ι U V = (((U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)).trace).re := by rfl

@[simp, grind =]
theorem hermitianTracePairing_apply {ι : Type*} [Fintype ι] (U V : selfAdjoint (Matrix ι ι ℂ)) :
    hermitianTracePairing ι U V = (((U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)).trace).re := by rfl

/-- Symmetry of `hermitianTracePairing`. -/
theorem hermitianTracePairing_comm {ι : Type*} [Fintype ι] (U V : selfAdjoint (Matrix ι ι ℂ)) :
    hermitianTracePairing ι U V = hermitianTracePairing ι V U := by
  rw [hermitianTracePairing_apply, hermitianTracePairing_apply, trace_mul_comm]

/-- For self-adjoint `U, V`, the matrix trace `((U : Matrix ι ι ℂ) * V).trace` equals the coerced
real pairing `hermitianTracePairing ι U V`. -/
theorem coe_hermitianTracePairing_eq_trace_mul {ι : Type*} [Fintype ι]
    (U V : selfAdjoint (Matrix ι ι ℂ)) :
    ((hermitianTracePairing ι U V : ℝ) : ℂ) = ((U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)).trace := by
  have hU : (U : Matrix ι ι ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr U.2
  have hV : (V : Matrix ι ι ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr V.2
  have him : (((U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)).trace).im = 0 := by
    have hconj : star (((U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)).trace) =
        ((U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hU.eq, hV.eq, trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl him.symm

/-- Affine Hermitian matrix pencil `A₀ + ∑ k, (x k : ℂ) • B k`. -/
def affineMatrix {ι : Type*} {t : ℕ} (A₀ : Matrix ι ι ℂ) (B : Fin t → Matrix ι ι ℂ)
    (x : Fin t → ℝ) : Matrix ι ι ℂ :=
  A₀ + ∑ k, (x k : ℂ) • B k

/-- Definitional unfolding of `affineMatrix`. -/
theorem affineMatrix_def {ι : Type*} {t : ℕ} (A₀ : Matrix ι ι ℂ) (B : Fin t → Matrix ι ι ℂ)
    (x : Fin t → ℝ) :
    affineMatrix A₀ B x = A₀ + ∑ k, (x k : ℂ) • B k := by rfl

@[simp, grind =]
theorem affineMatrix_zero {ι : Type*} {t : ℕ} (A₀ : Matrix ι ι ℂ) (B : Fin t → Matrix ι ι ℂ) :
    affineMatrix A₀ B 0 = A₀ := by
  simp [affineMatrix_def]

theorem isHermitian_affineMatrix {ι : Type*} {t : ℕ} {A₀ : Matrix ι ι ℂ}
    {B : Fin t → Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian) (hB : ∀ k, (B k).IsHermitian)
    (x : Fin t → ℝ) :
    (affineMatrix A₀ B x).IsHermitian :=
  hA₀.add (isHermitian_sum_ofReal_smul x hB)

theorem affineMatrix_add_smul {ι : Type*} {t : ℕ} (A₀ : Matrix ι ι ℂ) (B : Fin t → Matrix ι ι ℂ)
    (x w : Fin t → ℝ) (s : ℝ) :
    affineMatrix A₀ B (x + s • w) =
      affineMatrix A₀ B x + s • ∑ k, (w k : ℂ) • B k := by
  ext i j
  simp only [affineMatrix_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.real_smul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]

end HermitianPairingAndAffine

/-! ### Extreme Eigenvalues and Eigenspaces -/

section ExtremeEigenvalues

open scoped Matrix.Norms.L2Operator

private lemma unitSphere_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] :
    Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨⟨EuclideanSpace.single i₀ (1 : ℂ), by simp⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Variational largest Rayleigh quotient (maximum eigenvalue for Hermitian matrices). -/
def maxEigenvalue (A : Matrix ι ι ℂ) : ℝ :=
  sSup (Set.range fun v : {v : EuclideanSpace ℂ ι // ‖v‖ = 1} ↦
    (⟪v.1, A.toEuclideanLin v.1⟫_ℂ).re)

/-- Variational smallest Rayleigh quotient (minimum eigenvalue for Hermitian matrices). -/
def minEigenvalue (A : Matrix ι ι ℂ) : ℝ :=
  sInf (Set.range fun v : {v : EuclideanSpace ℂ ι // ‖v‖ = 1} ↦
    (⟪v.1, A.toEuclideanLin v.1⟫_ℂ).re)

/-- Definitional unfolding of `maxEigenvalue`. -/
theorem maxEigenvalue_def (A : Matrix ι ι ℂ) :
    maxEigenvalue A = sSup (Set.range fun v : {v : EuclideanSpace ℂ ι // ‖v‖ = 1} ↦
      (⟪v.1, A.toEuclideanLin v.1⟫_ℂ).re) := by rfl

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def (A : Matrix ι ι ℂ) :
    minEigenvalue A = sInf (Set.range fun v : {v : EuclideanSpace ℂ ι // ‖v‖ = 1} ↦
      (⟪v.1, A.toEuclideanLin v.1⟫_ℂ).re) := by rfl

private lemma abs_re_inner_le_l2_opNorm (A : Matrix ι ι ℂ) {v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) : |(⟪v, A.toEuclideanLin v⟫_ℂ).re| ≤ ‖A‖ := by
  calc |(⟪v, A.toEuclideanLin v⟫_ℂ).re|
      ≤ ‖⟪v, A.toEuclideanLin v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := by
        gcongr
        rw [← l2_opNorm_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm v
    _ = ‖A‖ := by rw [hv, one_mul, mul_one]

private lemma bddAbove_rayleigh (A : Matrix ι ι ℂ) :
    BddAbove (Set.range fun v : {v : EuclideanSpace ℂ ι // ‖v‖ = 1} ↦
      (⟪v.1, A.toEuclideanLin v.1⟫_ℂ).re) := by
  refine ⟨‖A‖, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact (abs_le.mp (abs_re_inner_le_l2_opNorm A v.2)).2

private lemma bddBelow_rayleigh (A : Matrix ι ι ℂ) :
    BddBelow (Set.range fun v : {v : EuclideanSpace ℂ ι // ‖v‖ = 1} ↦
      (⟪v.1, A.toEuclideanLin v.1⟫_ℂ).re) := by
  refine ⟨-‖A‖, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact (abs_le.mp (abs_re_inner_le_l2_opNorm A v.2)).1

theorem le_maxEigenvalue_of_norm_eq_one (A : Matrix ι ι ℂ) {v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) : (⟪v, A.toEuclideanLin v⟫_ℂ).re ≤ maxEigenvalue A :=
  le_csSup (bddAbove_rayleigh A) ⟨⟨v, hv⟩, rfl⟩

theorem minEigenvalue_le_of_norm_eq_one (A : Matrix ι ι ℂ) {v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) : minEigenvalue A ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).re :=
  csInf_le (bddBelow_rayleigh A) ⟨⟨v, hv⟩, rfl⟩

theorem minEigenvalue_le_maxEigenvalue [Nonempty ι] (A : Matrix ι ι ℂ) :
    minEigenvalue A ≤ maxEigenvalue A := by
  obtain ⟨⟨v, hv⟩⟩ := unitSphere_nonempty (ι := ι)
  exact (minEigenvalue_le_of_norm_eq_one A hv).trans (le_maxEigenvalue_of_norm_eq_one A hv)

/-- `minEigenvalue A = -maxEigenvalue (-A)`. -/
theorem minEigenvalue_eq_neg_maxEigenvalue_neg [Nonempty ι] (A : Matrix ι ι ℂ) :
    minEigenvalue A = -maxEigenvalue (-A) := by
  have : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} := unitSphere_nonempty
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    change (⟪v, (-A).toEuclideanLin v⟫_ℂ).re ≤ -minEigenvalue A
    rw [map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re, neg_le_neg_iff]
    exact minEigenvalue_le_of_norm_eq_one A hv
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    rw [neg_le]
    have hle := le_maxEigenvalue_of_norm_eq_one (-A) hv
    rwa [map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re] at hle

/-- `maxEigenvalue A = -minEigenvalue (-A)`. -/
theorem maxEigenvalue_eq_neg_minEigenvalue_neg [Nonempty ι] (A : Matrix ι ι ℂ) :
    maxEigenvalue A = -minEigenvalue (-A) := by
  have h := minEigenvalue_eq_neg_maxEigenvalue_neg (-A)
  rw [neg_neg] at h
  linarith

private lemma re_inner_hermitian_eigenvectorBasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℂ ι) :
    (⟪v, A.toEuclideanLin v⟫_ℂ).re =
      ∑ j, hA.eigenvalues j * ‖hA.eigenvectorBasis.repr v j‖ ^ 2 := by
  have hv : v = ∑ j, hA.eigenvectorBasis.repr v j • hA.eigenvectorBasis j :=
    (hA.eigenvectorBasis.sum_repr v).symm
  have hAv : A.toEuclideanLin v =
      ∑ j, (hA.eigenvectorBasis.repr v j * (hA.eigenvalues j : ℂ)) • hA.eigenvectorBasis j := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hA j, smul_smul]
    rfl
  have hinner : ⟪v, A.toEuclideanLin v⟫_ℂ =
      ∑ j, (hA.eigenvalues j : ℂ) * (‖hA.eigenvectorBasis.repr v j‖ ^ 2 : ℂ) := by
    rw [hAv]
    nth_rw 1 [hv]
    rw [hA.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Complex.conj_mul', mul_comm]
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For a Hermitian matrix `A` on a nonempty index type, `maxEigenvalue A` equals
`Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues`. -/
theorem maxEigenvalue_eq_sup'_eigenvalues [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    maxEigenvalue A = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
  have : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} := unitSphere_nonempty
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rintro _ ⟨⟨v, hv⟩, rfl⟩
    change (⟪v, A.toEuclideanLin v⟫_ℂ).re ≤ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues
    rw [re_inner_hermitian_eigenvectorBasis hA v]
    have hsum : ∑ j, ‖hA.eigenvectorBasis.repr v j‖ ^ 2 = 1 := by
      have h := hA.eigenvectorBasis.sum_sq_norm_inner_right v
      simp only [OrthonormalBasis.repr_apply_apply] at h ⊢
      rw [h, hv, one_pow]
    calc ∑ j, hA.eigenvalues j * ‖hA.eigenvectorBasis.repr v j‖ ^ 2
        ≤ ∑ j, Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues *
            ‖hA.eigenvectorBasis.repr v j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' _ (Finset.mem_univ j)) (sq_nonneg _)
      _ = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
          rw [← Finset.mul_sum, hsum, mul_one]
  · have hval : (⟪hA.eigenvectorBasis i, A.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ).re =
        hA.eigenvalues i := by
      rw [Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hA i, inner_smul_right,
        hA.eigenvectorBasis.inner_eq_one i, mul_one]
      exact Complex.ofReal_re _
    exact hval ▸ le_maxEigenvalue_of_norm_eq_one A (hA.eigenvectorBasis.norm_eq_one i)

/-- For a Hermitian matrix `A` on a nonempty index type, `minEigenvalue A` equals
`Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues`. -/
theorem minEigenvalue_eq_inf'_eigenvalues [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    minEigenvalue A = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues := by
  have : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} := unitSphere_nonempty
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ ?_)
    (le_csInf (Set.range_nonempty _) ?_)
  · have hval : (⟪hA.eigenvectorBasis i, A.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ).re =
        hA.eigenvalues i := by
      rw [Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hA i, inner_smul_right,
        hA.eigenvectorBasis.inner_eq_one i, mul_one]
      exact Complex.ofReal_re _
    exact hval ▸ minEigenvalue_le_of_norm_eq_one A (hA.eigenvectorBasis.norm_eq_one i)
  · rintro _ ⟨⟨v, hv⟩, rfl⟩
    change Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).re
    rw [re_inner_hermitian_eigenvectorBasis hA v]
    have hsum : ∑ j, ‖hA.eigenvectorBasis.repr v j‖ ^ 2 = 1 := by
      have h := hA.eigenvectorBasis.sum_sq_norm_inner_right v
      simp only [OrthonormalBasis.repr_apply_apply] at h ⊢
      rw [h, hv, one_pow]
    calc Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues
        = ∑ j, Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues *
            ‖hA.eigenvectorBasis.repr v j‖ ^ 2 := by
          rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ j, hA.eigenvalues j * ‖hA.eigenvectorBasis.repr v j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)

/-- For a Hermitian matrix `A` on a nonempty index type,
`‖A‖ = max (maxEigenvalue A) (-minEigenvalue A)`. -/
theorem l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    ‖A‖ = max (maxEigenvalue A) (-minEigenvalue A) := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hA, maxEigenvalue_eq_sup'_eigenvalues hA,
    minEigenvalue_eq_inf'_eigenvalues hA]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg ?_).2 fun i ↦ ?_
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      have h1 : Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues ≤ hA.eigenvalues i₀ :=
        Finset.inf'_le _ (Finset.mem_univ i₀)
      have h2 : hA.eigenvalues i₀ ≤ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues :=
        Finset.le_sup' _ (Finset.mem_univ i₀)
      linarith [le_max_left (Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues)
          (-Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues),
        le_max_right (Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues)
          (-Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues)]
    · rw [Real.norm_eq_abs, abs_le]
      have hmin : Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues ≤ hA.eigenvalues i :=
        Finset.inf'_le _ (Finset.mem_univ i)
      have hmax : hA.eigenvalues i ≤ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues :=
        Finset.le_sup' _ (Finset.mem_univ i)
      have hl : Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues ≤
          max (Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues)
            (-Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues) := le_max_left _ _
      have hr : -Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues ≤
          max (Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues)
            (-Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues) := le_max_right _ _
      exact ⟨by linarith, by linarith⟩
  · refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i)
    · rw [neg_le]
      refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have := (neg_le_abs (hA.eigenvalues i)).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i)
      linarith

/-- Convexity of `maxEigenvalue` on `Matrix ι ι ℂ` over `ℝ`. -/
theorem convexOn_maxEigenvalue [Nonempty ι] :
    ConvexOn ℝ (Set.univ : Set (Matrix ι ι ℂ)) maxEigenvalue := by
  have : Nonempty {v : EuclideanSpace ℂ ι // ‖v‖ = 1} := unitSphere_nonempty
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  change (⟪v, (a • A + b • B).toEuclideanLin v⟫_ℂ).re ≤ a • maxEigenvalue A + b • maxEigenvalue B
  have hlin : (⟪v, (a • A + b • B).toEuclideanLin v⟫_ℂ).re =
      a * (⟪v, A.toEuclideanLin v⟫_ℂ).re + b * (⟪v, B.toEuclideanLin v⟫_ℂ).re := by
    rw [← IsScalarTower.algebraMap_smul ℂ a A, ← IsScalarTower.algebraMap_smul ℂ b B,
      map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
    simp
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_maxEigenvalue_of_norm_eq_one A hv) ha)
    (mul_le_mul_of_nonneg_left (le_maxEigenvalue_of_norm_eq_one B hv) hb)

/-- Convexity of `maxEigenvalue` restricted to `selfAdjoint (Matrix ι ι ℂ)`. -/
theorem convexOn_maxEigenvalue_selfAdjoint [Nonempty ι] :
    ConvexOn ℝ (Set.univ : Set (selfAdjoint (Matrix ι ι ℂ)))
      (fun A ↦ maxEigenvalue (A : Matrix ι ι ℂ)) :=
  ⟨convex_univ, fun A _ B _ _ _ ha hb hab ↦
    convexOn_maxEigenvalue.2 (Set.mem_univ (A : Matrix ι ι ℂ))
      (Set.mem_univ (B : Matrix ι ι ℂ)) ha hb hab⟩

/-- Convexity of `x ↦ maxEigenvalue (affineMatrix A₀ B x)` on `Fin t → ℝ`. -/
theorem convexOn_maxEigenvalue_affineMatrix [Nonempty ι] {t : ℕ}
    (A₀ : Matrix ι ι ℂ) (B : Fin t → Matrix ι ι ℂ) :
    ConvexOn ℝ (Set.univ : Set (Fin t → ℝ)) (fun x ↦ maxEigenvalue (affineMatrix A₀ B x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : affineMatrix A₀ B (a • x + b • y) =
      a • affineMatrix A₀ B x + b • affineMatrix A₀ B y := by
    ext i j
    simp only [affineMatrix_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.real_smul, add_mul, Finset.sum_add_distrib]
    have hA₀ : A₀ i j = (a : ℂ) * A₀ i j + (b : ℂ) * A₀ i j := by
      rw [← add_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
    have hsa : ∑ k, (a : ℂ) * (x k : ℂ) * B k i j =
        (a : ℂ) * ∑ k, (x k : ℂ) * B k i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsb : ∑ k, (b : ℂ) * (y k : ℂ) * B k i j =
        (b : ℂ) * ∑ k, (y k : ℂ) * B k i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsa, hsb]
    conv_lhs => arg 1; rw [hA₀]
    ring
  change maxEigenvalue (affineMatrix A₀ B (a • x + b • y)) ≤
    a • maxEigenvalue (affineMatrix A₀ B x) + b • maxEigenvalue (affineMatrix A₀ B y)
  rw [haff]
  exact convexOn_maxEigenvalue.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- The eigenspace corresponding to `maxEigenvalue A`. -/
def maxEigenspace (A : Matrix ι ι ℂ) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  Module.End.eigenspace A.toEuclideanLin (maxEigenvalue A : ℂ)

/-- The eigenspace corresponding to `minEigenvalue A`. -/
def minEigenspace (A : Matrix ι ι ℂ) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  Module.End.eigenspace A.toEuclideanLin (minEigenvalue A : ℂ)

/-- Definitional unfolding of `maxEigenspace`. -/
theorem maxEigenspace_def (A : Matrix ι ι ℂ) :
    maxEigenspace A = Module.End.eigenspace A.toEuclideanLin (maxEigenvalue A : ℂ) := by rfl

/-- Definitional unfolding of `minEigenspace`. -/
theorem minEigenspace_def (A : Matrix ι ι ℂ) :
    minEigenspace A = Module.End.eigenspace A.toEuclideanLin (minEigenvalue A : ℂ) := by rfl

@[simp, grind =]
theorem mem_maxEigenspace_iff {A : Matrix ι ι ℂ} {v : EuclideanSpace ℂ ι} :
    v ∈ maxEigenspace A ↔ A.toEuclideanLin v = (maxEigenvalue A : ℂ) • v :=
  Module.End.mem_eigenspace_iff

@[simp, grind =]
theorem mem_minEigenspace_iff {A : Matrix ι ι ℂ} {v : EuclideanSpace ℂ ι} :
    v ∈ minEigenspace A ↔ A.toEuclideanLin v = (minEigenvalue A : ℂ) • v :=
  Module.End.mem_eigenspace_iff

/-- A unit vector attains the maximum Rayleigh quotient of a Hermitian matrix iff it belongs to
`maxEigenspace A`. -/
theorem re_inner_eq_maxEigenvalue_iff_mem_maxEigenspace [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    (⟪v, A.toEuclideanLin v⟫_ℂ).re = maxEigenvalue A ↔ v ∈ maxEigenspace A := by
  rw [mem_maxEigenspace_iff]
  constructor
  · intro hre
    have hsum : ∑ j, ‖hA.eigenvectorBasis.repr v j‖ ^ 2 = 1 := by
      have h := hA.eigenvectorBasis.sum_sq_norm_inner_right v
      simp only [OrthonormalBasis.repr_apply_apply] at h ⊢
      rw [h, hv, one_pow]
    have hdiff : ∑ j, (maxEigenvalue A - hA.eigenvalues j) *
        ‖hA.eigenvectorBasis.repr v j‖ ^ 2 = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
      rw [← re_inner_hermitian_eigenvectorBasis hA v, hre, sub_self]
    have hterm_nonneg : ∀ j ∈ Finset.univ,
        0 ≤ (maxEigenvalue A - hA.eigenvalues j) *
          ‖hA.eigenvectorBasis.repr v j‖ ^ 2 := fun j _ ↦ by
      refine mul_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
      rw [maxEigenvalue_eq_sup'_eigenvalues hA]
      exact Finset.le_sup' _ (Finset.mem_univ j)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff
    have hv_exp : v = ∑ j, hA.eigenvectorBasis.repr v j • hA.eigenvectorBasis j :=
      (hA.eigenvectorBasis.sum_repr v).symm
    conv_lhs => rw [hv_exp]
    conv_rhs => rw [hv_exp]
    simp only [map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hA j, smul_smul, smul_smul]
    rcases mul_eq_zero.mp (hzero j (Finset.mem_univ j)) with hlam | hcoeff
    · rw [sub_eq_zero.mp hlam, mul_comm]; rfl
    · have hc0 : hA.eigenvectorBasis.repr v j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hcoeff)
      simp [hc0]
  · intro hAv
    rw [hAv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp

/-- A unit vector attains the minimum Rayleigh quotient of a Hermitian matrix iff it belongs to
`minEigenspace A`. -/
theorem re_inner_eq_minEigenvalue_iff_mem_minEigenspace [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    (⟪v, A.toEuclideanLin v⟫_ℂ).re = minEigenvalue A ↔ v ∈ minEigenspace A := by
  have hneg := re_inner_eq_maxEigenvalue_iff_mem_maxEigenspace hA.neg hv
  rw [mem_maxEigenspace_iff] at hneg
  rw [mem_minEigenspace_iff, minEigenvalue_eq_neg_maxEigenvalue_neg]
  simp only [map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re,
    Complex.ofReal_neg, neg_smul] at hneg ⊢
  constructor
  · intro hre
    have h := neg_eq_iff_eq_neg.mp (hneg.mp (by linarith))
    simpa [neg_neg] using h
  · intro hAv
    have h := hneg.mpr (by rw [hAv, neg_neg])
    linarith

/-- When `A` is nonzero Hermitian with `maxEigenvalue A = -minEigenvalue A`, the eigenspaces
`maxEigenspace A` and `minEigenspace A` are orthogonal. -/
theorem maxEigenspace_orthogonal_minEigenspace [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0) (hbal : maxEigenvalue A = -minEigenvalue A) :
    maxEigenspace A ⟂ minEigenspace A := by
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hmax_pos : 0 < maxEigenvalue A := by
    have hnorm := l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hA
    rw [← hbal, max_self] at hnorm
    linarith
  have hne : (maxEigenvalue A : ℂ) ≠ (minEigenvalue A : ℂ) := by
    intro heq
    have hR : maxEigenvalue A = minEigenvalue A := Complex.ofReal_injective heq
    linarith
  intro u hu v hv
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces hne.symm
    ⟨v, hv⟩ ⟨u, hu⟩

/-- Vector-level orthogonality between `maxEigenspace A` and `minEigenspace A`. -/
theorem inner_eq_zero_of_mem_maxEigenspace_of_mem_minEigenspace [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0)
    (hbal : maxEigenvalue A = -minEigenvalue A)
    {u v : EuclideanSpace ℂ ι} (hu : u ∈ maxEigenspace A) (hv : v ∈ minEigenspace A) :
    ⟪u, v⟫_ℂ = 0 :=
  (maxEigenspace_orthogonal_minEigenspace hA hAne hbal).inner_eq hu hv

end ExtremeEigenvalues

end Papers.arxiv_2604_16041

end

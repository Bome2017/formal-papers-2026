module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product

/-!
# Core Quantum Estimation Definitions and Section 2 Preliminaries

This module provides the foundational definitions and Section 2 preliminaries for the
formalization of *Fidelity Estimation to a Known Quantum State Is Nearly Quadratic in the
Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo).

## Main definitions

* `tensorPowVec`, `tensorPowMatrix`: `n`-copy tensor powers of pure state vectors and matrices.
* `matrixVec`, `normalizedVec`: column vectorization (`eq:vec-convention`) and normalized
  bipartite purification `|ψ_G⟩ = vec(G) / ‖G‖_F` (`eq:psi-G`).
* `tvDist`, `hellingerAffinity`: total variation distance and Hellinger affinity for finite
  distributions.
* `QuantumEstimator`, `FidelityEstSucceedsOn`, `FidelityEstSucceeds`,
  `fidelitySampleComplexity`: collective quantum measurement estimators on `n` copies and the
  sample complexity `S(r, ε)` in `ℕ∞`.

## Main results

* `tvDist_le_sqrt_one_sub_hellingerAffinity_sq`: Hellinger-to-TV inequality (`eq:tv-affinity`).
* `matrixVec_mul_conjTranspose`: equivariance of column vectorization (`eq:vec-convention`).
* `traceNorm_sum_sigma_isometry_conj`, `traceNorm_sum_orthogonal_proj`: orthogonal block trace
  norm additivity (`eq:block-trace-norm`).
* `two_prior_lower_bound`, `two_prior_binary_lower_bound`: the two-prior principle (`lem:bayes`)
  via Helstrom's theorem.
* `gaussian_concentration_real`, `gaussian_concentration_complex`,
  `gaussian_concentration_ginibre`: Lipschitz Gaussian concentration (`lem:gaussian-concentration`)
  for real, complex, and complex Ginibre standard Gaussians.
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

/-! ### Tensor powers of vectors and matrices -/

section TensorPowers

variable {ι κ : Type*}

/-- The `n`-fold tensor power of a complex vector `ψ ∈ ℂ^ι`, indexed by `Fin n → ι`. -/
noncomputable def tensorPowVec (ψ : EuclideanSpace ℂ ι) (n : ℕ) :
    EuclideanSpace ℂ (Fin n → ι) :=
  WithLp.toLp 2 (fun f : Fin n → ι ↦ ∏ k : Fin n, ψ.ofLp (f k))

/-- The `n`-fold Kronecker tensor power of a square matrix `A : Matrix ι ι ℂ`, indexed by
`Fin n → ι`. -/
def tensorPowMatrix (A : Matrix ι ι ℂ) (n : ℕ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun f g ↦ ∏ k : Fin n, A (f k) (g k)

theorem tensorPowVec_apply (ψ : EuclideanSpace ℂ ι) (n : ℕ) (f : Fin n → ι) :
    (tensorPowVec ψ n).ofLp f = ∏ k : Fin n, ψ.ofLp (f k) := by
  unfold tensorPowVec; rfl

theorem tensorPowMatrix_apply (A : Matrix ι ι ℂ) (n : ℕ) (f g : Fin n → ι) :
    tensorPowMatrix A n f g = ∏ k : Fin n, A (f k) (g k) := by
  unfold tensorPowMatrix; rfl

theorem tensorPowMatrix_zero (A : Matrix ι ι ℂ) :
    tensorPowMatrix A 0 = 1 := by
  ext f g
  have hfg : f = g := Subsingleton.elim f g
  subst hfg
  simp [tensorPowMatrix_apply]

theorem tensorPowMatrix_one [DecidableEq ι] (n : ℕ) :
    tensorPowMatrix (1 : Matrix ι ι ℂ) n = 1 := by
  classical
  ext f g
  simp only [tensorPowMatrix_apply, Matrix.one_apply]
  by_cases h : f = g
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, f k ≠ g k := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem tensorPowMatrix_conjTranspose (A : Matrix ι ι ℂ) (n : ℕ) :
    (tensorPowMatrix A n)ᴴ = tensorPowMatrix Aᴴ n := by
  ext f g
  simp [Matrix.conjTranspose_apply, tensorPowMatrix_apply]

theorem tensorPowMatrix_smul (c : ℂ) (A : Matrix ι ι ℂ) (n : ℕ) :
    tensorPowMatrix (c • A) n = (c ^ n) • tensorPowMatrix A n := by
  ext f g
  simp [tensorPowMatrix_apply, Finset.prod_mul_distrib]

theorem tensorPowMatrix_mul [Fintype ι] (A B : Matrix ι ι ℂ) (n : ℕ) :
    tensorPowMatrix (A * B) n = tensorPowMatrix A n * tensorPowMatrix B n := by
  ext f g
  simp only [tensorPowMatrix_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun k h ↦ A (f k) h * B h (g k))]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.prod_mul_distrib]

theorem tensorPowMatrix_trace [Fintype ι] (A : Matrix ι ι ℂ) (n : ℕ) :
    (tensorPowMatrix A n).trace = A.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag, tensorPowMatrix_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : ι) ↦ A i i)]
  simp

theorem pureState_tensorPowVec (ψ : EuclideanSpace ℂ ι) (n : ℕ) :
    pureState (tensorPowVec ψ n) = tensorPowMatrix (pureState ψ) n := by
  ext f g
  simp [pureState_apply, tensorPowVec_apply, tensorPowMatrix_apply, Finset.prod_mul_distrib]

theorem norm_tensorPowVec_sq [Fintype ι] (ψ : EuclideanSpace ℂ ι) (n : ℕ) :
    ‖tensorPowVec ψ n‖ ^ 2 = (‖ψ‖ ^ 2) ^ n := by
  have h1 := trace_pureState (tensorPowVec ψ n)
  have h2 := trace_pureState ψ
  rw [pureState_tensorPowVec, tensorPowMatrix_trace, h2] at h1
  exact_mod_cast h1.symm

theorem norm_tensorPowVec [Fintype ι] (ψ : EuclideanSpace ℂ ι) (n : ℕ) :
    ‖tensorPowVec ψ n‖ = ‖ψ‖ ^ n := by
  have hsq : ‖tensorPowVec ψ n‖ ^ 2 = (‖ψ‖ ^ n) ^ 2 := by
    rw [norm_tensorPowVec_sq, ← pow_mul, mul_comm 2 n, pow_mul]
  nlinarith [norm_nonneg (tensorPowVec ψ n), pow_nonneg (norm_nonneg ψ) n]

theorem tensorPowVec_smul (c : ℂ) (ψ : EuclideanSpace ℂ ι) (n : ℕ) :
    tensorPowVec (c • ψ) n = (c ^ n) • tensorPowVec ψ n := by
  ext f
  simp [tensorPowVec_apply, Finset.prod_mul_distrib]

theorem posSemidef_tensorPowMatrix [Finite ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (n : ℕ) : (tensorPowMatrix A n).PosSemidef := by
  have := Fintype.ofFinite ι
  classical
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hH : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hfac : tensorPowMatrix A n =
      (tensorPowMatrix (CFC.sqrt A) n)ᴴ * tensorPowMatrix (CFC.sqrt A) n := by
    rw [tensorPowMatrix_conjTranspose, hH, ← tensorPowMatrix_mul, hsq]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem isDensityMatrix_tensorPowMatrix [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (n : ℕ) : IsDensityMatrix (tensorPowMatrix ρ n) where
  posSemidef := posSemidef_tensorPowMatrix hρ.posSemidef n
  trace_eq_one := by rw [tensorPowMatrix_trace, hρ.trace_eq_one, one_pow]

/-- Equivalence splitting an `n`-tuple of pairs into a pair of `n`-tuples. -/
def piProdEquiv (n : ℕ) (ι κ : Type*) : (Fin n → ι × κ) ≃ (Fin n → ι) × (Fin n → κ) where
  toFun f := (fun k ↦ (f k).1, fun k ↦ (f k).2)
  invFun p k := (p.1 k, p.2 k)
  left_inv f := by ext k <;> rfl
  right_inv p := by ext k <;> rfl

theorem piProdEquiv_apply (n : ℕ) (ι κ : Type*) (f : Fin n → ι × κ) :
    piProdEquiv n ι κ f = (fun k ↦ (f k).1, fun k ↦ (f k).2) := by
  unfold piProdEquiv; rfl

theorem piProdEquiv_symm_apply (n : ℕ) (ι κ : Type*)
    (p : (Fin n → ι) × (Fin n → κ)) (k : Fin n) :
    (piProdEquiv n ι κ).symm p k = (p.1 k, p.2 k) := by
  unfold piProdEquiv; rfl

theorem partialTraceRight_reindex_tensorPowMatrix [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (n : ℕ) :
    partialTraceRight ((tensorPowMatrix ρ n).submatrix
        (piProdEquiv n ι κ).symm (piProdEquiv n ι κ).symm) =
      tensorPowMatrix (partialTraceRight ρ) n := by
  ext f g
  simp only [partialTraceRight_apply, Matrix.submatrix_apply, tensorPowMatrix_apply, piProdEquiv,
    Equiv.coe_fn_symm_mk]
  rw [Fintype.prod_sum (fun k c ↦ ρ (f k, c) (g k, c))]

/-- Equivalence splitting `Fin m → ι` into the first `k` coordinates and the remaining `m - k`
coordinates when `k ≤ m`. -/
def piSplitEquiv {k m : ℕ} (hkm : k ≤ m) (ι : Type*) :
    (Fin m → ι) ≃ (Fin k → ι) × (Fin (m - k) → ι) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hkm).symm) (Equiv.refl ι)).trans
    ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl ι)).trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (m - k)) ι))

theorem partialTraceRight_reindex_tensorPowMatrix_split [Fintype ι] {k m : ℕ} (hkm : k ≤ m)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.trace = 1) :
    partialTraceRight ((tensorPowMatrix ρ m).submatrix
        (piSplitEquiv hkm ι).symm (piSplitEquiv hkm ι).symm) =
      tensorPowMatrix ρ k := by
  ext f g
  simp only [partialTraceRight_apply, Matrix.submatrix_apply, tensorPowMatrix_apply]
  have hprod (c : Fin (m - k) → ι) :
      (∏ j : Fin m, ρ ((piSplitEquiv hkm ι).symm (f, c) j)
        ((piSplitEquiv hkm ι).symm (g, c) j)) =
      (∏ j : Fin k, ρ (f j) (g j)) * (∏ j : Fin (m - k), ρ (c j) (c j)) := by
    have h1 := Equiv.prod_comp (finCongr (Nat.add_sub_of_le hkm))
      (fun j : Fin m ↦ ρ ((piSplitEquiv hkm ι).symm (f, c) j)
        ((piSplitEquiv hkm ι).symm (g, c) j))
    rw [← h1]
    have h2 := Equiv.prod_comp finSumFinEquiv
      (fun j : Fin (k + (m - k)) ↦
        ρ ((piSplitEquiv hkm ι).symm (f, c) (finCongr (Nat.add_sub_of_le hkm) j))
          ((piSplitEquiv hkm ι).symm (g, c) (finCongr (Nat.add_sub_of_le hkm) j)))
    rw [← h2, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [piSplitEquiv]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [piSplitEquiv]
  simp_rw [hprod, ← Finset.mul_sum]
  have hsum : (∑ c : Fin (m - k) → ι, ∏ j : Fin (m - k), ρ (c j) (c j)) = 1 := by
    have := tensorPowMatrix_trace ρ (m - k)
    rw [hρ, one_pow] at this
    simpa [Matrix.trace, Matrix.diag, tensorPowMatrix_apply] using this
  rw [hsum, mul_one]

theorem traceDistance_submatrix_equiv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (A B : Matrix ι ι ℂ) :
    traceDistance (A.submatrix e e) (B.submatrix e e) = traceDistance A B := by
  let U : Matrix κ ι ℂ := Matrix.of fun k i ↦ if e k = i then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, U]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro k _ hk
      have hne : e k ≠ i := fun h ↦ hk (e.injective (by simpa using h))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub (M : Matrix ι ι ℂ) : M.submatrix e e = U * M * Uᴴ := by
    ext k l
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, U]
    rw [Finset.sum_eq_single (e l)]
    · rw [Finset.sum_eq_single (e k)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsub A, hsub B, ← Cslib.Quantum.densityConj_apply, ← Cslib.Quantum.densityConj_apply]
  exact traceDistance_densityConj hU A B

theorem traceDistance_partialTrace_tail_le [Fintype ι] [DecidableEq ι] {k m : ℕ} (hkm : k ≤ m)
    (A B : Matrix (Fin m → ι) (Fin m → ι) ℂ) :
    traceDistance
      (partialTraceRight (A.submatrix (piSplitEquiv hkm ι).symm (piSplitEquiv hkm ι).symm))
      (partialTraceRight (B.submatrix (piSplitEquiv hkm ι).symm (piSplitEquiv hkm ι).symm)) ≤
    traceDistance A B := by
  calc
    traceDistance
        (partialTraceRight (A.submatrix (piSplitEquiv hkm ι).symm (piSplitEquiv hkm ι).symm))
        (partialTraceRight (B.submatrix (piSplitEquiv hkm ι).symm (piSplitEquiv hkm ι).symm))
      ≤ traceDistance
          (A.submatrix (piSplitEquiv hkm ι).symm (piSplitEquiv hkm ι).symm)
          (B.submatrix (piSplitEquiv hkm ι).symm (piSplitEquiv hkm ι).symm) :=
        traceDistance_partialTraceRight_le _ _
    _ = traceDistance A B := traceDistance_submatrix_equiv (piSplitEquiv hkm ι).symm A B

theorem traceDistance_partialTraceRight_piProd_le [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (n : ℕ) (A B : Matrix (Fin n → ι × κ) (Fin n → ι × κ) ℂ) :
    traceDistance
      (partialTraceRight (A.submatrix (piProdEquiv n ι κ).symm (piProdEquiv n ι κ).symm))
      (partialTraceRight (B.submatrix (piProdEquiv n ι κ).symm (piProdEquiv n ι κ).symm)) ≤
    traceDistance A B := by
  calc
    traceDistance
        (partialTraceRight (A.submatrix (piProdEquiv n ι κ).symm (piProdEquiv n ι κ).symm))
        (partialTraceRight (B.submatrix (piProdEquiv n ι κ).symm (piProdEquiv n ι κ).symm))
      ≤ traceDistance
          (A.submatrix (piProdEquiv n ι κ).symm (piProdEquiv n ι κ).symm)
          (B.submatrix (piProdEquiv n ι κ).symm (piProdEquiv n ι κ).symm) :=
        traceDistance_partialTraceRight_le _ _
    _ = traceDistance A B := traceDistance_submatrix_equiv (piProdEquiv n ι κ).symm A B

end TensorPowers

/-! ### Column vectorization (`eq:vec-convention`) and normalized purifications (`eq:psi-G`) -/

section Vectorization

variable {ι κ : Type*}

/-- Column vectorization `vec(G) = ∑_{i, j} G_{ij} |i⟩ |j⟩` (`eq:vec-convention`). -/
noncomputable def matrixVec (G : Matrix ι κ ℂ) : EuclideanSpace ℂ (ι × κ) :=
  WithLp.toLp 2 (fun p : ι × κ ↦ G p.1 p.2)

theorem matrixVec_apply (G : Matrix ι κ ℂ) (i : ι) (j : κ) :
    (matrixVec G).ofLp (i, j) = G i j := by
  unfold matrixVec; rfl

theorem matrixVec_zero : matrixVec (0 : Matrix ι κ ℂ) = 0 := by
  ext ⟨i, j⟩; simp [matrixVec_apply]

theorem matrixVec_add (A B : Matrix ι κ ℂ) :
    matrixVec (A + B) = matrixVec A + matrixVec B := by
  ext ⟨i, j⟩; simp [matrixVec_apply]

theorem matrixVec_sub (A B : Matrix ι κ ℂ) :
    matrixVec (A - B) = matrixVec A - matrixVec B := by
  ext ⟨i, j⟩; simp [matrixVec_apply]

theorem matrixVec_smul (c : ℂ) (G : Matrix ι κ ℂ) :
    matrixVec (c • G) = c • matrixVec G := by
  ext ⟨i, j⟩; simp [matrixVec_apply]

theorem matrixVec_eq_zero_iff (G : Matrix ι κ ℂ) :
    matrixVec G = 0 ↔ G = 0 := by
  constructor
  · intro h
    ext i j
    have := congrArg (fun v : EuclideanSpace ℂ (ι × κ) ↦ v.ofLp (i, j)) h
    simpa [matrixVec_apply] using this
  · rintro rfl; exact matrixVec_zero

theorem coefficients_matrixVec (G : Matrix ι κ ℂ) :
    Cslib.Quantum.coefficients (matrixVec G) = G := by
  ext i j; rfl

theorem partialTraceRight_pureState_matrixVec [Fintype κ] (G : Matrix ι κ ℂ) :
    partialTraceRight (pureState (matrixVec G)) = G * Gᴴ := by
  rw [partialTraceRight_pureState_eq_coefficients, coefficients_matrixVec]

theorem norm_matrixVec_sq [Fintype ι] [Fintype κ] (G : Matrix ι κ ℂ) :
    ‖matrixVec G‖ ^ 2 = ∑ i, ∑ j, ‖G i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

theorem norm_matrixVec_sq_eq_trace [Fintype ι] [Fintype κ] (G : Matrix ι κ ℂ) :
    ‖matrixVec G‖ ^ 2 = (G * Gᴴ).trace.re := by
  rw [norm_matrixVec_sq]
  simpa [RCLike.re_to_complex] using (Matrix.re_trace_mul_conjTranspose_self G).symm

@[fun_prop]
theorem continuous_matrixVec [Finite ι] [Finite κ] :
    Continuous (matrixVec (ι := ι) (κ := κ)) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  change Continuous (fun G : Matrix ι κ ℂ ↦ WithLp.toLp 2 (fun p : ι × κ ↦ G p.1 p.2))
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))

/-- Equivariance of column vectorization: `vec(U G V^*) = (U ⊗ V̄) vec(G)` (`eq:vec-convention`). -/
theorem matrixVec_mul_conjTranspose [Fintype ι] [Fintype κ]
    (U : Matrix ι ι ℂ) (G : Matrix ι κ ℂ) (V : Matrix κ κ ℂ) :
    matrixVec (U * G * Vᴴ) =
      WithLp.toLp 2 ((U ⊗ₖ V.map star) *ᵥ (matrixVec G).ofLp) := by
  ext ⟨i, j⟩
  simp only [matrixVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Matrix.kroneckerMap_apply, Matrix.map_apply, Fintype.sum_prod_type]
  trans ∑ a, ∑ b, U i a * G a b * star (V j b)
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring

/-- The normalized bipartite pure state `|ψ_G⟩ = vec(G) / ‖G‖_F` (`eq:psi-G`). -/
noncomputable def normalizedVec [Fintype ι] [Fintype κ] (G : Matrix ι κ ℂ) :
    EuclideanSpace ℂ (ι × κ) :=
  ((‖matrixVec G‖⁻¹ : ℝ) : ℂ) • matrixVec G

theorem normalizedVec_apply [Fintype ι] [Fintype κ] (G : Matrix ι κ ℂ) (i : ι) (j : κ) :
    (normalizedVec G).ofLp (i, j) = ((‖matrixVec G‖⁻¹ : ℝ) : ℂ) * G i j := by
  unfold normalizedVec matrixVec; rfl

@[fun_prop]
theorem measurable_normalizedVec [Fintype ι] [Fintype κ] :
    Measurable (normalizedVec (ι := ι) (κ := κ)) := by
  unfold normalizedVec
  have h1 : Measurable (fun v : EuclideanSpace ℂ (ι × κ) ↦ ((‖v‖⁻¹ : ℝ) : ℂ) • v) :=
    (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable.inv).smul measurable_id
  exact h1.comp (continuous_matrixVec (ι := ι) (κ := κ)).measurable

theorem norm_normalizedVec [Fintype ι] [Fintype κ] {G : Matrix ι κ ℂ} (hG : G ≠ 0) :
    ‖normalizedVec G‖ = 1 := by
  have hne : ‖matrixVec G‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, matrixVec_eq_zero_iff]; exact hG
  rw [normalizedVec, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]

theorem normalizedVec_phase_smul [Fintype ι] [Fintype κ] {c : ℂ} (hc : ‖c‖ = 1)
    (G : Matrix ι κ ℂ) :
    normalizedVec (c • G) = c • normalizedVec G := by
  simp only [normalizedVec, matrixVec_smul, norm_smul, hc, one_mul, smul_smul]
  rw [mul_comm]

theorem pureState_normalizedVec_eq_smul [Fintype ι] [Fintype κ] (G : Matrix ι κ ℂ) :
    pureState (normalizedVec G) =
      (((‖matrixVec G‖ ^ 2)⁻¹ : ℝ) : ℂ) • pureState (matrixVec G) := by
  ext p q
  simp only [normalizedVec, pureState_apply, PiLp.smul_apply, smul_eq_mul, map_mul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply]
  push_cast
  ring

theorem partialTraceRight_pureState_normalizedVec [Fintype ι] [Fintype κ] (G : Matrix ι κ ℂ) :
    partialTraceRight (pureState (normalizedVec G)) =
      (((‖matrixVec G‖ ^ 2)⁻¹ : ℝ) : ℂ) • (G * Gᴴ) := by
  rw [pureState_normalizedVec_eq_smul, partialTraceRight_smul,
    partialTraceRight_pureState_matrixVec]

theorem isDensityMatrix_partialTraceRight_normalizedVec [Fintype ι] [Fintype κ]
    {G : Matrix ι κ ℂ} (hG : G ≠ 0) :
    IsDensityMatrix (partialTraceRight (pureState (normalizedVec G))) :=
  (isDensityMatrix_pureState (norm_normalizedVec hG)).partialTraceRight

end Vectorization

/-! ### Orthogonal block trace norm (`eq:block-trace-norm`) -/

section BlockTraceNorm

/-- Triangle inequality for the trace norm of a finite sum of square matrices. -/
theorem traceNorm_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (A : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, A a).traceNorm ≤ ∑ a ∈ s, (A a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The trace norm of a positive semidefinite matrix equals the real part of its trace. -/
theorem traceNorm_eq_re_trace_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  have h1 : A.traceNorm = ∑ i : ι, |hA.isHermitian.eigenvalues i| :=
    hA.isHermitian.traceNorm_eq_sum_abs_eigenvalues
  have h2 : A.trace = ∑ i : ι, (hA.isHermitian.eigenvalues i : ℂ) :=
    hA.isHermitian.trace_eq_sum_eigenvalues
  rw [h1, h2, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_re, abs_of_nonneg (hA.eigenvalues_nonneg i)]

/-- Block-diagonal trace norm additivity on a dependent family of square matrices embedded by
mutually orthogonal isometries (`eq:block-trace-norm`). -/
theorem traceNorm_sum_sigma_isometry_conj {ι κ : Type*} {α : κ → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (V : ∀ k, Matrix ι (α k) ℂ)
    (hiso : ∀ k, (V k)ᴴ * V k = 1)
    (horth : ∀ k l, k ≠ l → (V k)ᴴ * V l = 0)
    (A : ∀ k, Matrix (α k) (α k) ℂ) :
    (∑ k, V k * A k * (V k)ᴴ).traceNorm = ∑ k, (A k).traceNorm := by
  classical
  have hle : (∑ k, V k * A k * (V k)ᴴ).traceNorm ≤ ∑ k, (A k).traceNorm := by
    calc
      (∑ k, V k * A k * (V k)ᴴ).traceNorm
        ≤ ∑ k, (V k * A k * (V k)ᴴ).traceNorm := traceNorm_sum_le Finset.univ _
      _ = ∑ k, (A k).traceNorm :=
        Finset.sum_congr rfl fun k _ ↦ Matrix.traceNorm_isometry_conj (hiso k) (A k)
  let W : Matrix ι (Σ k, α k) ℂ := Matrix.of fun i p ↦ V p.1 i p.2
  let B : Matrix (Σ k, α k) (Σ k, α k) ℂ := Matrix.blockDiagonal' A
  have hW : Wᴴ * W = 1 := by
    ext ⟨k, a⟩ ⟨l, b⟩
    by_cases hkl : k = l
    · subst hkl
      have h := congrFun (congrFun (hiso k) a) b
      simpa [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    · have h := congrFun (congrFun (horth k l hkl) a) b
      have hne : (⟨k, a⟩ : Σ k, α k) ≠ ⟨l, b⟩ := fun heq ↦ hkl (congrArg Sigma.fst heq)
      simpa [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne] using h
  have hsum_eq : ∑ k, V k * A k * (V k)ᴴ = W * B * Wᴴ := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, W, B,
      Matrix.of_apply, Matrix.blockDiagonal'_apply]
    symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Fintype.sum_sigma, Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hge : ∑ k, (A k).traceNorm ≤ (∑ k, V k * A k * (V k)ᴴ).traceNorm := by
    rw [hsum_eq, Matrix.traceNorm_isometry_conj hW B]
    choose U hU hUpolar using fun k ↦ Matrix.exists_unitary_polar (A k)
    let Ublk : Matrix (Σ k, α k) (Σ k, α k) ℂ := Matrix.blockDiagonal' U
    have hUblk_mem : Ublk ∈ Matrix.unitaryGroup (Σ k, α k) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext ⟨k, a⟩ ⟨l, b⟩
      have hUprod : Ublkᴴ * Ublk = Matrix.blockDiagonal' (fun k ↦ (U k)ᴴ * U k) := by
        dsimp only [Ublk]
        rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
      rw [hUprod]
      simp only [Matrix.blockDiagonal'_apply, Matrix.one_apply]
      by_cases hkl : k = l
      · subst hkl
        have hk := Matrix.mem_unitaryGroup_iff'.mp (hU k)
        have h := congrFun (congrFun hk a) b
        simpa [Matrix.one_apply, Matrix.star_eq_conjTranspose] using h
      · have hne : (⟨k, a⟩ : Σ k, α k) ≠ ⟨l, b⟩ := fun heq ↦ hkl (congrArg Sigma.fst heq)
        simp [hkl, hne]
    have htr : (Ublkᴴ * B).trace.re = ∑ k, (A k).traceNorm := by
      have hmul : Ublkᴴ * B = Matrix.blockDiagonal' (fun k ↦ (U k)ᴴ * A k) := by
        dsimp only [Ublk, B]
        rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
      rw [hmul, Matrix.trace, Complex.re_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpol := Matrix.trace_conjTranspose_mul_eq_traceNorm_of_polar (A k) (U k) (hU k)
        (hUpolar k)
      have hre : ((U k)ᴴ * A k).trace.re = (A k).traceNorm := by
        rw [hpol, Complex.ofReal_re]
      rw [← hre, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Matrix.diag, Matrix.blockDiagonal'_apply]
    rw [← htr]
    exact Matrix.re_trace_conjTranspose_mul_le_traceNorm B Ublk hUblk_mem
  exact le_antisymm hle hge

/-- Trace norm of a real linear combination of density matrices supported on mutually orthogonal
projections (`eq:block-trace-norm` for `prop:schur-bayes`). -/
theorem traceNorm_sum_orthogonal_proj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (P : κ → Matrix ι ι ℂ)
    (hP_herm : ∀ k, (P k).IsHermitian)
    (hP_idem : ∀ k, P k * P k = P k)
    (hP_orth : ∀ k l, k ≠ l → P k * P l = 0)
    (Ω : κ → Matrix ι ι ℂ)
    (hΩ_psd : ∀ k, (Ω k).PosSemidef)
    (hΩ_tr : ∀ k, (Ω k).trace = 1)
    (hPΩ : ∀ k, P k * Ω k = Ω k)
    (c : κ → ℝ) :
    (∑ k, (c k : ℂ) • Ω k).traceNorm = ∑ k, |c k| := by
  classical
  have hle : (∑ k, (c k : ℂ) • Ω k).traceNorm ≤ ∑ k, |c k| := by
    calc
      (∑ k, (c k : ℂ) • Ω k).traceNorm
        ≤ ∑ k, ((c k : ℂ) • Ω k).traceNorm := traceNorm_sum_le Finset.univ _
      _ = ∑ k, |c k| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.traceNorm_smul, Complex.norm_real,
          traceNorm_eq_re_trace_of_posSemidef (hΩ_psd k), hΩ_tr k, Complex.one_re, mul_one]
        rfl
  let s : κ → ℂ := fun k ↦ if 0 ≤ c k then 1 else -1
  let U : Matrix ι ι ℂ := (1 - ∑ k, P k) + ∑ k, s k • P k
  have hs_sq (k : κ) : s k * s k = 1 := by
    dsimp [s]; split_ifs <;> ring
  have hs_star (k : κ) : star (s k) = s k := by
    dsimp [s]; split_ifs <;> simp
  have hsumP_idem : (∑ k, P k) * (∑ k, P k) = ∑ k, P k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · exact hP_idem k
    · intro l _ hlk; exact hP_orth k l (Ne.symm hlk)
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsumP_mul_sP : (∑ k, P k) * (∑ k, s k • P k) = ∑ k, s k • P k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, hP_idem k]
    · intro l _ hlk; rw [Matrix.mul_smul, hP_orth k l (Ne.symm hlk), smul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsP_mul_sumP : (∑ k, s k • P k) * (∑ k, P k) = ∑ k, s k • P k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, hP_idem k]
    · intro l _ hlk; rw [Matrix.smul_mul, hP_orth k l (Ne.symm hlk), smul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsP_mul_sP : (∑ k, s k • P k) * (∑ k, s k • P k) = ∑ k, P k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs_sq k, one_smul, hP_idem k]
    · intro l _ hlk
      rw [Matrix.smul_mul, Matrix.mul_smul, hP_orth k l (Ne.symm hlk), smul_zero, smul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hUherm : Uᴴ = U := by
    simp only [U, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hs_star]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hP_herm k).eq
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [(hP_herm k).eq]
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hUherm]
    dsimp [U]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      hsumP_idem, hsumP_mul_sP, hsP_mul_sumP, hsP_mul_sP]
    abel
  have hP_mul_Ω (k l : κ) : P k * Ω l = if k = l then Ω l else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp [hPΩ k]
    · simp only [hkl, ↓reduceIte]
      rw [← hPΩ l, ← Matrix.mul_assoc, hP_orth k l hkl, Matrix.zero_mul]
  have hU_mul : Uᴴ * (∑ l, (c l : ℂ) • Ω l) = ∑ l, ((|c l| : ℝ) : ℂ) • Ω l := by
    rw [hUherm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_smul]
    have hsumP_Ω : (∑ k, P k) * Ω l = Ω l := by
      rw [Finset.sum_mul, Finset.sum_eq_single l]
      · exact hPΩ l
      · intro k _ hkl; simp [hP_mul_Ω k l, hkl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hsP_Ω : (∑ k, s k • P k) * Ω l = s l • Ω l := by
      rw [Finset.sum_mul, Finset.sum_eq_single l]
      · rw [Matrix.smul_mul, hPΩ l]
      · intro k _ hkl; simp [hP_mul_Ω k l, hkl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hUΩ : U * Ω l = s l • Ω l := by
      dsimp [U]
      rw [add_mul, sub_mul, Matrix.one_mul, hsumP_Ω, sub_self, zero_add, hsP_Ω]
    rw [hUΩ, smul_smul]
    congr 1
    dsimp [s]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
  have hge : ∑ k, |c k| ≤ (∑ k, (c k : ℂ) • Ω k).traceNorm := by
    have htr : (Uᴴ * (∑ k, (c k : ℂ) • Ω k)).trace.re = ∑ k, |c k| := by
      rw [hU_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.trace_smul, smul_eq_mul, hΩ_tr k, mul_one, Complex.ofReal_re]
    rw [← htr]
    exact Matrix.re_trace_conjTranspose_mul_le_traceNorm _ U hU_mem
  exact le_antisymm hle hge

end BlockTraceNorm

/-! ### Total variation distance and Hellinger affinity (`eq:tv-affinity`) -/

section TVAffinity

variable {α : Type*} [Fintype α]

/-- Total variation distance `TV(P, Q) = (1 / 2) ∑ x, |P x - Q x|` on a finite type. -/
noncomputable def tvDist (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |p x - q x|

theorem tvDist_eq_half_sum_abs (p q : α → ℝ) :
    tvDist p q = (1 / 2 : ℝ) * ∑ x, |p x - q x| := by
  unfold tvDist; rfl

/-- Hellinger affinity `A(P, Q) = ∑ x, √(P x * Q x)` on a finite type. -/
noncomputable def hellingerAffinity (p q : α → ℝ) : ℝ :=
  ∑ x, Real.sqrt (p x * q x)

theorem hellingerAffinity_eq (p q : α → ℝ) :
    hellingerAffinity p q = ∑ x, Real.sqrt (p x * q x) := by
  unfold hellingerAffinity; rfl

theorem tvDist_nonneg (p q : α → ℝ) : 0 ≤ tvDist p q := by
  unfold tvDist
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ abs_nonneg _)

theorem tvDist_comm (p q : α → ℝ) : tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ abs_sub_comm (p x) (q x)

/-- Elementary Hellinger-to-TV inequality `TV(P, Q) ≤ √(1 - A(P, Q)^2)` (`eq:tv-affinity`). -/
theorem tvDist_le_sqrt_one_sub_hellingerAffinity_sq {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpsum : ∑ x, p x = 1) (hqsum : ∑ x, q x = 1) :
    tvDist p q ≤ Real.sqrt (1 - hellingerAffinity p q ^ 2) := by
  have hcs :
      (∑ x, |Real.sqrt (p x) - Real.sqrt (q x)| * (Real.sqrt (p x) + Real.sqrt (q x))) ^ 2 ≤
      (∑ x, |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2) *
      (∑ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x ↦ |Real.sqrt (p x) - Real.sqrt (q x)|)
      (fun x ↦ Real.sqrt (p x) + Real.sqrt (q x))
  have hlhs :
      ∑ x, |Real.sqrt (p x) - Real.sqrt (q x)| * (Real.sqrt (p x) + Real.sqrt (q x)) =
      ∑ x, |p x - q x| := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpos : 0 ≤ Real.sqrt (p x) + Real.sqrt (q x) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_of_nonneg hpos, ← abs_mul]
    congr 1
    have hsqp : Real.sqrt (p x) * Real.sqrt (p x) = p x := Real.mul_self_sqrt (hp x)
    have hsqq : Real.sqrt (q x) * Real.sqrt (q x) = q x := Real.mul_self_sqrt (hq x)
    nlinarith
  have h1 : ∑ x, |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2 = 2 - 2 * hellingerAffinity p q := by
    have hterm (x : α) :
        |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2 =
        p x + q x - 2 * Real.sqrt (p x * q x) := by
      rw [sq_abs, sub_sq, Real.sq_sqrt (hp x), Real.sq_sqrt (hq x),
        Real.sqrt_mul (hp x)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hpsum, hqsum]
    unfold hellingerAffinity
    ring
  have h2 : ∑ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 = 2 + 2 * hellingerAffinity p q := by
    have hterm (x : α) :
        (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 =
        p x + q x + 2 * Real.sqrt (p x * q x) := by
      rw [add_sq, Real.sq_sqrt (hp x), Real.sq_sqrt (hq x), Real.sqrt_mul (hp x)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpsum, hqsum]
    unfold hellingerAffinity
    ring
  rw [hlhs, h1, h2] at hcs
  have hsq : tvDist p q ^ 2 ≤ 1 - hellingerAffinity p q ^ 2 := by
    unfold tvDist
    nlinarith
  calc
    tvDist p q = Real.sqrt (tvDist p q ^ 2) := (Real.sqrt_sq (tvDist_nonneg p q)).symm
    _ ≤ Real.sqrt (1 - hellingerAffinity p q ^ 2) := Real.sqrt_le_sqrt hsq

end TVAffinity

/-! ### Quantum estimators, sample complexity, and the two-prior principle (`lem:bayes`) -/

section Estimators

/-- A collective quantum measurement on `n` copies of a system with basis `ι`, outputting an
estimate in a measurable space `β`, represented by its effect-valued finitely additive measure
on measurable subsets of `β`. -/
structure QuantumEstimator (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)
    (β : Type*) [MeasurableSpace β] where
  /-- The positive semidefinite measurement effect associated with an outcome event `S`. -/
  effect : Set β → Matrix (Fin n → ι) (Fin n → ι) ℂ
  /-- Every measurable event has a positive semidefinite effect. -/
  effect_posSemidef : ∀ S, MeasurableSet S → (effect S).PosSemidef
  /-- The sure event has identity effect. -/
  effect_univ : effect Set.univ = 1
  /-- Disjoint measurable events add their effects. -/
  effect_union : ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T →
    effect (S ∪ T) = effect S + effect T

namespace QuantumEstimator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {β : Type*} [MeasurableSpace β]

/-- The Born-rule probability that estimator `E` outputs a value in `S` on state `ρ`. -/
noncomputable def prob (E : QuantumEstimator ι n β)
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) (S : Set β) : ℝ :=
  (E.effect S * ρ).trace.re

theorem prob_eq_re_trace (E : QuantumEstimator ι n β)
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) (S : Set β) :
    E.prob ρ S = (E.effect S * ρ).trace.re := by
  unfold prob; rfl

/-- Every finite-outcome `Cslib.Quantum.POVM` composed with a classical estimator defines a
`QuantumEstimator`. -/
noncomputable def ofPOVM {α : Type*} [Fintype α]
    (M : POVM α (Fin n → ι)) (est : α → β) : QuantumEstimator ι n β where
  effect S := ∑ a : α, S.indicator (fun _ ↦ M.effect a) (est a)
  effect_posSemidef S _ := by
    refine Finset.sum_induction _ (fun X : Matrix (Fin n → ι) (Fin n → ι) ℂ ↦ X.PosSemidef)
      (fun _ _ h1 h2 ↦ h1.add h2) Matrix.PosSemidef.zero fun a _ ↦ ?_
    by_cases hS : est a ∈ S
    · simpa [hS] using M.posSemidef a
    · simpa [hS] using Matrix.PosSemidef.zero
  effect_univ := by simp [M.sum_effect]
  effect_union S T _ _ hST := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hS : est a ∈ S
    · have hT : est a ∉ T := Set.disjoint_left.mp hST hS
      simp [hS, hT]
    · by_cases hT : est a ∈ T
      · simp [hS, hT]
      · simp [hS, hT]

theorem prob_ofPOVM {α : Type*} [Fintype α] (M : POVM α (Fin n → ι)) (est : α → β)
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) (S : Set β) :
    (ofPOVM M est).prob ρ S = ∑ a : α, S.indicator (fun _ ↦ M.densityProb ρ a) (est a) := by
  simp only [prob, ofPOVM, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hS : est a ∈ S
  · simp [hS, POVM.densityProb]
  · simp [hS]

theorem effect_compl (E : QuantumEstimator ι n β) {S : Set β} (hS : MeasurableSet S) :
    E.effect Sᶜ = 1 - E.effect S := by
  have hunion := E.effect_union S Sᶜ hS hS.compl disjoint_compl_right
  rw [Set.union_compl_self, E.effect_univ] at hunion
  exact eq_sub_of_add_eq' hunion.symm

/-- Any measurable set `S` induces a two-outcome binary POVM testing membership in `S`. -/
noncomputable def toBinaryPOVM (E : QuantumEstimator ι n β) {S : Set β} (hS : MeasurableSet S) :
    POVM Bool (Fin n → ι) where
  effect b := bif b then E.effect Sᶜ else E.effect S
  posSemidef b := by
    cases b
    · exact E.effect_posSemidef S hS
    · exact E.effect_posSemidef Sᶜ hS.compl
  sum_effect := by
    simp [E.effect_compl hS]

theorem toBinaryPOVM_densityProb_false (E : QuantumEstimator ι n β) {S : Set β}
    (hS : MeasurableSet S) (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (E.toBinaryPOVM hS).densityProb ρ false = E.prob ρ S := by
  unfold toBinaryPOVM POVM.densityProb prob; rfl

theorem toBinaryPOVM_densityProb_true (E : QuantumEstimator ι n β) {S : Set β}
    (hS : MeasurableSet S) (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (E.toBinaryPOVM hS).densityProb ρ true = E.prob ρ Sᶜ := by
  unfold toBinaryPOVM POVM.densityProb prob; rfl

theorem prob_mono (E : QuantumEstimator ι n β) {ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ}
    (hρ : ρ.PosSemidef) {S T : Set β} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : S ⊆ T) : E.prob ρ S ≤ E.prob ρ T := by
  have hdiff : E.effect T = E.effect S + E.effect (T \ S) := by
    have := E.effect_union S (T \ S) hS (hT.diff hS) disjoint_sdiff_self_right
    rwa [Set.union_sdiff_cancel hST] at this
  have hnonneg : 0 ≤ (E.effect (T \ S) * ρ).trace.re :=
    (E.toBinaryPOVM (hT.diff hS)).densityProb_nonneg hρ false
  simp only [prob, hdiff, add_mul, Matrix.trace_add, Complex.add_re]
  linarith

end QuantumEstimator

/-- Entrywise expectation `𝔼[M]` of a matrix-valued function `M : Ω → Matrix ι κ ℂ` with respect
to a measure `μ`. On finite index sets this agrees with the Bochner integral. -/
noncomputable def matrixIntegral {Ω ι κ : Type*} [MeasurableSpace Ω]
    (M : Ω → Matrix ι κ ℂ) (μ : Measure Ω) : Matrix ι κ ℂ :=
  Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ

theorem matrixIntegral_apply {Ω ι κ : Type*} [MeasurableSpace Ω]
    (M : Ω → Matrix ι κ ℂ) (μ : Measure Ω) (i : ι) (j : κ) :
    matrixIntegral M μ i j = ∫ ω, M ω i j ∂μ := by
  unfold matrixIntegral; rfl

theorem matrixIntegral_congr_ae {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M N : Ω → Matrix ι κ ℂ} (h : M =ᵐ[μ] N) :
    matrixIntegral M μ = matrixIntegral N μ := by
  ext i j
  simp only [matrixIntegral_apply]
  exact integral_congr_ae (h.mono fun ω hω ↦ congrFun (congrFun hω i) j)

theorem matrixIntegral_sub {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → Matrix ι κ ℂ}
    (hA : ∀ i j, Integrable (fun ω ↦ A ω i j) μ)
    (hB : ∀ i j, Integrable (fun ω ↦ B ω i j) μ) :
    matrixIntegral (fun ω ↦ A ω - B ω) μ = matrixIntegral A μ - matrixIntegral B μ := by
  ext i j
  simp only [matrixIntegral_apply, Matrix.sub_apply]
  exact integral_sub (hA i j) (hB i j)

theorem re_trace_mul_matrixIntegral {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (A : Matrix ι ι ℂ) {M : Ω → Matrix ι ι ℂ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) :
    (A * matrixIntegral M μ).trace.re = ∫ ω, (A * M ω).trace.re ∂μ := by
  have hint_prod (i j : ι) : Integrable (fun ω ↦ A i j * M ω j i) μ := (hM j i).const_mul (A i j)
  have hint_tr : Integrable (fun ω ↦ (A * M ω).trace) μ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j
  rw [← Complex.reCLM_apply]
  have htr : (A * matrixIntegral M μ).trace = ∫ ω, (A * M ω).trace ∂μ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matrixIntegral_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_prod i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (integral_const_mul (A i j) (fun ω ↦ M ω j i)).symm
  rw [htr, ← Complex.reCLM.integral_comp_comm hint_tr]
  rfl

/-- The entrywise expectation of density matrices with respect to a probability measure is a
density matrix. -/
theorem isDensityMatrix_matrixIntegral {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Ω → Matrix ι ι ℂ}
    (hint : ∀ i j, Integrable (fun ω ↦ ρ ω i j) μ)
    (hρ : ∀ᵐ ω ∂μ, IsDensityMatrix (ρ ω)) :
    IsDensityMatrix (matrixIntegral ρ μ) := by
  have hHerm : (matrixIntegral ρ μ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, matrixIntegral_apply]
    have hconj : star (∫ ω, ρ ω j i ∂μ) = ∫ ω, star (ρ ω j i) ∂μ :=
      (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hint j i)).symm
    rw [hconj]
    exact integral_congr_ae (hρ.mono fun ω hω ↦ by
      have h := congrFun (congrFun hω.posSemidef.isHermitian.eq i) j
      simpa [Matrix.conjTranspose_apply] using h)
  have hPSD : (matrixIntegral ρ μ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x ↦ ?_⟩
    have hq_int : Integrable (fun ω ↦ star x ⬝ᵥ (ρ ω *ᵥ x)) μ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hint i j).mul_const (x j)).const_mul (star (x i))
    have hq_eq : star x ⬝ᵥ (matrixIntegral ρ μ *ᵥ x) = ∫ ω, star x ⬝ᵥ (ρ ω *ᵥ x) ∂μ := by
      simp only [dotProduct, Matrix.mulVec, matrixIntegral_apply, Finset.mul_sum, Pi.star_apply]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hint i j).mul_const (x j)).const_mul (star (x i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ ((hint i j).mul_const (x j)).const_mul (star (x i))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_mul_const]
    rw [hq_eq]
    have hre : 0 ≤ (∫ ω, star x ⬝ᵥ (ρ ω *ᵥ x) ∂μ).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hq_int]
      exact integral_nonneg_of_ae (hρ.mono fun ω hω ↦
        (Complex.nonneg_iff.mp (hω.posSemidef.dotProduct_mulVec_nonneg x)).1)
    have him : (∫ ω, star x ⬝ᵥ (ρ ω *ᵥ x) ∂μ).im = 0 := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hq_int]
      simp only [Complex.imCLM_apply]
      have hz : (fun ω ↦ (star x ⬝ᵥ (ρ ω *ᵥ x)).im) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        hρ.mono fun ω hω ↦ (Complex.nonneg_iff.mp (hω.posSemidef.dotProduct_mulVec_nonneg x)).2.symm
      rw [integral_congr_ae hz, integral_zero]
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  have htr : (matrixIntegral ρ μ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, matrixIntegral_apply]
    rw [← integral_finsetSum _ fun i _ ↦ hint i i]
    have hone : (fun ω ↦ ∑ i : ι, ρ ω i i) =ᵐ[μ] fun _ ↦ (1 : ℂ) :=
      hρ.mono fun ω hω ↦ hω.trace_eq_one
    rw [integral_congr_ae hone]
    simp
  exact ⟨hPSD, htr⟩

/-- Trace distance between expectation matrices is bounded by the averaged trace distance. -/
theorem traceDistance_matrixIntegral_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω}
    {A B : Ω → Matrix ι ι ℂ}
    (hA : ∀ i j, Integrable (fun ω ↦ A ω i j) μ)
    (hB : ∀ i j, Integrable (fun ω ↦ B ω i j) μ)
    (hdist : Integrable (fun ω ↦ traceDistance (A ω) (B ω)) μ) :
    traceDistance (matrixIntegral A μ) (matrixIntegral B μ) ≤
      ∫ ω, traceDistance (A ω) (B ω) ∂μ := by
  rw [traceDistance, ← matrixIntegral_sub hA hB]
  obtain ⟨U, hU, hUeq, _⟩ := Matrix.traceNorm_eq_max_re_trace
    (matrixIntegral (fun ω ↦ A ω - B ω) μ)
  rw [← hUeq]
  have hAB : ∀ i j, Integrable (fun ω ↦ (A ω - B ω) i j) μ :=
    fun i j ↦ (hA i j).sub (hB i j)
  rw [re_trace_mul_matrixIntegral Uᴴ hAB, ← integral_div]
  have hint_lhs : Integrable (fun ω ↦ (Uᴴ * (A ω - B ω)).trace.re / 2) μ := by
    refine Integrable.div_const ?_ 2
    have hint_tr : Integrable (fun ω ↦ (Uᴴ * (A ω - B ω)).trace) μ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hAB j i).const_mul (Uᴴ i j)
    exact Complex.reCLM.integrable_comp hint_tr
  refine integral_mono hint_lhs hdist fun ω ↦ ?_
  have hle := Matrix.re_trace_conjTranspose_mul_le_traceNorm (A ω - B ω) U hU
  rw [traceDistance]
  linarith

/-- Binary-hypothesis form of the two-prior principle (`lem:bayes`): if the `n`-copy average
states under two priors have trace distance strictly less than `1 / 3`, no binary `POVM` on `n`
copies achieves success probability at least `2 / 3` a.e. under both priors. -/
theorem two_prior_binary_lower_bound {Ω₀ Ω₁ ι : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [Fintype ι] [DecidableEq ι]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {state₀ : Ω₀ → Matrix ι ι ℂ} {state₁ : Ω₁ → Matrix ι ι ℂ} {n : ℕ}
    (hstat₀ : ∀ᵐ ω ∂μ₀, IsDensityMatrix (state₀ ω))
    (hstat₁ : ∀ᵐ ω ∂μ₁, IsDensityMatrix (state₁ ω))
    (hint₀ : ∀ f g, Integrable (fun ω ↦ tensorPowMatrix (state₀ ω) n f g) μ₀)
    (hint₁ : ∀ f g, Integrable (fun ω ↦ tensorPowMatrix (state₁ ω) n f g) μ₁)
    (hdist : traceDistance (matrixIntegral (fun ω ↦ tensorPowMatrix (state₀ ω) n) μ₀)
      (matrixIntegral (fun ω ↦ tensorPowMatrix (state₁ ω) n) μ₁) < 1 / 3)
    (M : POVM Bool (Fin n → ι))
    (hacc₀ : ∀ᵐ ω ∂μ₀, (2 / 3 : ℝ) ≤ M.densityProb (tensorPowMatrix (state₀ ω) n) false)
    (hacc₁ : ∀ᵐ ω ∂μ₁, (2 / 3 : ℝ) ≤ M.densityProb (tensorPowMatrix (state₁ ω) n) true) :
    False := by
  let ρ₀ := matrixIntegral (fun ω ↦ tensorPowMatrix (state₀ ω) n) μ₀
  let ρ₁ := matrixIntegral (fun ω ↦ tensorPowMatrix (state₁ ω) n) μ₁
  have hρ₀ : IsDensityMatrix ρ₀ :=
    isDensityMatrix_matrixIntegral hint₀
      (hstat₀.mono fun ω hω ↦ isDensityMatrix_tensorPowMatrix hω n)
  have hρ₁ : IsDensityMatrix ρ₁ :=
    isDensityMatrix_matrixIntegral hint₁
      (hstat₁.mono fun ω hω ↦ isDensityMatrix_tensorPowMatrix hω n)
  have hp₀ : (2 / 3 : ℝ) ≤ M.densityProb ρ₀ false := by
    have hcomm : M.densityProb ρ₀ false =
        ∫ ω, M.densityProb (tensorPowMatrix (state₀ ω) n) false ∂μ₀ :=
      re_trace_mul_matrixIntegral (M.effect false) hint₀
    have hint_p₀ : Integrable (fun ω ↦ M.densityProb (tensorPowMatrix (state₀ ω) n) false) μ₀ := by
      change Integrable (fun ω ↦ (M.effect false * tensorPowMatrix (state₀ ω) n).trace.re) μ₀
      have htr : Integrable (fun ω ↦ (M.effect false * tensorPowMatrix (state₀ ω) n).trace) μ₀ := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact integrable_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
          (hint₀ g f).const_mul (M.effect false f g)
      exact Complex.reCLM.integrable_comp htr
    rw [hcomm]
    have hle := integral_mono_ae (integrable_const (2 / 3 : ℝ)) hint_p₀ hacc₀
    simpa using hle
  have hp₁ : (2 / 3 : ℝ) ≤ M.densityProb ρ₁ true := by
    have hcomm : M.densityProb ρ₁ true =
        ∫ ω, M.densityProb (tensorPowMatrix (state₁ ω) n) true ∂μ₁ :=
      re_trace_mul_matrixIntegral (M.effect true) hint₁
    have hint_p₁ : Integrable (fun ω ↦ M.densityProb (tensorPowMatrix (state₁ ω) n) true) μ₁ := by
      change Integrable (fun ω ↦ (M.effect true * tensorPowMatrix (state₁ ω) n).trace.re) μ₁
      have htr : Integrable (fun ω ↦ (M.effect true * tensorPowMatrix (state₁ ω) n).trace) μ₁ := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact integrable_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
          (hint₁ g f).const_mul (M.effect true f g)
      exact Complex.reCLM.integrable_comp htr
    rw [hcomm]
    have hle := integral_mono_ae (integrable_const (2 / 3 : ℝ)) hint_p₁ hacc₁
    simpa using hle
  have hhel := helstrom_success_le M hρ₀ hρ₁
  linarith

/-- **Lemma 2.1 (Two-prior principle, `lem:bayes`)**: let `μ₀, μ₁` be priors on quantum states
such that a real functional `T` satisfies `T(ρ) ≤ L` `μ₀`-a.s. and `T(ρ) ≥ H` `μ₁`-a.s. with
`H - L > 2ε`. If the `n`-copy average states have trace distance `< 1/3`, then no `n`-copy
quantum estimator can estimate `T` to additive error `ε` with probability at least `2/3` a.e.
under both priors. -/
theorem two_prior_lower_bound {Ω₀ Ω₁ ι : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [Fintype ι] [DecidableEq ι]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {state₀ : Ω₀ → Matrix ι ι ℂ} {state₁ : Ω₁ → Matrix ι ι ℂ}
    {T : Matrix ι ι ℂ → ℝ} {L H ε : ℝ} {n : ℕ}
    (hstat₀ : ∀ᵐ ω ∂μ₀, IsDensityMatrix (state₀ ω))
    (hstat₁ : ∀ᵐ ω ∂μ₁, IsDensityMatrix (state₁ ω))
    (hint₀ : ∀ f g, Integrable (fun ω ↦ tensorPowMatrix (state₀ ω) n f g) μ₀)
    (hint₁ : ∀ f g, Integrable (fun ω ↦ tensorPowMatrix (state₁ ω) n f g) μ₁)
    (hT₀ : ∀ᵐ ω ∂μ₀, T (state₀ ω) ≤ L)
    (hT₁ : ∀ᵐ ω ∂μ₁, H ≤ T (state₁ ω))
    (hgap : 2 * ε < H - L)
    (hdist : traceDistance (matrixIntegral (fun ω ↦ tensorPowMatrix (state₀ ω) n) μ₀)
      (matrixIntegral (fun ω ↦ tensorPowMatrix (state₁ ω) n) μ₁) < 1 / 3)
    (E : QuantumEstimator ι n ℝ)
    (hacc₀ : ∀ᵐ ω ∂μ₀,
      (2 / 3 : ℝ) ≤ E.prob (tensorPowMatrix (state₀ ω) n) {y : ℝ | |y - T (state₀ ω)| ≤ ε})
    (hacc₁ : ∀ᵐ ω ∂μ₁,
      (2 / 3 : ℝ) ≤ E.prob (tensorPowMatrix (state₁ ω) n) {y : ℝ | |y - T (state₁ ω)| ≤ ε}) :
    False := by
  let τ : ℝ := (L + H) / 2
  let S : Set ℝ := Set.Iic τ
  have hS : MeasurableSet S := measurableSet_Iic
  let M : POVM Bool (Fin n → ι) := E.toBinaryPOVM hS
  have hball_meas (t : ℝ) : MeasurableSet {y : ℝ | |y - t| ≤ ε} :=
    isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      |>.measurableSet
  have hm₀ : ∀ᵐ ω ∂μ₀, (2 / 3 : ℝ) ≤ M.densityProb (tensorPowMatrix (state₀ ω) n) false := by
    filter_upwards [hstat₀, hT₀, hacc₀] with ω hω hT hacc
    rw [QuantumEstimator.toBinaryPOVM_densityProb_false]
    refine hacc.trans (E.prob_mono (posSemidef_tensorPowMatrix hω.posSemidef n)
      (hball_meas _) hS fun y hy ↦ ?_)
    have habs : y - T (state₀ ω) ≤ ε := (abs_le.mp hy).2
    change y ≤ (L + H) / 2
    linarith
  have hm₁ : ∀ᵐ ω ∂μ₁, (2 / 3 : ℝ) ≤ M.densityProb (tensorPowMatrix (state₁ ω) n) true := by
    filter_upwards [hstat₁, hT₁, hacc₁] with ω hω hT hacc
    rw [QuantumEstimator.toBinaryPOVM_densityProb_true]
    refine hacc.trans (E.prob_mono (posSemidef_tensorPowMatrix hω.posSemidef n)
      (hball_meas _) hS.compl fun y hy ↦ ?_)
    have habs : -ε ≤ y - T (state₁ ω) := (abs_le.mp hy).1
    change ¬ (y ≤ (L + H) / 2)
    linarith
  exact two_prior_binary_lower_bound hstat₀ hstat₁ hint₀ hint₁ hdist M hm₀ hm₁

/-- Whether `n` copies suffice to estimate `rootFidelity ρ σ` to additive error `ε` with success
probability at least `2 / 3` for a fixed ambient dimension `d`, reference state `σ`, and family
of candidate states `ℱ`. -/
def FidelityEstSucceedsOn (d : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ)
    (ℱ : Set (Matrix (Fin d) (Fin d) ℂ)) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ E : QuantumEstimator (Fin d) n ℝ,
    ∀ ρ ∈ ℱ, IsDensityMatrix ρ →
      (2 / 3 : ℝ) ≤ E.prob (tensorPowMatrix ρ n) {y : ℝ | |y - rootFidelity ρ σ| ≤ ε}

theorem fidelityEstSucceedsOn_iff {d : ℕ} {σ : Matrix (Fin d) (Fin d) ℂ}
    {ℱ : Set (Matrix (Fin d) (Fin d) ℂ)} {ε : ℝ} {n : ℕ} :
    FidelityEstSucceedsOn d σ ℱ ε n ↔
      ∃ E : QuantumEstimator (Fin d) n ℝ,
        ∀ ρ ∈ ℱ, IsDensityMatrix ρ →
          (2 / 3 : ℝ) ≤ E.prob (tensorPowMatrix ρ n) {y : ℝ | |y - rootFidelity ρ σ| ≤ ε} := by
  unfold FidelityEstSucceedsOn; rfl

/-- Whether `n` copies suffice to estimate `rootFidelity ρ σ` to additive error `ε` with success
probability at least `2 / 3` for every ambient dimension `d` and every known reference state `σ`
of rank at most `r`. -/
def FidelityEstSucceeds (r : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ (d : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ),
    IsDensityMatrix σ → σ.rank ≤ r →
      FidelityEstSucceedsOn d σ Set.univ ε n

theorem fidelityEstSucceeds_iff {r : ℕ} {ε : ℝ} {n : ℕ} :
    FidelityEstSucceeds r ε n ↔
      ∀ (d : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ),
        IsDensityMatrix σ → σ.rank ≤ r →
          FidelityEstSucceedsOn d σ Set.univ ε n := by
  unfold FidelityEstSucceeds; rfl

/-- The sample complexity `S(r, ε)` in `ℕ∞` of estimating `rootFidelity ρ σ` to additive error
`ε` with probability at least `2 / 3` against any known reference state `σ` of rank at most `r`.
Using `ℕ∞` guards against the empty-infimum totalization in `ℕ`. -/
noncomputable def fidelitySampleComplexity (r : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : FidelityEstSucceeds r ε n), (n : ℕ∞)

theorem le_fidelitySampleComplexity_iff {r : ℕ} {ε : ℝ} {N : ℕ∞} :
    N ≤ fidelitySampleComplexity r ε ↔ ∀ n : ℕ, FidelityEstSucceeds r ε n → N ≤ (n : ℕ∞) := by
  unfold fidelitySampleComplexity
  simp only [le_iInf_iff]

end Estimators

/-! ### Gaussian concentration (`lem:gaussian-concentration`) -/

section GaussianConcentration

/-- **Lemma 2.2 (Real Gaussian concentration, `lem:gaussian-concentration`)**: for any
`L`-Lipschitz function (`L > 0`) on a finite-dimensional real inner product space `E` under the
standard Gaussian measure `stdGaussian E`,
`Pr[f(X) ≤ 𝔼[f(X)] - t] ≤ exp(-(2 / π²) t² / L²)` for every `t ≥ 0`. -/
theorem gaussian_concentration_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {L : ℝ≥0} (hL : 0 < (L : ℝ)) (hf : LipschitzWith L f)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | f x ≤ (∫ y, f y ∂stdGaussian E) - t} ≤
      Real.exp (-(2 / Real.pi ^ 2) * t ^ 2 / (L : ℝ) ^ 2) := by
  set μ : Measure E := stdGaussian E
  have hmemLp_id : MemLp (fun x : E ↦ x) 2 μ :=
    IsGaussian.memLp_id μ 2 (by simp)
  have hint_norm : Integrable (fun x : E ↦ ‖x‖) μ :=
    (hmemLp_id.integrable one_le_two).norm
  have hf_bound (x : E) : ‖f x‖ ≤ ‖f 0‖ + (L : ℝ) * ‖x‖ := by
    have hdist : dist (f x) (f 0) ≤ (L : ℝ) * dist x 0 := hf.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at hdist
    have h1 : |f x| ≤ |f 0| + |f x - f 0| := by
      calc |f x| = |f 0 + (f x - f 0)| := by ring_nf
        _ ≤ |f 0| + |f x - f 0| := abs_add_le _ _
    simpa only [Real.norm_eq_abs] using h1.trans (by linarith)
  have hf_int : Integrable f μ :=
    ((integrable_const ‖f 0‖).add (hint_norm.const_mul (L : ℝ))).mono'
      hf.continuous.aestronglyMeasurable (.of_forall hf_bound)
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero]
    exact measureReal_le_one
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hδ_pos (k : ℕ) : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  choose g hgs hgL hgf using fun k ↦ hf.exists_contDiff_lipschitzWith_dist_lt (hδ_pos k)
  have hg_int (k : ℕ) : Integrable (g k) μ := by
    have hbd (x : E) : ‖g k x‖ ≤ ‖f x‖ + 1 / ((k : ℝ) + 1) :=
      norm_le_norm_add_const_of_dist_le (hgf k x).le
    exact (hf_int.norm.add (integrable_const _)).mono'
      (hgs k).continuous.aestronglyMeasurable (.of_forall hbd)
  have hmean_diff (k : ℕ) : |∫ y, g k y ∂μ - ∫ y, f y ∂μ| ≤ 1 / ((k : ℝ) + 1) := by
    rw [← integral_sub (hg_int k) hf_int]
    calc
      |∫ y, (g k y - f y) ∂μ| ≤ ∫ y, |g k y - f y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (1 : ℝ) / ((k : ℝ) + 1) ∂μ := by
        refine integral_mono ((hg_int k).sub hf_int).abs (integrable_const _) fun y ↦ ?_
        simpa [Real.dist_eq] using (hgf k y).le
      _ = 1 / ((k : ℝ) + 1) := by simp
  have htail_ev : ∀ᶠ k : ℕ in atTop,
      μ.real {x | f x ≤ (∫ y, f y ∂μ) - t} ≤
        Real.exp (-(2 / Real.pi ^ 2) * (t - 2 / ((k : ℝ) + 1)) ^ 2 / (L : ℝ) ^ 2) := by
    have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using this.const_mul 2
    filter_upwards [hlim.eventually (gt_mem_nhds ht_pos)] with k hk
    have hsk : 0 ≤ t - 2 / ((k : ℝ) + 1) := by linarith
    have hgrad (x : E) : ‖fderiv ℝ (g k) x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ (hgL k)
    have hsubG := TauCeti.Probability.hasSubgaussianMGF_stdGaussian_sub_integral
      ((hgs k).of_le (by simp)) hgrad
    have hsub_set :
        {x | f x ≤ (∫ y, f y ∂μ) - t} ⊆
          {x | t - 2 / ((k : ℝ) + 1) ≤ -(g k x - ∫ y, g k y ∂μ)} := by
      intro x hx
      have h1 : |g k x - f x| ≤ 1 / ((k : ℝ) + 1) := by
        simpa [Real.dist_eq] using (hgf k x).le
      have h2 := hmean_diff k
      rw [abs_le] at h1 h2
      have h2d : (2 : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
      simp only [Set.mem_ofPred_eq] at hx ⊢
      linarith
    have hmeas := hsubG.neg.measure_ge_le hsk
    have hEq :
        -((t - 2 / ((k : ℝ) + 1)) ^ 2) / (2 * ((NNReal.pi ^ 2 / 4 * L ^ 2 : ℝ≥0) : ℝ)) =
        -(2 / Real.pi ^ 2) * (t - 2 / ((k : ℝ) + 1)) ^ 2 / (L : ℝ) ^ 2 := by
      push_cast [NNReal.coe_real_pi]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hL
      field_simp [hpi, hL0]
      ring
    calc
      μ.real {x | f x ≤ (∫ y, f y ∂μ) - t}
        ≤ μ.real {x | t - 2 / ((k : ℝ) + 1) ≤ -(g k x - ∫ y, g k y ∂μ)} :=
          measureReal_mono hsub_set
      _ ≤ Real.exp (-(t - 2 / ((k : ℝ) + 1)) ^ 2 /
            (2 * ((NNReal.pi ^ 2 / 4 * L ^ 2 : ℝ≥0) : ℝ))) := by
          simpa [μ, Pi.neg_apply] using hmeas
      _ = Real.exp (-(2 / Real.pi ^ 2) * (t - 2 / ((k : ℝ) + 1)) ^ 2 / (L : ℝ) ^ 2) := by
          rw [hEq]
  have htend : Tendsto
      (fun k : ℕ ↦ Real.exp (-(2 / Real.pi ^ 2) * (t - 2 / ((k : ℝ) + 1)) ^ 2 / (L : ℝ) ^ 2))
      atTop (𝓝 (Real.exp (-(2 / Real.pi ^ 2) * t ^ 2 / (L : ℝ) ^ 2))) := by
    have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using this.const_mul 2
    have hsub : Tendsto (fun k : ℕ ↦ t - 2 / ((k : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub hlim
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds.mul (hsub.pow 2)).div_const ((L : ℝ) ^ 2)))
  exact ge_of_tendsto htend htail_ev

/-- **Lemma 2.2 (Complex standard Gaussian concentration, `lem:gaussian-concentration`)**: for a
standard proper complex Gaussian vector `Z ~ CN(0, I)` (whose real and imaginary parts have
variance `1 / 2`) and an `L`-Lipschitz function `f` with respect to the complex Euclidean norm,
`Pr[f(Z) ≤ 𝔼[f(Z)] - t] ≤ exp(-(2 / π²) t² / L²)` for every `t ≥ 0`. -/
theorem gaussian_concentration_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℝ} {L : ℝ≥0} (hL : 0 < (L : ℝ))
    (hf : ∀ z w : ι → ℂ, |f z - f w| ≤ (L : ℝ) * ‖WithLp.toLp 2 (z - w)‖)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1).real
      {z | f z ≤ (∫ w, f w ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) - t} ≤
      Real.exp (-(2 / Real.pi ^ 2) * t ^ 2 / (L : ℝ) ^ 2) := by
  let φ : EuclideanSpace ℝ (ι ⊕ ι) → (ι → ℂ) :=
    fun x ↦ (TauCeti.complexToRealEuclidean ι).symm ((Real.sqrt 2)⁻¹ • x)
  have hφ_cont : Continuous φ :=
    (TauCeti.complexToRealEuclidean ι).symm.continuous.comp
      (continuous_const_smul (Real.sqrt 2)⁻¹)
  have hcov : TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    ext p q
    cases p <;> cases q <;>
      simp [TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
        Matrix.one_apply, div_eq_inv_mul] <;>
      split_ifs <;> simp
  have hsqrt_cov :
      CFC.sqrt (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) =
        (Real.sqrt 2)⁻¹ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    rw [hcov]
    have hsmul_nonneg : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
    have hsq :
        ((Real.sqrt 2)⁻¹ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) *
        ((Real.sqrt 2)⁻¹ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) =
        (2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, ← mul_inv,
        Real.mul_self_sqrt (by positivity)]
    have hpsd : ((Real.sqrt 2)⁻¹ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul hsmul_nonneg
    exact (CFC.sqrt_eq_iff _ _ ((Matrix.PosSemidef.one.smul (by positivity)).nonneg)
      hpsd.nonneg).mpr hsq
  have hlaw :
      TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1 =
        (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map φ := by
    rw [TauCeti.Probability.properComplexGaussianMeasure_def, map_zero,
      TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      Measure.map_map (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable
        (Matrix.toEuclideanCLM (𝕜 := ℝ) _).continuous.measurable]
    congr 1
    ext x i
    simp only [Function.comp_apply, φ, hsqrt_cov]
    have hto :
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((Real.sqrt 2)⁻¹ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) x =
          (Real.sqrt 2)⁻¹ • x := by
      ext j
      simp [Matrix.toEuclideanCLM]
    rw [hto]
  have hnorm_symm (x : EuclideanSpace ℝ (ι ⊕ ι)) :
      ‖WithLp.toLp 2 ((TauCeti.complexToRealEuclidean ι).symm x)‖ = ‖x‖ := by
    have hsq : ‖WithLp.toLp 2 ((TauCeti.complexToRealEuclidean ι).symm x)‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 := TauCeti.inner_complexToRealEuclidean ι
        ((TauCeti.complexToRealEuclidean ι).symm x)
        ((TauCeti.complexToRealEuclidean ι).symm x)
      simp only [ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq] at h1
      rw [h1, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((TauCeti.complexToRealEuclidean ι).symm x)),
      norm_nonneg x]
  have hlip : LipschitzWith L (f ∘ φ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    have hdiff : φ x - φ y =
        (TauCeti.complexToRealEuclidean ι).symm ((Real.sqrt 2)⁻¹ • (x - y)) := by
      simp [φ, smul_sub]
    calc
      |f (φ x) - f (φ y)| ≤ (L : ℝ) * ‖WithLp.toLp 2 (φ x - φ y)‖ := hf (φ x) (φ y)
      _ = (L : ℝ) * ‖(Real.sqrt 2)⁻¹ • (x - y)‖ := by rw [hdiff, hnorm_symm]
      _ = (L : ℝ) * ((Real.sqrt 2)⁻¹ * dist x y) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]
      _ ≤ (L : ℝ) * dist x y := by
        have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          exact this)
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg hinv) hL.le
  have hf_cont : Continuous f := by
    have htoLp : Continuous (fun z : ι → ℂ ↦ WithLp.toLp 2 z) := PiLp.continuous_toLp 2 _
    rw [Metric.continuous_iff]
    intro z ε hε
    obtain ⟨δ, hδpos, hδ⟩ :
        ∃ δ > 0, ∀ w, dist w z < δ → ‖WithLp.toLp 2 (w - z)‖ < ε / (L : ℝ) := by
      have hcont0 : Continuous (fun w : ι → ℂ ↦ ‖WithLp.toLp 2 (w - z)‖) :=
        continuous_norm.comp (htoLp.comp (continuous_id.sub continuous_const))
      have := Metric.continuous_iff.mp hcont0 z (ε / (L : ℝ)) (div_pos hε hL)
      obtain ⟨δ, hδpos, hδ⟩ := this
      refine ⟨δ, hδpos, fun w hw ↦ ?_⟩
      have := hδ w hw
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    refine ⟨δ, hδpos, fun w hw ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |f w - f z| ≤ (L : ℝ) * ‖WithLp.toLp 2 (w - z)‖ := hf w z
      _ < (L : ℝ) * (ε / (L : ℝ)) := mul_lt_mul_of_pos_left (hδ w hw) hL
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)
  have hint_eq :
      ∫ w, f w ∂TauCeti.Probability.properComplexGaussianMeasure 0 1 =
        ∫ x, (f ∘ φ) x ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ ι)) := by
    rw [hlaw, integral_map hφ_cont.measurable.aemeasurable hf_cont.aestronglyMeasurable]
    rfl
  rw [hint_eq, hlaw]
  have hmeas_set : MeasurableSet
      {z : ι → ℂ | f z ≤ (∫ x, (f ∘ φ) x ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) - t} :=
    (isClosed_le hf_cont continuous_const).measurableSet
  rw [Measure.real, Measure.map_apply hφ_cont.measurable hmeas_set]
  exact gaussian_concentration_real hL hlip ht

/-- Standard complex Ginibre law on `m × n` matrices: i.i.d. standard proper complex Gaussian
entries (`TauCeti.Probability.properComplexGaussianScalar`). -/
noncomputable def complexGinibre (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℂ) :=
  (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.properComplexGaussianScalar).map
    fun z ↦ Matrix.of fun i j ↦ z (i, j)

/-- Definitional unfolding of `complexGinibre`. -/
theorem complexGinibre_eq (m n : ℕ) :
    complexGinibre m n =
      (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.properComplexGaussianScalar).map
        fun z ↦ Matrix.of fun i j ↦ z (i, j) := by
  unfold complexGinibre; rfl

instance isProbabilityMeasure_complexGinibre (m n : ℕ) :
    IsProbabilityMeasure (complexGinibre m n) := by
  rw [complexGinibre_eq]
  have hmeas : Measurable (fun z : Fin m × Fin n → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) := by
    fun_prop
  constructor
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Column-stacking a complex Ginibre matrix gives the centered identity-covariance proper
complex Gaussian vector. -/
theorem map_vec_complexGinibre (m n : ℕ) :
    (complexGinibre m n).map Matrix.vec =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n × Fin m → ℂ) 1 := by
  have hof : Measurable (fun z : Fin m × Fin n → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) := by fun_prop
  have hvec : Measurable (Matrix.vec (m := Fin m) (n := Fin n) (R := ℂ)) :=
    (continuous_pi fun p : Fin n × Fin m ↦
      (continuous_apply p.1).comp
        (continuous_apply p.2 : Continuous fun X : Matrix (Fin m) (Fin n) ℂ ↦ X p.2)).measurable
  rw [complexGinibre_eq, Measure.map_map hvec hof,
    TauCeti.Probability.properComplexGaussianMeasure_zero_one_eq_pi]
  have hreshape :
      Matrix.vec ∘ (fun z : Fin m × Fin n → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) =
        fun z p ↦ z ((Equiv.prodComm (Fin n) (Fin m)).toEmbedding p) := by
    funext z p; rcases p with ⟨j, i⟩; simp
  rw [hreshape]
  exact (TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin m × Fin n ↦ TauCeti.Probability.properComplexGaussianScalar)
    (Equiv.prodComm (Fin n) (Fin m)).toEmbedding).map_eq

/-- The real part of an entry of a complex Ginibre matrix has law `N(0, 1/2)`. -/
theorem map_re_apply_complexGinibre (m n : ℕ) (i : Fin m) (j : Fin n) :
    (complexGinibre m n).map (fun X ↦ (X i j).re) = gaussianReal 0 (1 / 2) := by
  have hof : Measurable (fun z : Fin m × Fin n → ℂ ↦ Matrix.of fun a b ↦ z (a, b)) := by fun_prop
  have hentry_m : Measurable (fun X : Matrix (Fin m) (Fin n) ℂ ↦ X i j) :=
    ((continuous_apply j).comp
      (continuous_apply i : Continuous fun X : Matrix (Fin m) (Fin n) ℂ ↦ X i)).measurable
  have hentry : (complexGinibre m n).map (fun X ↦ X i j) =
      TauCeti.Probability.properComplexGaussianScalar := by
    rw [complexGinibre_eq, Measure.map_map hentry_m hof]
    exact (measurePreserving_eval
      (fun _ : Fin m × Fin n ↦ TauCeti.Probability.properComplexGaussianScalar) (i, j)).map_eq
  calc
    (complexGinibre m n).map (fun X ↦ (X i j).re)
      = (((complexGinibre m n).map (fun X ↦ X i j)).map
          (fun z : ℂ ↦ (z.re, z.im))).map Prod.fst := by
        have hreim : Measurable (fun z : ℂ ↦ (z.re, z.im)) :=
          (Complex.continuous_re.prodMk Complex.continuous_im).measurable
        rw [Measure.map_map measurable_fst hreim,
          Measure.map_map (measurable_fst.comp hreim) hentry_m]
        rfl
    _ = gaussianReal 0 (1 / 2) := by
        rw [hentry, TauCeti.Probability.map_re_im_properComplexGaussianScalar, Measure.map_fst_prod]
        simp

/-- **Lemma 2.2 (Complex Ginibre concentration, `lem:gaussian-concentration`)**: for a standard
`s × s` complex Ginibre matrix `Z ~ complexGinibre s s` and a function `f` that is `L`-Lipschitz
with respect to the Frobenius norm (`L > 0`),
`Pr[f(Z) ≤ 𝔼[f(Z)] - t] ≤ exp(-(2 / π²) t² / L²)` for every `t ≥ 0`. -/
theorem gaussian_concentration_ginibre {s : ℕ} {f : Matrix (Fin s) (Fin s) ℂ → ℝ}
    {L : ℝ≥0} (hL : 0 < (L : ℝ))
    (hf : ∀ X Y : Matrix (Fin s) (Fin s) ℂ, |f X - f Y| ≤ (L : ℝ) * ‖matrixVec (X - Y)‖)
    {t : ℝ} (ht : 0 ≤ t) :
    (complexGinibre s s).real
      {X | f X ≤ (∫ Y, f Y ∂complexGinibre s s) - t} ≤
      Real.exp (-(2 / Real.pi ^ 2) * t ^ 2 / (L : ℝ) ^ 2) := by
  let unvec : (Fin s × Fin s → ℂ) → Matrix (Fin s) (Fin s) ℂ :=
    fun v ↦ Matrix.of fun i j ↦ v (j, i)
  have hunvec_cont : Continuous unvec :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (j, i)
  have hvec_cont : Continuous (Matrix.vec (m := Fin s) (n := Fin s) (R := ℂ)) :=
    continuous_pi fun p : Fin s × Fin s ↦ (continuous_apply p.1).comp (continuous_apply p.2)
  have hunvec_vec (X : Matrix (Fin s) (Fin s) ℂ) : unvec (Matrix.vec X) = X := by
    ext i j; rfl
  have hlaw :
      complexGinibre s s =
        (TauCeti.Probability.properComplexGaussianMeasure
          (0 : Fin s × Fin s → ℂ) 1).map unvec := by
    rw [← map_vec_complexGinibre s s,
      Measure.map_map hunvec_cont.measurable hvec_cont.measurable]
    have hid : unvec ∘ Matrix.vec = id := funext hunvec_vec
    rw [hid, Measure.map_id]
  have hnorm_eq (z : Fin s × Fin s → ℂ) :
      ‖matrixVec (unvec z)‖ = ‖WithLp.toLp 2 z‖ := by
    have hsq : ‖matrixVec (unvec z)‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
      rw [norm_matrixVec_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    nlinarith [norm_nonneg (matrixVec (unvec z)), norm_nonneg (WithLp.toLp 2 z)]
  have hlip : ∀ z w : Fin s × Fin s → ℂ,
      |(f ∘ unvec) z - (f ∘ unvec) w| ≤ (L : ℝ) * ‖WithLp.toLp 2 (z - w)‖ := by
    intro z w
    have hsub : unvec z - unvec w = unvec (z - w) := by ext i j; rfl
    calc
      |f (unvec z) - f (unvec w)| ≤ (L : ℝ) * ‖matrixVec (unvec z - unvec w)‖ :=
        hf (unvec z) (unvec w)
      _ = (L : ℝ) * ‖WithLp.toLp 2 (z - w)‖ := by rw [hsub, hnorm_eq]
  have hfunvec_cont : Continuous (f ∘ unvec) := by
    have htoLp : Continuous (fun z : Fin s × Fin s → ℂ ↦ WithLp.toLp 2 z) :=
      PiLp.continuous_toLp 2 _
    rw [Metric.continuous_iff]
    intro z ε hε
    have hcont0 : Continuous (fun w : Fin s × Fin s → ℂ ↦ ‖WithLp.toLp 2 (w - z)‖) :=
      continuous_norm.comp (htoLp.comp (continuous_id.sub continuous_const))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hcont0 z (ε / (L : ℝ)) (div_pos hε hL)
    refine ⟨δ, hδpos, fun w hw ↦ ?_⟩
    rw [Real.dist_eq]
    have hlt : ‖WithLp.toLp 2 (w - z)‖ < ε / (L : ℝ) := by
      have := hδ w hw
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    calc
      |f (unvec w) - f (unvec z)| ≤ (L : ℝ) * ‖WithLp.toLp 2 (w - z)‖ := hlip w z
      _ < (L : ℝ) * (ε / (L : ℝ)) := mul_lt_mul_of_pos_left hlt hL
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)
  have hf_cont : Continuous f := by
    have hcomp : f = (f ∘ unvec) ∘ Matrix.vec :=
      funext fun X ↦ (congrArg f (hunvec_vec X)).symm
    rw [hcomp]
    exact hfunvec_cont.comp hvec_cont
  have hint_eq :
      ∫ Y, f Y ∂complexGinibre s s =
        ∫ z, (f ∘ unvec) z ∂TauCeti.Probability.properComplexGaussianMeasure 0 1 := by
    rw [hlaw, integral_map hunvec_cont.measurable.aemeasurable hf_cont.aestronglyMeasurable]
    rfl
  rw [hint_eq, hlaw]
  have hmeas_set : MeasurableSet
      {X : Matrix (Fin s) (Fin s) ℂ |
        f X ≤ (∫ z, (f ∘ unvec) z ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) - t} :=
    (isClosed_le hf_cont continuous_const).measurableSet
  rw [Measure.real, Measure.map_apply hunvec_cont.measurable hmeas_set]
  exact gaussian_concentration_complex hL hlip ht

end GaussianConcentration

end Papers.arxiv_2608_01770

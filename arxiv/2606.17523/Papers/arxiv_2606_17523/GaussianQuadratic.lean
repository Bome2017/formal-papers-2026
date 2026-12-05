module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Kimura, Youhei Akimoto, "Beyond
   IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces", arXiv:2606.17523,
   https://arxiv.org/abs/2606.17523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Cdf

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Quantile

/-!
# Quadratic Objectives, Spectral Sandwiches, and Gaussian Quadratic Form Moments

This module develops the quadratic objective, matrix-square-root spectral sandwiches, condition
number estimates, convergence transfer lemmas, exact first, second, and fourth centered moments of
Gaussian quadratic forms, the universal `15`-bound on the fourth centered moment, and atomlessness
and cumulative distribution function properties under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_17523.quadObj`, `scaledCov`, `whitenedObj`: the quadratic objective
  `x ↦ ⟪x, A x⟫_ℝ` and symmetric sandwiches `√A C √A` and `√C A √C`.
* `Papers.arxiv_2606_17523.lambdaMax`, `lambdaMin`, `condNum`: extreme spectral values and
  condition number of `A * C`, with `ℓ²` operator norm and Rayleigh bounds on `scaledCov A C`.
* `Papers.arxiv_2606_17523.tendsto_mul_zero_of_tendsto_trace_mul_sq`,
  `tendsto_cov_zero_of_tendsto_mul_zero`, `tendsto_scaledCov_zero_of_tendsto_mul_zero`,
  `tendsto_zero_of_tendsto_quadObj_zero`: matrix and mean convergence transfer lemmas.
* `Papers.arxiv_2606_17523.expectedObj`, `centralObjMoment`, `expectedObj_multivariateGaussian`,
  `centralObjMoment_two_multivariateGaussian`, `centralObjMoment_four_multivariateGaussian`,
  `centralObjMoment_four_le_fifteen_sq`: exact centered moments and `μ_{(4)} ≤ 15 μ_{(2)}^2`.
* `Papers.arxiv_2606_17523.measure_quadObj_eq_zero`, `noAtoms_map_quadObj`,
  `cdf_map_quadObj_eq_zero_of_nonpos`, `strictMonoOn_cdf_map_quadObj`: atomlessness and strict
  monotonicity of the pushforward cumulative distribution function on `[0, ∞)`.

## Source correspondence

* `camera_ready_main.tex`:
  quadratic objective and tie-vanishing under `X ∼ N(m, C)`.
* `camera_ready/convergence_C.tex` and `convergence_m.tex`:
  moments, spectral sandwiches, condition number, Rayleigh bounds, and convergence transfers.
* `camera_ready/appendix.tex`:
  standardized quadratic expansion, fourth cumulant identity, and `μ_{(4)} ≤ 15 μ_{(2)}^2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  Nat NNReal ENNReal Topology

namespace Papers.arxiv_2606_17523

section QuadObj
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic objective function `f(x) = xᵀ A x = ⟪x, A x⟫_ℝ` on `EuclideanSpace ℝ ι`. -/
def quadObj (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ := ⟪x, A.toEuclideanLin x⟫_ℝ

/-- Defining formula for `quadObj`. -/
theorem quadObj_def (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadObj A x = ⟪x, A.toEuclideanLin x⟫_ℝ := by rfl

/-- Evaluation of `quadObj` as a real Euclidean inner product. -/
@[simp, grind =]
theorem quadObj_apply (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadObj A x = ⟪x, A.toEuclideanLin x⟫_ℝ := by rfl

/-- Any quadratic form vanishes at the origin. -/
theorem quadObj_zero (A : Matrix ι ι ℝ) : quadObj A (0 : EuclideanSpace ℝ ι) = 0 := by simp

private lemma quadObj_eq_dotProduct (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadObj A x = star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  rw [quadObj_def, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, RCLike.inner_apply, starRingEnd_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- A positive semidefinite matrix induces a nonnegative quadratic objective. -/
theorem quadObj_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ quadObj A x := by
  rw [quadObj_eq_dotProduct]; exact hA.dotProduct_mulVec_nonneg x.ofLp

/-- A positive definite matrix induces a strictly positive quadratic objective away from `0`. -/
theorem quadObj_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < quadObj A x := by
  rw [quadObj_eq_dotProduct]; exact hA.dotProduct_mulVec_pos ((WithLp.ofLp_eq_zero 2).not.mpr hx)

/-- For positive definite `A`, the quadratic objective vanishes if and only if `x = 0`. -/
theorem quadObj_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ ι} :
    quadObj A x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hx; exact (quadObj_pos hA hx).ne' h

/-- The quadratic objective `quadObj A` is continuous on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem continuous_quadObj (A : Matrix ι ι ℝ) : Continuous (quadObj A) := by
  have h : quadObj A = fun x ↦ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ := by ext x; simp
  rw [h]; fun_prop

/-- The quadratic objective `quadObj A` is Borel measurable on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem measurable_quadObj (A : Matrix ι ι ℝ) : Measurable (quadObj A) :=
  (continuous_quadObj A).measurable

end QuadObj

section Sandwiches
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `√A`-scaled covariance sandwich `Σ = √A C √A`. -/
def scaledCov (A C : Matrix ι ι ℝ) : Matrix ι ι ℝ := CFC.sqrt A * C * CFC.sqrt A

/-- Defining formula for `scaledCov`. -/
theorem scaledCov_def (A C : Matrix ι ι ℝ) :
    scaledCov A C = CFC.sqrt A * C * CFC.sqrt A := by rfl

/-- If `C` is symmetric (Hermitian), then `scaledCov A C` is symmetric (Hermitian). -/
theorem isHermitian_scaledCov {A C : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    (scaledCov A C).IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt A hC

/-- If `C` is positive semidefinite, then `scaledCov A C` is positive semidefinite. -/
theorem posSemidef_scaledCov {A C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (scaledCov A C).PosSemidef := by
  rw [scaledCov_def]
  nth_rw 1 [← (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq]
  exact hC.conjTranspose_mul_mul_same (CFC.sqrt A)

/-- If both `A` and `C` are positive definite, then `scaledCov A C` is positive definite. -/
theorem posDef_scaledCov {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    (scaledCov A C).PosDef := by
  rw [scaledCov_def]
  have hunit : IsUnit (CFC.sqrt A) := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hstar : star (CFC.sqrt A) = CFC.sqrt A := by
    rw [Matrix.star_eq_conjTranspose, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq]
  nth_rw 1 [← hstar]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hC

/-- Cyclicity of trace identifies `(scaledCov A C).trace` with `(A * C).trace` for PSD `A`. -/
theorem trace_scaledCov {A C : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (scaledCov A C).trace = (A * C).trace := by
  rw [scaledCov_def, hA.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm]

/-- Cyclicity of trace identifies `(scaledCov A C * scaledCov A C).trace` with
`(A * C * (A * C)).trace` for positive semidefinite `A`. -/
theorem trace_scaledCov_sq {A C : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (scaledCov A C * scaledCov A C).trace = (A * C * (A * C)).trace := by
  rw [scaledCov_def, hA.trace_sqrt_mul_mul_sqrt_mul_self]
  calc
    (C * A * C * A).trace = (C * (A * C * A)).trace := by simp only [Matrix.mul_assoc]
    _ = (A * C * A * C).trace := Matrix.trace_mul_comm C (A * C * A)
    _ = (A * C * (A * C)).trace := by simp only [Matrix.mul_assoc]

/-- The whitened objective matrix `B = √C A √C`. -/
def whitenedObj (A C : Matrix ι ι ℝ) : Matrix ι ι ℝ := CFC.sqrt C * A * CFC.sqrt C

/-- Defining formula for `whitenedObj`. -/
theorem whitenedObj_def (A C : Matrix ι ι ℝ) :
    whitenedObj A C = CFC.sqrt C * A * CFC.sqrt C := by rfl

/-- If `A` is symmetric (Hermitian), then `whitenedObj A C` is symmetric (Hermitian). -/
theorem isHermitian_whitenedObj {A C : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (whitenedObj A C).IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt C hA

/-- If `A` is positive semidefinite, then `whitenedObj A C` is positive semidefinite. -/
theorem posSemidef_whitenedObj {A C : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (whitenedObj A C).PosSemidef := posSemidef_scaledCov (A := C) hA

/-- If both `A` and `C` are positive definite, then `whitenedObj A C` is positive definite. -/
theorem posDef_whitenedObj {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    (whitenedObj A C).PosDef := posDef_scaledCov hC hA

/-- For positive semidefinite `A`, `scaledCov A C` and `A * C` have the same characteristic
polynomial. -/
theorem charpoly_scaledCov_eq_mul {A C : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (scaledCov A C).charpoly = (A * C).charpoly := by
  rw [scaledCov_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- For positive semidefinite `C`, `whitenedObj A C` and `A * C` have the same characteristic
polynomial. -/
theorem charpoly_whitenedObj_eq_mul {A C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (whitenedObj A C).charpoly = (A * C).charpoly := by
  rw [whitenedObj_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self C hC.nonneg, Matrix.charpoly_mul_comm]

/-- For positive semidefinite `A`, `scaledCov A C` and `A * C` have the same real spectrum. -/
theorem spectrum_scaledCov_eq_mul {A C : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    spectrum ℝ (scaledCov A C) = spectrum ℝ (A * C) := by
  ext r; simp [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_scaledCov_eq_mul hA]

/-- For positive semidefinite `C`, `whitenedObj A C` and `A * C` have the same real spectrum. -/
theorem spectrum_whitenedObj_eq_mul {A C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    spectrum ℝ (whitenedObj A C) = spectrum ℝ (A * C) := by
  ext r; simp [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_whitenedObj_eq_mul hC]

/-- Largest real spectral value `λ_max(A C)` of `A * C`. -/
def lambdaMax (A C : Matrix ι ι ℝ) : ℝ := sSup (spectrum ℝ (A * C))

/-- Smallest real spectral value `λ_min(A C)` of `A * C`. -/
def lambdaMin (A C : Matrix ι ι ℝ) : ℝ := sInf (spectrum ℝ (A * C))

/-- Spectral condition number `Cond(A C) = λ_max(A C) / λ_min(A C)`. -/
def condNum (A C : Matrix ι ι ℝ) : ℝ := lambdaMax A C / lambdaMin A C

/-- Defining formula for `lambdaMax`. -/
theorem lambdaMax_def (A C : Matrix ι ι ℝ) : lambdaMax A C = sSup (spectrum ℝ (A * C)) := by rfl

/-- Defining formula for `lambdaMin`. -/
theorem lambdaMin_def (A C : Matrix ι ι ℝ) : lambdaMin A C = sInf (spectrum ℝ (A * C)) := by rfl

/-- Defining formula for `condNum`. -/
theorem condNum_def (A C : Matrix ι ι ℝ) : condNum A C = lambdaMax A C / lambdaMin A C := by rfl

private lemma spectrum_mul_eq_range_eigenvalues_scaledCov {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    spectrum ℝ (A * C) = Set.range (posSemidef_scaledCov (A := A) hC).isHermitian.eigenvalues := by
  rw [← spectrum_scaledCov_eq_mul hA,
    (posSemidef_scaledCov (A := A) hC).isHermitian.spectrum_real_eq_range_eigenvalues]

private lemma eigenvalues_scaledCov_le_lambdaMax {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (i : ι) :
    (posSemidef_scaledCov (A := A) hC).isHermitian.eigenvalues i ≤ lambdaMax A C := by
  rw [lambdaMax_def, spectrum_mul_eq_range_eigenvalues_scaledCov hA hC]
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)

private lemma lambdaMin_le_eigenvalues_scaledCov {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (i : ι) :
    lambdaMin A C ≤ (posSemidef_scaledCov (A := A) hC).isHermitian.eigenvalues i := by
  rw [lambdaMin_def, spectrum_mul_eq_range_eigenvalues_scaledCov hA hC]
  exact csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)

private lemma quadObj_scaledCov_eq_sum_eigenvalues {A C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (M : EuclideanSpace ℝ ι) :
    let hSig := posSemidef_scaledCov (A := A) hC
    let b := hSig.isHermitian.eigenvectorBasis
    quadObj (scaledCov A C) M = ∑ i, hSig.isHermitian.eigenvalues i * ‖⟪b i, M⟫_ℝ‖ ^ 2 := by
  intro hSig b
  have hM : M = ∑ i, ⟪b i, M⟫_ℝ • b i := (b.sum_repr' M).symm
  conv_lhs => rw [quadObj_def, hM]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    hSig.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun i ↦ ⟪b i, M⟫_ℝ)

/-- For positive semidefinite `A` and `C`, `Tr(A C) ≤ d * λ_max(A C)`. -/
theorem trace_mul_le_card_mul_lambdaMax {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (A * C).trace ≤ (Fintype.card ι : ℝ) * lambdaMax A C := by
  have hSig := posSemidef_scaledCov (A := A) hC
  rw [← trace_scaledCov hA, hSig.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact (Finset.sum_le_sum fun i _ ↦ eigenvalues_scaledCov_le_lambdaMax hA hC i).trans_eq (by simp)

/-- Lower Rayleigh bound `λ_min(A C) ‖M‖² ≤ Mᵀ (√A C √A) M` on `scaledCov A C`. -/
theorem lambdaMin_mul_norm_sq_le_quadObj_scaledCov {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (M : EuclideanSpace ℝ ι) :
    lambdaMin A C * ‖M‖ ^ 2 ≤ quadObj (scaledCov A C) M := by
  let b := (posSemidef_scaledCov (A := A) hC).isHermitian.eigenvectorBasis
  have hnorm : ‖M‖ ^ 2 = ∑ i, ‖⟪b i, M⟫_ℝ‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_inner_right M).symm
  rw [hnorm, Finset.mul_sum, quadObj_scaledCov_eq_sum_eigenvalues hC M]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (lambdaMin_le_eigenvalues_scaledCov hA hC i) (sq_nonneg _)

/-- Upper Rayleigh bound `Mᵀ (√A C √A) M ≤ λ_max(A C) ‖M‖²` on `scaledCov A C`. -/
theorem quadObj_scaledCov_le_lambdaMax_mul_norm_sq {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (M : EuclideanSpace ℝ ι) :
    quadObj (scaledCov A C) M ≤ lambdaMax A C * ‖M‖ ^ 2 := by
  let b := (posSemidef_scaledCov (A := A) hC).isHermitian.eigenvectorBasis
  have hnorm : ‖M‖ ^ 2 = ∑ i, ‖⟪b i, M⟫_ℝ‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_inner_right M).symm
  rw [hnorm, Finset.mul_sum, quadObj_scaledCov_eq_sum_eigenvalues hC M]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_scaledCov_le_lambdaMax hA hC i) (sq_nonneg _)

/-- Spectral lower bound `λ_min(A C) (Mᵀ Σ M) ≤ ‖Σ M‖²` on `Σ = scaledCov A C`. -/
theorem lambdaMin_mul_quadObj_scaledCov_le_norm_sq {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (M : EuclideanSpace ℝ ι) :
    lambdaMin A C * quadObj (scaledCov A C) M ≤ ‖(scaledCov A C).toEuclideanLin M‖ ^ 2 := by
  have hSig := posSemidef_scaledCov (A := A) hC
  let b := hSig.isHermitian.eigenvectorBasis
  have hM : M = ∑ i, ⟪b i, M⟫_ℝ • b i := (b.sum_repr' M).symm
  have hlin : (scaledCov A C).toEuclideanLin M =
      ∑ i, (hSig.isHermitian.eigenvalues i * ⟪b i, M⟫_ℝ) • b i := by
    conv_lhs => rw [hM]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hSig.isHermitian.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
      smul_smul, mul_comm]
  have hsq : ‖(scaledCov A C).toEuclideanLin M‖ ^ 2 =
      ∑ i, (hSig.isHermitian.eigenvalues i) ^ 2 * ‖⟪b i, M⟫_ℝ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hlin, b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, starRingEnd_apply, star_trivial]; ring
  rw [quadObj_scaledCov_eq_sum_eigenvalues hC M, Finset.mul_sum, hsq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  linarith [mul_le_mul_of_nonneg_right (lambdaMin_le_eigenvalues_scaledCov hA hC i)
    (mul_nonneg (hSig.eigenvalues_nonneg i) (sq_nonneg ‖⟪b i, M⟫_ℝ‖))]

end Sandwiches

section SpectralBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma exists_eigenvalue_scaledCov_eq_lambdaMax {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    ∃ i : ι, (posSemidef_scaledCov (A := A) hC).isHermitian.eigenvalues i = lambdaMax A C := by
  rw [lambdaMax_def, spectrum_mul_eq_range_eigenvalues_scaledCov hA hC]
  exact (Set.range_nonempty _).csSup_mem (Set.finite_range _)

private lemma exists_eigenvalue_scaledCov_eq_lambdaMin {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    ∃ i : ι, (posSemidef_scaledCov (A := A) hC).isHermitian.eigenvalues i = lambdaMin A C := by
  rw [lambdaMin_def, spectrum_mul_eq_range_eigenvalues_scaledCov hA hC]
  exact (Set.range_nonempty _).csInf_mem (Set.finite_range _)

/-- On a nonempty index type, `λ_max(A C)` equals the Euclidean operator norm `‖scaledCov A C‖`. -/
theorem lambdaMax_eq_opNorm_scaledCov {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) : lambdaMax A C = ‖scaledCov A C‖ := by
  have hgram : (CFC.sqrt C * CFC.sqrt A)ᴴ * (CFC.sqrt C * CFC.sqrt A) = scaledCov A C := by
    rw [Matrix.conjTranspose_mul, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt C) (CFC.sqrt C), CFC.sqrt_mul_sqrt_self C hC.nonneg,
      ← Matrix.mul_assoc, scaledCov_def]
  have hgreat := Matrix.isGreatest_spectrum_conjTranspose_mul_self (CFC.sqrt C * CFC.sqrt A)
  rw [hgram, spectrum_scaledCov_eq_mul hA] at hgreat
  rw [lambdaMax_def, hgreat.csSup_eq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hgram]

/-- On a nonempty index type, `λ_max(A C)` equals the Euclidean operator norm
`‖whitenedObj A C‖`. -/
theorem lambdaMax_eq_opNorm_whitenedObj {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) : lambdaMax A C = ‖whitenedObj A C‖ := by
  have hspec : spectrum ℝ (A * C) = spectrum ℝ (C * A) := by
    rw [← spectrum_scaledCov_eq_mul hA, ← spectrum_whitenedObj_eq_mul hA]; rfl
  rw [lambdaMax_def, hspec, ← lambdaMax_def, lambdaMax_eq_opNorm_scaledCov hC hA]; rfl

/-- The squared Euclidean operator norm of `√A √C` equals `λ_max(A C)`. -/
theorem opNorm_sqrt_mul_sqrt_sq {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) : ‖CFC.sqrt A * CFC.sqrt C‖ ^ 2 = lambdaMax A C := by
  have hgram : (CFC.sqrt A * CFC.sqrt C)ᴴ * (CFC.sqrt A * CFC.sqrt C) = whitenedObj A C := by
    rw [Matrix.conjTranspose_mul, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.nonneg,
      ← Matrix.mul_assoc, whitenedObj_def]
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hgram, lambdaMax_eq_opNorm_whitenedObj hA hC]

/-- For positive definite `A` and `C` on a nonempty space, `λ_min(A C) > 0`. -/
theorem lambdaMin_pos {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    0 < lambdaMin A C := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_scaledCov_eq_lambdaMin hA.posSemidef hC.posSemidef
  rw [← hi]; exact (posDef_scaledCov hA hC).eigenvalues_pos i

/-- On a nonempty space with positive semidefinite `A` and `C`, `λ_min(A C) ≤ λ_max(A C)`. -/
theorem lambdaMin_le_lambdaMax {A C : Matrix ι ι ℝ} (hA : A.PosSemidef) (hC : C.PosSemidef) :
    lambdaMin A C ≤ lambdaMax A C := by
  let ⟨i⟩ := ‹Nonempty ι›
  exact (lambdaMin_le_eigenvalues_scaledCov hA hC i).trans
    (eigenvalues_scaledCov_le_lambdaMax hA hC i)

/-- For positive definite `A` and `C` on a nonempty space, `λ_max(A C) > 0`. -/
theorem lambdaMax_pos {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    0 < lambdaMax A C :=
  (lambdaMin_pos hA hC).trans_le (lambdaMin_le_lambdaMax hA.posSemidef hC.posSemidef)

/-- For positive definite `A` and `C` on a nonempty space, the spectral condition number is at
least `1`. -/
theorem one_le_condNum {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    1 ≤ condNum A C := by
  rw [condNum_def, one_le_div (lambdaMin_pos hA hC)]
  exact lambdaMin_le_lambdaMax hA.posSemidef hC.posSemidef

/-- For positive semidefinite `A` and `C` on a nonempty space, `λ_max(A C) ≤ Tr(A C)`. -/
theorem lambdaMax_le_trace_mul {A C : Matrix ι ι ℝ} (hA : A.PosSemidef) (hC : C.PosSemidef) :
    lambdaMax A C ≤ (A * C).trace := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_scaledCov_eq_lambdaMax hA hC
  have hSig := posSemidef_scaledCov (A := A) hC
  rw [← hi, ← trace_scaledCov hA, hSig.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.single_le_sum (fun j _ ↦ hSig.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- For positive semidefinite `A` and `C` on a nonempty space, `λ_max(A C)^2 ≤ Tr((A C)^2)`. -/
theorem lambdaMax_sq_le_trace_mul_sq {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) : lambdaMax A C ^ 2 ≤ (A * C * (A * C)).trace := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_scaledCov_eq_lambdaMax hA hC
  have hSig := posSemidef_scaledCov (A := A) hC
  rw [← hi, ← trace_scaledCov_sq hA, ← sq, hSig.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Any positive scalar multiple `c • A⁻¹` of the inverse Hessian achieves condition number `1`. -/
theorem condNum_smul_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    condNum A (c • A⁻¹) = 1 := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hmul : A * (c • A⁻¹) = Matrix.diagonal (fun _ : ι ↦ c) := by
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv A hdet, ← Matrix.diagonal_one,
      ← Matrix.diagonal_smul, Pi.smul_def]; simp
  have hspec : spectrum ℝ (Matrix.diagonal (fun _ : ι ↦ c)) = {c} := by ext r; simp
  rw [condNum_def, lambdaMax_def, lambdaMin_def, hmul, hspec, csSup_singleton, csInf_singleton,
    div_self hc.ne']

/-- In dimension `1` (a nonempty subsingleton index type), every pair of positive definite matrices
has condition number `1`. -/
theorem condNum_eq_one_of_subsingleton [Subsingleton ι] {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) : condNum A C = 1 := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hSig := posDef_scaledCov hA hC
  have hsub : Set.range hSig.isHermitian.eigenvalues = {hSig.isHermitian.eigenvalues i₀} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_range_self i₀,
      fun _ ⟨j, hj⟩ ↦ hj ▸ congrArg _ (Subsingleton.elim j i₀)⟩
  rw [condNum_def, lambdaMax_def, lambdaMin_def,
    spectrum_mul_eq_range_eigenvalues_scaledCov hA.posSemidef hC.posSemidef,
    hsub, csSup_singleton, csInf_singleton, div_self (hSig.eigenvalues_pos i₀).ne']

end SpectralBounds

section ConvergenceMatrix
variable {ι : Type*} [Fintype ι]

/-- For positive definite `A` and positive semidefinite `C t`, if `Tr((A * C t)^2) → 0`, then
`A * C t → 0`. -/
theorem tendsto_mul_zero_of_tendsto_trace_mul_sq {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {C : ℕ → Matrix ι ι ℝ} (hC : ∀ t, (C t).PosSemidef)
    (htr : Tendsto (fun t ↦ (A * C t * (A * C t)).trace) atTop (𝓝 0)) :
    Tendsto (fun t ↦ A * C t) atTop (𝓝 0) := by
  classical
  have hSig_tendsto : Tendsto (fun t ↦ scaledCov A (C t)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    refine squeeze_zero_norm (fun t ↦ ?_)
      (by simpa using (Real.continuous_sqrt.tendsto 0).comp htr)
    dsimp only [Function.comp_apply]
    have hsym : (scaledCov A (C t))ᵀ = scaledCov A (C t) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (isHermitian_scaledCov (hC t).isHermitian).eq]
    rw [Real.norm_eq_abs]
    exact (Matrix.abs_apply_le_sqrt_trace_mul_transpose (scaledCov A (C t)) i j).trans_eq
      (by rw [hsym, trace_scaledCov_sq hA.posSemidef])
  have hsqrt_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdet_sqrt : IsUnit (CFC.sqrt A).det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hpos := hA.det_pos
    rw [← hsqrt_sq, Matrix.det_mul, h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hrec : (fun t ↦ A * C t) = fun t ↦ CFC.sqrt A * scaledCov A (C t) * (CFC.sqrt A)⁻¹ := by
    ext t : 1
    rw [scaledCov_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsqrt_sq,
      Matrix.mul_assoc (A * C t) (CFC.sqrt A) (CFC.sqrt A)⁻¹,
      Matrix.mul_nonsing_inv (CFC.sqrt A) hdet_sqrt, Matrix.mul_one]
  rw [hrec]
  exact (((continuous_const.mul continuous_id).mul continuous_const).tendsto' 0 0 (by simp)).comp
    hSig_tendsto

/-- For positive definite `A`, `A * C t → 0` implies `C t → 0`. -/
theorem tendsto_cov_zero_of_tendsto_mul_zero {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {C : ℕ → Matrix ι ι ℝ} (h : Tendsto (fun t ↦ A * C t) atTop (𝓝 0)) :
    Tendsto C atTop (𝓝 0) := by
  classical
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hrec : C = fun t ↦ A⁻¹ * (A * C t) := by
    ext t : 1; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
  rw [hrec]
  exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).comp h

end ConvergenceMatrix

section ConvergenceDecidable
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive definite `A`, `A * C t → 0` implies `scaledCov A (C t) → 0`. -/
theorem tendsto_scaledCov_zero_of_tendsto_mul_zero {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {C : ℕ → Matrix ι ι ℝ} (h : Tendsto (fun t ↦ A * C t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ scaledCov A (C t)) atTop (𝓝 0) :=
  (((continuous_const.mul continuous_id).mul continuous_const).tendsto' 0 0 (by simp)).comp
    (tendsto_cov_zero_of_tendsto_mul_zero hA h)

/-- For positive definite `A`, `quadObj A (m t) → 0` implies `m t → 0`. -/
theorem tendsto_zero_of_tendsto_quadObj_zero {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {m : ℕ → EuclideanSpace ℝ ι} (h : Tendsto (fun t ↦ quadObj A (m t)) atTop (𝓝 0)) :
    Tendsto m atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · exact tendsto_const_nhds.congr fun t ↦ Subsingleton.elim 0 (m t)
  · have hpos : 0 < lambdaMin A 1 := lambdaMin_pos hA Matrix.PosDef.one
    have hscaled : scaledCov A 1 = A := by
      rw [scaledCov_def, Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    have hbound : ∀ t, ‖m t‖ ≤ √(quadObj A (m t) / lambdaMin A 1) := fun t ↦ by
      have hray := lambdaMin_mul_norm_sq_le_quadObj_scaledCov hA.posSemidef Matrix.PosSemidef.one
        (m t)
      rw [hscaled] at hray
      simpa [Real.sqrt_sq (norm_nonneg (m t))] using
        Real.sqrt_le_sqrt ((le_div_iff₀' hpos).mpr hray)
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    refine squeeze_zero (fun t ↦ norm_nonneg (m t)) hbound ?_
    exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp
      (by simpa only [zero_div] using h.div_const (lambdaMin A 1))

end ConvergenceDecidable

section PiIndepMoments
variable {ι : Type*} [Fintype ι]

private lemma integrable_pow_gaussianReal_zero_one (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 1) :=
  (IsGaussian.memLp_id (gaussianReal 0 1) k (by simp)).integrable_norm_pow'.mono'
    (by fun_prop) (ae_of_all _ fun _ ↦ by simp [norm_pow])

private lemma integrable_coord_poly_gaussianReal (a b : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ (a * (t ^ 2 - 1) + 2 * b * t) ^ k) (gaussianReal 0 1) := by
  have hm := IsGaussian.memLp_id (gaussianReal 0 1) (2 * (2 * k : ℕ) : ℝ≥0∞)
    (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _))
  rw [← memLp_norm_rpow_iff (q := 2) (by fun_prop) (by simp) (by simp),
    mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)] at hm
  have ht2 : MemLp (fun t : ℝ ↦ t ^ 2) k (gaussianReal 0 1) :=
    (hm.mono' (by fun_prop) (ae_of_all _ fun _ ↦ by simp)).mono_exponent
      (by exact_mod_cast Nat.le_mul_of_pos_left k two_pos)
  have ht1 : MemLp (fun t : ℝ ↦ t) k (gaussianReal 0 1) :=
    IsGaussian.memLp_id (gaussianReal 0 1) k (by simp)
  exact (((ht2.sub (memLp_const 1)).const_mul a).add (ht1.const_mul (2 * b)))
    |>.integrable_norm_pow'.mono' (by fun_prop) (ae_of_all _ fun _ ↦ by simp [norm_pow])

private lemma integral_poly_eight (c : ℕ → ℝ) :
    ∫ t : ℝ, (∑ k ∈ Finset.range 9, c k * t ^ k) ∂gaussianReal 0 1 =
      c 0 + c 2 + 3 * c 4 + 15 * c 6 + 105 * c 8 := by
  have hodd : ∀ n : ℕ, ∫ t : ℝ, t ^ (2 * n + 1) ∂gaussianReal 0 1 = 0 := fun n ↦ by
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n
  have heven : ∀ n : ℕ, ∫ t : ℝ, t ^ (2 * n) ∂gaussianReal 0 1 = (2 * n - 1 : ℕ)‼ := fun n ↦ by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n
  have h1 : ∫ t : ℝ, t ^ 1 ∂gaussianReal 0 1 = 0 := hodd 0
  have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [show (2 * 1 - 1 : ℕ)‼ = 1 by decide] using heven 1
  have h3 : ∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 = 0 := hodd 1
  have h4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa [show (2 * 2 - 1 : ℕ)‼ = 3 by decide] using heven 2
  have h5 : ∫ t : ℝ, t ^ 5 ∂gaussianReal 0 1 = 0 := hodd 2
  have h6 : ∫ t : ℝ, t ^ 6 ∂gaussianReal 0 1 = 15 := by
    simpa [show (2 * 3 - 1 : ℕ)‼ = 15 by decide] using heven 3
  have h7 : ∫ t : ℝ, t ^ 7 ∂gaussianReal 0 1 = 0 := hodd 3
  have h8 : ∫ t : ℝ, t ^ 8 ∂gaussianReal 0 1 = 105 := by
    simpa [show (2 * 4 - 1 : ℕ)‼ = 105 by decide] using heven 4
  rw [integral_finsetSum _ fun k _ ↦ (integrable_pow_gaussianReal_zero_one k).const_mul _]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    integral_const_mul, pow_zero, integral_const, probReal_univ, smul_eq_mul,
    h1, h2, h3, h4, h5, h6, h7, h8]; ring

private lemma sum_indep_moments_pi (lam w : ι → ℝ) (s : Finset ι) :
    let ν : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
    let Y : ι → (ι → ℝ) → ℝ := fun i ξ ↦ lam i * (ξ i ^ 2 - 1) + 2 * w i * ξ i
    (∀ k ≤ 4, Integrable (fun ξ ↦ (∑ i ∈ s, Y i ξ) ^ k) ν) ∧
    (∫ ξ, (∑ i ∈ s, Y i ξ) ∂ν = 0) ∧
    (∫ ξ, (∑ i ∈ s, Y i ξ) ^ 2 ∂ν = ∑ i ∈ s, (2 * lam i ^ 2 + 4 * w i ^ 2)) ∧
    (∫ ξ, (∑ i ∈ s, Y i ξ) ^ 4 ∂ν =
      3 * (∑ i ∈ s, (2 * lam i ^ 2 + 4 * w i ^ 2)) ^ 2 +
        48 * ∑ i ∈ s, (lam i ^ 4 + 4 * lam i ^ 2 * w i ^ 2)) := by
  classical
  intro ν Y
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ by unfold Y; fun_prop
  have hY_indep : iIndepFun Y ν :=
    iIndepFun_pi (X := fun i t ↦ lam i * (t ^ 2 - 1) + 2 * w i * t) fun _ ↦ by fun_prop
  have hY_int : ∀ (i : ι) (k : ℕ), Integrable (fun ξ ↦ Y i ξ ^ k) ν := fun i k ↦
    (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i)
      |>.integrable_comp_of_integrable (integrable_coord_poly_gaussianReal (lam i) (w i) k)
  have hY_eval_int : ∀ (i : ι) (g : ℝ → ℝ), Measurable g →
      ∫ ξ, g (ξ i) ∂ν = ∫ t, g t ∂gaussianReal 0 1 := fun i g hg ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
  have hY_one : ∀ i, ∫ ξ, Y i ξ ∂ν = 0 := fun i ↦ by
    let c : ℕ → ℝ := fun | 0 => -lam i | 1 => 2 * w i | 2 => lam i | _ => 0
    rw [hY_eval_int i (fun t ↦ lam i * (t ^ 2 - 1) + 2 * w i * t) (by fun_prop),
      show (fun t : ℝ ↦ lam i * (t ^ 2 - 1) + 2 * w i * t) =
        fun t ↦ ∑ k ∈ Finset.range 9, c k * t ^ k by ext t; simp [Finset.sum_range_succ, c]; ring,
      integral_poly_eight]; simp [c]
  have hY_two : ∀ i, ∫ ξ, Y i ξ ^ 2 ∂ν = 2 * lam i ^ 2 + 4 * w i ^ 2 := fun i ↦ by
    let c : ℕ → ℝ := fun
      | 0 => lam i ^ 2 | 1 => -4 * lam i * w i | 2 => 4 * w i ^ 2 - 2 * lam i ^ 2
      | 3 => 4 * lam i * w i | 4 => lam i ^ 2 | _ => 0
    rw [hY_eval_int i (fun t ↦ (lam i * (t ^ 2 - 1) + 2 * w i * t) ^ 2) (by fun_prop),
      show (fun t : ℝ ↦ (lam i * (t ^ 2 - 1) + 2 * w i * t) ^ 2) =
        fun t ↦ ∑ k ∈ Finset.range 9, c k * t ^ k by ext t; simp [Finset.sum_range_succ, c]; ring,
      integral_poly_eight]; simp [c]; ring
  have hY_four : ∀ i, ∫ ξ, Y i ξ ^ 4 ∂ν =
      3 * (2 * lam i ^ 2 + 4 * w i ^ 2) ^ 2 +
        48 * (lam i ^ 4 + 4 * lam i ^ 2 * w i ^ 2) := fun i ↦ by
    let c : ℕ → ℝ := fun
      | 0 => lam i ^ 4 | 1 => -8 * lam i ^ 3 * w i | 2 => 24 * lam i ^ 2 * w i ^ 2 - 4 * lam i ^ 4
      | 3 => 24 * lam i ^ 3 * w i - 32 * lam i * w i ^ 3
      | 4 => 6 * lam i ^ 4 - 48 * lam i ^ 2 * w i ^ 2 + 16 * w i ^ 4
      | 5 => 32 * lam i * w i ^ 3 - 24 * lam i ^ 3 * w i
      | 6 => 24 * lam i ^ 2 * w i ^ 2 - 4 * lam i ^ 4 | 7 => 8 * lam i ^ 3 * w i
      | 8 => lam i ^ 4 | _ => 0
    rw [hY_eval_int i (fun t ↦ (lam i * (t ^ 2 - 1) + 2 * w i * t) ^ 4) (by fun_prop),
      show (fun t : ℝ ↦ (lam i * (t ^ 2 - 1) + 2 * w i * t) ^ 4) =
        fun t ↦ ∑ k ∈ Finset.range 9, c k * t ^ k by ext t; simp [Finset.sum_range_succ, c]; ring,
      integral_poly_eight]; simp [c]; ring
  induction s using Finset.induction_on with
  | empty => refine ⟨fun k _ ↦ by cases k <;> simp, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨hintS, hm1S, hm2S, hm4S⟩
    have hindSU : IndepFun (fun ξ ↦ ∑ j ∈ s, Y j ξ) (Y a) ν := by
      rw [← (by ext ξ; simp : (∑ j ∈ s, Y j) = fun ξ ↦ ∑ j ∈ s, Y j ξ)]
      exact hY_indep.indepFun_finsetSum_of_notMem hY_meas ha
    have hind_pow : ∀ p q : ℕ, ∫ ξ, Y a ξ ^ p * (∑ j ∈ s, Y j ξ) ^ q ∂ν =
        (∫ ξ, Y a ξ ^ p ∂ν) * (∫ ξ, (∑ j ∈ s, Y j ξ) ^ q ∂ν) := fun p q ↦
      (hindSU.symm.comp (measurable_id.pow_const p) (measurable_id.pow_const q))
        |>.integral_fun_mul_eq_mul_integral ((hY_meas a).pow_const p).aestronglyMeasurable
          ((Finset.measurable_sum s fun j _ ↦ hY_meas j).pow_const q).aestronglyMeasurable
    have hint_prod : ∀ p q : ℕ, q ≤ 4 → Integrable (fun ξ ↦ Y a ξ ^ p * (∑ j ∈ s, Y j ξ) ^ q) ν :=
      fun p q hq ↦ (hindSU.symm.comp (measurable_id.pow_const p) (measurable_id.pow_const q))
        |>.integrable_mul (hY_int a p) (hintS q hq)
    have hbinom_k : ∀ k : ℕ, (fun ξ ↦ (∑ i ∈ insert a s, Y i ξ) ^ k) =
        fun ξ ↦ ∑ p ∈ Finset.range (k + 1),
          (Nat.choose k p : ℝ) * (Y a ξ ^ p * (∑ j ∈ s, Y j ξ) ^ (k - p)) := fun k ↦ by
      ext ξ; rw [Finset.sum_insert ha, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_ins : ∀ k ≤ 4, Integrable (fun ξ ↦ (∑ i ∈ insert a s, Y i ξ) ^ k) ν := fun k hk ↦ by
      rw [hbinom_k k]
      exact integrable_finsetSum _ fun p _ ↦ (hint_prod p (k - p) (by omega)).const_mul _
    refine ⟨hint_ins, ?_, ?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add (by simpa only [pow_one] using hY_int a 1)
        (by simpa only [pow_one] using hintS 1 (by omega)), hY_one a, hm1S, add_zero]
    · rw [hbinom_k 2, integral_finsetSum _ fun p _ ↦ (hint_prod p (2 - p) (by omega)).const_mul _]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        integral_const_mul, hind_pow, pow_zero, pow_one, integral_const, probReal_univ,
        smul_eq_mul, hY_one a, hY_two a, hm2S, Finset.sum_insert ha]
      norm_num [Nat.choose, hm1S]; ring
    · rw [hbinom_k 4, integral_finsetSum _ fun p _ ↦ (hint_prod p (4 - p) (by omega)).const_mul _]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        integral_const_mul, hind_pow, pow_zero, pow_one, integral_const, probReal_univ,
        smul_eq_mul, hY_one a, hY_two a, hm2S, hY_four a, hm4S, Finset.sum_insert ha]
      norm_num [Nat.choose, hm1S]; ring

end PiIndepMoments

section Moments
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expected quadratic objective `V(P) = ∫ x, quadObj A x ∂P`. -/
def expectedObj (A : Matrix ι ι ℝ) (P : Measure (EuclideanSpace ℝ ι)) : ℝ := ∫ x, quadObj A x ∂P

/-- Defining formula for `expectedObj`. -/
theorem expectedObj_def (A : Matrix ι ι ℝ) (P : Measure (EuclideanSpace ℝ ι)) :
    expectedObj A P = ∫ x, quadObj A x ∂P := by rfl

/-- Centered `k`-th moment `μ_{(k)} = ∫ x, (quadObj A x - expectedObj A P) ^ k ∂P` of the quadratic
objective under `P`. -/
def centralObjMoment (A : Matrix ι ι ℝ) (P : Measure (EuclideanSpace ℝ ι)) (k : ℕ) : ℝ :=
  ∫ x, (quadObj A x - expectedObj A P) ^ k ∂P

/-- Defining formula for `centralObjMoment`. -/
theorem centralObjMoment_def (A : Matrix ι ι ℝ) (P : Measure (EuclideanSpace ℝ ι)) (k : ℕ) :
    centralObjMoment A P k = ∫ x, (quadObj A x - expectedObj A P) ^ k ∂P := by rfl

/-- Standardized expansion of `quadObj A (m + √C z)` into constant, linear, and whitened quadratic
terms for symmetric `A`. -/
theorem quadObj_add_sqrt {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (C : Matrix ι ι ℝ) (m z : EuclideanSpace ℝ ι) :
    quadObj A (m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z) =
      quadObj A m + 2 * ⟪(CFC.sqrt C * A).toEuclideanLin m, z⟫_ℝ +
        quadObj (whitenedObj A C) z := by
  have hAsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hCsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  set y : EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z
  have hy_lin : y = (CFC.sqrt C).toEuclideanLin z := Matrix.toEuclideanCLM_apply (CFC.sqrt C) z
  have hquad_y : ⟪y, A.toEuclideanLin y⟫_ℝ = quadObj (whitenedObj A C) z := by
    simpa [y, whitenedObj_def, quadObj_def] using
      Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin C A z
  have hcross1 : ⟪m, A.toEuclideanLin y⟫_ℝ = ⟪(CFC.sqrt C * A).toEuclideanLin m, z⟫_ℝ := by
    rw [← hAsym m y, hy_lin, real_inner_comm, hCsym z (A.toEuclideanLin m), real_inner_comm]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hcross2 : ⟪y, A.toEuclideanLin m⟫_ℝ = ⟪(CFC.sqrt C * A).toEuclideanLin m, z⟫_ℝ := by
    rw [real_inner_comm, ← hcross1, ← hAsym m y, real_inner_comm]
  rw [quadObj_def, map_add, inner_add_left, inner_add_right, inner_add_right, ← quadObj_def,
    hcross1, hcross2, hquad_y]; ring

/-- Under any multivariate Gaussian measure, `quadObj A` belongs to `L^p` for every finite
exponent `p : ℝ≥0`. -/
theorem memLp_quadObj_multivariateGaussian (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι)
    (C : Matrix ι ι ℝ) (p : ℝ≥0) : MemLp (quadObj A) p (multivariateGaussian m C) := by
  let μ := multivariateGaussian m C
  have hid := IsGaussian.memLp_id μ (2 * (p : ℝ≥0∞))
    (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
  rw [← memLp_norm_rpow_iff (q := 2) (by fun_prop) (by simp) (by simp),
    mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)] at hid
  have hsq : MemLp (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) p μ :=
    hid.mono' (by fun_prop) (ae_of_all _ fun _ ↦ by simp)
  refine (hsq.const_mul ‖A‖).mono' (continuous_quadObj A).measurable.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  calc
    ‖quadObj A x‖ = |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ| := by
      rw [Real.norm_eq_abs, quadObj_def, Matrix.toEuclideanCLM_apply]
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := abs_real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

/-- `quadObj A` is integrable with respect to any multivariate Gaussian measure. -/
theorem integrable_quadObj_multivariateGaussian (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι)
    (C : Matrix ι ι ℝ) : Integrable (quadObj A) (multivariateGaussian m C) :=
  memLp_one_iff_integrable.mp (memLp_quadObj_multivariateGaussian A m C 1)

/-- Every centered power `(quadObj A x - expectedObj A P) ^ k` is integrable under a multivariate
Gaussian law `P = multivariateGaussian m C`. -/
theorem integrable_centralObjMoment_multivariateGaussian (A : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (k : ℕ) :
    Integrable (fun x ↦ (quadObj A x - expectedObj A (multivariateGaussian m C)) ^ k)
      (multivariateGaussian m C) := by
  let μ := multivariateGaussian m C
  have hsub : MemLp (fun x ↦ quadObj A x - expectedObj A μ) (k : ℝ≥0) μ :=
    (memLp_quadObj_multivariateGaussian A m C k).sub (memLp_const (expectedObj A μ))
  exact ((show MemLp (fun x ↦ quadObj A x - expectedObj A μ) (k : ℝ≥0∞) μ from hsub)
    |>.integrable_norm_pow').mono' (by fun_prop)
      (ae_of_all _ fun _ ↦ by rw [norm_pow, Real.norm_eq_abs])

private lemma measurable_whitened_affine (C : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    Measurable (fun ξ : ι → ℝ ↦
      m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (∑ i, ξ i • b i)) :=
  measurable_const.add ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)).measurable.comp
    (Finset.measurable_sum _ fun _ _ ↦ by fun_prop))

private lemma multivariateGaussian_eq_map_pi_whitened {A C : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (m : EuclideanSpace ℝ ι) :
    let hB := isHermitian_whitenedObj (C := C) hA
    let b := hB.eigenvectorBasis
    multivariateGaussian m C = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
      (fun ξ : ι → ℝ ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (∑ i, ξ i • b i)) := by
  intro hB b
  rw [multivariateGaussian, stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map]
  · rfl
  · fun_prop
  · exact Finset.measurable_sum _ fun _ _ ↦ by fun_prop

private lemma quadObj_comp_whitened_eigenbasis {A C : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (m : EuclideanSpace ℝ ι) (ξ : ι → ℝ) :
    let hB := isHermitian_whitenedObj (C := C) hA
    let b := hB.eigenvectorBasis
    let lam := hB.eigenvalues
    let w := fun i ↦ ⟪b i, (CFC.sqrt C * A).toEuclideanLin m⟫_ℝ
    quadObj A (m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (∑ i, ξ i • b i)) =
      quadObj A m + ∑ i, (lam i * ξ i ^ 2 + 2 * w i * ξ i) := by
  intro hB b lam w
  rw [quadObj_add_sqrt hA]
  have hlin : ⟪(CFC.sqrt C * A).toEuclideanLin m, ∑ i, ξ i • b i⟫_ℝ = ∑ i, w i * ξ i := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm]; ring
  have hquad : quadObj (whitenedObj A C) (∑ i, ξ i • b i) = ∑ i, lam i * ξ i ^ 2 := by
    rw [quadObj_def]
    simpa only [lam, RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
      hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis ξ
  rw [hlin, hquad, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma whitened_eigenbasis_sums {A C : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hC : C.PosSemidef) (m : EuclideanSpace ℝ ι) :
    let hB := isHermitian_whitenedObj (C := C) hA
    let b := hB.eigenvectorBasis
    let lam := hB.eigenvalues
    (∑ i, lam i = (A * C).trace) ∧ (∑ i, lam i ^ 2 = (A * C * (A * C)).trace) ∧
    (∑ i, (⟪b i, (CFC.sqrt C * A).toEuclideanLin m⟫_ℝ) ^ 2 =
      ⟪m, (A * C * A).toEuclideanLin m⟫_ℝ) := by
  intro hB b lam
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (whitenedObj A C).trace = ∑ i, lam i := by
      simpa [lam] using hB.trace_eq_sum_eigenvalues
    rw [← h1, whitenedObj_def, hC.trace_sqrt_mul_mul_sqrt]
  · have h1 : (whitenedObj A C ^ 2).trace = ∑ i, lam i ^ 2 := by
      simpa [lam] using hB.trace_pow_eq_sum_eigenvalues_pow 2
    rw [← h1, sq, whitenedObj_def, hC.trace_sqrt_mul_mul_sqrt_mul_self,
      Matrix.mul_assoc (A * C) A C]
  · rw [b.sum_sq_inner_right _, ← real_inner_self_eq_norm_sq]
    have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt C * A) 1 m
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.mul_one] at hinner
    rw [hinner]
    have hconj : (CFC.sqrt C * A)ᴴ * (CFC.sqrt C * A) = A * C * A := by
      rw [Matrix.conjTranspose_mul, hA.eq,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt C) (CFC.sqrt C), CFC.sqrt_mul_sqrt_self C hC.nonneg,
        ← Matrix.mul_assoc]
    rw [hconj]

/-- Expected quadratic objective under `N(m, C)`: `E[Xᵀ A X] = mᵀ A m + Tr(A C)` for symmetric
`A` and positive semidefinite `C`. -/
theorem expectedObj_multivariateGaussian {A C : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hC : C.PosSemidef) (m : EuclideanSpace ℝ ι) :
    expectedObj A (multivariateGaussian m C) = quadObj A m + (A * C).trace := by
  let hB := isHermitian_whitenedObj (C := C) hA
  let b := hB.eigenvectorBasis
  let lam := hB.eigenvalues
  let w : ι → ℝ := fun i ↦ ⟪b i, (CFC.sqrt C * A).toEuclideanLin m⟫_ℝ
  have hmap := multivariateGaussian_eq_map_pi_whitened hA m (C := C)
  obtain ⟨htr, _, _⟩ := whitened_eigenbasis_sums hA hC m
  rw [expectedObj_def, hmap, integral_map]
  · have hfun : (fun ξ : ι → ℝ ↦
        quadObj A (m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (∑ i, ξ i • b i))) =
        fun ξ ↦ (quadObj A m + ∑ i, lam i) + ∑ i, (lam i * (ξ i ^ 2 - 1) + 2 * w i * ξ i) := by
      ext ξ; rw [quadObj_comp_whitened_eigenbasis hA m ξ, add_assoc, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun]
    obtain ⟨hint, hm1, _, _⟩ := sum_indep_moments_pi lam w Finset.univ
    rw [integral_add (integrable_const _) (by simpa only [pow_one] using hint 1 (by omega)),
      integral_const, hm1, add_zero, probReal_univ, one_smul, htr]
  · exact (measurable_whitened_affine C m b).aemeasurable
  · rw [← hmap]; exact (integrable_quadObj_multivariateGaussian A m C).aestronglyMeasurable

private lemma centralObjMoment_eq_integral_pi {A C : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hC : C.PosSemidef) (m : EuclideanSpace ℝ ι) (k : ℕ) :
    let hB := isHermitian_whitenedObj (C := C) hA
    let b := hB.eigenvectorBasis
    let lam := hB.eigenvalues
    let w : ι → ℝ := fun i ↦ ⟪b i, (CFC.sqrt C * A).toEuclideanLin m⟫_ℝ
    centralObjMoment A (multivariateGaussian m C) k =
      ∫ ξ, (∑ i, (lam i * (ξ i ^ 2 - 1) + 2 * w i * ξ i)) ^ k
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  intro hB b lam w
  have hmap := multivariateGaussian_eq_map_pi_whitened hA m (C := C)
  obtain ⟨htr1, _, _⟩ := whitened_eigenbasis_sums hA hC m
  rw [centralObjMoment_def, expectedObj_multivariateGaussian hA hC m, hmap, integral_map]
  · congr 1; ext ξ; congr 1
    rw [quadObj_comp_whitened_eigenbasis hA m ξ, ← htr1, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact (measurable_whitened_affine C m b).aemeasurable
  · rw [← hmap, ← expectedObj_multivariateGaussian hA hC m]
    exact (integrable_centralObjMoment_multivariateGaussian A m C k).aestronglyMeasurable

/-- Exact second centered moment (variance) of `quadObj A` under `N(m, C)`:
`μ_{(2)} = 2 Tr((A C)^2) + 4 mᵀ A C A m` for symmetric `A` and positive semidefinite `C`. -/
theorem centralObjMoment_two_multivariateGaussian {A C : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hC : C.PosSemidef) (m : EuclideanSpace ℝ ι) :
    centralObjMoment A (multivariateGaussian m C) 2 =
      2 * (A * C * (A * C)).trace + 4 * ⟪m, (A * C * A).toEuclideanLin m⟫_ℝ := by
  let hB := isHermitian_whitenedObj (C := C) hA
  obtain ⟨_, hS, hT⟩ := whitened_eigenbasis_sums hA hC m
  obtain ⟨_, _, hm2, _⟩ := sum_indep_moments_pi hB.eigenvalues
    (fun i ↦ ⟪hB.eigenvectorBasis i, (CFC.sqrt C * A).toEuclideanLin m⟫_ℝ) Finset.univ
  rw [centralObjMoment_eq_integral_pi hA hC m 2, hm2, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hS, hT]

/-- For positive semidefinite `A` and `C`, `2 Tr((A C)^2) ≤ μ_{(2)}`. -/
theorem two_mul_trace_le_centralObjMoment_two {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (m : EuclideanSpace ℝ ι) :
    2 * (A * C * (A * C)).trace ≤ centralObjMoment A (multivariateGaussian m C) 2 := by
  rw [centralObjMoment_two_multivariateGaussian hA.isHermitian hC m]
  have hACA : (A * C * A).PosSemidef := by
    nth_rw 1 [← hA.isHermitian.eq]; exact hC.conjTranspose_mul_mul_same A
  linarith [show 0 ≤ ⟪m, (A * C * A).toEuclideanLin m⟫_ℝ from quadObj_nonneg hACA m]

/-- For positive definite `A` and `C` on a nonempty space, the second centered moment `μ_{(2)}` is
strictly positive. -/
theorem centralObjMoment_two_pos [Nonempty ι] {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) :
    0 < centralObjMoment A (multivariateGaussian m C) 2 := by
  linarith [sq_pos_of_pos (lambdaMax_pos hA hC),
    lambdaMax_sq_le_trace_mul_sq hA.posSemidef hC.posSemidef,
    two_mul_trace_le_centralObjMoment_two hA.posSemidef hC.posSemidef m]

/-- Exact fourth centered moment of `quadObj A` under `N(m, C)`:
`μ_{(4)} = 3 μ_{(2)}^2 + 48 (Tr((A C)^4) + 4 mᵀ (A C)^3 A m)` for symmetric `A` and positive
semidefinite `C`. -/
theorem centralObjMoment_four_multivariateGaussian {A C : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hC : C.PosSemidef) (m : EuclideanSpace ℝ ι) :
    centralObjMoment A (multivariateGaussian m C) 4 =
      3 * (centralObjMoment A (multivariateGaussian m C) 2) ^ 2 +
        48 * (((A * C) ^ 4).trace + 4 * ⟪m, ((A * C) ^ 3 * A).toEuclideanLin m⟫_ℝ) := by
  let hB := isHermitian_whitenedObj (C := C) hA
  let b := hB.eigenvectorBasis; let lam := hB.eigenvalues
  let w : ι → ℝ := fun i ↦ ⟪b i, (CFC.sqrt C * A).toEuclideanLin m⟫_ℝ
  obtain ⟨_, _, hm2, hm4⟩ := sum_indep_moments_pi lam w Finset.univ
  have hlam4 : ∑ i, lam i ^ 4 = ((A * C) ^ 4).trace := by
    have h1 : (whitenedObj A C ^ 4).trace = ∑ i, lam i ^ 4 := by
      simpa [lam] using hB.trace_pow_eq_sum_eigenvalues_pow 4
    have hpow4 : whitenedObj A C ^ 4 = CFC.sqrt C * (A * C * A * C * A * C * A) * CFC.sqrt C := by
      rw [whitenedObj_def]
      calc
        (CFC.sqrt C * A * CFC.sqrt C) ^ 4 =
            CFC.sqrt C * A * (CFC.sqrt C * CFC.sqrt C) * A * (CFC.sqrt C * CFC.sqrt C) * A *
              (CFC.sqrt C * CFC.sqrt C) * A * CFC.sqrt C := by simp [pow_succ, Matrix.mul_assoc]
        _ = CFC.sqrt C * (A * C * A * C * A * C * A) * CFC.sqrt C := by
          rw [CFC.sqrt_mul_sqrt_self C hC.nonneg]; simp only [Matrix.mul_assoc]
    rw [← h1, hpow4, hC.trace_sqrt_mul_mul_sqrt]
    simp [pow_succ, Matrix.mul_assoc]
  have hlam2w2 : ∑ i, lam i ^ 2 * w i ^ 2 = ⟪m, ((A * C) ^ 3 * A).toEuclideanLin m⟫_ℝ := by
    set v : EuclideanSpace ℝ ι := (CFC.sqrt C * A).toEuclideanLin m
    have hBv : (whitenedObj A C).toEuclideanLin v = ∑ i, (lam i * w i) • b i := by
      conv_lhs => rw [(b.sum_repr' v).symm]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hB.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
        smul_smul, mul_comm]
    have hnormBv : ⟪(whitenedObj A C).toEuclideanLin v, (whitenedObj A C).toEuclideanLin v⟫_ℝ =
        ∑ i, lam i ^ 2 * w i ^ 2 := by
      rw [hBv, b.orthonormal.inner_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [starRingEnd_apply, star_trivial]; ring
    have hBv_mat : (whitenedObj A C).toEuclideanLin v =
        (CFC.sqrt C * A * C * A).toEuclideanLin m := by
      have hmul : whitenedObj A C * (CFC.sqrt C * A) = CFC.sqrt C * A * C * A := by
        rw [whitenedObj_def, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt C) (CFC.sqrt C),
          CFC.sqrt_mul_sqrt_self C hC.nonneg, ← Matrix.mul_assoc]
      simp [v, ← hmul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [← hnormBv, hBv_mat]
    have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt C * A * C * A) 1 m
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.mul_one] at hinner
    rw [hinner]
    have hconj : (CFC.sqrt C * A * C * A)ᴴ * (CFC.sqrt C * A * C * A) = (A * C) ^ 3 * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hA.eq, hC.isHermitian.eq, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq]
      calc
        A * (C * (A * CFC.sqrt C)) * (CFC.sqrt C * A * C * A) =
            A * C * A * (CFC.sqrt C * CFC.sqrt C) * A * C * A := by simp only [Matrix.mul_assoc]
        _ = (A * C) ^ 3 * A := by
          rw [CFC.sqrt_mul_sqrt_self C hC.nonneg]; simp [pow_succ, Matrix.mul_assoc]
    rw [hconj]
  rw [centralObjMoment_eq_integral_pi hA hC m 4, centralObjMoment_eq_integral_pi hA hC m 2,
    hm2, hm4]
  have hc4 : ∑ i, (lam i ^ 4 + 4 * lam i ^ 2 * w i ^ 2) =
      ((A * C) ^ 4).trace + 4 * ⟪m, ((A * C) ^ 3 * A).toEuclideanLin m⟫_ℝ := by
    rw [Finset.sum_add_distrib, hlam4, ← hlam2w2, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hc4]

/-- Universal fourth-to-second centered moment bound `μ_{(4)} ≤ 15 μ_{(2)}^2` for quadratic forms of
multivariate Gaussian random vectors with positive semidefinite `A` and `C`. -/
theorem centralObjMoment_four_le_fifteen_sq {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (m : EuclideanSpace ℝ ι) :
    centralObjMoment A (multivariateGaussian m C) 4 ≤
      15 * (centralObjMoment A (multivariateGaussian m C) 2) ^ 2 := by
  let hB := isHermitian_whitenedObj (C := C) hA.isHermitian
  let lam := hB.eigenvalues
  let w : ι → ℝ := fun i ↦ ⟪hB.eigenvectorBasis i, (CFC.sqrt C * A).toEuclideanLin m⟫_ℝ
  let S : ℝ := ∑ i, lam i ^ 2; let T : ℝ := ∑ i, w i ^ 2
  obtain ⟨_, _, hm2, hm4⟩ := sum_indep_moments_pi lam w Finset.univ
  have hsum2 : ∑ i, (2 * lam i ^ 2 + 4 * w i ^ 2) = 2 * S + 4 * T := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hle_S : ∀ i, lam i ^ 2 ≤ S := fun i ↦
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam j)) (Finset.mem_univ i)
  have hlam4_le : ∑ i, lam i ^ 4 ≤ S ^ 2 :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring : ∑ i, lam i ^ 4 = ∑ i, lam i ^ 2 * lam i ^ 2).trans_le
      ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle_S i) (sq_nonneg (lam i)))
        |>.trans_eq (by rw [← Finset.mul_sum, sq]))
  have hlam2w2_le : ∑ i, 4 * lam i ^ 2 * w i ^ 2 ≤ 4 * (S * T) := by
    rw [show ∑ i, 4 * lam i ^ 2 * w i ^ 2 = 4 * ∑ i, lam i ^ 2 * w i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hle_S i) (sq_nonneg (w i))) (by positivity)).trans_eq
        (by rw [← Finset.mul_sum])
  rw [centralObjMoment_eq_integral_pi hA.isHermitian hC m 4,
    centralObjMoment_eq_integral_pi hA.isHermitian hC m 2, hm2, hm4, hsum2, Finset.sum_add_distrib]
  nlinarith [hlam4_le, hlam2w2_le, sq_nonneg T]

end Moments

section AtomlessnessAndCDF
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Every level set `{x | quadObj A x = u}` of a positive definite quadratic form has measure zero
under a nondegenerate multivariate Gaussian measure `N(m, C)`. -/
theorem measure_quadObj_eq_zero {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) (u : ℝ) :
    (multivariateGaussian m C) {x | quadObj A x = u} = 0 := by
  let hB_pd := posDef_whitenedObj hA hC
  let hB := isHermitian_whitenedObj (C := C) hA.isHermitian
  let b := hB.eigenvectorBasis
  let lam := hB.eigenvalues
  let w : ι → ℝ := fun i ↦ ⟪b i, (CFC.sqrt C * A).toEuclideanLin m⟫_ℝ
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hlam_pos : 0 < lam i₀ := hB_pd.eigenvalues_pos i₀
  have hmap := multivariateGaussian_eq_map_pi_whitened hA.isHermitian m (C := C)
  let Φ : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun ξ ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (∑ i, ξ i • b i)
  have hΦ_meas : Measurable Φ := measurable_whitened_affine C m b
  have hs_meas : MeasurableSet {x : EuclideanSpace ℝ ι | quadObj A x = u} :=
    measurable_quadObj A (measurableSet_singleton u)
  rw [hmap, Measure.map_apply hΦ_meas hs_meas]
  let S : Set (ι → ℝ) := Φ ⁻¹' {x | quadObj A x = u}
  have hS_meas : MeasurableSet S := hΦ_meas hs_meas
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· = i₀)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ gaussianReal 0 1) (· = i₀)
  change (Measure.pi fun _ : ι ↦ gaussianReal 0 1) S = 0
  rw [← hmp.symm.map_eq, Measure.map_apply e.symm.measurable hS_meas,
    Measure.prod_apply_symm (e.symm.measurable hS_meas)]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have : Nonempty {i : ι // i = i₀} := ⟨⟨i₀, rfl⟩⟩
  refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
  let R : ℝ := quadObj A m - u + ∑ j ∈ Finset.univ.erase i₀,
    (if hj : j = i₀ then 0 else lam j * (y ⟨j, hj⟩) ^ 2 + 2 * w j * y ⟨j, hj⟩)
  let D : ℝ := (w i₀ / lam i₀) ^ 2 - R / lam i₀
  let f₁ : {i : ι // i = i₀} → ℝ := fun _ ↦ -(w i₀ / lam i₀) + √D
  let f₂ : {i : ι // i = i₀} → ℝ := fun _ ↦ -(w i₀ / lam i₀) - √D
  refine measure_mono_null (t := ({f₁, f₂} : Set ({i : ι // i = i₀} → ℝ))) (fun x hx ↦ ?_)
    (((Set.finite_singleton f₂).insert f₁).measure_zero _)
  have hx_eq : quadObj A (Φ (e.symm (x, y))) = u := hx
  rw [quadObj_comp_whitened_eigenbasis hA.isHermitian m (e.symm (x, y)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hx_eq
  have he_i0 : e.symm (x, y) i₀ = x ⟨i₀, rfl⟩ := by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have he_rest : ∑ j ∈ Finset.univ.erase i₀,
      (lam j * (e.symm (x, y) j) ^ 2 + 2 * w j * e.symm (x, y) j) =
      ∑ j ∈ Finset.univ.erase i₀,
        (if hj : j = i₀ then 0 else lam j * (y ⟨j, hj⟩) ^ 2 + 2 * w j * y ⟨j, hj⟩) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [Finset.ne_of_mem_erase hj, e, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd]
  rw [he_i0, he_rest] at hx_eq
  set t := x ⟨i₀, rfl⟩
  have hquad_t : lam i₀ * t ^ 2 + 2 * w i₀ * t + R = 0 := by dsimp [R]; linarith
  have hcomp_sq : (t + w i₀ / lam i₀) ^ 2 = D := by
    have hne : lam i₀ ≠ 0 := hlam_pos.ne'
    refine sub_eq_zero.mp ?_
    calc
      (t + w i₀ / lam i₀) ^ 2 - D = (lam i₀ * t ^ 2 + 2 * w i₀ * t + R) / lam i₀ := by
        dsimp [D]; field_simp [hne]; ring
      _ = 0 := by rw [hquad_t, zero_div]
  have hsq_eq : (t + w i₀ / lam i₀) ^ 2 = (√D) ^ 2 := by
    rw [hcomp_sq, Real.sq_sqrt (hcomp_sq ▸ sq_nonneg _)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with ht1 | ht2
  · left; ext ⟨i, hi⟩; subst hi; dsimp [f₁]; linarith
  · right; rw [Set.mem_singleton_iff]; ext ⟨i, hi⟩; subst hi; dsimp [f₂]; linarith

/-- The pushforward law `(multivariateGaussian m C).map (quadObj A)` is atomless
(`NullSingletonClass`) when `A` and `C` are positive definite. -/
theorem noAtoms_map_quadObj {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) :
    NullSingletonClass ((multivariateGaussian m C).map (quadObj A)) :=
  ⟨fun u ↦ (Measure.map_apply (measurable_quadObj A) (measurableSet_singleton u)).trans
    (measure_quadObj_eq_zero hA hC m u)⟩

/-- For positive definite `A` and `C`, the cumulative distribution function of
`(multivariateGaussian m C).map (quadObj A)` vanishes on `(-∞, 0]`. -/
theorem cdf_map_quadObj_eq_zero_of_nonpos {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) {u : ℝ} (hu : u ≤ 0) :
    cdf ((multivariateGaussian m C).map (quadObj A)) u = 0 := by
  rw [Measure.cdf_map _ _ (measurable_quadObj A).aemeasurable, measureReal_eq_zero_iff]
  exact measure_mono_null (fun x hx ↦ le_antisymm (hx.trans hu) (quadObj_nonneg hA.posSemidef x))
    (measure_quadObj_eq_zero hA hC m 0)

/-- For positive definite `A` and `C`, the cumulative distribution function of
`(multivariateGaussian m C).map (quadObj A)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_map_quadObj {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) :
    StrictMonoOn (cdf ((multivariateGaussian m C).map (quadObj A))) (Ici 0) := by
  let P := multivariateGaussian m C
  have hsupp : P.support = Set.univ := by
    rw [TauCeti.Probability.support_multivariateGaussian hC.posSemidef m]; ext x
    simp only [Set.mem_univ, iff_true, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      LinearMap.mem_range]
    refine ⟨(C.toEuclideanCLE hC.det_pos.ne').symm (x - m), ?_⟩
    rw [← C.toEuclideanCLE_apply hC.det_pos.ne', ContinuousLinearEquiv.apply_symm_apply]
  intro a ha b _ hab
  rw [← Measure.measure_Ioc_pos_iff_cdf_lt (P.map (quadObj A)),
    Measure.map_apply (measurable_quadObj A) measurableSet_Ioc]
  let U : Set (EuclideanSpace ℝ ι) := quadObj A ⁻¹' Ioo a b
  let ⟨i₀⟩ := ‹Nonempty ι›
  let e₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℝ) = 0 := by simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h0
    norm_num at h1
  have hqe₀ : 0 < quadObj A e₀ := quadObj_pos hA he₀_ne
  let c : ℝ := √((a + b) / (2 * quadObj A e₀))
  let x₀ : EuclideanSpace ℝ ι := c • e₀
  have hx₀U : x₀ ∈ U := by
    have ha0 : 0 ≤ a := ha
    have hab_pos : 0 ≤ (a + b) / (2 * quadObj A e₀) := div_nonneg (by linarith) (by positivity)
    have hqx₀ : quadObj A x₀ = (a + b) / 2 := by
      rw [show x₀ = c • e₀ from rfl, quadObj_def, map_smul, real_inner_smul_left,
        real_inner_smul_right, ← quadObj_def, ← mul_assoc, ← sq, Real.sq_sqrt hab_pos]
      field_simp [hqe₀.ne']
    change a < quadObj A x₀ ∧ quadObj A x₀ < b; rw [hqx₀]; constructor <;> linarith
  exact ((Measure.mem_support_iff_forall x₀).mp (by simp [hsupp]) U
    ((isOpen_Ioo.preimage (continuous_quadObj A)).mem_nhds hx₀U)).trans_le
      (measure_mono (preimage_mono Ioo_subset_Ioc_self))

end AtomlessnessAndCDF

end Papers.arxiv_2606_17523

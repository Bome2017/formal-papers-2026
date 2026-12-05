module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Foundational Spectral, Saturation, Prescribed-Time Stability, and Rational Matrix Definitions

This module formalizes the foundational definitions, standing assumptions, and core algebraic and
analytic APIs for the nested parametric Lyapunov equation (PLE) approach to semi-global exact
prescribed-time stabilization of linear systems under bounded controls:

1. **Complex eigenvalue multisets and spectral abscissae**: `eigenvalueMultiset`,
   `minEigenvalueRe`, and `spectralAbscissa`, together with cardinality,
   spectrum membership, trace identity, transpose/negation/shift/similarity laws, extremal
   attainment, and the Hurwitz stability characterization.
2. **Extremal real eigenvalues**: `lambdaMin` and `lambdaMax` for real square
   matrices, attainment and ordering for symmetric matrices, positive-definite positivity, identity
   with the Euclidean operator norm for positive-semidefinite matrices, Rayleigh quotient bounds on
   `EuclideanSpace ℝ n`, similarity invariance, and Weyl operator-norm Lipschitz bounds.
3. **Standard actuator saturation and class $\mathcal{K}$ functions**: scalar and vector saturation
   `scalarSat` and `stdSaturation` with clamping, sector, gain-monotonicity,
   and `1`-Lipschitz bounds, together with `ODE.IsClassK` from
   `PaperLib.Analysis.ODE.ControlBarrier`.
4. **Prescribed-time stability, closed-loop trajectories, and $T$-FTS functions**:
   `IsTrajectoryOn`, `IsLyapunovStableOn`, `IsFiniteTimeStable`,
   `Papers.«arxiv-2609.07281».IsExactFiniteTimeStable`, `Papers.«arxiv-2609.07281».closedLoopField`,
   `SolvesPrescribedTimeProblem`, `IsPiecewiseContinuousInto`, and
   `Papers.«arxiv-2609.07281».IsFTSFunction`.
5. **Open-loop assumptions, controllability index, and rational matrix functions**:
   `IsControllableClosedLHP`, `IsControllableImagAxis`,
   `controllabilityIndex`, `IsRationalFunctionOn`, and
   `IsRationalMatrixOn`, with full algebraic closure (including `det`, `adjugate`, and
   nonsingular matrix inversion) and Fréchet differentiability on open parameter domains.

## Main declarations

- `eigenvalueMultiset`, `minEigenvalueRe`, `spectralAbscissa`,
  `spectralAbscissa_lt_zero_iff_isHurwitzStable`, `sum_re_eigenvalueMultiset`.
- `lambdaMin`, `lambdaMax`, `lambdaMax_eq_l2_opNorm_of_posSemidef`,
  `lambdaMin_mul_norm_sq_le_quadForm`, `quadForm_le_lambdaMax_mul_norm_sq`,
  `abs_lambdaMax_sub_le_norm`, `abs_lambdaMin_sub_le_norm`.
- `scalarSat`, `stdSaturation`, `lipschitzWith_one_stdSaturation`,
  `Papers.«arxiv-2609.07281».isClassK_sq`.
- `IsTrajectoryOn`, `IsLyapunovStableOn`, `IsFiniteTimeStable`,
  `Papers.«arxiv-2609.07281».IsExactFiniteTimeStable`, `Papers.«arxiv-2609.07281».closedLoopField`,
  `SolvesPrescribedTimeProblem`, `IsPiecewiseContinuousInto`,
  `Papers.«arxiv-2609.07281».IsFTSFunction`.
- `IsControllableClosedLHP`, `IsControllableImagAxis`,
  `controllabilityIndex`, `IsRationalFunctionOn`,
  `Papers.«arxiv-2609.07281».IsRationalMatrixOn`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Notation (lines 151–159): `eigenvalueMultiset`, `minEigenvalueRe`,
  `spectralAbscissa`, `lambdaMin`, `lambdaMax`,
  `scalarSat`, `stdSaturation`, `ODE.IsClassK`.
- `\label{defefts}` (lines 167–175): `IsTrajectoryOn`, `IsLyapunovStableOn`,
  `IsFiniteTimeStable`, `IsExactFiniteTimeStable`.
- `\label{prob1}` (lines 184–198): `Papers.«arxiv-2609.07281».closedLoopField`,
  `Papers.«arxiv-2609.07281».SolvesPrescribedTimeProblem`.
- `\label{ass1}` / `\label{assump1}` (lines 203–206): `IsControllableClosedLHP`.
- `\label{ass2}` (lines 245–247): `Papers.«arxiv-2609.07281».IsControllableImagAxis`.
- `\label{lm2}`, `\label{theoP}` (lines 261–273, 301–352): `controllabilityIndex`,
  `Papers.«arxiv-2609.07281».IsRationalFunctionOn`, `Papers.«arxiv-2609.07281».IsRationalMatrixOn`.
- $T$-FTS preliminaries (lines 378–379): `Papers.«arxiv-2609.07281».IsPiecewiseContinuousInto`,
  `Papers.«arxiv-2609.07281».IsFTSFunction`.
-/

@[expose] public section

open Filter Polynomial Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Complex Eigenvalue Multiset and Spectral Abscissae -/

section ComplexSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Multiset of complex eigenvalues (with algebraic multiplicity) of a real square matrix `A`,
defined as the roots of the characteristic polynomial of `A` complexified to `Matrix n n ℂ`. -/
noncomputable def eigenvalueMultiset (A : Matrix n n ℝ) : Multiset ℂ :=
  (A.map (algebraMap ℝ ℂ)).charpoly.roots

/-- Definitional expansion of `Papers.«arxiv-2609.07281».eigenvalueMultiset`. -/
theorem eigenvalueMultiset_def (A : Matrix n n ℝ) :
    eigenvalueMultiset A = (A.map (algebraMap ℝ ℂ)).charpoly.roots := rfl

/-- Over `ℂ`, the complex eigenvalue multiset of `A : Matrix n n ℝ` has cardinality
`Fintype.card n`. -/
@[simp, grind =]
theorem card_eigenvalueMultiset (A : Matrix n n ℝ) :
    (eigenvalueMultiset A).card = Fintype.card n := by
  rw [eigenvalueMultiset, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim]

/-- A complex scalar `z` belongs to `eigenvalueMultiset A` if and only if `z` belongs to
the complex spectrum `spectrum ℂ (A.map (algebraMap ℝ ℂ))`. -/
theorem mem_eigenvalueMultiset_iff_mem_spectrum {A : Matrix n n ℝ} {z : ℂ} :
    z ∈ eigenvalueMultiset A ↔ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  rw [eigenvalueMultiset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def, Matrix.eval_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  rfl

/-- A complex scalar `z` belongs to `eigenvalueMultiset A` if and only if `z` annihilates
`A.charpoly` under `Polynomial.aeval`. -/
theorem mem_eigenvalueMultiset_iff_aeval_charpoly {A : Matrix n n ℝ} {z : ℂ} :
    z ∈ eigenvalueMultiset A ↔ aeval z A.charpoly = 0 := by
  rw [eigenvalueMultiset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

/-- Transposing a real square matrix preserves its complex eigenvalue multiset. -/
@[simp, grind =]
theorem eigenvalueMultiset_transpose (A : Matrix n n ℝ) :
    eigenvalueMultiset Aᵀ = eigenvalueMultiset A := by
  change (A.map (algebraMap ℝ ℂ))ᵀ.charpoly.roots = eigenvalueMultiset A
  rw [Matrix.charpoly_transpose, eigenvalueMultiset]

private lemma charpoly_add_smul_one_complex (M : Matrix n n ℂ) (μ : ℂ) :
    (M + μ • (1 : Matrix n n ℂ)).charpoly = M.charpoly.comp (X - C μ) := by
  let φ : ℂ[X] →+* ℂ[X] := eval₂RingHom C (X - C μ)
  have hmat : (Matrix.charmatrix M).map φ = Matrix.charmatrix (M + μ • (1 : Matrix n n ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [φ, Matrix.charmatrix, Matrix.scalar_apply, hij]; ring
  have hdet : φ M.charmatrix.det = (M.charmatrix.map φ).det := RingHom.map_det φ M.charmatrix
  rw [hmat] at hdet
  simpa [Matrix.charpoly, φ, Polynomial.comp] using hdet.symm

private lemma charpoly_neg_complex (M : Matrix n n ℂ) :
    (-M).charpoly = (-1 : ℂ[X]) ^ Fintype.card n * M.charpoly.comp (-X) := by
  let ψ : ℂ[X] →+* ℂ[X] := eval₂RingHom C (-X)
  have hmat : (Matrix.charmatrix M).map ψ = -Matrix.charmatrix (-M) := by
    ext i j
    by_cases hij : i = j <;> simp [ψ, Matrix.charmatrix, Matrix.scalar_apply, hij]; ring
  have hdet : ψ M.charmatrix.det = (M.charmatrix.map ψ).det := RingHom.map_det ψ M.charmatrix
  rw [hmat, Matrix.det_neg] at hdet
  have hψ : ψ M.charmatrix.det = M.charpoly.comp (-X) := by
    simp [Matrix.charpoly, ψ, Polynomial.comp]
  rw [hψ, ← Matrix.charpoly] at hdet
  calc
    (-M).charpoly = (-1 : ℂ[X]) ^ Fintype.card n *
        ((-1 : ℂ[X]) ^ Fintype.card n * (-M).charpoly) := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : ℂ[X]) ^ Fintype.card n * M.charpoly.comp (-X) := by rw [← hdet]

/-- Shifting `A` by `c • 1` translates every eigenvalue in `eigenvalueMultiset A` by
`(c : ℂ)`. -/
theorem eigenvalueMultiset_add_smul_one (A : Matrix n n ℝ) (c : ℝ) :
    eigenvalueMultiset (A + c • (1 : Matrix n n ℝ)) =
      (eigenvalueMultiset A).map (fun z ↦ z + (c : ℂ)) := by
  set M : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  have hmap : (A + c • (1 : Matrix n n ℝ)).map (algebraMap ℝ ℂ) = M + (c : ℂ) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [M, hij]
  rw [eigenvalueMultiset, hmap, charpoly_add_smul_one_complex]
  let s : Multiset ℂ := M.charpoly.roots
  have hfac : M.charpoly = (s.map (X - C ·)).prod :=
    (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic M)
  let φ : ℂ[X] →+* ℂ[X] := eval₂RingHom C (X - C (c : ℂ))
  have hcomp : M.charpoly.comp (X - C (c : ℂ)) =
      ((s.map (fun z ↦ z + (c : ℂ))).map (X - C ·)).prod := by
    change φ M.charpoly = _
    conv_lhs => rw [hfac]
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ ↦ ?_
    simp [φ, map_add, sub_sub]; ring
  rw [hcomp, Polynomial.roots_multiset_prod_X_sub_C]
  rfl

/-- Subtracting `c • 1` from `A` subtracts `(c : ℂ)` from every eigenvalue in
`Papers.«arxiv-2609.07281».eigenvalueMultiset A`. -/
theorem eigenvalueMultiset_sub_smul_one (A : Matrix n n ℝ) (c : ℝ) :
    eigenvalueMultiset (A - c • (1 : Matrix n n ℝ)) =
      (eigenvalueMultiset A).map (fun z ↦ z - (c : ℂ)) := by
  rw [sub_eq_add_neg, ← neg_smul, eigenvalueMultiset_add_smul_one]
  simp [sub_eq_add_neg]

/-- Negating `A` negates every eigenvalue in `Papers.«arxiv-2609.07281».eigenvalueMultiset A`. -/
@[simp, grind =]
theorem eigenvalueMultiset_neg (A : Matrix n n ℝ) :
    eigenvalueMultiset (-A) = (eigenvalueMultiset A).map Neg.neg := by
  set M : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  have hmap : (-A).map (algebraMap ℝ ℂ) = -M := by ext i j; simp [M]
  rw [eigenvalueMultiset, hmap, charpoly_neg_complex]
  let s : Multiset ℂ := M.charpoly.roots
  have hfac : M.charpoly = (s.map (X - C ·)).prod :=
    (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic M)
  have hcard : s.card = Fintype.card n := card_eigenvalueMultiset A
  let ψ : ℂ[X] →+* ℂ[X] := eval₂RingHom C (-X)
  have hcomp : (-1 : ℂ[X]) ^ Fintype.card n * M.charpoly.comp (-X) =
      ((s.map Neg.neg).map (X - C ·)).prod := by
    change (-1 : ℂ[X]) ^ Fintype.card n * ψ M.charpoly = _
    conv_lhs => rw [hfac]
    rw [map_multiset_prod, Multiset.map_map]
    have hstep : (s.map (⇑ψ ∘ (X - C ·))).prod =
        (-1 : ℂ[X]) ^ s.card * ((s.map Neg.neg).map (X - C ·)).prod := by
      rw [Multiset.map_map]
      have h1 : s.map (⇑ψ ∘ (X - C ·)) = s.map (fun x ↦ (-1 : ℂ[X]) * (X - C (-x))) :=
        Multiset.map_congr rfl fun x _ ↦ by simp [ψ, map_neg]; ring
      rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
      rfl
    rw [hstep, hcard, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [hcomp, Polynomial.roots_multiset_prod_X_sub_C]
  rfl

/-- Similarity conjugation `P⁻¹ * A * P` by a nonsingular real matrix `P` preserves
`Papers.«arxiv-2609.07281».eigenvalueMultiset`. -/
theorem eigenvalueMultiset_conj_of_isUnit {A P : Matrix n n ℝ} (hP : IsUnit P.det) :
    eigenvalueMultiset (P⁻¹ * A * P) = eigenvalueMultiset A := by
  have hchar : (P⁻¹ * A * P).charpoly = A.charpoly := by
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
  rw [eigenvalueMultiset, Matrix.charpoly_map, hchar, ← Matrix.charpoly_map, eigenvalueMultiset]

/-- The sum of the real parts of the complex eigenvalues of `A` (with multiplicity) equals
`A.trace`. -/
theorem sum_re_eigenvalueMultiset (A : Matrix n n ℝ) :
    ((eigenvalueMultiset A).map Complex.re).sum = A.trace := by
  set M : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  have hsum : (eigenvalueMultiset A).sum = M.trace :=
    (Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits M.charpoly)).symm
  have htr : M.trace = (A.trace : ℂ) := by simp [M, Matrix.trace]
  have hre : ((eigenvalueMultiset A).map Complex.re).sum = Complex.re (eigenvalueMultiset A).sum :=
    Multiset.sum_hom (eigenvalueMultiset A) Complex.reAddGroupHom
  rw [hre, hsum, htr, Complex.ofReal_re]

/-- Minimum real part $\phi(A) = \min_i \mathrm{Re}(\lambda_i(A))$ of the complex eigenvalues of a
real square matrix `A`. -/
noncomputable def minEigenvalueRe (A : Matrix n n ℝ) : ℝ :=
  sInf (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))

/-- Definitional expansion of `Papers.«arxiv-2609.07281».minEigenvalueRe`. -/
theorem minEigenvalueRe_def (A : Matrix n n ℝ) :
    minEigenvalueRe A = sInf (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) := rfl

/-- Spectral abscissa $\alpha(A) = \max_i \mathrm{Re}(\lambda_i(A))$ (maximum real part of the
complex eigenvalues) of a real square matrix `A`. -/
noncomputable def spectralAbscissa (A : Matrix n n ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))

/-- Definitional expansion of `Papers.«arxiv-2609.07281».spectralAbscissa`. -/
theorem spectralAbscissa_def (A : Matrix n n ℝ) :
    spectralAbscissa A = sSup (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) := rfl

private lemma spectrum_complex_eq_toFinset (A : Matrix n n ℝ) :
    spectrum ℂ (A.map (algebraMap ℝ ℂ)) = ((eigenvalueMultiset A).toFinset : Set ℂ) := by
  ext z
  simp [mem_eigenvalueMultiset_iff_mem_spectrum]

private lemma finite_image_re_spectrum (A : Matrix n n ℝ) :
    (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))).Finite := by
  rw [spectrum_complex_eq_toFinset]
  exact (Finset.finite_toSet _).image Complex.re

private lemma nonempty_image_re_spectrum [Nonempty n] (A : Matrix n n ℝ) :
    (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))).Nonempty := by
  have hcard : 0 < (eigenvalueMultiset A).card := by
    rw [card_eigenvalueMultiset]
    exact Fintype.card_pos
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  exact ⟨z.re, z, mem_eigenvalueMultiset_iff_mem_spectrum.mp hz, rfl⟩

/-- On a nonempty state index type, `minEigenvalueRe A` is the least element of the set
of real parts of the complex spectrum of `A`. -/
theorem isLeast_minEigenvalueRe [Nonempty n] (A : Matrix n n ℝ) :
    IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) (minEigenvalueRe A) := by
  obtain ⟨r, hr⟩ := (finite_image_re_spectrum A).isCompact.exists_isLeast
    (nonempty_image_re_spectrum A)
  rwa [minEigenvalueRe, hr.csInf_eq]

/-- On a nonempty state index type, `spectralAbscissa A` is the greatest element of the
set of real parts of the complex spectrum of `A`. -/
theorem isGreatest_spectralAbscissa [Nonempty n] (A : Matrix n n ℝ) :
    IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) (spectralAbscissa A) := by
  obtain ⟨r, hr⟩ := (finite_image_re_spectrum A).isCompact.exists_isGreatest
    (nonempty_image_re_spectrum A)
  rwa [spectralAbscissa, hr.csSup_eq]

/-- Every complex eigenvalue `z ∈ eigenvalueMultiset A` has real part bounded below by
`minEigenvalueRe A`. -/
theorem minEigenvalueRe_le_re_of_mem_eigenvalueMultiset [Nonempty n] {A : Matrix n n ℝ} {z : ℂ}
    (hz : z ∈ eigenvalueMultiset A) :
    minEigenvalueRe A ≤ z.re :=
  (isLeast_minEigenvalueRe A).2 ⟨z, mem_eigenvalueMultiset_iff_mem_spectrum.mp hz, rfl⟩

/-- Every complex eigenvalue `z ∈ eigenvalueMultiset A` has real part bounded above by
`spectralAbscissa A`. -/
theorem re_le_spectralAbscissa_of_mem_eigenvalueMultiset [Nonempty n] {A : Matrix n n ℝ} {z : ℂ}
    (hz : z ∈ eigenvalueMultiset A) :
    z.re ≤ spectralAbscissa A :=
  (isGreatest_spectralAbscissa A).2 ⟨z, mem_eigenvalueMultiset_iff_mem_spectrum.mp hz, rfl⟩

/-- On a nonempty state index type, `minEigenvalueRe A ≤ spectralAbscissa A`. -/
theorem minEigenvalueRe_le_spectralAbscissa [Nonempty n] (A : Matrix n n ℝ) :
    minEigenvalueRe A ≤ spectralAbscissa A :=
  (isLeast_minEigenvalueRe A).2 (isGreatest_spectralAbscissa A).1

/-- On a nonempty state index type, `spectralAbscissa A < 0` holds if and only if `A` is Hurwitz
stable (`Matrix.IsHurwitzStable A`). -/
theorem spectralAbscissa_lt_zero_iff_isHurwitzStable [Nonempty n] {A : Matrix n n ℝ} :
    spectralAbscissa A < 0 ↔ A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  constructor
  · intro h z hz
    have hmem : z ∈ eigenvalueMultiset A := mem_eigenvalueMultiset_iff_aeval_charpoly.mpr hz
    exact (re_le_spectralAbscissa_of_mem_eigenvalueMultiset hmem).trans_lt h
  · intro h
    obtain ⟨z, hz, hre⟩ := (isGreatest_spectralAbscissa A).1
    rw [← hre]
    exact h z (mem_eigenvalueMultiset_iff_aeval_charpoly.mp
      (mem_eigenvalueMultiset_iff_mem_spectrum.mpr hz))

/-- Spectral abscissa of `-A` equals `-minEigenvalueRe A`. -/
theorem spectralAbscissa_neg_eq_neg_minEigenvalueRe [Nonempty n] (A : Matrix n n ℝ) :
    spectralAbscissa (-A) = -minEigenvalueRe A := by
  apply IsGreatest.csSup_eq
  obtain ⟨hmem, hlb⟩ := isLeast_minEigenvalueRe A
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hre⟩ := hmem
    refine ⟨-z, ?_, by simp [hre]⟩
    rw [← mem_eigenvalueMultiset_iff_mem_spectrum, eigenvalueMultiset_neg]
    exact Multiset.mem_map.mpr ⟨z, mem_eigenvalueMultiset_iff_mem_spectrum.mpr hz, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [← mem_eigenvalueMultiset_iff_mem_spectrum, eigenvalueMultiset_neg, Multiset.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hle := hlb ⟨z, mem_eigenvalueMultiset_iff_mem_spectrum.mp hz, rfl⟩
    simpa using neg_le_neg hle

/-- Minimum eigenvalue real part of `-A` equals `-spectralAbscissa A`. -/
theorem minEigenvalueRe_neg_eq_neg_spectralAbscissa [Nonempty n] (A : Matrix n n ℝ) :
    minEigenvalueRe (-A) = -spectralAbscissa A := by
  have h := spectralAbscissa_neg_eq_neg_minEigenvalueRe (-A)
  rw [neg_neg] at h
  linarith

/-- Shifting `A` by `c • 1` shifts `spectralAbscissa A` by `c`. -/
theorem spectralAbscissa_add_smul_one [Nonempty n] (A : Matrix n n ℝ) (c : ℝ) :
    spectralAbscissa (A + c • (1 : Matrix n n ℝ)) = spectralAbscissa A + c := by
  apply IsGreatest.csSup_eq
  obtain ⟨hmem, hub⟩ := isGreatest_spectralAbscissa A
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hre⟩ := hmem
    refine ⟨z + c, ?_, by simp [hre]⟩
    rw [← mem_eigenvalueMultiset_iff_mem_spectrum, eigenvalueMultiset_add_smul_one]
    exact Multiset.mem_map.mpr ⟨z, mem_eigenvalueMultiset_iff_mem_spectrum.mpr hz, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [← mem_eigenvalueMultiset_iff_mem_spectrum, eigenvalueMultiset_add_smul_one,
      Multiset.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hle := hub ⟨z, mem_eigenvalueMultiset_iff_mem_spectrum.mp hz, rfl⟩
    simpa using add_le_add_right hle c

/-- Subtracting `c • 1` from `A` subtracts `c` from `spectralAbscissa A`. -/
theorem spectralAbscissa_sub_smul_one [Nonempty n] (A : Matrix n n ℝ) (c : ℝ) :
    spectralAbscissa (A - c • (1 : Matrix n n ℝ)) = spectralAbscissa A - c := by
  rw [sub_eq_add_neg, ← neg_smul, spectralAbscissa_add_smul_one, sub_eq_add_neg]

/-- Shifting `A` by `c • 1` shifts `minEigenvalueRe A` by `c`. -/
theorem minEigenvalueRe_add_smul_one [Nonempty n] (A : Matrix n n ℝ) (c : ℝ) :
    minEigenvalueRe (A + c • (1 : Matrix n n ℝ)) = minEigenvalueRe A + c := by
  have h : -(A + c • (1 : Matrix n n ℝ)) = -A - c • (1 : Matrix n n ℝ) := by
    rw [neg_add, sub_eq_add_neg]
  calc
    minEigenvalueRe (A + c • (1 : Matrix n n ℝ)) =
        -spectralAbscissa (-(A + c • (1 : Matrix n n ℝ))) := by
      rw [spectralAbscissa_neg_eq_neg_minEigenvalueRe, neg_neg]
    _ = -spectralAbscissa (-A - c • (1 : Matrix n n ℝ)) := by rw [h]
    _ = -(spectralAbscissa (-A) - c) := by rw [spectralAbscissa_sub_smul_one]
    _ = -(-minEigenvalueRe A - c) := by rw [spectralAbscissa_neg_eq_neg_minEigenvalueRe]
    _ = minEigenvalueRe A + c := by ring

/-- Subtracting `c • 1` from `A` subtracts `c` from `minEigenvalueRe A`. -/
theorem minEigenvalueRe_sub_smul_one [Nonempty n] (A : Matrix n n ℝ) (c : ℝ) :
    minEigenvalueRe (A - c • (1 : Matrix n n ℝ)) = minEigenvalueRe A - c := by
  rw [sub_eq_add_neg, ← neg_smul, minEigenvalueRe_add_smul_one, sub_eq_add_neg]

/-- Transposing `A` preserves `spectralAbscissa`. -/
@[simp, grind =]
theorem spectralAbscissa_transpose (A : Matrix n n ℝ) :
    spectralAbscissa Aᵀ = spectralAbscissa A := by
  rw [spectralAbscissa, spectralAbscissa, spectrum_complex_eq_toFinset,
    spectrum_complex_eq_toFinset, eigenvalueMultiset_transpose]

/-- Transposing `A` preserves `minEigenvalueRe`. -/
@[simp, grind =]
theorem minEigenvalueRe_transpose (A : Matrix n n ℝ) :
    minEigenvalueRe Aᵀ = minEigenvalueRe A := by
  rw [minEigenvalueRe, minEigenvalueRe, spectrum_complex_eq_toFinset,
    spectrum_complex_eq_toFinset, eigenvalueMultiset_transpose]

/-- Similarity conjugation `P⁻¹ * A * P` by a nonsingular matrix preserves `spectralAbscissa`. -/
theorem spectralAbscissa_conj_of_isUnit {A P : Matrix n n ℝ} (hP : IsUnit P.det) :
    spectralAbscissa (P⁻¹ * A * P) = spectralAbscissa A := by
  rw [spectralAbscissa, spectralAbscissa, spectrum_complex_eq_toFinset,
    spectrum_complex_eq_toFinset, eigenvalueMultiset_conj_of_isUnit hP]

/-- Similarity conjugation `P⁻¹ * A * P` by a nonsingular matrix preserves `minEigenvalueRe`. -/
theorem minEigenvalueRe_conj_of_isUnit {A P : Matrix n n ℝ} (hP : IsUnit P.det) :
    minEigenvalueRe (P⁻¹ * A * P) = minEigenvalueRe A := by
  rw [minEigenvalueRe, minEigenvalueRe, spectrum_complex_eq_toFinset,
    spectrum_complex_eq_toFinset, eigenvalueMultiset_conj_of_isUnit hP]

end ComplexSpectrum

/-! ### 2. Extremal Real Eigenvalues $\lambda_{\min}(P)$ and $\lambda_{\max}(P)$ -/

section RealEigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Minimal real spectral value $\lambda_{\min}(P) = \inf \mathrm{spec}_{\mathbb{R}}(P)$ of a real
square matrix `P`. -/
noncomputable def lambdaMin (P : Matrix n n ℝ) : ℝ :=
  sInf (spectrum ℝ P)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».lambdaMin`. -/
theorem lambdaMin_def (P : Matrix n n ℝ) :
    lambdaMin P = sInf (spectrum ℝ P) := rfl

/-- Maximal real spectral value $\lambda_{\max}(P) = \sup \mathrm{spec}_{\mathbb{R}}(P)$ of a real
square matrix `P`. -/
noncomputable def lambdaMax (P : Matrix n n ℝ) : ℝ :=
  sSup (spectrum ℝ P)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».lambdaMax`. -/
theorem lambdaMax_def (P : Matrix n n ℝ) :
    lambdaMax P = sSup (spectrum ℝ P) := rfl

private lemma isGreatest_eigenvalues₀_zero [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm) :
    IsGreatest (spectrum ℝ P)
      ((Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hP
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [hH.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e ⟨0, Fintype.card_pos⟩, ?_⟩, ?_⟩
  · simp [Matrix.IsHermitian.eigenvalues, e]
  · rintro _ ⟨i, rfl⟩
    simpa [Matrix.IsHermitian.eigenvalues, e] using
      hH.eigenvalues₀_antitone (Fin.zero_le (e.symm i))

private lemma isLeast_eigenvalues₀_last [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm) :
    IsLeast (spectrum ℝ P)
      ((Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hP
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let lastIdx : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [hH.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e lastIdx, ?_⟩, ?_⟩
  · simp [Matrix.IsHermitian.eigenvalues, e, lastIdx]
  · rintro _ ⟨i, rfl⟩
    have hle : e.symm i ≤ lastIdx := by
      rw [Fin.le_def]; dsimp [lastIdx]; have := (e.symm i).isLt; omega
    simpa [Matrix.IsHermitian.eigenvalues, e] using hH.eigenvalues₀_antitone hle

private lemma lambdaMax_eq_eigenvalues₀_zero [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm) :
    lambdaMax P = (Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  (isGreatest_eigenvalues₀_zero hP).csSup_eq

private lemma lambdaMin_eq_eigenvalues₀_last [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm) :
    lambdaMin P = (Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  (isLeast_eigenvalues₀_last hP).csInf_eq

/-- For a real symmetric matrix `P` on a nonempty index type, `lambdaMin P` is the least element of
the real spectrum of `P`. -/
theorem isLeast_lambdaMin_of_isSymm [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm) :
    IsLeast (spectrum ℝ P) (lambdaMin P) := by
  rw [lambdaMin_eq_eigenvalues₀_last hP]
  exact isLeast_eigenvalues₀_last hP

/-- For a real symmetric matrix `P` on a nonempty index type, `lambdaMax P` is the greatest element
of the real spectrum of `P`. -/
theorem isGreatest_lambdaMax_of_isSymm [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm) :
    IsGreatest (spectrum ℝ P) (lambdaMax P) := by
  rw [lambdaMax_eq_eigenvalues₀_zero hP]
  exact isGreatest_eigenvalues₀_zero hP

/-- For a real symmetric matrix `P` on a nonempty index type, `lambdaMin P ≤ lambdaMax P`. -/
theorem lambdaMin_le_lambdaMax_of_isSymm [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm) :
    lambdaMin P ≤ lambdaMax P :=
  (isLeast_lambdaMin_of_isSymm hP).2 (isGreatest_lambdaMax_of_isSymm hP).1

/-- Every positive-definite real matrix on a nonempty index type has `0 < lambdaMin P`. -/
theorem lambdaMin_pos_of_posDef [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    0 < lambdaMin P := by
  have hmem := (isLeast_lambdaMin_of_isSymm hP.isHermitian.isSymm).1
  rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [← hi]
  exact hP.eigenvalues_pos i

/-- Every positive-semidefinite real matrix on a nonempty index type has `0 ≤ lambdaMin P`. -/
theorem lambdaMin_nonneg_of_posSemidef [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    0 ≤ lambdaMin P := by
  have hmem := (isLeast_lambdaMin_of_isSymm hP.isHermitian.isSymm).1
  rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [← hi]
  exact hP.eigenvalues_nonneg i

/-- For a positive-semidefinite real matrix `P` on a nonempty index type, `lambdaMax P` equals the
Euclidean operator norm `‖P‖`. -/
theorem lambdaMax_eq_l2_opNorm_of_posSemidef [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) :
    lambdaMax P = ‖P‖ := by
  rw [lambdaMax_eq_eigenvalues₀_zero hP.isHermitian.isSymm, hP.l2_opNorm_eq_eigenvalues₀_zero]

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (P : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) :
    ⟪x, P.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
  simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using Matrix.inner_toEuclideanCLM P x x

/-- Lower Rayleigh quotient bound on `EuclideanSpace ℝ n` for a real symmetric matrix `P`:
`lambdaMin P * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)`. -/
theorem lambdaMin_mul_norm_sq_le_quadForm [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ n) :
    lambdaMin P * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
  rw [lambdaMin_eq_eigenvalues₀_last hP, ← inner_toEuclideanLin_eq_dotProduct_mulVec]
  exact (Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
    x

/-- Upper Rayleigh quotient bound on `EuclideanSpace ℝ n` for a real symmetric matrix `P`:
`x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) ≤ lambdaMax P * ‖x‖ ^ 2`. -/
theorem quadForm_le_lambdaMax_mul_norm_sq [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ n) :
    x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) ≤ lambdaMax P * ‖x‖ ^ 2 := by
  rw [lambdaMax_eq_eigenvalues₀_zero hP, ← inner_toEuclideanLin_eq_dotProduct_mulVec]
  exact (Matrix.isHermitian_iff_isSymm.mpr hP).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
    x

private lemma spectrum_real_conj_of_isUnit (P : Matrix n n ℝ) {S : Matrix n n ℝ}
    (hS : IsUnit S.det) :
    spectrum ℝ (S⁻¹ * P * S) = spectrum ℝ P := by
  let φ : Matrix n n ℝ ≃ₐ[ℝ] Matrix n n ℝ :=
    { toFun := fun M ↦ S⁻¹ * M * S
      invFun := fun M ↦ S * M * S⁻¹
      left_inv := fun M ↦ by
        dsimp only
        rw [Matrix.mul_assoc S⁻¹ M S, ← Matrix.mul_assoc S S⁻¹ (M * S),
          Matrix.mul_nonsing_inv S hS, Matrix.one_mul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv S hS, Matrix.mul_one]
      right_inv := fun M ↦ by
        dsimp only
        rw [Matrix.mul_assoc S M S⁻¹, ← Matrix.mul_assoc S⁻¹ S (M * S⁻¹),
          Matrix.nonsing_inv_mul S hS, Matrix.one_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul S hS, Matrix.mul_one]
      map_mul' := fun M N ↦ by
        calc
          S⁻¹ * (M * N) * S = (S⁻¹ * M) * (S * S⁻¹) * (N * S) := by
            simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS]
          _ = (S⁻¹ * M * S) * (S⁻¹ * N * S) := by simp [Matrix.mul_assoc]
      map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.nonsing_inv_mul S hS] }
  exact AlgEquiv.spectrum_eq φ P

/-- Similarity conjugation `S⁻¹ * P * S` by a nonsingular matrix `S` preserves `lambdaMax`. -/
theorem lambdaMax_conj_of_isUnit {P S : Matrix n n ℝ} (hS : IsUnit S.det) :
    lambdaMax (S⁻¹ * P * S) = lambdaMax P := by
  rw [lambdaMax, lambdaMax, spectrum_real_conj_of_isUnit P hS]

/-- Similarity conjugation `S⁻¹ * P * S` by a nonsingular matrix `S` preserves `lambdaMin`. -/
theorem lambdaMin_conj_of_isUnit {P S : Matrix n n ℝ} (hS : IsUnit S.det) :
    lambdaMin (S⁻¹ * P * S) = lambdaMin P := by
  rw [lambdaMin, lambdaMin, spectrum_real_conj_of_isUnit P hS]

/-- Weyl perturbation bound for `lambdaMax`: for real symmetric matrices `P, Q` on a nonempty index
type, `|lambdaMax P - lambdaMax Q| ≤ ‖P - Q‖` in the Euclidean operator norm. -/
theorem abs_lambdaMax_sub_le_norm [Nonempty n] {P Q : Matrix n n ℝ} (hP : P.IsSymm)
    (hQ : Q.IsSymm) :
    |lambdaMax P - lambdaMax Q| ≤ ‖P - Q‖ := by
  rw [lambdaMax_eq_eigenvalues₀_zero hP, lambdaMax_eq_eigenvalues₀_zero hQ]
  exact (Matrix.isHermitian_iff_isSymm.mpr hP).abs_eigenvalues₀_sub_le_norm
    (Matrix.isHermitian_iff_isSymm.mpr hQ) ⟨0, Fintype.card_pos⟩

/-- Weyl perturbation bound for `lambdaMin`: for real symmetric matrices `P, Q` on a nonempty index
type, `|lambdaMin P - lambdaMin Q| ≤ ‖P - Q‖` in the Euclidean operator norm. -/
theorem abs_lambdaMin_sub_le_norm [Nonempty n] {P Q : Matrix n n ℝ} (hP : P.IsSymm)
    (hQ : Q.IsSymm) :
    |lambdaMin P - lambdaMin Q| ≤ ‖P - Q‖ := by
  rw [lambdaMin_eq_eigenvalues₀_last hP, lambdaMin_eq_eigenvalues₀_last hQ]
  exact (Matrix.isHermitian_iff_isSymm.mpr hP).abs_eigenvalues₀_sub_le_norm
    (Matrix.isHermitian_iff_isSymm.mpr hQ)
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

end RealEigenvalues

/-! ### 3. Standard Saturation $\sigma$ and Class $\mathcal{K}$ Functions -/

section SaturationAndClassK

/-- Unit-amplitude scalar saturation $\sigma(s) = \mathrm{sign}(s)\min\{|s|, 1\}$. -/
noncomputable def scalarSat (s : ℝ) : ℝ := Real.sign s * min |s| 1

/-- Definitional expansion of `Papers.«arxiv-2609.07281».scalarSat`. -/
theorem scalarSat_def (s : ℝ) : scalarSat s = Real.sign s * min |s| 1 := rfl

/-- Componentwise standard saturation $\sigma : \mathbb{R}^m \to [-1, 1]^m$ on
`EuclideanSpace ℝ m`. -/
noncomputable def stdSaturation {m : Type*} (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ scalarSat (u.ofLp i))

/-- Definitional expansion of `Papers.«arxiv-2609.07281».stdSaturation`. -/
theorem stdSaturation_def {m : Type*} (u : EuclideanSpace ℝ m) :
    stdSaturation u = WithLp.toLp 2 (fun i ↦ scalarSat (u.ofLp i)) := rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2609.07281».stdSaturation`. -/
@[simp, grind =]
theorem stdSaturation_ofLp_apply {m : Type*} (u : EuclideanSpace ℝ m) (i : m) :
    (stdSaturation u).ofLp i = scalarSat (u.ofLp i) := rfl

/-- `scalarSat` vanishes at `0`. -/
@[simp, grind =] theorem scalarSat_zero : scalarSat 0 = 0 := by simp [scalarSat]

/-- `stdSaturation` maps `0` to `0`. -/
@[simp, grind =]
theorem stdSaturation_zero {m : Type*} : stdSaturation (0 : EuclideanSpace ℝ m) = 0 := by
  ext i; simp

/-- Clamping identity `scalarSat s = max (-1) (min s 1)`. -/
theorem scalarSat_eq_max_min (s : ℝ) : scalarSat s = max (-1) (min s 1) := by
  rw [scalarSat]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, abs_of_neg hs]
    rcases le_total s (-1) with hs1 | hs1
    · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_left hs1]; ring
    · rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right hs1]; ring
  · simp
  · rw [Real.sign_of_pos hs, abs_of_pos hs]
    rcases le_total s 1 with hs1 | hs1
    · rw [min_eq_left hs1, max_eq_right (by linarith)]; ring
    · rw [min_eq_right hs1, max_eq_right (by linarith)]; ring

/-- Oddness of `scalarSat`: `scalarSat (-s) = -scalarSat s`. -/
@[simp, grind =]
theorem scalarSat_neg (s : ℝ) : scalarSat (-s) = -scalarSat s := by
  rw [scalarSat, Real.sign_neg, abs_neg, neg_mul, scalarSat]

/-- Monotonicity of `scalarSat` on `ℝ`. -/
theorem monotone_scalarSat : Monotone scalarSat := fun _ _ hab ↦ by
  rw [scalarSat_eq_max_min, scalarSat_eq_max_min]
  exact max_le_max_left (-1) (min_le_min_right 1 hab)

/-- Magnitude identity `|scalarSat s| = min |s| 1`. -/
theorem abs_scalarSat_eq_min (s : ℝ) : |scalarSat s| = min |s| 1 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hsign : |Real.sign s| = 1 := by
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · simp [Real.sign_of_neg hlt]
      · simp [Real.sign_of_pos hgt]
    rw [scalarSat, abs_mul, hsign, one_mul, abs_of_nonneg (le_min (abs_nonneg s) zero_le_one)]

/-- Amplitude bound `|scalarSat s| ≤ 1`. -/
theorem abs_scalarSat_le_one (s : ℝ) : |scalarSat s| ≤ 1 :=
  (abs_scalarSat_eq_min s).trans_le (min_le_right |s| 1)

/-- Linear sector bound `|scalarSat s| ≤ |s|`. -/
theorem abs_scalarSat_le_abs (s : ℝ) : |scalarSat s| ≤ |s| :=
  (abs_scalarSat_eq_min s).trans_le (min_le_left |s| 1)

/-- Unsaturated linear region: `scalarSat s = s` whenever `|s| ≤ 1`. -/
theorem scalarSat_of_abs_le_one {s : ℝ} (hs : |s| ≤ 1) : scalarSat s = s := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  rw [scalarSat_eq_max_min, min_eq_left hhi, max_eq_right hlo]

private lemma mul_scalarSat_eq_abs_mul_min {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    s * scalarSat (c * s) = |s| * min (c * |s|) 1 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hcs : c * s < 0 := mul_neg_of_pos_of_neg hc_pos hs
      rw [scalarSat, Real.sign_of_neg hcs, abs_mul, abs_of_pos hc_pos, abs_of_neg hs]
      ring
    · simp
    · have hcs : 0 < c * s := mul_pos hc_pos hs
      rw [scalarSat, Real.sign_of_pos hcs, abs_mul, abs_of_pos hc_pos, abs_of_pos hs]
      ring

/-- Passivity (first-third quadrant sector) nonnegativity `0 ≤ s * scalarSat s`. -/
theorem mul_scalarSat_nonneg (s : ℝ) : 0 ≤ s * scalarSat s := by
  have h := mul_scalarSat_eq_abs_mul_min zero_le_one s
  simp only [one_mul] at h
  rw [h]
  exact mul_nonneg (abs_nonneg s) (le_min (abs_nonneg s) zero_le_one)

/-- Quadratic upper bound `s * scalarSat (c * s) ≤ c * s ^ 2` for nonnegative gain `0 ≤ c`. -/
theorem mul_scalarSat_le_mul_sq {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    s * scalarSat (c * s) ≤ c * s ^ 2 := by
  rw [mul_scalarSat_eq_abs_mul_min hc s]
  calc
    |s| * min (c * |s|) 1 ≤ |s| * (c * |s|) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg s)
    _ = c * |s| ^ 2 := by ring
    _ = c * s ^ 2 := by rw [sq_abs]

/-- Gain monotonicity `s * scalarSat (a * s) ≤ s * scalarSat (b * s)` for `0 ≤ a ≤ b`. -/
theorem mul_scalarSat_mono_gain {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (s : ℝ) :
    s * scalarSat (a * s) ≤ s * scalarSat (b * s) := by
  rw [mul_scalarSat_eq_abs_mul_min ha s, mul_scalarSat_eq_abs_mul_min (ha.trans hab) s]
  exact mul_le_mul_of_nonneg_left
    (min_le_min_right 1 (mul_le_mul_of_nonneg_right hab (abs_nonneg s))) (abs_nonneg s)

/-- `scalarSat` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_scalarSat : LipschitzWith 1 scalarSat := by
  have hid : LipschitzWith 1 (fun s : ℝ ↦ min s 1) := LipschitzWith.id.min_const 1
  have hclamp : LipschitzWith 1 (fun s : ℝ ↦ max (-1 : ℝ) (min s 1)) := by
    simpa using (LipschitzWith.const (-1 : ℝ)).max hid
  intro x y
  rw [scalarSat_eq_max_min, scalarSat_eq_max_min]
  exact hclamp x y

/-- `stdSaturation` is `1`-Lipschitz with respect to the Euclidean norm on `EuclideanSpace ℝ m`. -/
theorem lipschitzWith_one_stdSaturation {m : Type*} [Fintype m] :
    LipschitzWith 1 (stdSaturation (m := m)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlip : ‖scalarSat (u.ofLp i) - scalarSat (v.ofLp i)‖ ≤ ‖u.ofLp i - v.ofLp i‖ := by
    simpa [dist_eq_norm] using lipschitzWith_one_scalarSat.dist_le_mul (u.ofLp i) (v.ofLp i)
  exact pow_le_pow_left₀ (norm_nonneg _) hlip 2

/-- Euclidean norm contraction `‖stdSaturation u‖ ≤ ‖u‖`. -/
theorem norm_stdSaturation_le {m : Type*} [Fintype m] (u : EuclideanSpace ℝ m) :
    ‖stdSaturation u‖ ≤ ‖u‖ := by
  simpa [stdSaturation_zero, dist_zero_right] using
    lipschitzWith_one_stdSaturation.dist_le_mul u 0

/-- The quadratic comparison function `s ↦ s ^ 2` belongs to class $\mathcal{K}$. -/
theorem isClassK_sq : ODE.IsClassK (fun s : ℝ ↦ s ^ 2) :=
  ODE.isClassK_pow two_ne_zero

end SaturationAndClassK

/-! ### 4. Prescribed-Time Stability, Closed-Loop Dynamics, and $T$-FTS Functions -/

section TrajectoryStability

variable {n : Type*} [Fintype n]

/-- `x : ℝ → EuclideanSpace ℝ n` is a classical trajectory of $\dot{x} = f(t, x)$ on `[0, T)` if it
has right-compatible derivative `f t (x t)` within `[0, T)` at every `t ∈ [0, T)`. -/
def IsTrajectoryOn (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ n) : Prop :=
  ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (f t (x t)) (Set.Ico 0 T) t

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsTrajectoryOn`. -/
theorem isTrajectoryOn_def (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ n) :
    IsTrajectoryOn f T x =
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (f t (x t)) (Set.Ico 0 T) t) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsTrajectoryOn`. -/
@[simp, grind =]
theorem isTrajectoryOn_iff {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ n} :
    IsTrajectoryOn f T x ↔
      ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (f t (x t)) (Set.Ico 0 T) t := Iff.rfl

/-- Every trajectory on `[0, T)` is continuous on `[0, T)`. -/
theorem IsTrajectoryOn.continuousOn {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ n} (hx : IsTrajectoryOn f T x) :
    ContinuousOn x (Set.Ico 0 T) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- Lyapunov stability of the origin at initial time `0` over the finite horizon `[0, T)`. -/
def IsLyapunovStableOn (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ n,
    IsTrajectoryOn f T x → ‖x 0‖ < δ → ∀ t ∈ Set.Ico 0 T, ‖x t‖ < ε

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsLyapunovStableOn`. -/
theorem isLyapunovStableOn_def (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ) :
    IsLyapunovStableOn f T =
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ n,
        IsTrajectoryOn f T x → ‖x 0‖ < δ → ∀ t ∈ Set.Ico 0 T, ‖x t‖ < ε) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsLyapunovStableOn`. -/
@[simp, grind =]
theorem isLyapunovStableOn_iff {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {T : ℝ} :
    IsLyapunovStableOn f T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ n,
        IsTrajectoryOn f T x → ‖x 0‖ < δ → ∀ t ∈ Set.Ico 0 T, ‖x t‖ < ε := Iff.rfl

/-- $T$-finite-time stability ($T$-FTS) of $\dot{x} = f(t, x)$ with `Ω` contained in the domain of
attraction: `0 < T`, equilibrium `f t 0 = 0` on `[0, T)`, Lyapunov stability on `[0, T)`, and
convergence `‖x t‖ → 0` as `t → T⁻` for every trajectory starting in `Ω`. -/
def IsFiniteTimeStable (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ n)) : Prop :=
  0 < T ∧ (∀ t ∈ Set.Ico 0 T, f t 0 = 0) ∧ IsLyapunovStableOn f T ∧
    ∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x → x 0 ∈ Ω →
      Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsFiniteTimeStable`. -/
theorem isFiniteTimeStable_def (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ n)) :
    IsFiniteTimeStable f T Ω =
      (0 < T ∧ (∀ t ∈ Set.Ico 0 T, f t 0 = 0) ∧ IsLyapunovStableOn f T ∧
        ∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x → x 0 ∈ Ω →
          Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0)) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsFiniteTimeStable`. -/
@[simp, grind =]
theorem isFiniteTimeStable_iff {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ n)} :
    IsFiniteTimeStable f T Ω ↔
      0 < T ∧ (∀ t ∈ Set.Ico 0 T, f t 0 = 0) ∧ IsLyapunovStableOn f T ∧
        ∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x → x 0 ∈ Ω →
          Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0) := Iff.rfl

/-- Exact $T$-finite-time stability (exact $T$-FTS) of $\dot{x} = f(t, x)$ with `Ω` contained in the
domain of attraction: $T$-FTS together with nonvanishing `x t ≠ 0` on `[0, T)` for every trajectory
with nonzero initial state `x 0 ≠ 0`. -/
def IsExactFiniteTimeStable (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ n)) : Prop :=
  IsFiniteTimeStable f T Ω ∧
    ∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x → x 0 ≠ 0 → ∀ t ∈ Set.Ico 0 T, x t ≠ 0

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsExactFiniteTimeStable`. -/
theorem isExactFiniteTimeStable_def (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ n)) :
    IsExactFiniteTimeStable f T Ω =
      (IsFiniteTimeStable f T Ω ∧
        ∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x → x 0 ≠ 0 →
          ∀ t ∈ Set.Ico 0 T, x t ≠ 0) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsExactFiniteTimeStable`. -/
@[simp, grind =]
theorem isExactFiniteTimeStable_iff {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ n)} :
    IsExactFiniteTimeStable f T Ω ↔
      IsFiniteTimeStable f T Ω ∧
        ∀ x : ℝ → EuclideanSpace ℝ n, IsTrajectoryOn f T x → x 0 ≠ 0 →
          ∀ t ∈ Set.Ico 0 T, x t ≠ 0 := Iff.rfl

/-- Restricting the attraction subset `Ω₁ ⊆ Ω₂` preserves `IsFiniteTimeStable`. -/
theorem IsFiniteTimeStable.mono_domain {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {T : ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ n)} (h : IsFiniteTimeStable f T Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsFiniteTimeStable f T Ω₁ :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx hx0 ↦ h.2.2.2 x hx (hsub hx0)⟩

/-- Restricting the attraction subset `Ω₁ ⊆ Ω₂` preserves `IsExactFiniteTimeStable`. -/
theorem IsExactFiniteTimeStable.mono_domain {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {T : ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ n)} (h : IsExactFiniteTimeStable f T Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) :
    IsExactFiniteTimeStable f T Ω₁ :=
  ⟨h.1.mono_domain hsub, h.2⟩

end TrajectoryStability

section ClosedLoopProblem

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Saturated closed-loop vector field $f(t, x) = A x + B \sigma(U(t, x))$ on
`EuclideanSpace ℝ n`. -/
noncomputable def closedLoopField (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (U : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m)
    (t : ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (A *ᵥ x.ofLp) + WithLp.toLp 2 (B *ᵥ (stdSaturation (U t x)).ofLp)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».closedLoopField`. -/
theorem closedLoopField_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (U : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m) :
    closedLoopField A B U =
      fun t x ↦
        WithLp.toLp 2 (A *ᵥ x.ofLp) + WithLp.toLp 2 (B *ᵥ (stdSaturation (U t x)).ofLp) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2609.07281».closedLoopField`. -/
@[simp, grind =]
theorem closedLoopField_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (U : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m)
    (t : ℝ) (x : EuclideanSpace ℝ n) :
    closedLoopField A B U t x =
      WithLp.toLp 2 (A *ᵥ x.ofLp) + WithLp.toLp 2 (B *ᵥ (stdSaturation (U t x)).ofLp) := rfl

/-- Representation of `closedLoopField` via `Matrix.toEuclideanLin` when decidable
equality is available on `n` and `m`. -/
theorem closedLoopField_eq_toEuclideanLin [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (U : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m)
    (t : ℝ) (x : EuclideanSpace ℝ n) :
    closedLoopField A B U t x =
      A.toEuclideanLin x + B.toEuclideanLin (stdSaturation (U t x)) := rfl

/-- Solvability predicate for the semi-global exact prescribed-time stabilization problem under
actuator saturation: existence of forward trajectories on `[0, T)` from every initial state `x₀` and
exact $T$-FTS of `closedLoopField A B U` with `Ω` contained in the domain of attraction. -/
def SolvesPrescribedTimeProblem (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Ω : Set (EuclideanSpace ℝ n)) (T : ℝ)
    (U : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m) : Prop :=
  (∀ x₀ : EuclideanSpace ℝ n, ∃ x : ℝ → EuclideanSpace ℝ n,
    x 0 = x₀ ∧ IsTrajectoryOn (closedLoopField A B U) T x) ∧
    IsExactFiniteTimeStable (closedLoopField A B U) T Ω

/-- Definitional expansion of `Papers.«arxiv-2609.07281».SolvesPrescribedTimeProblem`. -/
theorem solvesPrescribedTimeProblem_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Ω : Set (EuclideanSpace ℝ n)) (T : ℝ)
    (U : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m) :
    SolvesPrescribedTimeProblem A B Ω T U =
      ((∀ x₀ : EuclideanSpace ℝ n, ∃ x : ℝ → EuclideanSpace ℝ n,
        x 0 = x₀ ∧ IsTrajectoryOn (closedLoopField A B U) T x) ∧
        IsExactFiniteTimeStable (closedLoopField A B U) T Ω) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».SolvesPrescribedTimeProblem`. -/
@[simp, grind =]
theorem solvesPrescribedTimeProblem_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Ω : Set (EuclideanSpace ℝ n)} {T : ℝ}
    {U : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m} :
    SolvesPrescribedTimeProblem A B Ω T U ↔
      (∀ x₀ : EuclideanSpace ℝ n, ∃ x : ℝ → EuclideanSpace ℝ n,
        x 0 = x₀ ∧ IsTrajectoryOn (closedLoopField A B U) T x) ∧
        IsExactFiniteTimeStable (closedLoopField A B U) T Ω := Iff.rfl

/-- Restricting the prescribed initial-state set `Ω₁ ⊆ Ω₂` preserves
`SolvesPrescribedTimeProblem`. -/
theorem SolvesPrescribedTimeProblem.mono_domain {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ n)} {T : ℝ}
    {U : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    (h : SolvesPrescribedTimeProblem A B Ω₂ T U) (hsub : Ω₁ ⊆ Ω₂) :
    SolvesPrescribedTimeProblem A B Ω₁ T U :=
  ⟨h.1, h.2.mono_domain hsub⟩

end ClosedLoopProblem

section PiecewiseContinuousFTS

/-- Piecewise continuity of `g : ℝ → ℝ` on `[0, T)` with values locally contained in compact subsets
of `J`: on every compact subinterval `[0, τ] ⊆ [0, T)`, `g` maps `[0, τ]` into a compact subset
`K ⊆ J` and is continuous within `[0, τ]` off a finite exception set `E`. -/
def IsPiecewiseContinuousInto (g : ℝ → ℝ) (T : ℝ) (J : Set ℝ) : Prop :=
  ∀ τ ∈ Set.Ico 0 T, ∃ E : Finset ℝ, ∃ K : Set ℝ,
    IsCompact K ∧ K ⊆ J ∧ (∀ t ∈ Set.Icc 0 τ, g t ∈ K) ∧
      ∀ t ∈ Set.Icc 0 τ, t ∉ (E : Set ℝ) → ContinuousWithinAt g (Set.Icc 0 τ) t

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsPiecewiseContinuousInto`. -/
theorem isPiecewiseContinuousInto_def (g : ℝ → ℝ) (T : ℝ) (J : Set ℝ) :
    IsPiecewiseContinuousInto g T J =
      (∀ τ ∈ Set.Ico 0 T, ∃ E : Finset ℝ, ∃ K : Set ℝ,
        IsCompact K ∧ K ⊆ J ∧ (∀ t ∈ Set.Icc 0 τ, g t ∈ K) ∧
          ∀ t ∈ Set.Icc 0 τ, t ∉ (E : Set ℝ) → ContinuousWithinAt g (Set.Icc 0 τ) t) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsPiecewiseContinuousInto`. -/
@[simp, grind =]
theorem isPiecewiseContinuousInto_iff {g : ℝ → ℝ} {T : ℝ} {J : Set ℝ} :
    IsPiecewiseContinuousInto g T J ↔
      ∀ τ ∈ Set.Ico 0 T, ∃ E : Finset ℝ, ∃ K : Set ℝ,
        IsCompact K ∧ K ⊆ J ∧ (∀ t ∈ Set.Icc 0 τ, g t ∈ K) ∧
          ∀ t ∈ Set.Icc 0 τ, t ∉ (E : Set ℝ) → ContinuousWithinAt g (Set.Icc 0 τ) t := Iff.rfl

/-- Every function `g` continuous on `[0, T)` taking values in `J` satisfies
`IsPiecewiseContinuousInto g T J`. -/
theorem ContinuousOn.isPiecewiseContinuousInto {g : ℝ → ℝ} {T : ℝ} {J : Set ℝ}
    (hg : ContinuousOn g (Set.Ico 0 T)) (hJ : ∀ t ∈ Set.Ico 0 T, g t ∈ J) :
    IsPiecewiseContinuousInto g T J := by
  intro τ hτ
  have hsub : Set.Icc 0 τ ⊆ Set.Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ.2⟩
  refine ⟨∅, g '' Set.Icc 0 τ, isCompact_Icc.image_of_continuousOn (hg.mono hsub), ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hJ t (hsub ht)
  · exact fun t ht ↦ ⟨t, ht, rfl⟩
  · exact fun t ht _ ↦ (hg.mono hsub) t ht

/-- Monotonicity of `IsPiecewiseContinuousInto` in the target set `J`. -/
theorem IsPiecewiseContinuousInto.mono {g : ℝ → ℝ} {T : ℝ} {J₁ J₂ : Set ℝ}
    (hg : IsPiecewiseContinuousInto g T J₁) (hJ : J₁ ⊆ J₂) :
    IsPiecewiseContinuousInto g T J₂ := by
  intro τ hτ
  obtain ⟨E, K, hK, hKJ, hmem, hcont⟩ := hg τ hτ
  exact ⟨E, K, hK, hKJ.trans hJ, hmem, hcont⟩

/-- A scalar function `lam : ℝ → ℝ` on `[0, T)` is a $T$-FTS function if `0 < T`, `lam` is
piecewise continuous on `[0, T)`, and $\lim_{t \to T^-} \lambda(t) = -\infty$. -/
def IsFTSFunction (lam : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ IsPiecewiseContinuousInto lam T Set.univ ∧
    Filter.Tendsto lam (nhdsWithin T (Set.Iio T)) Filter.atBot

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsFTSFunction`. -/
theorem isFTSFunction_def (lam : ℝ → ℝ) (T : ℝ) :
    IsFTSFunction lam T =
      (0 < T ∧ IsPiecewiseContinuousInto lam T Set.univ ∧
        Filter.Tendsto lam (nhdsWithin T (Set.Iio T)) Filter.atBot) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsFTSFunction`. -/
@[simp, grind =]
theorem isFTSFunction_iff {lam : ℝ → ℝ} {T : ℝ} :
    IsFTSFunction lam T ↔
      0 < T ∧ IsPiecewiseContinuousInto lam T Set.univ ∧
        Filter.Tendsto lam (nhdsWithin T (Set.Iio T)) Filter.atBot := Iff.rfl

end PiecewiseContinuousFTS

/-! ### 5. Spectral Controllability Assumptions and Controllability Index -/

section AssumptionsAndControllabilityIndex

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Structural condition for semi-global prescribed-time stabilization under bounded inputs:
`(A, B)` is Kalman controllable and every complex eigenvalue of `A` lies in the closed left-half
plane (`μ.re ≤ 0`). -/
def IsControllableClosedLHP (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  Matrix.IsControllable A B ∧ ∀ μ ∈ eigenvalueMultiset A, μ.re ≤ 0

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsControllableClosedLHP`. -/
theorem isControllableClosedLHP_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsControllableClosedLHP A B =
      (Matrix.IsControllable A B ∧ ∀ μ ∈ eigenvalueMultiset A, μ.re ≤ 0) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsControllableClosedLHP`. -/
@[simp, grind =]
theorem isControllableClosedLHP_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsControllableClosedLHP A B ↔
      Matrix.IsControllable A B ∧ ∀ μ ∈ eigenvalueMultiset A, μ.re ≤ 0 := Iff.rfl

/-- Imaginary-axis specialization: `(A, B)` is Kalman controllable and every complex eigenvalue of
`A` lies on the imaginary axis (`μ.re = 0`). -/
def IsControllableImagAxis (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  Matrix.IsControllable A B ∧ ∀ μ ∈ eigenvalueMultiset A, μ.re = 0

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsControllableImagAxis`. -/
theorem isControllableImagAxis_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsControllableImagAxis A B =
      (Matrix.IsControllable A B ∧ ∀ μ ∈ eigenvalueMultiset A, μ.re = 0) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsControllableImagAxis`. -/
@[simp, grind =]
theorem isControllableImagAxis_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsControllableImagAxis A B ↔
      Matrix.IsControllable A B ∧ ∀ μ ∈ eigenvalueMultiset A, μ.re = 0 := Iff.rfl

/-- On a nonempty state index type, `IsControllableClosedLHP A B` is equivalent to Kalman
controllability together with `spectralAbscissa A ≤ 0`. -/
theorem isControllableClosedLHP_iff_spectralAbscissa [Nonempty n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} :
    IsControllableClosedLHP A B ↔ Matrix.IsControllable A B ∧ spectralAbscissa A ≤ 0 := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h μ hμ ↦
    (re_le_spectralAbscissa_of_mem_eigenvalueMultiset hμ).trans h⟩
  obtain ⟨μ, hμ, hre⟩ := (isGreatest_spectralAbscissa A).1
  rw [← hre]
  exact h μ (mem_eigenvalueMultiset_iff_mem_spectrum.mpr hμ)

/-- Every imaginary-axis controllable pair `(A, B)` satisfies `IsControllableClosedLHP A B`. -/
theorem IsControllableImagAxis.isControllableClosedLHP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (h : IsControllableImagAxis A B) :
    IsControllableClosedLHP A B :=
  ⟨h.1, fun μ hμ ↦ (h.2 μ hμ).le⟩

/-- If all eigenvalues of `A` lie on the imaginary axis, then `A.trace = 0`. -/
theorem IsControllableImagAxis.trace_eq_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (h : IsControllableImagAxis A B) :
    A.trace = 0 := by
  rw [← sum_re_eigenvalueMultiset]
  refine Multiset.sum_eq_zero fun r hr ↦ ?_
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
  exact h.2 μ hμ

/-- On a nonempty state index type, if `IsControllableImagAxis A B` holds, then
`minEigenvalueRe A = 0`. -/
theorem IsControllableImagAxis.minEigenvalueRe_eq_zero [Nonempty n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (h : IsControllableImagAxis A B) :
    minEigenvalueRe A = 0 := by
  obtain ⟨μ, hμ, hre⟩ := (isLeast_minEigenvalueRe A).1
  rw [← hre]
  exact h.2 μ (mem_eigenvalueMultiset_iff_mem_spectrum.mpr hμ)

/-- On a nonempty state index type, if `IsControllableClosedLHP A B` holds, then
`minEigenvalueRe A ≤ 0`. -/
theorem IsControllableClosedLHP.minEigenvalueRe_nonpos [Nonempty n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (h : IsControllableClosedLHP A B) :
    minEigenvalueRe A ≤ 0 :=
  (minEigenvalueRe_le_spectralAbscissa A).trans
    (isControllableClosedLHP_iff_spectralAbscissa.mp h).2

private lemma multiset_sum_nonpos {s : Multiset ℝ} (hs : ∀ r ∈ s, r ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact add_nonpos (hs a (Multiset.mem_cons_self a s))
      (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))

/-- If all eigenvalues of `A` lie in the closed left-half plane, then `A.trace ≤ 0`. -/
theorem IsControllableClosedLHP.trace_nonpos {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (h : IsControllableClosedLHP A B) :
    A.trace ≤ 0 := by
  rw [← sum_re_eigenvalueMultiset]
  refine multiset_sum_nonpos fun r hr ↦ ?_
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
  exact h.2 μ hμ

/-- Controllability index $\mu_{\mathrm{c}}$ of `(A, B)`: the minimal horizon $k \in \mathbb{N}$ at
which the $k$-step reachable submodule equals the full Kalman reachable submodule. -/
noncomputable def controllabilityIndex (A : Matrix n n ℝ) (B : Matrix n m ℝ) : ℕ :=
  sInf {k : ℕ | Matrix.reachableSubmoduleUpTo A B k = Matrix.reachableSubmodule A B}

/-- Definitional expansion of `Papers.«arxiv-2609.07281».controllabilityIndex`. -/
theorem controllabilityIndex_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    controllabilityIndex A B =
      sInf {k : ℕ | Matrix.reachableSubmoduleUpTo A B k = Matrix.reachableSubmodule A B} := rfl

/-- At horizon `controllabilityIndex A B`, `Matrix.reachableSubmoduleUpTo` already attains
`Matrix.reachableSubmodule A B`. -/
@[simp, grind =]
theorem reachableSubmoduleUpTo_controllabilityIndex (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Matrix.reachableSubmoduleUpTo A B (controllabilityIndex A B) =
      Matrix.reachableSubmodule A B :=
  Nat.sInf_mem (s := {k : ℕ | Matrix.reachableSubmoduleUpTo A B k = Matrix.reachableSubmodule A B})
    ⟨Fintype.card n, Matrix.reachableSubmoduleUpTo_card A B⟩

/-- Minimality of `controllabilityIndex A B` among horizons attaining `reachableSubmodule A B`. -/
theorem controllabilityIndex_le_of_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {k : ℕ}
    (hk : Matrix.reachableSubmoduleUpTo A B k = Matrix.reachableSubmodule A B) :
    controllabilityIndex A B ≤ k :=
  Nat.sInf_le hk

/-- By Cayley–Hamilton truncation, `controllabilityIndex A B ≤ Fintype.card n`. -/
theorem controllabilityIndex_le_card (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    controllabilityIndex A B ≤ Fintype.card n :=
  controllabilityIndex_le_of_eq (Matrix.reachableSubmoduleUpTo_card A B)

/-- On a nonempty state index type, every Kalman controllable pair `(A, B)` has
`1 ≤ controllabilityIndex A B`. -/
theorem one_le_controllabilityIndex_of_isControllable [Nonempty n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (h : Matrix.IsControllable A B) :
    1 ≤ controllabilityIndex A B := by
  by_contra hlt
  have hzero : controllabilityIndex A B = 0 := by omega
  have hbot : (⊥ : Submodule ℝ (n → ℝ)) = ⊤ := by
    calc
      (⊥ : Submodule ℝ (n → ℝ)) = Matrix.reachableSubmoduleUpTo A B 0 :=
        (Matrix.reachableSubmoduleUpTo_zero A B).symm
      _ = Matrix.reachableSubmoduleUpTo A B (controllabilityIndex A B) := by rw [hzero]
      _ = Matrix.reachableSubmodule A B := reachableSubmoduleUpTo_controllabilityIndex A B
      _ = ⊤ := Matrix.isControllable_iff.mp h
  exact bot_ne_top hbot

end AssumptionsAndControllabilityIndex

/-! ### 6. Rational Scalar and Matrix Functions on Parameter Domains -/

section RationalMatrixFunctions

/-- A real function `f : ℝ → ℝ` is rational on `S : Set ℝ` if there exist real polynomials `p, q`
such that `q` has no zeros in `S` and `f γ = p.eval γ / q.eval γ` for all `γ ∈ S`. -/
def IsRationalFunctionOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ p q : Polynomial ℝ, (∀ γ ∈ S, q.eval γ ≠ 0) ∧ ∀ γ ∈ S, f γ = p.eval γ / q.eval γ

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsRationalFunctionOn`. -/
theorem isRationalFunctionOn_def (f : ℝ → ℝ) (S : Set ℝ) :
    IsRationalFunctionOn f S =
      (∃ p q : Polynomial ℝ, (∀ γ ∈ S, q.eval γ ≠ 0) ∧ ∀ γ ∈ S, f γ = p.eval γ / q.eval γ) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsRationalFunctionOn`. -/
@[simp, grind =]
theorem isRationalFunctionOn_iff {f : ℝ → ℝ} {S : Set ℝ} :
    IsRationalFunctionOn f S ↔
      ∃ p q : Polynomial ℝ, (∀ γ ∈ S, q.eval γ ≠ 0) ∧ ∀ γ ∈ S, f γ = p.eval γ / q.eval γ :=
  Iff.rfl

/-- A matrix-valued map `M : ℝ → Matrix m n ℝ` is rational on `S : Set ℝ` if every entry
`γ ↦ M γ i j` is a rational function on `S`. -/
def IsRationalMatrixOn {m n : Type*} (M : ℝ → Matrix m n ℝ) (S : Set ℝ) : Prop :=
  ∀ i j, IsRationalFunctionOn (fun γ ↦ M γ i j) S

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsRationalMatrixOn`. -/
theorem isRationalMatrixOn_def {m n : Type*} (M : ℝ → Matrix m n ℝ) (S : Set ℝ) :
    IsRationalMatrixOn M S = (∀ i j, IsRationalFunctionOn (fun γ ↦ M γ i j) S) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsRationalMatrixOn`. -/
@[simp, grind =]
theorem isRationalMatrixOn_iff {m n : Type*} {M : ℝ → Matrix m n ℝ} {S : Set ℝ} :
    IsRationalMatrixOn M S ↔ ∀ i j, IsRationalFunctionOn (fun γ ↦ M γ i j) S := Iff.rfl

/-- Subset monotonicity of `IsRationalFunctionOn`. -/
theorem IsRationalFunctionOn.mono {f : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hf : IsRationalFunctionOn f S₂) (hS : S₁ ⊆ S₂) :
    IsRationalFunctionOn f S₁ := by
  obtain ⟨p, q, hq, heq⟩ := hf
  exact ⟨p, q, fun γ hγ ↦ hq γ (hS hγ), fun γ hγ ↦ heq γ (hS hγ)⟩

/-- Pointwise congruence of `IsRationalFunctionOn` on `S`. -/
theorem IsRationalFunctionOn.congr {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (hfg : ∀ γ ∈ S, f γ = g γ) :
    IsRationalFunctionOn g S := by
  obtain ⟨p, q, hq, heq⟩ := hf
  exact ⟨p, q, hq, fun γ hγ ↦ (hfg γ hγ).symm.trans (heq γ hγ)⟩

/-- Every polynomial evaluation `γ ↦ p.eval γ` is rational on any set `S`. -/
theorem isRationalFunctionOn_eval (p : Polynomial ℝ) (S : Set ℝ) :
    IsRationalFunctionOn (fun γ ↦ p.eval γ) S :=
  ⟨p, 1, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Every constant scalar function `γ ↦ c` is rational on any set `S`. -/
theorem isRationalFunctionOn_const (c : ℝ) (S : Set ℝ) :
    IsRationalFunctionOn (fun _ ↦ c) S := by
  simpa using isRationalFunctionOn_eval (Polynomial.C c) S

/-- The identity map `γ ↦ γ` is rational on any set `S`. -/
theorem isRationalFunctionOn_id (S : Set ℝ) :
    IsRationalFunctionOn (fun γ ↦ γ) S := by
  simpa using isRationalFunctionOn_eval Polynomial.X S

/-- Closure of `IsRationalFunctionOn` under addition. -/
theorem IsRationalFunctionOn.add {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (hg : IsRationalFunctionOn g S) :
    IsRationalFunctionOn (fun γ ↦ f γ + g γ) S := by
  obtain ⟨p₁, q₁, hq₁, hf₁⟩ := hf
  obtain ⟨p₂, q₂, hq₂, hg₂⟩ := hg
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero (hq₁ γ hγ) (hq₂ γ hγ)
  · dsimp only
    rw [hf₁ γ hγ, hg₂ γ hγ, div_add_div _ _ (hq₁ γ hγ) (hq₂ γ hγ)]
    simp only [Polynomial.eval_add, Polynomial.eval_mul]
    ring

/-- Closure of `IsRationalFunctionOn` under negation. -/
theorem IsRationalFunctionOn.neg {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) :
    IsRationalFunctionOn (fun γ ↦ -f γ) S := by
  obtain ⟨p, q, hq, heq⟩ := hf
  refine ⟨-p, q, hq, fun γ hγ ↦ ?_⟩
  dsimp only
  rw [heq γ hγ, Polynomial.eval_neg, neg_div]

/-- Closure of `IsRationalFunctionOn` under subtraction. -/
theorem IsRationalFunctionOn.sub {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (hg : IsRationalFunctionOn g S) :
    IsRationalFunctionOn (fun γ ↦ f γ - g γ) S := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `IsRationalFunctionOn` under multiplication. -/
theorem IsRationalFunctionOn.mul {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (hg : IsRationalFunctionOn g S) :
    IsRationalFunctionOn (fun γ ↦ f γ * g γ) S := by
  obtain ⟨p₁, q₁, hq₁, hf₁⟩ := hf
  obtain ⟨p₂, q₂, hq₂, hg₂⟩ := hg
  refine ⟨p₁ * p₂, q₁ * q₂, fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero (hq₁ γ hγ) (hq₂ γ hγ)
  · dsimp only
    rw [hf₁ γ hγ, hg₂ γ hγ, div_mul_div_comm, Polynomial.eval_mul, Polynomial.eval_mul]

/-- Closure of `IsRationalFunctionOn` under constant scalar multiplication. -/
theorem IsRationalFunctionOn.const_mul {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (c : ℝ) :
    IsRationalFunctionOn (fun γ ↦ c * f γ) S :=
  (isRationalFunctionOn_const c S).mul hf

/-- Closure of `IsRationalFunctionOn` under finite sums. -/
theorem isRationalFunctionOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, IsRationalFunctionOn (f i) S) :
    IsRationalFunctionOn (fun γ ↦ ∑ i ∈ s, f i γ) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRationalFunctionOn_const 0 S
  | insert a s ha ih =>
    have hsum : (fun γ ↦ ∑ i ∈ insert a s, f i γ) = fun γ ↦ f a γ + ∑ i ∈ s, f i γ := by
      ext γ
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `IsRationalFunctionOn` under finite products. -/
theorem isRationalFunctionOn_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, IsRationalFunctionOn (f i) S) :
    IsRationalFunctionOn (fun γ ↦ ∏ i ∈ s, f i γ) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRationalFunctionOn_const 1 S
  | insert a s ha ih =>
    have hprod : (fun γ ↦ ∏ i ∈ insert a s, f i γ) = fun γ ↦ f a γ * ∏ i ∈ s, f i γ := by
      ext γ
      exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `IsRationalFunctionOn` under pointwise inversion when nonvanishing on `S`. -/
theorem IsRationalFunctionOn.inv {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (hne : ∀ γ ∈ S, f γ ≠ 0) :
    IsRationalFunctionOn (fun γ ↦ (f γ)⁻¹) S := by
  obtain ⟨p, q, _, heq⟩ := hf
  refine ⟨q, p, fun γ hγ hp0 ↦ hne γ hγ (by rw [heq γ hγ, hp0, zero_div]), fun γ hγ ↦ ?_⟩
  dsimp only
  rw [heq γ hγ, inv_div]

/-- Closure of `IsRationalFunctionOn` under division when the denominator is nonvanishing on `S`. -/
theorem IsRationalFunctionOn.div {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (hg : IsRationalFunctionOn g S) (hne : ∀ γ ∈ S, g γ ≠ 0) :
    IsRationalFunctionOn (fun γ ↦ f γ / g γ) S := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

/-- Every function rational on an open set `S` is differentiable at every point `γ ∈ S`. -/
theorem IsRationalFunctionOn.differentiableAt {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (hS : IsOpen S) {γ : ℝ} (hγ : γ ∈ S) :
    DifferentiableAt ℝ f γ := by
  obtain ⟨p, q, hq, heq⟩ := hf
  have hrat : DifferentiableAt ℝ (fun x ↦ p.eval x / q.eval x) γ :=
    p.differentiableAt.div q.differentiableAt (hq γ hγ)
  exact hrat.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hS.mem_nhds hγ) heq)

/-- Subset monotonicity of `IsRationalMatrixOn`. -/
theorem IsRationalMatrixOn.mono {m n : Type*} {M : ℝ → Matrix m n ℝ} {S₁ S₂ : Set ℝ}
    (hM : IsRationalMatrixOn M S₂) (hS : S₁ ⊆ S₂) :
    IsRationalMatrixOn M S₁ :=
  fun i j ↦ (hM i j).mono hS

/-- Pointwise congruence of `IsRationalMatrixOn` on `S`. -/
theorem IsRationalMatrixOn.congr {m n : Type*} {M N : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hM : IsRationalMatrixOn M S) (hMN : ∀ γ ∈ S, M γ = N γ) :
    IsRationalMatrixOn N S :=
  fun i j ↦ (hM i j).congr fun γ hγ ↦ by rw [hMN γ hγ]

/-- Every constant matrix `γ ↦ C` is rational on any set `S`. -/
theorem isRationalMatrixOn_const {m n : Type*} (C : Matrix m n ℝ) (S : Set ℝ) :
    IsRationalMatrixOn (fun _ ↦ C) S :=
  fun i j ↦ isRationalFunctionOn_const (C i j) S

/-- Every matrix whose entries are evaluations of polynomials `P i j` is rational on any `S`. -/
theorem isRationalMatrixOn_eval {m n : Type*} (P : Matrix m n (Polynomial ℝ)) (S : Set ℝ) :
    IsRationalMatrixOn (fun γ ↦ Matrix.of fun i j ↦ (P i j).eval γ) S :=
  fun i j ↦ isRationalFunctionOn_eval (P i j) S

/-- Closure of `IsRationalMatrixOn` under matrix addition. -/
theorem IsRationalMatrixOn.add {m n : Type*} {M N : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hM : IsRationalMatrixOn M S) (hN : IsRationalMatrixOn N S) :
    IsRationalMatrixOn (fun γ ↦ M γ + N γ) S :=
  fun i j ↦ (hM i j).add (hN i j)

/-- Closure of `IsRationalMatrixOn` under matrix negation. -/
theorem IsRationalMatrixOn.neg {m n : Type*} {M : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hM : IsRationalMatrixOn M S) :
    IsRationalMatrixOn (fun γ ↦ -M γ) S :=
  fun i j ↦ (hM i j).neg

/-- Closure of `IsRationalMatrixOn` under matrix subtraction. -/
theorem IsRationalMatrixOn.sub {m n : Type*} {M N : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hM : IsRationalMatrixOn M S) (hN : IsRationalMatrixOn N S) :
    IsRationalMatrixOn (fun γ ↦ M γ - N γ) S :=
  fun i j ↦ (hM i j).sub (hN i j)

/-- Closure of `IsRationalMatrixOn` under scalar multiplication by a rational scalar function. -/
theorem IsRationalMatrixOn.smul {m n : Type*} {f : ℝ → ℝ} {M : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (hM : IsRationalMatrixOn M S) :
    IsRationalMatrixOn (fun γ ↦ f γ • M γ) S :=
  fun i j ↦ hf.mul (hM i j)

/-- Closure of `IsRationalMatrixOn` under constant scalar multiplication. -/
theorem IsRationalMatrixOn.const_smul {m n : Type*} {M : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hM : IsRationalMatrixOn M S) (c : ℝ) :
    IsRationalMatrixOn (fun γ ↦ c • M γ) S :=
  IsRationalMatrixOn.smul (isRationalFunctionOn_const c S) hM

/-- Closure of `IsRationalMatrixOn` under matrix transposition. -/
theorem IsRationalMatrixOn.transpose {m n : Type*} {M : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hM : IsRationalMatrixOn M S) :
    IsRationalMatrixOn (fun γ ↦ (M γ)ᵀ) S :=
  fun i j ↦ hM j i

/-- Closure of `IsRationalMatrixOn` under matrix multiplication. -/
theorem IsRationalMatrixOn.mul {l m n : Type*} [Fintype m] {M : ℝ → Matrix l m ℝ}
    {N : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hM : IsRationalMatrixOn M S) (hN : IsRationalMatrixOn N S) :
    IsRationalMatrixOn (fun γ ↦ M γ * N γ) S :=
  fun i k ↦ isRationalFunctionOn_finset_sum Finset.univ fun j _ ↦ (hM i j).mul (hN j k)

/-- The determinant of a rational square matrix family on `S` is a rational scalar function on
`S`. -/
theorem IsRationalMatrixOn.det {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {S : Set ℝ} (hM : IsRationalMatrixOn M S) :
    IsRationalFunctionOn (fun γ ↦ (M γ).det) S := by
  have hdet : (fun γ ↦ (M γ).det) =
      fun γ ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, M γ (σ i) i := by
    ext γ
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine isRationalFunctionOn_finset_sum Finset.univ fun σ _ ↦ ?_
  exact (isRationalFunctionOn_finset_prod Finset.univ fun i _ ↦ hM (σ i) i).const_mul _

/-- The adjugate of a rational square matrix family on `S` is rational on `S`. -/
theorem IsRationalMatrixOn.adjugate {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {S : Set ℝ} (hM : IsRationalMatrixOn M S) :
    IsRationalMatrixOn (fun γ ↦ (M γ).adjugate) S := by
  intro i j
  have hadj : (fun γ ↦ (M γ).adjugate i j) =
      fun γ ↦ ((M γ).updateRow j (Pi.single i 1)).det := by
    ext γ
    exact Matrix.adjugate_apply (M γ) i j
  rw [hadj]
  refine IsRationalMatrixOn.det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simpa [Matrix.updateRow_self] using
      isRationalFunctionOn_const (Pi.single (M := fun _ : n ↦ ℝ) i (1 : ℝ) c) S
  · simpa [Matrix.updateRow_ne hr] using hM r c

/-- Nonsingular matrix inverse of a rational square matrix family on `S`: if `(M γ).det ≠ 0` for
all `γ ∈ S`, then `γ ↦ (M γ)⁻¹` is rational on `S`. -/
theorem IsRationalMatrixOn.inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {S : Set ℝ} (hM : IsRationalMatrixOn M S)
    (hdet : ∀ γ ∈ S, (M γ).det ≠ 0) :
    IsRationalMatrixOn (fun γ ↦ (M γ)⁻¹) S := by
  have hinv : (fun γ ↦ (M γ)⁻¹) = fun γ ↦ ((M γ).det)⁻¹ • (M γ).adjugate := by
    ext γ i j
    simp [Matrix.inv_def]
  rw [hinv]
  exact IsRationalMatrixOn.smul (hM.det.inv hdet) hM.adjugate

/-- Every matrix family rational on an open set `S` is differentiable at every point `γ ∈ S`. -/
theorem IsRationalMatrixOn.differentiableAt {m n : Type*}
    {M : ℝ → Matrix m n ℝ} {S : Set ℝ} (hM : IsRationalMatrixOn M S)
    (hS : IsOpen S) {γ : ℝ} (hγ : γ ∈ S) :
    DifferentiableAt ℝ M γ := by
  let e : (m × n → ℝ) →L[ℝ] Matrix m n ℝ :=
    { toFun := fun g ↦ Matrix.of fun i j ↦ g (i, j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_matrix fun i j ↦ continuous_apply (i, j) }
  obtain ⟨f', hf'⟩ :=
    differentiableAt_pi.mpr fun p : m × n ↦ (hM p.1 p.2).differentiableAt hS hγ
  exact ⟨e.comp f', .of_isLittleOTVS (e.isBigOTVS_fun_comp.trans_isLittleOTVS hf'.isLittleOTVS)⟩

end RationalMatrixFunctions

end Papers.arxiv_2609_07281

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.Basic
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2609_13074.LinearStability
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Spectral Reduction, Stability Metrics, and Routh–Hurwitz Criteria

This module formalizes the spectral reduction of the `3 × 3` shifting and scaling eigenvalue
problems, the shifting, scaling, and overall stability metrics `\Lambda_{\mathrm{shift}}`,
`\Lambda_{\mathrm{scale}}`, and `\Lambda`, and the exact quadratic and cubic Routh–Hurwitz
stability criteria under standard Lean axioms.

For any `3 × 3` matrix over a commutative ring, the characteristic polynomial expands explicitly in
terms of the trace, second principal-minor invariant `Matrix.principalMinorSum 2`
(`principalMinorSum_two_subtypePop`), and determinant. In the shifting subspace, translation
invariance (`det = 0`) factors `(shiftGenMatrixReal P a).charpoly` as `X * shiftReducedQuadReal
P a`, isolating the two non-translational shifting eigenvalues. Exact quadratic and cubic
Routh–Hurwitz theorems characterize when all complex roots of a real quadratic or cubic lie strictly
in the open left half-plane `\mathrm{Re}(z) < 0` in terms of real invariants, yielding necessary and
sufficient conditions for `IsLinearlyStable`, `Matrix.IsHurwitzStable`,
`Polynomial.IsComplexHurwitzStable`, and the scaling Hopf boundary.

## Main declarations

* `Papers.arxiv_2609_13074.principalMinorSum_two_subtypePop`,
  `Papers.arxiv_2609_13074.det_mat3_sub_smul`,
  `Papers.arxiv_2609_13074.charpoly_mat3` — explicit cubic characteristic polynomial expansion
  for `3 × 3` matrices over `SubtypePop` via canonical `Matrix.principalMinorSum`.
* `Papers.arxiv_2609_13074.shiftTrace`,
  `Papers.arxiv_2609_13074.shiftSecondInvariant`,
  `Papers.arxiv_2609_13074.scaleTrace`,
  `Papers.arxiv_2609_13074.scaleSecondInvariant`,
  `Papers.arxiv_2609_13074.scaleDet`,
  `Papers.arxiv_2609_13074.shiftCharpolyReal`,
  `Papers.arxiv_2609_13074.shiftReducedQuadReal`,
  `Papers.arxiv_2609_13074.scaleCharpolyReal`,
  `Papers.arxiv_2609_13074.shiftCharpolyReal_eq_X_mul_reduced`,
  `Papers.arxiv_2609_13074.det_shiftGenMatrix_sub_smul` — real matrix invariants and shifting
  polynomial factorization isolating the translational zero mode.
* `Papers.arxiv_2609_13074.shiftEigenvalues`,
  `Papers.arxiv_2609_13074.scaleEigenvalues`,
  `Papers.arxiv_2609_13074.nonZeroShiftEigenvalues`,
  `Papers.arxiv_2609_13074.nonTransShiftEigenvalues`,
  `Papers.arxiv_2609_13074.lambdaShift`,
  `Papers.arxiv_2609_13074.lambdaShiftReduced`,
  `Papers.arxiv_2609_13074.lambdaScale`,
  `Papers.arxiv_2609_13074.stabilityMetric`,
  `Papers.arxiv_2609_13074.IsLinearlyStable`,
  `Papers.arxiv_2609_13074.IsShiftDominantInstability`,
  `Papers.arxiv_2609_13074.IsScaleDominantInstability` — eigenvalue multisets, stability
  metrics `\Lambda_{\mathrm{shift}}, \Lambda_{\mathrm{scale}}, \Lambda`, and instability mode
  classification predicates.
* `Papers.arxiv_2609_13074.lambdaShiftReduced_lt_zero_iff_routh_hurwitz`,
  `Papers.arxiv_2609_13074.shiftReducedQuadReal_isComplexHurwitzStable_iff`,
  `Papers.arxiv_2609_13074.scaleGenMatrixReal_isHurwitzStable_iff_lambdaScale_lt_zero`,
  `Papers.arxiv_2609_13074.scaleCharpolyReal_isComplexHurwitzStable_iff`,
  `Papers.arxiv_2609_13074.lambdaScale_lt_zero_iff_routh_hurwitz`,
  `Papers.arxiv_2609_13074.isLinearlyStable_iff_routh_hurwitz`,
  `Papers.arxiv_2609_13074.scaleHopfBoundary`,
  `Papers.arxiv_2609_13074.scaleHopfBoundary.exists_purelyImaginary_eigenvalue`,
  `Papers.arxiv_2609_13074.scaleHopfBoundary.not_isHurwitzStable` — exact quadratic and cubic
  Routh–Hurwitz criteria, Hurwitz stability bridges, and scaling Hopf bifurcation boundary.

## Source correspondence

* Section 4.1, lines 274–291, Eq. (4.5):
  `shiftTrace`, `shiftSecondInvariant`, `shiftCharpolyReal`, `shiftReducedQuadReal`,
  `shiftCharpolyReal_eq_X_mul_reduced`, `det_shiftGenMatrix_sub_smul`.
* Section 4.2, lines 292–310, Eq. (4.6):
  `scaleTrace`, `scaleSecondInvariant`, `scaleDet`, `scaleCharpolyReal`, `scaleCharpolyReal_eq`.
* Section 4.3, lines 311–326 and Section 5.1 Hopf boundary (line 336):
  `shiftEigenvalues`, `scaleEigenvalues`, `nonZeroShiftEigenvalues`, `nonTransShiftEigenvalues`,
  `lambdaShift`, `lambdaShiftReduced`, `lambdaScale`, `stabilityMetric`, `IsLinearlyStable`,
  `IsShiftDominantInstability`, `IsScaleDominantInstability`,
  `lambdaShiftReduced_lt_zero_iff_routh_hurwitz`, `shiftReducedQuadReal_isComplexHurwitzStable_iff`,
  `scaleGenMatrixReal_isHurwitzStable_iff_lambdaScale_lt_zero`,
  `scaleCharpolyReal_isComplexHurwitzStable_iff`, `lambdaScale_lt_zero_iff_routh_hurwitz`,
  `isLinearlyStable_iff_routh_hurwitz`, `scaleHopfBoundary`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2609_13074

private def popFinEquiv : SubtypePop ≃ Fin 3 where
  toFun
    | .exc => 0
    | .pv => 1
    | .sst => 2
  invFun
    | ⟨0, _⟩ => .exc
    | ⟨1, _⟩ => .pv
    | ⟨2, _⟩ => .sst
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma trace_reindex_popFinEquiv {R : Type*} [CommRing R]
    (M : Matrix SubtypePop SubtypePop R) :
    Matrix.trace (Matrix.reindex popFinEquiv popFinEquiv M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv popFinEquiv.symm _ _ fun _ ↦ rfl

/-- Explicit expansion of `M.principalMinorSum 2` as the sum of the three `2 × 2` principal minors
of a `3 × 3` matrix indexed by `SubtypePop`. -/
theorem principalMinorSum_two_subtypePop {R : Type*} [CommRing R]
    (M : Matrix SubtypePop SubtypePop R) :
    M.principalMinorSum 2 =
      (M .exc .exc * M .pv .pv - M .exc .pv * M .pv .exc) +
        (M .exc .exc * M .sst .sst - M .exc .sst * M .sst .exc) +
        (M .pv .pv * M .sst .sst - M .pv .sst * M .sst .pv) := by
  rw [← Matrix.principalMinorSum_reindex popFinEquiv M 2, Matrix.principalMinorSum_two_fin_three]
  simp [popFinEquiv]

/-- Exact cubic formula for the characteristic polynomial `M.charpoly` of any `3 × 3` matrix over
a commutative ring, expressed via `Matrix.trace`, `Matrix.principalMinorSum 2`, and `Matrix.det`.
-/
theorem charpoly_mat3 {R : Type*} [CommRing R] (M : Matrix SubtypePop SubtypePop R) :
    M.charpoly =
      X ^ 3 - C (Matrix.trace M) * X ^ 2 + C (M.principalMinorSum 2) * X - C (Matrix.det M) := by
  rw [← Matrix.charpoly_reindex popFinEquiv M, Matrix.charpoly_fin_three,
    trace_reindex_popFinEquiv, Matrix.principalMinorSum_reindex, Matrix.det_reindex_self]

/-- Exact cubic expansion of `det (M - z • 1)` for any `3 × 3` matrix over a commutative ring:
`det (M - z • 1) = -(z³ - tr(M) z² + (M.principalMinorSum 2) z - det(M))`. -/
theorem det_mat3_sub_smul {R : Type*} [CommRing R] (M : Matrix SubtypePop SubtypePop R)
    (z : R) :
    Matrix.det (M - z • (1 : Matrix SubtypePop SubtypePop R)) =
      -(z ^ 3 - Matrix.trace M * z ^ 2 + M.principalMinorSum 2 * z - Matrix.det M) := by
  have hneg : M - z • (1 : Matrix SubtypePop SubtypePop R) =
      -(Matrix.scalar SubtypePop z - M) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hneg, Matrix.det_neg, card_subtypePop, ← Matrix.eval_charpoly, charpoly_mat3]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- Trace invariant of the generalized shifting matrix `shiftGenMatrixReal P a`. -/
def shiftTrace (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  Matrix.trace (shiftGenMatrixReal P a)

/-- Unfolds `shiftTrace`. -/
theorem shiftTrace_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    shiftTrace P a = Matrix.trace (shiftGenMatrixReal P a) := by rfl

/-- Second invariant (sum of `2 × 2` principal minors) of `shiftGenMatrixReal P a`. -/
def shiftSecondInvariant (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  (shiftGenMatrixReal P a).principalMinorSum 2

/-- Unfolds `shiftSecondInvariant`. -/
theorem shiftSecondInvariant_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    shiftSecondInvariant P a = (shiftGenMatrixReal P a).principalMinorSum 2 := by rfl

/-- Trace invariant of the generalized scaling matrix `scaleGenMatrixReal P a`. -/
def scaleTrace (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  Matrix.trace (scaleGenMatrixReal P a)

/-- Unfolds `scaleTrace`. -/
theorem scaleTrace_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    scaleTrace P a = Matrix.trace (scaleGenMatrixReal P a) := by rfl

/-- Second invariant (sum of `2 × 2` principal minors) of `scaleGenMatrixReal P a`. -/
def scaleSecondInvariant (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  (scaleGenMatrixReal P a).principalMinorSum 2

/-- Unfolds `scaleSecondInvariant`. -/
theorem scaleSecondInvariant_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    scaleSecondInvariant P a = (scaleGenMatrixReal P a).principalMinorSum 2 := by rfl

/-- Determinant invariant of the generalized scaling matrix `scaleGenMatrixReal P a`. -/
def scaleDet (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  Matrix.det (scaleGenMatrixReal P a)

/-- Unfolds `scaleDet`. -/
theorem scaleDet_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    scaleDet P a = Matrix.det (scaleGenMatrixReal P a) := by rfl

/-- Real cubic characteristic polynomial of `shiftGenMatrixReal P a`. -/
def shiftCharpolyReal (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ[X] :=
  (shiftGenMatrixReal P a).charpoly

/-- Unfolds `shiftCharpolyReal`. -/
theorem shiftCharpolyReal_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    shiftCharpolyReal P a = (shiftGenMatrixReal P a).charpoly := by rfl

/-- Real reduced quadratic polynomial `X² - shiftTrace · X + shiftSecondInvariant` governing the
non-translational shifting eigenvalues. -/
def shiftReducedQuadReal (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ[X] :=
  X ^ 2 - C (shiftTrace P a) * X + C (shiftSecondInvariant P a)

/-- Unfolds `shiftReducedQuadReal`. -/
theorem shiftReducedQuadReal_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    shiftReducedQuadReal P a = X ^ 2 - C (shiftTrace P a) * X + C (shiftSecondInvariant P a) := by
  rfl

/-- Real cubic characteristic polynomial of `scaleGenMatrixReal P a`. -/
def scaleCharpolyReal (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ[X] :=
  (scaleGenMatrixReal P a).charpoly

/-- Unfolds `scaleCharpolyReal`. -/
theorem scaleCharpolyReal_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    scaleCharpolyReal P a = (scaleGenMatrixReal P a).charpoly := by rfl

/-- Exact factorization of the real shifting characteristic polynomial into `X` times the reduced
quadratic when `det (shiftGenMatrixReal P a) = 0`. -/
theorem shiftCharpolyReal_eq_X_mul_reduced {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) :
    shiftCharpolyReal P a = X * shiftReducedQuadReal P a := by
  rw [shiftCharpolyReal_def, charpoly_mat3, det_shiftGenMatrixReal_eq_zero hτ hderiv, map_zero,
    sub_zero, shiftReducedQuadReal_def, shiftTrace_def, shiftSecondInvariant_def]
  ring

/-- Exact factorization of `det (shiftGenMatrix P a - z • 1)` showing the guaranteed translational
zero root `z = 0` and the reduced non-translational quadratic:
`det (shiftGenMatrix P a - z • 1) = -z * (z² - shiftTrace · z + shiftSecondInvariant)`. -/
theorem det_shiftGenMatrix_sub_smul {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0)
    (z : ℂ) :
    Matrix.det (shiftGenMatrix P a - z • (1 : Matrix SubtypePop SubtypePop ℂ)) =
      -z * (z ^ 2 - (shiftTrace P a : ℂ) * z + (shiftSecondInvariant P a : ℂ)) := by
  rw [det_mat3_sub_smul, det_shiftGenMatrix_eq_zero hτ hderiv, sub_zero]
  have htr : Matrix.trace (shiftGenMatrix P a) = (shiftTrace P a : ℂ) := by
    rw [shiftTrace_def, shiftGenMatrix_def, Matrix.trace, Matrix.trace, sum_subtypePop,
      sum_subtypePop]
    simp
  have hc1 : (shiftGenMatrix P a).principalMinorSum 2 = (shiftSecondInvariant P a : ℂ) := by
    rw [shiftSecondInvariant_def, shiftGenMatrix_def, Matrix.principalMinorSum_map]
    rfl
  rw [htr, hc1]
  ring

/-- Explicit cubic expansion of the scaling characteristic polynomial `scaleCharpolyReal P a`. -/
theorem scaleCharpolyReal_eq (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    scaleCharpolyReal P a =
      X ^ 3 - C (scaleTrace P a) * X ^ 2 + C (scaleSecondInvariant P a) * X - C (scaleDet P a) := by
  rw [scaleCharpolyReal_def, charpoly_mat3, scaleTrace_def, scaleSecondInvariant_def, scaleDet_def]

/-! ### Eigenvalue multisets and stability metrics -/

/-- Multiset of all three shifting eigenvalues (with algebraic multiplicity) in `ℂ`. -/
def shiftEigenvalues (P : NeuralFieldParams) (a : SubtypePop → ℝ) : Multiset ℂ :=
  (shiftGenMatrix P a).charpoly.roots

/-- Unfolds `shiftEigenvalues`. -/
theorem shiftEigenvalues_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    shiftEigenvalues P a = (shiftGenMatrix P a).charpoly.roots := by rfl

/-- Multiset of all three scaling eigenvalues (with algebraic multiplicity) in `ℂ`. -/
def scaleEigenvalues (P : NeuralFieldParams) (a : SubtypePop → ℝ) : Multiset ℂ :=
  (scaleGenMatrix P a).charpoly.roots

/-- Unfolds `scaleEigenvalues`. -/
theorem scaleEigenvalues_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    scaleEigenvalues P a = (scaleGenMatrix P a).charpoly.roots := by rfl

/-- Multiset of all nonzero shifting eigenvalues `{\lambda_j^{\mathrm{shift}} \ne 0}`. -/
def nonZeroShiftEigenvalues (P : NeuralFieldParams) (a : SubtypePop → ℝ) : Multiset ℂ :=
  (shiftEigenvalues P a).filter (· ≠ 0)

/-- Unfolds `nonZeroShiftEigenvalues`. -/
theorem nonZeroShiftEigenvalues_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    nonZeroShiftEigenvalues P a = (shiftEigenvalues P a).filter (· ≠ 0) := by rfl

/-- Multiset of the two non-translational shifting eigenvalues given by the roots of the reduced
quadratic `X² - shiftTrace · X + shiftSecondInvariant`. -/
def nonTransShiftEigenvalues (P : NeuralFieldParams) (a : SubtypePop → ℝ) : Multiset ℂ :=
  ((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)).roots

/-- Unfolds `nonTransShiftEigenvalues`. -/
theorem nonTransShiftEigenvalues_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    nonTransShiftEigenvalues P a = ((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)).roots := by rfl

/-- `shiftEigenvalues P a` always has cardinality `3` (counting algebraic multiplicity). -/
theorem card_shiftEigenvalues (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    (shiftEigenvalues P a).card = 3 := by
  rw [shiftEigenvalues_def, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
    card_subtypePop]

/-- `scaleEigenvalues P a` always has cardinality `3` (counting algebraic multiplicity). -/
theorem card_scaleEigenvalues (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    (scaleEigenvalues P a).card = 3 := by
  rw [scaleEigenvalues_def, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
    card_subtypePop]

private lemma monic_quad {R : Type*} [Ring R] (b c : R) :
    (X ^ 2 + C b * X + C c : R[X]).Monic := by
  have hdeg : (C b * X + C c : R[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le b) (WithBot.coe_lt_coe.mpr (by decide))
    · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
  simpa only [add_assoc] using Polynomial.monic_X_pow_add hdeg

private lemma natDegree_quad {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 + C b * X + C c : R[X]).natDegree = 2 := by
  have hdeg : (C b * X + C c : R[X]).natDegree < (X ^ 2 : R[X]).natDegree := by
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt ?_ ((natDegree_C c).le.trans_lt (by decide)))
    simpa only [pow_one] using (natDegree_C_mul_X_pow_le b 1).trans_lt (by decide)
  simpa only [add_assoc, natDegree_X_pow] using natDegree_add_eq_left_of_natDegree_lt hdeg

/-- `nonTransShiftEigenvalues P a` always has cardinality `2` (counting algebraic multiplicity). -/
theorem card_nonTransShiftEigenvalues (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    (nonTransShiftEigenvalues P a).card = 2 := by
  rw [nonTransShiftEigenvalues_def, IsAlgClosed.card_roots_eq_natDegree, shiftReducedQuadReal_def]
  have hmap : ((X ^ 2 - C (shiftTrace P a) * X + C (shiftSecondInvariant P a)).map
      (algebraMap ℝ ℂ)) =
      X ^ 2 + C (-(shiftTrace P a : ℂ)) * X + C (shiftSecondInvariant P a : ℂ) := by
    simp [sub_eq_add_neg]
  rw [hmap, natDegree_quad]

/-- Decomposition of `shiftEigenvalues P a` as `{0} + nonTransShiftEigenvalues P a` whenever
`∀ n, U_n'(a_n) < 0` and `∀ m, P.tau m ≠ 0`. -/
theorem shiftEigenvalues_eq_zero_cons {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) :
    shiftEigenvalues P a = 0 ::ₘ nonTransShiftEigenvalues P a := by
  rw [shiftEigenvalues_def, nonTransShiftEigenvalues_def, shiftGenMatrix_def,
    Matrix.charpoly_map, ← shiftCharpolyReal_def, shiftCharpolyReal_eq_X_mul_reduced hτ hderiv,
    Polynomial.map_mul, Polynomial.map_X]
  have hne : (X : ℂ[X]) * (shiftReducedQuadReal P a).map (algebraMap ℝ ℂ) ≠ 0 := by
    refine mul_ne_zero X_ne_zero ?_
    have hq : ((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)) =
        X ^ 2 + C (-(shiftTrace P a : ℂ)) * X + C (shiftSecondInvariant P a : ℂ) := by
      simp [shiftReducedQuadReal_def, sub_eq_add_neg]
    rw [hq]
    exact (monic_quad _ _).ne_zero
  rw [Polynomial.roots_mul hne, Polynomial.roots_X, Multiset.singleton_add]

/-- When `shiftSecondInvariant P a ≠ 0`, `0` is not a root of the reduced shifting quadratic, so
`nonZeroShiftEigenvalues P a = nonTransShiftEigenvalues P a`. -/
theorem nonZeroShiftEigenvalues_eq_nonTransShiftEigenvalues {P : NeuralFieldParams}
    (hτ : ∀ m, P.tau m ≠ 0) {a : SubtypePop → ℝ}
    (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0)
    (hc1 : shiftSecondInvariant P a ≠ 0) :
    nonZeroShiftEigenvalues P a = nonTransShiftEigenvalues P a := by
  classical
  rw [nonZeroShiftEigenvalues_def, shiftEigenvalues_eq_zero_cons hτ hderiv,
    Multiset.filter_cons_of_neg (p := (· ≠ 0)) (nonTransShiftEigenvalues P a) (not_not.mpr rfl)]
  refine Multiset.filter_eq_self.mpr fun z hz h0 ↦ ?_
  subst h0
  have hq : ((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)) =
      X ^ 2 + C (-(shiftTrace P a : ℂ)) * X + C (shiftSecondInvariant P a : ℂ) := by
    simp [shiftReducedQuadReal_def, sub_eq_add_neg]
  rw [nonTransShiftEigenvalues_def, hq, Polynomial.mem_roots (monic_quad _ _).ne_zero,
    Polynomial.IsRoot] at hz
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, Complex.ofReal_eq_zero] at hz
  exact hc1 hz

/-- Maximum real part `\Lambda_{\mathrm{shift}} = \max_{\lambda \ne 0} \mathrm{Re}(\lambda)` of the
nonzero shifting eigenvalues (defaulting to `0` when all shifting eigenvalues are zero). -/
def lambdaShift (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  let s : Finset ℝ := (nonZeroShiftEigenvalues P a).toFinset.image Complex.re
  if h : s.Nonempty then s.max' h else 0

/-- Unfolds `lambdaShift`. -/
theorem lambdaShift_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    lambdaShift P a =
      let s : Finset ℝ := (nonZeroShiftEigenvalues P a).toFinset.image Complex.re
      if h : s.Nonempty then s.max' h else 0 := by rfl

/-- Maximum real part of the two non-translational shifting eigenvalues (roots of the reduced
quadratic `X² - shiftTrace · X + shiftSecondInvariant`). -/
def lambdaShiftReduced (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  ((nonTransShiftEigenvalues P a).toFinset.image Complex.re).max' (by
    rw [Finset.image_nonempty, Multiset.toFinset_nonempty, ← Multiset.card_pos,
      card_nonTransShiftEigenvalues]
    decide)

/-- Unfolds `lambdaShiftReduced`. -/
theorem lambdaShiftReduced_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    lambdaShiftReduced P a =
      ((nonTransShiftEigenvalues P a).toFinset.image Complex.re).max' (by
        rw [Finset.image_nonempty, Multiset.toFinset_nonempty, ← Multiset.card_pos,
          card_nonTransShiftEigenvalues]
        decide) := by rfl

/-- Maximum real part `\Lambda_{\mathrm{scale}} = \max_j \mathrm{Re}(\lambda_j^{\mathrm{scale}})`
of the three scaling eigenvalues. -/
def lambdaScale (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  ((scaleEigenvalues P a).toFinset.image Complex.re).max' (by
    rw [Finset.image_nonempty, Multiset.toFinset_nonempty, ← Multiset.card_pos,
      card_scaleEigenvalues]
    decide)

/-- Unfolds `lambdaScale`. -/
theorem lambdaScale_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    lambdaScale P a =
      ((scaleEigenvalues P a).toFinset.image Complex.re).max' (by
        rw [Finset.image_nonempty, Multiset.toFinset_nonempty, ← Multiset.card_pos,
          card_scaleEigenvalues]
        decide) := by rfl

/-- Overall stability metric `\Lambda = \max\{\Lambda_{\mathrm{shift}}, \Lambda_{\mathrm{scale}}\}`.
-/
def stabilityMetric (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  max (lambdaShift P a) (lambdaScale P a)

/-- Unfolds `stabilityMetric`. -/
theorem stabilityMetric_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    stabilityMetric P a = max (lambdaShift P a) (lambdaScale P a) := by rfl

/-- When `shiftSecondInvariant P a ≠ 0`, `lambdaShift P a` coincides with `lambdaShiftReduced P a`.
-/
theorem lambdaShift_eq_lambdaShiftReduced {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0)
    (hc1 : shiftSecondInvariant P a ≠ 0) :
    lambdaShift P a = lambdaShiftReduced P a := by
  classical
  have hne : (nonTransShiftEigenvalues P a).toFinset.image Complex.re |>.Nonempty := by
    rw [Finset.image_nonempty, Multiset.toFinset_nonempty, ← Multiset.card_pos,
      card_nonTransShiftEigenvalues]
    decide
  rw [lambdaShift_def, lambdaShiftReduced_def]
  simp only [nonZeroShiftEigenvalues_eq_nonTransShiftEigenvalues hτ hderiv hc1, hne, ↓reduceDIte]

/-- Characterization of `lambdaShiftReduced P a < 0` in terms of all roots of the reduced shifting
quadratic having negative real part. -/
theorem lambdaShiftReduced_lt_zero_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    lambdaShiftReduced P a < 0 ↔ ∀ z ∈ nonTransShiftEigenvalues P a, z.re < 0 := by
  rw [lambdaShiftReduced_def, Finset.max'_lt_iff]
  simp only [Finset.mem_image, Multiset.mem_toFinset, forall_exists_index, and_imp]
  exact ⟨fun h z hz ↦ h z.re z hz rfl, fun h r z hz hre ↦ hre ▸ h z hz⟩

/-- Characterization of `lambdaScale P a < 0` in terms of all scaling eigenvalues having negative
real part. -/
theorem lambdaScale_lt_zero_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    lambdaScale P a < 0 ↔ ∀ z ∈ scaleEigenvalues P a, z.re < 0 := by
  rw [lambdaScale_def, Finset.max'_lt_iff]
  simp only [Finset.mem_image, Multiset.mem_toFinset, forall_exists_index, and_imp]
  exact ⟨fun h z hz ↦ h z.re z hz rfl, fun h r z hz hre ↦ hre ▸ h z hz⟩

/-- Characterization of `lambdaShift P a < 0` when `shiftSecondInvariant P a ≠ 0`, `∀ m, τ_m ≠ 0`,
and `∀ n, U_n'(a_n) < 0`. -/
theorem lambdaShift_lt_zero_iff {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0)
    (hc1 : shiftSecondInvariant P a ≠ 0) :
    lambdaShift P a < 0 ↔ ∀ z ∈ nonTransShiftEigenvalues P a, z.re < 0 := by
  rw [lambdaShift_eq_lambdaShiftReduced hτ hderiv hc1, lambdaShiftReduced_lt_zero_iff]

/-- Linear stability predicate `\Lambda < 0`. -/
def IsLinearlyStable (P : NeuralFieldParams) (a : SubtypePop → ℝ) : Prop :=
  stabilityMetric P a < 0

/-- Unfolds `IsLinearlyStable`. -/
theorem isLinearlyStable_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    IsLinearlyStable P a ↔ stabilityMetric P a < 0 := by rfl

/-- `IsLinearlyStable P a` holds if and only if `\Lambda_{\mathrm{shift}} < 0` and
`\Lambda_{\mathrm{scale}} < 0`. -/
theorem isLinearlyStable_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    IsLinearlyStable P a ↔ lambdaShift P a < 0 ∧ lambdaScale P a < 0 := by
  rw [isLinearlyStable_def, stabilityMetric_def, max_lt_iff]

/-- Shift-dominant instability predicate: `\Lambda > 0` with `\Lambda_{\mathrm{shift}} >
\Lambda_{\mathrm{scale}}` (leading to drift/traveling-wave instability). -/
def IsShiftDominantInstability (P : NeuralFieldParams) (a : SubtypePop → ℝ) : Prop :=
  0 < stabilityMetric P a ∧ lambdaScale P a < lambdaShift P a

/-- Unfolds `IsShiftDominantInstability`. -/
theorem isShiftDominantInstability_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    IsShiftDominantInstability P a ↔
      0 < stabilityMetric P a ∧ lambdaScale P a < lambdaShift P a := by rfl

/-- Scale-dominant instability predicate: `\Lambda > 0` with `\Lambda_{\mathrm{scale}} >
\Lambda_{\mathrm{shift}}` (leading to oscillatory/width instability and bump annihilation). -/
def IsScaleDominantInstability (P : NeuralFieldParams) (a : SubtypePop → ℝ) : Prop :=
  0 < stabilityMetric P a ∧ lambdaShift P a < lambdaScale P a

/-- Unfolds `IsScaleDominantInstability`. -/
theorem isScaleDominantInstability_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    IsScaleDominantInstability P a ↔
      0 < stabilityMetric P a ∧ lambdaShift P a < lambdaScale P a := by rfl

/-- If `\Lambda_{\mathrm{scale}} < 0 < \Lambda_{\mathrm{shift}}`, the instability is
shift-dominant. -/
theorem isShiftDominantInstability_of_pos_neg {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hsh : 0 < lambdaShift P a) (hsc : lambdaScale P a < 0) :
    IsShiftDominantInstability P a :=
  ⟨lt_max_of_lt_left hsh, hsc.trans hsh⟩

/-- If `\Lambda_{\mathrm{shift}} < 0 < \Lambda_{\mathrm{scale}}`, the instability is
scale-dominant. -/
theorem isScaleDominantInstability_of_pos_neg {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hsc : 0 < lambdaScale P a) (hsh : lambdaShift P a < 0) :
    IsScaleDominantInstability P a :=
  ⟨lt_max_of_lt_right hsc, hsh.trans hsc⟩

/-- Scaling Hopf bifurcation boundary condition: `scaleTrace < 0`, `scaleDet < 0`, and the
Routh–Hurwitz discriminant `scaleTrace · scaleSecondInvariant - scaleDet = 0`. -/
def scaleHopfBoundary (P : NeuralFieldParams) (a : SubtypePop → ℝ) : Prop :=
  scaleTrace P a < 0 ∧ scaleDet P a < 0 ∧
    scaleTrace P a * scaleSecondInvariant P a = scaleDet P a

/-- Unfolds `scaleHopfBoundary`. -/
theorem scaleHopfBoundary_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    scaleHopfBoundary P a ↔
      scaleTrace P a < 0 ∧ scaleDet P a < 0 ∧
        scaleTrace P a * scaleSecondInvariant P a = scaleDet P a := by rfl

/-! ### Exact quadratic and cubic Routh–Hurwitz criteria via canonical carriers -/

private lemma shiftReducedQuadReal_map_eq (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    (shiftReducedQuadReal P a).map (algebraMap ℝ ℂ) =
      X ^ 2 + C ((-(shiftTrace P a) : ℝ) : ℂ) * X + C (shiftSecondInvariant P a : ℂ) := by
  simp [shiftReducedQuadReal_def, sub_eq_add_neg]

/-- Exact Routh–Hurwitz characterization of `\Lambda_{\mathrm{shift}}^{\mathrm{red}} < 0`:
all non-translational shifting eigenvalues have negative real part if and only if
`shiftTrace P a < 0` and `0 < shiftSecondInvariant P a`. -/
theorem lambdaShiftReduced_lt_zero_iff_routh_hurwitz (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    lambdaShiftReduced P a < 0 ↔ shiftTrace P a < 0 ∧ 0 < shiftSecondInvariant P a := by
  rw [lambdaShiftReduced_lt_zero_iff, nonTransShiftEigenvalues_def, shiftReducedQuadReal_map_eq]
  have hne : (X ^ 2 + C ((-(shiftTrace P a) : ℝ) : ℂ) * X +
      C (shiftSecondInvariant P a : ℂ) : ℂ[X]) ≠ 0 :=
    (monic_quad _ _).ne_zero
  have hroot : (∀ z ∈ (X ^ 2 + C ((-(shiftTrace P a) : ℝ) : ℂ) * X +
        C (shiftSecondInvariant P a : ℂ) : ℂ[X]).roots, z.re < 0) ↔
      ∀ μ : ℂ, μ ^ 2 + ((-(shiftTrace P a) : ℝ) : ℂ) * μ +
        (shiftSecondInvariant P a : ℂ) = 0 → μ.re < 0 := by
    refine forall_congr' fun μ ↦ ?_
    simp only [Polynomial.mem_roots hne, Polynomial.IsRoot.def, eval_add, eval_pow, eval_X,
      eval_mul, eval_C]
  rw [hroot, ODE.forall_re_neg_of_quadratic_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Complex Hurwitz stability characterization of `\Lambda_{\mathrm{shift}}^{\mathrm{red}} < 0`.
-/
theorem shiftReducedQuadReal_isComplexHurwitzStable_iff (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) :
    ((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)).IsComplexHurwitzStable ↔
      lambdaShiftReduced P a < 0 := by
  have hne : (shiftReducedQuadReal P a).map (algebraMap ℝ ℂ) ≠ 0 := by
    rw [shiftReducedQuadReal_map_eq]
    exact (monic_quad _ _).ne_zero
  rw [Polynomial.isComplexHurwitzStable_iff_roots_re_neg hne, ← nonTransShiftEigenvalues_def,
    ← lambdaShiftReduced_lt_zero_iff]

/-- Equivalence between `Matrix.IsHurwitzStable` of the real generalized scaling matrix
`scaleGenMatrixReal P a` and `\Lambda_{\mathrm{scale}} < 0`. -/
theorem scaleGenMatrixReal_isHurwitzStable_iff_lambdaScale_lt_zero (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) :
    (scaleGenMatrixReal P a).IsHurwitzStable ↔ lambdaScale P a < 0 := by
  have hne : (scaleGenMatrix P a).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [Matrix.isHurwitzStable_iff, lambdaScale_lt_zero_iff, scaleEigenvalues_def]
  refine forall_congr' fun z ↦ ?_
  have haeval : aeval z (scaleGenMatrixReal P a).charpoly =
      (scaleGenMatrix P a).charpoly.eval z := by
    rw [scaleGenMatrix_def, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Polynomial.mem_roots hne, Polynomial.IsRoot.def]

/-- Complex Hurwitz stability characterization of `\Lambda_{\mathrm{scale}} < 0`. -/
theorem scaleCharpolyReal_isComplexHurwitzStable_iff (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) :
    ((scaleCharpolyReal P a).map (algebraMap ℝ ℂ)).IsComplexHurwitzStable ↔
      lambdaScale P a < 0 := by
  have hmap : (scaleCharpolyReal P a).map (algebraMap ℝ ℂ) =
      (scaleGenMatrix P a).charpoly := by
    rw [scaleCharpolyReal_def, scaleGenMatrix_def, Matrix.charpoly_map]
  rw [hmap, Polynomial.isComplexHurwitzStable_iff_roots_re_neg
    (Matrix.charpoly_monic _).ne_zero, ← scaleEigenvalues_def, ← lambdaScale_lt_zero_iff]

/-- Exact Routh–Hurwitz characterization of `\Lambda_{\mathrm{scale}} < 0`: all three scaling
eigenvalues have negative real part if and only if
`scaleTrace P a < 0`, `scaleDet P a < 0`, and
`scaleTrace P a * scaleSecondInvariant P a < scaleDet P a`. -/
theorem lambdaScale_lt_zero_iff_routh_hurwitz (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    lambdaScale P a < 0 ↔
      scaleTrace P a < 0 ∧ scaleDet P a < 0 ∧
        scaleTrace P a * scaleSecondInvariant P a < scaleDet P a := by
  rw [← scaleGenMatrixReal_isHurwitzStable_iff_lambdaScale_lt_zero,
    ← Matrix.isHurwitzStable_reindex_iff popFinEquiv,
    Matrix.isHurwitzStable_fin_three_iff_minimal,
    trace_reindex_popFinEquiv, Matrix.det_reindex_self popFinEquiv,
    Matrix.principalMinorSum_reindex popFinEquiv,
    scaleTrace_def, scaleDet_def, scaleSecondInvariant_def]

/-- At the scaling Hopf boundary (`scaleHopfBoundary P a`), `scaleSecondInvariant P a > 0` and
the scaling eigenvalue spectrum admits a purely imaginary eigenvalue `z` with `z.re = 0` and
`0 < z.im`. -/
theorem scaleHopfBoundary.exists_purelyImaginary_eigenvalue {P : NeuralFieldParams}
    {a : SubtypePop → ℝ} (h : scaleHopfBoundary P a) :
    ∃ z : ℂ, z.re = 0 ∧ 0 < z.im ∧ z ∈ scaleEigenvalues P a := by
  rcases h with ⟨htr, hdet, hhopf⟩
  have hc1 : 0 < scaleSecondInvariant P a := by nlinarith
  obtain ⟨z, hzre, hzim, hroot⟩ :=
    Polynomial.exists_purelyImaginary_root_of_cubic_hopf
      (a₁ := -scaleTrace P a) (a₂ := scaleSecondInvariant P a) (a₃ := -scaleDet P a)
      hc1 (by linarith)
  refine ⟨z, hzre, hzim, ?_⟩
  rw [scaleEigenvalues_def, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def, scaleGenMatrix_def, Matrix.charpoly_map, ← scaleCharpolyReal_def,
    scaleCharpolyReal_eq]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  calc z ^ 3 - (algebraMap ℝ ℂ) (scaleTrace P a) * z ^ 2 +
        (algebraMap ℝ ℂ) (scaleSecondInvariant P a) * z - (algebraMap ℝ ℂ) (scaleDet P a)
      = z ^ 3 + ((-scaleTrace P a : ℝ) : ℂ) * z ^ 2 + (scaleSecondInvariant P a : ℂ) * z +
          ((-scaleDet P a : ℝ) : ℂ) := by
          change z ^ 3 - (scaleTrace P a : ℂ) * z ^ 2 +
              (scaleSecondInvariant P a : ℂ) * z - (scaleDet P a : ℂ) = _
          push_cast; ring
    _ = 0 := hroot

/-- No scaling matrix on the Hopf boundary (`scaleHopfBoundary P a`) is Hurwitz stable. -/
theorem scaleHopfBoundary.not_isHurwitzStable {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : scaleHopfBoundary P a) : ¬ (scaleGenMatrixReal P a).IsHurwitzStable := by
  obtain ⟨z, hzre, _, hz⟩ := h.exists_purelyImaginary_eigenvalue
  rw [scaleGenMatrixReal_isHurwitzStable_iff_lambdaScale_lt_zero, lambdaScale_lt_zero_iff]
  intro hall
  have hlt := hall z hz
  linarith

/-- Full real-invariant Routh–Hurwitz characterization of `lambdaShiftReduced < 0 ∧ lambdaScale < 0`
(all non-translational shifting eigenvalues, counted with algebraic multiplicity, and all scaling
eigenvalues lie in the open left half-plane). -/
theorem lambdaShiftReduced_and_lambdaScale_lt_zero_iff_routh_hurwitz (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) :
    lambdaShiftReduced P a < 0 ∧ lambdaScale P a < 0 ↔
      shiftTrace P a < 0 ∧ 0 < shiftSecondInvariant P a ∧
        scaleTrace P a < 0 ∧ scaleDet P a < 0 ∧
          scaleTrace P a * scaleSecondInvariant P a < scaleDet P a := by
  rw [lambdaShiftReduced_lt_zero_iff_routh_hurwitz, lambdaScale_lt_zero_iff_routh_hurwitz]
  tauto

/-- Full real-invariant Routh–Hurwitz characterization of linear stability (`IsLinearlyStable`) for
any transverse stationary bump (`∀ n, U_n'(a_n) < 0`) with nonzero membrane time constants and a
simple translational zero eigenvalue (`shiftSecondInvariant P a ≠ 0`). -/
theorem isLinearlyStable_iff_routh_hurwitz {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0)
    (hc1 : shiftSecondInvariant P a ≠ 0) :
    IsLinearlyStable P a ↔
      shiftTrace P a < 0 ∧ 0 < shiftSecondInvariant P a ∧
        scaleTrace P a < 0 ∧ scaleDet P a < 0 ∧
          scaleTrace P a * scaleSecondInvariant P a < scaleDet P a := by
  rw [isLinearlyStable_iff, lambdaShift_eq_lambdaShiftReduced hτ hderiv hc1,
    lambdaShiftReduced_and_lambdaScale_lt_zero_iff_routh_hurwitz]

end Papers.arxiv_2609_13074

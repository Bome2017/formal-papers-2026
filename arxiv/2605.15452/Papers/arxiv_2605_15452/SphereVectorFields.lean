module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "Explicitly combing hedgehogs
   over fields of Stufe 4", arXiv:2605.15452 (2026-05-14), https://arxiv.org/abs/2605.15452.
   Original paper copyright (c) 2026 Peter Müller, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2605_15452.SphereCoordRing

import PaperLib.AlgebraicTopology.Sphere.HairyBall
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo

/-!
# Algebraic Sphere Vector Fields, Nullstellensatz Equivalence, and Real / `2`-Adic Obstructions

This module develops the geometric correspondence between unimodular $\mathrm{SL}_3(K[x, y, z])$
completions of $(x, y, z)$ and nowhere-vanishing algebraic tangent vector fields on $S(L)$, together
with the real hairy-ball obstruction and the $2$-adic rational vector field $(y + z, -x, -x)$.

## Main declarations

- `evalSphereVec`, `evalSphereVec_def`, `evalSphereVec_apply`, `evalSphereVec_sphereCoordRow`,
  `evalSphereVec_dotProduct_spherePoint`, `IsAlgSphereTangentField`, `isAlgSphereTangentField_def`,
  `isAlgSphereTangentField_iff`, `IsNowhereVanishingAlgVecField`,
  `isNowhereVanishingAlgVecField_def`, `isNowhereVanishingAlgVecField_iff`,
  `IsNowhereVanishingAlgVecField.isAlgSphereTangentField`: algebraic vector field evaluation,
  tangency, and nowhere-vanishing predicates on `AlgebraicSphere A`.
- `linearIndependent_spherePoint_and_row_one`,
  `linearIndependent_spherePoint_and_row_one_of_det_eq_algebraMap`,
  `linearIndependent_spherePoint_and_row_one_of_sl`, `projectedTangentVecField`,
  `projectedTangentVecField_def`, `projectedTangentVecField_apply`,
  `dotProduct_projectedTangentVecField_sphereCoordRow`,
  `isAlgSphereTangentField_projectedTangentVecField`,
  `isNowhereVanishingAlgVecField_projectedTangentVecField`,
  `isNowhereVanishingAlgVecField_projectedTangentVecField_algClosure`: tangent projection of row
  $1$ of an $\mathrm{SL}_3(K[x, y, z])$-completion of $(x, y, z)$.
- `linearIndependent_spherePoint_of_isNowhereVanishingAlgVecField`, `sphereRowMinor0`,
  `sphereRowMinor0_def`, `aeval_sphereRowMinor0`, `sphereRowMinor1`, `sphereRowMinor1_def`,
  `aeval_sphereRowMinor1`, `sphereRowMinor2`, `sphereRowMinor2_def`, `aeval_sphereRowMinor2`,
  `zeroLocus_sphereRowMinors_eq_empty`,
  `exists_polynomial_cofactors_of_isNowhereVanishingAlgVecField`,
  `exists_sl3_of_isNowhereVanishingAlgVecField`,
  `exists_sl3_sphereCoordRow_iff_exists_isNowhereVanishingAlgVecField`,
  `exists_sl3_sphereCoordRow_iff_exists_isNowhereVanishingAlgVecField_algClosure`: Hilbert's
  Nullstellensatz construction of $\mathrm{SL}_3(K[x, y, z])$ completions from nowhere-vanishing
  vector fields on $S(\bar{K})$ and the full equivalence.
- `not_exists_isNowhereVanishingAlgVecField_real`, `not_exists_sl3_sphereCoordRow_real`,
  `rationalSphereVecField`, `rationalSphereVecField_def`, `rationalSphereVecField_zero`,
  `rationalSphereVecField_one`, `rationalSphereVecField_two`,
  `dotProduct_sphereCoordRow_rationalSphereVecField`,
  `isAlgSphereTangentField_rationalSphereVecField`,
  `isSquare_two_of_evalSphereVec_rationalSphereVecField_eq_zero`,
  `exists_evalSphereVec_rationalSphereVecField_eq_zero_of_isSquare_two`,
  `isNowhereVanishingAlgVecField_rationalSphereVecField_alg_iff`,
  `isNowhereVanishingAlgVecField_rationalSphereVecField_iff`, `not_isSquare_two_padic_two`,
  `isNowhereVanishingAlgVecField_rationalSphereVecField_padic_two`,
  `not_isNowhereVanishingAlgVecField_rationalSphereVecField_algClosure_padic_two`: real
  hairy-ball nonexistence and contrast between $S(\mathbb{Q}_2)$ and $S(\overline{\mathbb{Q}_2})$
  for $(y + z, -x, -x)$.

## Source correspondence

- `combing.tex` (`arXiv:2605.15452`):
  - Section 1.2 (lines 196–224): `evalSphereVec`, `IsAlgSphereTangentField`,
    `IsNowhereVanishingAlgVecField`, `linearIndependent_spherePoint_and_row_one`,
    `projectedTangentVecField`, `dotProduct_projectedTangentVecField_sphereCoordRow`,
    `isNowhereVanishingAlgVecField_projectedTangentVecField`,
    `isNowhereVanishingAlgVecField_projectedTangentVecField_algClosure`.
  - Section 1.3 (lines 225–237): `not_exists_isNowhereVanishingAlgVecField_real`,
    `not_exists_sl3_sphereCoordRow_real`, `rationalSphereVecField`,
    `dotProduct_sphereCoordRow_rationalSphereVecField`,
    `isAlgSphereTangentField_rationalSphereVecField`,
    `isSquare_two_of_evalSphereVec_rationalSphereVecField_eq_zero`,
    `isNowhereVanishingAlgVecField_rationalSphereVecField_iff`, `not_isSquare_two_padic_two`,
    `isNowhereVanishingAlgVecField_rationalSphereVecField_padic_two`,
    `not_isNowhereVanishingAlgVecField_rationalSphereVecField_algClosure_padic_two`.
  - Section 4 Appendix `\label{app}` (lines 549–590):
    `linearIndependent_spherePoint_of_isNowhereVanishingAlgVecField`, `sphereRowMinor0`,
    `sphereRowMinor1`, `sphereRowMinor2`, `zeroLocus_sphereRowMinors_eq_empty`,
    `exists_polynomial_cofactors_of_isNowhereVanishingAlgVecField`,
    `exists_sl3_of_isNowhereVanishingAlgVecField`,
    `exists_sl3_sphereCoordRow_iff_exists_isNowhereVanishingAlgVecField`,
    `exists_sl3_sphereCoordRow_iff_exists_isNowhereVanishingAlgVecField_algClosure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15452

/-! ### 1. Algebraic tangent vector fields on `S(A)` -/

section AlgSphereVecFields

/-- Evaluate a polynomial vector field $v \in R[x, y, z]^3$ at an algebraic sphere point
$p \in S(A)$ via `sphereEval p`. -/
noncomputable def evalSphereVec {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) (v : Fin 3 → SphereCoordRing R) : Fin 3 → A :=
  fun j ↦ sphereEval p (v j)

/-- Definitional unfolding of `evalSphereVec`. -/
theorem evalSphereVec_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) (v : Fin 3 → SphereCoordRing R) :
    evalSphereVec p v = fun j ↦ sphereEval p (v j) := by rfl

/-- Coordinatewise formula for `evalSphereVec p v j`. -/
@[simp, grind =]
theorem evalSphereVec_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) (v : Fin 3 → SphereCoordRing R) (j : Fin 3) :
    evalSphereVec p v j = sphereEval p (v j) := by rfl

/-- Evaluating the tautological coordinate row `sphereCoordRow R` at $p \in S(A)$ recovers
$p$. -/
@[simp]
theorem evalSphereVec_sphereCoordRow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) :
    evalSphereVec p (sphereCoordRow R) = p.1 := by
  ext j
  simp

/-- Dot product of `evalSphereVec p v` with $p$ equals `sphereEval p` applied to
$v \cdot (x, y, z)$. -/
theorem evalSphereVec_dotProduct_spherePoint {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) (v : Fin 3 → SphereCoordRing R) :
    evalSphereVec p v ⬝ᵥ p.1 = sphereEval p (v ⬝ᵥ sphereCoordRow R) := by
  simp [dotProduct, map_sum, map_mul]

/-- A vector $v \in R[x, y, z]^3$ defines an algebraic tangent vector field on $S(A)$ if
$v(p) \cdot p = 0$ for every $p \in S(A)$. -/
def IsAlgSphereTangentField (A : Type*) {R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (v : Fin 3 → SphereCoordRing R) : Prop :=
  ∀ p : AlgebraicSphere A, evalSphereVec p v ⬝ᵥ p.1 = 0

/-- Definitional unfolding of `IsAlgSphereTangentField`. -/
theorem isAlgSphereTangentField_def (A : Type*) {R : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (v : Fin 3 → SphereCoordRing R) :
    IsAlgSphereTangentField A v = (∀ p : AlgebraicSphere A, evalSphereVec p v ⬝ᵥ p.1 = 0) := by rfl

/-- Characterization of `IsAlgSphereTangentField A v`. -/
@[simp, grind =]
theorem isAlgSphereTangentField_iff (A : Type*) {R : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {v : Fin 3 → SphereCoordRing R} :
    IsAlgSphereTangentField A v ↔ ∀ p : AlgebraicSphere A, evalSphereVec p v ⬝ᵥ p.1 = 0 := by
  rfl

/-- A vector $v \in R[x, y, z]^3$ defines a nowhere-vanishing algebraic tangent vector field on
$S(A)$ if $v(p) \cdot p = 0$ and $v(p) \ne 0$ for every $p \in S(A)$. -/
def IsNowhereVanishingAlgVecField (A : Type*) {R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (v : Fin 3 → SphereCoordRing R) : Prop :=
  ∀ p : AlgebraicSphere A, evalSphereVec p v ⬝ᵥ p.1 = 0 ∧ evalSphereVec p v ≠ 0

/-- Definitional unfolding of `IsNowhereVanishingAlgVecField`. -/
theorem isNowhereVanishingAlgVecField_def (A : Type*) {R : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (v : Fin 3 → SphereCoordRing R) :
    IsNowhereVanishingAlgVecField A v =
      (∀ p : AlgebraicSphere A, evalSphereVec p v ⬝ᵥ p.1 = 0 ∧ evalSphereVec p v ≠ 0) := by rfl

/-- Characterization of `IsNowhereVanishingAlgVecField A v`. -/
@[simp, grind =]
theorem isNowhereVanishingAlgVecField_iff (A : Type*) {R : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {v : Fin 3 → SphereCoordRing R} :
    IsNowhereVanishingAlgVecField A v ↔
      ∀ p : AlgebraicSphere A, evalSphereVec p v ⬝ᵥ p.1 = 0 ∧ evalSphereVec p v ≠ 0 := by
  rfl

/-- Every nowhere-vanishing algebraic vector field on $S(A)$ is an algebraic sphere tangent
field. -/
theorem IsNowhereVanishingAlgVecField.isAlgSphereTangentField {A R : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {v : Fin 3 → SphereCoordRing R}
    (hv : IsNowhereVanishingAlgVecField A v) : IsAlgSphereTangentField A v :=
  fun p ↦ (hv p).1

end AlgSphereVecFields

/-! ### 2. From `SL₃(K[x, y, z])` to nowhere-vanishing tangent vector fields on `S(K̄)` -/

section MatrixToVecField

/-- If a $3 \times 3$ matrix $M$ over $K[x, y, z]$ has first row $(x, y, z)$ and unit determinant,
then at every sphere point $p \in S(L)$, the vectors $p$ and $M_1(p)$ are linearly independent over
$L$. -/
theorem linearIndependent_spherePoint_and_row_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    {M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)}
    (hrow0 : M 0 = sphereCoordRow K) (hdet : IsUnit M.det) (p : AlgebraicSphere L) :
    LinearIndependent L ![p.1, evalSphereVec p (M 1)] := by
  let ML : Matrix (Fin 3) (Fin 3) L := M.map (sphereEval p)
  have hML_det : ML.det ≠ 0 := by
    have hunit : IsUnit ML.det := by
      rw [show ML.det = sphereEval p M.det from
        (RingHom.map_det (sphereEval p).toRingHom M).symm]
      exact hdet.map (sphereEval p).toMonoidHom
    exact hunit.ne_zero
  have hrows : LinearIndependent L (fun i : Fin 3 ↦ ML i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hML_det
  have hsub : LinearIndependent L (fun i : Fin 2 ↦ ML (Fin.castLE (by decide) i)) :=
    hrows.comp (Fin.castLE (by decide)) (Fin.castLE_injective (by decide))
  have hpair : (fun i : Fin 2 ↦ ML (Fin.castLE (by decide) i)) =
      ![p.1, evalSphereVec p (M 1)] := by
    ext i j
    fin_cases i
    · change sphereEval p (M 0 j) = p.1 j
      rw [hrow0, sphereEval_sphereCoordRow]
    · rfl
  rwa [← hpair]

/-- Specialization of `linearIndependent_spherePoint_and_row_one` when $\det(M)$ is a nonzero
scalar constant in $K$. -/
theorem linearIndependent_spherePoint_and_row_one_of_det_eq_algebraMap {K L : Type*} [Field K]
    [Field L] [Algebra K L] {M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)}
    (hrow0 : M 0 = sphereCoordRow K) {c : K} (hc : c ≠ 0)
    (hdet : M.det = algebraMap K (SphereCoordRing K) c) (p : AlgebraicSphere L) :
    LinearIndependent L ![p.1, evalSphereVec p (M 1)] :=
  linearIndependent_spherePoint_and_row_one hrow0
    (hdet ▸ (hc.isUnit.map (algebraMap K (SphereCoordRing K)))) p

/-- Specialization of `linearIndependent_spherePoint_and_row_one` to matrices in
$\mathrm{SL}_3(K[x, y, z])$. -/
theorem linearIndependent_spherePoint_and_row_one_of_sl {K L : Type*} [Field K] [Field L]
    [Algebra K L] (M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K))
    (hrow0 : (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K)
    (p : AlgebraicSphere L) :
    LinearIndependent L
      ![p.1, evalSphereVec p ((M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 1)] :=
  linearIndependent_spherePoint_and_row_one hrow0 (by rw [M.det_coe]; exact isUnit_one) p

/-- Tangent projection $v(x, y, z) = w(x, y, z) - ((x, y, z) \cdot w(x, y, z))(x, y, z)$ of a
vector $w \in R[x, y, z]^3$ onto the algebraic sphere tangent space. -/
noncomputable def projectedTangentVecField {R : Type*} [CommRing R]
    (w : Fin 3 → SphereCoordRing R) : Fin 3 → SphereCoordRing R :=
  fun j ↦ w j - (sphereCoordRow R ⬝ᵥ w) * sphereCoordRow R j

/-- Definitional unfolding of `projectedTangentVecField`. -/
theorem projectedTangentVecField_def {R : Type*} [CommRing R] (w : Fin 3 → SphereCoordRing R) :
    projectedTangentVecField w =
      fun j ↦ w j - (sphereCoordRow R ⬝ᵥ w) * sphereCoordRow R j := by rfl

/-- Coordinate formula for `projectedTangentVecField`. -/
@[simp, grind =]
theorem projectedTangentVecField_apply {R : Type*} [CommRing R]
    (w : Fin 3 → SphereCoordRing R) (j : Fin 3) :
    projectedTangentVecField w j = w j - (sphereCoordRow R ⬝ᵥ w) * sphereCoordRow R j := by rfl

/-- The projected vector field `projectedTangentVecField w` is orthogonal to
`sphereCoordRow R` inside `SphereCoordRing R`. -/
@[simp, grind =]
theorem dotProduct_projectedTangentVecField_sphereCoordRow {R : Type*} [CommRing R]
    (w : Fin 3 → SphereCoordRing R) :
    projectedTangentVecField w ⬝ᵥ sphereCoordRow R = 0 := by
  have hself := dotProduct_sphereCoordRow_self R
  calc
    projectedTangentVecField w ⬝ᵥ sphereCoordRow R
        = ∑ j : Fin 3, (w j - (sphereCoordRow R ⬝ᵥ w) * sphereCoordRow R j) *
            sphereCoordRow R j := by
          simp only [dotProduct, projectedTangentVecField_apply]
    _ = (∑ j : Fin 3, w j * sphereCoordRow R j) -
          (sphereCoordRow R ⬝ᵥ w) * ∑ j : Fin 3, sphereCoordRow R j * sphereCoordRow R j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    _ = w ⬝ᵥ sphereCoordRow R - (sphereCoordRow R ⬝ᵥ w) * (sphereCoordRow R ⬝ᵥ sphereCoordRow R) :=
        rfl
    _ = 0 := by rw [hself, mul_one, dotProduct_comm w, sub_self]

/-- For every commutative ring $R$ and $R$-algebra $A$, `projectedTangentVecField w` defines
an algebraic sphere tangent vector field on $S(A)$. -/
theorem isAlgSphereTangentField_projectedTangentVecField {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (w : Fin 3 → SphereCoordRing R) :
    IsAlgSphereTangentField A (projectedTangentVecField w) := by
  intro p
  rw [evalSphereVec_dotProduct_spherePoint, dotProduct_projectedTangentVecField_sphereCoordRow,
    map_zero]

/-- If row $0$ of $M \in \mathrm{SL}_3(K[x, y, z])$ is $(x, y, z)$, then the tangent projection
`projectedTangentVecField (M 1)` of row $1$ is a nowhere-vanishing algebraic tangent vector
field on $S(L)$ for every field extension $L / K$. -/
theorem isNowhereVanishingAlgVecField_projectedTangentVecField {K L : Type*} [Field K] [Field L]
    [Algebra K L] (M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K))
    (hrow0 : (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K) :
    IsNowhereVanishingAlgVecField L
      (projectedTangentVecField ((M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 1)) := by
  refine fun p ↦ ⟨isAlgSphereTangentField_projectedTangentVecField _ p, ?_⟩
  intro hzero
  have hli := linearIndependent_spherePoint_and_row_one_of_sl M hrow0 p
  let μ : L := sphereEval p
    (sphereCoordRow K ⬝ᵥ (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 1)
  have hcomb :
      ∑ i : Fin 2,
        (![-μ, (1 : L)] i) •
          ![p.1, evalSphereVec p ((M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 1)] i = 0 := by
    ext j
    have hj := congrFun hzero j
    rw [evalSphereVec_apply, projectedTangentVecField_apply, map_sub, map_mul,
      sphereEval_sphereCoordRow, Pi.zero_apply] at hj
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, evalSphereVec_apply, Pi.zero_apply]
    linear_combination hj
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![-μ, (1 : L)] hcomb 1
  exact one_ne_zero hcoeff

/-- Specialization of `isNowhereVanishingAlgVecField_projectedTangentVecField` to
$L = \overline{K} = \mathrm{AlgebraicClosure}\,K$. -/
theorem isNowhereVanishingAlgVecField_projectedTangentVecField_algClosure {K : Type*} [Field K]
    (M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K))
    (hrow0 : (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K) :
    IsNowhereVanishingAlgVecField (AlgebraicClosure K)
      (projectedTangentVecField ((M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 1)) :=
  isNowhereVanishingAlgVecField_projectedTangentVecField M hrow0

end MatrixToVecField

/-! ### 3. Appendix: From nowhere-vanishing vector fields on `S(K̄)` to `SL₃(K[x, y, z])` -/

section AppendixNullstellensatz

/-- If $v \in K[x, y, z]^3$ defines a nowhere-vanishing algebraic tangent vector field on $S(L)$,
then for every $p \in S(L)$ the vectors $p$ and $v(p)$ are linearly independent over $L$. -/
theorem linearIndependent_spherePoint_of_isNowhereVanishingAlgVecField {K L : Type*} [Field K]
    [Field L] [Algebra K L] {v : Fin 3 → SphereCoordRing K}
    (hv : IsNowhereVanishingAlgVecField L v) (p : AlgebraicSphere L) :
    LinearIndependent L ![p.1, evalSphereVec p v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc0 : c 0 = 0 := by
    have hdot : (∑ i : Fin 2, c i • ![p.1, evalSphereVec p v] i) ⬝ᵥ p.1 = 0 := by
      rw [hc, zero_dotProduct]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_dotProduct,
      smul_dotProduct, smul_eq_mul, mem_algebraicSphere_iff_dotProduct.mp p.2, (hv p).1,
      mul_one, mul_zero, add_zero] at hdot
    exact hdot
  have hc1 : c 1 = 0 := by
    have hvne : ∃ j : Fin 3, evalSphereVec p v j ≠ 0 := by
      by_contra! hzero
      exact (hv p).2 (funext hzero)
    obtain ⟨j, hj⟩ := hvne
    have hcj := congrFun hc j
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, hc0, zero_mul, zero_add, Pi.zero_apply] at hcj
    exact (mul_eq_zero.mp hcj).resolve_right hj
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- First $2 \times 2$ minor $X_1 V_2 - X_2 V_1$ of $\begin{pmatrix} X_0 & X_1 & X_2 \\
V_0 & V_1 & V_2 \end{pmatrix}$ in $R[X_0, X_1, X_2]$. -/
noncomputable def sphereRowMinor0 {R : Type*} [CommRing R]
    (V : Fin 3 → MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 1 * V 2 - MvPolynomial.X 2 * V 1

/-- Definitional unfolding of `sphereRowMinor0`. -/
theorem sphereRowMinor0_def {R : Type*} [CommRing R] (V : Fin 3 → MvPolynomial (Fin 3) R) :
    sphereRowMinor0 V = MvPolynomial.X 1 * V 2 - MvPolynomial.X 2 * V 1 := by rfl

/-- Evaluation formula for `sphereRowMinor0`. -/
@[simp, grind =]
theorem aeval_sphereRowMinor0 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (V : Fin 3 → MvPolynomial (Fin 3) R) (q : Fin 3 → A) :
    MvPolynomial.aeval q (sphereRowMinor0 V) =
      q 1 * MvPolynomial.aeval q (V 2) - q 2 * MvPolynomial.aeval q (V 1) := by
  rw [sphereRowMinor0_def, map_sub, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- Second $2 \times 2$ minor $X_0 V_2 - X_2 V_0$ of $\begin{pmatrix} X_0 & X_1 & X_2 \\
V_0 & V_1 & V_2 \end{pmatrix}$ in $R[X_0, X_1, X_2]$. -/
noncomputable def sphereRowMinor1 {R : Type*} [CommRing R]
    (V : Fin 3 → MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0 * V 2 - MvPolynomial.X 2 * V 0

/-- Definitional unfolding of `sphereRowMinor1`. -/
theorem sphereRowMinor1_def {R : Type*} [CommRing R] (V : Fin 3 → MvPolynomial (Fin 3) R) :
    sphereRowMinor1 V = MvPolynomial.X 0 * V 2 - MvPolynomial.X 2 * V 0 := by rfl

/-- Evaluation formula for `sphereRowMinor1`. -/
@[simp, grind =]
theorem aeval_sphereRowMinor1 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (V : Fin 3 → MvPolynomial (Fin 3) R) (q : Fin 3 → A) :
    MvPolynomial.aeval q (sphereRowMinor1 V) =
      q 0 * MvPolynomial.aeval q (V 2) - q 2 * MvPolynomial.aeval q (V 0) := by
  rw [sphereRowMinor1_def, map_sub, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- Third $2 \times 2$ minor $X_0 V_1 - X_1 V_0$ of $\begin{pmatrix} X_0 & X_1 & X_2 \\
V_0 & V_1 & V_2 \end{pmatrix}$ in $R[X_0, X_1, X_2]$. -/
noncomputable def sphereRowMinor2 {R : Type*} [CommRing R]
    (V : Fin 3 → MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0 * V 1 - MvPolynomial.X 1 * V 0

/-- Definitional unfolding of `sphereRowMinor2`. -/
theorem sphereRowMinor2_def {R : Type*} [CommRing R] (V : Fin 3 → MvPolynomial (Fin 3) R) :
    sphereRowMinor2 V = MvPolynomial.X 0 * V 1 - MvPolynomial.X 1 * V 0 := by rfl

/-- Evaluation formula for `sphereRowMinor2`. -/
@[simp, grind =]
theorem aeval_sphereRowMinor2 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (V : Fin 3 → MvPolynomial (Fin 3) R) (q : Fin 3 → A) :
    MvPolynomial.aeval q (sphereRowMinor2 V) =
      q 0 * MvPolynomial.aeval q (V 1) - q 1 * MvPolynomial.aeval q (V 0) := by
  rw [sphereRowMinor2_def, map_sub, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- If $V \in K[X_0, X_1, X_2]^3$ lifts a nowhere-vanishing algebraic vector field $v$ on $S(L)$,
then the three $2 \times 2$ minors of $\begin{pmatrix} X_0 & X_1 & X_2 \\ V_0 & V_1 & V_2
\end{pmatrix}$ and $X_0^2 + X_1^2 + X_2^2 - 1$ have empty common zero locus in $L^3$. -/
theorem zeroLocus_sphereRowMinors_eq_empty {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V : Fin 3 → MvPolynomial (Fin 3) K} {v : Fin 3 → SphereCoordRing K}
    (hV : ∀ j : Fin 3, sphereQuotMk K (V j) = v j)
    (hv : IsNowhereVanishingAlgVecField L v) :
    MvPolynomial.zeroLocus L
      (Ideal.span {sphereRowMinor0 V, sphereRowMinor1 V, sphereRowMinor2 V, spherePoly K}) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro q hq
  rw [MvPolynomial.mem_zeroLocus_iff] at hq
  have hmem (g : MvPolynomial (Fin 3) K)
      (hg : g ∈ ({sphereRowMinor0 V, sphereRowMinor1 V, sphereRowMinor2 V, spherePoly K} :
        Set (MvPolynomial (Fin 3) K))) :
      MvPolynomial.aeval q g = 0 := hq g (Ideal.subset_span hg)
  have hsp_poly : MvPolynomial.aeval q (spherePoly K) = 0 := hmem _ (by simp)
  rw [aeval_spherePoly, sub_eq_zero] at hsp_poly
  let p : AlgebraicSphere L := ⟨q, mem_algebraicSphere_iff.mpr hsp_poly⟩
  have hm0 : q 1 * evalSphereVec p v 2 - q 2 * evalSphereVec p v 1 = 0 := by
    have h0 := hmem (sphereRowMinor0 V) (by simp)
    simpa [p, ← hV, evalSphereVec_apply, sphereEval_sphereQuotMk] using h0
  have hm1 : q 0 * evalSphereVec p v 2 - q 2 * evalSphereVec p v 0 = 0 := by
    have h1 := hmem (sphereRowMinor1 V) (by simp)
    simpa [p, ← hV, evalSphereVec_apply, sphereEval_sphereQuotMk] using h1
  have hm2 : q 0 * evalSphereVec p v 1 - q 1 * evalSphereVec p v 0 = 0 := by
    have h2 := hmem (sphereRowMinor2 V) (by simp)
    simpa [p, ← hV, evalSphereVec_apply, sphereEval_sphereQuotMk] using h2
  have hdot : evalSphereVec p v 0 * q 0 + evalSphereVec p v 1 * q 1 +
      evalSphereVec p v 2 * q 2 = 0 := by
    simpa [p, dotProduct, Fin.sum_univ_three] using (hv p).1
  have hw0 : evalSphereVec p v 0 = 0 := by
    linear_combination -evalSphereVec p v 0 * hsp_poly + q 0 * hdot - q 1 * hm2 - q 2 * hm1
  have hw1 : evalSphereVec p v 1 = 0 := by
    linear_combination -evalSphereVec p v 1 * hsp_poly + q 1 * hdot + q 0 * hm2 - q 2 * hm0
  have hw2 : evalSphereVec p v 2 = 0 := by
    linear_combination -evalSphereVec p v 2 * hsp_poly + q 2 * hdot + q 0 * hm1 + q 1 * hm0
  have hv0 : evalSphereVec p v = 0 := by
    ext j
    fin_cases j
    · exact hw0
    · exact hw1
    · exact hw2
  exact (hv p).2 hv0

/-- By Hilbert's Nullstellensatz, a polynomial lift $V$ of a nowhere-vanishing vector field on
$S(L)$ (with $L / K$ algebraically closed) admits polynomial cofactors $m_4, m_5, m_6, m_7$ such
that $m_4 \Delta_0 - m_5 \Delta_1 + m_6 \Delta_2 = m_7 (X_0^2 + X_1^2 + X_2^2 - 1) + 1$. -/
theorem exists_polynomial_cofactors_of_isNowhereVanishingAlgVecField {K L : Type*} [Field K]
    [Field L] [Algebra K L] [IsAlgClosed L] {V : Fin 3 → MvPolynomial (Fin 3) K}
    {v : Fin 3 → SphereCoordRing K} (hV : ∀ j : Fin 3, sphereQuotMk K (V j) = v j)
    (hv : IsNowhereVanishingAlgVecField L v) :
    ∃ m₄ m₅ m₆ m₇ : MvPolynomial (Fin 3) K,
      m₄ * sphereRowMinor0 V - m₅ * sphereRowMinor1 V + m₆ * sphereRowMinor2 V =
        m₇ * spherePoly K + 1 := by
  let I : Ideal (MvPolynomial (Fin 3) K) :=
    Ideal.span {sphereRowMinor0 V, sphereRowMinor1 V, sphereRowMinor2 V, spherePoly K}
  have hrad : I.radical = ⊤ := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := L) I,
      zeroLocus_sphereRowMinors_eq_empty hV hv, MvPolynomial.vanishingIdeal_empty]
  have htop : I = ⊤ := Ideal.radical_eq_top.mp hrad
  have hmem : (1 : MvPolynomial (Fin 3) K) ∈ I := htop ▸ Submodule.mem_top
  obtain ⟨r₁, z₁, hz₁, h1⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨r₂, z₂, hz₂, hz1⟩ := Ideal.mem_span_insert.mp hz₁
  obtain ⟨r₃, z₃, hz₃, hz2⟩ := Ideal.mem_span_insert.mp hz₂
  obtain ⟨r₄, hz3⟩ := Ideal.mem_span_singleton'.mp hz₃
  refine ⟨r₁, -r₂, r₃, -r₄, ?_⟩
  rw [h1, hz1, hz2, ← hz3]
  ring

/-- Every nowhere-vanishing algebraic tangent vector field $v$ on $S(L)$ (with $L / K$
algebraically closed) appears as row $1$ of a matrix $M \in \mathrm{SL}_3(K[x, y, z])$ whose row
$0$ is $(x, y, z)$. -/
theorem exists_sl3_of_isNowhereVanishingAlgVecField {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed L] {v : Fin 3 → SphereCoordRing K}
    (hv : IsNowhereVanishingAlgVecField L v) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K ∧
        (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 1 = v := by
  choose V hV using fun j : Fin 3 ↦ sphereQuotMk_surjective K (v j)
  obtain ⟨m₄, m₅, m₆, m₇, hcof⟩ :=
    exists_polynomial_cofactors_of_isNowhereVanishingAlgVecField hV hv
  let M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K) :=
    Matrix.of ![sphereCoordRow K, v, ![sphereQuotMk K m₄, sphereQuotMk K m₅, sphereQuotMk K m₆]]
  have hdet : M.det = 1 := by
    have hquot := congrArg (sphereQuotMk K) hcof
    rw [map_add, map_sub, map_add, map_mul, map_mul, map_mul, map_mul, map_one,
      sphereQuotMk_spherePoly, mul_zero, zero_add] at hquot
    rw [sphereRowMinor0_def, sphereRowMinor1_def, sphereRowMinor2_def] at hquot
    simp only [map_sub, map_mul, sphereQuotMk_X, hV] at hquot
    rw [Matrix.det_fin_three]
    have hM0 (j : Fin 3) : M 0 j = sphereCoordRow K j := rfl
    have hM1 (j : Fin 3) : M 1 j = v j := rfl
    have hM20 : M 2 0 = sphereQuotMk K m₄ := rfl
    have hM21 : M 2 1 = sphereQuotMk K m₅ := rfl
    have hM22 : M 2 2 = sphereQuotMk K m₆ := rfl
    rw [hM0 0, hM0 1, hM0 2, hM1 0, hM1 1, hM1 2, hM20, hM21, hM22]
    linear_combination hquot
  exact ⟨⟨M, hdet⟩, rfl, rfl⟩

/-- Over any field $K$ and algebraically closed extension $L / K$, there exists a matrix in
$\mathrm{SL}_3(K[x, y, z])$ with first row $(x, y, z)$ if and only if $S(L)$ admits a
nowhere-vanishing algebraic tangent vector field defined over $K[x, y, z]$. -/
theorem exists_sl3_sphereCoordRow_iff_exists_isNowhereVanishingAlgVecField {K L : Type*} [Field K]
    [Field L] [Algebra K L] [IsAlgClosed L] :
    (∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K) ↔
      ∃ v : Fin 3 → SphereCoordRing K, IsNowhereVanishingAlgVecField L v := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨projectedTangentVecField ((M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 1),
      isNowhereVanishingAlgVecField_projectedTangentVecField M hM⟩
  · rintro ⟨v, hv⟩
    obtain ⟨M, hM0, _⟩ := exists_sl3_of_isNowhereVanishingAlgVecField hv
    exact ⟨M, hM0⟩

/-- Specialization of `exists_sl3_sphereCoordRow_iff_exists_isNowhereVanishingAlgVecField` to
$L = \mathrm{AlgebraicClosure}\,K$. -/
theorem exists_sl3_sphereCoordRow_iff_exists_isNowhereVanishingAlgVecField_algClosure {K : Type*}
    [Field K] :
    (∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing K),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing K)) 0 = sphereCoordRow K) ↔
      ∃ v : Fin 3 → SphereCoordRing K, IsNowhereVanishingAlgVecField (AlgebraicClosure K) v :=
  exists_sl3_sphereCoordRow_iff_exists_isNowhereVanishingAlgVecField

end AppendixNullstellensatz

/-! ### 4. Section 1.3: Real hairy-ball obstruction and `(y + z, -x, -x)` over `ℚ₂` -/

section RealAndPadicTwo

/-- By the Brouwer–Poincaré hairy ball theorem, there is no nowhere-vanishing algebraic tangent
vector field on $S(\mathbb{R})$ defined over $\mathbb{R}[x, y, z]$. -/
theorem not_exists_isNowhereVanishingAlgVecField_real :
    ¬ ∃ v : Fin 3 → SphereCoordRing ℝ, IsNowhereVanishingAlgVecField ℝ v := by
  rintro ⟨v, hv⟩
  choose P hP using fun j : Fin 3 ↦ sphereQuotMk_surjective ℝ (v j)
  let toAlgSphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : AlgebraicSphere ℝ :=
    ⟨fun j ↦ (x : EuclideanSpace ℝ (Fin 3)) j, by
      rw [mem_algebraicSphere_iff_sum_sq]
      have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := _root_.mem_sphere_zero_iff_norm.mp x.2
      have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
      rw [hx, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm⟩
  let V : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 fun j ↦
      MvPolynomial.eval (fun k ↦ (x : EuclideanSpace ℝ (Fin 3)) k) (P j)
  have hV_eq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (j : Fin 3) :
      V x j = evalSphereVec (toAlgSphere x) v j := by
    change MvPolynomial.eval (fun k ↦ (x : EuclideanSpace ℝ (Fin 3)) k) (P j) =
      sphereEval (toAlgSphere x) (v j)
    rw [← hP j, sphereEval_sphereQuotMk]
    rfl
  have htan : TauCeti.IsSphereTangentField V := by
    rw [TauCeti.isSphereTangentField_iff]
    refine ⟨?_, fun x ↦ ?_⟩
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        (MvPolynomial.continuous_eval (P j)).comp
          (continuous_pi fun k ↦ (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val))
    · rw [PiLp.inner_apply]
      have hdot := (hv (toAlgSphere x)).1
      simpa [dotProduct, hV_eq, mul_comm, RCLike.inner_apply, conj_trivial] using hdot
  obtain ⟨x, hx0⟩ := TauCeti.exists_eq_zero_of_isSphereTangentField_fin_three htan
  have hzero : evalSphereVec (toAlgSphere x) v = 0 := by
    ext j
    rw [← hV_eq x j]
    simpa using congrFun (congrArg WithLp.ofLp hx0) j
  exact (hv (toAlgSphere x)).2 hzero

/-- Over $\mathbb{R}$, there is no matrix in $\mathrm{SL}_3(\mathbb{R}[x, y, z])$ with first row
$(x, y, z)$. -/
theorem not_exists_sl3_sphereCoordRow_real :
    ¬ ∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing ℝ),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℝ)) 0 = sphereCoordRow ℝ := by
  rintro ⟨M, hM⟩
  exact not_exists_isNowhereVanishingAlgVecField_real
    ⟨projectedTangentVecField ((M : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℝ)) 1),
      isNowhereVanishingAlgVecField_projectedTangentVecField M hM⟩

/-- The rational algebraic sphere vector field $v(x, y, z) = (y + z, -x, -x)$ in $R[x, y, z]^3$.
-/
noncomputable def rationalSphereVecField (R : Type*) [CommRing R] : Fin 3 → SphereCoordRing R :=
  ![sphereCoordRow R 1 + sphereCoordRow R 2, -sphereCoordRow R 0, -sphereCoordRow R 0]

/-- Definitional unfolding of `rationalSphereVecField`. -/
theorem rationalSphereVecField_def (R : Type*) [CommRing R] :
    rationalSphereVecField R =
      ![sphereCoordRow R 1 + sphereCoordRow R 2, -sphereCoordRow R 0, -sphereCoordRow R 0] := by
  rfl

/-- Zeroth coordinate of `rationalSphereVecField R` equals $y + z$. -/
@[simp, grind =]
theorem rationalSphereVecField_zero (R : Type*) [CommRing R] :
    rationalSphereVecField R 0 = sphereCoordRow R 1 + sphereCoordRow R 2 := by rfl

/-- First coordinate of `rationalSphereVecField R` equals $-x$. -/
@[simp, grind =]
theorem rationalSphereVecField_one (R : Type*) [CommRing R] :
    rationalSphereVecField R 1 = -sphereCoordRow R 0 := by rfl

/-- Second coordinate of `rationalSphereVecField R` equals $-x$. -/
@[simp, grind =]
theorem rationalSphereVecField_two (R : Type*) [CommRing R] :
    rationalSphereVecField R 2 = -sphereCoordRow R 0 := by rfl

/-- The coordinate row $(x, y, z)$ is orthogonal to $(y + z, -x, -x)$ in $R[x, y, z]$. -/
@[simp, grind =]
theorem dotProduct_sphereCoordRow_rationalSphereVecField (R : Type*) [CommRing R] :
    sphereCoordRow R ⬝ᵥ rationalSphereVecField R = 0 := by
  rw [dotProduct, Fin.sum_univ_three, rationalSphereVecField_zero, rationalSphereVecField_one,
    rationalSphereVecField_two]
  ring

/-- For every commutative ring $R$ and $R$-algebra $A$, `rationalSphereVecField R` is an
algebraic tangent vector field on $S(A)$. -/
theorem isAlgSphereTangentField_rationalSphereVecField (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] :
    IsAlgSphereTangentField A (rationalSphereVecField R) := by
  intro p
  rw [evalSphereVec_dotProduct_spherePoint, dotProduct_comm,
    dotProduct_sphereCoordRow_rationalSphereVecField, map_zero]

/-- If `rationalSphereVecField R` vanishes at a point $p \in S(L)$ over a field $L$, then
$(2 : L) \ne 0$ and $2$ is a square in $L$. -/
theorem isSquare_two_of_evalSphereVec_rationalSphereVecField_eq_zero {R L : Type*} [CommRing R]
    [Field L] [Algebra R L] {p : AlgebraicSphere L}
    (hp : evalSphereVec p (rationalSphereVecField R) = 0) :
    (2 : L) ≠ 0 ∧ IsSquare (2 : L) := by
  have hp0 : p.1 0 = 0 := by
    have h1 := congrFun hp 1
    rw [evalSphereVec_apply, rationalSphereVecField_one, map_neg, sphereEval_sphereCoordRow,
      Pi.zero_apply, neg_eq_zero] at h1
    exact h1
  have hp12 : p.1 1 + p.1 2 = 0 := by
    have h0 := congrFun hp 0
    rw [evalSphereVec_apply, rationalSphereVecField_zero, map_add, sphereEval_sphereCoordRow,
      sphereEval_sphereCoordRow, Pi.zero_apply] at h0
    exact h0
  have h2p1 : 2 * p.1 1 ^ 2 = 1 := by
    have hs := mem_algebraicSphere_iff.mp p.2
    linear_combination hs - (p.1 0) * hp0 - (p.1 2 - p.1 1) * hp12
  have h2 : (2 : L) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at h2p1
    exact zero_ne_one h2p1
  have hp1 : p.1 1 ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow two_ne_zero, mul_zero] at h2p1
    exact zero_ne_one h2p1
  refine ⟨h2, ⟨(p.1 1)⁻¹, ?_⟩⟩
  field_simp [hp1]
  exact h2p1

/-- Conversely, if $(2 : L) \ne 0$ and $2$ is a square in a field $L$, then
`rationalSphereVecField R` vanishes at $(0, r^{-1}, -r^{-1}) \in S(L)$ where $r^2 = 2$. -/
theorem exists_evalSphereVec_rationalSphereVecField_eq_zero_of_isSquare_two (R : Type*)
    {L : Type*} [CommRing R] [Field L] [Algebra R L] (h2 : (2 : L) ≠ 0) (hs : IsSquare (2 : L)) :
    ∃ p : AlgebraicSphere L, evalSphereVec p (rationalSphereVecField R) = 0 := by
  obtain ⟨r, hr⟩ := hs
  have hr0 : r ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hr
    exact h2 hr
  let p : AlgebraicSphere L := ⟨![0, r⁻¹, -r⁻¹], by
    rw [mem_algebraicSphere_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hr0]
    linear_combination hr⟩
  have hp0 : p.1 0 = 0 := rfl
  have hp1 : p.1 1 = r⁻¹ := rfl
  have hp2 : p.1 2 = -r⁻¹ := rfl
  refine ⟨p, ?_⟩
  ext j
  fin_cases j <;> dsimp
  · rw [evalSphereVec_apply, rationalSphereVecField_zero, map_add, sphereEval_sphereCoordRow,
      sphereEval_sphereCoordRow, hp1, hp2, add_neg_cancel]
  · rw [evalSphereVec_apply, rationalSphereVecField_one, map_neg, sphereEval_sphereCoordRow,
      hp0, neg_zero]
  · rw [evalSphereVec_apply, rationalSphereVecField_two, map_neg, sphereEval_sphereCoordRow,
      hp0, neg_zero]

/-- Over a field $L$ with $(2 : L) \ne 0$, the vector field $(y + z, -x, -x)$ is nowhere
vanishing on $S(L)$ if and only if $2$ is not a square in $L$. -/
theorem isNowhereVanishingAlgVecField_rationalSphereVecField_alg_iff {R L : Type*} [CommRing R]
    [Field L] [Algebra R L] (h2 : (2 : L) ≠ 0) :
    IsNowhereVanishingAlgVecField L (rationalSphereVecField R) ↔ ¬ IsSquare (2 : L) := by
  constructor
  · intro hv hsq
    obtain ⟨p, hp⟩ := exists_evalSphereVec_rationalSphereVecField_eq_zero_of_isSquare_two R h2 hsq
    exact (hv p).2 hp
  · intro hnsq p
    refine ⟨isAlgSphereTangentField_rationalSphereVecField R L p, fun hp ↦ ?_⟩
    exact hnsq (isSquare_two_of_evalSphereVec_rationalSphereVecField_eq_zero hp).2

/-- Over any field $K$ with $(2 : K) \ne 0$, `rationalSphereVecField K` is nowhere
vanishing on $S(K)$ if and only if $2$ is not a square in $K$. -/
theorem isNowhereVanishingAlgVecField_rationalSphereVecField_iff {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    IsNowhereVanishingAlgVecField K (rationalSphereVecField K) ↔ ¬ IsSquare (2 : K) :=
  isNowhereVanishingAlgVecField_rationalSphereVecField_alg_iff h2

/-- $2$ is not a square in $\mathbb{Q}_2$. -/
theorem not_isSquare_two_padic_two : ¬ IsSquare (2 : ℚ_[2]) := by
  intro h
  have hunit : IsSquare (Units.mk0 (2 : ℚ_[2]) two_ne_zero) :=
    Units.isSquare_coe_iff.mp (by simpa using h)
  have hsym := TauCeti.hilbertSymbol_eq_one_of_isSquare_left hunit
    (Units.mk0 (5 : ℚ_[2]) (by norm_num))
  rw [TauCeti.hilbertSymbol_two_five_padicTwo] at hsym
  norm_num at hsym

/-- The rational tangent vector field $(y + z, -x, -x)$ is nowhere vanishing on the
$\mathbb{Q}_2$-points $S(\mathbb{Q}_2)$. -/
theorem isNowhereVanishingAlgVecField_rationalSphereVecField_padic_two :
    IsNowhereVanishingAlgVecField ℚ_[2] (rationalSphereVecField ℚ_[2]) :=
  (isNowhereVanishingAlgVecField_rationalSphereVecField_iff (by norm_num)).mpr
    not_isSquare_two_padic_two

/-- In contrast with $S(\mathbb{Q}_2)$, the vector field $(y + z, -x, -x)$ vanishes on
$S(\overline{\mathbb{Q}_2})$. -/
theorem not_isNowhereVanishingAlgVecField_rationalSphereVecField_algClosure_padic_two :
    ¬ IsNowhereVanishingAlgVecField (AlgebraicClosure ℚ_[2]) (rationalSphereVecField ℚ_[2]) := by
  have h2 : (2 : AlgebraicClosure ℚ_[2]) ≠ 0 := by norm_num
  rw [isNowhereVanishingAlgVecField_rationalSphereVecField_alg_iff h2, not_not]
  exact IsAlgClosed.isSquare (2 : AlgebraicClosure ℚ_[2])

end RealAndPadicTwo

end Papers.arxiv_2605_15452

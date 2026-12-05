module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2607_24691.Defs
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import PaperLib.Geometry.Lie.SpecialOrthogonalThree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Quaternionic Rotation Polynomials and Algebraic Safe Zone

Polynomial identities for the Hamilton rotation matrix `R(q)` and Hamilton product `p * q`,
double-cover properties of `S³ → SO(3)`, and the exact algebraic characterization of the
safe zone `safeZone = {g ∈ SO(3) | Q(g) ≥ 0 ∧ U₁²(g) ≥ 4}`.

## Main declarations

* `Papers.arxiv_2607_24691.quatRotPolyInt`, `quatMulPolyInt`, `normSqPolyInt`,
  `quatRotPolyR`, `quatMulPolyR`, `quatLeftVar`, `quatRightVar`, `quatOfFin4`, `fin4OfQuat`:
  integer and real polynomial realizations of `R(q)`, `p * q`, and `|q|²`.
* `Papers.arxiv_2607_24691.quatRotPolyInt_transpose_mul_self`, `quatRotPolyInt_det`,
  `eval_quatRotPoly_eq_rotMatrix`, `quatRotPolyInt_comp_mul`, `normSq_comp_mul`,
  `four_mul_X0_sq` .. `four_mul_X2_X3`: polynomial identities (`lem:quat`).
* `Papers.arxiv_2607_24691.rotMatrix_eq_iff`, `exists_unit_quat_rotMatrix_eq`,
  `exists_unit_fin4_rotMatrix_eq`: two-to-one surjectivity onto `SO(3)` (`lem:cover2`).
* `Papers.arxiv_2607_24691.vecD1`, `vecD2`, `vecA2`, `vecW`, `crossN`, `normSqN2`,
  `gammaQ`, `u1Sq`, `qAlg`, `lineDistSq`: geometric quantities and squared line distance.
* `Papers.arxiv_2607_24691.projQ_norm_sq`, `lineDistSq_eq`,
  `mem_safeZone_iff_qAlg_and_u1Sq`: projection formula, distance formula, and algebraic
  characterization of the safe zone (`lem:projQ`, `lem:distQ`, `thm:domainQ`).

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 5.1: `\label{lem:quat}` and `\label{lem:cover2}`.
  - Section 5.2: `\label{lem:projQ}`, and
    `\label{thm:domainQ}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Quaternions and rotations (`subs:quaternionsBasic`) -/

/-- The `3 × 3` Hamilton rotation matrix `R(q)` with entries in `MvPolynomial (Fin 4) ℤ`. -/
noncomputable def quatRotPolyInt : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 4) ℤ) :=
  let q0 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let q1 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let q2 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let q3 : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  Matrix.of
    ![![q0 ^ 2 + q1 ^ 2 - q2 ^ 2 - q3 ^ 2,
        2 * (q1 * q2 - q0 * q3),
        2 * (q1 * q3 + q0 * q2)],
      ![2 * (q1 * q2 + q0 * q3),
        q0 ^ 2 - q1 ^ 2 + q2 ^ 2 - q3 ^ 2,
        2 * (q2 * q3 - q0 * q1)],
      ![2 * (q1 * q3 - q0 * q2),
        2 * (q2 * q3 + q0 * q1),
        q0 ^ 2 - q1 ^ 2 - q2 ^ 2 + q3 ^ 2]]

theorem quatRotPolyInt_def :
    quatRotPolyInt =
      Matrix.of
        ![![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
              MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2,
            2 * (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 3),
            2 * (MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 2)],
          ![2 * (MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3),
            MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 +
              MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2,
            2 * (MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 1)],
          ![2 * (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 2),
            2 * (MvPolynomial.X 2 * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 1),
            MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 -
              MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2]] := by
  rw [quatRotPolyInt]

@[simp] theorem quatRotPolyInt_zero_zero :
    quatRotPolyInt 0 0 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
      MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2 := by rw [quatRotPolyInt_def]; rfl
@[simp] theorem quatRotPolyInt_zero_one :
    quatRotPolyInt 0 1 = 2 * (MvPolynomial.X 1 * MvPolynomial.X 2 -
      MvPolynomial.X 0 * MvPolynomial.X 3) := by rw [quatRotPolyInt_def]; rfl
@[simp] theorem quatRotPolyInt_zero_two :
    quatRotPolyInt 0 2 = 2 * (MvPolynomial.X 1 * MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 2) := by rw [quatRotPolyInt_def]; rfl
@[simp] theorem quatRotPolyInt_one_zero :
    quatRotPolyInt 1 0 = 2 * (MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 3) := by rw [quatRotPolyInt_def]; rfl
@[simp] theorem quatRotPolyInt_one_one :
    quatRotPolyInt 1 1 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2 := by rw [quatRotPolyInt_def]; rfl
@[simp] theorem quatRotPolyInt_one_two :
    quatRotPolyInt 1 2 = 2 * (MvPolynomial.X 2 * MvPolynomial.X 3 -
      MvPolynomial.X 0 * MvPolynomial.X 1) := by rw [quatRotPolyInt_def]; rfl
@[simp] theorem quatRotPolyInt_two_zero :
    quatRotPolyInt 2 0 = 2 * (MvPolynomial.X 1 * MvPolynomial.X 3 -
      MvPolynomial.X 0 * MvPolynomial.X 2) := by rw [quatRotPolyInt_def]; rfl
@[simp] theorem quatRotPolyInt_two_one :
    quatRotPolyInt 2 1 = 2 * (MvPolynomial.X 2 * MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 1) := by rw [quatRotPolyInt_def]; rfl
@[simp] theorem quatRotPolyInt_two_two :
    quatRotPolyInt 2 2 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 -
      MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 := by rw [quatRotPolyInt_def]; rfl

/-- Hamilton product polynomials `(p * q)_i` in `MvPolynomial (Fin 8) ℤ` for
`p = (X 0, X 1, X 2, X 3)` and `q = (X 4, X 5, X 6, X 7)`. -/
noncomputable def quatMulPolyInt (i : Fin 4) : MvPolynomial (Fin 8) ℤ :=
  ![MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 5 -
      MvPolynomial.X 2 * MvPolynomial.X 6 - MvPolynomial.X 3 * MvPolynomial.X 7,
    MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 1 +
      MvPolynomial.X 2 * MvPolynomial.X 7 - MvPolynomial.X 3 * MvPolynomial.X 6,
    MvPolynomial.X 0 * MvPolynomial.X 6 + MvPolynomial.X 4 * MvPolynomial.X 2 +
      MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 1 * MvPolynomial.X 7,
    MvPolynomial.X 0 * MvPolynomial.X 7 + MvPolynomial.X 4 * MvPolynomial.X 3 +
      MvPolynomial.X 1 * MvPolynomial.X 6 - MvPolynomial.X 2 * MvPolynomial.X 5] i

theorem quatMulPolyInt_def (i : Fin 4) :
    quatMulPolyInt i =
      ![MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 5 -
          MvPolynomial.X 2 * MvPolynomial.X 6 - MvPolynomial.X 3 * MvPolynomial.X 7,
        MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 1 +
          MvPolynomial.X 2 * MvPolynomial.X 7 - MvPolynomial.X 3 * MvPolynomial.X 6,
        MvPolynomial.X 0 * MvPolynomial.X 6 + MvPolynomial.X 4 * MvPolynomial.X 2 +
          MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 1 * MvPolynomial.X 7,
        MvPolynomial.X 0 * MvPolynomial.X 7 + MvPolynomial.X 4 * MvPolynomial.X 3 +
          MvPolynomial.X 1 * MvPolynomial.X 6 - MvPolynomial.X 2 * MvPolynomial.X 5] i := by
  rw [quatMulPolyInt]

@[simp] theorem quatMulPolyInt_zero :
    quatMulPolyInt 0 = MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 5 -
      MvPolynomial.X 2 * MvPolynomial.X 6 - MvPolynomial.X 3 * MvPolynomial.X 7 := by
  rw [quatMulPolyInt_def]; rfl
@[simp] theorem quatMulPolyInt_one :
    quatMulPolyInt 1 = MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 1 +
      MvPolynomial.X 2 * MvPolynomial.X 7 - MvPolynomial.X 3 * MvPolynomial.X 6 := by
  rw [quatMulPolyInt_def]; rfl
@[simp] theorem quatMulPolyInt_two :
    quatMulPolyInt 2 = MvPolynomial.X 0 * MvPolynomial.X 6 + MvPolynomial.X 4 * MvPolynomial.X 2 +
      MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 1 * MvPolynomial.X 7 := by
  rw [quatMulPolyInt_def]; rfl
@[simp] theorem quatMulPolyInt_three :
    quatMulPolyInt 3 = MvPolynomial.X 0 * MvPolynomial.X 7 + MvPolynomial.X 4 * MvPolynomial.X 3 +
      MvPolynomial.X 1 * MvPolynomial.X 6 - MvPolynomial.X 2 * MvPolynomial.X 5 := by
  rw [quatMulPolyInt_def]; rfl

/-- Integer squared-norm polynomial `|q|² = q₀² + q₁² + q₂² + q₃²` in `MvPolynomial (Fin 4) ℤ`. -/
noncomputable def normSqPolyInt : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.normSq (Fin 4) ℤ

theorem normSqPolyInt_def :
    normSqPolyInt = ∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) ℤ) ^ 2 := by
  rw [normSqPolyInt, MvPolynomial.normSq_def]

/-- Left quaternion variables `p₀..p₃` embedded into `MvPolynomial (Fin 8) R`. -/
noncomputable def quatLeftVar (R : Type*) [CommSemiring R] (i : Fin 4) :
    MvPolynomial (Fin 8) R :=
  MvPolynomial.X ⟨i.1, by omega⟩

/-- Right quaternion variables `q₀..q₃` embedded into `MvPolynomial (Fin 8) R`. -/
noncomputable def quatRightVar (R : Type*) [CommSemiring R] (i : Fin 4) :
    MvPolynomial (Fin 8) R :=
  MvPolynomial.X ⟨i.1 + 4, by omega⟩

@[simp] theorem quatLeftVar_apply (R : Type*) [CommSemiring R] (i : Fin 4) :
    quatLeftVar R i = MvPolynomial.X ⟨i.1, by omega⟩ := by rw [quatLeftVar]

@[simp] theorem quatRightVar_apply (R : Type*) [CommSemiring R] (i : Fin 4) :
    quatRightVar R i = MvPolynomial.X ⟨i.1 + 4, by omega⟩ := by rw [quatRightVar]

/-- Real lift of the `3 × 3` Hamilton rotation polynomial matrix `R(q)`. -/
noncomputable def quatRotPolyR : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 4) ℝ) :=
  quatRotPolyInt.map (MvPolynomial.map (Int.castRingHom ℝ))

theorem quatRotPolyR_def :
    quatRotPolyR = quatRotPolyInt.map (MvPolynomial.map (Int.castRingHom ℝ)) := by
  rw [quatRotPolyR]

@[simp] theorem quatRotPolyR_apply (i j : Fin 3) :
    quatRotPolyR i j = MvPolynomial.map (Int.castRingHom ℝ) (quatRotPolyInt i j) := by
  rw [quatRotPolyR_def, Matrix.map_apply]

/-- Real lift of the Hamilton multiplication polynomials `(p * q)_i`. -/
noncomputable def quatMulPolyR (i : Fin 4) : MvPolynomial (Fin 8) ℝ :=
  MvPolynomial.map (Int.castRingHom ℝ) (quatMulPolyInt i)

theorem quatMulPolyR_def (i : Fin 4) :
    quatMulPolyR i = MvPolynomial.map (Int.castRingHom ℝ) (quatMulPolyInt i) := by
  rw [quatMulPolyR]

/-- Construct a real Hamilton quaternion `ℍ[ℝ]` from a coordinate vector `Fin 4 → ℝ`. -/
def quatOfFin4 (q : Fin 4 → ℝ) : ℍ[ℝ] := ⟨q 0, q 1, q 2, q 3⟩

/-- Extract the coordinate vector `Fin 4 → ℝ` of a real Hamilton quaternion `ℍ[ℝ]`. -/
def fin4OfQuat (q : ℍ[ℝ]) : Fin 4 → ℝ := ![q.re, q.imI, q.imJ, q.imK]

@[simp] theorem quatOfFin4_re (q : Fin 4 → ℝ) : (quatOfFin4 q).re = q 0 := by rw [quatOfFin4]
@[simp] theorem quatOfFin4_imI (q : Fin 4 → ℝ) : (quatOfFin4 q).imI = q 1 := by rw [quatOfFin4]
@[simp] theorem quatOfFin4_imJ (q : Fin 4 → ℝ) : (quatOfFin4 q).imJ = q 2 := by rw [quatOfFin4]
@[simp] theorem quatOfFin4_imK (q : Fin 4 → ℝ) : (quatOfFin4 q).imK = q 3 := by rw [quatOfFin4]

@[simp] theorem fin4OfQuat_zero (q : ℍ[ℝ]) : fin4OfQuat q 0 = q.re := by rw [fin4OfQuat]; rfl
@[simp] theorem fin4OfQuat_one (q : ℍ[ℝ]) : fin4OfQuat q 1 = q.imI := by rw [fin4OfQuat]; rfl
@[simp] theorem fin4OfQuat_two (q : ℍ[ℝ]) : fin4OfQuat q 2 = q.imJ := by rw [fin4OfQuat]; rfl
@[simp] theorem fin4OfQuat_three (q : ℍ[ℝ]) : fin4OfQuat q 3 = q.imK := by rw [fin4OfQuat]; rfl

@[simp] theorem quatOfFin4_fin4OfQuat (q : ℍ[ℝ]) : quatOfFin4 (fin4OfQuat q) = q := by
  ext <;> simp

@[simp] theorem fin4OfQuat_quatOfFin4 (q : Fin 4 → ℝ) : fin4OfQuat (quatOfFin4 q) = q := by
  ext i; fin_cases i <;> simp

theorem normSq_quatOfFin4 (q : Fin 4 → ℝ) :
    Quaternion.normSq (quatOfFin4 q) = ∑ i : Fin 4, q i ^ 2 := by
  rw [Quaternion.normSq_def', Fin.sum_univ_four]
  simp [sq]

theorem sum_sq_fin4OfQuat (q : ℍ[ℝ]) :
    ∑ i : Fin 4, fin4OfQuat q i ^ 2 = Quaternion.normSq q := by
  rw [← normSq_quatOfFin4, quatOfFin4_fin4OfQuat]

/-- Lemma `lem:quat` (a): `R(q)ᵀ * R(q) = |q|⁴ I` in `MvPolynomial (Fin 4) ℤ`. -/
theorem quatRotPolyInt_transpose_mul_self :
    quatRotPolyIntᵀ * quatRotPolyInt = normSqPolyInt ^ 2 • 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, normSqPolyInt_def, Fin.sum_univ_four] <;>
    ring

/-- Lemma `lem:quat` (a): `det R(q) = |q|⁶` in `MvPolynomial (Fin 4) ℤ`. -/
theorem quatRotPolyInt_det : quatRotPolyInt.det = normSqPolyInt ^ 3 := by
  rw [Matrix.det_fin_three, normSqPolyInt_def, Fin.sum_univ_four]
  simp only [Fin.isValue, quatRotPolyInt_zero_zero, quatRotPolyInt_zero_one,
    quatRotPolyInt_zero_two, quatRotPolyInt_one_zero, quatRotPolyInt_one_one,
    quatRotPolyInt_one_two, quatRotPolyInt_two_zero, quatRotPolyInt_two_one,
    quatRotPolyInt_two_two]
  ring

/-- Evaluating `quatRotPolyR` at `q : Fin 4 → ℝ` agrees with `Quaternion.rotMatrix`. -/
theorem eval_quatRotPoly_eq_rotMatrix (q : Fin 4 → ℝ) :
    quatRotPolyR.map (MvPolynomial.eval q) = Quaternion.rotMatrix (quatOfFin4 q) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

/-- Lemma `lem:quat` (a), `SO(3)` specialization: `R(q) ∈ SO(3)` whenever `|q|² = 1`. -/
theorem eval_quatRotPoly_mem_SO3 {q : Fin 4 → ℝ} (hq : ∑ i : Fin 4, q i ^ 2 = 1) :
    quatRotPolyR.map (MvPolynomial.eval q) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [eval_quatRotPoly_eq_rotMatrix]
  exact Quaternion.rotMatrix_mem_specialOrthogonalGroup (by rw [normSq_quatOfFin4, hq])

/-- Lemma `lem:quat` (b): `R(p * q) = R(p) R(q)` as polynomial identity in `MvPolynomial (Fin 8) ℤ`.
-/
theorem quatRotPolyInt_comp_mul :
    quatRotPolyInt.map (MvPolynomial.aeval quatMulPolyInt) =
      quatRotPolyInt.map (MvPolynomial.aeval (quatLeftVar ℤ)) *
        quatRotPolyInt.map (MvPolynomial.aeval (quatRightVar ℤ)) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Lemma `lem:quat` (b): `|p * q|² = |p|² |q|²` in `MvPolynomial (Fin 8) ℤ`. -/
theorem normSq_comp_mul :
    MvPolynomial.aeval quatMulPolyInt normSqPolyInt =
      MvPolynomial.aeval (quatLeftVar ℤ) normSqPolyInt *
        MvPolynomial.aeval (quatRightVar ℤ) normSqPolyInt := by
  simp [normSqPolyInt_def, Fin.sum_univ_four]
  ring

/-- Lemma `lem:quat` (c), `4 q₀² = |q|² + r₁₁ + r₂₂ + r₃₃`. -/
theorem four_mul_X0_sq :
    4 * (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ 2 =
      normSqPolyInt + quatRotPolyInt 0 0 + quatRotPolyInt 1 1 + quatRotPolyInt 2 2 := by
  simp [normSqPolyInt_def, Fin.sum_univ_four]; ring

/-- Lemma `lem:quat` (c), `4 q₁² = |q|² + r₁₁ - r₂₂ - r₃₃`. -/
theorem four_mul_X1_sq :
    4 * (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ 2 =
      normSqPolyInt + quatRotPolyInt 0 0 - quatRotPolyInt 1 1 - quatRotPolyInt 2 2 := by
  simp [normSqPolyInt_def, Fin.sum_univ_four]; ring

/-- Lemma `lem:quat` (c), `4 q₂² = |q|² - r₁₁ + r₂₂ - r₃₃`. -/
theorem four_mul_X2_sq :
    4 * (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ) ^ 2 =
      normSqPolyInt - quatRotPolyInt 0 0 + quatRotPolyInt 1 1 - quatRotPolyInt 2 2 := by
  simp [normSqPolyInt_def, Fin.sum_univ_four]; ring

/-- Lemma `lem:quat` (c), `4 q₃² = |q|² - r₁₁ - r₂₂ + r₃₃`. -/
theorem four_mul_X3_sq :
    4 * (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) ^ 2 =
      normSqPolyInt - quatRotPolyInt 0 0 - quatRotPolyInt 1 1 + quatRotPolyInt 2 2 := by
  simp [normSqPolyInt_def, Fin.sum_univ_four]; ring

/-- Lemma `lem:quat` (c), `4 q₀ q₁ = r₃₂ - r₂₃`. -/
theorem four_mul_X0_X1 :
    4 * ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 1) =
      quatRotPolyInt 2 1 - quatRotPolyInt 1 2 := by
  simp; ring

/-- Lemma `lem:quat` (c), `4 q₀ q₂ = r₁₃ - r₃₁`. -/
theorem four_mul_X0_X2 :
    4 * ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 2) =
      quatRotPolyInt 0 2 - quatRotPolyInt 2 0 := by
  simp; ring

/-- Lemma `lem:quat` (c), `4 q₀ q₃ = r₂₁ - r₁₂`. -/
theorem four_mul_X0_X3 :
    4 * ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 3) =
      quatRotPolyInt 1 0 - quatRotPolyInt 0 1 := by
  simp; ring

/-- Lemma `lem:quat` (c), `4 q₁ q₂ = r₁₂ + r₂₁`. -/
theorem four_mul_X1_X2 :
    4 * ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 2) =
      quatRotPolyInt 0 1 + quatRotPolyInt 1 0 := by
  simp; ring

/-- Lemma `lem:quat` (c), `4 q₁ q₃ = r₁₃ + r₃₁`. -/
theorem four_mul_X1_X3 :
    4 * ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 3) =
      quatRotPolyInt 0 2 + quatRotPolyInt 2 0 := by
  simp; ring

/-- Lemma `lem:quat` (c), `4 q₂ q₃ = r₂₃ + r₃₂`. -/
theorem four_mul_X2_X3 :
    4 * ((MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 3) =
      quatRotPolyInt 1 2 + quatRotPolyInt 2 1 := by
  simp; ring

/-- Lemma `lem:cover2` (a): two unit quaternions induce the same rotation iff they differ by a
sign. -/
theorem rotMatrix_eq_iff {q₁ q₂ : ℍ[ℝ]}
    (hq₁ : Quaternion.normSq q₁ = 1) (hq₂ : Quaternion.normSq q₂ = 1) :
    Quaternion.rotMatrix q₁ = Quaternion.rotMatrix q₂ ↔ q₁ = q₂ ∨ q₁ = -q₂ := by
  let u₁ : unitary ℍ[ℝ] := ⟨q₁, (Quaternion.mem_unitary_iff_normSq_eq_one q₁).mpr hq₁⟩
  let u₂ : unitary ℍ[ℝ] := ⟨q₂, (Quaternion.mem_unitary_iff_normSq_eq_one q₂).mpr hq₂⟩
  have hiff := Quaternion.toSO3Hom_eq_iff u₁ u₂
  constructor
  · intro h
    have hu : Quaternion.toSO3Hom u₁ = Quaternion.toSO3Hom u₂ :=
      Subtype.ext (by simpa [u₁, u₂] using h)
    rcases hiff.mp hu with h1 | h2
    · left; exact congrArg Subtype.val h1
    · right; simpa [u₁, u₂, Unitary.coe_neg] using congrArg Subtype.val h2
  · rintro (rfl | rfl)
    · rfl
    · exact Quaternion.rotMatrix_neg q₂

/-- Lemma `lem:cover2` (b): every `g ∈ SO(3)` equals `Quaternion.rotMatrix q` for some unit
quaternion `q`. -/
theorem exists_unit_quat_rotMatrix_eq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ Quaternion.rotMatrix q = g.1 := by
  obtain ⟨u, hu⟩ := Quaternion.toSO3Hom_surjective g
  exact ⟨u.1, (Quaternion.mem_unitary_iff_normSq_eq_one u.1).mp u.2,
    by simpa using congrArg Subtype.val hu⟩

/-- Coordinate-vector version of Lemma `lem:cover2` (b). -/
theorem exists_unit_fin4_rotMatrix_eq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ q : Fin 4 → ℝ, (∑ i : Fin 4, q i ^ 2 = 1) ∧
      Quaternion.rotMatrix (quatOfFin4 q) = g.1 := by
  obtain ⟨q, hq, hrot⟩ := exists_unit_quat_rotMatrix_eq g
  refine ⟨fin4OfQuat q, ?_, ?_⟩
  · rw [sum_sq_fin4OfQuat, hq]
  · simpa using hrot

/-! ### 2. The safe zone as a pair of polynomial inequalities (`subsec:safezoneQ`) -/

/-- Direction vector `d₁ = v₀ = (1, 0, 0)` of the reference axis `ℓ₀`. -/
noncomputable def vecD1 : EuclideanSpace ℝ (Fin 3) := v₀

/-- Direction vector `d₂ = g v₀` of the rotated axis `g · ℓ₀`. -/
noncomputable def vecD2 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  rotateVec g v₀

/-- Base point `a₂ = 2 g u₀` on the rotated axis `g · ℓ₀`. -/
noncomputable def vecA2 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • rotateVec g u₀

/-- Separation vector `w = a₂ - a₁ = 2 g u₀ - 2 u₀` between the base points of `g · ℓ₀` and `ℓ₀`.
-/
noncomputable def vecW (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  vecA2 g - (2 : ℝ) • u₀

/-- Cross product `n = d₁ × d₂` of the two axis directions. -/
noncomputable def crossN (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Fin 3 → ℝ :=
  WithLp.ofLp vecD1 ⨯₃ WithLp.ofLp (vecD2 g)

/-- Squared norm `N₂ = |d₁ × d₂|²`. -/
noncomputable def normSqN2 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  crossN g ⬝ᵥ crossN g

/-- Quadratic expression `Γ(w) = (w · d₁)² - 2 (w · d₁)(w · d₂)(d₁ · d₂) + (w · d₂)²`. -/
noncomputable def gammaQ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  ⟪vecW g, vecD1⟫ ^ 2 -
    2 * ⟪vecW g, vecD1⟫ * ⟪vecW g, vecD2 g⟫ * ⟪vecD1, vecD2 g⟫ +
    ⟪vecW g, vecD2 g⟫ ^ 2

/-- Squared distance `U₁² = |w|² - (w · d₁)²` from `a₂` to the reference line `ℓ₀`. -/
noncomputable def u1Sq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  ‖vecW g‖ ^ 2 - ⟪vecW g, vecD1⟫ ^ 2

/-- Safe-zone discriminant `Q = (|w|² - 4) N₂ - Γ(w)`. -/
noncomputable def qAlg (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  (‖vecW g‖ ^ 2 - 4) * normSqN2 g - gammaQ g

theorem vecD1_def : vecD1 = v₀ := by rw [vecD1]
theorem vecD2_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : vecD2 g = rotateVec g v₀ := by
  rw [vecD2]
theorem vecA2_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    vecA2 g = (2 : ℝ) • rotateVec g u₀ := by rw [vecA2]
theorem vecW_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    vecW g = vecA2 g - (2 : ℝ) • u₀ := by rw [vecW]
theorem gammaQ_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    gammaQ g = ⟪vecW g, vecD1⟫ ^ 2 -
      2 * ⟪vecW g, vecD1⟫ * ⟪vecW g, vecD2 g⟫ * ⟪vecD1, vecD2 g⟫ +
      ⟪vecW g, vecD2 g⟫ ^ 2 := by rw [gammaQ]
theorem u1Sq_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    u1Sq g = ‖vecW g‖ ^ 2 - ⟪vecW g, vecD1⟫ ^ 2 := by rw [u1Sq]
theorem qAlg_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    qAlg g = (‖vecW g‖ ^ 2 - 4) * normSqN2 g - gammaQ g := by rw [qAlg]

@[simp] theorem norm_vecD1 : ‖vecD1‖ = 1 := by rw [vecD1_def, norm_v₀]
@[simp] theorem norm_vecD2 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ‖vecD2 g‖ = 1 := by
  rw [vecD2_def, norm_rotateVec, norm_v₀]

private lemma vecD2_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    vecD2 g i = g.1 i 0 := by
  rw [vecD2_def, rotateVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp

private lemma vecA2_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    vecA2 g i = 2 * g.1 i 2 := by
  rw [vecA2_def, PiLp.smul_apply, smul_eq_mul, rotateVec_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  simp

private lemma vecW_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    vecW g i = 2 * g.1 i 2 - (if i = 2 then 2 else 0) := by
  rw [vecW_def, PiLp.sub_apply, vecA2_apply, PiLp.smul_apply, smul_eq_mul, u₀_apply]
  split_ifs <;> ring

theorem inner_vecD1_vecD2 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ⟪vecD1, vecD2 g⟫ = g.1 0 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [vecD1_def, vecD2_apply]

theorem inner_vecW_vecD1 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ⟪vecW g, vecD1⟫ = 2 * g.1 0 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [vecD1_def, vecW_apply]

theorem inner_vecW_vecD2 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ⟪vecW g, vecD2 g⟫ =
      2 * g.1 0 2 * g.1 0 0 + 2 * g.1 1 2 * g.1 1 0 + (2 * g.1 2 2 - 2) * g.1 2 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [vecW_apply, vecD2_apply]
  ring

theorem norm_sq_vecW (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖vecW g‖ ^ 2 = (2 * g.1 0 2) ^ 2 + (2 * g.1 1 2) ^ 2 + (2 * g.1 2 2 - 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [vecW_apply, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Explicit coordinate formula `N₂ = g₁₀² + g₂₀²`. -/
theorem normSqN2_eq_sq_add_sq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    normSqN2 g = g.1 1 0 ^ 2 + g.1 2 0 ^ 2 := by
  rw [normSqN2, crossN, dotProduct, Fin.sum_univ_three]
  simp [cross_apply, vecD1_def, vecD2_apply]
  ring

/-- Pythagorean identity `N₂ = 1 - (d₁ · d₂)²`. -/
theorem normSqN2_eq_one_sub_sq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    normSqN2 g = 1 - ⟪vecD1, vecD2 g⟫ ^ 2 := by
  have hcol : g.1 0 0 ^ 2 + g.1 1 0 ^ 2 + g.1 2 0 ^ 2 = 1 := by
    have hnorm := norm_vecD2 g
    have hsq : ‖vecD2 g‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [vecD2_apply, Real.norm_eq_abs, sq_abs] using hsq
  rw [normSqN2_eq_sq_add_sq, inner_vecD1_vecD2]
  linarith

theorem normSqN2_nonneg (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : 0 ≤ normSqN2 g := by
  rw [normSqN2_eq_sq_add_sq]
  positivity

/-- Lemma `lem:projQ`: any orthogonal projection `wbar ∈ span {d₁, d₂}` of `w` satisfies
`N₂ * ‖wbar‖² = Γ(w)`. -/
theorem projQ_norm_sq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {wbar : EuclideanSpace ℝ (Fin 3)}
    (hspan : ∃ s t : ℝ, wbar = s • vecD1 + t • vecD2 g)
    (horth1 : ⟪vecW g - wbar, vecD1⟫ = 0) (horth2 : ⟪vecW g - wbar, vecD2 g⟫ = 0) :
    normSqN2 g * ‖wbar‖ ^ 2 = gammaQ g := by
  rcases hspan with ⟨s, t, rfl⟩
  set c := ⟪vecD1, vecD2 g⟫
  set b₁ := ⟪vecW g, vecD1⟫
  set b₂ := ⟪vecW g, vecD2 g⟫
  have hN2 : normSqN2 g = 1 - c ^ 2 := normSqN2_eq_one_sub_sq g
  have hd11 : ⟪vecD1, vecD1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_vecD1, one_pow]
  have hd22 : ⟪vecD2 g, vecD2 g⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_vecD2, one_pow]
  have hd21 : ⟪vecD2 g, vecD1⟫ = c := real_inner_comm _ _
  have heq1 : s + c * t = b₁ := by
    have h := horth1
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hd11, hd21] at h
    linarith
  have heq2 : c * s + t = b₂ := by
    have h := horth2
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hd22] at h
    linarith
  have hNs : normSqN2 g * s = b₁ - c * b₂ := by
    rw [hN2]; linear_combination heq1 - c * heq2
  have hNt : normSqN2 g * t = b₂ - c * b₁ := by
    rw [hN2]; linear_combination heq2 - c * heq1
  have hwbar_orth : ⟪vecW g - (s • vecD1 + t • vecD2 g), s • vecD1 + t • vecD2 g⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, horth1, horth2]
    ring
  have hnorm_eq : ‖s • vecD1 + t • vecD2 g‖ ^ 2 = s * b₁ + t * b₂ := by
    have h1 : ⟪s • vecD1 + t • vecD2 g, s • vecD1 + t • vecD2 g⟫ =
        ⟪vecW g, s • vecD1 + t • vecD2 g⟫ := by
      rw [inner_sub_left] at hwbar_orth
      linarith
    rw [← real_inner_self_eq_norm_sq, h1, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  rw [hnorm_eq, gammaQ_def]
  calc normSqN2 g * (s * b₁ + t * b₂)
      = (normSqN2 g * s) * b₁ + (normSqN2 g * t) * b₂ := by ring
    _ = (b₁ - c * b₂) * b₁ + (b₂ - c * b₁) * b₂ := by rw [hNs, hNt]
    _ = b₁ ^ 2 - 2 * b₁ * b₂ * c + b₂ ^ 2 := by ring

/-- Lemma `lem:projQ` (divided form): when `N₂ > 0`, `‖wbar‖² = Γ(w) / N₂`. -/
theorem projQ_norm_sq_div (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hpos : 0 < normSqN2 g) {wbar : EuclideanSpace ℝ (Fin 3)}
    (hspan : ∃ s t : ℝ, wbar = s • vecD1 + t • vecD2 g)
    (horth1 : ⟪vecW g - wbar, vecD1⟫ = 0) (horth2 : ⟪vecW g - wbar, vecD2 g⟫ = 0) :
    ‖wbar‖ ^ 2 = gammaQ g / normSqN2 g := by
  have h := projQ_norm_sq g hspan horth1 horth2
  rw [eq_div_iff hpos.ne']
  linarith

/-- When `N₂ = 0`, the two axis directions are parallel (`d₂ = ±d₁`) and `Γ(w) = 0`. -/
theorem gammaQ_eq_zero_of_normSqN2_eq_zero (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h0 : normSqN2 g = 0) : gammaQ g = 0 := by
  have hc2 : ⟪vecD1, vecD2 g⟫ ^ 2 = 1 := by
    have := normSqN2_eq_one_sub_sq g
    linarith
  rcases sq_eq_one_iff.mp hc2 with hc | hc
  · have hdir : vecD2 g = vecD1 := by
      have hsq : ‖vecD2 g - vecD1‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_vecD2, norm_vecD1, real_inner_comm, hc]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw [gammaQ_def, hc, hdir]
    ring
  · have hdir : vecD2 g = -vecD1 := by
      have hsq : ‖vecD2 g + vecD1‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_vecD2, norm_vecD1, real_inner_comm, hc]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw [gammaQ_def, hc, hdir, inner_neg_right]
    ring

/-- The explicit infimum of squared distances between points on `ℓ₀` and `g · ℓ₀`. -/
noncomputable def lineDistSq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ baseAxis, ∃ y ∈ rotateVec g '' baseAxis, r = dist x y ^ 2}

theorem lineDistSq_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    lineDistSq g =
      sInf {r : ℝ | ∃ x ∈ baseAxis, ∃ y ∈ rotateVec g '' baseAxis, r = dist x y ^ 2} := by
  rw [lineDistSq]

private lemma line_point_sub_eq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t₁ t₂ : ℝ) :
    (2 • u₀ + t₁ • v₀) - rotateVec g (2 • u₀ + t₂ • v₀) =
      -(vecW g - (t₁ • vecD1 + (-t₂) • vecD2 g)) := by
  have h2u : (2 : ℕ) • u₀ = (2 : ℝ) • u₀ := by module
  rw [rotateVec_add, rotateVec_smul, h2u, rotateVec_smul, vecW_def, vecA2_def, vecD1_def,
    vecD2_def]
  module

/-- Lemma `lem:distQ` (case `N₂ > 0`): lower bound and attainment for squared distance between
`ℓ₀` and `g · ℓ₀`. -/
theorem dist_sq_ge_and_attained_of_normSqN2_pos (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hpos : 0 < normSqN2 g) :
    (∀ x ∈ baseAxis, ∀ y ∈ rotateVec g '' baseAxis,
      ‖vecW g‖ ^ 2 - gammaQ g / normSqN2 g ≤ dist x y ^ 2) ∧
    (∃ x ∈ baseAxis, ∃ y ∈ rotateVec g '' baseAxis,
      dist x y ^ 2 = ‖vecW g‖ ^ 2 - gammaQ g / normSqN2 g) := by
  set c := ⟪vecD1, vecD2 g⟫
  set b₁ := ⟪vecW g, vecD1⟫
  set b₂ := ⟪vecW g, vecD2 g⟫
  set s := (b₁ - c * b₂) / normSqN2 g
  set t := (b₂ - c * b₁) / normSqN2 g
  set wbar := s • vecD1 + t • vecD2 g
  have hN2 : normSqN2 g = 1 - c ^ 2 := normSqN2_eq_one_sub_sq g
  have hd11 : ⟪vecD1, vecD1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_vecD1, one_pow]
  have hd22 : ⟪vecD2 g, vecD2 g⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_vecD2, one_pow]
  have hd21 : ⟪vecD2 g, vecD1⟫ = c := real_inner_comm _ _
  have horth1 : ⟪vecW g - wbar, vecD1⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hd11, hd21]
    have hne : normSqN2 g ≠ 0 := hpos.ne'
    have hcalc : s * 1 + t * c = b₁ := by
      simp only [s, t]
      field_simp [hne]
      rw [hN2]; ring
    linarith
  have horth2 : ⟪vecW g - wbar, vecD2 g⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hd22]
    have hne : normSqN2 g ≠ 0 := hpos.ne'
    have hcalc : s * c + t * 1 = b₂ := by
      simp only [s, t]
      field_simp [hne]
      rw [hN2]; ring
    linarith
  have hproj : ‖wbar‖ ^ 2 = gammaQ g / normSqN2 g :=
    projQ_norm_sq_div g hpos ⟨s, t, rfl⟩ horth1 horth2
  have hperp_wbar : ⟪vecW g - wbar, wbar⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, horth1, horth2]
    ring
  have hpyth_base : ‖vecW g - wbar‖ ^ 2 = ‖vecW g‖ ^ 2 - gammaQ g / normSqN2 g := by
    have hsum : vecW g = (vecW g - wbar) + wbar := by abel
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2) hsum
    rw [norm_add_sq_real, hperp_wbar] at h
    linarith [hproj]
  constructor
  · intro x hx y hy
    rw [baseAxis_def, mem_lineAt_iff] at hx
    rcases hx with ⟨t₁, rfl⟩
    rcases hy with ⟨z, hz, rfl⟩
    rw [baseAxis_def, mem_lineAt_iff] at hz
    rcases hz with ⟨t₂, rfl⟩
    rw [dist_eq_norm, line_point_sub_eq, norm_neg]
    set u := t₁ • vecD1 + (-t₂) • vecD2 g
    have hde : vecW g - u = (vecW g - wbar) + (wbar - u) := by abel
    have horth_u : ⟪vecW g - wbar, wbar - u⟫ = 0 := by
      rw [inner_sub_right, hperp_wbar, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, horth1, horth2]
      ring
    rw [hde, norm_add_sq_real, horth_u, mul_zero, add_zero, hpyth_base]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine ⟨2 • u₀ + s • v₀, ?_, rotateVec g (2 • u₀ + (-t) • v₀), ?_, ?_⟩
    · rw [baseAxis_def, mem_lineAt_iff]; exact ⟨s, rfl⟩
    · exact ⟨2 • u₀ + (-t) • v₀, by rw [baseAxis_def, mem_lineAt_iff]; exact ⟨-t, rfl⟩, rfl⟩
    · rw [dist_eq_norm, line_point_sub_eq, norm_neg, neg_neg]
      exact hpyth_base

/-- Lemma `lem:distQ` (case `N₂ = 0`): lower bound and attainment for squared distance between
parallel lines `ℓ₀` and `g · ℓ₀`. -/
theorem dist_sq_ge_and_attained_of_normSqN2_eq_zero (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h0 : normSqN2 g = 0) :
    (∀ x ∈ baseAxis, ∀ y ∈ rotateVec g '' baseAxis, u1Sq g ≤ dist x y ^ 2) ∧
    (∃ x ∈ baseAxis, ∃ y ∈ rotateVec g '' baseAxis, dist x y ^ 2 = u1Sq g) := by
  have hc2 : ⟪vecD1, vecD2 g⟫ ^ 2 = 1 := by
    have := normSqN2_eq_one_sub_sq g
    linarith
  have hdir : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ vecD2 g = ε • vecD1 := by
    rcases sq_eq_one_iff.mp hc2 with hc | hc
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_smul]
      have hsq : ‖vecD2 g - vecD1‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_vecD2, norm_vecD1, real_inner_comm, hc]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [neg_one_smul]
      have hsq : ‖vecD2 g + vecD1‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_vecD2, norm_vecD1, real_inner_comm, hc]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rcases hdir with ⟨ε, hε, hvec⟩
  have hwd1 : ⟪vecW g, vecD1⟫ = 0 := by
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hd1_eq : vecD1 = ε • vecD2 g := by rw [hvec, smul_smul, ← sq, hε2, one_smul]
    rw [vecW_def, vecA2_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : ⟪u₀, vecD1⟫ = 0 := by rw [vecD1_def, inner_u₀_v₀]
    have h2 : ⟪rotateVec g u₀, vecD1⟫ = 0 := by
      rw [hd1_eq, real_inner_smul_right, vecD2_def, inner_rotateVec, inner_u₀_v₀, mul_zero]
    rw [h1, h2]; ring
  have hu1 : u1Sq g = ‖vecW g‖ ^ 2 := by rw [u1Sq_def, hwd1]; ring
  constructor
  · intro x hx y hy
    rw [baseAxis_def, mem_lineAt_iff] at hx
    rcases hx with ⟨t₁, rfl⟩
    rcases hy with ⟨z, hz, rfl⟩
    rw [baseAxis_def, mem_lineAt_iff] at hz
    rcases hz with ⟨t₂, rfl⟩
    rw [dist_eq_norm, line_point_sub_eq, norm_neg, hvec, smul_smul, ← add_smul,
      norm_sub_sq_real, real_inner_smul_right, hwd1, mul_zero, mul_zero, sub_zero, hu1]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine ⟨2 • u₀, ?_, rotateVec g (2 • u₀), ?_, ?_⟩
    · rw [baseAxis_def, mem_lineAt_iff]; exact ⟨0, by simp⟩
    · exact ⟨2 • u₀, by rw [baseAxis_def, mem_lineAt_iff]; exact ⟨0, by simp⟩, rfl⟩
    · have h0' : (2 • u₀ : EuclideanSpace ℝ (Fin 3)) = 2 • u₀ + (0 : ℝ) • v₀ := by simp
      rw [dist_eq_norm, h0', line_point_sub_eq, norm_neg]
      simp [hu1]

/-- Lemma `lem:distQ`: exact piecewise formula for `dist²(ℓ₀, g · ℓ₀)`. -/
theorem lineDistSq_eq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    lineDistSq g =
      if 0 < normSqN2 g then ‖vecW g‖ ^ 2 - gammaQ g / normSqN2 g else u1Sq g := by
  rw [lineDistSq_def]
  split_ifs with hpos
  · obtain ⟨hge, x₀, hx₀, y₀, hy₀, heq⟩ := dist_sq_ge_and_attained_of_normSqN2_pos g hpos
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩ ⟨x₀, hx₀, y₀, hy₀, heq.symm⟩
    · exact le_csInf ⟨_, x₀, hx₀, y₀, hy₀, rfl⟩
        (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hge x hx y hy)
  · have h0 : normSqN2 g = 0 := le_antisymm (not_lt.mp hpos) (normSqN2_nonneg g)
    obtain ⟨hge, x₀, hx₀, y₀, hy₀, heq⟩ := dist_sq_ge_and_attained_of_normSqN2_eq_zero g h0
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩ ⟨x₀, hx₀, y₀, hy₀, heq.symm⟩
    · exact le_csInf ⟨_, x₀, hx₀, y₀, hy₀, rfl⟩
        (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hge x hx y hy)

/-- Theorem `thm:domainQ`: algebraic characterization of the safe zone
`g ∈ safeZone ↔ 0 ≤ qAlg g ∧ 4 ≤ u1Sq g`. -/
theorem mem_safeZone_iff_qAlg_and_u1Sq (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    g ∈ safeZone ↔ 0 ≤ qAlg g ∧ 4 ≤ u1Sq g := by
  have hu1_attained : ∃ x ∈ baseAxis, ∃ y ∈ rotateVec g '' baseAxis, dist x y ^ 2 = u1Sq g := by
    set t₁ := ⟪vecW g, vecD1⟫
    refine ⟨2 • u₀ + t₁ • v₀, by rw [baseAxis_def, mem_lineAt_iff]; exact ⟨t₁, rfl⟩,
      rotateVec g (2 • u₀ + (0 : ℝ) • v₀),
      ⟨2 • u₀ + (0 : ℝ) • v₀, by rw [baseAxis_def, mem_lineAt_iff]; exact ⟨0, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, line_point_sub_eq, norm_neg]
    simp only [neg_zero, zero_smul, add_zero, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, norm_vecD1, mul_one, sq_abs, u1Sq_def, t₁]
    ring
  have hsafe_sq : g ∈ safeZone ↔
      ∀ x ∈ baseAxis, ∀ y ∈ rotateVec g '' baseAxis, 4 ≤ dist x y ^ 2 := by
    rw [mem_safeZone_iff]
    refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
    constructor
    · intro h; nlinarith
    · intro h; nlinarith [dist_nonneg (x := x) (y := y)]
  rw [hsafe_sq]
  rcases lt_or_eq_of_le (normSqN2_nonneg g) with hpos | hzero
  · obtain ⟨hge, x₀, hx₀, y₀, hy₀, heq⟩ := dist_sq_ge_and_attained_of_normSqN2_pos g hpos
    have hiff_q : 4 ≤ ‖vecW g‖ ^ 2 - gammaQ g / normSqN2 g ↔ 0 ≤ qAlg g := by
      rw [qAlg_def]
      constructor
      · intro h
        have h1 : gammaQ g / normSqN2 g ≤ ‖vecW g‖ ^ 2 - 4 := by linarith
        have h2 := (div_le_iff₀ hpos).mp h1
        linarith
      · intro h
        have h1 : gammaQ g ≤ (‖vecW g‖ ^ 2 - 4) * normSqN2 g := by linarith
        have h2 := (div_le_iff₀ hpos).mpr h1
        linarith
    constructor
    · intro h
      refine ⟨hiff_q.mp ?_, ?_⟩
      · rw [← heq]; exact h x₀ hx₀ y₀ hy₀
      · rcases hu1_attained with ⟨x₁, hx₁, y₁, hy₁, heq₁⟩
        rw [← heq₁]; exact h x₁ hx₁ y₁ hy₁
    · rintro ⟨hq, _⟩ x hx y hy
      exact le_trans (hiff_q.mpr hq) (hge x hx y hy)
  · have h0 : normSqN2 g = 0 := hzero.symm
    have hgam : gammaQ g = 0 := gammaQ_eq_zero_of_normSqN2_eq_zero g h0
    have hq0 : qAlg g = 0 := by rw [qAlg_def, h0, hgam]; ring
    obtain ⟨hge, x₀, hx₀, y₀, hy₀, heq⟩ := dist_sq_ge_and_attained_of_normSqN2_eq_zero g h0
    constructor
    · intro h
      refine ⟨by rw [hq0], ?_⟩
      rw [← heq]; exact h x₀ hx₀ y₀ hy₀
    · rintro ⟨_, hu1⟩ x hx y hy
      exact le_trans hu1 (hge x hx y hy)

end Papers.arxiv_2607_24691

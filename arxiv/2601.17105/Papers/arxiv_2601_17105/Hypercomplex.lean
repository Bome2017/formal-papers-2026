module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "A Lorentzian
   SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields", arXiv:2601.17105
   (v1), https://arxiv.org/abs/2601.17105. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.Algebra.Quaternion.Biquaternion
public import TauCeti.Algebra.CayleyDickson.Quaternion
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Algebra.Quaternion.MulMatrix
public import TauCeti.Algebra.Quaternion.SquareSplit
public import TauCeti.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hypercomplex Algebras, `SU(3)` Realization, and Dirac/Twisted Derivations

This module formalizes Section 2 of Jean-Pierre Magnot, *"A Lorentzian SU(3)-covariant
noncommutative KP hierarchy and hypercomplex gauge fields"* (`arXiv:2601.17105v1`), establishing
the algebraic and geometric building blocks on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

1. **Quaternions and Lorentzian twists (`Section 2.1`)**:
   - Real quaternion norm `q * star q = q.normSq`, unit quaternions `unitary ℍ[ℝ]` isomorphic to
     `Matrix.specialUnitaryGroup (Fin 2) ℂ` (`Quaternion.unitaryEquivSpecialUnitaryGroup`), and
     left multiplication matrix `Algebra.leftMulMatrix_quaternion`.
   - The Minkowski signature matrix `minkowskiMatrix = diag(1, -1, -1, -1)`, the Lorentzian
     twisted left multiplication matrix `twistedLeftMulMatrix q = q.re • 1 - M * L(v)`
     (`\eqref{eq:twisted-L}`), its determinant formula
     `(q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2) * q.normSq`, and the induced unital
     nonassociative `ℝ`-bilinear twisted product `twistedMul`.
   - Biquaternion splitting `biquaternionEquivMatrixTwo : ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`
     via `TauCeti.QuaternionAlgebra.secondSquareEquivMatrix` and scalar extension
     `ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`.
2. **Real octonions `𝕆 ≅ ℂ ⊕ ℂ³` and `G₂`-stabilizer `SU(3)` (`Section 2.2`)**:
   - `OctonionReal := TauCeti.DivisionOctonionReal` (`CayleyDickson ℍ[ℝ]`), imaginary unit
     `e7 = ⟨0, 1⟩`, complex embedding `complexToOctonion : ℂ →ₗ[ℝ] OctonionReal`, right
     multiplication complex structure `octonionRightMulE7 x = x * e7`, and the `ℝ`-linear
     decomposition `octonionEquivComplexAddVec : OctonionReal ≃ₗ[ℝ] ℂ × (Fin 3 → ℂ)` with its
     explicit Hermitian and cross-product multiplication formula.
   - The stabilizer subgroup `OctonionE7Stabilizer` of `e7` in `Aut_ℝ(𝕆)` and its explicit group
     isomorphism
     `octonionE7StabilizerEquivSU3 : OctonionE7Stabilizer ≃* Matrix.specialUnitaryGroup (Fin 3) ℂ`.
3. **Spinorial-color tensor product `*`-algebra and Dirac/twisted derivations
   (`Sections 2.3–2.4`)**:
   - Tensor product `*`-algebra `SpinColorAlg ASpin ACol := ASpin ⊗[ℂ] ACol` with inner unitary
     conjugation actions `spinColorUnitaryAction` and `su3ColorAction`.
   - `DiracTypeDerivation` (`Definition 2.1`) and `TwistedDerivation` (`Definition 2.2`), with
     regular and inner constructions.

## Main declarations

* `minkowskiMatrix`, `twistedLeftMulMatrix`, `twistedLeftMulMatrix_eq_matrix`,
  `det_twistedLeftMulMatrix`, `twistedMul`, `twistedMulBilin`, `twistedMul_not_assoc`,
  `biquaternionEquivMatrixTwo`, `baseChangeQuaternionEquivMatrixTwo`
* `OctonionReal`, `e7`, `complexToOctonion`, `octonionRightMulE7`,
  `octonionEquivComplexAddVec`, `octonionEquivComplexAddVec_mul`,
  `OctonionE7Stabilizer`, `octonionE7StabilizerEquivSU3`
* `SpinColorAlg`, `unitaryConjStarAlgHom`, `spinColorUnitaryAction`, `su3ColorAction`,
  `DiracTypeDerivation`, `TwistedDerivation`

## Source correspondence

* `main_1_.tex` (lines 129–337, Section 2):
  - Section 2.1 (`\eqref{eq:twisted-L}`): `minkowskiMatrix`, `twistedLeftMulMatrix`,
    `twistedLeftMulMatrix_eq_matrix`, `det_twistedLeftMulMatrix`, `twistedMul`,
    `biquaternionEquivMatrixTwo`.
  - Section 2.2: `OctonionReal`, `e7`, `complexToOctonion`, `octonionRightMulE7`,
    `octonionEquivComplexAddVec`, `octonionEquivComplexAddVec_mul`, `OctonionE7Stabilizer`,
    `octonionE7StabilizerEquivSU3`.
  - Section 2.3: `SpinColorAlg`, `spinColorUnitaryAction`, `su3ColorAction`.
  - Section 2.4 (Definition 2.1, Definition 2.2): `DiracTypeDerivation`, `TwistedDerivation`.

## Formalization Notes

None for Section 2 (`det_twistedLeftMulMatrix` records the exact determinant
`(a^2 - b^2 - c^2 - d^2)(a^2 + b^2 + c^2 + d^2)` of the twisted matrix `T(q)` in
`\eqref{eq:twisted-L}`).
-/

public section

open scoped Matrix Quaternion TensorProduct

namespace Papers.arxiv_2601_17105

/-! ### 1. Quaternions, Lorentzian Twists, and Biquaternions (`Section 2.1`) -/

section Quaternions

/-- The product of a real quaternion `q` with its conjugate `star q` equals its reduced norm
`q.normSq = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2`. -/
theorem quaternion_mul_star_eq_normSq (q : ℍ[ℝ]) :
    q * star q = ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star]
  congr 1
  rw [Quaternion.normSq_def']

/-- Unit real quaternions `unitary ℍ[ℝ]` have reduced norm `1` and are isomorphic as a group to
`Matrix.specialUnitaryGroup (Fin 2) ℂ` via `Quaternion.unitaryEquivSpecialUnitaryGroup`. -/
theorem normSq_eq_one_of_mem_unitary {q : ℍ[ℝ]} (hq : q ∈ unitary ℍ[ℝ]) : q.normSq = 1 :=
  (Quaternion.mem_unitary_iff_normSq_eq_one q).mp hq

/-- The determinant of the `4 × 4` real left-multiplication matrix `L(q)` of a quaternion `q` is
`q.normSq ^ 2`. -/
theorem det_leftMulMatrix_quaternion (q : ℍ[ℝ]) :
    (Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) q).det =
      q.normSq ^ 2 := by
  rw [← Algebra.toMatrix_lmul_eq, LinearMap.det_toMatrix, Quaternion.det_mulLeft]

/-- The Minkowski metric matrix `M = diag(1, -1, -1, -1)` of Lorentzian signature `(1, 3)`. -/
def minkowskiMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

/-- Squaring the Minkowski matrix yields the `4 × 4` identity matrix. -/
@[simp]
theorem minkowskiMatrix_mul_self : minkowskiMatrix * minkowskiMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- The Minkowski matrix is symmetric. -/
@[simp]
theorem minkowskiMatrix_transpose : minkowskiMatrixᵀ = minkowskiMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMatrix]

/-- The determinant of the Minkowski matrix `diag(1, -1, -1, -1)` is `-1`. -/
@[simp]
theorem det_minkowskiMatrix : minkowskiMatrix.det = -1 := by
  simp [minkowskiMatrix, Matrix.det_diagonal, Fin.prod_univ_four]

/-- The Lorentzian twisted left multiplication matrix
`T(q) = diag(a, a, a, a) - M L(v)` (`\eqref{eq:twisted-L}`), where `a = q.re` and
`v = q - (q.re : ℍ[ℝ])`. -/
noncomputable def twistedLeftMulMatrix (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  q.re • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
    minkowskiMatrix *
      Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) (q - (q.re : ℍ[ℝ]))

/-- Explicit `4 × 4` matrix form of `twistedLeftMulMatrix q` for `q = a + b i + c j + d k`. -/
theorem twistedLeftMulMatrix_eq_matrix (q : ℍ[ℝ]) :
    twistedLeftMulMatrix q =
      !![q.re, q.imI, q.imJ, q.imK;
         q.imI, q.re, -q.imK, q.imJ;
         q.imJ, q.imK, q.re, -q.imI;
         q.imK, -q.imJ, q.imI, q.re] := by
  rw [twistedLeftMulMatrix, Algebra.leftMulMatrix_quaternion]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- The determinant of `twistedLeftMulMatrix q` factors as the Lorentzian quadratic form
`a ^ 2 - b ^ 2 - c ^ 2 - d ^ 2` times the Euclidean quaternion norm `q.normSq`. -/
theorem det_twistedLeftMulMatrix (q : ℍ[ℝ]) :
    (twistedLeftMulMatrix q).det =
      (q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2) * q.normSq := by
  rw [twistedLeftMulMatrix_eq_matrix]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Quaternion.normSq_def']
  ring

/-- The Lorentzian twisted product on `ℍ[ℝ]`, defined so that left multiplication by `q` in the
basis `(1, i, j, k)` is represented by `twistedLeftMulMatrix q`. -/
def twistedMul (q x : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨q.re * x.re + q.imI * x.imI + q.imJ * x.imJ + q.imK * x.imK,
   q.re * x.imI + q.imI * x.re + q.imJ * x.imK - q.imK * x.imJ,
   q.re * x.imJ - q.imI * x.imK + q.imJ * x.re + q.imK * x.imI,
   q.re * x.imK + q.imI * x.imJ - q.imJ * x.imI + q.imK * x.re⟩

/-- The `ℝ`-bilinear map associated to `twistedMul`. -/
def twistedMulBilin : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun q :=
    { toFun := twistedMul q
      map_add' := fun x y ↦ by
        ext <;>
          simp only [twistedMul, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add] <;>
          ring
      map_smul' := fun r x ↦ by
        ext <;>
          simp only [twistedMul, RingHom.id_apply, smul_eq_mul, QuaternionAlgebra.re_smul,
            QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
            QuaternionAlgebra.imK_smul] <;>
          ring }
  map_add' p q := LinearMap.ext fun x ↦ by
    ext <;>
      simp only [twistedMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add] <;>
      ring
  map_smul' r p := LinearMap.ext fun x ↦ by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp only [twistedMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        RingHom.id_apply, smul_eq_mul, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul] <;>
      ring

/-- In the standard quaternion basis `(1, i, j, k)`, left multiplication by `q` under `twistedMul`
has coordinate matrix `twistedLeftMulMatrix q`. -/
theorem repr_twistedMul (q x : ℍ[ℝ]) :
    (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr (twistedMul q x) =
      (twistedLeftMulMatrix q).mulVec
        ((QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr x) := by
  rw [twistedLeftMulMatrix_eq_matrix]
  ext idx
  fin_cases idx
  · simp [twistedMul, QuaternionAlgebra.coe_basisOneIJK_repr, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  · simp [twistedMul, QuaternionAlgebra.coe_basisOneIJK_repr, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    ring
  · simp [twistedMul, QuaternionAlgebra.coe_basisOneIJK_repr, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    ring
  · simp [twistedMul, QuaternionAlgebra.coe_basisOneIJK_repr, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    ring

/-- Left unit identity `twistedMul 1 x = x`. -/
@[simp]
theorem twistedMul_one_left (x : ℍ[ℝ]) : twistedMul 1 x = x := by
  ext <;> simp [twistedMul]

/-- Right unit identity `twistedMul q 1 = q`. -/
@[simp]
theorem twistedMul_one_right (q : ℍ[ℝ]) : twistedMul q 1 = q := by
  ext <;> simp [twistedMul]

/-- Under the Lorentzian twist, the imaginary unit `i` squares to `+1`. -/
@[simp]
theorem twistedMul_basisI_self :
    twistedMul (Quaternion.basisI ℝ) (Quaternion.basisI ℝ) = 1 := by
  ext <;> simp [twistedMul]

/-- Under the Lorentzian twist, the imaginary unit `j` squares to `+1`. -/
@[simp]
theorem twistedMul_basisJ_self :
    twistedMul (Quaternion.basisJ ℝ) (Quaternion.basisJ ℝ) = 1 := by
  ext <;> simp [twistedMul]

/-- Under the Lorentzian twist, the imaginary unit `k` squares to `+1`. -/
@[simp]
theorem twistedMul_basisK_self :
    twistedMul (Quaternion.basisK ℝ) (Quaternion.basisK ℝ) = 1 := by
  ext <;> simp [twistedMul]

/-- Under the Lorentzian twist, `twistedMul i j = k`. -/
@[simp]
theorem twistedMul_basisI_basisJ :
    twistedMul (Quaternion.basisI ℝ) (Quaternion.basisJ ℝ) = Quaternion.basisK ℝ := by
  ext <;> simp [twistedMul]

/-- The Lorentzian twisted quaternion product is nonassociative:
`(i *_{tw} i) *_{tw} j = j ≠ -j = i *_{tw} (i *_{tw} j)`. -/
theorem twistedMul_not_assoc :
    ∃ p q r : ℍ[ℝ], twistedMul (twistedMul p q) r ≠ twistedMul p (twistedMul q r) := by
  refine ⟨Quaternion.basisI ℝ, Quaternion.basisI ℝ, Quaternion.basisJ ℝ, fun h ↦ ?_⟩
  have h' := congrArg QuaternionAlgebra.imJ h
  simp [twistedMul] at h'
  norm_num at h'

private noncomputable def negOneUnitComplex : ℂˣ :=
  ⟨-1, -1, by norm_num, by norm_num⟩

private noncomputable def iUnitComplex : ℂˣ :=
  ⟨Complex.I, -Complex.I, by simp, by simp⟩

private noncomputable def castBiquatToSquare :
    ℍ[ℂ] ≃ₐ[ℂ] ℍ[ℂ, (negOneUnitComplex : ℂ), (iUnitComplex : ℂ) ^ 2] where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  invFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by
    have ha : (negOneUnitComplex : ℂ) = -1 := rfl
    have hb : (iUnitComplex : ℂ) ^ 2 = -1 := Complex.I_sq
    ext <;> simp [ha, hb] <;> ring
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma castBiquatToSquare_re (q : ℍ[ℂ]) : (castBiquatToSquare q).re = q.re := (rfl)
private lemma castBiquatToSquare_imI (q : ℍ[ℂ]) : (castBiquatToSquare q).imI = q.imI := (rfl)
private lemma castBiquatToSquare_imJ (q : ℍ[ℂ]) : (castBiquatToSquare q).imJ = q.imJ := (rfl)
private lemma castBiquatToSquare_imK (q : ℍ[ℂ]) : (castBiquatToSquare q).imK = q.imK := (rfl)

/-- Explicit `ℂ`-algebra isomorphism `ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` obtained by splitting
the quaternion symbol `(-1, -1) = (-1, I ^ 2)` via
`TauCeti.QuaternionAlgebra.secondSquareEquivMatrix`. -/
noncomputable def biquaternionEquivMatrixTwo : ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  castBiquatToSquare.trans
    (TauCeti.QuaternionAlgebra.secondSquareEquivMatrix negOneUnitComplex iUnitComplex)

/-- Entrywise formula for `biquaternionEquivMatrixTwo`. -/
@[simp]
theorem biquaternionEquivMatrixTwo_apply (q : ℍ[ℂ]) :
    biquaternionEquivMatrixTwo q =
      !![q.re + Complex.I * q.imJ, -q.imI + Complex.I * q.imK;
         q.imI + Complex.I * q.imK, q.re - Complex.I * q.imJ] := by
  change TauCeti.QuaternionAlgebra.secondSquareEquivMatrix negOneUnitComplex iUnitComplex
    (castBiquatToSquare q) = _
  rw [TauCeti.QuaternionAlgebra.secondSquareEquivMatrix_apply]
  ext a b
  fin_cases a <;> fin_cases b
  · rw [castBiquatToSquare_re, castBiquatToSquare_imJ]
    simp [negOneUnitComplex, iUnitComplex]
  · rw [castBiquatToSquare_imI, castBiquatToSquare_imK]
    simp [negOneUnitComplex, iUnitComplex]
  · rw [castBiquatToSquare_imI, castBiquatToSquare_imK]
    simp [negOneUnitComplex, iUnitComplex]
  · rw [castBiquatToSquare_re, castBiquatToSquare_imJ]
    simp [negOneUnitComplex, iUnitComplex]

/-- Inverse coordinate recovery for `biquaternionEquivMatrixTwo`. -/
@[simp]
theorem biquaternionEquivMatrixTwo_symm_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    biquaternionEquivMatrixTwo.symm M =
      ⟨⅟(2 : ℂ) * (M 0 0 + M 1 1),
       ⅟(2 : ℂ) * (-M 0 1 + M 1 0),
       ⅟(2 : ℂ) * ((-Complex.I) * (M 0 0 - M 1 1)),
       ⅟(2 : ℂ) * ((-Complex.I) * (M 1 0 + M 0 1))⟩ := by
  apply biquaternionEquivMatrixTwo.injective
  rw [AlgEquiv.apply_symm_apply, biquaternionEquivMatrixTwo_apply]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.of_apply, invOf_eq_inv]; ring_nf; simp [Complex.I_sq]; ring)

/-- Combined `ℂ`-algebra isomorphism `ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def baseChangeQuaternionEquivMatrixTwo :
    ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Quaternion.baseChangeRealComplex.trans biquaternionEquivMatrixTwo

end Quaternions

/-! ### 2. Real Octonions `𝕆 ≅ ℂ ⊕ ℂ³` and `G₂`-Stabilizer `SU(3)` (`Section 2.2`) -/

section Octonions

/-- The real octonion algebra `𝕆`, realized as the Cayley–Dickson double `CayleyDickson ℍ[ℝ]`. -/
abbrev OctonionReal : Type := TauCeti.DivisionOctonionReal

/-- The distinguished imaginary octonion unit `e₇ = ⟨0, 1⟩ ∈ 𝕆`. -/
def e7 : OctonionReal := ⟨0, 1⟩

/-- The imaginary octonion unit `e₇` satisfies `e₇ * e₇ = -1`. -/
@[simp]
theorem e7_mul_self : e7 * e7 = -1 := by
  ext <;> simp [e7]

/-- Conjugation negates `e₇`: `star e₇ = -e₇`. -/
@[simp]
theorem star_e7 : star e7 = -e7 := by
  ext <;> simp [e7]

/-- The octonion norm squared of `e₇` is `1`. -/
@[simp]
theorem normSq_e7 : TauCeti.CayleyDickson.normSq e7 = 1 := by
  simp [TauCeti.CayleyDickson.normSq_def, e7]

/-- Canonical `ℝ`-linear embedding `ℂ →ₗ[ℝ] 𝕆` identifying `ℂ` with `Span_ℝ(1, e₇)`. -/
def complexToOctonion : ℂ →ₗ[ℝ] OctonionReal where
  toFun z := ⟨(z.re : ℍ[ℝ]), (z.im : ℍ[ℝ])⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- `complexToOctonion` preserves the multiplicative unit `1`. -/
@[simp]
theorem complexToOctonion_one : complexToOctonion 1 = 1 := by
  ext <;> simp [complexToOctonion]

/-- `complexToOctonion` preserves multiplication (`ℂ` embeds as a subalgebra of `𝕆`). -/
@[simp]
theorem complexToOctonion_mul (z w : ℂ) :
    complexToOctonion (z * w) = complexToOctonion z * complexToOctonion w := by
  refine TauCeti.CayleyDickson.ext
    (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) (QuaternionAlgebra.ext ?_ ?_ ?_ ?_)
  · simp [complexToOctonion]; ring
  · simp [complexToOctonion]
  · simp [complexToOctonion]
  · simp [complexToOctonion]
  · simp [complexToOctonion]; ring
  · simp [complexToOctonion]
  · simp [complexToOctonion]
  · simp [complexToOctonion]

/-- `complexToOctonion` maps `Complex.I` to `e₇`. -/
@[simp]
theorem complexToOctonion_I : complexToOctonion Complex.I = e7 := by
  ext <;> simp [complexToOctonion, e7]

/-- `complexToOctonion` is injective. -/
theorem complexToOctonion_injective : Function.Injective complexToOctonion := by
  intro z w h
  have hre : z.re = w.re := by simpa [complexToOctonion] using congrArg (fun x ↦ x.fst.re) h
  have him : z.im = w.im := by simpa [complexToOctonion] using congrArg (fun x ↦ x.snd.re) h
  exact Complex.ext hre him

/-- Right multiplication `J(x) = x * e₇` defining the complex structure on `𝕆` and on `V ≅ ℂ³`. -/
def octonionRightMulE7 : OctonionReal →ₗ[ℝ] OctonionReal where
  toFun x := x * e7
  map_add' x y := add_mul x y e7
  map_smul' r x := smul_mul_assoc r x e7

/-- Evaluation of `octonionRightMulE7`. -/
@[simp]
theorem octonionRightMulE7_apply (x : OctonionReal) : octonionRightMulE7 x = x * e7 := (rfl)

/-- Applying `octonionRightMulE7` twice gives `-Id`: `(x * e₇) * e₇ = -x`. -/
theorem octonionRightMulE7_comp_self (x : OctonionReal) :
    octonionRightMulE7 (octonionRightMulE7 x) = -x := by
  rw [octonionRightMulE7_apply, octonionRightMulE7_apply, TauCeti.CayleyDickson.right_alternative,
    e7_mul_self, mul_neg_one]

/-- The `ℝ`-linear decomposition `𝕆 ≃ₗ[ℝ] ℂ × (Fin 3 → ℂ)` (`𝕆 ≅ ℂ ⊕ ℂ³`) induced by `1, e₇`
and the three quaternionic imaginary directions. -/
def octonionEquivComplexAddVec : OctonionReal ≃ₗ[ℝ] ℂ × (Fin 3 → ℂ) where
  toFun x :=
    (⟨x.fst.re, x.snd.re⟩,
     ![⟨x.fst.imI, x.snd.imI⟩, ⟨x.fst.imJ, x.snd.imJ⟩, ⟨x.fst.imK, x.snd.imK⟩])
  invFun p :=
    ⟨⟨p.1.re, (p.2 0).re, (p.2 1).re, (p.2 2).re⟩,
     ⟨p.1.im, (p.2 0).im, (p.2 1).im, (p.2 2).im⟩⟩
  map_add' _ _ := Prod.ext rfl (funext fun idx ↦ by fin_cases idx <;> rfl)
  map_smul' _ _ :=
    Prod.ext (by simp [Complex.ext_iff])
      (funext fun idx ↦ by fin_cases idx <;> simp [Complex.ext_iff])
  left_inv x := by ext <;> rfl
  right_inv p := Prod.ext rfl (funext fun idx ↦ by fin_cases idx <;> rfl)

/-- Forward coordinate formula for `octonionEquivComplexAddVec`. -/
@[simp]
theorem octonionEquivComplexAddVec_apply (x : OctonionReal) :
    octonionEquivComplexAddVec x =
      (⟨x.fst.re, x.snd.re⟩,
       ![⟨x.fst.imI, x.snd.imI⟩, ⟨x.fst.imJ, x.snd.imJ⟩, ⟨x.fst.imK, x.snd.imK⟩]) := (rfl)

/-- Inverse coordinate formula for `octonionEquivComplexAddVec`. -/
@[simp]
theorem octonionEquivComplexAddVec_symm_apply (p : ℂ × (Fin 3 → ℂ)) :
    octonionEquivComplexAddVec.symm p =
      ⟨⟨p.1.re, (p.2 0).re, (p.2 1).re, (p.2 2).re⟩,
       ⟨p.1.im, (p.2 0).im, (p.2 1).im, (p.2 2).im⟩⟩ := (rfl)

/-- `octonionEquivComplexAddVec` maps `complexToOctonion z` to `(z, 0)`. -/
theorem octonionEquivComplexAddVec_complexToOctonion (z : ℂ) :
    octonionEquivComplexAddVec (complexToOctonion z) = (z, 0) :=
  Prod.ext (by simp [complexToOctonion, octonionEquivComplexAddVec_apply])
    (funext fun idx ↦ by
      fin_cases idx <;> simp [complexToOctonion, octonionEquivComplexAddVec_apply, Complex.ext_iff])

/-- `octonionEquivComplexAddVec` intertwines right multiplication `x ↦ x * e₇` with complex
scalar multiplication `(z, v) ↦ (z * I, I • v)` on `ℂ × (Fin 3 → ℂ)`. -/
theorem octonionEquivComplexAddVec_rightMulE7 (x : OctonionReal) :
    octonionEquivComplexAddVec (octonionRightMulE7 x) =
      ((octonionEquivComplexAddVec x).1 * Complex.I,
       Complex.I • (octonionEquivComplexAddVec x).2) := by
  refine Prod.ext ?_ (funext fun idx ↦ ?_)
  · simp [e7, Complex.ext_iff]
  · fin_cases idx <;> simp [e7, Complex.ext_iff]

/-- Under `octonionEquivComplexAddVec`, octonion conjugation corresponds to
`(z, v) ↦ (star z, -v)`. -/
theorem octonionEquivComplexAddVec_star (x : OctonionReal) :
    octonionEquivComplexAddVec (star x) =
      (star (octonionEquivComplexAddVec x).1, -(octonionEquivComplexAddVec x).2) := by
  refine Prod.ext ?_ (funext fun idx ↦ ?_)
  · simp [Complex.ext_iff]
  · fin_cases idx <;> simp [Complex.ext_iff]

/-- Explicit octonion multiplication formula in `ℂ × (Fin 3 → ℂ)` coordinates (`𝕆 ≅ ℂ ⊕ ℂ³`). -/
theorem octonionEquivComplexAddVec_mul (x y : OctonionReal) :
    octonionEquivComplexAddVec (x * y) =
      ((octonionEquivComplexAddVec x).1 * (octonionEquivComplexAddVec y).1 -
        ∑ m : Fin 3,
          star ((octonionEquivComplexAddVec x).2 m) * (octonionEquivComplexAddVec y).2 m,
       star (octonionEquivComplexAddVec x).1 • (octonionEquivComplexAddVec y).2 +
        (octonionEquivComplexAddVec y).1 • (octonionEquivComplexAddVec x).2 +
        fun m ↦
          star (((octonionEquivComplexAddVec x).2 ⨯₃ (octonionEquivComplexAddVec y).2) m)) := by
  refine Prod.ext ?_ (funext fun idx ↦ ?_)
  · simp [Fin.sum_univ_three, Complex.ext_iff]
    constructor <;> ring
  · fin_cases idx <;>
      simp [cross_apply, Matrix.vecHead, Matrix.vecTail, Complex.ext_iff] <;>
      constructor <;> ring

/-- The stabilizer subgroup `H = {φ ∈ Aut_ℝ(𝕆) | φ(e₇) = e₇}` inside `G₂ = Aut_ℝ(𝕆)`. -/
@[ext]
structure OctonionE7Stabilizer : Type where
  /-- The underlying `ℝ`-linear automorphism of `𝕆`. -/
  toLinearEquiv : OctonionReal ≃ₗ[ℝ] OctonionReal
  /-- Preservation of the multiplicative identity `1`. -/
  map_one' : toLinearEquiv 1 = 1
  /-- Multiplicativity on `𝕆`. -/
  map_mul' : ∀ x y : OctonionReal, toLinearEquiv (x * y) = toLinearEquiv x * toLinearEquiv y
  /-- Preservation of the distinguished imaginary unit `e₇`. -/
  map_e7' : toLinearEquiv e7 = e7

namespace OctonionE7Stabilizer

instance : Group OctonionE7Stabilizer where
  one :=
    { toLinearEquiv := LinearEquiv.refl ℝ OctonionReal
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_e7' := rfl }
  mul φ ψ :=
    { toLinearEquiv := ψ.toLinearEquiv.trans φ.toLinearEquiv
      map_one' := by simp [φ.map_one', ψ.map_one']
      map_mul' := fun x y ↦ by simp [φ.map_mul', ψ.map_mul']
      map_e7' := by simp [φ.map_e7', ψ.map_e7'] }
  inv φ :=
    { toLinearEquiv := φ.toLinearEquiv.symm
      map_one' := by rw [LinearEquiv.symm_apply_eq, φ.map_one']
      map_mul' := fun x y ↦ by
        rw [LinearEquiv.symm_apply_eq, φ.map_mul', LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
      map_e7' := by rw [LinearEquiv.symm_apply_eq, φ.map_e7'] }
  mul_assoc _ _ _ := by ext x : 2; rfl
  one_mul _ := by ext x : 2; rfl
  mul_one _ := by ext x : 2; rfl
  inv_mul_cancel φ :=
    OctonionE7Stabilizer.ext (LinearEquiv.ext fun x ↦ LinearEquiv.symm_apply_apply _ x)

@[simp]
lemma mul_toLinearEquiv (φ ψ : OctonionE7Stabilizer) :
    (φ * ψ).toLinearEquiv = ψ.toLinearEquiv.trans φ.toLinearEquiv := (rfl)

end OctonionE7Stabilizer

private lemma su3_hermitian_inner (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) (v₁ v₂ : Fin 3 → ℂ) :
    ∑ m : Fin 3, star ((U.1.mulVec v₁) m) * (U.1.mulVec v₂) m =
      ∑ m : Fin 3, star (v₁ m) * v₂ m := by
  have hU : star U.1 * U.1 = 1 :=
    Unitary.coe_star_mul_self ⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1⟩
  have hentry : ∀ j k : Fin 3,
      ∑ m : Fin 3, star (U.1 m j) * U.1 m k = (1 : Matrix (Fin 3) (Fin 3) ℂ) j k := by
    intro j k
    simpa [Matrix.mul_apply, Matrix.star_apply] using congrFun (congrFun hU j) k
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin 3,
      ∑ m : Fin 3, star (U.1 m k) * star (v₁ k) * (U.1 m j * v₂ j) =
        star (v₁ k) * v₂ j * ((1 : Matrix (Fin 3) (Fin 3) ℂ) k j) := by
    intro k
    calc
      ∑ m : Fin 3, star (U.1 m k) * star (v₁ k) * (U.1 m j * v₂ j)
          = star (v₁ k) * v₂ j * ∑ m : Fin 3, star (U.1 m k) * U.1 m j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            ring
      _ = star (v₁ k) * v₂ j * ((1 : Matrix (Fin 3) (Fin 3) ℂ) k j) := by rw [hentry k j]
  refine (Finset.sum_congr rfl fun k _ ↦ hinner k).trans ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hne
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma su3_mulVec_cross (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) (v₁ v₂ : Fin 3 → ℂ) :
    (U.1.mulVec v₁) ⨯₃ (U.1.mulVec v₂) = (U.1.map star).mulVec (v₁ ⨯₃ v₂) := by
  have hadj : star U.1 = U.1.adjugate := Matrix.specialUnitaryGroup.star_eq_adjugate U
  have hstar_entry : ∀ i j : Fin 3, starRingEnd ℂ (U.1 i j) = U.1.adjugate j i := by
    intro i j
    exact congrFun (congrFun hadj j) i
  ext i
  fin_cases i <;>
    simp only [cross_apply, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.mulVec, Matrix.map_apply, dotProduct,
      Fin.sum_univ_three, Complex.star_def, hstar_entry, Matrix.adjugate_fin_three] <;>
    simp only [Fin.reduceFinMk, Fin.succ_zero_eq_one, Function.comp_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring

private noncomputable def su3ToOctonionLinearEquiv
    (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) : OctonionReal ≃ₗ[ℝ] OctonionReal where
  toFun x :=
    octonionEquivComplexAddVec.symm
      ((octonionEquivComplexAddVec x).1, U.1.mulVec (octonionEquivComplexAddVec x).2)
  invFun x :=
    octonionEquivComplexAddVec.symm
      ((octonionEquivComplexAddVec x).1, (star U.1).mulVec (octonionEquivComplexAddVec x).2)
  map_add' x y := by
    apply octonionEquivComplexAddVec.injective
    simp only [LinearEquiv.apply_symm_apply, map_add, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]
    rfl
  map_smul' r x := by
    apply octonionEquivComplexAddVec.injective
    simp only [LinearEquiv.apply_symm_apply, map_smul, Prod.smul_fst, Prod.smul_snd,
      Complex.real_smul, RingHom.id_apply, Matrix.mulVec_smul]
    rfl
  left_inv x := by
    apply octonionEquivComplexAddVec.injective
    have hU : star U.1 * U.1 = 1 :=
      Unitary.coe_star_mul_self ⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1⟩
    simp only [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  right_inv x := by
    apply octonionEquivComplexAddVec.injective
    have hU : U.1 * star U.1 = 1 :=
      Unitary.coe_mul_star_self ⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1⟩
    simp only [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private noncomputable def su3ToOctonionStabilizer
    (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) : OctonionE7Stabilizer where
  toLinearEquiv := su3ToOctonionLinearEquiv U
  map_one' := by
    apply octonionEquivComplexAddVec.injective
    simp [su3ToOctonionLinearEquiv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  map_mul' x y := by
    apply octonionEquivComplexAddVec.injective
    simp only [su3ToOctonionLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [octonionEquivComplexAddVec_mul, octonionEquivComplexAddVec_mul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    generalize octonionEquivComplexAddVec x = px
    generalize octonionEquivComplexAddVec y = py
    refine Prod.ext ?_ (funext fun idx ↦ ?_)
    · exact congrArg (px.1 * py.1 - ·) (su3_hermitian_inner U px.2 py.2).symm
    · have hcross := congrFun (su3_mulVec_cross U px.2 py.2) idx
      have hstar_cross :
          (U.1.mulVec (fun m ↦ star ((px.2 ⨯₃ py.2) m))) idx =
          star (((U.1.mulVec px.2) ⨯₃ (U.1.mulVec py.2)) idx) := by
        rw [hcross]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hstar_cross]
  map_e7' := by
    apply octonionEquivComplexAddVec.injective
    simp [su3ToOctonionLinearEquiv, e7, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma octonionStabilizer_fixes_complex (φ : OctonionE7Stabilizer) (z : ℂ) :
    φ.toLinearEquiv (complexToOctonion z) = complexToOctonion z := by
  have hz : complexToOctonion z = z.re • (1 : OctonionReal) + z.im • e7 := by
    ext <;> simp [complexToOctonion, e7]
  rw [hz, map_add, map_smul, map_smul, φ.map_one', φ.map_e7']

private lemma octonionStabilizer_comm_I (φ : OctonionE7Stabilizer) (x : OctonionReal) :
    octonionEquivComplexAddVec (φ.toLinearEquiv x) =
      let p := octonionEquivComplexAddVec x
      let q :=
        octonionEquivComplexAddVec (φ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, p.2)))
      (p.1 + q.1, q.2) := by
  have hx : x = complexToOctonion (octonionEquivComplexAddVec x).1 +
      octonionEquivComplexAddVec.symm (0, (octonionEquivComplexAddVec x).2) := by
    refine TauCeti.CayleyDickson.ext
      (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
      simp [complexToOctonion, octonionEquivComplexAddVec_apply,
        octonionEquivComplexAddVec_symm_apply]
  conv_lhs => rw [hx]
  rw [map_add, octonionStabilizer_fixes_complex, map_add,
    octonionEquivComplexAddVec_complexToOctonion]
  ext idx <;> simp

private lemma octonionStabilizer_smul_I (φ : OctonionE7Stabilizer) (v : Fin 3 → ℂ) :
    octonionEquivComplexAddVec
      (φ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, Complex.I • v))) =
      ((octonionEquivComplexAddVec
        (φ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, v)))).1 * Complex.I,
       Complex.I • (octonionEquivComplexAddVec
        (φ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, v)))).2) := by
  have hI : octonionEquivComplexAddVec.symm (0, Complex.I • v) =
      octonionRightMulE7 (octonionEquivComplexAddVec.symm (0, v)) := by
    apply octonionEquivComplexAddVec.injective
    rw [octonionEquivComplexAddVec_rightMulE7, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, zero_mul]
  rw [hI, octonionRightMulE7_apply, φ.map_mul', φ.map_e7', ← octonionRightMulE7_apply,
    octonionEquivComplexAddVec_rightMulE7]

private noncomputable def octonionStabilizerComplexLin (φ : OctonionE7Stabilizer) :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v :=
    (octonionEquivComplexAddVec (φ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, v)))).2
  map_add' u v := by
    have huv : (0, u + v) = ((0, u) : ℂ × (Fin 3 → ℂ)) + (0, v) := by simp
    rw [huv, map_add, map_add, map_add, Prod.snd_add]
  map_smul' c v := by
    have hsplit : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have hcv : (0, c • v) =
        c.re • ((0, v) : ℂ × (Fin 3 → ℂ)) +
          c.im • ((0, Complex.I • v) : ℂ × (Fin 3 → ℂ)) :=
      Prod.ext (by simp) (funext fun idx ↦ by
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
          smul_eq_mul]
        have hrhs : c * v idx = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * v idx := by rw [← hsplit]
        rw [hrhs]
        ring)
    rw [hcv]
    simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, octonionStabilizer_smul_I,
      RingHom.id_apply]
    ext idx
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    set z :=
      (octonionEquivComplexAddVec (φ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, v)))).2 idx
    have hrhs : c * z = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * z := by rw [← hsplit]
    rw [hrhs]
    ring

private lemma octonionStabilizer_fst_eq_zero (φ : OctonionE7Stabilizer) (v : Fin 3 → ℂ) :
    (octonionEquivComplexAddVec
      (φ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, v)))).1 = 0 := by
  let f : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦
        (octonionEquivComplexAddVec (φ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, w)))).1
      map_add' := fun u w ↦ by
        have huw : (0, u + w) = ((0, u) : ℂ × (Fin 3 → ℂ)) + (0, w) := by simp
        rw [huw, map_add, map_add, map_add, Prod.fst_add]
      map_smul' := fun c w ↦ by
        have hsplit : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hcw : (0, c • w) =
            c.re • ((0, w) : ℂ × (Fin 3 → ℂ)) +
              c.im • ((0, Complex.I • w) : ℂ × (Fin 3 → ℂ)) :=
          Prod.ext (by simp) (funext fun idx ↦ by
            simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
              Complex.real_smul, smul_eq_mul]
            have hrhs : c * w idx = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * w idx := by
              rw [← hsplit]
            rw [hrhs]
            ring)
        rw [hcw]
        simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, octonionStabilizer_smul_I,
          Complex.real_smul, RingHom.id_apply, smul_eq_mul]
        set z :=
          (octonionEquivComplexAddVec (φ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, w)))).1
        have hrhs : c * z = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * z := by rw [← hsplit]
        rw [hrhs]
        ring }
  change f v = 0
  by_contra hfv
  let w : Fin 3 → ℂ := (f v)⁻¹ • v
  have hfw : f w = 1 := by
    simp [w, map_smul, inv_mul_cancel₀ hfv]
  let y := octonionEquivComplexAddVec.symm (0, w)
  have hy_sq : φ.toLinearEquiv (y * y) = complexToOctonion (-∑ m : Fin 3, star (w m) * w m) := by
    rw [← octonionStabilizer_fixes_complex φ]
    congr 1
    apply octonionEquivComplexAddVec.injective
    rw [octonionEquivComplexAddVec_mul, octonionEquivComplexAddVec_complexToOctonion]
    refine Prod.ext ?_ (funext fun idx ↦ ?_)
    · simp [y, Fin.sum_univ_three, Complex.ext_iff]
    · fin_cases idx <;> simp [y, Matrix.vecHead, Matrix.vecTail, Complex.ext_iff]
  have hφy_sq := congrArg octonionEquivComplexAddVec (φ.map_mul' y y)
  rw [octonionEquivComplexAddVec_mul, hy_sq, octonionEquivComplexAddVec_complexToOctonion] at hφy_sq
  have hφy_fst : (octonionEquivComplexAddVec (φ.toLinearEquiv y)).1 = 1 := hfw
  rw [hφy_fst] at hφy_sq
  have hφy_vec : (octonionEquivComplexAddVec (φ.toLinearEquiv y)).2 = 0 := by
    have hv2 := congrArg Prod.snd hφy_sq
    simp only [star_one, one_smul, cross_self, Pi.zero_apply, star_zero, ← two_smul ℂ] at hv2
    change 0 = (2 : ℂ) • (octonionEquivComplexAddVec (φ.toLinearEquiv y)).2 + 0 at hv2
    rw [add_zero] at hv2
    exact (smul_eq_zero.mp hv2.symm).resolve_left (by norm_num)
  have hf_re := congrArg (fun p : ℂ × (Fin 3 → ℂ) ↦ p.1.re) hφy_sq
  rw [hφy_vec] at hf_re
  simp only [one_mul, Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, sub_zero,
    Complex.one_re, Complex.neg_re, Complex.re_sum, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at hf_re
  have hnonneg : 0 ≤ ∑ x : Fin 3, ((w x).re * (w x).re + (w x).im * (w x).im) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  linarith

private noncomputable def octonionStabilizerMatrix (φ : OctonionE7Stabilizer) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.toMatrix' (octonionStabilizerComplexLin φ)

private lemma octonionStabilizer_apply_eq (φ : OctonionE7Stabilizer) (x : OctonionReal) :
    octonionEquivComplexAddVec (φ.toLinearEquiv x) =
      ((octonionEquivComplexAddVec x).1,
       (octonionStabilizerMatrix φ).mulVec (octonionEquivComplexAddVec x).2) := by
  rw [octonionStabilizer_comm_I φ x]
  simp only [octonionStabilizer_fst_eq_zero φ, add_zero, octonionStabilizerMatrix,
    octonionStabilizerComplexLin, LinearMap.toMatrix'_mulVec, LinearMap.coe_mk, AddHom.coe_mk]

private noncomputable def octonionStabilizerToSU3 (φ : OctonionE7Stabilizer) :
    Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  refine ⟨octonionStabilizerMatrix φ, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext j k
    have hmul := congrArg (fun x ↦ (octonionEquivComplexAddVec x).1)
      (φ.map_mul'
        (octonionEquivComplexAddVec.symm (0, Pi.single j 1))
        (octonionEquivComplexAddVec.symm (0, Pi.single k 1)))
    have harg : (octonionEquivComplexAddVec.symm (0, Pi.single j 1)) *
        (octonionEquivComplexAddVec.symm (0, Pi.single k 1)) =
        complexToOctonion (-∑ m : Fin 3,
          star (Pi.single (M := fun _ ↦ ℂ) j 1 m) *
            Pi.single (M := fun _ ↦ ℂ) k 1 m) +
        octonionEquivComplexAddVec.symm
          (0, fun m ↦ star ((Pi.single (M := fun _ ↦ ℂ) j 1 ⨯₃
            Pi.single (M := fun _ ↦ ℂ) k 1) m)) := by
      apply octonionEquivComplexAddVec.injective
      rw [map_add, octonionEquivComplexAddVec_mul, octonionEquivComplexAddVec_complexToOctonion]
      refine Prod.ext ?_ (funext fun idx ↦ ?_)
      · simp [Fin.sum_univ_three, Complex.ext_iff]
      · fin_cases idx <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail, Complex.ext_iff]
    rw [harg, map_add, octonionStabilizer_fixes_complex, map_add, Prod.fst_add,
      octonionStabilizer_fst_eq_zero, add_zero, octonionEquivComplexAddVec_complexToOctonion,
      octonionEquivComplexAddVec_mul, octonionStabilizer_apply_eq,
      octonionStabilizer_apply_eq] at hmul
    simp only [zero_mul, zero_sub, LinearEquiv.apply_symm_apply, neg_inj,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hmul
    have hsum : ∑ m : Fin 3, star (Pi.single (M := fun _ ↦ ℂ) j 1 m) *
        Pi.single (M := fun _ ↦ ℂ) k 1 m = (1 : Matrix (Fin 3) (Fin 3) ℂ) j k := by
      fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three]
    rw [hsum] at hmul
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.col] using hmul.symm
  · let M := octonionStabilizerMatrix φ
    have hmul := congrArg (fun x ↦ (octonionEquivComplexAddVec x).2)
      (φ.map_mul'
        (octonionEquivComplexAddVec.symm (0, ![1, 0, 0]))
        (octonionEquivComplexAddVec.symm (0, ![0, 1, 0])))
    have hprod01 :
        (octonionEquivComplexAddVec.symm (0, ![1, 0, 0])) *
          (octonionEquivComplexAddVec.symm (0, ![0, 1, 0])) =
          octonionEquivComplexAddVec.symm (0, ![0, 0, 1]) := by
      apply octonionEquivComplexAddVec.injective
      rw [octonionEquivComplexAddVec_mul]
      refine Prod.ext ?_ (funext fun idx ↦ ?_)
      · simp [Fin.sum_univ_three, Complex.ext_iff]
      · fin_cases idx <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail, Complex.ext_iff]
    rw [hprod01, octonionEquivComplexAddVec_mul, octonionStabilizer_apply_eq,
      octonionStabilizer_apply_eq, octonionStabilizer_apply_eq] at hmul
    simp only [zero_smul, star_zero, add_zero, zero_add, LinearEquiv.apply_symm_apply] at hmul
    have hcol2 : ∀ i : Fin 3,
        M i 2 = star (((M.mulVec ![1, 0, 0]) ⨯₃ (M.mulVec ![0, 1, 0])) i) := by
      intro i
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hmul i
    have hunit2 : ∑ i : Fin 3, star (M i 2) * M i 2 = 1 := by
      have hmul' := congrArg (fun x ↦ (octonionEquivComplexAddVec x).1)
        (φ.map_mul'
          (octonionEquivComplexAddVec.symm (0, ![0, 0, 1]))
          (octonionEquivComplexAddVec.symm (0, ![0, 0, 1])))
      have harg2 : (octonionEquivComplexAddVec.symm (0, ![0, 0, 1])) *
          (octonionEquivComplexAddVec.symm (0, ![0, 0, 1])) = complexToOctonion (-1) := by
        apply octonionEquivComplexAddVec.injective
        rw [octonionEquivComplexAddVec_mul, octonionEquivComplexAddVec_complexToOctonion]
        refine Prod.ext ?_ (funext fun idx ↦ ?_)
        · simp [Fin.sum_univ_three, Complex.ext_iff]
        · fin_cases idx <;> simp [Matrix.vecHead, Matrix.vecTail, Complex.ext_iff]
      rw [harg2, octonionStabilizer_fixes_complex, octonionEquivComplexAddVec_complexToOctonion,
        octonionEquivComplexAddVec_mul, octonionStabilizer_apply_eq] at hmul'
      simp only [zero_mul, zero_sub, LinearEquiv.apply_symm_apply, neg_inj,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hmul'
      rw [Fin.sum_univ_three]
      simpa [M] using hmul'.symm
    calc
      M.det = ∑ i : Fin 3, M i 2 * ((M.mulVec ![1, 0, 0]) ⨯₃ (M.mulVec ![0, 1, 0])) i := by
        simp [Matrix.det_fin_three, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      _ = ∑ i : Fin 3, star (star (M i 2) * M i 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_mul, star_star, hcol2 i, star_star]
        ring
      _ = star (∑ i : Fin 3, star (M i 2) * M i 2) := (star_sum _ _).symm
      _ = 1 := by rw [hunit2, star_one]

/-- Explicit group isomorphism `OctonionE7Stabilizer ≃* Matrix.specialUnitaryGroup (Fin 3) ℂ`
(`H ≅ SU(3)`), identifying the stabilizer of `e₇` in `Aut_ℝ(𝕆)` with `SU(3)` acting on the
`ℂ³` summand of `𝕆 ≅ ℂ ⊕ ℂ³`. -/
noncomputable def octonionE7StabilizerEquivSU3 :
    OctonionE7Stabilizer ≃* Matrix.specialUnitaryGroup (Fin 3) ℂ where
  toFun := octonionStabilizerToSU3
  invFun := su3ToOctonionStabilizer
  left_inv φ := OctonionE7Stabilizer.ext (LinearEquiv.ext fun x ↦ by
    apply octonionEquivComplexAddVec.injective
    rw [octonionStabilizer_apply_eq, octonionStabilizer_apply_eq]
    have hm : octonionStabilizerMatrix (su3ToOctonionStabilizer (octonionStabilizerToSU3 φ)) =
        octonionStabilizerMatrix φ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [octonionStabilizerToSU3, su3ToOctonionStabilizer, octonionStabilizerMatrix,
          octonionStabilizerComplexLin, su3ToOctonionLinearEquiv, LinearMap.toMatrix'_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hm])
  right_inv U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [octonionStabilizerToSU3, su3ToOctonionStabilizer, octonionStabilizerMatrix,
        octonionStabilizerComplexLin, su3ToOctonionLinearEquiv, LinearMap.toMatrix'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  map_mul' φ ψ := by
    ext i j
    have hcomp : octonionStabilizerComplexLin (φ * ψ) =
        (octonionStabilizerComplexLin φ).comp (octonionStabilizerComplexLin ψ) :=
      LinearMap.ext fun v ↦ funext fun idx ↦ by
        simp only [octonionStabilizerComplexLin, LinearMap.coe_comp, LinearMap.coe_mk,
          AddHom.coe_mk, Function.comp_apply, OctonionE7Stabilizer.mul_toLinearEquiv,
          LinearEquiv.trans_apply]
        have hsymm : ψ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, v)) =
            octonionEquivComplexAddVec.symm
              (0, (octonionEquivComplexAddVec
                (ψ.toLinearEquiv (octonionEquivComplexAddVec.symm (0, v)))).2) := by
          apply octonionEquivComplexAddVec.injective
          rw [octonionStabilizer_apply_eq, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply]
        exact congrArg (fun z ↦ (octonionEquivComplexAddVec (φ.toLinearEquiv z)).2 idx) hsymm
    simp [octonionStabilizerToSU3, octonionStabilizerMatrix, hcomp, LinearMap.toMatrix'_comp,
      Matrix.mul_apply]

end Octonions

/-! ### 3. Spinorial-Color Tensor Product `*`-Algebra and Derivations (`Sections 2.3–2.4`) -/

section TensorAndDerivations

/-- The composite spinorial-color coefficient `*`-algebra `A_spin ⊗[ℂ] A_col` (`Section 2.3`). -/
abbrev SpinColorAlg (ASpin ACol : Type*) [Ring ASpin] [Ring ACol]
    [Algebra ℂ ASpin] [Algebra ℂ ACol] : Type _ :=
  ASpin ⊗[ℂ] ACol

/-- Inner `R`-`★`-algebra automorphism `a ↦ u * a * star u` induced by a unitary element `u`. -/
def unitaryConjStarAlgHom (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [StarRing A] [Algebra R A] (u : unitary A) : A →⋆ₐ[R] A where
  toFun a := (u : A) * a * star (u : A)
  map_one' := by simp
  map_mul' a b := by
    calc
      (u : A) * (a * b) * star (u : A)
          = (u : A) * (a * 1 * b) * star (u : A) := by simp
      _ = (u : A) * (a * (star (u : A) * (u : A)) * b) * star (u : A) := by
            rw [← Unitary.coe_star_mul_self u]
      _ = ((u : A) * a * star (u : A)) * ((u : A) * b * star (u : A)) := by
            simp only [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' r := by
    have hu : (u : A) * star (u : A) = 1 := Unitary.coe_mul_star_self u
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hu]
  map_star' a := by
    rw [StarMul.star_mul ((u : A) * a) (star (u : A)), StarMul.star_mul (u : A) a,
      star_star (u : A), mul_assoc]

/-- Evaluation of `unitaryConjStarAlgHom`. -/
@[simp]
theorem unitaryConjStarAlgHom_apply (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [StarRing A] [Algebra R A] (u : unitary A) (a : A) :
    unitaryConjStarAlgHom R u a = (u : A) * a * star (u : A) := (rfl)

/-- Tensor-product unitary conjugation action of `unitary ASpin × unitary ACol` on
`SpinColorAlg ASpin ACol` (`Section 2.3`). -/
noncomputable def spinColorUnitaryAction {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    [StarModule ℂ ACol] (g : unitary ASpin × unitary ACol) :
    SpinColorAlg ASpin ACol →⋆ₐ[ℂ] SpinColorAlg ASpin ACol where
  __ := Algebra.TensorProduct.map
    (unitaryConjStarAlgHom ℂ g.1).toAlgHom (unitaryConjStarAlgHom ℂ g.2).toAlgHom
  map_star' x := by
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      change (unitaryConjStarAlgHom ℂ g.1 (star a)) ⊗ₜ[ℂ] (unitaryConjStarAlgHom ℂ g.2 (star c)) =
        star ((unitaryConjStarAlgHom ℂ g.1 a) ⊗ₜ[ℂ] (unitaryConjStarAlgHom ℂ g.2 c))
      rw [TensorProduct.star_tmul, unitaryConjStarAlgHom_apply, unitaryConjStarAlgHom_apply,
        unitaryConjStarAlgHom_apply, unitaryConjStarAlgHom_apply,
        StarMul.star_mul ((g.1 : ASpin) * a) (star (g.1 : ASpin)),
        StarMul.star_mul (g.1 : ASpin) a, star_star (g.1 : ASpin),
        StarMul.star_mul ((g.2 : ACol) * c) (star (g.2 : ACol)),
        StarMul.star_mul (g.2 : ACol) c, star_star (g.2 : ACol), mul_assoc, mul_assoc]
    | add x y hx hy =>
      change Algebra.TensorProduct.map
          (unitaryConjStarAlgHom ℂ g.1).toAlgHom (unitaryConjStarAlgHom ℂ g.2).toAlgHom
          (star (x + y)) =
        star (Algebra.TensorProduct.map
          (unitaryConjStarAlgHom ℂ g.1).toAlgHom (unitaryConjStarAlgHom ℂ g.2).toAlgHom (x + y))
      rw [star_add, map_add, map_add, star_add]
      exact congrArg₂ (· + ·) hx hy

/-- Evaluation of `spinColorUnitaryAction` on a pure tensor `a ⊗ₜ c`. -/
@[simp]
theorem spinColorUnitaryAction_tmul {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    [StarModule ℂ ACol] (g : unitary ASpin × unitary ACol) (a : ASpin) (c : ACol) :
    spinColorUnitaryAction g (a ⊗ₜ[ℂ] c) =
      ((g.1 : ASpin) * a * star (g.1 : ASpin)) ⊗ₜ[ℂ]
        ((g.2 : ACol) * c * star (g.2 : ACol)) := (rfl)

/-- The identity element of `unitary ASpin × unitary ACol` acts trivially. -/
@[simp]
theorem spinColorUnitaryAction_one {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    [StarModule ℂ ACol] (x : SpinColorAlg ASpin ACol) :
    spinColorUnitaryAction (1 : unitary ASpin × unitary ACol) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a c => simp
  | add x y hx hy => rw [map_add, hx, hy]

/-- `spinColorUnitaryAction` respects group multiplication. -/
theorem spinColorUnitaryAction_mul {ASpin ACol : Type*} [Ring ASpin] [StarRing ASpin]
    [Algebra ℂ ASpin] [StarModule ℂ ASpin] [Ring ACol] [StarRing ACol] [Algebra ℂ ACol]
    [StarModule ℂ ACol] (g₁ g₂ : unitary ASpin × unitary ACol) (x : SpinColorAlg ASpin ACol) :
    spinColorUnitaryAction (g₁ * g₂) x =
      spinColorUnitaryAction g₁ (spinColorUnitaryAction g₂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a c => simp [mul_assoc]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Inner `SU(3)` conjugation action `M ↦ g M gᴴ` on the color matrix algebra `M₃(ℂ)`
(`Section 2.3`). -/
def su3ColorAction (g : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ →⋆ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  unitaryConjStarAlgHom ℂ ⟨g.1, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1⟩

/-- Evaluation of `su3ColorAction`. -/
@[simp]
theorem su3ColorAction_apply (g : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3ColorAction g M = g.1 * M * star g.1 := (rfl)

/-- The identity matrix in `SU(3)` acts trivially on `M₃(ℂ)`. -/
theorem su3ColorAction_one (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3ColorAction 1 M = M := by
  simp

/-- `su3ColorAction` is a left group action of `SU(3)` on `M₃(ℂ)`. -/
theorem su3ColorAction_mul (g₁ g₂ : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    su3ColorAction (g₁ * g₂) M = su3ColorAction g₁ (su3ColorAction g₂ M) := by
  simp [mul_assoc]

/-- Definition 2.1 (`main_1_.tex:302`): a *Dirac-type derivation* on an associative `R`-algebra `A`
acting on a left `A`-module `M` consists of an `R`-derivation `der` on `A` together with an
`R`-linear operator `op : M →ₗ[R] M` obeying `op (a • ψ) = der a • ψ + a • op ψ`. -/
structure DiracTypeDerivation (R A M : Type*) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] where
  /-- The underlying `R`-derivation on the coefficient algebra `A`. -/
  der : TauCeti.derivationLieAlgebra R A
  /-- The `R`-linear Dirac-type operator acting on the module `M`. -/
  op : M →ₗ[R] M
  /-- The module Leibniz rule `D(a • ψ) = D(a) • ψ + a • D(ψ)`. -/
  op_smul : ∀ (a : A) (ψ : M), op (a • ψ) = (der : Module.End R A) a • ψ + a • op ψ

namespace DiracTypeDerivation

/-- Extensionality for `DiracTypeDerivation`. -/
@[ext]
theorem ext {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] {D₁ D₂ : DiracTypeDerivation R A M}
    (hder : D₁.der = D₂.der) (hop : D₁.op = D₂.op) : D₁ = D₂ := by
  cases D₁; cases D₂; congr

/-- Every derivation `d` on an associative `R`-algebra `A` defines a canonical `DiracTypeDerivation`
on the left regular module `M = A`. -/
def ofDerivationLieAlgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (d : TauCeti.derivationLieAlgebra R A) : DiracTypeDerivation R A A where
  der := d
  op := (d : Module.End R A)
  op_smul a b := TauCeti.derivationLieAlgebra.leibniz d a b

/-- Every Mathlib `Derivation R A A` on a commutative `R`-algebra `A` induces a canonical
`DiracTypeDerivation R A A`. -/
def ofDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) : DiracTypeDerivation R A A :=
  ofDerivationLieAlgebra (TauCeti.derivationEquivDerivationLieAlgebra d)

/-- Inner Dirac-type derivation induced by `X ∈ A` via `[X, -]` on `A` and left scalar action
`ψ ↦ X • ψ` on an `(R, A)`-bimodule `M`. -/
def inner {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] (X : A) : DiracTypeDerivation R A M where
  der := TauCeti.innerDerivation R X
  op :=
    { toFun := fun ψ ↦ X • ψ
      map_add' := fun ψ₁ ψ₂ ↦ smul_add X ψ₁ ψ₂
      map_smul' := fun r ψ ↦ (smul_comm r X ψ).symm }
  op_smul a ψ := by
    simp [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, sub_smul, mul_smul]

end DiracTypeDerivation

/-- Definition 2.2 (`main_1_.tex:319`): a `σ`-twisted derivation (`σ`-derivation) on an
associative `R`-algebra `A` with respect to an `R`-algebra automorphism `σ : A ≃ₐ[R] A` is an
`R`-linear map `δ : A →ₗ[R] A` satisfying `δ(ab) = δ(a)b + σ(a)δ(b)`. -/
structure TwistedDerivation (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) where
  /-- The underlying `R`-linear endomorphism of `A`. -/
  toLinearMap : A →ₗ[R] A
  /-- The `σ`-twisted Leibniz rule `δ(ab) = δ(a)b + σ(a)δ(b)`. -/
  leibniz' : ∀ a b : A, toLinearMap (a * b) = toLinearMap a * b + σ a * toLinearMap b

namespace TwistedDerivation

section

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {σ : A ≃ₐ[R] A}

instance : FunLike (TwistedDerivation R A σ) A A where
  coe δ := δ.toLinearMap
  coe_injective δ₁ δ₂ h := by
    cases δ₁; cases δ₂; congr
    exact DFunLike.coe_injective h

instance : LinearMapClass (TwistedDerivation R A σ) R A A where
  map_add δ := δ.toLinearMap.map_add
  map_smulₛₗ δ := δ.toLinearMap.map_smul

/-- Extensionality for `TwistedDerivation`. -/
@[ext]
theorem ext {δ₁ δ₂ : TwistedDerivation R A σ} (h : ∀ a : A, δ₁ a = δ₂ a) : δ₁ = δ₂ :=
  DFunLike.ext _ _ h

/-- Evaluation of the twisted Leibniz rule. -/
@[simp]
theorem leibniz (δ : TwistedDerivation R A σ) (a b : A) :
    δ (a * b) = δ a * b + σ a * δ b :=
  δ.leibniz' a b

/-- Every `σ`-twisted derivation kills the multiplicative identity `1`. -/
@[simp]
theorem map_one (δ : TwistedDerivation R A σ) : δ 1 = 0 := by
  have h := δ.leibniz 1 1
  have hσ : σ 1 = 1 := _root_.map_one σ
  rw [mul_one, mul_one, hσ, one_mul] at h
  exact left_eq_add.mp h

/-- Every `σ`-twisted derivation kills the image of `algebraMap R A`. -/
@[simp]
theorem map_algebraMap (δ : TwistedDerivation R A σ) (r : R) :
    δ (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, δ.map_one, smul_zero]

end

/-- When `σ = AlgEquiv.refl`, any derivation `d` on an associative `R`-algebra `A` is an
untwisted `TwistedDerivation`. -/
def ofDerivationLieAlgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (d : TauCeti.derivationLieAlgebra R A) : TwistedDerivation R A AlgEquiv.refl where
  toLinearMap := (d : Module.End R A)
  leibniz' a b := TauCeti.derivationLieAlgebra.leibniz d a b

/-- When `σ = AlgEquiv.refl`, any Mathlib `Derivation R A A` on a commutative `R`-algebra `A`
is an untwisted `TwistedDerivation`. -/
def ofDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) : TwistedDerivation R A AlgEquiv.refl :=
  ofDerivationLieAlgebra (TauCeti.derivationEquivDerivationLieAlgebra d)

/-- Inner `σ`-twisted derivation `a ↦ X * a - σ(a) * X` associated to an element `X ∈ A` and an
automorphism `σ : A ≃ₐ[R] A` (`Section 2.4`). -/
def inner {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (σ : A ≃ₐ[R] A) (X : A) :
    TwistedDerivation R A σ where
  toLinearMap :=
    { toFun := fun a ↦ X * a - σ a * X
      map_add' := fun a b ↦ by simp [mul_add, add_mul]; abel
      map_smul' := fun r a ↦ by simp [smul_sub] }
  leibniz' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, sub_mul, mul_sub, mul_assoc]
    abel

end TwistedDerivation

end TensorAndDerivations

end Papers.arxiv_2601_17105

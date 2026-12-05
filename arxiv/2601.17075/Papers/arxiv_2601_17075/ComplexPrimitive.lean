module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17075.ComplexPrimitiveLemma

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Systems of Imprimitivity for Primitive Complex Reflection Groups $G_4, \dots, G_{22}$

Completes Section 4.2 of the paper (`Eq. zj-mat-rep`, Example `G12G13G22example`, Example
`collineationsystems`, Theorem `complexprimitivesys`, and the primitive rows of Table
`ComplexSystems-table`):

* **Eq. `zj-mat-rep` & Example `G12G13G22example` (lines 1297–1388)**: Conjugation formulas for
  the generators $F, F^Z, F^{Z^2}, R^2, A^Z, A^M$ of $G_{12}, G_{13}, G_{22}$ under the unitary
  change-of-basis matrix $U_{zj}$ (`zjBasisUnit z`) for every $z \in \mathbb{C}$ with $|z| = 1$,
  showing `orthSystem (z j)` is a quaternionic system of imprimitivity for $G_{12}, G_{13},
  G_{22}$, together with explicit unitary conjugacies
  $G_{12} \cong_{\mathbb{H}} G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, 1)$,
  $G_{13} \cong_{\mathbb{H}} G_{\mathcal{O}}(L_{18}^{\mathcal{O}}, 1)$, and
  $G_{22} \cong_{\mathbb{H}} G_{\mathcal{I}}(L_{30}^{\mathcal{I}}, 1)$.
* **Direct Lemma `abcdq-lemma` simplification at $q = z j$ (lines 1498–1506)**: For a complex
  unitary matrix $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ and $|z| = 1$, $A$ preserves
  `orthSystem (z j)` iff $(a = -\overline{d} \land b = \overline{c}) \lor (a = \overline{d} \land
  b = -\overline{c})$.
* **Theorem `complexprimitivesys` & Example `collineationsystems` (lines 1389–1507)**: Complete
  classification of all quaternionic systems of imprimitivity for all 19 primitive complex
  reflection groups $G_4, \dots, G_{22}$:
  - $G_{12}, G_{13}, G_{22}$ admit exactly the circle `orthSystem (z j)` ($|z| = 1$) of
    quaternionic systems of imprimitivity and are conjugate to `grpT_L12_1`, `grpO_L18_1`,
    `grpI_L30_1`, respectively.
  - The remaining 16 groups $G_4, G_5, G_6, G_7, G_8, G_9, G_{10}, G_{11}, G_{14}, G_{15},
    G_{16}, G_{17}, G_{18}, G_{19}, G_{20}, G_{21}$ have no quaternionic systems of imprimitivity.
  - None of the 19 groups has any complex system of imprimitivity, contrasting collineation-group
    invariance over $\mathbb{C}$ with its failure over $\mathbb{H}$.

## Main declarations

* `zjConj_fourier`, `zjConj_fourierConjZ`, `zjConj_fourierConjZSq`, `zjConj_phaseSq`,
  `zjConj_phaseSqConjZ`, `zjConj_phaseSqConjM`: Eq. `zj-mat-rep` generator conjugations.
* `u12Unit`, `image_u12Unit_orthSystem_zero`, `conj_groupG12Q_eq_grpT_L12_1`,
  `areConjugate_groupG12Q_grpT_L12_1`, `conj_groupG13Q_eq_grpO_L18_1`,
  `areConjugate_groupG13Q_grpO_L18_1`: explicit unitary conjugacies for $G_{12}$ and $G_{13}$.
* `u22Unit`, `image_u22Unit_orthSystem_zero`, `conj_groupG22Q_eq_grpI_L30_1`,
  `areConjugate_groupG22Q_grpI_L30_1`: explicit unitary conjugacy for $G_{22}$.
* `complex_unitary_preserves_orthSystem_zj_iff`: direct simplification of Lemma `abcdq-lemma` at
  $q = z j$ ($|z| = 1$).
* `no_quat_imprimitivitySystem_groupG4Q`, ..., `no_quat_imprimitivitySystem_groupG21Q`:
  non-existence of quaternionic systems for the 16 non-imprimitive groups.
* `isImprimitivitySystem_groupG12Q_iff`, `isImprimitivitySystem_groupG13Q_iff`,
  `isImprimitivitySystem_groupG22Q_iff`: complete classification for $G_{12}, G_{13}, G_{22}$.
* `theorem_complexprimitivesys`, `example_collineationsystems`: bundled Theorem
  `complexprimitivesys` and Example `collineationsystems`.

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`, Section 4.2):
  - Eq. `\label{zj-mat-rep}` (lines 1297–1317), Example `\label{G12G13G22example}`
    (lines 1320–1388), Example `\label{collineationsystems}` (lines 1389–1401),
    Theorem `\label{complexprimitivesys}` (lines 1412–1507), Table `\label{ComplexSystems-table}`
    (lines 1581–1610, primitive rows).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix ComplexReflectionGroup

namespace Papers.arxiv_2601_17075

/-! ### 1. Eq. `zj-mat-rep`: Generator Conjugations for $G_{12}, G_{13}, G_{22}$ -/

section ZjMatRep

private lemma sq_sqrt2_r : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt5_r : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma pow3_sqrt5_r : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
  calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [sq_sqrt5_r]
private lemma pow4_sqrt5_r : Real.sqrt 5 ^ 4 = 25 := by
  calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
    _ = 25 := by rw [sq_sqrt5_r]; norm_num
private lemma pow5_sqrt5_r : Real.sqrt 5 ^ 5 = 25 * Real.sqrt 5 := by
  calc Real.sqrt 5 ^ 5 = (Real.sqrt 5 ^ 2) ^ 2 * Real.sqrt 5 := by ring
    _ = 25 * Real.sqrt 5 := by rw [sq_sqrt5_r]; ring

private lemma ofComplex_cSqrt2_inv :
    Quaternion.ofComplex ComplexReflectionGroup.cSqrt2⁻¹ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) := by
  rw [ComplexReflectionGroup.cSqrt2_def, ← Complex.ofReal_inv]
  ext <;> simp

private lemma inv_sqrt2_eq_half_sqrt2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h2]
  rw [sq_sqrt2_r]

private lemma ofReal_mul_eq_smul (r : ℝ) (x : ℍ[ℝ]) : (r : ℍ[ℝ]) * x = r • x := by
  rw [← Quaternion.algebraMap_def, Algebra.smul_def]

private lemma half_smul_two_mul (x : ℍ[ℝ]) : (2⁻¹ : ℝ) • ((2 : ℍ[ℝ]) * x) = x := by
  rw [show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) by norm_cast, ofReal_mul_eq_smul, smul_smul]
  norm_num

private lemma ofComplex_zj_mul_ofComplex (z w : ℂ) :
    (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) * Quaternion.ofComplex w =
      Quaternion.ofComplex (star w * z) * (Quaternion.unitJ : ℍ[ℝ]) := by
  ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.coe_ofComplex, Quaternion.coeComplex, Quaternion.coe_unitJ, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    ring

private lemma ofComplex_zj_sq {z : ℂ} (hz : Complex.normSq z = 1) :
    (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) *
      (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) = -1 := by
  rw [Complex.normSq_apply] at hz
  ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.coe_ofComplex, Quaternion.coeComplex, Quaternion.coe_unitJ, Quaternion.re_neg,
      Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_one,
      Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] <;>
    linarith

/-- Master conjugation formula for a complex matrix under `zjBasisUnit z` when $|z|^2 = 1$:
$U_{zj}^{-1} \begin{pmatrix} a & b \\ c & d \end{pmatrix} U_{zj} =
\frac{1}{2} \begin{pmatrix} (a + \overline{d}) + (b - \overline{c}) z j &
(b + \overline{c}) + (a - \overline{d}) z j \\
(c + \overline{b}) + (d - \overline{a}) z j &
(d + \overline{a}) + (c - \overline{b}) z j \end{pmatrix}$. -/
private lemma zjBasisUnit_conj_mat2_complex {z : ℂ} (hz : Complex.normSq z = 1) (a b c d : ℂ) :
    (zjBasisUnit z)⁻¹.1 *
        mat2 (Quaternion.ofComplex a) (Quaternion.ofComplex b)
             (Quaternion.ofComplex c) (Quaternion.ofComplex d) *
        (zjBasisUnit z).1 =
      (2⁻¹ : ℝ) •
        mat2 (Quaternion.ofComplex (a + star d) +
                Quaternion.ofComplex ((b - star c) * z) * (Quaternion.unitJ : ℍ[ℝ]))
             (Quaternion.ofComplex (b + star c) +
                Quaternion.ofComplex ((a - star d) * z) * (Quaternion.unitJ : ℍ[ℝ]))
             (Quaternion.ofComplex (c + star b) +
                Quaternion.ofComplex ((d - star a) * z) * (Quaternion.unitJ : ℍ[ℝ]))
             (Quaternion.ofComplex (d + star a) +
                Quaternion.ofComplex ((c - star b) * z) * (Quaternion.unitJ : ℍ[ℝ])) := by
  have hsq : (Real.sqrt (1 + Complex.normSq z))⁻¹ * (Real.sqrt (1 + Complex.normSq z))⁻¹ =
      (2⁻¹ : ℝ) := by
    rw [hz, show (1 : ℝ) + 1 = 2 by norm_num, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [val_inv_zjBasisUnit, val_zjBasisUnit, zjBasisMat_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, hsq, mat2_mul, mat2_mul]
  congr 1
  set J : ℍ[ℝ] := Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])
  have hJ_def : Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]) = J := rfl
  have hJ2 : J * J = -1 := ofComplex_zj_sq hz
  have hJmul (w : ℂ) : J * Quaternion.ofComplex w = Quaternion.ofComplex (star w) * J := by
    rw [ofComplex_zj_mul_ofComplex, map_mul, mul_assoc]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [mat2_00, mat2_01, mat2_10, mat2_11, one_mul, mul_one, neg_mul,
      add_mul, map_add, map_sub, map_mul, mul_assoc, hJ_def, hJmul, hJ2, mul_neg]
     noncomm_ring)

/-- **Eq. `zj-mat-rep` for $F$** (line 1327): For $|z| = 1$,
$[F] = \frac{1}{\sqrt{2}} \begin{pmatrix} 0 & 1 + z j \\ 1 - z j & 0 \end{pmatrix}$. -/
theorem zjConj_fourier {z : ℂ} (hz : Complex.normSq z = 1) :
    ((zjBasisUnit z)⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.fourierMatrix *
      zjBasisUnit z).1 =
      (Real.sqrt 2)⁻¹ •
        mat2 0 (1 + Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))
               (1 - Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) 0 := by
  have hF : (complexLinEquivToQuatUnit ComplexReflectionGroup.fourierMatrix).1 =
      mat2 (Quaternion.ofComplex ComplexReflectionGroup.cSqrt2⁻¹)
           (Quaternion.ofComplex ComplexReflectionGroup.cSqrt2⁻¹)
           (Quaternion.ofComplex ComplexReflectionGroup.cSqrt2⁻¹)
           (Quaternion.ofComplex (-ComplexReflectionGroup.cSqrt2⁻¹)) := by
    change (complexLinEquivToComplexGL ComplexReflectionGroup.fourierMatrix).1.map
      Quaternion.ofComplex = _
    rw [val_fourierC, mat2_smul, mat2_map]; simp
  rw [Units.val_mul, Units.val_mul, hF, zjBasisUnit_conj_mat2_complex hz]
  have hcs : star ComplexReflectionGroup.cSqrt2⁻¹ = ComplexReflectionGroup.cSqrt2⁻¹ := by
    rw [Complex.star_def, map_inv₀, ComplexReflectionGroup.conj_cSqrt2]
  have hcs_neg : star (-ComplexReflectionGroup.cSqrt2⁻¹) = -ComplexReflectionGroup.cSqrt2⁻¹ := by
    rw [star_neg, hcs]
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp [hcs, hcs_neg]
  · simp only [Matrix.smul_apply, mat2_01, hcs, hcs_neg, sub_neg_eq_add]
    have h2 : ComplexReflectionGroup.cSqrt2⁻¹ + ComplexReflectionGroup.cSqrt2⁻¹ =
        2 * ComplexReflectionGroup.cSqrt2⁻¹ := by ring
    rw [h2, mul_assoc, map_mul, map_mul, map_mul, map_ofNat, ofComplex_cSqrt2_inv, smul_add,
      half_smul_two_mul, mul_assoc, half_smul_two_mul, mul_assoc, ofReal_mul_eq_smul, smul_add,
      show (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) = (Real.sqrt 2)⁻¹ • (1 : ℍ[ℝ]) by
        rw [← ofReal_mul_eq_smul, mul_one]]
  · simp only [Matrix.smul_apply, mat2_10, hcs, hcs_neg]
    have h2 : ComplexReflectionGroup.cSqrt2⁻¹ + ComplexReflectionGroup.cSqrt2⁻¹ =
        2 * ComplexReflectionGroup.cSqrt2⁻¹ := by ring
    have h2n : -ComplexReflectionGroup.cSqrt2⁻¹ - ComplexReflectionGroup.cSqrt2⁻¹ =
        -(2 * ComplexReflectionGroup.cSqrt2⁻¹) := by ring
    rw [h2, h2n, neg_mul, map_neg, map_mul, map_mul, map_mul, map_ofNat, ofComplex_cSqrt2_inv,
      neg_mul, smul_add, smul_neg, half_smul_two_mul, mul_assoc, mul_assoc, half_smul_two_mul,
      ofReal_mul_eq_smul, smul_sub, ← sub_eq_add_neg,
      show (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) = (Real.sqrt 2)⁻¹ • (1 : ℍ[ℝ]) by
        rw [← ofReal_mul_eq_smul, mul_one]]
  · simp [hcs, hcs_neg]

/-- **Eq. `zj-mat-rep` for $F^Z$** (line 1329): For $|z| = 1$,
$[F^Z] = \frac{1}{\sqrt{2}} \begin{pmatrix} 0 & i + z j \\ -i - z j & 0 \end{pmatrix}$. -/
theorem zjConj_fourierConjZ {z : ℂ} (hz : Complex.normSq z = 1) :
    ((zjBasisUnit z)⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZ *
      zjBasisUnit z).1 =
      (Real.sqrt 2)⁻¹ •
        mat2 0 ((Quaternion.unitI : ℍ[ℝ]) + Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))
               (-(Quaternion.unitI : ℍ[ℝ]) - Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))
               0 := by
  have hFZ : (complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZ).1 =
      mat2 (Quaternion.ofComplex ComplexReflectionGroup.cSqrt2⁻¹)
           (Quaternion.ofComplex (ComplexReflectionGroup.cSqrt2⁻¹ * Complex.I))
           (Quaternion.ofComplex (ComplexReflectionGroup.cSqrt2⁻¹ * (-Complex.I)))
           (Quaternion.ofComplex (-ComplexReflectionGroup.cSqrt2⁻¹)) := by
    change (complexLinEquivToComplexGL ComplexReflectionGroup.fourierConjZ).1.map
      Quaternion.ofComplex = _
    rw [val_fourierConjZC, mat2_smul, mat2_map]; simp
  rw [Units.val_mul, Units.val_mul, hFZ, zjBasisUnit_conj_mat2_complex hz]
  have hcs : star ComplexReflectionGroup.cSqrt2⁻¹ = ComplexReflectionGroup.cSqrt2⁻¹ := by
    rw [Complex.star_def, map_inv₀, ComplexReflectionGroup.conj_cSqrt2]
  have h1 : ComplexReflectionGroup.cSqrt2⁻¹ * Complex.I +
      star (ComplexReflectionGroup.cSqrt2⁻¹ * -Complex.I) =
      2 * (ComplexReflectionGroup.cSqrt2⁻¹ * Complex.I) := by
    rw [star_mul', star_neg, hcs, Complex.star_def, Complex.conj_I, neg_neg]; ring
  have h2 : ComplexReflectionGroup.cSqrt2⁻¹ - star (-ComplexReflectionGroup.cSqrt2⁻¹) =
      2 * ComplexReflectionGroup.cSqrt2⁻¹ := by
    rw [star_neg, hcs]; ring
  have h3 : ComplexReflectionGroup.cSqrt2⁻¹ * -Complex.I +
      star (ComplexReflectionGroup.cSqrt2⁻¹ * Complex.I) =
      -(2 * (ComplexReflectionGroup.cSqrt2⁻¹ * Complex.I)) := by
    rw [star_mul', hcs, Complex.star_def, Complex.conj_I]; ring
  have h4 : -ComplexReflectionGroup.cSqrt2⁻¹ - star ComplexReflectionGroup.cSqrt2⁻¹ =
      -(2 * ComplexReflectionGroup.cSqrt2⁻¹) := by
    rw [hcs]; ring
  have h00 : ComplexReflectionGroup.cSqrt2⁻¹ + star (-ComplexReflectionGroup.cSqrt2⁻¹) = 0 := by
    rw [star_neg, hcs, add_neg_cancel]
  have h01 : ComplexReflectionGroup.cSqrt2⁻¹ * Complex.I -
      star (ComplexReflectionGroup.cSqrt2⁻¹ * -Complex.I) = 0 := by
    rw [star_mul', star_neg, hcs, Complex.star_def, Complex.conj_I, neg_neg, sub_self]
  have h10 : ComplexReflectionGroup.cSqrt2⁻¹ * -Complex.I -
      star (ComplexReflectionGroup.cSqrt2⁻¹ * Complex.I) = 0 := by
    rw [star_mul', hcs, Complex.star_def, Complex.conj_I, mul_neg, sub_self]
  have h11 : -ComplexReflectionGroup.cSqrt2⁻¹ + star ComplexReflectionGroup.cSqrt2⁻¹ = 0 := by
    rw [hcs, neg_add_cancel]
  refine mat2_ext ?_ ?_ ?_ ?_
  · rw [Matrix.smul_apply, mat2_00, h00, h01]; simp
  · simp only [Matrix.smul_apply, mat2_01, h1, h2]
    rw [mul_assoc, map_mul, map_mul, map_ofNat, ofComplex_cSqrt2_inv,
      TauCeti.Quaternion.ofComplex_I, ← Quaternion.coe_unitI, map_mul, map_mul, map_ofNat,
      ofComplex_cSqrt2_inv, smul_add, half_smul_two_mul, mul_assoc, half_smul_two_mul, mul_assoc,
      ofReal_mul_eq_smul, ofReal_mul_eq_smul, smul_add]
  · simp only [Matrix.smul_apply, mat2_10, h3, h4]
    rw [neg_mul, map_neg, map_mul, map_mul, map_ofNat, ofComplex_cSqrt2_inv,
      TauCeti.Quaternion.ofComplex_I, ← Quaternion.coe_unitI, map_neg, map_mul, map_mul,
      map_ofNat, ofComplex_cSqrt2_inv, neg_mul, smul_add, smul_neg, smul_neg, half_smul_two_mul,
      mul_assoc, mul_assoc, half_smul_two_mul, ofReal_mul_eq_smul, ofReal_mul_eq_smul, smul_sub,
      smul_neg, sub_eq_add_neg]
  · rw [Matrix.smul_apply, mat2_11, h10, h11]; simp

/-- **Eq. `zj-mat-rep` for $F^{Z^2}$** (line 1331): For $|z| = 1$,
$[F^{Z^2}] = \frac{1}{\sqrt{2}} \begin{pmatrix} 0 & 1 + i \\ 1 - i & 0 \end{pmatrix}$. -/
theorem zjConj_fourierConjZSq {z : ℂ} (hz : Complex.normSq z = 1) :
    ((zjBasisUnit z)⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZSq *
      zjBasisUnit z).1 =
      (Real.sqrt 2)⁻¹ •
        mat2 0 (1 + (Quaternion.unitI : ℍ[ℝ])) (1 - (Quaternion.unitI : ℍ[ℝ])) 0 := by
  have hFZ2 : (complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZSq).1 =
      mat2 (Quaternion.ofComplex 0)
           (Quaternion.ofComplex (ComplexReflectionGroup.cSqrt2⁻¹ * (1 + Complex.I)))
           (Quaternion.ofComplex (ComplexReflectionGroup.cSqrt2⁻¹ * (1 - Complex.I)))
           (Quaternion.ofComplex 0) := by
    change (complexLinEquivToComplexGL ComplexReflectionGroup.fourierConjZSq).1.map
      Quaternion.ofComplex = _
    rw [val_fourierConjZSqC, mat2_smul, mat2_map]; simp
  rw [Units.val_mul, Units.val_mul, hFZ2, zjBasisUnit_conj_mat2_complex hz]
  have hcs : star ComplexReflectionGroup.cSqrt2⁻¹ = ComplexReflectionGroup.cSqrt2⁻¹ := by
    rw [Complex.star_def, map_inv₀, ComplexReflectionGroup.conj_cSqrt2]
  have hsp : star (ComplexReflectionGroup.cSqrt2⁻¹ * (1 + Complex.I)) =
      ComplexReflectionGroup.cSqrt2⁻¹ * (1 - Complex.I) := by
    rw [star_mul', hcs, star_add, star_one, Complex.star_def, Complex.conj_I, mul_comm]; ring
  have hsm : star (ComplexReflectionGroup.cSqrt2⁻¹ * (1 - Complex.I)) =
      ComplexReflectionGroup.cSqrt2⁻¹ * (1 + Complex.I) := by
    rw [star_mul', hcs, star_sub, star_one, Complex.star_def, Complex.conj_I, mul_comm]; ring
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp [hsm]
  · simp only [Matrix.smul_apply, mat2_01, hsm, star_zero, sub_self, zero_mul, map_zero, add_zero]
    rw [show ComplexReflectionGroup.cSqrt2⁻¹ * (1 + Complex.I) +
        ComplexReflectionGroup.cSqrt2⁻¹ * (1 + Complex.I) =
      2 * (ComplexReflectionGroup.cSqrt2⁻¹ * (1 + Complex.I)) by ring]
    rw [map_mul, map_mul, map_ofNat, ofComplex_cSqrt2_inv, map_add, map_one,
      TauCeti.Quaternion.ofComplex_I, ← Quaternion.coe_unitI, half_smul_two_mul,
      ofReal_mul_eq_smul]
  · simp only [Matrix.smul_apply, mat2_10, hsp, star_zero, sub_self, zero_mul, map_zero, add_zero]
    rw [show ComplexReflectionGroup.cSqrt2⁻¹ * (1 - Complex.I) +
        ComplexReflectionGroup.cSqrt2⁻¹ * (1 - Complex.I) =
      2 * (ComplexReflectionGroup.cSqrt2⁻¹ * (1 - Complex.I)) by ring]
    rw [map_mul, map_mul, map_ofNat, ofComplex_cSqrt2_inv, map_sub, map_one,
      TauCeti.Quaternion.ofComplex_I, ← Quaternion.coe_unitI, half_smul_two_mul,
      ofReal_mul_eq_smul]
  · simp [hsp]

/-- **Eq. `zj-mat-rep` for $A = R^2$** (lines 1332–1333): For $|z| = 1$,
$[R^2] = [A] = \begin{pmatrix} 0 & z j \\ -z j & 0 \end{pmatrix}$. -/
theorem zjConj_phaseSq {z : ℂ} (hz : Complex.normSq z = 1) :
    ((zjBasisUnit z)⁻¹ * complexLinEquivToQuatUnit (ComplexReflectionGroup.phaseMatrix ^ 2) *
      zjBasisUnit z).1 =
      mat2 0 (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))
             (-(Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) 0 := by
  have hA : (complexLinEquivToQuatUnit (ComplexReflectionGroup.phaseMatrix ^ 2)).1 =
      mat2 (Quaternion.ofComplex 1) (Quaternion.ofComplex 0)
           (Quaternion.ofComplex 0) (Quaternion.ofComplex (-1)) := by
    change (complexLinEquivToComplexGL (ComplexReflectionGroup.phaseMatrix ^ 2)).1.map
      Quaternion.ofComplex = _
    rw [val_phaseSqC, mat2_map]
  rw [Units.val_mul, Units.val_mul, hA, zjBasisUnit_conj_mat2_complex hz]
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp
  · simp only [Matrix.smul_apply, mat2_01, star_zero, add_zero, map_zero, zero_add, star_neg,
      star_one, sub_neg_eq_add]
    rw [show (1 + 1 : ℂ) * z = 2 * z by ring, map_mul, map_ofNat, mul_assoc, half_smul_two_mul]
  · simp only [Matrix.smul_apply, mat2_10, star_zero, add_zero, map_zero, zero_add, star_one]
    rw [show (-1 - 1 : ℂ) * z = -(2 * z) by ring, map_neg, map_mul, map_ofNat, neg_mul,
      smul_neg, mul_assoc, half_smul_two_mul]
  · simp

/-- **Eq. `zj-mat-rep` for $A^Z = (R^2)^Z$** (line 1334): For $|z| = 1$,
$[A^Z] = \begin{pmatrix} 0 & i \\ -i & 0 \end{pmatrix}$. -/
theorem zjConj_phaseSqConjZ {z : ℂ} (hz : Complex.normSq z = 1) :
    ((zjBasisUnit z)⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjZ *
      zjBasisUnit z).1 =
      mat2 0 (Quaternion.unitI : ℍ[ℝ]) (-(Quaternion.unitI : ℍ[ℝ])) 0 := by
  have hAZ : (complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjZ).1 =
      mat2 (Quaternion.ofComplex 0) (Quaternion.ofComplex Complex.I)
           (Quaternion.ofComplex (-Complex.I)) (Quaternion.ofComplex 0) := by
    change (complexLinEquivToComplexGL ComplexReflectionGroup.phaseSqConjZ).1.map
      Quaternion.ofComplex = _
    rw [val_phaseSqConjZC, mat2_map]
  rw [Units.val_mul, Units.val_mul, hAZ, zjBasisUnit_conj_mat2_complex hz]
  have hsi : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp [hsi]
  · simp only [Matrix.smul_apply, mat2_01, star_neg, hsi, neg_neg, star_zero, sub_self, zero_mul,
      map_zero, add_zero]
    rw [show Complex.I + Complex.I = 2 * Complex.I by ring, map_mul, map_ofNat,
      TauCeti.Quaternion.ofComplex_I, ← Quaternion.coe_unitI, half_smul_two_mul]
  · simp only [Matrix.smul_apply, mat2_10, hsi, star_zero, sub_self, zero_mul, map_zero, add_zero]
    rw [show -Complex.I + -Complex.I = -(2 * Complex.I) by ring, map_neg, map_mul, map_ofNat,
      TauCeti.Quaternion.ofComplex_I, ← Quaternion.coe_unitI, smul_neg, half_smul_two_mul]
  · simp [hsi]

/-- **Eq. `zj-mat-rep` for $A^M = (R^2)^M$** (line 1335): For $|z| = 1$,
$[A^M] = \begin{pmatrix} 0 & (-1 - \sigma i)/2 + (\tau / 2) z j \\
(-1 + \sigma i)/2 - (\tau / 2) z j & 0 \end{pmatrix}$. -/
theorem zjConj_phaseSqConjM {z : ℂ} (hz : Complex.normSq z = 1) :
    ((zjBasisUnit z)⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjM *
      zjBasisUnit z).1 =
      mat2 0
        (((-1 / 2 : ℝ) : ℍ[ℝ]) - ((sigmaReal / 2 : ℝ) : ℍ[ℝ]) * (Quaternion.unitI : ℍ[ℝ]) +
          ((tauReal / 2 : ℝ) : ℍ[ℝ]) * (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])))
        (((-1 / 2 : ℝ) : ℍ[ℝ]) + ((sigmaReal / 2 : ℝ) : ℍ[ℝ]) * (Quaternion.unitI : ℍ[ℝ]) -
          ((tauReal / 2 : ℝ) : ℍ[ℝ]) * (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])))
        0 := by
  have hAM : (complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjM).1 =
      mat2 (Quaternion.ofComplex (ComplexReflectionGroup.goldenRatio / 2))
           (Quaternion.ofComplex
              ((-1 - (1 - ComplexReflectionGroup.goldenRatio) * Complex.I) / 2))
           (Quaternion.ofComplex
              ((-1 + (1 - ComplexReflectionGroup.goldenRatio) * Complex.I) / 2))
           (Quaternion.ofComplex (-ComplexReflectionGroup.goldenRatio / 2)) := by
    change (complexLinEquivToComplexGL ComplexReflectionGroup.phaseSqConjM).1.map
      Quaternion.ofComplex = _
    rw [val_phaseSqConjMC, mat2_map]
  rw [Units.val_mul, Units.val_mul, hAM, zjBasisUnit_conj_mat2_complex hz]
  have hst00 : star (-ComplexReflectionGroup.goldenRatio / 2) =
      -ComplexReflectionGroup.goldenRatio / 2 := by
    rw [Complex.star_def, map_div₀, map_neg, map_ofNat, ComplexReflectionGroup.conj_goldenRatio]
  have hst11 : star (ComplexReflectionGroup.goldenRatio / 2) =
      ComplexReflectionGroup.goldenRatio / 2 := by
    rw [Complex.star_def, map_div₀, map_ofNat, ComplexReflectionGroup.conj_goldenRatio]
  have hst01 : star ((-1 - (1 - ComplexReflectionGroup.goldenRatio) * Complex.I) / 2) =
      (-1 + (1 - ComplexReflectionGroup.goldenRatio) * Complex.I) / 2 := by
    rw [Complex.star_def, map_div₀, map_sub, map_neg, map_one, map_mul, map_sub, map_one,
      ComplexReflectionGroup.conj_goldenRatio, Complex.conj_I, map_ofNat]; ring
  have hst10 : star ((-1 + (1 - ComplexReflectionGroup.goldenRatio) * Complex.I) / 2) =
      (-1 - (1 - ComplexReflectionGroup.goldenRatio) * Complex.I) / 2 := by
    rw [Complex.star_def, map_div₀, map_add, map_neg, map_one, map_mul, map_sub, map_one,
      ComplexReflectionGroup.conj_goldenRatio, Complex.conj_I, map_ofNat]; ring
  have hgr_c : ComplexReflectionGroup.goldenRatio = (tauReal : ℂ) := by
    rw [ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def, tauReal_def]
    push_cast; rfl
  have hsig_c : (1 : ℂ) - ComplexReflectionGroup.goldenRatio = (sigmaReal : ℂ) := by
    rw [hgr_c, sigmaReal_def]; push_cast; rfl
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [Matrix.smul_apply, mat2_00, hst00, hst10, sub_self, zero_mul, map_zero, add_zero]
    rw [show ComplexReflectionGroup.goldenRatio / 2 + -ComplexReflectionGroup.goldenRatio / 2 = 0
      by ring, map_zero, smul_zero]
  · simp only [Matrix.smul_apply, mat2_01, hst00, hst10]
    rw [hsig_c, hgr_c]
    rw [show ((-1 - (sigmaReal : ℂ) * Complex.I) / 2) + ((-1 - (sigmaReal : ℂ) * Complex.I) / 2) =
      (-1 : ℂ) - (sigmaReal : ℂ) * Complex.I by ring,
      show ((tauReal : ℂ) / 2 - -(tauReal : ℂ) / 2) * z = (tauReal : ℂ) * z by ring,
      map_sub, map_neg, map_one, map_mul, map_mul, TauCeti.Quaternion.ofComplex_I]
    ext <;>
      simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
        Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
        Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
        Quaternion.coe_ofComplex, Quaternion.coeComplex, Quaternion.coe_unitI,
        Quaternion.coe_unitJ, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul] <;> ring
  · simp only [Matrix.smul_apply, mat2_10, hst11, hst01]
    rw [hsig_c, hgr_c]
    rw [show ((-1 + (sigmaReal : ℂ) * Complex.I) / 2) + ((-1 + (sigmaReal : ℂ) * Complex.I) / 2) =
      (-1 : ℂ) + (sigmaReal : ℂ) * Complex.I by ring,
      show (-(tauReal : ℂ) / 2 - (tauReal : ℂ) / 2) * z = -((tauReal : ℂ) * z) by ring,
      map_add, map_neg, map_one, map_mul, map_neg, map_mul, TauCeti.Quaternion.ofComplex_I]
    ext <;>
      simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
        Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
        Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
        Quaternion.coe_ofComplex, Quaternion.coeComplex, Quaternion.coe_unitI,
        Quaternion.coe_unitJ, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul] <;> ring
  · simp only [Matrix.smul_apply, mat2_11, hst11, hst01, sub_self, zero_mul, map_zero, add_zero]
    rw [show -ComplexReflectionGroup.goldenRatio / 2 + ComplexReflectionGroup.goldenRatio / 2 = 0
      by ring, map_zero, smul_zero]

private lemma zjBasisUnit_inv_mem_unitary (z : ℂ) :
    (zjBasisUnit z)⁻¹.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have h : (zjBasisUnit z)⁻¹.1 = star (zjBasisMat z) := by
    rw [val_inv_zjBasisUnit, Matrix.star_eq_conjTranspose, zjBasisMat_def]
    refine mat2_ext ?_ ?_ ?_ ?_ <;>
      (simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, mat2_00, mat2_01, mat2_10,
        mat2_11]
       ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex])
  rw [h]; exact Unitary.star_mem (zjBasisMat_mem_unitary z)

/-- Helper: if `zjBasisUnit z` conjugates every generator of `G` into a matrix with zero diagonal
(hence monomial), then `orthSystem (z j)` is a system of imprimitivity for `G`. -/
private lemma isImprimitivitySystem_orthSystem_zj_of_antidiag
    {G : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))}
    {T : Set ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))} (hG : G = Subgroup.closure T)
    (hU : ∀ g ∈ G, g.IsUnitary) {z : ℂ}
    (hdiag : ∀ g ∈ T,
      ((zjBasisUnit z)⁻¹ * complexLinEquivToQuatUnit g * zjBasisUnit z).1 0 0 = 0) :
    IsImprimitivitySystem (G.map complexLinEquivToQuatUnit)
      (orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) := by
  rw [← image_zjBasisUnit_orthSystem_zero z]
  have hconj := isImprimitivitySystem_conj_iff (zjBasisUnit z)
    ((G.map complexLinEquivToQuatUnit).map (MulAut.conj (zjBasisUnit z)⁻¹).toMonoidHom)
    (orthSystem (0 : ℍ[ℝ]))
  have hcancel :
      ((G.map complexLinEquivToQuatUnit).map (MulAut.conj (zjBasisUnit z)⁻¹).toMonoidHom).map
        (MulAut.conj (zjBasisUnit z)).toMonoidHom = G.map complexLinEquivToQuatUnit := by
    rw [Subgroup.map_map]; ext x; simp [Subgroup.mem_map, MulAut.conj_apply, mul_assoc]
  rw [hcancel] at hconj
  rw [hconj, hG, MonoidHom.map_closure, MonoidHom.map_closure, isImprimitivitySystem_closure_iff]
  refine ⟨(isOrthogonalSystem_orthSystem_quat 0).isDecomposition, ?_⟩
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  rw [preserves_orthSystem_zero_iff_isMonomialMatrix]
  have hgU : ((zjBasisUnit z)⁻¹ * complexLinEquivToQuatUnit g * zjBasisUnit z).1 ∈
      unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
    rw [Units.val_mul, Units.val_mul]
    have hg_mem : complexLinEquivToQuatUnit g ∈ G.map complexLinEquivToQuatUnit :=
      ⟨g, hG ▸ Subgroup.subset_closure hg, rfl⟩
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (zjBasisUnit_inv_mem_unitary z)
        (isUnitarySubgroup_map_complexLinEquivToQuatUnit hU _ hg_mem))
      (zjBasisMat_mem_unitary z)
  exact (isMonomialMatrix_of_unitary_iff hgU).mpr (Or.inl (hdiag g hg))

/-- For every $|z| = 1$, `orthSystem (z j)` is a quaternionic system of imprimitivity for
$G_{12}$. -/
theorem isImprimitivitySystem_groupG12Q_zj {z : ℂ} (hz : Complex.normSq z = 1) :
    IsImprimitivitySystem groupG12Q
      (orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) := by
  refine isImprimitivitySystem_orthSystem_zj_of_antidiag ComplexReflectionGroup.groupG12_def
    (fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG12 h) ?_
  rintro g (rfl | rfl | rfl)
  · rw [zjConj_fourier hz]; simp
  · rw [zjConj_fourierConjZ hz]; simp
  · rw [zjConj_fourierConjZSq hz]; simp

/-- For every $|z| = 1$, `orthSystem (z j)` is a quaternionic system of imprimitivity for
$G_{13}$. -/
theorem isImprimitivitySystem_groupG13Q_zj {z : ℂ} (hz : Complex.normSq z = 1) :
    IsImprimitivitySystem groupG13Q
      (orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) := by
  refine isImprimitivitySystem_orthSystem_zj_of_antidiag ComplexReflectionGroup.groupG13_def
    (fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG13 h) ?_
  rintro g (rfl | rfl | rfl)
  · rw [zjConj_fourier hz]; simp
  · rw [zjConj_fourierConjZ hz]; simp
  · rw [zjConj_phaseSq hz]; simp

/-- For every $|z| = 1$, `orthSystem (z j)` is a quaternionic system of imprimitivity for
$G_{22}$. -/
theorem isImprimitivitySystem_groupG22Q_zj {z : ℂ} (hz : Complex.normSq z = 1) :
    IsImprimitivitySystem groupG22Q
      (orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) := by
  refine isImprimitivitySystem_orthSystem_zj_of_antidiag ComplexReflectionGroup.groupG22_def
    (fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG22 h) ?_
  rintro g (rfl | rfl | rfl)
  · rw [zjConj_phaseSq hz]; simp
  · rw [zjConj_phaseSqConjZ hz]; simp
  · rw [zjConj_phaseSqConjM hz]; simp

end ZjMatRep

/-! ### 2. Explicit Unitary Conjugacies (Example `G12G13G22example`, lines 1338–1388) -/

section ExplicitConjugacies

/-- Diagonal unitary matrix `diag(a, b)` for unit quaternions `a, b`. -/
def diagUnitQ (a b : unitary ℍ[ℝ]) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  unitOfUnitary (mat2 (a : ℍ[ℝ]) 0 0 (b : ℍ[ℝ])) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_conjTranspose, mat2_mul, mat2_mul,
      mat2_one]
    simp [a.2.1, a.2.2, b.2.1, b.2.2])

private lemma val_diagUnitQ (a b : unitary ℍ[ℝ]) :
    (diagUnitQ a b : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = mat2 (a : ℍ[ℝ]) 0 0 (b : ℍ[ℝ]) := rfl

private lemma val_inv_diagUnitQ (a b : unitary ℍ[ℝ]) :
    (diagUnitQ a b)⁻¹.1 = mat2 (star (a : ℍ[ℝ])) 0 0 (star (b : ℍ[ℝ])) := by
  change (mat2 (a : ℍ[ℝ]) 0 0 (b : ℍ[ℝ]))ᴴ = _
  simp

/-- Diagonal unitary conjugation of a `swapRefl`-shaped matrix:
`diag(a, b)⁻¹ * mat2 0 w (star w) 0 * diag(a, b) = mat2 0 (star a * w * b) (star (star a * w * b))
0`. -/
private lemma diagUnitQ_conj_antidiag (a b : unitary ℍ[ℝ]) (w : ℍ[ℝ]) :
    (diagUnitQ a b)⁻¹.1 * mat2 0 w (star w) 0 * (diagUnitQ a b).1 =
      mat2 0 (star (a : ℍ[ℝ]) * w * (b : ℍ[ℝ]))
             (star (star (a : ℍ[ℝ]) * w * (b : ℍ[ℝ]))) 0 := by
  rw [val_inv_diagUnitQ, val_diagUnitQ, mat2_mul, mat2_mul]
  refine mat2_ext (by simp) (by simp [mul_assoc]) (by simp [star_mul, mul_assoc]) (by simp)

/-- Diagonal unitary matrices fix the standard orthogonal system `orthSystem 0`. -/
private lemma image_diagUnitQ_orthSystem_zero (a b : unitary ℍ[ℝ]) :
    (fun V ↦ V.map (mulVecRightLinear ℍ[ℝ] (diagUnitQ a b).1)) '' orthSystem (0 : ℍ[ℝ]) =
      orthSystem (0 : ℍ[ℝ]) := by
  have ha0 : (a : ℍ[ℝ]) ≠ 0 := fun h ↦ by
    have := a.2.2; rw [h, zero_mul] at this; exact zero_ne_one this
  have hb0 : (b : ℍ[ℝ]) ≠ 0 := fun h ↦ by
    have := b.2.2; rw [h, zero_mul] at this; exact zero_ne_one this
  have h0 : (ℍ[ℝ]ᵐᵒᵖ ∙ (![1, 0] : Fin 2 → ℍ[ℝ])).map (mulVecRightLinear ℍ[ℝ] (diagUnitQ a b).1) =
      ℍ[ℝ]ᵐᵒᵖ ∙ (![1, 0] : Fin 2 → ℍ[ℝ]) := by
    rw [Submodule.map_span, Set.image_singleton]
    have hv : mulVecRightLinear ℍ[ℝ] (diagUnitQ a b).1 ![1, 0] =
        MulOpposite.op (a : ℍ[ℝ]) • (![1, 0] : Fin 2 → ℍ[ℝ]) :=
      vec2_ext (by simp [val_diagUnitQ]) (by simp [val_diagUnitQ])
    rw [hv]
    exact Submodule.span_singleton_smul_eq
      (IsUnit.mk0 (MulOpposite.op (a : ℍ[ℝ])) fun h ↦ ha0 (congrArg MulOpposite.unop h)) _
  have h1 : (ℍ[ℝ]ᵐᵒᵖ ∙ (![0, 1] : Fin 2 → ℍ[ℝ])).map (mulVecRightLinear ℍ[ℝ] (diagUnitQ a b).1) =
      ℍ[ℝ]ᵐᵒᵖ ∙ (![0, 1] : Fin 2 → ℍ[ℝ]) := by
    rw [Submodule.map_span, Set.image_singleton]
    have hv : mulVecRightLinear ℍ[ℝ] (diagUnitQ a b).1 ![0, 1] =
        MulOpposite.op (b : ℍ[ℝ]) • (![0, 1] : Fin 2 → ℍ[ℝ]) :=
      vec2_ext (by simp [val_diagUnitQ]) (by simp [val_diagUnitQ])
    rw [hv]
    exact Submodule.span_singleton_smul_eq
      (IsUnit.mk0 (MulOpposite.op (b : ℍ[ℝ])) fun h ↦ hb0 (congrArg MulOpposite.unop h)) _
  rw [orthSystem_zero, Set.image_pair, h0, h1]

/-- Unit quaternion $(1 - i)/\sqrt{2} = \overline{\mathrm{octGen1}}$. -/
noncomputable def octGen1Conj : unitary ℍ[ℝ] := star octGen1

theorem coe_octGen1Conj :
    (octGen1Conj : ℍ[ℝ]) = ⟨Real.sqrt 2 / 2, -Real.sqrt 2 / 2, 0, 0⟩ := by
  change star (octGen1 : ℍ[ℝ]) = _
  ext <;> simp [coe_octGen1]; ring

/-- Unitary change-of-basis matrix $U_{12} = U_{zj}(1) \cdot \mathrm{diag}(1, (1 - i)/\sqrt{2})$
conjugating $G_{12}$ onto $G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, 1)$ and $G_{13}$ onto
$G_{\mathcal{O}}(L_{18}^{\mathcal{O}}, 1)$ (Example `G12G13G22example`). -/
noncomputable def u12Unit : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  zjBasisUnit 1 * diagUnitQ 1 octGen1Conj

theorem u12Unit_def : u12Unit = zjBasisUnit 1 * diagUnitQ 1 octGen1Conj := rfl

theorem u12Unit_mem_unitary : u12Unit.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [u12Unit_def, Units.val_mul]
  exact Submonoid.mul_mem _ (zjBasisMat_mem_unitary 1) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_diagUnitQ, mat2_conjTranspose, mat2_mul,
      mat2_mul, mat2_one]
    simp [octGen1Conj.2.1, octGen1Conj.2.2])

/-- $U_{12}$ maps the standard system `orthSystem 0` onto `orthSystem Quaternion.unitJ`. -/
theorem image_u12Unit_orthSystem_zero :
    (fun V ↦ V.map (mulVecRightLinear ℍ[ℝ] u12Unit.1)) '' orthSystem (0 : ℍ[ℝ]) =
      orthSystem (Quaternion.unitJ : ℍ[ℝ]) := by
  have hcomp : (fun V : Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]) ↦
      V.map (mulVecRightLinear ℍ[ℝ] u12Unit.1)) =
      (fun V ↦ V.map (mulVecRightLinear ℍ[ℝ] (zjBasisUnit 1).1)) ∘
        (fun V ↦ V.map (mulVecRightLinear ℍ[ℝ] (diagUnitQ 1 octGen1Conj).1)) := by
    ext V; simp [u12Unit_def, ← Submodule.map_comp, ← mulVecRightLinear_mul]
  rw [hcomp, Set.image_comp, image_diagUnitQ_orthSystem_zero, image_zjBasisUnit_orthSystem_zero]
  simp

private lemma u12Unit_conj_eq (g : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) (w : ℍ[ℝ])
    (h1 : ((zjBasisUnit 1)⁻¹ * g * zjBasisUnit 1).1 = mat2 0 w (star w) 0) (b : unitary ℍ[ℝ])
    (hb : w * (octGen1Conj : ℍ[ℝ]) = (b : ℍ[ℝ])) :
    u12Unit⁻¹ * g * u12Unit = swapRefl b := by
  apply Units.ext
  have hsplit : u12Unit⁻¹ * g * u12Unit =
      (diagUnitQ 1 octGen1Conj)⁻¹ * ((zjBasisUnit 1)⁻¹ * g * zjBasisUnit 1) *
        diagUnitQ 1 octGen1Conj := by
    rw [u12Unit_def, mul_inv_rev]; group
  rw [hsplit, Units.val_mul, Units.val_mul, h1, diagUnitQ_conj_antidiag, val_swapRefl]
  simp only [OneMemClass.coe_one, star_one, one_mul, hb]

theorem u12Unit_conj_fourierConjZSq :
    u12Unit⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZSq * u12Unit =
      swapRefl 1 := by
  refine u12Unit_conj_eq _ ((Real.sqrt 2)⁻¹ • (1 + (Quaternion.unitI : ℍ[ℝ]))) ?_ 1 ?_
  · rw [zjConj_fourierConjZSq Complex.normSq_one, mat2_smul]
    refine mat2_ext (by simp) (by simp) ?_ (by simp)
    ext <;> simp
  · ext <;>
      (simp only [coe_octGen1Conj, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
        Quaternion.imK_add, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
        Quaternion.imK_one, Quaternion.coe_unitI, OneMemClass.coe_one, smul_eq_mul,
        inv_sqrt2_eq_half_sqrt2]
       nlinarith [sq_sqrt2_r])

theorem u12Unit_conj_fourierConjZ :
    u12Unit⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZ * u12Unit =
      swapRefl hurwitzGen := by
  refine u12Unit_conj_eq _
    ((Real.sqrt 2)⁻¹ • ((Quaternion.unitI : ℍ[ℝ]) + (Quaternion.unitJ : ℍ[ℝ]))) ?_ hurwitzGen ?_
  · rw [zjConj_fourierConjZ Complex.normSq_one, mat2_smul]
    refine mat2_ext (by simp) (by simp) ?_ (by simp)
    ext <;> simp
  · ext <;>
      (simp only [coe_octGen1Conj, coe_hurwitzGen, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
        Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_add, Quaternion.imI_add,
        Quaternion.imJ_add, Quaternion.imK_add, Quaternion.coe_unitI, Quaternion.coe_unitJ,
        smul_eq_mul, inv_sqrt2_eq_half_sqrt2]
       nlinarith [sq_sqrt2_r])

theorem u12Unit_conj_fourier :
    u12Unit⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.fourierMatrix * u12Unit =
      swapRefl hurwitzGen * swapRefl Quaternion.unitI * swapRefl hurwitzGen := by
  have h1 : u12Unit⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.fourierMatrix * u12Unit =
      swapRefl (hurwitzGen * Quaternion.unitI⁻¹ * hurwitzGen) := by
    refine u12Unit_conj_eq _ ((Real.sqrt 2)⁻¹ • (1 + (Quaternion.unitJ : ℍ[ℝ]))) ?_ _ ?_
    · rw [zjConj_fourier Complex.normSq_one, mat2_smul]
      refine mat2_ext (by simp) (by simp) ?_ (by simp)
      ext <;> simp
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;>
        (simp only [coe_octGen1Conj, coe_hurwitzGen, Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
          Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_add, Quaternion.imI_add,
          Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_one, Quaternion.imI_one,
          Quaternion.imJ_one, Quaternion.imK_one, Quaternion.coe_unitI, Quaternion.coe_unitJ,
          smul_eq_mul, inv_sqrt2_eq_half_sqrt2]
         nlinarith [sq_sqrt2_r])
  rw [h1, ← swapRefl_conj_swapRefl, swapRefl_inv]

theorem u12Unit_conj_phaseSq :
    u12Unit⁻¹ * complexLinEquivToQuatUnit (ComplexReflectionGroup.phaseMatrix ^ 2) * u12Unit =
      swapRefl hurwitzGen * swapRefl octGen1 * swapRefl hurwitzGen := by
  have h1 : u12Unit⁻¹ * complexLinEquivToQuatUnit (ComplexReflectionGroup.phaseMatrix ^ 2) *
      u12Unit = swapRefl (hurwitzGen * octGen1⁻¹ * hurwitzGen) := by
    refine u12Unit_conj_eq _ (Quaternion.unitJ : ℍ[ℝ]) ?_ _ ?_
    · rw [zjConj_phaseSq Complex.normSq_one]
      refine mat2_ext (by simp) (by simp) ?_ (by simp)
      ext <;> simp
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;>
        simp only [coe_octGen1Conj, coe_hurwitzGen, coe_octGen1, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
          Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
          Quaternion.coe_unitJ] <;> ring
  rw [h1, ← swapRefl_conj_swapRefl, swapRefl_inv]

private lemma conj_inv_apply (u g : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
    (MulAut.conj u⁻¹).toMonoidHom g = u⁻¹ * g * u := by
  simp

private lemma swapRefl_mem_baseGroup {L : Set (unitary ℍ[ℝ])} {b : unitary ℍ[ℝ]} (hb : b ∈ L) :
    swapRefl b ∈ imprimitiveReflGroup L ∅ :=
  Subgroup.subset_closure (Or.inl ⟨b, hb, rfl⟩)

/-- **Example `G12G13G22example` ($G_{12}$)**: $U_{12}^{-1} G_{12} U_{12} =
G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, 1)$. -/
theorem conj_groupG12Q_eq_grpT_L12_1 :
    groupG12Q.map (MulAut.conj u12Unit⁻¹).toMonoidHom = grpT_L12_1 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    change primGroupQ ComplexReflectionGroup.groupG12 ≤ _
    rw [primGroupQ_def, ComplexReflectionGroup.groupG12_def, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨g, (rfl | rfl | rfl), rfl⟩
    · change (MulAut.conj u12Unit⁻¹).toMonoidHom _ ∈ grpT_L12_1
      rw [conj_inv_apply, u12Unit_conj_fourier, grpT_L12_1_def]
      exact mul_mem (mul_mem (swapRefl_mem_baseGroup (by simp)) (swapRefl_mem_baseGroup (by simp)))
        (swapRefl_mem_baseGroup (by simp))
    · change (MulAut.conj u12Unit⁻¹).toMonoidHom _ ∈ grpT_L12_1
      rw [conj_inv_apply, u12Unit_conj_fourierConjZ, grpT_L12_1_def]
      exact swapRefl_mem_baseGroup (by simp)
    · change (MulAut.conj u12Unit⁻¹).toMonoidHom _ ∈ grpT_L12_1
      rw [conj_inv_apply, u12Unit_conj_fourierConjZSq, grpT_L12_1_def]
      exact swapRefl_mem_baseGroup (by simp)
  · rw [grpT_L12_1_def, imprimitiveReflGroup_def, Subgroup.closure_le]
    have hF_mem : complexLinEquivToQuatUnit ComplexReflectionGroup.fourierMatrix ∈ groupG12Q :=
      ⟨ComplexReflectionGroup.fourierMatrix, Subgroup.subset_closure (by simp), rfl⟩
    have hfZ_mem : complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZ ∈ groupG12Q :=
      ⟨ComplexReflectionGroup.fourierConjZ, Subgroup.subset_closure (by simp), rfl⟩
    have hfZ2_mem : complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZSq ∈ groupG12Q :=
      ⟨ComplexReflectionGroup.fourierConjZSq, Subgroup.subset_closure (by simp), rfl⟩
    rintro _ (⟨b, (rfl | rfl | rfl), rfl⟩ | ⟨_, hb, _⟩)
    · exact ⟨_, hfZ2_mem, by rw [conj_inv_apply, u12Unit_conj_fourierConjZSq]⟩
    · refine ⟨_, mul_mem (mul_mem hfZ_mem hF_mem) hfZ_mem, ?_⟩
      rw [map_mul, map_mul, conj_inv_apply, conj_inv_apply, u12Unit_conj_fourierConjZ,
        u12Unit_conj_fourier]
      simp only [mul_assoc, swapRefl_mul_self, mul_one]
      rw [← mul_assoc, swapRefl_mul_self, one_mul]
    · exact ⟨_, hfZ_mem, by rw [conj_inv_apply, u12Unit_conj_fourierConjZ]⟩
    · exact False.elim hb

/-- $G_{12} \cong_{\mathbb{H}} G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, 1)$. -/
theorem areConjugate_groupG12Q_grpT_L12_1 : AreConjugate ℍ[ℝ] groupG12Q grpT_L12_1 :=
  ⟨u12Unit⁻¹, conj_groupG12Q_eq_grpT_L12_1⟩

/-- **Example `G12G13G22example` ($G_{13}$)**: $U_{12}^{-1} G_{13} U_{12} =
G_{\mathcal{O}}(L_{18}^{\mathcal{O}}, 1)$. -/
theorem conj_groupG13Q_eq_grpO_L18_1 :
    groupG13Q.map (MulAut.conj u12Unit⁻¹).toMonoidHom = grpO_L18_1 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    change primGroupQ ComplexReflectionGroup.groupG13 ≤ _
    rw [primGroupQ_def, ComplexReflectionGroup.groupG13_def, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨g, (rfl | rfl | rfl), rfl⟩
    · have hF_mem : complexLinEquivToQuatUnit ComplexReflectionGroup.fourierMatrix ∈ groupG12Q :=
        ⟨ComplexReflectionGroup.fourierMatrix, Subgroup.subset_closure (by simp), rfl⟩
      have h1 : (MulAut.conj u12Unit⁻¹).toMonoidHom
          (complexLinEquivToQuatUnit ComplexReflectionGroup.fourierMatrix) ∈ grpT_L12_1 :=
        conj_groupG12Q_eq_grpT_L12_1 ▸ ⟨_, hF_mem, rfl⟩
      exact grpT_L12_1_le_grpO_L18_1 h1
    · change (MulAut.conj u12Unit⁻¹).toMonoidHom _ ∈ grpO_L18_1
      rw [conj_inv_apply, u12Unit_conj_fourierConjZ, grpO_L18_1_def]
      exact swapRefl_mem_baseGroup (by simp)
    · change (MulAut.conj u12Unit⁻¹).toMonoidHom _ ∈ grpO_L18_1
      rw [conj_inv_apply, u12Unit_conj_phaseSq, grpO_L18_1_def]
      exact mul_mem (mul_mem (swapRefl_mem_baseGroup (by simp)) (swapRefl_mem_baseGroup (by simp)))
        (swapRefl_mem_baseGroup (by simp))
  · rw [grpO_L18_1_def, imprimitiveReflGroup_def, Subgroup.closure_le]
    have hfZ_mem : complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZ ∈ groupG13Q :=
      ⟨ComplexReflectionGroup.fourierConjZ, Subgroup.subset_closure (by simp), rfl⟩
    have hR2_mem : complexLinEquivToQuatUnit (ComplexReflectionGroup.phaseMatrix ^ 2) ∈
        groupG13Q :=
      ⟨ComplexReflectionGroup.phaseMatrix ^ 2, Subgroup.subset_closure (by simp), rfl⟩
    have hfZ2_mem : complexLinEquivToQuatUnit ComplexReflectionGroup.fourierConjZSq ∈ groupG13Q :=
      groupG12Q_le_groupG13Q
        ⟨ComplexReflectionGroup.fourierConjZSq, Subgroup.subset_closure (by simp), rfl⟩
    rintro _ (⟨b, (rfl | rfl | rfl), rfl⟩ | ⟨_, hb, _⟩)
    · exact ⟨_, hfZ2_mem, by rw [conj_inv_apply, u12Unit_conj_fourierConjZSq]⟩
    · refine ⟨_, mul_mem (mul_mem hfZ_mem hR2_mem) hfZ_mem, ?_⟩
      rw [map_mul, map_mul, conj_inv_apply, conj_inv_apply, u12Unit_conj_fourierConjZ,
        u12Unit_conj_phaseSq]
      simp only [mul_assoc, swapRefl_mul_self, mul_one]
      rw [← mul_assoc, swapRefl_mul_self, one_mul]
    · exact ⟨_, hfZ_mem, by rw [conj_inv_apply, u12Unit_conj_fourierConjZ]⟩
    · exact False.elim hb

/-- $G_{13} \cong_{\mathbb{H}} G_{\mathcal{O}}(L_{18}^{\mathcal{O}}, 1)$. -/
theorem areConjugate_groupG13Q_grpO_L18_1 : AreConjugate ℍ[ℝ] groupG13Q grpO_L18_1 :=
  ⟨u12Unit⁻¹, conj_groupG13Q_eq_grpO_L18_1⟩

/-- Unit quaternion $u_{22} = \frac{1}{2\sqrt{2}}(-\sigma + \sigma i - \tau^2 j - \sigma k)$. -/
noncomputable def u22Left : unitary ℍ[ℝ] :=
  ⟨⟨-sigmaReal / (2 * Real.sqrt 2), sigmaReal / (2 * Real.sqrt 2),
    -(tauReal ^ 2) / (2 * Real.sqrt 2), -sigmaReal / (2 * Real.sqrt 2)⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [sq_sqrt2_r]
      simp only [Quaternion.normSq_def', div_pow, h2]
      have hnum : (-sigmaReal) ^ 2 + sigmaReal ^ 2 + (-(tauReal ^ 2)) ^ 2 + (-sigmaReal) ^ 2 =
          8 := by
        have ht : tauReal ^ 2 = tauReal + 1 := tauReal_sq
        have hs : sigmaReal = 1 - tauReal := rfl
        have ht4 : tauReal ^ 4 = 3 * tauReal + 2 := by
          calc tauReal ^ 4 = (tauReal ^ 2) ^ 2 := by ring
            _ = (tauReal + 1) ^ 2 := by rw [ht]
            _ = tauReal ^ 2 + 2 * tauReal + 1 := by ring
            _ = (tauReal + 1) + 2 * tauReal + 1 := by rw [ht]
            _ = 3 * tauReal + 2 := by ring
        rw [hs]
        calc (-(1 - tauReal)) ^ 2 + (1 - tauReal) ^ 2 + (-(tauReal ^ 2)) ^ 2 +
              (-(1 - tauReal)) ^ 2
            = 3 * (tauReal ^ 2 - 2 * tauReal + 1) + tauReal ^ 4 := by ring
          _ = 3 * ((tauReal + 1) - 2 * tauReal + 1) + (3 * tauReal + 2) := by rw [ht, ht4]
          _ = 8 := by ring
      linarith)⟩

/-- Unit quaternion $v_{22} = \frac{1}{2\sqrt{2}}(\tau^2 - \sigma i + \sigma j - \sigma k)$. -/
noncomputable def u22Right : unitary ℍ[ℝ] :=
  ⟨⟨tauReal ^ 2 / (2 * Real.sqrt 2), -sigmaReal / (2 * Real.sqrt 2),
    sigmaReal / (2 * Real.sqrt 2), -sigmaReal / (2 * Real.sqrt 2)⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [sq_sqrt2_r]
      simp only [Quaternion.normSq_def', div_pow, h2]
      have hnum : (tauReal ^ 2) ^ 2 + (-sigmaReal) ^ 2 + sigmaReal ^ 2 + (-sigmaReal) ^ 2 =
          8 := by
        have ht : tauReal ^ 2 = tauReal + 1 := tauReal_sq
        have hs : sigmaReal = 1 - tauReal := rfl
        have ht4 : tauReal ^ 4 = 3 * tauReal + 2 := by
          calc tauReal ^ 4 = (tauReal ^ 2) ^ 2 := by ring
            _ = (tauReal + 1) ^ 2 := by rw [ht]
            _ = tauReal ^ 2 + 2 * tauReal + 1 := by ring
            _ = (tauReal + 1) + 2 * tauReal + 1 := by rw [ht]
            _ = 3 * tauReal + 2 := by ring
        rw [hs]
        calc (tauReal ^ 2) ^ 2 + (-(1 - tauReal)) ^ 2 + (1 - tauReal) ^ 2 +
              (-(1 - tauReal)) ^ 2
            = 3 * (tauReal ^ 2 - 2 * tauReal + 1) + tauReal ^ 4 := by ring
          _ = 3 * ((tauReal + 1) - 2 * tauReal + 1) + (3 * tauReal + 2) := by rw [ht, ht4]
          _ = 8 := by ring
      linarith)⟩

/-- Unitary change-of-basis matrix $U_{22} = U_{zj}(1) \cdot \mathrm{diag}(u_{22}^*, v_{22})$
conjugating $G_{22}$ onto $G_{\mathcal{I}}(L_{30}^{\mathcal{I}}, 1)$ (Example `G12G13G22example`).
-/
noncomputable def u22Unit : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  zjBasisUnit 1 * diagUnitQ (star u22Left) u22Right

theorem u22Unit_def : u22Unit = zjBasisUnit 1 * diagUnitQ (star u22Left) u22Right := rfl

theorem u22Unit_mem_unitary : u22Unit.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [u22Unit_def, Units.val_mul]
  exact Submonoid.mul_mem _ (zjBasisMat_mem_unitary 1) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_diagUnitQ, mat2_conjTranspose, mat2_mul,
      mat2_mul, mat2_one]
    simp [u22Right.2.1, u22Right.2.2])

/-- $U_{22}$ maps the standard system `orthSystem 0` onto `orthSystem Quaternion.unitJ`. -/
theorem image_u22Unit_orthSystem_zero :
    (fun V ↦ V.map (mulVecRightLinear ℍ[ℝ] u22Unit.1)) '' orthSystem (0 : ℍ[ℝ]) =
      orthSystem (Quaternion.unitJ : ℍ[ℝ]) := by
  have hcomp : (fun V : Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]) ↦
      V.map (mulVecRightLinear ℍ[ℝ] u22Unit.1)) =
      (fun V ↦ V.map (mulVecRightLinear ℍ[ℝ] (zjBasisUnit 1).1)) ∘
        (fun V ↦ V.map (mulVecRightLinear ℍ[ℝ] (diagUnitQ (star u22Left) u22Right).1)) := by
    ext V; simp [u22Unit_def, ← Submodule.map_comp, ← mulVecRightLinear_mul]
  rw [hcomp, Set.image_comp, image_diagUnitQ_orthSystem_zero, image_zjBasisUnit_orthSystem_zero]
  simp

private lemma u22Unit_conj_eq (g : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) (w : ℍ[ℝ])
    (h1 : ((zjBasisUnit 1)⁻¹ * g * zjBasisUnit 1).1 = mat2 0 w (star w) 0) (b : unitary ℍ[ℝ])
    (hb : (u22Left : ℍ[ℝ]) * w * (u22Right : ℍ[ℝ]) = (b : ℍ[ℝ])) :
    u22Unit⁻¹ * g * u22Unit = swapRefl b := by
  apply Units.ext
  have hsplit : u22Unit⁻¹ * g * u22Unit =
      (diagUnitQ (star u22Left) u22Right)⁻¹ * ((zjBasisUnit 1)⁻¹ * g * zjBasisUnit 1) *
        diagUnitQ (star u22Left) u22Right := by
    rw [u22Unit_def, mul_inv_rev]; group
  rw [hsplit, Units.val_mul, Units.val_mul, h1, diagUnitQ_conj_antidiag, val_swapRefl]
  simp only [Unitary.coe_star, star_star, hb]

theorem u22Unit_conj_phaseSq :
    u22Unit⁻¹ * complexLinEquivToQuatUnit (ComplexReflectionGroup.phaseMatrix ^ 2) * u22Unit =
      swapRefl 1 := by
  refine u22Unit_conj_eq _ (Quaternion.unitJ : ℍ[ℝ]) ?_ 1 ?_
  · rw [zjConj_phaseSq Complex.normSq_one]
    refine mat2_ext (by simp) (by simp) ?_ (by simp)
    ext <;> simp
  · have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext
    · simp only [u22Left, u22Right, Quaternion.coe_unitJ, OneMemClass.coe_one, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_one,
        tauReal_def, sigmaReal_def]
      field_simp [h2ne]; ring_nf
      simp only [sq_sqrt2_r, sq_sqrt5_r, pow3_sqrt5_r, pow4_sqrt5_r]; ring
    all_goals
      simp only [u22Left, u22Right, Quaternion.coe_unitJ, OneMemClass.coe_one, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.imI_one,
        Quaternion.imJ_one, Quaternion.imK_one, tauReal_def, sigmaReal_def]
      field_simp [h2ne]; ring

theorem u22Unit_conj_phaseSqConjM :
    u22Unit⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjM * u22Unit =
      swapRefl 1 * swapRefl icosGen1 * swapRefl 1 := by
  have h1 : u22Unit⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjM * u22Unit =
      swapRefl (1 * icosGen1⁻¹ * 1) := by
    refine u22Unit_conj_eq _
      (((-1 / 2 : ℝ) : ℍ[ℝ]) - ((sigmaReal / 2 : ℝ) : ℍ[ℝ]) * (Quaternion.unitI : ℍ[ℝ]) +
        ((tauReal / 2 : ℝ) : ℍ[ℝ]) * (Quaternion.unitJ : ℍ[ℝ])) ?_ _ ?_
    · rw [zjConj_phaseSqConjM Complex.normSq_one]
      refine mat2_ext (by simp) (by simp) ?_ (by simp)
      simp only [mat2_10, map_one, one_mul]
      ext <;>
        simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
          Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
          Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
          Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
          Quaternion.coe_unitI, Quaternion.coe_unitJ] <;> ring
    · have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [one_mul, mul_one, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;>
        (simp only [u22Left, u22Right, coe_icosGen1, Quaternion.coe_unitI, Quaternion.coe_unitJ,
          Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
          Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
          Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
          Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
          tauReal_def, sigmaReal_def]
         field_simp [h2ne]; ring_nf
         simp only [sq_sqrt2_r, sq_sqrt5_r, pow3_sqrt5_r, pow4_sqrt5_r, pow5_sqrt5_r]
         ring)
  rw [h1, ← swapRefl_conj_swapRefl, swapRefl_inv]

theorem u22Unit_conj_phaseSqConjZ :
    u22Unit⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjZ * u22Unit =
      swapRefl hurwitzGen * (swapRefl 1 * swapRefl icosGen1 * swapRefl 1) *
        swapRefl hurwitzGen := by
  have h1 : u22Unit⁻¹ * complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjZ * u22Unit =
      swapRefl (hurwitzGen * (1 * icosGen1⁻¹ * 1)⁻¹ * hurwitzGen) := by
    refine u22Unit_conj_eq _ (Quaternion.unitI : ℍ[ℝ]) ?_ _ ?_
    · rw [zjConj_phaseSqConjZ Complex.normSq_one]
      refine mat2_ext (by simp) (by simp) ?_ (by simp)
      ext <;> simp
    · have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [one_mul, mul_one, inv_inv, Submonoid.coe_mul, Submonoid.coe_mul]
      ext
      · simp only [u22Left, u22Right, coe_hurwitzGen, coe_icosGen1, Quaternion.coe_unitI,
          Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          tauReal_def, sigmaReal_def]
        field_simp [h2ne]; ring
      all_goals
        simp only [u22Left, u22Right, coe_hurwitzGen, coe_icosGen1, Quaternion.coe_unitI,
          Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          tauReal_def, sigmaReal_def]
        field_simp [h2ne]; ring_nf
        simp only [sq_sqrt2_r, sq_sqrt5_r, pow3_sqrt5_r, pow4_sqrt5_r]; ring
  rw [h1, ← swapRefl_conj_swapRefl, swapRefl_inv, ← swapRefl_conj_swapRefl, swapRefl_inv]

/-- Auxiliary identity in `unitary ℍ[ℝ]` recovering `hurwitzGen` from the images of $A, A^Z, A^M$
under $U_{22}$. -/
private lemma u22_word_eq_swapRefl_hurwitzGen :
    let x : unitary ℍ[ℝ] := hurwitzGen * icosGen1 * hurwitzGen
    let y : unitary ℍ[ℝ] := icosGen1⁻¹
    swapRefl 1 * swapRefl x * swapRefl 1 * swapRefl y * swapRefl x * swapRefl y * swapRefl x =
      swapRefl hurwitzGen := by
  intro x y
  have hx_val : (x : ℍ[ℝ]) = ⟨0, 1 / 2, -sigmaReal / 2, tauReal / 2⟩ := by
    simp only [x, Submonoid.coe_mul]
    ext <;>
      (simp only [coe_hurwitzGen, coe_icosGen1, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, tauReal_def, sigmaReal_def]; ring)
  have hx_pure : x⁻¹ = -x := by
    apply Subtype.ext
    rw [← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_neg, hx_val]
    ext <;> simp
  have hy_val : (y : ℍ[ℝ]) = ⟨tauReal / 2, -sigmaReal / 2, 1 / 2, 0⟩ := by
    change star (icosGen1 : ℍ[ℝ]) = _
    ext <;> simp [coe_icosGen1] <;> ring
  have hw_val :
      ((y * x⁻¹ * y : unitary ℍ[ℝ]) : ℍ[ℝ]) = ⟨1 / 2, sigmaReal / 2, 0, -tauReal / 2⟩ := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hx_pure, Unitary.coe_neg, hy_val, hx_val]
    ext <;>
      (simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        tauReal_def, sigmaReal_def]
       ring_nf; simp only [sq_sqrt5_r, pow3_sqrt5_r]; ring)
  have h1 : swapRefl 1 * swapRefl x * swapRefl 1 = swapRefl (-x) := by
    have h := swapRefl_conj_swapRefl (1 : unitary ℍ[ℝ]) x
    rw [swapRefl_inv, one_mul, mul_one, hx_pure] at h
    exact h
  have h2 : swapRefl y * swapRefl x * swapRefl y = swapRefl (y * x⁻¹ * y) := by
    calc swapRefl y * swapRefl x * swapRefl y
        = swapRefl y * swapRefl x * (swapRefl y)⁻¹ := by rw [swapRefl_inv]
      _ = swapRefl (y * x⁻¹ * y) := swapRefl_conj_swapRefl y x
  have hprod : (-(x : ℍ[ℝ])) * star ((y * x⁻¹ * y : unitary ℍ[ℝ]) : ℍ[ℝ]) * (x : ℍ[ℝ]) =
      (hurwitzGen : ℍ[ℝ]) := by
    rw [hx_val, hw_val]
    ext <;>
      (simp only [coe_hurwitzGen, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
        Quaternion.imK_neg, tauReal_def, sigmaReal_def]
       ring_nf; simp only [sq_sqrt5_r, pow3_sqrt5_r]; ring)
  have h3 : swapRefl (-x) * swapRefl (y * x⁻¹ * y) * swapRefl x = swapRefl hurwitzGen := by
    apply Units.ext
    simp only [Units.val_mul, val_swapRefl, mat2_mul, Unitary.coe_neg]
    refine mat2_ext (by simp) ?_ ?_ (by simp)
    · simpa [mat2_01] using hprod
    · simp only [mat2_10, mul_zero, zero_mul, add_zero, zero_add]
      have hst := congrArg star hprod
      simp only [star_mul, star_star, star_neg] at hst
      have hxst : star (x : ℍ[ℝ]) = -(x : ℍ[ℝ]) := by rw [hx_val]; ext <;> simp
      rw [star_neg]
      rw [hxst, neg_neg] at hst ⊢
      calc (x : ℍ[ℝ]) * ((y * x⁻¹ * y : unitary ℍ[ℝ]) : ℍ[ℝ]) * -(x : ℍ[ℝ])
          = -(x : ℍ[ℝ]) * (((y * x⁻¹ * y : unitary ℍ[ℝ]) : ℍ[ℝ]) * (x : ℍ[ℝ])) := by noncomm_ring
        _ = star (hurwitzGen : ℍ[ℝ]) := hst
  calc swapRefl 1 * swapRefl x * swapRefl 1 * swapRefl y * swapRefl x * swapRefl y * swapRefl x
      = (swapRefl 1 * swapRefl x * swapRefl 1) * (swapRefl y * swapRefl x * swapRefl y) *
          swapRefl x := by group
    _ = swapRefl (-x) * swapRefl (y * x⁻¹ * y) * swapRefl x := by rw [h1, h2]
    _ = swapRefl hurwitzGen := h3

/-- **Example `G12G13G22example` ($G_{22}$)**: $U_{22}^{-1} G_{22} U_{22} =
G_{\mathcal{I}}(L_{30}^{\mathcal{I}}, 1)$. -/
theorem conj_groupG22Q_eq_grpI_L30_1 :
    groupG22Q.map (MulAut.conj u22Unit⁻¹).toMonoidHom = grpI_L30_1 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    change primGroupQ ComplexReflectionGroup.groupG22 ≤ _
    rw [primGroupQ_def, ComplexReflectionGroup.groupG22_def, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨g, (rfl | rfl | rfl), rfl⟩
    · change (MulAut.conj u22Unit⁻¹).toMonoidHom _ ∈ grpI_L30_1
      rw [conj_inv_apply, u22Unit_conj_phaseSq, grpI_L30_1_def]
      exact swapRefl_mem_baseGroup (by simp)
    · change (MulAut.conj u22Unit⁻¹).toMonoidHom _ ∈ grpI_L30_1
      rw [conj_inv_apply, u22Unit_conj_phaseSqConjZ, grpI_L30_1_def]
      exact mul_mem (mul_mem (swapRefl_mem_baseGroup (by simp))
        (mul_mem (mul_mem (swapRefl_mem_baseGroup (by simp)) (swapRefl_mem_baseGroup (by simp)))
          (swapRefl_mem_baseGroup (by simp))))
        (swapRefl_mem_baseGroup (by simp))
    · change (MulAut.conj u22Unit⁻¹).toMonoidHom _ ∈ grpI_L30_1
      rw [conj_inv_apply, u22Unit_conj_phaseSqConjM, grpI_L30_1_def]
      exact mul_mem (mul_mem (swapRefl_mem_baseGroup (by simp)) (swapRefl_mem_baseGroup (by simp)))
        (swapRefl_mem_baseGroup (by simp))
  · rw [grpI_L30_1_def, imprimitiveReflGroup_def, Subgroup.closure_le]
    have hA_mem : complexLinEquivToQuatUnit (ComplexReflectionGroup.phaseMatrix ^ 2) ∈
        groupG22Q :=
      ⟨ComplexReflectionGroup.phaseMatrix ^ 2, Subgroup.subset_closure (by simp), rfl⟩
    have hAZ_mem : complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjZ ∈ groupG22Q :=
      ⟨ComplexReflectionGroup.phaseSqConjZ, Subgroup.subset_closure (by simp), rfl⟩
    have hAM_mem : complexLinEquivToQuatUnit ComplexReflectionGroup.phaseSqConjM ∈ groupG22Q :=
      ⟨ComplexReflectionGroup.phaseSqConjM, Subgroup.subset_closure (by simp), rfl⟩
    have hM1 : swapRefl 1 ∈ groupG22Q.map (MulAut.conj u22Unit⁻¹).toMonoidHom :=
      ⟨_, hA_mem, by rw [conj_inv_apply, u22Unit_conj_phaseSq]⟩
    have hMy : swapRefl icosGen1⁻¹ ∈ groupG22Q.map (MulAut.conj u22Unit⁻¹).toMonoidHom := by
      refine ⟨_, hAM_mem, ?_⟩
      rw [conj_inv_apply, u22Unit_conj_phaseSqConjM]
      have h := swapRefl_conj_swapRefl (1 : unitary ℍ[ℝ]) icosGen1
      rw [swapRefl_inv, one_mul, mul_one] at h
      exact h
    have hMx : swapRefl (hurwitzGen * icosGen1 * hurwitzGen) ∈
        groupG22Q.map (MulAut.conj u22Unit⁻¹).toMonoidHom := by
      refine ⟨_, hAZ_mem, ?_⟩
      rw [conj_inv_apply, u22Unit_conj_phaseSqConjZ]
      have h1 := swapRefl_conj_swapRefl (1 : unitary ℍ[ℝ]) icosGen1
      rw [swapRefl_inv, one_mul, mul_one] at h1
      rw [h1]
      have h2 := swapRefl_conj_swapRefl hurwitzGen icosGen1⁻¹
      rw [swapRefl_inv, inv_inv] at h2
      exact h2
    rintro _ (⟨b, (rfl | rfl | rfl), rfl⟩ | ⟨_, hb, _⟩)
    · exact hM1
    · rw [← u22_word_eq_swapRefl_hurwitzGen]
      exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hM1 hMx) hM1) hMy) hMx) hMy) hMx
    · refine ⟨_, mul_mem (mul_mem hA_mem hAM_mem) hA_mem, ?_⟩
      rw [map_mul, map_mul, conj_inv_apply, conj_inv_apply, u22Unit_conj_phaseSq,
        u22Unit_conj_phaseSqConjM]
      simp only [mul_assoc, swapRefl_mul_self, mul_one]
      rw [← mul_assoc, swapRefl_mul_self, one_mul]
    · exact False.elim hb

/-- $G_{22} \cong_{\mathbb{H}} G_{\mathcal{I}}(L_{30}^{\mathcal{I}}, 1)$. -/
theorem areConjugate_groupG22Q_grpI_L30_1 : AreConjugate ℍ[ℝ] groupG22Q grpI_L30_1 :=
  ⟨u22Unit⁻¹, conj_groupG22Q_eq_grpI_L30_1⟩

end ExplicitConjugacies

/-! ### 3. Direct Lemma `abcdq-lemma` Simplification & Theorem `complexprimitivesys` -/

section ClassificationTheorem

/-- **Simplification of Lemma `abcdq-lemma` for complex unitary matrices at $q = z j$ ($|z| = 1$)**
(lines 1498–1506): A complex unitary matrix $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$
preserves `orthSystem (z j)` if and only if
$(a = -\overline{d} \land b = \overline{c}) \lor (a = \overline{d} \land b = -\overline{c})$. -/
theorem complex_unitary_preserves_orthSystem_zj_iff
    {g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ} (hg : g.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    {z : ℂ} (hz : Complex.normSq z = 1) :
    (∀ V ∈ orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])),
      V.map (mulVecRightLinear ℍ[ℝ] (complexToQuatGL g).1) ∈
        orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) ↔
      (g.1 0 0 = -star (g.1 1 1) ∧ g.1 0 1 = star (g.1 1 0)) ∨
      (g.1 0 0 = star (g.1 1 1) ∧ g.1 0 1 = -star (g.1 1 0)) := by
  have hgQ : (complexToQuatGL g).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
    matComplexToQuat_mem_unitary hg
  have hconj_sys :
      (∀ V ∈ orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])),
        V.map (mulVecRightLinear ℍ[ℝ] (complexToQuatGL g).1) ∈
          orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) ↔
        IsMonomialMatrix ((zjBasisUnit z)⁻¹ * complexToQuatGL g * zjBasisUnit z).1 := by
    rw [← preserves_orthSystem_zero_iff_isMonomialMatrix]
    have h1 := isImprimitivitySystem_conj_iff (zjBasisUnit z)
      (Subgroup.zpowers ((zjBasisUnit z)⁻¹ * complexToQuatGL g * zjBasisUnit z))
      (orthSystem (0 : ℍ[ℝ]))
    rw [image_zjBasisUnit_orthSystem_zero] at h1
    have hmap : (Subgroup.zpowers ((zjBasisUnit z)⁻¹ * complexToQuatGL g * zjBasisUnit z)).map
        (MulAut.conj (zjBasisUnit z)).toMonoidHom = Subgroup.zpowers (complexToQuatGL g) := by
      rw [MonoidHom.map_zpowers]; simp [MulAut.conj_apply, mul_assoc]
    rw [hmap, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure,
      isImprimitivitySystem_closure_iff, isImprimitivitySystem_closure_iff] at h1
    simp only [Set.mem_singleton_iff, forall_eq] at h1
    have hd0 := (isOrthogonalSystem_orthSystem_quat (0 : ℍ[ℝ])).isDecomposition
    have hdz := (isOrthogonalSystem_orthSystem_quat
      (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))).isDecomposition
    exact (and_iff_right hdz).symm.trans (h1.trans (and_iff_right hd0))
  have hconjU : ((zjBasisUnit z)⁻¹ * complexToQuatGL g * zjBasisUnit z).1 ∈
      unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
    rw [Units.val_mul, Units.val_mul]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (zjBasisUnit_inv_mem_unitary z) hgQ)
      (zjBasisMat_mem_unitary z)
  rw [hconj_sys, isMonomialMatrix_of_unitary_iff hconjU]
  have hg_mat : (complexToQuatGL g).1 =
      mat2 (Quaternion.ofComplex (g.1 0 0)) (Quaternion.ofComplex (g.1 0 1))
           (Quaternion.ofComplex (g.1 1 0)) (Quaternion.ofComplex (g.1 1 1)) :=
    mat2_ext rfl rfl rfl rfl
  rw [Units.val_mul, Units.val_mul, hg_mat, zjBasisUnit_conj_mat2_complex hz]
  have hhalf : (2⁻¹ : ℝ) ≠ 0 := by norm_num
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hsplit (u v : ℂ) :
      Quaternion.ofComplex u + Quaternion.ofComplex (v * z) * (Quaternion.unitJ : ℍ[ℝ]) = 0 ↔
        u = 0 ∧ v = 0 := by
    constructor
    · intro h
      have hre := congrArg QuaternionAlgebra.re h
      have him := congrArg QuaternionAlgebra.imI h
      have hj := congrArg QuaternionAlgebra.imJ h
      have hk := congrArg QuaternionAlgebra.imK h
      simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.coe_ofComplex, Quaternion.coeComplex, Quaternion.coe_unitJ,
        Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero,
        mul_zero, add_zero, zero_add, sub_zero, mul_one] at hre him hj hk
      have hu : u = 0 := Complex.ext hre him
      have hvz : v * z = 0 := Complex.ext hj hk
      exact ⟨hu, (mul_eq_zero.mp hvz).resolve_right hz0⟩
    · rintro ⟨rfl, rfl⟩; simp
  simp only [Matrix.smul_apply, mat2_00, mat2_10, smul_eq_zero, hhalf, false_or, hsplit]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨eq_neg_of_add_eq_zero_left h1, sub_eq_zero.mp h2⟩
    · right
      have hda : g.1 1 1 = star (g.1 0 0) := sub_eq_zero.mp h2
      have hcb : g.1 1 0 = -star (g.1 0 1) := eq_neg_of_add_eq_zero_left h1
      have hbc : g.1 0 1 = -star (g.1 1 0) := by
        have h := congrArg star hcb
        rw [star_neg, star_star] at h
        rw [h, neg_neg]
      exact ⟨by simpa using congrArg star hda.symm, hbc⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [h1, neg_add_cancel], by rw [h2, sub_self]⟩
    · right
      exact ⟨by rw [h2, star_neg, star_star, add_neg_cancel],
        by rw [h1, star_star, sub_self]⟩

/-- Helper: if a complex group `G` contains a unitary element `g` whose entries satisfy
`a ≠ -star d ∧ a ≠ star d` (or violate both branches), then `G` preserves no `orthSystem (z j)`
with `|z| = 1`. -/
private lemma no_quat_imprimitivitySystem_of_lemma_and_witness
    {G : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))}
    (hlemma : ∀ S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])),
      IsImprimitivitySystem (G.map complexLinEquivToQuatUnit) S →
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])))
    {g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hg : g ∈ G) (hgU : g.IsUnitary)
    (hfail : ¬ (((complexLinEquivToComplexGL g).1 0 0 =
        -star ((complexLinEquivToComplexGL g).1 1 1) ∧
        (complexLinEquivToComplexGL g).1 0 1 = star ((complexLinEquivToComplexGL g).1 1 0)) ∨
      ((complexLinEquivToComplexGL g).1 0 0 = star ((complexLinEquivToComplexGL g).1 1 1) ∧
        (complexLinEquivToComplexGL g).1 0 1 = -star ((complexLinEquivToComplexGL g).1 1 0)))) :
    ¬ ∃ S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])),
      IsImprimitivitySystem (G.map complexLinEquivToQuatUnit) S := by
  rintro ⟨S, hS⟩
  obtain ⟨z, hz, rfl⟩ := hlemma S hS
  have hmem : complexLinEquivToQuatUnit g ∈ G.map complexLinEquivToQuatUnit := ⟨g, hg, rfl⟩
  have hpres := hS.2 _ hmem
  exact hfail ((complex_unitary_preserves_orthSystem_zj_iff
    (complexLinEquivToComplexGL_mem_unitary hgU) hz).mp hpres)

/-- $G_4$ has no quaternionic systems of imprimitivity. -/
theorem no_quat_imprimitivitySystem_groupG4Q : ¬ ∃ S, IsImprimitivitySystem groupG4Q S := by
  refine no_quat_imprimitivitySystem_of_lemma_and_witness lemma_G4_sys.2
    (Subgroup.subset_closure (by simp) :
      ComplexReflectionGroup.zaunerMatrix ∈ ComplexReflectionGroup.groupG4)
    ComplexReflectionGroup.isUnitary_zaunerMatrix ?_
  rw [val_zaunerC]
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;>
    (simp only [Matrix.smul_apply, mat2_00, mat2_11, smul_eq_mul, mul_one, Complex.star_def,
      map_mul, map_div₀, map_add, map_sub, map_one, map_ofNat, ComplexReflectionGroup.conj_cSqrt3,
      Complex.conj_I] at h1
     have hre := congrArg Complex.re h1
     simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.div_ofNat_re,
       Complex.add_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im, Complex.mul_im,
       Complex.div_ofNat_im, Complex.add_im, Complex.sub_im, Complex.one_im,
       ComplexReflectionGroup.cSqrt3_def, Complex.ofReal_re, Complex.ofReal_im] at hre
     linarith)

/-- $G_8$ has no quaternionic systems of imprimitivity. -/
theorem no_quat_imprimitivitySystem_groupG8Q : ¬ ∃ S, IsImprimitivitySystem groupG8Q S := by
  refine no_quat_imprimitivitySystem_of_lemma_and_witness lemma_G8_sys.2
    (Subgroup.subset_closure (by simp) :
      ComplexReflectionGroup.phaseMatrix ∈ ComplexReflectionGroup.groupG8)
    ComplexReflectionGroup.isUnitary_phaseMatrix ?_
  rw [val_phaseC]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;>
    (have hre := congrArg Complex.re h1; simp at hre)

/-- $G_{16}$ has no quaternionic systems of imprimitivity. -/
theorem no_quat_imprimitivitySystem_groupG16Q : ¬ ∃ S, IsImprimitivitySystem groupG16Q S := by
  refine no_quat_imprimitivitySystem_of_lemma_and_witness lemma_G16_sys.2
    (Subgroup.subset_closure (by simp) :
      ComplexReflectionGroup.icosahedralMatrix ∈ ComplexReflectionGroup.groupG16)
    ComplexReflectionGroup.isUnitary_icosahedralMatrix ?_
  rw [val_icosahedralC]
  have h5gt2 : 2 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have h5lt3 : Real.sqrt 5 < 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hspos : 0 < Real.sqrt (3 - (1 + Real.sqrt 5) / 2) := Real.sqrt_pos.mpr (by linarith)
  rintro (⟨_, h2⟩ | ⟨_, h2⟩)
  · simp only [Matrix.smul_apply, mat2_01, mat2_10, smul_eq_mul, Complex.star_def,
      ComplexReflectionGroup.icosahedralScale_def, ComplexReflectionGroup.icosahedralHalfScale_def,
      map_mul, map_div₀, map_add, map_sub, map_neg, map_one, map_ofNat,
      ComplexReflectionGroup.conj_goldenRatio, ComplexReflectionGroup.conj_icosahedralSin,
      Complex.conj_I] at h2
    have hre := congrArg Complex.re h2
    simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def,
      ComplexReflectionGroup.icosahedralSin_def, Complex.ofReal_re, Complex.ofReal_im] at hre
    nlinarith
  · simp only [Matrix.smul_apply, mat2_01, mat2_10, smul_eq_mul, Complex.star_def,
      ComplexReflectionGroup.icosahedralScale_def, ComplexReflectionGroup.icosahedralHalfScale_def,
      map_mul, map_div₀, map_add, map_sub, map_neg, map_one, map_ofNat,
      ComplexReflectionGroup.conj_goldenRatio, ComplexReflectionGroup.conj_icosahedralSin,
      Complex.conj_I] at h2
    have him := congrArg Complex.im h2
    simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      ComplexReflectionGroup.goldenRatio_def, ComplexReflectionGroup.cSqrt5_def,
      ComplexReflectionGroup.icosahedralSin_def, Complex.ofReal_re, Complex.ofReal_im] at him
    nlinarith

/-- Non-existence of quaternionic systems of imprimitivity for all 16 remaining primitive groups
via monotonicity along Figure `GjInclusions`. -/
theorem no_quat_imprimitivitySystem_groupG5Q : ¬ ∃ S, IsImprimitivitySystem groupG5Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG4Q ⟨S, h.anti groupG4Q_le_groupG5Q⟩
theorem no_quat_imprimitivitySystem_groupG6Q : ¬ ∃ S, IsImprimitivitySystem groupG6Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG4Q ⟨S, h.anti groupG4Q_le_groupG6Q⟩
theorem no_quat_imprimitivitySystem_groupG7Q : ¬ ∃ S, IsImprimitivitySystem groupG7Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG5Q ⟨S, h.anti groupG5Q_le_groupG7Q⟩
theorem no_quat_imprimitivitySystem_groupG9Q : ¬ ∃ S, IsImprimitivitySystem groupG9Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG8Q ⟨S, h.anti groupG8Q_le_groupG9Q⟩
theorem no_quat_imprimitivitySystem_groupG10Q : ¬ ∃ S, IsImprimitivitySystem groupG10Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG8Q ⟨S, h.anti groupG8Q_le_groupG10Q⟩
theorem no_quat_imprimitivitySystem_groupG11Q : ¬ ∃ S, IsImprimitivitySystem groupG11Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG9Q ⟨S, h.anti groupG9Q_le_groupG11Q⟩
theorem no_quat_imprimitivitySystem_groupG14Q : ¬ ∃ S, IsImprimitivitySystem groupG14Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG5Q ⟨S, h.anti groupG5Q_le_groupG14Q⟩
theorem no_quat_imprimitivitySystem_groupG15Q : ¬ ∃ S, IsImprimitivitySystem groupG15Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG14Q ⟨S, h.anti groupG14Q_le_groupG15Q⟩
theorem no_quat_imprimitivitySystem_groupG17Q : ¬ ∃ S, IsImprimitivitySystem groupG17Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG16Q ⟨S, h.anti groupG16Q_le_groupG17Q⟩
theorem no_quat_imprimitivitySystem_groupG18Q : ¬ ∃ S, IsImprimitivitySystem groupG18Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG16Q ⟨S, h.anti groupG16Q_le_groupG18Q⟩
theorem no_quat_imprimitivitySystem_groupG19Q : ¬ ∃ S, IsImprimitivitySystem groupG19Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG17Q ⟨S, h.anti groupG17Q_le_groupG19Q⟩
theorem no_quat_imprimitivitySystem_groupG20Q : ¬ ∃ S, IsImprimitivitySystem groupG20Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG4Q ⟨S, h.anti groupG4Q_le_groupG20Q⟩
theorem no_quat_imprimitivitySystem_groupG21Q : ¬ ∃ S, IsImprimitivitySystem groupG21Q S :=
  fun ⟨S, h⟩ ↦ no_quat_imprimitivitySystem_groupG20Q ⟨S, h.anti groupG20Q_le_groupG21Q⟩

/-- Complete classification of quaternionic systems of imprimitivity for $G_{12}$. -/
theorem isImprimitivitySystem_groupG12Q_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem groupG12Q S ↔
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) :=
  ⟨lemma_G12_sys.2 S, fun ⟨_, hz, hS⟩ ↦ hS ▸ isImprimitivitySystem_groupG12Q_zj hz⟩

/-- Complete classification of quaternionic systems of imprimitivity for $G_{13}$. -/
theorem isImprimitivitySystem_groupG13Q_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem groupG13Q S ↔
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) :=
  ⟨fun hS ↦ lemma_G12_sys.2 S (hS.anti groupG12Q_le_groupG13Q),
   fun ⟨_, hz, hS⟩ ↦ hS ▸ isImprimitivitySystem_groupG13Q_zj hz⟩

/-- Complete classification of quaternionic systems of imprimitivity for $G_{22}$. -/
theorem isImprimitivitySystem_groupG22Q_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem groupG22Q S ↔
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])) :=
  ⟨lemma_G22_sys.2 S, fun ⟨_, hz, hS⟩ ↦ hS ▸ isImprimitivitySystem_groupG22Q_zj hz⟩

/-- **Theorem `complexprimitivesys`** (lines 1412–1429) and **Table `ComplexSystems-table`**
(primitive rows): Complete classification of quaternionic systems of imprimitivity and explicit
unitary conjugacies for all 19 primitive complex reflection groups $G_4, \dots, G_{22}$. -/
theorem theorem_complexprimitivesys :
    (∀ S, IsImprimitivitySystem groupG12Q S ↔
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) ∧
    (∀ S, IsImprimitivitySystem groupG13Q S ↔
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) ∧
    (∀ S, IsImprimitivitySystem groupG22Q S ↔
      ∃ z : ℂ, Complex.normSq z = 1 ∧
        S = orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ]))) ∧
    AreConjugate ℍ[ℝ] groupG12Q grpT_L12_1 ∧
    AreConjugate ℍ[ℝ] groupG13Q grpO_L18_1 ∧
    AreConjugate ℍ[ℝ] groupG22Q grpI_L30_1 ∧
    (¬ ∃ S, IsImprimitivitySystem groupG4Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG5Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG6Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG7Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG8Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG9Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG10Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG11Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG14Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG15Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG16Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG17Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG18Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG19Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG20Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG21Q S) :=
  ⟨isImprimitivitySystem_groupG12Q_iff, isImprimitivitySystem_groupG13Q_iff,
   isImprimitivitySystem_groupG22Q_iff, areConjugate_groupG12Q_grpT_L12_1,
   areConjugate_groupG13Q_grpO_L18_1, areConjugate_groupG22Q_grpI_L30_1,
   no_quat_imprimitivitySystem_groupG4Q, no_quat_imprimitivitySystem_groupG5Q,
   no_quat_imprimitivitySystem_groupG6Q, no_quat_imprimitivitySystem_groupG7Q,
   no_quat_imprimitivitySystem_groupG8Q, no_quat_imprimitivitySystem_groupG9Q,
   no_quat_imprimitivitySystem_groupG10Q, no_quat_imprimitivitySystem_groupG11Q,
   no_quat_imprimitivitySystem_groupG14Q, no_quat_imprimitivitySystem_groupG15Q,
   no_quat_imprimitivitySystem_groupG16Q, no_quat_imprimitivitySystem_groupG17Q,
   no_quat_imprimitivitySystem_groupG18Q, no_quat_imprimitivitySystem_groupG19Q,
   no_quat_imprimitivitySystem_groupG20Q, no_quat_imprimitivitySystem_groupG21Q⟩

/-- **Example `collineationsystems`** (lines 1389–1401): The 19 primitive groups all have the same
(empty) set of complex systems of imprimitivity within their tetrahedral, octahedral, and
icosahedral collineation families, whereas quaternionic systems of imprimitivity distinguish
$G_{12}, G_{13}$ (octahedral) and $G_{22}$ (icosahedral) — each having infinitely many systems —
from the remaining 16 groups, which have none. -/
theorem example_collineationsystems :
    (¬ ∃ S, IsImprimitivitySystem groupG12C S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG13C S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG8C S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG22C S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG16C S) ∧
    Set.Infinite {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem groupG12Q S} ∧
    Set.Infinite {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem groupG13Q S} ∧
    Set.Infinite {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem groupG22Q S} ∧
    (¬ ∃ S, IsImprimitivitySystem groupG8Q S) ∧
    (¬ ∃ S, IsImprimitivitySystem groupG16Q S) := by
  have hinf (G : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ)
      (h : ∀ z : ℂ, Complex.normSq z = 1 →
        IsImprimitivitySystem G
          (orthSystem (Quaternion.ofComplex z * (Quaternion.unitJ : ℍ[ℝ])))) :
      Set.Infinite {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) | IsImprimitivitySystem G S} := by
    let f : ℕ → Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) := fun n ↦
      orthSystem (Quaternion.ofComplex
        ⟨Real.cos (1 / ((n : ℝ) + 2)), Real.sin (1 / ((n : ℝ) + 2))⟩ *
        (Quaternion.unitJ : ℍ[ℝ]))
    have hf_mem : ∀ n : ℕ, f n ∈ {S | IsImprimitivitySystem G S} := fun n ↦ by
      apply h
      rw [Complex.normSq_apply]
      simpa [sq] using Real.cos_sq_add_sin_sq (1 / ((n : ℝ) + 2))
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have h1 : 0 < 1 / ((m : ℝ) + 2) := by positivity
      have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hlt1 : 1 / ((m : ℝ) + 2) < Real.pi / 2 := by
        have : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hle : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith [Real.pi_gt_three]
      have hlt2 : 1 / ((n : ℝ) + 2) < Real.pi / 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith [Real.pi_gt_three]
      have hcos_pos_m : 0 < Real.cos (1 / ((m : ℝ) + 2)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt1⟩
      have hcos_pos_n : 0 < Real.cos (1 / ((n : ℝ) + 2)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt2⟩
      have hns_m : Quaternion.normSq (Quaternion.ofComplex
          ⟨Real.cos (1 / ((m : ℝ) + 2)), Real.sin (1 / ((m : ℝ) + 2))⟩ *
          (Quaternion.unitJ : ℍ[ℝ])) = 1 := by
        rw [map_mul, (Quaternion.mem_unitary_iff_normSq_eq_one _).mp Quaternion.unitJ.2, mul_one]
        simp only [Quaternion.normSq_def', Quaternion.coe_ofComplex, Quaternion.coeComplex,
          sq, zero_mul, add_zero]
        linarith [Real.cos_sq_add_sin_sq (1 / ((m : ℝ) + 2))]
      have hns_n : Quaternion.normSq (Quaternion.ofComplex
          ⟨Real.cos (1 / ((n : ℝ) + 2)), Real.sin (1 / ((n : ℝ) + 2))⟩ *
          (Quaternion.unitJ : ℍ[ℝ])) = 1 := by
        rw [map_mul, (Quaternion.mem_unitary_iff_normSq_eq_one _).mp Quaternion.unitJ.2, mul_one]
        simp only [Quaternion.normSq_def', Quaternion.coe_ofComplex, Quaternion.coeComplex,
          sq, zero_mul, add_zero]
        linarith [Real.cos_sq_add_sin_sq (1 / ((n : ℝ) + 2))]
      have hcases := (doublecountinprop_quat.2.2 _ _ hns_m.le hns_n.le).mp hmn
      rcases hcases with heq | ⟨_, hneg⟩
      · have hcos_eq : Real.cos (1 / ((n : ℝ) + 2)) = Real.cos (1 / ((m : ℝ) + 2)) := by
          have := congrArg QuaternionAlgebra.imJ heq
          simpa [Quaternion.coe_ofComplex, Quaternion.coeComplex] using this
        have harg : 1 / ((n : ℝ) + 2) = 1 / ((m : ℝ) + 2) :=
          Real.injOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨by linarith, by linarith [Real.pi_pos]⟩ hcos_eq
        have hcast : (m : ℝ) = (n : ℝ) := by
          have hm0 : ((m : ℝ) + 2) ≠ 0 := by positivity
          have hn0 : ((n : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hm0, hn0] at harg
          linarith
        exact Nat.cast_injective hcast
      · exfalso
        have hj := congrArg QuaternionAlgebra.imJ hneg
        simp [Quaternion.coe_ofComplex, Quaternion.coeComplex] at hj
        rw [one_div] at hcos_pos_m hcos_pos_n
        linarith
    exact Set.infinite_of_injective_forall_mem hf_inj hf_mem
  exact ⟨no_complex_imprimitivitySystem_groupG12C, no_complex_imprimitivitySystem_groupG13C,
    no_complex_imprimitivitySystem_groupG8C, no_complex_imprimitivitySystem_groupG22C,
    no_complex_imprimitivitySystem_groupG16C,
    hinf groupG12Q (fun _ hz ↦ isImprimitivitySystem_groupG12Q_zj hz),
    hinf groupG13Q (fun _ hz ↦ isImprimitivitySystem_groupG13Q_zj hz),
    hinf groupG22Q (fun _ hz ↦ isImprimitivitySystem_groupG22Q_zj hz),
    no_quat_imprimitivitySystem_groupG8Q, no_quat_imprimitivitySystem_groupG16Q⟩

end ClassificationTheorem

end Papers.arxiv_2601_17075
end

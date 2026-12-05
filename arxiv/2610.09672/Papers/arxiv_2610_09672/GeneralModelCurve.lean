module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2610_09672.CharacteristicCubicEnumeration
public import Papers.arxiv_2610_09672.RestrictedModel

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Projectivization.AffineChart

/-!
# One-Parameter General Model Curve `C_c` and Complete Curve-Type Determination

This module formalizes the one-parameter general model `C_c` (`c ∈ Fˣ`) for Hermitian-relative
plane curves `C_{a,b}` with `a, b ≠ 0` over a finite field `F` of square cardinality `q`,
connecting `𝔽_q`-rational points, `√q`-lines, and rational inflexions on `C_c` to the root
structure of `P_{U_c}(λ) = f_c(λ)` (`U_c = M_c⁻¹ M_c^*`) and determining `(N_q(C_c), I_q(C_c))`
across all five cases of `f_c`, under standard Lean axioms.

## Main declarations

* `ccRawMatrix`, `ccMatrix`, `aeval_curvePoly_ccMatrix`,
  `areProjectivelyEquivalentCurve_cabMatrix_ccMatrix`,
  `areProjectivelyEquivalentCurve_ccMatrix_cabMatrix`, `val_tangentMatrix_ccMatrix`,
  `charpoly_tangentMatrix_ccMatrix`, `curveRatPoints_ccMatrix_inter_zeroSet_X2`,
  `not_isRatInflexion_mk_coord0_ccMatrix`, `not_isRatInflexion_mk_coord1_ccMatrix`
* `ccNormOneSet`, `ccNormNeOneSet`, `ccSqrtLineSet`, `ncard_ccNormOneSet`, `ncard_ccNormNeOneSet`,
  `ncard_affineFiber_of_mem_ccNormNeOneSet`, `ccNormOneSet_sqrtLine_equiv`,
  `ratPointCount_ccMatrix_eq`, `ratPointCount_ge_of_exists_not_isRatInflexion`
* `ccEigenvec`, `mulVec_tangentMatrix_ccEigenvec`, `mulVec_tangentMatrix_ccMatrix_affine_iff`,
  `isRoot_charCubic_of_mk_affine_mem_ratInflexionPoints_ccMatrix`,
  `isRoot_charCubic_and_pow_eq_one_of_mem_ccSqrtLineSet`,
  `inv_ccMatrix_mul_sigmaConjTranspose_tangentMatrix_mul`,
  `charpoly_sigmaConjTranspose_tangentMatrix_ccMatrix`,
  `exists_isRoot_charpoly_tangentMatrix_pow_sqrtCard_eq_inv`,
  `exists_eigenvalue_tangentMatrix_pow_sqrtCard_eq_inv`,
  `charpoly_tangentMatrix_ccMatrix_five_cases`
* `eval_ccEigenvec_curvePoly_ccMatrix_of_pow_eq_one`,
  `pow_eq_one_and_mem_ratInflexionPoints_of_sq_dvd_charCubic`,
  `mem_ccSqrtLineSet_of_isRoot_charCubic_of_pow_eq_one`, `ncard_ccSqrtLineSet_eq`,
  `ccSqrtLineSet_and_ratInflexionPoints_of_caseV`, `ratInflexionPoints_of_caseIII`,
  `curveType_ccMatrix_of_caseI`, `curveType_ccMatrix_of_caseII`, `curveType_ccMatrix_of_caseIII`,
  `curveType_ccMatrix_of_caseIV`, `curveType_ccMatrix_of_caseV`, `charCubic_cases_exclusive`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`, Section 4,
  lines 515--779 and Theorem `\label{Cctable}` lines 1291--1319).
-/

public section

open scoped Polynomial Matrix LinearAlgebra.Projectivization
open Matrix (GeneralLinearGroup)

namespace Papers.arxiv_2610_09672

section Helpers
variable {F : Type*} [Field F] [Fintype F]

private lemma sqrtCard_ne_zero (hq : IsSquare (Fintype.card F)) : sqrtCard F ≠ 0 := by
  have := two_le_sqrtCard hq; omega
private lemma one_le_sqrtCard (hq : IsSquare (Fintype.card F)) : 1 ≤ sqrtCard F := by
  have := two_le_sqrtCard hq; omega
private lemma sqrtCard_add_one_le_card (hq : IsSquare (Fintype.card F)) :
    sqrtCard F + 1 ≤ Fintype.card F := by
  rw [← sqrtCard_sq hq]; nlinarith [two_le_sqrtCard hq]
private lemma pow_sqrtCard_eq_pow_sub_one_mul (hq : IsSquare (Fintype.card F)) (x : F) :
    x ^ sqrtCard F = x ^ (sqrtCard F - 1) * x := by
  conv_lhs => rw [← Nat.sub_add_cancel (one_le_sqrtCard hq), pow_succ]
private lemma neg_one_pow_sqrtCard_sub_one (hq : IsSquare (Fintype.card F)) :
    (-1 : F) ^ (sqrtCard F - 1) = 1 :=
  mul_right_cancel₀ (neg_ne_zero.mpr one_ne_zero) <| by
    rw [← pow_sqrtCard_eq_pow_sub_one_mul hq (-1 : F), neg_one_pow_sqrtCard hq, one_mul]
private lemma neg_pow_sqrtCard_add_one (hq : IsSquare (Fintype.card F)) (x : F) :
    (-x) ^ (sqrtCard F + 1) = x ^ (sqrtCard F + 1) := by
  rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_sqrtCard_add_one hq, one_mul]

omit [Fintype F] in
private lemma mk_coordVec0_ne_mk_coordVec1 :
    Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp) ≠
      Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp) := fun heq ↦ by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
  have hc1 : c = 0 := by simpa using congrFun hc 1
  exact zero_ne_one (by simpa [hc1] using congrFun hc 0 : (0 : F) = 1)

omit [Fintype F] in
private lemma mk_affineVec_injective :
    Function.Injective (fun p : F × F ↦
      Projectivization.mk F (![p.1, p.2, 1] : Fin 3 → F) (by simp)) := fun p₁ p₂ heq ↦ by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
  have hc2 : c = 1 := by simpa using congrFun hc 2
  exact Prod.ext (by simpa [hc2] using (congrFun hc 0).symm)
    (by simpa [hc2] using (congrFun hc 1).symm)

omit [Fintype F] in
private lemma zeroSet_X2_eq_compl_affineOpen :
    ((MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F) =
      (Projectivization.affineOpen (K := F) (2 : Fin 3))ᶜ := by
  ext P; induction P using Projectivization.ind with | h v hv =>
  rw [Set.mem_compl_iff, Projectivization.mk_mem_affineOpen_iff, not_not,
    (MvPolynomial.isHomogeneous_X F (2 : Fin 3)).mem_projectiveZeroSet_mk_iff hv,
    MvPolynomial.aeval_X]

private lemma add_pow_sqrtCard_of_algebra {K : Type*} [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (x y : K) :
    (x + y) ^ sqrtCard F = x ^ sqrtCard F + y ^ sqrtCard F := by
  obtain ⟨_, _, hp, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  have : CharP K (ringChar F) := ⟨fun n ↦ by
    rw [← map_natCast (algebraMap F K),
      map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective,
      CharP.cast_eq_zero_iff F (ringChar F)]⟩
  have : ExpChar K (ringChar F) := ExpChar.prime hp
  rw [hsqrt, add_pow_expChar_pow]

omit [Fintype F] in
private lemma exists_mulVec_eq_smul_iff_isRoot_charpoly {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (lam : K) :
    (∃ v : Fin 3 → K, v ≠ 0 ∧ M *ᵥ v = lam • v) ↔ M.charpoly.IsRoot lam := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hsc : (Matrix.scalar (Fin 3) lam - M) *ᵥ v = lam • v - M *ᵥ v := by
    rw [Matrix.sub_mulVec]; congr 1; ext i; simp [Matrix.scalar_apply]
  rw [hsc, sub_eq_zero, eq_comm]

omit [Fintype F] in
private lemma isRoot_prod_three_iff {a b d x : F} :
    ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C d)).IsRoot x ↔ x = a ∨ x = b ∨ x = d := by
  simp [Polynomial.IsRoot.def, sub_eq_zero, or_assoc]

omit [Fintype F] in
private lemma derivative_prod_three_eval_first {a b d : F} (hab : a ≠ b) (had : a ≠ d) :
    (Polynomial.derivative ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C d))).eval a ≠ 0 := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_one, one_mul,
    zero_mul, add_zero]
  exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr had)

omit [Fintype F] in
private lemma derivative_prod_three_eval_ne_zero {a b d x : F}
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) (hx : x = a ∨ x = b ∨ x = d) :
    (Polynomial.derivative ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C d))).eval x ≠ 0 := by
  rcases hx with hxa | hxb | hxd
  · subst hxa; exact derivative_prod_three_eval_first hab had
  · subst hxb
    rw [show (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C x) *
        (Polynomial.X - Polynomial.C d) =
      (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C d) by ring]
    exact derivative_prod_three_eval_first hab.symm hbd
  · subst hxd
    rw [show (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C x) =
      (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) by ring]
    exact derivative_prod_three_eval_first had.symm hbd.symm

omit [Fintype F] in
private lemma not_isRoot_of_irreducible_deg_three {p : F[X]} (hirr : Irreducible p)
    (hdeg : p.natDegree = 3) (x : F) : ¬ p.IsRoot x := fun hr ↦ by
  obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  rcases hirr.isUnit_or_isUnit hq_eq with hu1 | hu2
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
    rw [Polynomial.natDegree_X_sub_C] at this; omega
  · rw [hq_eq, (Polynomial.monic_X_sub_C x).natDegree_mul'
      (right_ne_zero_of_mul (hq_eq ▸ hirr.ne_zero)), Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_eq_zero_of_isUnit hu2] at hdeg
    omega

omit [Fintype F] in
private lemma sq_X_sub_C_dvd_iff_isRoot_and_derivative_eval_eq_zero {p : F[X]} {a : F} :
    (Polynomial.X - Polynomial.C a) ^ 2 ∣ p ↔
      p.IsRoot a ∧ (Polynomial.derivative p).eval a = 0 := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨hr, hd⟩ ↦ ?_⟩
  · subst hq; simp [sq, Polynomial.IsRoot.def, Polynomial.derivative_mul, mul_assoc]
  · obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    obtain ⟨r, hr'⟩ := Polynomial.dvd_iff_isRoot.mpr
      (by simpa [Polynomial.IsRoot.def, Polynomial.derivative_mul] using hd : q.IsRoot a)
    exact ⟨r, by rw [hr', sq, mul_assoc]⟩

end Helpers

/-! ### 1. One-Parameter Model `C_c` (`M_c`) and Tangent Matrix `U_c` -/

section CcMatrixDefs
variable {F : Type*} [Field F]

/-- Raw `3 × 3` matrix `!![0, 0, 1; -c, 0, 0; c, -1, 0]` defining the curve `C_c`. -/
def ccRawMatrix (c : F) : Matrix (Fin 3) (Fin 3) F := !![0, 0, 1; -c, 0, 0; c, -1, 0]
/-- Definitional unfolding of `ccRawMatrix`. -/
theorem ccRawMatrix_def (c : F) :
    ccRawMatrix c = !![0, 0, 1; -c, 0, 0; c, -1, 0] := by rfl
/-- The determinant of `ccRawMatrix c` equals `c`. -/
@[simp] theorem det_ccRawMatrix (c : F) : (ccRawMatrix c).det = c := by
  rw [ccRawMatrix_def, Matrix.det_fin_three]; simp

/-- Invertible matrix `M_c ∈ GL(3, F)` associated with the curve `C_c` for `c ≠ 0`. -/
noncomputable def ccMatrix {c : F} (hc : c ≠ 0) : GeneralLinearGroup (Fin 3) F where
  val := ccRawMatrix c
  inv := !![0, -c⁻¹, 0; 0, -1, -1; 1, 0, 0]
  val_inv := by
    rw [ccRawMatrix_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hc]
  inv_val := by
    rw [ccRawMatrix_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hc]
/-- Underlying matrix of `ccMatrix hc`. -/
@[simp, grind =] theorem val_ccMatrix {c : F} (hc : c ≠ 0) :
    (ccMatrix hc).1 = ccRawMatrix c := by rfl
/-- Explicit inverse matrix of `ccMatrix hc`. -/
theorem val_inv_ccMatrix {c : F} (hc : c ≠ 0) :
    ((ccMatrix hc)⁻¹).1 = !![0, -c⁻¹, 0; 0, -1, -1; 1, 0, 0] := by rfl

end CcMatrixDefs

section CcBasic
variable {F : Type*} [Field F] [Fintype F]

/-- Evaluation of `curvePoly (ccMatrix hc).1` in any commutative `F`-algebra `R`:
`x^{√q} z - c x y^{√q} + c x z^{√q} - y z^{√q}`. -/
theorem aeval_curvePoly_ccMatrix {R : Type*} [CommRing R] [Algebra F R]
    {c : F} (hc : c ≠ 0) (v : Fin 3 → R) :
    MvPolynomial.aeval v (curvePoly (ccMatrix hc).1) =
      v 0 ^ sqrtCard F * v 2 - algebraMap F R c * v 0 * v 1 ^ sqrtCard F +
        algebraMap F R c * v 0 * v 2 ^ sqrtCard F - v 1 * v 2 ^ sqrtCard F := by
  rw [val_ccMatrix, ccRawMatrix_def, aeval_curvePoly, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp; ring

/-- Base-field evaluation of `curvePoly (ccMatrix hc).1`:
`x^{√q} z - c x y^{√q} + c x z^{√q} - y z^{√q}`. -/
theorem eval_curvePoly_ccMatrix {c : F} (hc : c ≠ 0) (v : Fin 3 → F) :
    MvPolynomial.eval v (curvePoly (ccMatrix hc).1) =
      v 0 ^ sqrtCard F * v 2 - c * v 0 * v 1 ^ sqrtCard F +
        c * v 0 * v 2 ^ sqrtCard F - v 1 * v 2 ^ sqrtCard F := by
  simpa using aeval_curvePoly_ccMatrix (R := F) hc v

/-- Every curve `C_{a,b}` with `a ≠ 0` and `b ≠ 0` is projectively equivalent to `C_c` for
`c = b * (a / b) ^ (sqrtCard F - 1)` via `T = diag(b a^{√q}, -b^{√q}, 1)`. -/
theorem areProjectivelyEquivalentCurve_cabMatrix_ccMatrix (hq : IsSquare (Fintype.card F))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    AreProjectivelyEquivalentCurve (cabMatrix ha b)
      (ccMatrix (mul_ne_zero hb (pow_ne_zero (sqrtCard F - 1) (div_ne_zero ha hb)))) := by
  have har : a ^ sqrtCard F ≠ 0 := pow_ne_zero _ ha
  have hbr : b ^ sqrtCard F ≠ 0 := pow_ne_zero _ hb
  have habr : a * b ^ sqrtCard F ≠ 0 := mul_ne_zero ha hbr
  have hc_val : b * (a / b) ^ (sqrtCard F - 1) =
      (a * b ^ sqrtCard F)⁻¹ * (b ^ 2 * a ^ sqrtCard F) := by
    rw [div_pow, inv_mul_eq_div, eq_div_iff habr]
    calc b * (a ^ (sqrtCard F - 1) / b ^ (sqrtCard F - 1)) * (a * b ^ sqrtCard F)
        = b * (a ^ (sqrtCard F - 1) * a) *
            ((b ^ (sqrtCard F - 1) * b) / b ^ (sqrtCard F - 1)) := by
          rw [← pow_sqrtCard_eq_pow_sub_one_mul hq b]; ring
      _ = b ^ 2 * a ^ sqrtCard F := by
          rw [← pow_sqrtCard_eq_pow_sub_one_mul hq a,
            mul_div_cancel_left₀ b (pow_ne_zero _ hb)]; ring
  let T : GeneralLinearGroup (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal ![b * a ^ sqrtCard F, -(b ^ sqrtCard F), 1])
    (by simp [Matrix.det_diagonal, Fin.prod_univ_three, hb, har, hbr])
  refine (areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq _ _).mp <|
    (areProjectivelyCongruent_iff hq).mpr ⟨T, (Units.mk0 (a * b ^ sqrtCard F) habr)⁻¹, ?_⟩
  ext i j
  rw [val_ccMatrix, ccRawMatrix_def, hc_val]
  simp only [val_cabMatrix, cabRawMatrix_def, T, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    Matrix.sigmaCongruence_def, Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
    Units.val_mk0, Matrix.mul_apply, Matrix.sigmaConjTranspose_apply, halfFrobenius_apply,
    Fin.sum_univ_three]
  have hd0 : (b * a ^ sqrtCard F) ^ sqrtCard F = a * b ^ sqrtCard F := by
    rw [mul_pow, pow_sqrtCard_pow_sqrtCard hq, mul_comm]
  have hd1 : (-(b ^ sqrtCard F)) ^ sqrtCard F = -b := by
    rw [neg_pow_sqrtCard hq, pow_sqrtCard_pow_sqrtCard hq]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, zero_pow (sqrtCard_ne_zero hq),
      hd0, hd1] <;>
    field_simp [ha, hbr] <;> simp

/-- Existential form: every curve `C_{a,b}` with `a, b ≠ 0` is projectively equivalent to `C_c`
for some `c ≠ 0`. -/
theorem exists_areProjectivelyEquivalentCurve_cabMatrix_ccMatrix
    (hq : IsSquare (Fintype.card F)) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (c : F) (hc : c ≠ 0), AreProjectivelyEquivalentCurve (cabMatrix ha b) (ccMatrix hc) :=
  ⟨_, _, areProjectivelyEquivalentCurve_cabMatrix_ccMatrix hq ha hb⟩

/-- Converse realization: every curve `C_c` with `c ≠ 0` is projectively equivalent to `C_{c,c}`. -/
theorem areProjectivelyEquivalentCurve_ccMatrix_cabMatrix (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    AreProjectivelyEquivalentCurve (ccMatrix hc) (cabMatrix hc c) := by
  have hEq := (areProjectivelyEquivalentCurve_cabMatrix_ccMatrix hq hc hc).symm
  have hmat : ccMatrix (mul_ne_zero hc (pow_ne_zero (sqrtCard F - 1) (div_ne_zero hc hc))) =
      ccMatrix hc := Units.ext (by simp [ccRawMatrix_def, div_self hc])
  rwa [hmat] at hEq

/-- Explicit formula `!![0, 0, c⁻¹; -1, 0, 1; 0, -(c^{√q}), c^{√q}]` for `U_c = M_c⁻¹ M_c^*`. -/
theorem val_tangentMatrix_ccMatrix (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    (tangentMatrix hq (ccMatrix hc)).1 =
      !![0, 0, c⁻¹; -1, 0, 1; 0, -(c ^ sqrtCard F), c ^ sqrtCard F] := by
  rw [val_tangentMatrix, val_inv_ccMatrix, val_ccMatrix, ccRawMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.sigmaConjTranspose_apply, halfFrobenius_apply,
      Fin.sum_univ_three, zero_pow (sqrtCard_ne_zero hq), neg_pow_sqrtCard hq]

/-- The characteristic polynomial of `U_c = M_c⁻¹ M_c^*` equals `charCubic hq c`. -/
theorem charpoly_tangentMatrix_ccMatrix (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    (tangentMatrix hq (ccMatrix hc)).1.charpoly = charCubic hq c := by
  rw [val_tangentMatrix_ccMatrix hq hc, Matrix.charpoly, Matrix.det_fin_three, charCubic_eq]
  have hmul : c⁻¹ * c ^ sqrtCard F = c ^ (sqrtCard F - 1) := by
    rw [pow_sqrtCard_eq_pow_sub_one_mul hq c, mul_comm _ c, inv_mul_cancel_left₀ hc]
  simp only [Fin.isValue, Matrix.charmatrix_apply_eq, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, map_zero, sub_zero, Matrix.cons_val_one,
    Matrix.cons_val, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.charmatrix_apply_ne,
    map_one, mul_neg, mul_one, map_neg, neg_neg, neg_mul, sub_neg_eq_add, zero_ne_one,
    neg_zero, one_ne_zero, zero_mul, mul_zero, add_zero]
  rw [← Polynomial.C_mul, hmul]
  ring

/-- The coordinate point `[1 : 0 : 0]` lies on `C_c(𝔽_q)`. -/
theorem mk_coord0_mem_curveRatPoints_ccMatrix (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp) ∈ curveRatPoints (ccMatrix hc) := by
  rw [mem_curveRatPoints_mk_iff, eval_curvePoly_ccMatrix]; simp [zero_pow (sqrtCard_ne_zero hq)]

/-- The coordinate point `[0 : 1 : 0]` lies on `C_c(𝔽_q)`. -/
theorem mk_coord1_mem_curveRatPoints_ccMatrix (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp) ∈ curveRatPoints (ccMatrix hc) := by
  rw [mem_curveRatPoints_mk_iff, eval_curvePoly_ccMatrix]; simp [zero_pow (sqrtCard_ne_zero hq)]

/-- The curve `C_c(𝔽_q)` meets the line `X_2 = 0` exclusively at `[1 : 0 : 0]` and `[0 : 1 : 0]`. -/
theorem curveRatPoints_ccMatrix_inter_zeroSet_X2 (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    curveRatPoints (ccMatrix hc) ∩
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F =
      {Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp),
        Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp)} := by
  ext P; induction P using Projectivization.ind with | h v hv =>
  rw [Set.mem_inter_iff, mem_curveRatPoints_mk_iff, eval_curvePoly_ccMatrix,
    (MvPolynomial.isHomogeneous_X F (2 : Fin 3)).mem_projectiveZeroSet_mk_iff hv,
    MvPolynomial.aeval_X]
  refine ⟨fun ⟨hcurve, hv2⟩ ↦ ?_, ?_⟩
  · rw [hv2, zero_pow (sqrtCard_ne_zero hq)] at hcurve
    simp only [mul_zero, zero_sub, add_zero, sub_zero, neg_eq_zero] at hcurve
    rcases mul_eq_zero.mp hcurve with hcv0 | hv1pow
    · have hv0 : v 0 = 0 := (mul_eq_zero.mp hcv0).resolve_left hc
      exact Or.inr <| Set.mem_singleton_iff.mpr <|
        (Projectivization.mk_eq_mk_iff' F v _ hv _).mpr ⟨v 1, funext fun i ↦ by
          fin_cases i <;> simp [hv0, hv2]⟩
    · have hv1 : v 1 = 0 := (pow_eq_zero_iff (sqrtCard_ne_zero hq)).mp hv1pow
      exact Or.inl <| Set.mem_singleton_iff.mpr <|
        (Projectivization.mk_eq_mk_iff' F v _ hv _).mpr ⟨v 0, funext fun i ↦ by
          fin_cases i <;> simp [hv1, hv2]⟩
  · rintro (h0 | h1) <;>
    · obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' F v _ hv _).mp
        (Set.mem_singleton_iff.mp ‹_›)
      simp [← congrFun hu 0, ← congrFun hu 1, ← congrFun hu 2, zero_pow (sqrtCard_ne_zero hq)]

/-- There are `2` rational points on `C_c(𝔽_q)` lying on the line `X_2 = 0`. -/
theorem ncard_curveRatPoints_ccMatrix_inter_zeroSet_X2 (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    (curveRatPoints (ccMatrix hc) ∩
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F).ncard = 2 := by
  rw [curveRatPoints_ccMatrix_inter_zeroSet_X2 hq hc]
  exact Set.ncard_pair mk_coordVec0_ne_mk_coordVec1

/-- The point `[1 : 0 : 0]` on `X_2 = 0` is not a rational inflexion of `C_c`. -/
theorem not_isRatInflexion_mk_coord0_ccMatrix (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    ¬ IsRatInflexion (ccMatrix hc)
      (Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp)) := by
  rw [isRatInflexion_iff_exists_smul_tangentMatrix hq (ccMatrix hc) _
    (mk_coord0_mem_curveRatPoints_ccMatrix hq hc), val_tangentMatrix_ccMatrix hq hc]
  rintro ⟨μ, hμ⟩; have h1 := congrFun hμ 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1

/-- The point `[0 : 1 : 0]` on `X_2 = 0` is not a rational inflexion of `C_c`. -/
theorem not_isRatInflexion_mk_coord1_ccMatrix (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    ¬ IsRatInflexion (ccMatrix hc)
      (Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp)) := by
  rw [isRatInflexion_iff_exists_smul_tangentMatrix hq (ccMatrix hc) _
    (mk_coord1_mem_curveRatPoints_ccMatrix hq hc), val_tangentMatrix_ccMatrix hq hc]
  rintro ⟨μ, hμ⟩; have h2 := congrFun hμ 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_ne_zero _ hc] at h2

/-- Affine points of `C_c(𝔽_q)` (`X_2 ≠ 0`) are images `[x : y : 1]` of pairs `(x, y)` satisfying
`x^{√q} - c * (y^{√q} - 1) * x - y = 0`. -/
theorem curveRatPoints_ccMatrix_diff_zeroSet_X2 {c : F} (hc : c ≠ 0) :
    curveRatPoints (ccMatrix hc) \
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F =
      (fun p : F × F ↦ Projectivization.mk F (![p.1, p.2, 1] : Fin 3 → F) (by simp)) ''
        {p : F × F | p.1 ^ sqrtCard F - c * (p.2 ^ sqrtCard F - 1) * p.1 - p.2 = 0} := by
  rw [zeroSet_X2_eq_compl_affineOpen, Set.sdiff_compl]
  ext P; induction P using Projectivization.ind with | h v hv =>
  simp only [Set.mem_inter_iff, Projectivization.mk_mem_affineOpen_iff, mem_curveRatPoints_mk_iff,
    eval_curvePoly_ccMatrix, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hcurve, hv2⟩ ↦ ⟨(v 0 / v 2, v 1 / v 2), ?_, ?_⟩, ?_⟩
  · have hv2s : v 2 ^ sqrtCard F ≠ 0 := pow_ne_zero _ hv2
    have hscale : (v 0 / v 2) ^ sqrtCard F - c * ((v 1 / v 2) ^ sqrtCard F - 1) * (v 0 / v 2) -
        v 1 / v 2 =
        (v 0 ^ sqrtCard F * v 2 - c * v 0 * v 1 ^ sqrtCard F +
          c * v 0 * v 2 ^ sqrtCard F - v 1 * v 2 ^ sqrtCard F) /
          (v 2 ^ sqrtCard F * v 2) := by rw [div_pow, div_pow]; field_simp [hv2, hv2s]; ring
    rw [hscale, hcurve, zero_div]
  · refine (Projectivization.mk_eq_mk_iff' F _ v _ hv).mpr ⟨(v 2)⁻¹, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [div_eq_mul_inv, mul_comm (v _) (v 2)⁻¹, inv_mul_cancel₀ hv2]
  · rintro ⟨⟨x, y⟩, hxy, hmk⟩
    have hmk_mem : Projectivization.mk F (![x, y, 1] : Fin 3 → F) (by simp) ∈
        curveRatPoints (ccMatrix hc) ∩ Projectivization.affineOpen 2 := by
      rw [Set.mem_inter_iff, mem_curveRatPoints_mk_iff, eval_curvePoly_ccMatrix,
        Projectivization.mk_mem_affineOpen_iff]
      refine ⟨?_, by simp⟩
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, one_pow, mul_one] using
        (by linear_combination hxy : x ^ sqrtCard F - c * x * y ^ sqrtCard F + c * x - y = 0)
    rw [hmk] at hmk_mem
    rwa [Set.mem_inter_iff, mem_curveRatPoints_mk_iff, eval_curvePoly_ccMatrix,
      Projectivization.mk_mem_affineOpen_iff] at hmk_mem

end CcBasic

/-! ### 2. Affine Stratification `\mathcal{Y}_1 / \mathcal{Y}_0` and Point Lower Bound -/

section AffineStratification
variable {F : Type*} [Field F] [Fintype F]

/-- Set `\mathcal{Y}_1 = {y ∈ F | Nm(c(y^{√q} - 1)) = 1}` of `y`-coordinates whose linear
coefficient in the affine equation of `C_c` has unit relative norm over `halfSubfield hq`. -/
def ccNormOneSet (hq : IsSquare (Fintype.card F)) (c : F) : Set F :=
  {y : F | Algebra.norm (halfSubfield hq) (c * (y ^ sqrtCard F - 1)) = 1}
/-- Definitional unfolding of `ccNormOneSet`. -/
theorem ccNormOneSet_def (hq : IsSquare (Fintype.card F)) (c : F) :
    ccNormOneSet hq c =
      {y : F | Algebra.norm (halfSubfield hq) (c * (y ^ sqrtCard F - 1)) = 1} := by rfl
/-- Membership in `ccNormOneSet hq c`. -/
@[simp, grind =] theorem mem_ccNormOneSet_iff (hq : IsSquare (Fintype.card F)) {c y : F} :
    y ∈ ccNormOneSet hq c ↔
      Algebra.norm (halfSubfield hq) (c * (y ^ sqrtCard F - 1)) = 1 := by rfl

/-- Complement `\mathcal{Y}_0 = F \ \mathcal{Y}_1` of `ccNormOneSet hq c`. -/
def ccNormNeOneSet (hq : IsSquare (Fintype.card F)) (c : F) : Set F :=
  (ccNormOneSet hq c)ᶜ
/-- Definitional unfolding of `ccNormNeOneSet`. -/
theorem ccNormNeOneSet_def (hq : IsSquare (Fintype.card F)) (c : F) :
    ccNormNeOneSet hq c = (ccNormOneSet hq c)ᶜ := by rfl
/-- Membership in `ccNormNeOneSet hq c`. -/
@[simp, grind =] theorem mem_ccNormNeOneSet_iff (hq : IsSquare (Fintype.card F)) {c y : F} :
    y ∈ ccNormNeOneSet hq c ↔ y ∉ ccNormOneSet hq c := by rfl

/-- Set of `y₀ ∈ ccNormOneSet hq c` for which the horizontal line `y = y₀` meets the affine curve
`x^{√q} - c(y₀^{√q} - 1)x - y₀ = 0` at `𝔽_q`-rational points (the `𝔽_q`-rational `√q`-lines). -/
def ccSqrtLineSet (hq : IsSquare (Fintype.card F)) (c : F) : Set F :=
  {y₀ ∈ ccNormOneSet hq c | ∃ x₀ : F, x₀ ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x₀ - y₀ = 0}
/-- Definitional unfolding of `ccSqrtLineSet`. -/
theorem ccSqrtLineSet_def (hq : IsSquare (Fintype.card F)) (c : F) :
    ccSqrtLineSet hq c =
      {y₀ ∈ ccNormOneSet hq c |
        ∃ x₀ : F, x₀ ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x₀ - y₀ = 0} := by rfl
/-- Membership in `ccSqrtLineSet hq c`. -/
@[simp, grind =] theorem mem_ccSqrtLineSet_iff (hq : IsSquare (Fintype.card F)) {c y₀ : F} :
    y₀ ∈ ccSqrtLineSet hq c ↔ y₀ ∈ ccNormOneSet hq c ∧
      ∃ x₀ : F, x₀ ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x₀ - y₀ = 0 := by rfl

/-- For `c ≠ 0`, `ccNormOneSet hq c` has cardinality `sqrtCard F + 1`. -/
theorem ncard_ccNormOneSet (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    (ccNormOneSet hq c).ncard = sqrtCard F + 1 := by
  let ψ : F → F := fun z ↦ (c⁻¹ * z + 1) ^ sqrtCard F
  have hψ_left (z : F) : c * ((ψ z) ^ sqrtCard F - 1) = z := by
    dsimp [ψ]; rw [pow_sqrtCard_pow_sqrtCard hq, add_sub_cancel_right, mul_inv_cancel_left₀ hc]
  have hψ_inj : Function.Injective ψ := fun z₁ z₂ heq ↦ by
    rw [← hψ_left z₁, ← hψ_left z₂, heq]
  have himg : ψ '' {z : F | z ^ (sqrtCard F + 1) = 1} = ccNormOneSet hq c := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_ccNormOneSet_iff,
      norm_halfSubfield_eq_one_iff hq]
    refine ⟨by rintro ⟨z, hz, rfl⟩; rwa [hψ_left], fun hy ↦ ⟨c * (y ^ sqrtCard F - 1), hy, ?_⟩⟩
    dsimp [ψ]; rw [inv_mul_cancel_left₀ hc, sub_add_cancel, pow_sqrtCard_pow_sqrtCard hq]
  rw [← himg, Set.ncard_image_of_injective _ hψ_inj, ncard_pow_sqrtCard_add_one_eq_one hq]

/-- For `c ≠ 0`, `ccNormNeOneSet hq c` has cardinality `Fintype.card F - (sqrtCard F + 1)`. -/
theorem ncard_ccNormNeOneSet (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    (ccNormNeOneSet hq c).ncard = Fintype.card F - (sqrtCard F + 1) := by
  rw [ccNormNeOneSet_def, Set.ncard_compl, Nat.card_eq_fintype_card, ncard_ccNormOneSet hq hc]

/-- Every horizontal line `y = y₀` with `y₀ ∈ ccNormNeOneSet hq c` (`c ≠ 0`) intersects the affine
part of `C_c` at a unique `𝔽_q`-rational point. -/
theorem ncard_affineFiber_of_mem_ccNormNeOneSet (hq : IsSquare (Fintype.card F))
    {c y₀ : F} (hc : c ≠ 0) (hy₀ : y₀ ∈ ccNormNeOneSet hq c) :
    {x : F | x ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x - y₀ = 0}.ncard = 1 := by
  rw [mem_ccNormNeOneSet_iff, mem_ccNormOneSet_iff] at hy₀
  by_cases hy1 : y₀ = 1
  · subst hy1
    have hset : {x : F | x ^ sqrtCard F - c * ((1 : F) ^ sqrtCard F - 1) * x - 1 = 0} = {1} := by
      ext x; simp only [one_pow, sub_self, mul_zero, zero_mul, sub_zero, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, sub_eq_zero]
      exact ⟨fun hx ↦ (halfFrobenius hq).injective (by simpa using hx), fun h ↦ by simp [h]⟩
    rw [hset, Set.ncard_singleton]
  · let α : F := -c * (y₀ ^ sqrtCard F - 1)
    have hyr : y₀ ^ sqrtCard F - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hy1 <|
      (halfFrobenius hq).injective (by simpa using h)
    have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) hyr
    have hNm : Algebra.norm (halfSubfield hq) α ≠ 1 := by
      rwa [show α = -(c * (y₀ ^ sqrtCard F - 1)) by ring, norm_halfSubfield_neg hq]
    have hlin (x : F) : x ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x - y₀ =
        x ^ sqrtCard F + α * x + (-y₀) := by dsimp [α]; ring
    simp_rw [hlin]
    exact ncard_root_pow_sqrtCard_add_mul_eq_one hq hα hNm (-y₀)

/-- Four-way characterization of `𝔽_q`-rational `√q`-lines `y = y₀` for `y₀ ∈ ccNormOneSet hq c`:
existence of an `𝔽_q`-point on `y = y₀`, exact fiber cardinality `sqrtCard F`, the ratio condition
`y₀ = 0 ∨ (y₀ ≠ 0 ∧ y₀ / y₀^{√q} = -c(y₀^{√q} - 1))`, and the polynomial condition
`y₀ = 0 ∨ y₀^{√q - 1} + c^{√q} y₀ - c^{√q} = 0` are pairwise equivalent. -/
theorem ccNormOneSet_sqrtLine_equiv (hq : IsSquare (Fintype.card F)) {c y₀ : F}
    (hy₀ : y₀ ∈ ccNormOneSet hq c) :
    ((∃ x : F, x ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x - y₀ = 0) ↔
      {x : F | x ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x - y₀ = 0}.ncard = sqrtCard F) ∧
    ((∃ x : F, x ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x - y₀ = 0) ↔
      (y₀ = 0 ∨ (y₀ ≠ 0 ∧ y₀ / y₀ ^ sqrtCard F = -c * (y₀ ^ sqrtCard F - 1)))) ∧
    ((∃ x : F, x ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x - y₀ = 0) ↔
      (y₀ = 0 ∨ y₀ ^ (sqrtCard F - 1) + c ^ sqrtCard F * y₀ - c ^ sqrtCard F = 0)) := by
  rw [mem_ccNormOneSet_iff] at hy₀
  let α : F := -c * (y₀ ^ sqrtCard F - 1)
  have hNm : Algebra.norm (halfSubfield hq) α = 1 := by
    rwa [show α = -(c * (y₀ ^ sqrtCard F - 1)) by ring, norm_halfSubfield_neg hq]
  have hα : α ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hNm, h0, Algebra.norm_zero])
  have hlin (x : F) : x ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x - y₀ =
      x ^ sqrtCard F + α * x + (-y₀) := by dsimp [α]; ring
  have hex_rew : (∃ x : F, x ^ sqrtCard F - c * (y₀ ^ sqrtCard F - 1) * x - y₀ = 0) ↔
      ∃ x : F, x ^ sqrtCard F + α * x + (-y₀) = 0 := by simp_rw [hlin]
  have hcond_c : ((-y₀ = 0) ∨ (-y₀ ≠ 0 ∧ α = (-y₀) / (-y₀) ^ sqrtCard F)) ↔
      (y₀ = 0 ∨ (y₀ ≠ 0 ∧ y₀ / y₀ ^ sqrtCard F = -c * (y₀ ^ sqrtCard F - 1))) := by
    rw [neg_eq_zero, ne_eq, neg_eq_zero, neg_pow_sqrtCard hq, neg_div_neg_eq]
    exact or_congr_right (and_congr_right fun _ ↦ eq_comm)
  have hcond_d : (-y₀ = 0 ∨ α ^ sqrtCard F = (-y₀) ^ (sqrtCard F - 1)) ↔
      (y₀ = 0 ∨ y₀ ^ (sqrtCard F - 1) + c ^ sqrtCard F * y₀ - c ^ sqrtCard F = 0) := by
    have hα_pow : α ^ sqrtCard F = -(c ^ sqrtCard F) * (y₀ - 1) := by
      dsimp [α]
      rw [mul_pow, neg_pow_sqrtCard hq, sub_pow_sqrtCard hq, pow_sqrtCard_pow_sqrtCard hq, one_pow]
    have hβ_pow : (-y₀) ^ (sqrtCard F - 1) = y₀ ^ (sqrtCard F - 1) := by
      rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_sqrtCard_sub_one hq, one_mul]
    rw [neg_eq_zero, hα_pow, hβ_pow]
    exact or_congr_right ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  refine ⟨⟨fun hex ↦ ?_, fun hcard ↦
      let ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hcard ▸ sqrtCard_ne_zero hq); ⟨x, hx⟩⟩,
    hex_rew.trans ((exists_root_pow_sqrtCard_add_mul_iff hq hα hNm).trans hcond_c),
    hex_rew.trans ((exists_root_pow_sqrtCard_add_mul_iff hq hα hNm).trans
      ((eq_div_pow_sqrtCard_iff_pow_sqrtCard_eq hq hα hNm).trans hcond_d))⟩
  simp_rw [hlin]
  exact ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard hq hα hNm
    ((exists_root_pow_sqrtCard_add_mul_iff hq hα hNm).mp (hex_rew.mp hex))

/-- Exact point-count formula `N_q(C_c) = (q - √q + 1) + s * √q`, where
`s = (ccSqrtLineSet hq c).ncard` is the number of `𝔽_q`-rational `√q`-lines of `C_c`. -/
theorem ratPointCount_ccMatrix_eq (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    ratPointCount (ccMatrix hc) =
      (Fintype.card F - sqrtCard F + 1) + (ccSqrtLineSet hq c).ncard * sqrtCard F := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  let Z := (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F
  have hdisj : Disjoint (curveRatPoints (ccMatrix hc) \ Z)
      (curveRatPoints (ccMatrix hc) ∩ Z) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  have hpart : ratPointCount (ccMatrix hc) =
      (curveRatPoints (ccMatrix hc) \ Z).ncard + (curveRatPoints (ccMatrix hc) ∩ Z).ncard := by
    rw [ratPointCount_def, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_inter]
  rw [hpart, ncard_curveRatPoints_ccMatrix_inter_zeroSet_X2 hq hc,
    curveRatPoints_ccMatrix_diff_zeroSet_X2 hc,
    Set.ncard_image_of_injective _ mk_affineVec_injective]
  have haff_sum :
      {p : F × F | p.1 ^ sqrtCard F - c * (p.2 ^ sqrtCard F - 1) * p.1 - p.2 = 0}.ncard =
        ∑ y : F, {x : F | x ^ sqrtCard F - c * (y ^ sqrtCard F - 1) * x - y = 0}.ncard := by
    let S_fin := Finset.univ.filter
      (fun p : F × F ↦ p.1 ^ sqrtCard F - c * (p.2 ^ sqrtCard F - 1) * p.1 - p.2 = 0)
    have hS : {p : F × F | p.1 ^ sqrtCard F - c * (p.2 ^ sqrtCard F - 1) * p.1 - p.2 = 0}.ncard =
        S_fin.card := by rw [← Set.ncard_coe_finset]; congr 1; ext ⟨x, y⟩; simp [S_fin]
    rw [hS, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]; congr 1; ext x; simp
  let P_norm : F → Prop := fun y ↦ y ∈ ccNormOneSet hq c
  rw [haff_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ P_norm]
  have hsum_not : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ P_norm y),
      {x : F | x ^ sqrtCard F - c * (y ^ sqrtCard F - 1) * x - y = 0}.ncard) =
      Fintype.card F - (sqrtCard F + 1) := by
    have hconst : ∀ y ∈ Finset.univ.filter (fun y ↦ ¬ P_norm y),
        {x : F | x ^ sqrtCard F - c * (y ^ sqrtCard F - 1) * x - y = 0}.ncard = 1 :=
      fun y hy ↦ ncard_affineFiber_of_mem_ccNormNeOneSet hq hc
        ((mem_ccNormNeOneSet_iff hq).mpr (Finset.mem_filter.mp hy).2)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one,
      ← Set.ncard_coe_finset]
    convert ncard_ccNormNeOneSet hq hc using 2; ext y; simp [P_norm]
  have hsum_norm : (∑ y ∈ Finset.univ.filter P_norm,
      {x : F | x ^ sqrtCard F - c * (y ^ sqrtCard F - 1) * x - y = 0}.ncard) =
      (ccSqrtLineSet hq c).ncard * sqrtCard F := by
    let Q_sol : F → Prop :=
      fun y ↦ ∃ x : F, x ^ sqrtCard F - c * (y ^ sqrtCard F - 1) * x - y = 0
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter P_norm) Q_sol]
    have hyes : ∀ y ∈ (Finset.univ.filter P_norm).filter Q_sol,
        {x : F | x ^ sqrtCard F - c * (y ^ sqrtCard F - 1) * x - y = 0}.ncard = sqrtCard F :=
      fun y hy ↦ (ccNormOneSet_sqrtLine_equiv hq
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).1.mp (Finset.mem_filter.mp hy).2
    have hno : ∀ y ∈ (Finset.univ.filter P_norm).filter (fun y ↦ ¬ Q_sol y),
        {x : F | x ^ sqrtCard F - c * (y ^ sqrtCard F - 1) * x - y = 0}.ncard = 0 := fun y hy ↦ by
      have hempty : {x : F | x ^ sqrtCard F - c * (y ^ sqrtCard F - 1) * x - y = 0} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ (Finset.mem_filter.mp hy).2 ⟨x, hx⟩
      rw [hempty, Set.ncard_empty]
    rw [Finset.sum_congr rfl hyes, Finset.sum_congr rfl hno, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
    congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [P_norm, Q_sol]
  rw [hsum_norm, hsum_not]; have := sqrtCard_add_one_le_card hq; omega

/-- Every curve `C_c` (`c ≠ 0`) has at least `q - √q + 1` rational points over `𝔽_q`. -/
theorem ratPointCount_ccMatrix_ge (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    Fintype.card F - sqrtCard F + 1 ≤ ratPointCount (ccMatrix hc) := by
  rw [ratPointCount_ccMatrix_eq hq hc]; exact Nat.le_add_right _ _

/-- Every Hermitian-relative curve possessing at least one `𝔽_q`-rational point that is not an
inflexion has at least `q - √q + 1` rational points over `𝔽_q`. -/
theorem ratPointCount_ge_of_exists_not_isRatInflexion (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F}
    (hP : ∃ P ∈ curveRatPoints A, ¬ IsRatInflexion A P) :
    Fintype.card F - sqrtCard F + 1 ≤ ratPointCount A := by
  obtain ⟨a, b, ha, hEq⟩ :=
    (exists_not_isRatInflexion_iff_areProjectivelyEquivalentCurve_cabMatrix hq A).mp hP
  rw [hEq.ratPointCount_eq hq]
  by_cases hb : b = 0
  · subst hb; rw [← ca0Matrix_def]; exact ratPointCount_ca0Matrix_ge hq ha
  · rw [(areProjectivelyEquivalentCurve_cabMatrix_ccMatrix hq ha hb).ratPointCount_eq hq]
    exact ratPointCount_ccMatrix_ge hq _

end AffineStratification

/-! ### 3. Eigenvectors of `U_c`, Similarity `U_c^* ~ U_c⁻¹`, `√q`-Lines, and Inflexions -/

section EigenvectorsAndSimilarity
variable {F : Type*} [Field F] [Fintype F]

/-- Canonical affine eigenvector `![(c * lam)⁻¹, 1 - (c^{√q})⁻¹ * lam, 1]` of `U_c` associated
with an eigenvalue `lam`. -/
noncomputable def ccEigenvec (hq : IsSquare (Fintype.card F)) (c lam : F) : Fin 3 → F :=
  ![(c * lam)⁻¹, 1 - (halfFrobenius hq c)⁻¹ * lam, 1]
/-- Definitional unfolding of `ccEigenvec`. -/
theorem ccEigenvec_def (hq : IsSquare (Fintype.card F)) (c lam : F) :
    ccEigenvec hq c lam = ![(c * lam)⁻¹, 1 - (halfFrobenius hq c)⁻¹ * lam, 1] := by rfl
/-- Zeroth coordinate of `ccEigenvec hq c lam`. -/
@[simp, grind =] theorem ccEigenvec_zero (hq : IsSquare (Fintype.card F)) (c lam : F) :
    ccEigenvec hq c lam 0 = (c * lam)⁻¹ := by rfl
/-- First coordinate of `ccEigenvec hq c lam`. -/
@[simp, grind =] theorem ccEigenvec_one (hq : IsSquare (Fintype.card F)) (c lam : F) :
    ccEigenvec hq c lam 1 = 1 - (c ^ sqrtCard F)⁻¹ * lam := by simp [ccEigenvec_def]
/-- Second coordinate of `ccEigenvec hq c lam`. -/
@[simp, grind =] theorem ccEigenvec_two (hq : IsSquare (Fintype.card F)) (c lam : F) :
    ccEigenvec hq c lam 2 = 1 := by rfl

/-- `ccEigenvec hq c lam` is nonzero for all `c, lam : F`. -/
theorem ccEigenvec_ne_zero (hq : IsSquare (Fintype.card F)) (c lam : F) :
    ccEigenvec hq c lam ≠ 0 :=
  fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h0 (2 : Fin 3))

/-- For `c ≠ 0`, `lam ↦ [ccEigenvec hq c lam]` is injective on `F`. -/
theorem mk_ccEigenvec_injective (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    Function.Injective (fun lam : F ↦
      Projectivization.mk F (ccEigenvec hq c lam) (ccEigenvec_ne_zero hq c lam)) := by
  intro lam₁ lam₂ heq
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
  have hu2 : u = 1 := by simpa using congrFun hu (2 : Fin 3)
  have hu1 : 1 - (c ^ sqrtCard F)⁻¹ * lam₂ = 1 - (c ^ sqrtCard F)⁻¹ * lam₁ := by
    simpa [hu2] using congrFun hu (1 : Fin 3)
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hc)) (by linear_combination hu1)

/-- Every root of `charCubic hq c` for `c ≠ 0` is nonzero. -/
theorem ne_zero_of_isRoot_charCubic (hq : IsSquare (Fintype.card F)) {c lam : F}
    (hc : c ≠ 0) (hroot : (charCubic hq c).IsRoot lam) : lam ≠ 0 := fun h0 ↦ by
  rw [Polynomial.IsRoot.def, eval_charCubic, h0] at hroot
  exact pow_ne_zero (sqrtCard F - 1) hc (by linear_combination -hroot)

/-- Rational expression `(c * lam - 1) / (c * lam ^ 2)` for the middle coordinate of
`ccEigenvec hq c lam` when `lam` is a root of `charCubic hq c` (`c ≠ 0`). -/
theorem ccEigenvec_one_eq_div_of_isRoot_charCubic (hq : IsSquare (Fintype.card F))
    {c lam : F} (hc : c ≠ 0) (hroot : (charCubic hq c).IsRoot lam) :
    1 - (c ^ sqrtCard F)⁻¹ * lam = (c * lam - 1) / (c * lam ^ 2) := by
  have hlam0 : lam ≠ 0 := ne_zero_of_isRoot_charCubic hq hc hroot
  have hcs : c ^ sqrtCard F ≠ 0 := pow_ne_zero _ hc
  rw [eq_div_iff (mul_ne_zero hc (pow_ne_zero 2 hlam0))]
  apply mul_left_cancel₀ hcs
  have hev : lam ^ 3 - c ^ sqrtCard F * lam ^ 2 + c ^ sqrtCard F * lam -
      c ^ (sqrtCard F - 1) = 0 := by rwa [Polynomial.IsRoot.def, eval_charCubic] at hroot
  have hmul : c ^ sqrtCard F * ((1 - (c ^ sqrtCard F)⁻¹ * lam) * (c * lam ^ 2)) =
      c * c ^ sqrtCard F * lam ^ 2 - c * lam ^ 3 := by
    calc c ^ sqrtCard F * ((1 - (c ^ sqrtCard F)⁻¹ * lam) * (c * lam ^ 2))
        = (c ^ sqrtCard F - c ^ sqrtCard F * ((c ^ sqrtCard F)⁻¹ * lam)) * (c * lam ^ 2) := by ring
      _ = (c ^ sqrtCard F - lam) * (c * lam ^ 2) := by rw [mul_inv_cancel_left₀ hcs]
      _ = c * c ^ sqrtCard F * lam ^ 2 - c * lam ^ 3 := by ring
  rw [hmul]
  have hcr : c ^ (sqrtCard F - 1) * c = c ^ sqrtCard F :=
    (pow_sqrtCard_eq_pow_sub_one_mul hq c).symm
  linear_combination -c * hev - hcr

/-- When `(charCubic hq c).IsRoot lam` (`c ≠ 0`), `ccEigenvec hq c lam` is an eigenvector of `U_c`
with eigenvalue `lam`. -/
theorem mulVec_tangentMatrix_ccEigenvec (hq : IsSquare (Fintype.card F)) {c lam : F}
    (hc : c ≠ 0) (hroot : (charCubic hq c).IsRoot lam) :
    (tangentMatrix hq (ccMatrix hc)).1 *ᵥ ccEigenvec hq c lam = lam • ccEigenvec hq c lam := by
  have hlam0 : lam ≠ 0 := ne_zero_of_isRoot_charCubic hq hc hroot
  have hcs : c ^ sqrtCard F ≠ 0 := pow_ne_zero _ hc
  have hy_eq := ccEigenvec_one_eq_div_of_isRoot_charCubic hq hc hroot
  rw [val_tangentMatrix_ccMatrix hq hc]
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp [hc, hlam0]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hy_eq]
    field_simp [hc, hlam0]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp [hcs]; ring

/-- Complete characterization of affine eigenvectors of `U_c`:
`U_c *ᵥ ![x₀, y₀, 1] = lam • ![x₀, y₀, 1]` holds if and only if `(charCubic hq c).IsRoot lam` and
`![x₀, y₀, 1] = ccEigenvec hq c lam` (in which case `x₀ ≠ 0` and `lam = (c * x₀)⁻¹`). -/
theorem mulVec_tangentMatrix_ccMatrix_affine_iff (hq : IsSquare (Fintype.card F))
    {c x₀ y₀ lam : F} (hc : c ≠ 0) :
    (tangentMatrix hq (ccMatrix hc)).1 *ᵥ (![x₀, y₀, 1] : Fin 3 → F) =
        lam • (![x₀, y₀, 1] : Fin 3 → F) ↔
      (charCubic hq c).IsRoot lam ∧ (![x₀, y₀, 1] : Fin 3 → F) = ccEigenvec hq c lam := by
  refine ⟨fun hmul ↦ ?_,
    fun ⟨hroot, hvec⟩ ↦ by rw [hvec]; exact mulVec_tangentMatrix_ccEigenvec hq hc hroot⟩
  rw [val_tangentMatrix_ccMatrix hq hc] at hmul
  have h0 : c⁻¹ = lam * x₀ := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hmul 0
  have h1 : -x₀ + 1 = lam * y₀ := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hmul 1
  have h2 : -(c ^ sqrtCard F * y₀) + c ^ sqrtCard F = lam := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hmul 2
  have hcx : c * lam * x₀ = 1 := by
    calc c * lam * x₀ = c * (lam * x₀) := by ring
      _ = c * c⁻¹ := by rw [← h0]
      _ = 1 := mul_inv_cancel₀ hc
  have hlam0 : lam ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hcx)
  have hcs : c ^ sqrtCard F ≠ 0 := pow_ne_zero _ hc
  have hx₀ : x₀ = (c * lam)⁻¹ := eq_inv_of_mul_eq_one_right hcx
  have hy₀ : y₀ = 1 - (c ^ sqrtCard F)⁻¹ * lam := by
    apply mul_left_cancel₀ hcs
    calc c ^ sqrtCard F * y₀ = c ^ sqrtCard F - lam := by linear_combination -h2
      _ = c ^ sqrtCard F - c ^ sqrtCard F * ((c ^ sqrtCard F)⁻¹ * lam) := by
          rw [mul_inv_cancel_left₀ hcs]
      _ = c ^ sqrtCard F * (1 - (c ^ sqrtCard F)⁻¹ * lam) := by ring
  have hroot : (charCubic hq c).IsRoot lam := by
    rw [Polynomial.IsRoot.def, eval_charCubic]; rw [hx₀, hy₀] at h1
    have hstep : c ^ sqrtCard F * (c * lam) * (-((c * lam)⁻¹) + 1 -
        lam * (1 - (c ^ sqrtCard F)⁻¹ * lam)) = 0 := by
      linear_combination c ^ sqrtCard F * (c * lam) * h1
    have hexp : c ^ sqrtCard F * (c * lam) * (-((c * lam)⁻¹) + 1 -
        lam * (1 - (c ^ sqrtCard F)⁻¹ * lam)) =
        c * (lam ^ 3 - c ^ sqrtCard F * lam ^ 2 + c ^ sqrtCard F * lam -
          c ^ (sqrtCard F - 1)) := by
      field_simp [hc, hlam0, hcs]; rw [pow_sqrtCard_eq_pow_sub_one_mul hq c]; ring
    rw [hexp] at hstep; exact (mul_eq_zero.mp hstep).resolve_left hc
  exact ⟨hroot, funext fun i ↦ by fin_cases i <;> simp [hx₀, hy₀]⟩

/-- If `[x₀ : y₀ : 1]` is an `𝔽_q`-rational inflexion of `C_c` (`c ≠ 0`), then `x₀ ≠ 0`,
`(c * x₀)⁻¹` is a root of `charCubic hq c`, and `![x₀, y₀, 1] = ccEigenvec hq c ((c * x₀)⁻¹)`. -/
theorem isRoot_charCubic_of_mk_affine_mem_ratInflexionPoints_ccMatrix
    (hq : IsSquare (Fintype.card F)) {c x₀ y₀ : F} (hc : c ≠ 0)
    (hinf : Projectivization.mk F (![x₀, y₀, 1] : Fin 3 → F) (by simp) ∈
      ratInflexionPoints (ccMatrix hc)) :
    x₀ ≠ 0 ∧ (charCubic hq c).IsRoot ((c * x₀)⁻¹) ∧
      (![x₀, y₀, 1] : Fin 3 → F) = ccEigenvec hq c ((c * x₀)⁻¹) := by
  have hP := ratInflexionPoints_subset_curveRatPoints (ccMatrix hc) hinf
  rw [mem_ratInflexionPoints_iff,
    isRatInflexion_iff_exists_smul_tangentMatrix hq (ccMatrix hc) _ hP] at hinf
  obtain ⟨μ, hμ⟩ := hinf
  obtain ⟨hroot, hvec⟩ := (mulVec_tangentMatrix_ccMatrix_affine_iff hq hc).mp hμ
  have hx_eq : x₀ = (c * (μ : F))⁻¹ := by simpa using congrFun hvec (0 : Fin 3)
  have hx0 : x₀ ≠ 0 := hx_eq ▸ inv_ne_zero (mul_ne_zero hc μ.ne_zero)
  have hμ_eq : (μ : F) = (c * x₀)⁻¹ := by rw [hx_eq]; field_simp [hc, μ.ne_zero]
  rw [hμ_eq] at hroot hvec; exact ⟨hx0, hroot, hvec⟩

/-- If `y₀ ∈ ccSqrtLineSet hq c` (`c ≠ 0`), then `lam = c^{√q} * (1 - y₀)` is a root of
`charCubic hq c` satisfying `lam^{√q + 1} = 1`. -/
theorem isRoot_charCubic_and_pow_eq_one_of_mem_ccSqrtLineSet (hq : IsSquare (Fintype.card F))
    {c y₀ : F} (hc : c ≠ 0) (hy₀ : y₀ ∈ ccSqrtLineSet hq c) :
    (charCubic hq c).IsRoot (c ^ sqrtCard F * (1 - y₀)) ∧
      (c ^ sqrtCard F * (1 - y₀)) ^ (sqrtCard F + 1) = 1 := by
  obtain ⟨hnorm, hex⟩ := (mem_ccSqrtLineSet_iff hq).mp hy₀
  set lam : F := c ^ sqrtCard F * (1 - y₀)
  have hlam_neg : (c * (y₀ ^ sqrtCard F - 1)) ^ sqrtCard F = -lam := by
    dsimp [lam]; rw [mul_pow, sub_pow_sqrtCard hq, pow_sqrtCard_pow_sqrtCard hq, one_pow]; ring
  have hlam1 : lam ^ (sqrtCard F + 1) = 1 := by
    have hp := pow_sqrtCard_pow_sqrtCard_add_one_eq_one
      ((norm_halfSubfield_eq_one_iff hq).mp ((mem_ccNormOneSet_iff hq).mp hnorm))
    rwa [hlam_neg, neg_pow_sqrtCard_add_one hq] at hp
  refine ⟨?_, hlam1⟩
  rw [Polynomial.IsRoot.def, eval_charCubic]
  have hc_div := (ccNormOneSet_sqrtLine_equiv hq hnorm).2.1.mp hex
  have hc_pol := (ccNormOneSet_sqrtLine_equiv hq hnorm).2.2.mp hex
  rcases hc_div with rfl | ⟨hy_ne, hdiv⟩
  · have hlam_eq : lam = c ^ sqrtCard F := by simp [lam]
    rw [hlam_eq] at hlam1 ⊢
    have hc1 : c ^ (sqrtCard F + 1) = 1 := by
      have hm := congrArg (halfFrobenius hq) hlam1
      rwa [halfFrobenius_apply, pow_right_comm, pow_sqrtCard_pow_sqrtCard hq, map_one] at hm
    have hsq : (c ^ sqrtCard F) ^ 2 = c ^ (sqrtCard F - 1) := by
      apply mul_left_cancel₀ hc
      calc c * (c ^ sqrtCard F) ^ 2 = (c ^ sqrtCard F * c) * c ^ sqrtCard F := by ring
        _ = c ^ (sqrtCard F + 1) * c ^ sqrtCard F := by rw [← pow_succ]
        _ = c ^ sqrtCard F := by rw [hc1, one_mul]
        _ = c * c ^ (sqrtCard F - 1) := by rw [pow_sqrtCard_eq_pow_sub_one_mul hq c, mul_comm]
    linear_combination hsq
  · have hpol : y₀ ^ (sqrtCard F - 1) + c ^ sqrtCard F * y₀ - c ^ sqrtCard F = 0 :=
      hc_pol.resolve_left hy_ne
    have hlam_y : lam = y₀ ^ (sqrtCard F - 1) := by dsimp [lam]; linear_combination -hpol
    have hlamy_mul : lam * y₀ = y₀ ^ sqrtCard F := by
      rw [hlam_y, ← pow_sqrtCard_eq_pow_sub_one_mul hq y₀]
    have hrel : c * (1 - y₀ ^ sqrtCard F) * y₀ ^ sqrtCard F = y₀ := by
      have hm := (div_eq_iff (pow_ne_zero _ hy_ne)).mp hdiv; linear_combination -hm
    have hprod1 : c * (1 - y₀ ^ sqrtCard F) * lam = 1 := by
      apply mul_right_cancel₀ hy_ne
      calc c * (1 - y₀ ^ sqrtCard F) * lam * y₀
          = c * (1 - y₀ ^ sqrtCard F) * (lam * y₀) := by ring
        _ = 1 * y₀ := by rw [hlamy_mul, hrel, one_mul]
    have hsub : lam - c ^ sqrtCard F = -(c ^ sqrtCard F * y₀) := by dsimp [lam]; ring
    calc lam ^ 3 - c ^ sqrtCard F * lam ^ 2 + c ^ sqrtCard F * lam - c ^ (sqrtCard F - 1)
        = (lam - c ^ sqrtCard F) * lam ^ 2 + c ^ sqrtCard F * lam - c ^ (sqrtCard F - 1) := by ring
      _ = -(c ^ sqrtCard F * (lam * y₀) * lam) + c ^ sqrtCard F * lam -
          c ^ (sqrtCard F - 1) := by rw [hsub]; ring
      _ = -(c ^ sqrtCard F * y₀ ^ sqrtCard F * lam) + c ^ sqrtCard F * lam -
          c ^ (sqrtCard F - 1) := by rw [hlamy_mul]
      _ = c ^ (sqrtCard F - 1) * (c * (1 - y₀ ^ sqrtCard F) * lam - 1) := by
          rw [pow_sqrtCard_eq_pow_sub_one_mul hq c]; ring
      _ = 0 := by rw [hprod1, sub_self, mul_zero]

/-- General similarity identity `M⁻¹ U_M^* M = U_M⁻¹` for `U_M = tangentMatrix hq M` on any
`M ∈ GL(3, F)`. -/
theorem inv_mul_sigmaConjTranspose_tangentMatrix_mul (hq : IsSquare (Fintype.card F))
    (M : GeneralLinearGroup (Fin 3) F) :
    M⁻¹.1 * ((tangentMatrix hq M).1.sigmaConjTranspose (halfFrobenius hq)) * M.1 =
      (tangentMatrix hq M)⁻¹.1 := by
  have hgl : M⁻¹ * mirrorMatrix hq (tangentMatrix hq M) * M = (tangentMatrix hq M)⁻¹ := by
    rw [tangentMatrix_def, mirrorMatrix_mul, mirrorMatrix_mirrorMatrix, mirrorMatrix_inv,
      mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  simpa only [Units.val_mul, val_mirrorMatrix] using congrArg Units.val hgl

/-- Similarity identity `M_c⁻¹ U_c^* M_c = U_c⁻¹` for the general model `ccMatrix hc`. -/
theorem inv_ccMatrix_mul_sigmaConjTranspose_tangentMatrix_mul (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    (ccMatrix hc)⁻¹.1 *
      ((tangentMatrix hq (ccMatrix hc)).1.sigmaConjTranspose (halfFrobenius hq)) *
      (ccMatrix hc).1 = (tangentMatrix hq (ccMatrix hc))⁻¹.1 :=
  inv_mul_sigmaConjTranspose_tangentMatrix_mul hq (ccMatrix hc)

/-- Characteristic polynomial equality `P_{U_c^*} = P_{U_c⁻¹}` from `M_c⁻¹ U_c^* M_c = U_c⁻¹`. -/
theorem charpoly_sigmaConjTranspose_tangentMatrix_ccMatrix (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    ((tangentMatrix hq (ccMatrix hc)).1.sigmaConjTranspose (halfFrobenius hq)).charpoly =
      (tangentMatrix hq (ccMatrix hc))⁻¹.1.charpoly := by
  rw [← inv_ccMatrix_mul_sigmaConjTranspose_tangentMatrix_mul hq hc, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, show (ccMatrix hc).1 * (ccMatrix hc)⁻¹.1 = 1 from
      congrArg Units.val (mul_inv_cancel (ccMatrix hc)), Matrix.one_mul]

/-- Over any field extension `K / F` (in particular `K = AlgebraicClosure F`), if `lam : K` is a
root of the characteristic polynomial of `U_c`, then `lam ≠ 0` and `lam^{√q} = lam₁⁻¹` for some
nonzero root `lam₁ : K` of the characteristic polynomial of `U_c`. -/
theorem exists_isRoot_charpoly_tangentMatrix_pow_sqrtCard_eq_inv {K : Type*} [Field K]
    [Algebra F K] (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) {lam : K}
    (hlam : (((tangentMatrix hq (ccMatrix hc)).1.map (algebraMap F K)).charpoly).IsRoot lam) :
    lam ≠ 0 ∧ ∃ lam₁ : K,
      (((tangentMatrix hq (ccMatrix hc)).1.map (algebraMap F K)).charpoly).IsRoot lam₁ ∧
        lam₁ ≠ 0 ∧ lam ^ sqrtCard F = lam₁⁻¹ := by
  let ι := algebraMap F K
  let U := tangentMatrix hq (ccMatrix hc)
  let UK : Matrix (Fin 3) (Fin 3) K := U.1.map ι
  let UinvK : Matrix (Fin 3) (Fin 3) K := (U⁻¹).1.map ι
  have hU_mul : UK * UinvK = 1 := by
    dsimp [UK, UinvK]
    rw [← Matrix.map_mul, show U.1 * (U⁻¹).1 = 1 from congrArg Units.val (mul_inv_cancel U)]
    exact Matrix.map_one ι (map_zero ι) (map_one ι)
  have hU_inv_mul : UinvK * UK = 1 := by
    dsimp [UK, UinvK]
    rw [← Matrix.map_mul, show (U⁻¹).1 * U.1 = 1 from congrArg Units.val (inv_mul_cancel U)]
    exact Matrix.map_one ι (map_zero ι) (map_one ι)
  obtain ⟨v, hv, hUv⟩ := (exists_mulVec_eq_smul_iff_isRoot_charpoly UK lam).mpr hlam
  have hlam0 : lam ≠ 0 := fun h0 ↦ hv <| by
    rw [h0, zero_smul] at hUv
    rw [← Matrix.one_mulVec v, ← hU_inv_mul, ← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_zero]
  let φ : K →+* K :=
    { toFun := fun x ↦ x ^ sqrtCard F, map_one' := one_pow _, map_mul' := fun x y ↦ mul_pow x y _,
      map_zero' := zero_pow (sqrtCard_ne_zero hq), map_add' := add_pow_sqrtCard_of_algebra hq }
  have hmap_sigma : (U.1.sigmaConjTranspose (halfFrobenius hq)).map ι = (UK.map φ)ᵀ := by
    ext i j; simp [UK, φ, Matrix.sigmaConjTranspose_apply, halfFrobenius_apply, map_pow]
  have hroot_inv : (UinvK.charpoly).IsRoot (lam ^ sqrtCard F) := by
    rw [Polynomial.IsRoot.def, show UinvK.charpoly = (U⁻¹).1.charpoly.map ι from
      Matrix.charpoly_map _ ι, ← charpoly_sigmaConjTranspose_tangentMatrix_ccMatrix hq hc,
      ← Matrix.charpoly_map _ ι, hmap_sigma, Matrix.charpoly_transpose, Matrix.charpoly_map]
    change Polynomial.eval (φ lam) (UK.charpoly.map φ) = 0
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.IsRoot.def.mp hlam, map_zero]
  obtain ⟨w, hw, hUinv_w⟩ :=
    (exists_mulVec_eq_smul_iff_isRoot_charpoly UinvK (lam ^ sqrtCard F)).mpr hroot_inv
  let lam₁ : K := (lam ^ sqrtCard F)⁻¹
  have hUw : UK *ᵥ w = lam₁ • w := by
    have hmul := congrArg (UK *ᵥ ·) hUinv_w
    rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
    calc UK *ᵥ w = lam₁ • (lam ^ sqrtCard F • (UK *ᵥ w)) := by
          dsimp [lam₁]; rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hlam0), one_smul]
      _ = lam₁ • w := by rw [← hmul]
  exact ⟨hlam0, lam₁, (exists_mulVec_eq_smul_iff_isRoot_charpoly UK lam₁).mp ⟨w, hw, hUw⟩,
    inv_ne_zero (pow_ne_zero _ hlam0), (inv_inv (lam ^ sqrtCard F)).symm⟩

/-- Eigenvector formulation over `AlgebraicClosure F`: for every eigenvalue `lam` of `U_c`, there
exists an eigenvalue `lam₁` of `U_c` over `AlgebraicClosure F` with `lam^{√q} = lam₁⁻¹`. -/
theorem exists_eigenvalue_tangentMatrix_pow_sqrtCard_eq_inv (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) {lam : AlgebraicClosure F}
    (heig : ∃ v : Fin 3 → AlgebraicClosure F, v ≠ 0 ∧
      ((tangentMatrix hq (ccMatrix hc)).1.map (algebraMap F (AlgebraicClosure F))) *ᵥ v =
        lam • v) :
    lam ≠ 0 ∧ ∃ lam₁ : AlgebraicClosure F,
      (∃ w : Fin 3 → AlgebraicClosure F, w ≠ 0 ∧
        ((tangentMatrix hq (ccMatrix hc)).1.map (algebraMap F (AlgebraicClosure F))) *ᵥ w =
          lam₁ • w) ∧ lam₁ ≠ 0 ∧ lam ^ sqrtCard F = lam₁⁻¹ := by
  simp_rw [exists_mulVec_eq_smul_iff_isRoot_charpoly] at heig ⊢
  exact exists_isRoot_charpoly_tangentMatrix_pow_sqrtCard_eq_inv hq hc heig

/-- Transport of the five-way classification, complete-splitting dichotomy, absence of degree-`2`
irreducible factors, and existence of a `μ_{√q + 1}` root in all reducible cases directly to
`(tangentMatrix hq (ccMatrix hc)).1.charpoly`. -/
theorem charpoly_tangentMatrix_ccMatrix_five_cases (hq : IsSquare (Fintype.card F)) {c : F}
    (hc : c ≠ 0) :
    ((tangentMatrix hq (ccMatrix hc)).1.charpoly.Splits ∨
      Irreducible (tangentMatrix hq (ccMatrix hc)).1.charpoly) ∧
    (∀ g : F[X], g ∣ (tangentMatrix hq (ccMatrix hc)).1.charpoly → g.natDegree = 2 →
      ¬ Irreducible g) ∧
    (¬ Irreducible (tangentMatrix hq (ccMatrix hc)).1.charpoly →
      ∃ α : F, α ^ (sqrtCard F + 1) = 1 ∧
        ((tangentMatrix hq (ccMatrix hc)).1.charpoly).IsRoot α) ∧
    (IsCharCubicCaseI hq c ∨ IsCharCubicCaseII hq c ∨ IsCharCubicCaseIII hq c ∨
      IsCharCubicCaseIV hq c ∨ IsCharCubicCaseV hq c) := by
  rw [charpoly_tangentMatrix_ccMatrix hq hc]
  exact ⟨splits_or_irreducible_charCubic hq hc,
    fun _ hdvd hdeg ↦ not_irreducible_of_dvd_charCubic_of_natDegree_eq_two hq hc hdvd hdeg,
    exists_unitNorm_isRoot_charCubic_of_not_irreducible hq hc,
    charCubic_five_cases hq hc⟩

end EigenvectorsAndSimilarity

/-! ### 4. Key Evaluation Identity, `√q`-Line Bijection, Inflexions, and All Five Curve Types -/

section InflexionsAndCurveTypes
variable {F : Type*} [Field F] [Fintype F]

/-- Key evaluation identity on `C_c` (`c ≠ 0`): for `lam ∈ μ_{√q + 1}`, evaluating
`curvePoly (ccMatrix hc).1` at `ccEigenvec hq c lam` equals
`(c^{√q} * lam^2)⁻¹ * (lam * (derivative (charCubic hq c)).eval lam - (charCubic hq c).eval lam)`.
-/
theorem eval_ccEigenvec_curvePoly_ccMatrix_of_pow_eq_one (hq : IsSquare (Fintype.card F))
    {c lam : F} (hc : c ≠ 0) (hlam1 : lam ^ (sqrtCard F + 1) = 1) :
    MvPolynomial.eval (ccEigenvec hq c lam) (curvePoly (ccMatrix hc).1) =
      (c ^ sqrtCard F * lam ^ 2)⁻¹ *
        (lam * (Polynomial.derivative (charCubic hq c)).eval lam -
          (charCubic hq c).eval lam) := by
  have hlam0 : lam ≠ 0 := ne_zero_of_pow_sqrtCard_add_one_eq_one hlam1
  have hcs : c ^ sqrtCard F ≠ 0 := pow_ne_zero _ hc
  have hlamr : lam ^ sqrtCard F = lam⁻¹ := pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hlam1
  have hv0r : ((c * lam)⁻¹) ^ sqrtCard F = (c ^ sqrtCard F)⁻¹ * lam := by
    rw [mul_inv, mul_pow, inv_pow, inv_pow, hlamr, inv_inv]
  have hv1r : (1 - (c ^ sqrtCard F)⁻¹ * lam) ^ sqrtCard F = 1 - c⁻¹ * lam⁻¹ := by
    rw [sub_pow_sqrtCard hq, one_pow, mul_pow, inv_pow, pow_sqrtCard_pow_sqrtCard hq c, hlamr]
  rw [eval_curvePoly_ccMatrix hc, ccEigenvec_zero, ccEigenvec_one, ccEigenvec_two,
    one_pow, mul_one, mul_one, mul_one, hv0r, hv1r, derivative_charCubic hq c, eval_charCubic]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
  have hden : c ^ sqrtCard F * lam ^ 2 ≠ 0 := mul_ne_zero hcs (pow_ne_zero 2 hlam0)
  apply mul_left_cancel₀ hden
  rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]
  field_simp [hc, hlam0, hcs]; rw [pow_sqrtCard_eq_pow_sub_one_mul hq c]; ring

/-- For any root `lam ∈ μ_{√q + 1}` of `charCubic hq c` (`c ≠ 0`), `[ccEigenvec hq c lam]` is a
rational inflexion of `C_c` if and only if `[ccEigenvec hq c lam] ∈ C_c(𝔽_q)`, if and only if
`(derivative (charCubic hq c)).eval lam = 0`, if and only if `(X - C lam)^2 ∣ charCubic hq c`. -/
theorem mk_ccEigenvec_mem_ratInflexionPoints_iff_of_unitNorm_isRoot
    (hq : IsSquare (Fintype.card F)) {c lam : F} (hc : c ≠ 0)
    (hroot : (charCubic hq c).IsRoot lam) (hlam1 : lam ^ (sqrtCard F + 1) = 1) :
    (Projectivization.mk F (ccEigenvec hq c lam) (ccEigenvec_ne_zero hq c lam) ∈
        ratInflexionPoints (ccMatrix hc) ↔
      Projectivization.mk F (ccEigenvec hq c lam) (ccEigenvec_ne_zero hq c lam) ∈
        curveRatPoints (ccMatrix hc)) ∧
    (Projectivization.mk F (ccEigenvec hq c lam) (ccEigenvec_ne_zero hq c lam) ∈
        curveRatPoints (ccMatrix hc) ↔
      (Polynomial.derivative (charCubic hq c)).eval lam = 0) ∧
    ((Polynomial.derivative (charCubic hq c)).eval lam = 0 ↔
      (Polynomial.X - Polynomial.C lam) ^ 2 ∣ charCubic hq c) := by
  have hlam0 : lam ≠ 0 := ne_zero_of_pow_sqrtCard_add_one_eq_one hlam1
  have hcs : c ^ sqrtCard F ≠ 0 := pow_ne_zero _ hc
  refine ⟨⟨fun hP ↦ ratInflexionPoints_subset_curveRatPoints (ccMatrix hc) hP, fun hP ↦
      mem_ratInflexionPoints_iff.mpr <|
        (isRatInflexion_iff_exists_smul_tangentMatrix hq (ccMatrix hc) _ hP).mpr
          ⟨Units.mk0 lam hlam0, mulVec_tangentMatrix_ccEigenvec hq hc hroot⟩⟩, ?_, ?_⟩
  · rw [mem_curveRatPoints_mk_iff, eval_ccEigenvec_curvePoly_ccMatrix_of_pow_eq_one hq hc hlam1,
      Polynomial.IsRoot.def.mp hroot, sub_zero,
      mul_eq_zero_iff_left (inv_ne_zero (mul_ne_zero hcs (pow_ne_zero 2 hlam0))),
      mul_eq_zero_iff_left hlam0]
  · rw [sq_X_sub_C_dvd_iff_isRoot_and_derivative_eval_eq_zero]
    exact ⟨fun hd ↦ ⟨hroot, hd⟩, fun ⟨_, hd⟩ ↦ hd⟩

/-- Every multiple root `lam` of `charCubic hq c` (`c ≠ 0`) lies in `μ_{√q + 1}` and its
corresponding eigenvector `[ccEigenvec hq c lam]` is a rational inflexion of `C_c`. -/
theorem pow_eq_one_and_mem_ratInflexionPoints_of_sq_dvd_charCubic
    (hq : IsSquare (Fintype.card F)) {c lam : F} (hc : c ≠ 0)
    (hdvd : (Polynomial.X - Polynomial.C lam) ^ 2 ∣ charCubic hq c) :
    lam ^ (sqrtCard F + 1) = 1 ∧
      Projectivization.mk F (ccEigenvec hq c lam) (ccEigenvec_ne_zero hq c lam) ∈
        ratInflexionPoints (ccMatrix hc) := by
  obtain ⟨hroot, hderiv⟩ := sq_X_sub_C_dvd_iff_isRoot_and_derivative_eval_eq_zero.mp hdvd
  have hlam1 : lam ^ (sqrtCard F + 1) = 1 := by
    rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
    · rw [isCharCubicCaseI_iff] at hI
      exact absurd hroot (not_isRoot_of_irreducible_deg_three hI.2 (natDegree_charCubic hq c) lam)
    · rw [isCharCubicCaseII_iff] at hII; obtain ⟨_, α, hα⟩ := hII
      obtain ⟨_, rfl, _⟩ := (exists_triple_root_charCubic_iff hq hc).mp hα.symm
      rw [Polynomial.IsRoot.def, hα] at hroot
      have h1 : lam = 1 := sub_eq_zero.mp
        ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by simpa using hroot))
      rw [h1, one_pow]
    · rw [isCharCubicCaseIII_iff] at hIII
      obtain ⟨_, α, β, γ, hαβ, hβγ, hαγ, _, _, _, _, htr⟩ := hIII
      rw [(isCharCubicRootTriple_def hq c α β γ).mp htr] at hroot hderiv
      exact absurd hderiv (derivative_prod_three_eval_ne_zero hαβ hβγ hαγ
        (isRoot_prod_three_iff.mp hroot))
    · rw [isCharCubicCaseIV_iff] at hIV; obtain ⟨_, α, β, _, hα1, hβ1, htr⟩ := hIV
      rw [(isCharCubicRootTriple_def hq c α α β).mp htr] at hroot
      rcases isRoot_prod_three_iff.mp hroot with rfl | rfl | rfl <;> assumption
    · rw [isCharCubicCaseV_iff] at hV; obtain ⟨_, α, β, γ, _, _, _, hα1, hβ1, hγ1, htr⟩ := hV
      rw [(isCharCubicRootTriple_def hq c α β γ).mp htr] at hroot
      rcases isRoot_prod_three_iff.mp hroot with rfl | rfl | rfl <;> assumption
  obtain ⟨h1, h2, _⟩ :=
    mk_ccEigenvec_mem_ratInflexionPoints_iff_of_unitNorm_isRoot hq hc hroot hlam1
  exact ⟨hlam1, h1.mpr (h2.mpr hderiv)⟩

/-- If `lam` is a root of `charCubic hq c` (`c ≠ 0`) with `lam^{√q + 1} = 1`, then the line
`y = 1 - (c^{√q})⁻¹ * lam` lies in `ccSqrtLineSet hq c`. -/
theorem mem_ccSqrtLineSet_of_isRoot_charCubic_of_pow_eq_one (hq : IsSquare (Fintype.card F))
    {c lam : F} (hc : c ≠ 0) (hroot : (charCubic hq c).IsRoot lam)
    (hlam1 : lam ^ (sqrtCard F + 1) = 1) :
    1 - (c ^ sqrtCard F)⁻¹ * lam ∈ ccSqrtLineSet hq c := by
  set cr : F := c ^ sqrtCard F
  set y₀ : F := 1 - cr⁻¹ * lam
  have hlam0 : lam ≠ 0 := ne_zero_of_pow_sqrtCard_add_one_eq_one hlam1
  have hcs : cr ≠ 0 := pow_ne_zero _ hc
  have hyr : y₀ ^ sqrtCard F = 1 - c⁻¹ * lam ^ sqrtCard F := by
    dsimp [y₀, cr]
    rw [sub_pow_sqrtCard hq, one_pow, mul_pow, inv_pow, pow_sqrtCard_pow_sqrtCard hq c]
  have hlin : c * (y₀ ^ sqrtCard F - 1) = -(lam ^ sqrtCard F) := by
    rw [hyr]; field_simp [hc]; ring
  have hnorm : y₀ ∈ ccNormOneSet hq c := by
    rw [mem_ccNormOneSet_iff, hlin, norm_halfSubfield_neg hq, norm_halfSubfield_eq_one_iff hq]
    exact pow_sqrtCard_pow_sqrtCard_add_one_eq_one hlam1
  rw [mem_ccSqrtLineSet_iff]
  refine ⟨hnorm, (ccNormOneSet_sqrtLine_equiv hq hnorm).2.2.mpr ?_⟩
  by_cases hy0 : y₀ = 0
  · exact Or.inl hy0
  · refine Or.inr <| mul_left_cancel₀ (mul_ne_zero hy0 (mul_ne_zero hcs hlam0)) ?_
    rw [mul_zero]
    have hy_pow : y₀ * y₀ ^ (sqrtCard F - 1) = 1 - c⁻¹ * lam ^ sqrtCard F := by
      rw [mul_comm, ← pow_sqrtCard_eq_pow_sub_one_mul hq y₀, hyr]
    have hcy : cr * y₀ = cr - lam := by dsimp [y₀]; field_simp [hcs]
    have hev : lam ^ 3 - cr * lam ^ 2 + cr * lam - c ^ (sqrtCard F - 1) = 0 := by
      rwa [Polynomial.IsRoot.def, eval_charCubic] at hroot
    have hcr : cr * c⁻¹ = c ^ (sqrtCard F - 1) := by
      dsimp [cr]; rw [pow_sqrtCard_eq_pow_sub_one_mul hq c, mul_inv_cancel_right₀ hc]
    have hlam_mul : lam ^ sqrtCard F * lam = 1 := by rwa [← pow_succ]
    have hsub : (cr - lam) * y₀ - (cr - lam) = -lam + cr⁻¹ * lam ^ 2 := by
      dsimp [y₀]; field_simp [hcs]; ring
    change y₀ * (cr * lam) * (y₀ ^ (sqrtCard F - 1) + cr * y₀ - cr) = 0
    calc y₀ * (cr * lam) * (y₀ ^ (sqrtCard F - 1) + cr * y₀ - cr)
        = (cr * lam) * ((y₀ * y₀ ^ (sqrtCard F - 1)) + ((cr - lam) * y₀ - (cr - lam))) := by
          rw [← hcy]; ring
      _ = (cr * lam) * ((1 - c⁻¹ * lam ^ sqrtCard F) + (-lam + cr⁻¹ * lam ^ 2)) := by
          rw [hy_pow, hsub]
      _ = cr * lam - (cr * c⁻¹) * (lam ^ sqrtCard F * lam) - cr * lam ^ 2 +
            (cr * cr⁻¹) * lam ^ 3 := by ring
      _ = 0 := by rw [hcr, hlam_mul, mul_inv_cancel₀ hcs]; linear_combination hev

/-- Exact image identification between unit-norm roots of `charCubic hq c` and
`ccSqrtLineSet hq c` under `lam ↦ 1 - (c^{√q})⁻¹ * lam` (`c ≠ 0`). -/
theorem image_unitNorm_isRoot_charCubic_eq_ccSqrtLineSet (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    (fun lam : F ↦ 1 - (c ^ sqrtCard F)⁻¹ * lam) ''
      {lam : F | (charCubic hq c).IsRoot lam ∧ lam ^ (sqrtCard F + 1) = 1} =
      ccSqrtLineSet hq c := by
  have hcs : c ^ sqrtCard F ≠ 0 := pow_ne_zero _ hc
  ext y₀; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨lam, ⟨hr, h1⟩, rfl⟩
             exact mem_ccSqrtLineSet_of_isRoot_charCubic_of_pow_eq_one hq hc hr h1,
    fun hy₀ ↦ ⟨c ^ sqrtCard F * (1 - y₀),
      isRoot_charCubic_and_pow_eq_one_of_mem_ccSqrtLineSet hq hc hy₀, ?_⟩⟩
  rw [inv_mul_cancel_left₀ hcs]; ring

/-- The number `s` of `𝔽_q`-rational `√q`-lines of `C_c` (`c ≠ 0`) equals the number of roots of
`charCubic hq c` lying in `μ_{√q + 1}`. -/
theorem ncard_ccSqrtLineSet_eq (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    (ccSqrtLineSet hq c).ncard =
      {lam : F | (charCubic hq c).IsRoot lam ∧ lam ^ (sqrtCard F + 1) = 1}.ncard := by
  have hinj : Function.Injective (fun lam : F ↦ 1 - (c ^ sqrtCard F)⁻¹ * lam) :=
    fun _ _ h ↦ mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hc)) (by linear_combination -h)
  rw [← image_unitNorm_isRoot_charCubic_eq_ccSqrtLineSet hq hc,
    Set.ncard_image_of_injective _ hinj]

/-- Exact parameterization of all `𝔽_q`-rational inflexions of `C_c` (`c ≠ 0`) by roots `lam` of
`charCubic hq c` whose eigenvector `ccEigenvec hq c lam` lies on `C_c`. -/
theorem ratInflexionPoints_ccMatrix_eq_image (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    ratInflexionPoints (ccMatrix hc) =
      (fun lam : F ↦ Projectivization.mk F (ccEigenvec hq c lam) (ccEigenvec_ne_zero hq c lam)) ''
        {lam : F | (charCubic hq c).IsRoot lam ∧
          MvPolynomial.eval (ccEigenvec hq c lam) (curvePoly (ccMatrix hc).1) = 0} := by
  ext P; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hP_curve := ratInflexionPoints_subset_curveRatPoints (ccMatrix hc) hP
    have hnot_Z : P ∉ (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F :=
      fun hZ ↦ by
        have hmemZ : P ∈ curveRatPoints (ccMatrix hc) ∩
            (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F := ⟨hP_curve, hZ⟩
        rw [curveRatPoints_ccMatrix_inter_zeroSet_X2 hq hc] at hmemZ
        rcases hmemZ with rfl | rfl
        · exact not_isRatInflexion_mk_coord0_ccMatrix hq hc (mem_ratInflexionPoints_iff.mp hP)
        · exact not_isRatInflexion_mk_coord1_ccMatrix hq hc (mem_ratInflexionPoints_iff.mp hP)
    have haff : P ∈ curveRatPoints (ccMatrix hc) \
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F := ⟨hP_curve, hnot_Z⟩
    rw [curveRatPoints_ccMatrix_diff_zeroSet_X2 hc] at haff
    rcases haff with ⟨⟨x₀, y₀⟩, _, rfl⟩
    obtain ⟨_, hroot, hvec⟩ :=
      isRoot_charCubic_of_mk_affine_mem_ratInflexionPoints_ccMatrix hq hc hP
    refine ⟨(c * x₀)⁻¹, ⟨hroot, ?_⟩, ?_⟩
    · rw [← mem_curveRatPoints_mk_iff (ccMatrix hc) (ccEigenvec_ne_zero hq c _)]
      convert hP_curve using 1; congr 1; exact hvec.symm
    · congr 1; exact hvec.symm
  · rintro ⟨lam, ⟨hroot, hev0⟩, rfl⟩
    have hlam0 : lam ≠ 0 := ne_zero_of_isRoot_charCubic hq hc hroot
    have hP_curve : Projectivization.mk F (ccEigenvec hq c lam) (ccEigenvec_ne_zero hq c lam) ∈
        curveRatPoints (ccMatrix hc) := (mem_curveRatPoints_mk_iff (ccMatrix hc) _).mpr hev0
    exact mem_ratInflexionPoints_iff.mpr <|
      (isRatInflexion_iff_exists_smul_tangentMatrix hq (ccMatrix hc) _ hP_curve).mpr
        ⟨Units.mk0 lam hlam0, mulVec_tangentMatrix_ccEigenvec hq hc hroot⟩

/-- The rational inflexion count `I_q(C_c)` (`c ≠ 0`) equals the number of roots `lam` of
`charCubic hq c` satisfying `eval (ccEigenvec hq c lam) (curvePoly (ccMatrix hc).1) = 0`. -/
theorem ratInflexionCount_ccMatrix_eq_ncard (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) :
    ratInflexionCount (ccMatrix hc) =
      {lam : F | (charCubic hq c).IsRoot lam ∧
        MvPolynomial.eval (ccEigenvec hq c lam) (curvePoly (ccMatrix hc).1) = 0}.ncard := by
  rw [ratInflexionCount_def, ratInflexionPoints_ccMatrix_eq_image hq hc,
    Set.ncard_image_of_injective _ (mk_ccEigenvec_injective hq hc)]

private lemma eval_ccEigenvec_eq_zero_of_conjugate_roots (hq : IsSquare (Fintype.card F))
    {c α β γ : F} (hc : c ≠ 0) (hconj : β ^ sqrtCard F * γ = 1)
    (htr : IsCharCubicRootTriple hq c α β γ) :
    MvPolynomial.eval (ccEigenvec hq c β) (curvePoly (ccMatrix hc).1) = 0 := by
  obtain ⟨hγ0, hβr⟩ := pow_sqrtCard_mul_eq_one_iff_pow_eq_inv.mp hconj
  have hβ0 : β ≠ 0 := (pow_sqrtCard_mul_eq_one_iff_eq_inv.mp hconj).1
  have hcs : c ^ sqrtCard F ≠ 0 := pow_ne_zero _ hc
  obtain ⟨hs1, _, hs3⟩ := (isCharCubicRootTriple_iff_vieta hq).mp htr
  have hv0r : ((c * β)⁻¹) ^ sqrtCard F = (c ^ sqrtCard F)⁻¹ * γ := by
    rw [mul_inv, mul_pow, inv_pow, inv_pow, hβr, inv_inv]
  have hv1r : (1 - (c ^ sqrtCard F)⁻¹ * β) ^ sqrtCard F = 1 - c⁻¹ * γ⁻¹ := by
    rw [sub_pow_sqrtCard hq, one_pow, mul_pow, inv_pow, pow_sqrtCard_pow_sqrtCard hq c, hβr]
  rw [eval_curvePoly_ccMatrix hc, ccEigenvec_zero, ccEigenvec_one, ccEigenvec_two,
    one_pow, mul_one, mul_one, mul_one, hv0r, hv1r]
  apply mul_left_cancel₀ (mul_ne_zero hcs (mul_ne_zero hβ0 hγ0))
  rw [mul_zero]
  field_simp [hc, hβ0, hγ0, hcs]
  rw [pow_sqrtCard_eq_pow_sub_one_mul hq c] at hs1 ⊢
  rw [← hs1]
  linear_combination hs1 - c * hs3

/-- In `IsCharCubicCaseV hq c` (three distinct roots `α, β, γ ∈ μ_{√q + 1}`), all three lines
`y = 1 - (c^{√q})⁻¹ * λ_i` belong to `ccSqrtLineSet hq c`, `N_q(C_c) = q + 2√q + 1`, and `C_c` has
no `𝔽_q`-rational inflexions (`ratInflexionPoints (ccMatrix hc) = ∅`,
`ratInflexionCount (ccMatrix hc) = 0`). -/
theorem ccSqrtLineSet_and_ratInflexionPoints_of_caseV (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) (hV : IsCharCubicCaseV hq c) :
    (∀ {α β γ : F}, α ≠ β → β ≠ γ → α ≠ γ →
      α ^ (sqrtCard F + 1) = 1 → β ^ (sqrtCard F + 1) = 1 → γ ^ (sqrtCard F + 1) = 1 →
      IsCharCubicRootTriple hq c α β γ →
        1 - (c ^ sqrtCard F)⁻¹ * α ∈ ccSqrtLineSet hq c ∧
        1 - (c ^ sqrtCard F)⁻¹ * β ∈ ccSqrtLineSet hq c ∧
        1 - (c ^ sqrtCard F)⁻¹ * γ ∈ ccSqrtLineSet hq c) ∧
    (ccSqrtLineSet hq c).ncard = 3 ∧
    ratPointCount (ccMatrix hc) = Fintype.card F + 2 * sqrtCard F + 1 ∧
    ratInflexionPoints (ccMatrix hc) = ∅ ∧
    ratInflexionCount (ccMatrix hc) = 0 := by
  rw [isCharCubicCaseV_iff] at hV
  obtain ⟨_, α, β, γ, hαβ, hβγ, hαγ, hα1, hβ1, hγ1, htr⟩ := hV
  have hroot_iff (x : F) : (charCubic hq c).IsRoot x ↔ x = α ∨ x = β ∨ x = γ := by
    rw [(isCharCubicRootTriple_def hq c α β γ).mp htr, isRoot_prod_three_iff]
  have hlines : ∀ {a b d : F}, a ≠ b → b ≠ d → a ≠ d →
      a ^ (sqrtCard F + 1) = 1 → b ^ (sqrtCard F + 1) = 1 → d ^ (sqrtCard F + 1) = 1 →
      IsCharCubicRootTriple hq c a b d →
        1 - (c ^ sqrtCard F)⁻¹ * a ∈ ccSqrtLineSet hq c ∧
        1 - (c ^ sqrtCard F)⁻¹ * b ∈ ccSqrtLineSet hq c ∧
        1 - (c ^ sqrtCard F)⁻¹ * d ∈ ccSqrtLineSet hq c := by
    intro a b d _ _ _ ha1 hb1 hd1 htr'
    have hr : ∀ x : F, (x = a ∨ x = b ∨ x = d) → (charCubic hq c).IsRoot x := fun x hx ↦ by
      rw [(isCharCubicRootTriple_def hq c a b d).mp htr', isRoot_prod_three_iff]; exact hx
    exact ⟨mem_ccSqrtLineSet_of_isRoot_charCubic_of_pow_eq_one hq hc (hr a (Or.inl rfl)) ha1,
      mem_ccSqrtLineSet_of_isRoot_charCubic_of_pow_eq_one hq hc (hr b (Or.inr (Or.inl rfl))) hb1,
      mem_ccSqrtLineSet_of_isRoot_charCubic_of_pow_eq_one hq hc (hr d (Or.inr (Or.inr rfl))) hd1⟩
  have hunit_set : {lam : F | (charCubic hq c).IsRoot lam ∧ lam ^ (sqrtCard F + 1) = 1} =
      {α, β, γ} := by
    ext x; simp only [Set.mem_ofPred_eq, hroot_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, by rintro (rfl | rfl | rfl); exacts [⟨Or.inl rfl, hα1⟩,
      ⟨Or.inr (Or.inl rfl), hβ1⟩, ⟨Or.inr (Or.inr rfl), hγ1⟩]⟩
  have hs3 : (ccSqrtLineSet hq c).ncard = 3 := by
    rw [ncard_ccSqrtLineSet_eq hq hc, hunit_set,
      Set.ncard_insert_of_notMem (by simp [hαβ, hαγ]), Set.ncard_pair hβγ]
  have hN : ratPointCount (ccMatrix hc) = Fintype.card F + 2 * sqrtCard F + 1 := by
    rw [ratPointCount_ccMatrix_eq hq hc, hs3]; have := sqrtCard_add_one_le_card hq; omega
  have hempty_eig : {lam : F | (charCubic hq c).IsRoot lam ∧
      MvPolynomial.eval (ccEigenvec hq c lam) (curvePoly (ccMatrix hc).1) = 0} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hx, hev0⟩
    have hx1 : x ^ (sqrtCard F + 1) = 1 := by
      rcases (hroot_iff x).mp hx with rfl | rfl | rfl <;> assumption
    have hd0 := (mk_ccEigenvec_mem_ratInflexionPoints_iff_of_unitNorm_isRoot hq hc hx hx1).2.1.mp
      ((mem_curveRatPoints_mk_iff (ccMatrix hc) _).mpr hev0)
    rw [(isCharCubicRootTriple_def hq c α β γ).mp htr] at hd0
    exact derivative_prod_three_eval_ne_zero hαβ hβγ hαγ ((hroot_iff x).mp hx) hd0
  have hinf_empty : ratInflexionPoints (ccMatrix hc) = ∅ := by
    rw [ratInflexionPoints_ccMatrix_eq_image hq hc, hempty_eig, Set.image_empty]
  exact ⟨hlines, hs3, hN, hinf_empty, by rw [ratInflexionCount_def, hinf_empty, Set.ncard_empty]⟩

/-- When `charCubic hq c` (`c ≠ 0`) splits into three distinct roots `α, β, γ` of which `α` is the
unique root in `μ_{√q + 1}`, we have `β^{√q} * γ = 1`, `[ccEigenvec hq c β]` and
`[ccEigenvec hq c γ]` are two distinct rational inflexions of `C_c`, `[ccEigenvec hq c α]` does not
lie on `C_c`, and `ratInflexionCount (ccMatrix hc) = 2`. -/
theorem ratInflexionPoints_of_caseIII (hq : IsSquare (Fintype.card F)) {c α β γ : F}
    (hc : c ≠ 0) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ)
    (hα1 : α ^ (sqrtCard F + 1) = 1) (hβ_nu : β ^ (sqrtCard F + 1) ≠ 1)
    (hγ_nu : γ ^ (sqrtCard F + 1) ≠ 1) (htr : IsCharCubicRootTriple hq c α β γ) :
    β ^ sqrtCard F * γ = 1 ∧
    Projectivization.mk F (ccEigenvec hq c β) (ccEigenvec_ne_zero hq c β) ≠
      Projectivization.mk F (ccEigenvec hq c γ) (ccEigenvec_ne_zero hq c γ) ∧
    Projectivization.mk F (ccEigenvec hq c α) (ccEigenvec_ne_zero hq c α) ∉
      curveRatPoints (ccMatrix hc) ∧
    ratInflexionPoints (ccMatrix hc) =
      {Projectivization.mk F (ccEigenvec hq c β) (ccEigenvec_ne_zero hq c β),
        Projectivization.mk F (ccEigenvec hq c γ) (ccEigenvec_ne_zero hq c γ)} ∧
    ratInflexionCount (ccMatrix hc) = 2 := by
  have hroot_iff (x : F) : (charCubic hq c).IsRoot x ↔ x = α ∨ x = β ∨ x = γ := by
    rw [(isCharCubicRootTriple_def hq c α β γ).mp htr, isRoot_prod_three_iff]
  have hconj : β ^ sqrtCard F * γ = 1 := by
    rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
    · rw [isCharCubicCaseI_iff] at hI
      exact absurd ((hroot_iff α).mpr (Or.inl rfl))
        (not_isRoot_of_irreducible_deg_three hI.2 (natDegree_charCubic hq c) α)
    · rw [isCharCubicCaseII_iff] at hII; obtain ⟨_, a, ha⟩ := hII
      have hr_a (x : F) (hx : (charCubic hq c).IsRoot x) : x = a := by
        rw [Polynomial.IsRoot.def, ha] at hx
        exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by simpa using hx))
      exact absurd ((hr_a α ((hroot_iff α).mpr (Or.inl rfl))).trans
        (hr_a β ((hroot_iff β).mpr (Or.inr (Or.inl rfl)))).symm) hαβ
    · rw [isCharCubicCaseIII_iff] at hIII
      obtain ⟨_, a, b, d, hab, hbd, had, ha1, _, _, hbd_conj, htr'⟩ := hIII
      have hr' (x : F) (hx : x = a ∨ x = b ∨ x = d) : x = α ∨ x = β ∨ x = γ :=
        (hroot_iff x).mp (by
          rw [(isCharCubicRootTriple_def hq c a b d).mp htr', isRoot_prod_three_iff]; exact hx)
      have ha_eq : a = α := by
        rcases hr' a (Or.inl rfl) with rfl | rfl | rfl
        · rfl
        · exact absurd ha1 hβ_nu
        · exact absurd ha1 hγ_nu
      subst ha_eq
      have hb_cases : b = β ∨ b = γ := (hr' b (Or.inr (Or.inl rfl))).resolve_left hab.symm
      have hd_cases : d = β ∨ d = γ := (hr' d (Or.inr (Or.inr rfl))).resolve_left had.symm
      rcases hb_cases with rfl | rfl <;> rcases hd_cases with rfl | rfl
      · exact absurd rfl hbd
      · exact hbd_conj
      · rw [mul_comm]; exact (pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one hq).mp hbd_conj
      · exact absurd rfl hbd
    · rw [isCharCubicCaseIV_iff] at hIV; obtain ⟨_, a, b, _, ha1, hb1, htr'⟩ := hIV
      have hβ_in : β = a ∨ β = a ∨ β = b := by
        have hβr := (hroot_iff β).mpr (Or.inr (Or.inl rfl))
        rwa [(isCharCubicRootTriple_def hq c a a b).mp htr', isRoot_prod_three_iff] at hβr
      rcases hβ_in with rfl | rfl | rfl <;> exact absurd ‹_› hβ_nu
    · rw [isCharCubicCaseV_iff] at hV; obtain ⟨_, a, b, d, _, _, _, ha1, hb1, hd1, htr'⟩ := hV
      have hβ_in : β = a ∨ β = b ∨ β = d := by
        have hβr := (hroot_iff β).mpr (Or.inr (Or.inl rfl))
        rwa [(isCharCubicRootTriple_def hq c a b d).mp htr', isRoot_prod_three_iff] at hβr
      rcases hβ_in with rfl | rfl | rfl <;> exact absurd ‹_› hβ_nu
  have htr_swap : IsCharCubicRootTriple hq c α γ β := by
    rw [isCharCubicRootTriple_def] at htr ⊢; rw [htr]; ring
  have hconj_swap : γ ^ sqrtCard F * β = 1 := by
    rw [mul_comm]; exact (pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one hq).mp hconj
  have hev_β := eval_ccEigenvec_eq_zero_of_conjugate_roots hq hc hconj htr
  have hev_γ := eval_ccEigenvec_eq_zero_of_conjugate_roots hq hc hconj_swap htr_swap
  have hα_not_curve : Projectivization.mk F (ccEigenvec hq c α) (ccEigenvec_ne_zero hq c α) ∉
      curveRatPoints (ccMatrix hc) := fun hPα ↦ by
    have hd0 := (mk_ccEigenvec_mem_ratInflexionPoints_iff_of_unitNorm_isRoot hq hc
      ((hroot_iff α).mpr (Or.inl rfl)) hα1).2.1.mp hPα
    rw [(isCharCubicRootTriple_def hq c α β γ).mp htr] at hd0
    exact derivative_prod_three_eval_first hαβ hαγ hd0
  have heig_set : {lam : F | (charCubic hq c).IsRoot lam ∧
      MvPolynomial.eval (ccEigenvec hq c lam) (curvePoly (ccMatrix hc).1) = 0} = {β, γ} := by
    ext x; simp only [Set.mem_ofPred_eq, hroot_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, by rintro (rfl | rfl); exacts [⟨Or.inr (Or.inl rfl), hev_β⟩,
      ⟨Or.inr (Or.inr rfl), hev_γ⟩]⟩
    rintro ⟨rfl | rfl | rfl, hev0⟩
    · exact absurd ((mem_curveRatPoints_mk_iff (ccMatrix hc) _).mpr hev0) hα_not_curve
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hne_mk : Projectivization.mk F (ccEigenvec hq c β) (ccEigenvec_ne_zero hq c β) ≠
      Projectivization.mk F (ccEigenvec hq c γ) (ccEigenvec_ne_zero hq c γ) :=
    fun h ↦ hβγ (mk_ccEigenvec_injective hq hc h)
  have hinf_set : ratInflexionPoints (ccMatrix hc) =
      {Projectivization.mk F (ccEigenvec hq c β) (ccEigenvec_ne_zero hq c β),
        Projectivization.mk F (ccEigenvec hq c γ) (ccEigenvec_ne_zero hq c γ)} := by
    rw [ratInflexionPoints_ccMatrix_eq_image hq hc, heig_set, Set.image_pair]
  exact ⟨hconj, hne_mk, hα_not_curve, hinf_set,
    by rw [ratInflexionCount_def, hinf_set, Set.ncard_pair hne_mk]⟩

/-- Exact curve type `(q - √q + 1, 0)` of `C_c` in Case I (`charCubic hq c` irreducible). -/
theorem curveType_ccMatrix_of_caseI (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0)
    (hI : IsCharCubicCaseI hq c) :
    curveType (ccMatrix hc) = (Fintype.card F - sqrtCard F + 1, 0) := by
  rw [isCharCubicCaseI_iff] at hI
  have hnoroot := not_isRoot_of_irreducible_deg_three hI.2 (natDegree_charCubic hq c)
  have hempty₁ : {lam : F | (charCubic hq c).IsRoot lam ∧ lam ^ (sqrtCard F + 1) = 1} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hnoroot x hx.1
  have hempty₂ : {lam : F | (charCubic hq c).IsRoot lam ∧
      MvPolynomial.eval (ccEigenvec hq c lam) (curvePoly (ccMatrix hc).1) = 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hnoroot x hx.1
  rw [curveType_def, ratPointCount_ccMatrix_eq hq hc, ncard_ccSqrtLineSet_eq hq hc, hempty₁,
    ratInflexionCount_ccMatrix_eq_ncard hq hc, hempty₂, Set.ncard_empty, zero_mul, add_zero]

/-- Exact curve type `(q + 1, 1)` of `C_c` in Case II (`charCubic hq c` has a triple root). -/
theorem curveType_ccMatrix_of_caseII (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0)
    (hII : IsCharCubicCaseII hq c) :
    curveType (ccMatrix hc) = (Fintype.card F + 1, 1) := by
  rw [isCharCubicCaseII_iff] at hII; obtain ⟨_, α, hα⟩ := hII
  obtain ⟨_, rfl, _⟩ := (exists_triple_root_charCubic_iff hq hc).mp hα.symm
  have hroot_iff (x : F) : (charCubic hq c).IsRoot x ↔ x = 1 := by
    rw [Polynomial.IsRoot.def, hα]; simp [pow_eq_zero_iff (by decide : 3 ≠ 0), sub_eq_zero]
  have hs1 : (ccSqrtLineSet hq c).ncard = 1 := by
    rw [ncard_ccSqrtLineSet_eq hq hc]
    have hset : {lam : F | (charCubic hq c).IsRoot lam ∧ lam ^ (sqrtCard F + 1) = 1} = {1} := by
      ext x; simp only [Set.mem_ofPred_eq, hroot_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, by rintro rfl; exact ⟨rfl, one_pow _⟩⟩
    rw [hset, Set.ncard_singleton]
  have hdvd1 : (Polynomial.X - Polynomial.C (1 : F)) ^ 2 ∣ charCubic hq c :=
    ⟨Polynomial.X - Polynomial.C 1, by rw [hα]; ring⟩
  have hinf1 := (pow_eq_one_and_mem_ratInflexionPoints_of_sq_dvd_charCubic hq hc hdvd1).2
  have hev1 : MvPolynomial.eval (ccEigenvec hq c 1) (curvePoly (ccMatrix hc).1) = 0 :=
    (mem_curveRatPoints_mk_iff (ccMatrix hc) _).mp
      (ratInflexionPoints_subset_curveRatPoints (ccMatrix hc) hinf1)
  have hi1 : ratInflexionCount (ccMatrix hc) = 1 := by
    rw [ratInflexionCount_ccMatrix_eq_ncard hq hc]
    have hset : {lam : F | (charCubic hq c).IsRoot lam ∧
        MvPolynomial.eval (ccEigenvec hq c lam) (curvePoly (ccMatrix hc).1) = 0} = {1} := by
      ext x; simp only [Set.mem_ofPred_eq, hroot_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, by rintro rfl; exact ⟨rfl, hev1⟩⟩
    rw [hset, Set.ncard_singleton]
  have hN : ratPointCount (ccMatrix hc) = Fintype.card F + 1 := by
    rw [ratPointCount_ccMatrix_eq hq hc, hs1, one_mul]; have := sqrtCard_add_one_le_card hq; omega
  rw [curveType_def, hN, hi1]

/-- Exact curve type `(q + 1, 2)` of `C_c` in Case III (one root in `μ_{√q + 1}` and two distinct
conjugate-inverse roots). -/
theorem curveType_ccMatrix_of_caseIII (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0)
    (hIII : IsCharCubicCaseIII hq c) :
    curveType (ccMatrix hc) = (Fintype.card F + 1, 2) := by
  rw [isCharCubicCaseIII_iff] at hIII
  obtain ⟨_, α, β, γ, hαβ, hβγ, hαγ, hα1, hβ_nu, hγ_nu, _, htr⟩ := hIII
  have hroot_iff (x : F) : (charCubic hq c).IsRoot x ↔ x = α ∨ x = β ∨ x = γ := by
    rw [(isCharCubicRootTriple_def hq c α β γ).mp htr, isRoot_prod_three_iff]
  have hs1 : (ccSqrtLineSet hq c).ncard = 1 := by
    rw [ncard_ccSqrtLineSet_eq hq hc]
    have hset : {lam : F | (charCubic hq c).IsRoot lam ∧ lam ^ (sqrtCard F + 1) = 1} = {α} := by
      ext x; simp only [Set.mem_ofPred_eq, hroot_iff, Set.mem_singleton_iff]
      refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, hα1⟩⟩
      rintro ⟨rfl | rfl | rfl, hx1⟩; exacts [rfl, absurd hx1 hβ_nu, absurd hx1 hγ_nu]
    rw [hset, Set.ncard_singleton]
  have hN : ratPointCount (ccMatrix hc) = Fintype.card F + 1 := by
    rw [ratPointCount_ccMatrix_eq hq hc, hs1, one_mul]; have := sqrtCard_add_one_le_card hq; omega
  rw [curveType_def, hN,
    (ratInflexionPoints_of_caseIII hq hc hαβ hβγ hαγ hα1 hβ_nu hγ_nu htr).2.2.2.2]

/-- Exact curve type `(q + √q + 1, 1)` of `C_c` in Case IV (a double root and a distinct simple
root, both in `μ_{√q + 1}`). -/
theorem curveType_ccMatrix_of_caseIV (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0)
    (hIV : IsCharCubicCaseIV hq c) :
    curveType (ccMatrix hc) = (Fintype.card F + sqrtCard F + 1, 1) := by
  rw [isCharCubicCaseIV_iff] at hIV; obtain ⟨_, α, β, hαβ, hα1, hβ1, htr⟩ := hIV
  have hroot_iff (x : F) : (charCubic hq c).IsRoot x ↔ x = α ∨ x = β := by
    rw [(isCharCubicRootTriple_def hq c α α β).mp htr, isRoot_prod_three_iff]; tauto
  have hs2 : (ccSqrtLineSet hq c).ncard = 2 := by
    rw [ncard_ccSqrtLineSet_eq hq hc]
    have hset : {lam : F | (charCubic hq c).IsRoot lam ∧ lam ^ (sqrtCard F + 1) = 1} = {α, β} := by
      ext x; simp only [Set.mem_ofPred_eq, hroot_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, by rintro (rfl | rfl); exacts [⟨Or.inl rfl, hα1⟩, ⟨Or.inr rfl, hβ1⟩]⟩
    rw [hset, Set.ncard_pair hαβ]
  have hN : ratPointCount (ccMatrix hc) = Fintype.card F + sqrtCard F + 1 := by
    rw [ratPointCount_ccMatrix_eq hq hc, hs2]; have := sqrtCard_add_one_le_card hq; omega
  have hdvd_α : (Polynomial.X - Polynomial.C α) ^ 2 ∣ charCubic hq c :=
    (sq_sub_C_dvd_charCubic_iff hq).mpr ⟨β, htr⟩
  have hinf_α := (pow_eq_one_and_mem_ratInflexionPoints_of_sq_dvd_charCubic hq hc hdvd_α).2
  have hev_α : MvPolynomial.eval (ccEigenvec hq c α) (curvePoly (ccMatrix hc).1) = 0 :=
    (mem_curveRatPoints_mk_iff (ccMatrix hc) _).mp
      (ratInflexionPoints_subset_curveRatPoints (ccMatrix hc) hinf_α)
  have hev_β_ne : MvPolynomial.eval (ccEigenvec hq c β) (curvePoly (ccMatrix hc).1) ≠ 0 :=
    fun hev0 ↦ by
      have hd0 := (mk_ccEigenvec_mem_ratInflexionPoints_iff_of_unitNorm_isRoot hq hc
        ((hroot_iff β).mpr (Or.inr rfl)) hβ1).2.1.mp
        ((mem_curveRatPoints_mk_iff (ccMatrix hc) _).mpr hev0)
      rw [(isCharCubicRootTriple_def hq c α α β).mp htr,
        show (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C α) *
            (Polynomial.X - Polynomial.C β) =
          (Polynomial.X - Polynomial.C β) * (Polynomial.X - Polynomial.C α) *
            (Polynomial.X - Polynomial.C α) by ring] at hd0
      exact derivative_prod_three_eval_first hαβ.symm hαβ.symm hd0
  have hi1 : ratInflexionCount (ccMatrix hc) = 1 := by
    rw [ratInflexionCount_ccMatrix_eq_ncard hq hc]
    have hset : {lam : F | (charCubic hq c).IsRoot lam ∧
        MvPolynomial.eval (ccEigenvec hq c lam) (curvePoly (ccMatrix hc).1) = 0} = {α} := by
      ext x; simp only [Set.mem_ofPred_eq, hroot_iff, Set.mem_singleton_iff]
      refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, hev_α⟩⟩
      rintro ⟨rfl | rfl, hev0⟩; exacts [rfl, absurd hev0 hev_β_ne]
    rw [hset, Set.ncard_singleton]
  rw [curveType_def, hN, hi1]

/-- Exact curve type `(q + 2√q + 1, 0)` of `C_c` in Case V (three distinct roots, all in
`μ_{√q + 1}`). -/
theorem curveType_ccMatrix_of_caseV (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0)
    (hV : IsCharCubicCaseV hq c) :
    curveType (ccMatrix hc) = (Fintype.card F + 2 * sqrtCard F + 1, 0) := by
  obtain ⟨_, _, hN, _, hi0⟩ := ccSqrtLineSet_and_ratInflexionPoints_of_caseV hq hc hV
  rw [curveType_def, hN, hi0]

/-- Pairwise mutual exclusivity of the five characteristic-cubic cases `IsCharCubicCaseI` through
`IsCharCubicCaseV`. -/
theorem charCubic_cases_exclusive (hq : IsSquare (Fintype.card F)) (c : F) :
    ¬ (IsCharCubicCaseI hq c ∧ IsCharCubicCaseII hq c) ∧
    ¬ (IsCharCubicCaseI hq c ∧ IsCharCubicCaseIII hq c) ∧
    ¬ (IsCharCubicCaseI hq c ∧ IsCharCubicCaseIV hq c) ∧
    ¬ (IsCharCubicCaseI hq c ∧ IsCharCubicCaseV hq c) ∧
    ¬ (IsCharCubicCaseII hq c ∧ IsCharCubicCaseIII hq c) ∧
    ¬ (IsCharCubicCaseII hq c ∧ IsCharCubicCaseIV hq c) ∧
    ¬ (IsCharCubicCaseII hq c ∧ IsCharCubicCaseV hq c) ∧
    ¬ (IsCharCubicCaseIII hq c ∧ IsCharCubicCaseIV hq c) ∧
    ¬ (IsCharCubicCaseIII hq c ∧ IsCharCubicCaseV hq c) ∧
    ¬ (IsCharCubicCaseIV hq c ∧ IsCharCubicCaseV hq c) := by
  by_cases hc : c = 0
  · subst hc; simp [isCharCubicCaseI_iff, isCharCubicCaseII_iff, isCharCubicCaseIII_iff,
      isCharCubicCaseIV_iff, isCharCubicCaseV_iff]
  · have := two_le_sqrtCard hq; have := sqrtCard_add_one_le_card hq
    have h1 := curveType_ccMatrix_of_caseI hq hc; have h2 := curveType_ccMatrix_of_caseII hq hc
    have h3 := curveType_ccMatrix_of_caseIII hq hc; have h4 := curveType_ccMatrix_of_caseIV hq hc
    have h5 := curveType_ccMatrix_of_caseV hq hc
    refine ⟨fun ⟨a, b⟩ ↦ by have e := (h1 a).symm.trans (h2 b); simp at e,
      fun ⟨a, b⟩ ↦ by have e := (h1 a).symm.trans (h3 b); simp at e,
      fun ⟨a, b⟩ ↦ by have e := (h1 a).symm.trans (h4 b); simp at e,
      fun ⟨a, b⟩ ↦ by have e := (h1 a).symm.trans (h5 b); simp only [Prod.mk.injEq] at e; omega,
      fun ⟨a, b⟩ ↦ by have e := (h2 a).symm.trans (h3 b); simp at e,
      fun ⟨a, b⟩ ↦ by have e := (h2 a).symm.trans (h4 b); simp only [Prod.mk.injEq] at e; omega,
      fun ⟨a, b⟩ ↦ by have e := (h2 a).symm.trans (h5 b); simp at e,
      fun ⟨a, b⟩ ↦ by have e := (h3 a).symm.trans (h4 b); simp at e,
      fun ⟨a, b⟩ ↦ by have e := (h3 a).symm.trans (h5 b); simp at e,
      fun ⟨a, b⟩ ↦ by have e := (h4 a).symm.trans (h5 b); simp at e⟩

end InflexionsAndCurveTypes

end Papers.arxiv_2610_09672

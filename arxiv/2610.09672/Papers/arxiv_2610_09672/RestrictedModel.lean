module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.FrobeniusLinearEq
public import Papers.arxiv_2610_09672.HermitianRelativeCurve

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Papers.arxiv_2610_09672.CharacteristicCubicRoots
import TauCeti.LinearAlgebra.Projectivization.AffineChart

/-!
# Canonical Restricted Model `C_{a,b}` and Complete Classification of `C_{a,0}`

This module formalizes the canonical restricted model `C_{a,b}` (`a ≠ 0`) for Hermitian-relative
plane curves possessing a rational non-inflexion point and classifies rational point counts,
rational inflexion counts, and curve types `(N_q(C_{a,0}), I_q(C_{a,0}))` for `C_{a,0}` over a
finite field `F` of square cardinality `q`, under standard Lean axioms.

## Main declarations

* `cabRawMatrix`, `cabMatrix`, `aeval_curvePoly_cabMatrix`,
  `exists_not_isRatInflexion_iff_areProjectivelyEquivalentCurve_cabMatrix`
* `ca0Matrix`, `ratPointCount_ca0Matrix_eq`, `ratPointCount_ca0Matrix_ge`,
  `ratPointCount_ca0Matrix_of_gcd_eq_one`, `ratPointCount_ca0Matrix_of_gcd_eq_three`
* `val_tangentMatrix_ca0Matrix`, `det_smul_one_sub_tangentMatrix_ca0Matrix`,
  `mk_affine_mem_ratInflexionPoints_ca0Matrix_iff`, `ratInflexionCount_ca0Matrix`
* `pow_card_sub_one_div_three_eq_one_iff_exists_pow_three_mul`,
  `curveType_ca0Matrix`, `curveType_ca0Matrix_of_generator`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`, Section 3,
  lines 361--512):
  * Proposition (`\label{Cab}`, `\eqref{eqCab}`): `cabRawMatrix`, `cabMatrix`,
    `aeval_curvePoly_cabMatrix`,
    `exists_not_isRatInflexion_iff_areProjectivelyEquivalentCurve_cabMatrix`.
  * Proposition (`\label{N_qCa0}`): `ca0Matrix`, `curveRatPoints_ca0Matrix_inter_zeroSet_X2`,
    `curveRatPoints_ca0Matrix_diff_zeroSet_X2`, `ratPointCount_ca0Matrix_eq`,
    `ratPointCount_ca0Matrix_of_gcd_eq_one`, `ratPointCount_ca0Matrix_of_gcd_eq_three`.
  * Proposition (`\label{I_qCa0}`, `\eqref{charpoly}`, `\eqref{eqinfl}`):
    `val_tangentMatrix_ca0Matrix`, `det_smul_one_sub_tangentMatrix_ca0Matrix`,
    `not_isRatInflexion_mk_coord0_and_coord1_ca0Matrix`,
    `mk_affine_mem_ratInflexionPoints_ca0Matrix_iff`, `ratInflexionCount_ca0Matrix`.
  * Theorem (`\label{Ca0}`): `curveType_ca0Matrix`, `curveType_ca0Matrix_of_generator`,
    `ratPointCount_ca0Matrix_ge`.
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

private lemma sqrtCard_mod_three_eq_zero_iff (hq : IsSquare (Fintype.card F)) :
    sqrtCard F % 3 = 0 ↔ ringChar F = 3 := by
  obtain ⟨m, hm, hprime, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  exact ⟨fun h0 ↦ (Nat.Prime.dvd_iff_eq hprime (by decide : 3 ≠ 1)).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_three (hsqrt ▸ Nat.dvd_of_mod_eq_zero h0)),
    fun hp3 ↦ by rw [hsqrt, hp3, Nat.pow_mod, Nat.mod_self, zero_pow hm.ne', Nat.zero_mod]⟩

private lemma three_ne_zero_of_mod_ne_zero (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 ≠ 0) : (3 : F) ≠ 0 := fun h3 ↦ by
  obtain ⟨_, _, hprime, _, _⟩ := exists_prime_pow_sqrtCard hq
  exact hmod ((sqrtCard_mod_three_eq_zero_iff hq).mpr
    ((Nat.Prime.dvd_iff_eq Nat.prime_three hprime.ne_one).mp (ringChar.dvd h3)).symm)

private lemma coe_omega_pow_eq_one_iff {ω : Fˣ} (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) (n : ℕ) :
    (ω : F) ^ n = 1 ↔ Fintype.card F - 1 ∣ n := by
  rw [← Units.val_pow_eq_pow_val ω n, ← Units.val_one, Units.val_inj,
    ← orderOf_dvd_iff_pow_eq_one, orderOf_generator_units hω]

private lemma exists_nat_lt_card_sub_one_pow_eq {ω : Fˣ}
    (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) {a : F} (ha : a ≠ 0) :
    ∃ j < Fintype.card F - 1, a = ((ω ^ j : Fˣ) : F) := by
  classical
  have hord : orderOf ω = Fintype.card F - 1 := orderOf_generator_units hω
  let f : Fin (Fintype.card F - 1) → Fˣ := fun k ↦ ω ^ (k : ℕ)
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ Fin.ext <|
    pow_injOn_Iio_orderOf (by simp [hord]) (by simp [hord]) heq
  obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_fin, Fintype.card_units]⟩).2 (Units.mk0 a ha)
  exact ⟨k.1, k.2, by simpa [f] using (congrArg Units.val hk).symm⟩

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

end Helpers

/-! ### 1. Canonical Restricted Model `C_{a,b}` -/

section CabMatrixDefs
variable {F : Type*} [Field F]

/-- Raw `3 × 3` matrix `!![0, 0, 1; 1, 0, 0; b, a, 0]` defining the curve `C_{a,b}`. -/
def cabRawMatrix (a b : F) : Matrix (Fin 3) (Fin 3) F := !![0, 0, 1; 1, 0, 0; b, a, 0]

/-- Definitional unfolding of `cabRawMatrix`. -/
theorem cabRawMatrix_def (a b : F) : cabRawMatrix a b = !![0, 0, 1; 1, 0, 0; b, a, 0] := by rfl

/-- The determinant of `cabRawMatrix a b` equals `a`. -/
@[simp] theorem det_cabRawMatrix (a b : F) : (cabRawMatrix a b).det = a := by
  rw [cabRawMatrix_def, Matrix.det_fin_three]; simp

/-- Invertible matrix in `GL(3, F)` associated with `C_{a,b}` for `a ≠ 0`. -/
noncomputable def cabMatrix {a : F} (ha : a ≠ 0) (b : F) : GeneralLinearGroup (Fin 3) F where
  val := cabRawMatrix a b
  inv := !![0, 1, 0; 0, -a⁻¹ * b, a⁻¹; 1, 0, 0]
  val_inv := by
    rw [cabRawMatrix_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, ha]
  inv_val := by
    rw [cabRawMatrix_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, ha]

/-- Underlying matrix of `cabMatrix ha b`. -/
@[simp, grind =] theorem val_cabMatrix {a : F} (ha : a ≠ 0) (b : F) :
    (cabMatrix ha b).1 = cabRawMatrix a b := by rfl

/-- Explicit inverse matrix of `cabMatrix ha b`. -/
theorem val_inv_cabMatrix {a : F} (ha : a ≠ 0) (b : F) :
    ((cabMatrix ha b)⁻¹).1 = !![0, 1, 0; 0, -a⁻¹ * b, a⁻¹; 1, 0, 0] := by rfl

/-- Invertible matrix `cabMatrix ha 0 = !![0, 0, 1; 1, 0, 0; 0, a, 0]` defining `C_{a,0}`. -/
noncomputable def ca0Matrix {a : F} (ha : a ≠ 0) : GeneralLinearGroup (Fin 3) F := cabMatrix ha 0

/-- Definitional unfolding of `ca0Matrix`. -/
theorem ca0Matrix_def {a : F} (ha : a ≠ 0) : ca0Matrix ha = cabMatrix ha 0 := by rfl

/-- Underlying matrix of `ca0Matrix ha`. -/
@[simp, grind =] theorem val_ca0Matrix {a : F} (ha : a ≠ 0) :
    (ca0Matrix ha).1 = cabRawMatrix a 0 := by rfl

end CabMatrixDefs

section CabModel
variable {F : Type*} [Field F] [Fintype F]

/-- Evaluation of `curvePoly (cabMatrix ha b).1` in any `F`-algebra `R`:
`x^{√q} z + y^{√q} x + b z^{√q} x + a z^{√q} y`. -/
theorem aeval_curvePoly_cabMatrix {R : Type*} [CommSemiring R] [Algebra F R]
    {a : F} (ha : a ≠ 0) (b : F) (v : Fin 3 → R) :
    MvPolynomial.aeval v (curvePoly (cabMatrix ha b).1) =
      v 0 ^ sqrtCard F * v 2 + v 1 ^ sqrtCard F * v 0 +
        algebraMap F R b * v 2 ^ sqrtCard F * v 0 +
        algebraMap F R a * v 2 ^ sqrtCard F * v 1 := by
  rw [val_cabMatrix, cabRawMatrix_def, aeval_curvePoly, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp; ring

/-- Base-field evaluation of `curvePoly (cabMatrix ha b).1`. -/
theorem eval_curvePoly_cabMatrix {a : F} (ha : a ≠ 0) (b : F) (v : Fin 3 → F) :
    MvPolynomial.eval v (curvePoly (cabMatrix ha b).1) =
      v 0 ^ sqrtCard F * v 2 + v 1 ^ sqrtCard F * v 0 +
        b * v 2 ^ sqrtCard F * v 0 + a * v 2 ^ sqrtCard F * v 1 := by
  simpa using aeval_curvePoly_cabMatrix (R := F) ha b v

/-- The coordinate point `[1 : 0 : 0]` lies on `C_{a,b}(𝔽_q)`. -/
theorem mk_coord0_mem_curveRatPoints_cabMatrix (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) (b : F) :
    Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp) ∈
      curveRatPoints (cabMatrix ha b) := by
  rw [mem_curveRatPoints_mk_iff, eval_curvePoly_cabMatrix]; simp [zero_pow (sqrtCard_ne_zero hq)]

/-- The coordinate point `[0 : 1 : 0]` lies on `C_{a,b}(𝔽_q)`. -/
theorem mk_coord1_mem_curveRatPoints_cabMatrix (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) (b : F) :
    Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp) ∈
      curveRatPoints (cabMatrix ha b) := by
  rw [mem_curveRatPoints_mk_iff, eval_curvePoly_cabMatrix]; simp [zero_pow (sqrtCard_ne_zero hq)]

/-- The coordinate point `[0 : 0 : 1]` lies on `C_{a,b}(𝔽_q)`. -/
theorem mk_coord2_mem_curveRatPoints_cabMatrix (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) (b : F) :
    Projectivization.mk F (![0, 0, 1] : Fin 3 → F) (by simp) ∈
      curveRatPoints (cabMatrix ha b) := by
  rw [mem_curveRatPoints_mk_iff, eval_curvePoly_cabMatrix]; simp [zero_pow (sqrtCard_ne_zero hq)]

/-- The coordinate point `[1 : 0 : 0]` is not an `𝔽_q`-rational inflexion of `C_{a,b}`. -/
theorem not_isRatInflexion_mk_coord0_cabMatrix (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) (b : F) :
    ¬ IsRatInflexion (cabMatrix ha b)
      (Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp)) := by
  intro hinf; rw [isRatInflexion_iff, isInflexion_iff] at hinf
  have hQcurve : Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp) ∈
      curvePoints F (cabMatrix ha b) := by
    rw [← curveRatPoints_def]; exact mk_coord1_mem_curveRatPoints_cabMatrix hq ha b
  have hQtan : Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp) ∈
      tangentLine F (cabMatrix ha b)
        (Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp)) := by
    rw [mem_tangentLine_mk_iff, tangentCovec_dotProduct, val_cabMatrix, cabRawMatrix_def,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [zero_pow (sqrtCard_ne_zero hq)]
  exact mk_coordVec0_ne_mk_coordVec1 (hinf.2 _ hQtan hQcurve).symm

/-- A Hermitian-relative curve `C_A` possesses an `𝔽_q`-rational non-inflexion point if and only
if `C_A` is projectively equivalent to `C_{a,b}` for some `a, b : F` with `a ≠ 0`. -/
theorem exists_not_isRatInflexion_iff_areProjectivelyEquivalentCurve_cabMatrix
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    (∃ P ∈ curveRatPoints A, ¬ IsRatInflexion A P) ↔
      ∃ (a b : F) (ha : a ≠ 0), AreProjectivelyEquivalentCurve A (cabMatrix ha b) := by
  constructor
  · rintro ⟨P₀, hP₀_rat, hnot₀⟩
    have hP₀ : P₀ ∈ curvePoints F A := by rwa [← curveRatPoints_def]
    let P₁ := tangentResidualMap F hq A P₀; let P₂ := tangentResidualMap F hq A P₁
    have hP₁ := tangentResidualMap_mem_curvePoints F hq A hP₀
    have hP₂ := tangentResidualMap_mem_curvePoints F hq A hP₁
    have hP₁_ne_P₀ : P₁ ≠ P₀ := fun heq ↦ hnot₀
      (isRatInflexion_iff.mpr ((isInflexion_iff_tangentResidualMap_eq_self F hq A hP₀).mpr heq))
    have hinj : Function.Injective (tangentResidualMap F hq A) := by
      rw [funext (tangentResidualMap_eq_generalLinearProjectivizationEquiv hq A)]
      exact (MvPolynomial.generalLinearProjectivizationEquiv F (tangentMatrix hq A)).injective
    have hP₂_ne_P₁ : P₂ ≠ P₁ := fun heq ↦ hP₁_ne_P₀ (hinj heq)
    let v₀ : Fin 3 → F := P₀.rep; let v₁ : Fin 3 → F := P₁.rep; let v₂ : Fin 3 → F := P₂.rep
    have hv₀ : v₀ ≠ 0 := P₀.rep_ne_zero
    have hv₁ : v₁ ≠ 0 := P₁.rep_ne_zero
    have hv₂ : v₂ ≠ 0 := P₂.rep_ne_zero
    have hmk₀ : Projectivization.mk F v₀ hv₀ = P₀ := Projectivization.mk_rep P₀
    have hmk₁ : Projectivization.mk F v₁ hv₁ = P₁ := Projectivization.mk_rep P₁
    have hmk₂ : Projectivization.mk F v₂ hv₂ = P₂ := Projectivization.mk_rep P₂
    have hv₀_0 := (mem_curvePoints_mk_iff F A hv₀).mp (hmk₀.symm ▸ hP₀)
    have hv₁_0 := (mem_curvePoints_mk_iff F A hv₁).mp (hmk₁.symm ▸ hP₁)
    have hv₂_0 := (mem_curvePoints_mk_iff F A hv₂).mp (hmk₂.symm ▸ hP₂)
    have htan01 : tangentCovec F A v₀ ⬝ᵥ v₁ = 0 := by
      rw [← mem_tangentLine_mk_iff F A hv₀ hv₁, hmk₀, hmk₁]
      exact tangentResidualMap_mem_tangentLine F hq A hP₀
    have htan12 : tangentCovec F A v₁ ⬝ᵥ v₂ = 0 := by
      rw [← mem_tangentLine_mk_iff F A hv₁ hv₂, hmk₁, hmk₂]
      exact tangentResidualMap_mem_tangentLine F hq A hP₁
    have htan10_ne : tangentCovec F A v₁ ⬝ᵥ v₀ ≠ 0 := fun htan10 ↦ by
      obtain ⟨c, hc⟩ :=
        exists_smul_of_tangentCovec_dotProduct_eq_zero F hq A hv₀ hv₀_0 htan01 htan10 hv₁_0
      refine hP₁_ne_P₀ (by rw [← hmk₁, ← hmk₀]; exact
        (Projectivization.mk_eq_mk_iff' F v₁ v₀ hv₁ hv₀).mpr ⟨c, hc.symm⟩)
    have htan02_ne : tangentCovec F A v₀ ⬝ᵥ v₂ ≠ 0 := fun htan02 ↦ by
      have hmem : P₂ ∈ curvePoints F A ∩ tangentLine F A P₀ :=
        ⟨hP₂, by rw [← hmk₀, ← hmk₂, mem_tangentLine_mk_iff]; exact htan02⟩
      rw [curvePoints_inter_tangentLine_eq F hq A hP₀] at hmem
      rcases hmem with h20 | h21
      · have hP₀_tan₁ : P₀ ∈ tangentLine F A P₁ :=
          h20 ▸ tangentResidualMap_mem_tangentLine F hq A hP₁
        rw [← hmk₀, ← hmk₁, mem_tangentLine_mk_iff] at hP₀_tan₁; exact htan10_ne hP₀_tan₁
      · exact hP₂_ne_P₁ h21
    let cols : Fin 3 → Fin 3 → F := ![v₀, v₁, v₂]
    let M₀ : Matrix (Fin 3) (Fin 3) F := Matrix.of fun r s ↦ cols s r
    have hM₀_det : M₀.det ≠ 0 := fun hdet0 ↦ by
      obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hlin : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := funext fun r ↦ by
        have hr := congrFun hMc r
        simp only [M₀, cols, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
          Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Pi.zero_apply] at hr
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination hr
      have hc2 : c 2 = 0 := by
        have hd := congrArg (tangentCovec F A v₀ ⬝ᵥ ·) hlin
        simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
          tangentCovec_dotProduct_self, hv₀_0, htan01, mul_zero, zero_add] at hd
        exact (mul_eq_zero.mp hd).resolve_right htan02_ne
      have hc0 : c 0 = 0 := by
        have hd := congrArg (tangentCovec F A v₁ ⬝ᵥ ·) hlin
        simp only [hc2, zero_smul, add_zero, dotProduct_add, dotProduct_smul, dotProduct_zero,
          smul_eq_mul, tangentCovec_dotProduct_self, hv₁_0, mul_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_right htan10_ne
      have hc1 : c 1 = 0 := by
        rw [hc0, hc2, zero_smul, zero_add, zero_smul, add_zero, smul_eq_zero] at hlin
        exact hlin.resolve_right hv₁
      exact hc_ne (funext fun i ↦ by fin_cases i <;> assumption)
    let T₀ : GeneralLinearGroup (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero M₀ hM₀_det
    let A₁ : GeneralLinearGroup (Fin 3) F := mirrorMatrix hq T₀ * A * T₀
    have hA₁_entry (i j : Fin 3) : A₁.1 i j = tangentCovec F A (cols i) ⬝ᵥ cols j := by
      rw [tangentCovec_dotProduct]
      have hval : A₁.1 i j =
          ∑ s : Fin 3, ∑ r : Fin 3, (M₀ r i) ^ sqrtCard F * A.1 r s * M₀ s j := by
        simp only [A₁, T₀, Units.val_mul, val_mirrorMatrix,
          Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.mul_apply,
          Matrix.sigmaConjTranspose_apply, halfFrobenius_apply, Finset.sum_mul]
      rw [hval, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        simp only [M₀, Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]; ring
    have hA₁_00 : A₁.1 0 0 = 0 := by rw [hA₁_entry, tangentCovec_dotProduct_self]; exact hv₀_0
    have hA₁_01 : A₁.1 0 1 = 0 := by rw [hA₁_entry]; exact htan01
    have hA₁_11 : A₁.1 1 1 = 0 := by rw [hA₁_entry, tangentCovec_dotProduct_self]; exact hv₁_0
    have hA₁_12 : A₁.1 1 2 = 0 := by rw [hA₁_entry]; exact htan12
    have hA₁_22 : A₁.1 2 2 = 0 := by rw [hA₁_entry, tangentCovec_dotProduct_self]; exact hv₂_0
    have hA₁_02 : A₁.1 0 2 ≠ 0 := hA₁_entry 0 2 ▸ htan02_ne
    have hA₁_10 : A₁.1 1 0 ≠ 0 := hA₁_entry 1 0 ▸ htan10_ne
    have hA₁_21 : A₁.1 2 1 ≠ 0 := fun h21 ↦ A₁.det.ne_zero <| by
      change A₁.1.det = 0; rw [Matrix.det_fin_three]
      simp [hA₁_00, hA₁_01, hA₁_11, hA₁_12, hA₁_22, h21]
    let u₁₀ : F := (A₁.1 0 2)⁻¹ * A₁.1 1 0
    have hu₁₀ : u₁₀ ≠ 0 := mul_ne_zero (inv_ne_zero hA₁_02) hA₁_10
    let a : F := (A₁.1 0 2)⁻¹ * A₁.1 2 1 * (u₁₀ ^ sqrtCard F)⁻¹
    let b : F := (A₁.1 0 2)⁻¹ * A₁.1 2 0
    have ha : a ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero hA₁_02) hA₁_21) (inv_ne_zero (pow_ne_zero _ hu₁₀))
    let D : GeneralLinearGroup (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.diagonal ![1, (u₁₀ ^ sqrtCard F)⁻¹, 1])
      (by simp [Matrix.det_diagonal, Fin.prod_univ_three, hu₁₀])
    have hEquiv1 : AreProjectivelyCongruent hq A A₁ := (areProjectivelyCongruent_iff hq).mpr
      ⟨T₀, 1, by simp [A₁, Units.val_mul, Matrix.sigmaCongruence_def]⟩
    have hEquiv2 : AreProjectivelyCongruent hq A₁ (cabMatrix ha b) := by
      refine (areProjectivelyCongruent_iff hq).mpr ⟨D, (Units.mk0 (A₁.1 0 2) hA₁_02)⁻¹, ?_⟩
      ext i j; simp only [val_cabMatrix, cabRawMatrix_def, D,
        Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.sigmaCongruence_def,
        Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Matrix.mul_apply,
        Matrix.sigmaConjTranspose_apply, halfFrobenius_apply, Fin.sum_univ_three]
      have hpow_inv : ((u₁₀ ^ sqrtCard F)⁻¹) ^ sqrtCard F = u₁₀⁻¹ := by
        rw [inv_pow, pow_sqrtCard_pow_sqrtCard hq]
      fin_cases i <;> fin_cases j <;>
        first
        | (simp [hA₁_00, hA₁_01, hA₁_11, hA₁_12, hA₁_22, hpow_inv,
             zero_pow (sqrtCard_ne_zero hq), inv_mul_cancel₀ hA₁_02, mul_assoc, a, b]; done)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
             Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
             Fin.reduceEq, not_false_eq_true, hpow_inv, hA₁_11, hA₁_12,
             zero_pow (sqrtCard_ne_zero hq), mul_zero, zero_mul, add_zero, zero_add, mul_one];
           dsimp [u₁₀]; field_simp [hA₁_02, hA₁_10])
    exact ⟨a, b, ha,
      (areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq A (cabMatrix ha b)).mp
        (hEquiv1.trans hEquiv2)⟩
  · rintro ⟨a, b, ha, hEq⟩
    obtain ⟨T, hT⟩ := areProjectivelyEquivalentCurve_iff.mp hEq
    let P₀ : ℙ F (Fin 3 → F) := Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp)
    let e := MvPolynomial.generalLinearProjectivizationEquiv F T
    refine ⟨e P₀, ?_, fun hinf ↦ ?_⟩
    · rw [← hT.image_curveRatPoints hq]
      exact ⟨P₀, mk_coord0_mem_curveRatPoints_cabMatrix hq ha b, rfl⟩
    · have hmem : e P₀ ∈ ratInflexionPoints A := mem_ratInflexionPoints_iff.mpr hinf
      rw [← hT.image_ratInflexionPoints hq, Set.mem_image] at hmem
      rcases hmem with ⟨Q, hQ, heQ⟩; rw [e.injective heQ] at hQ
      exact not_isRatInflexion_mk_coord0_cabMatrix hq ha b (mem_ratInflexionPoints_iff.mp hQ)

end CabModel

/-! ### 2. Rational Point Count on `C_{a,0}` -/

section Ca0RatPoints
variable {F : Type*} [Field F] [Fintype F]

/-- Evaluation of `curvePoly (ca0Matrix ha).1` in any `F`-algebra `R`:
`x^{√q} z + y^{√q} x + a z^{√q} y`. -/
theorem aeval_curvePoly_ca0Matrix {R : Type*} [CommSemiring R] [Algebra F R]
    {a : F} (ha : a ≠ 0) (v : Fin 3 → R) :
    MvPolynomial.aeval v (curvePoly (ca0Matrix ha).1) =
      v 0 ^ sqrtCard F * v 2 + v 1 ^ sqrtCard F * v 0 +
        algebraMap F R a * v 2 ^ sqrtCard F * v 1 := by
  simpa [ca0Matrix_def] using aeval_curvePoly_cabMatrix (R := R) ha 0 v

/-- Base-field evaluation of `curvePoly (ca0Matrix ha).1`. -/
theorem eval_curvePoly_ca0Matrix {a : F} (ha : a ≠ 0) (v : Fin 3 → F) :
    MvPolynomial.eval v (curvePoly (ca0Matrix ha).1) =
      v 0 ^ sqrtCard F * v 2 + v 1 ^ sqrtCard F * v 0 + a * v 2 ^ sqrtCard F * v 1 := by
  simpa using aeval_curvePoly_ca0Matrix (R := F) ha v

/-- The points of `C_{a,0}(𝔽_q)` on `X_2 = 0` are `[1 : 0 : 0]` and `[0 : 1 : 0]`. -/
theorem curveRatPoints_ca0Matrix_inter_zeroSet_X2 (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) :
    curveRatPoints (ca0Matrix ha) ∩
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F =
      {Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp),
        Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp)} := by
  ext P; induction P using Projectivization.ind with | h v hv =>
  rw [Set.mem_inter_iff, mem_curveRatPoints_mk_iff, eval_curvePoly_ca0Matrix,
    (MvPolynomial.isHomogeneous_X F (2 : Fin 3)).mem_projectiveZeroSet_mk_iff hv,
    MvPolynomial.aeval_X]
  refine ⟨fun ⟨hcurve, hv2⟩ ↦ ?_, ?_⟩
  · rw [hv2, mul_zero, zero_add, zero_pow (sqrtCard_ne_zero hq), mul_zero, zero_mul, add_zero]
      at hcurve
    rcases mul_eq_zero.mp hcurve with hv1pow | hv0
    · have hv1 : v 1 = 0 := (pow_eq_zero_iff (sqrtCard_ne_zero hq)).mp hv1pow
      exact Or.inl <| Set.mem_singleton_iff.mpr <|
        (Projectivization.mk_eq_mk_iff' F v _ hv _).mpr ⟨v 0, funext fun i ↦ by
          fin_cases i <;> simp [hv1, hv2]⟩
    · exact Or.inr <| Set.mem_singleton_iff.mpr <|
        (Projectivization.mk_eq_mk_iff' F v _ hv _).mpr ⟨v 1, funext fun i ↦ by
          fin_cases i <;> simp [hv0, hv2]⟩
  · rintro (h0 | h1) <;>
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F v _ hv _).mp
        (Set.mem_singleton_iff.mp ‹_›)
      simp [← congrFun hc 0, ← congrFun hc 1, ← congrFun hc 2, zero_pow (sqrtCard_ne_zero hq)]

/-- There are `2` rational points on `C_{a,0}(𝔽_q)` lying on `X_2 = 0`. -/
theorem ncard_curveRatPoints_ca0Matrix_inter_zeroSet_X2 (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) :
    (curveRatPoints (ca0Matrix ha) ∩
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F).ncard = 2 := by
  rw [curveRatPoints_ca0Matrix_inter_zeroSet_X2 hq ha]
  exact Set.ncard_pair mk_coordVec0_ne_mk_coordVec1

omit [Fintype F] in
private lemma zeroSet_X2_eq_compl_affineOpen :
    ((MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F) =
      (Projectivization.affineOpen (K := F) (2 : Fin 3))ᶜ := by
  ext P; induction P using Projectivization.ind with | h v hv =>
  rw [Set.mem_compl_iff, Projectivization.mk_mem_affineOpen_iff, not_not,
    (MvPolynomial.isHomogeneous_X F (2 : Fin 3)).mem_projectiveZeroSet_mk_iff hv,
    MvPolynomial.aeval_X]

/-- Affine points of `C_{a,0}(𝔽_q)` (`X_2 ≠ 0`) are images `[x : y : 1]` of pairs `(x, y)`
satisfying `x^{√q} + y^{√q} x + a y = 0`. -/
theorem curveRatPoints_ca0Matrix_diff_zeroSet_X2 {a : F} (ha : a ≠ 0) :
    curveRatPoints (ca0Matrix ha) \
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F =
      (fun p : F × F ↦ Projectivization.mk F (![p.1, p.2, 1] : Fin 3 → F) (by simp)) ''
        {p : F × F | p.1 ^ sqrtCard F + p.2 ^ sqrtCard F * p.1 + a * p.2 = 0} := by
  rw [zeroSet_X2_eq_compl_affineOpen, Set.sdiff_compl]
  ext P; induction P using Projectivization.ind with | h v hv =>
  simp only [Set.mem_inter_iff, Projectivization.mk_mem_affineOpen_iff, mem_curveRatPoints_mk_iff,
    eval_curvePoly_ca0Matrix, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hcurve, hv2⟩ ↦ ⟨(v 0 / v 2, v 1 / v 2), ?_, ?_⟩, ?_⟩
  · have hv2s : v 2 ^ sqrtCard F ≠ 0 := pow_ne_zero _ hv2
    have hscale : (v 0 / v 2) ^ sqrtCard F + (v 1 / v 2) ^ sqrtCard F * (v 0 / v 2) +
        a * (v 1 / v 2) =
        (v 0 ^ sqrtCard F * v 2 + v 1 ^ sqrtCard F * v 0 + a * v 2 ^ sqrtCard F * v 1) /
          (v 2 ^ sqrtCard F * v 2) := by rw [div_pow, div_pow]; field_simp [hv2, hv2s]
    rw [hscale, hcurve, zero_div]
  · refine (Projectivization.mk_eq_mk_iff' F _ v _ hv).mpr ⟨(v 2)⁻¹, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [div_eq_mul_inv, mul_comm (v _) (v 2)⁻¹, inv_mul_cancel₀ hv2]
  · rintro ⟨⟨x, y⟩, hxy, hmk⟩
    have hmk_mem : Projectivization.mk F (![x, y, 1] : Fin 3 → F) (by simp) ∈
        curveRatPoints (ca0Matrix ha) ∩ Projectivization.affineOpen 2 := by
      rw [Set.mem_inter_iff, mem_curveRatPoints_mk_iff, eval_curvePoly_ca0Matrix,
        Projectivization.mk_mem_affineOpen_iff]
      exact ⟨by simpa using hxy, by simp⟩
    rw [hmk] at hmk_mem
    rwa [Set.mem_inter_iff, mem_curveRatPoints_mk_iff, eval_curvePoly_ca0Matrix,
      Projectivization.mk_mem_affineOpen_iff] at hmk_mem

private lemma fiber_ncard_ca0 (hq : IsSquare (Fintype.card F)) {a : F} (ha : a ≠ 0) (y : F) :
    (y ^ (sqrtCard F + 1) ≠ 1 →
      {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0}.ncard = 1) ∧
    (y ^ (sqrtCard F + 1) = 1 →
      (y ^ (sqrtCard F - 2) * a ^ (sqrtCard F - 1) = 1 →
        {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0}.ncard = sqrtCard F) ∧
      (y ^ (sqrtCard F - 2) * a ^ (sqrtCard F - 1) ≠ 1 →
        {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0}.ncard = 0)) := by
  have h2 := two_le_sqrtCard hq
  refine ⟨fun hynot ↦ ?_, fun hy1 ↦ ?_⟩
  · by_cases hy0 : y = 0
    · subst hy0
      have hset : {x : F | x ^ sqrtCard F + (0 : F) ^ sqrtCard F * x + a * 0 = 0} = {0} := by
        ext x; simp [zero_pow (sqrtCard_ne_zero hq), pow_eq_zero_iff (sqrtCard_ne_zero hq)]
      rw [hset, Set.ncard_singleton]
    · have hα : y ^ sqrtCard F ≠ 0 := pow_ne_zero _ hy0
      have hNm : Algebra.norm (halfSubfield hq) (y ^ sqrtCard F) ≠ 1 := by
        rw [Ne, norm_halfSubfield_eq_one_iff hq, pow_right_comm]
        exact fun hpow ↦ hynot (by
          simpa [halfFrobenius_apply, pow_sqrtCard_pow_sqrtCard hq]
            using congrArg (halfFrobenius hq) hpow)
      exact ncard_root_pow_sqrtCard_add_mul_eq_one hq hα hNm (a * y)
  · have hy0 : y ≠ 0 := ne_zero_of_pow_sqrtCard_add_one_eq_one hy1
    have hα : y ^ sqrtCard F ≠ 0 := pow_ne_zero _ hy0
    have hNm : Algebra.norm (halfSubfield hq) (y ^ sqrtCard F) = 1 :=
      (norm_halfSubfield_eq_one_iff hq).mpr (pow_sqrtCard_pow_sqrtCard_add_one_eq_one hy1)
    have hcond_iff : (a * y = 0 ∨ (a * y ≠ 0 ∧ y ^ sqrtCard F = a * y / (a * y) ^ sqrtCard F)) ↔
        y ^ (sqrtCard F - 2) * a ^ (sqrtCard F - 1) = 1 := by
      rw [eq_div_pow_sqrtCard_iff_pow_sqrtCard_eq hq hα hNm, pow_sqrtCard_pow_sqrtCard hq]
      simp only [mul_ne_zero ha hy0, false_or]
      have hexp : sqrtCard F - 1 = sqrtCard F - 2 + 1 := by omega
      have hy_pow : y ^ (sqrtCard F - 1) = y ^ (sqrtCard F - 2) * y := by rw [hexp, pow_succ]
      refine ⟨fun heq ↦ mul_right_cancel₀ hy0 ?_, fun hmul ↦ ?_⟩
      · rw [one_mul, mul_right_comm, ← pow_succ, ← hexp, ← mul_pow, mul_comm y a, ← heq]
      · symm; calc (a * y) ^ (sqrtCard F - 1)
          _ = a ^ (sqrtCard F - 1) * (y ^ (sqrtCard F - 2) * y) := by rw [mul_pow, hy_pow]
          _ = (y ^ (sqrtCard F - 2) * a ^ (sqrtCard F - 1)) * y := by ring
          _ = y := by rw [hmul, one_mul]
    refine ⟨fun hsol ↦ ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard hq hα hNm
        (hcond_iff.mpr hsol), fun hnosol ↦ ?_⟩
    have hempty : {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hnosol (hcond_iff.mp ((exists_root_pow_sqrtCard_add_mul_iff hq hα hNm).mp ⟨x, hx⟩))
    rw [hempty, Set.ncard_empty]

/-- Exact fiber decomposition `N_q(C_{a,0}) = (q - √q + 1) + i * √q`, where `i` is the number of
`y ∈ μ_{√q + 1}` satisfying `y^{√q - 2} a^{√q - 1} = 1`. -/
theorem ratPointCount_ca0Matrix_eq (hq : IsSquare (Fintype.card F)) {a : F} (ha : a ≠ 0) :
    ratPointCount (ca0Matrix ha) =
      (Fintype.card F - sqrtCard F + 1) +
        {y : F | y ^ (sqrtCard F + 1) = 1 ∧
          y ^ (sqrtCard F - 2) * a ^ (sqrtCard F - 1) = 1}.ncard * sqrtCard F := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  let Z := (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F
  have hdisj : Disjoint (curveRatPoints (ca0Matrix ha) \ Z)
      (curveRatPoints (ca0Matrix ha) ∩ Z) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  have hpart : ratPointCount (ca0Matrix ha) =
      (curveRatPoints (ca0Matrix ha) \ Z).ncard + (curveRatPoints (ca0Matrix ha) ∩ Z).ncard := by
    rw [ratPointCount_def, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_inter]
  rw [hpart, ncard_curveRatPoints_ca0Matrix_inter_zeroSet_X2 hq ha,
    curveRatPoints_ca0Matrix_diff_zeroSet_X2 ha,
    Set.ncard_image_of_injective _ mk_affineVec_injective]
  have haff_sum : {p : F × F | p.1 ^ sqrtCard F + p.2 ^ sqrtCard F * p.1 + a * p.2 = 0}.ncard =
      ∑ y : F, {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0}.ncard := by
    let S_fin := Finset.univ.filter
      (fun p : F × F ↦ p.1 ^ sqrtCard F + p.2 ^ sqrtCard F * p.1 + a * p.2 = 0)
    have hS : {p : F × F | p.1 ^ sqrtCard F + p.2 ^ sqrtCard F * p.1 + a * p.2 = 0}.ncard =
        S_fin.card := by rw [← Set.ncard_coe_finset]; congr 1; ext ⟨x, y⟩; simp [S_fin]
    rw [hS, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]; congr 1; ext x; simp
  let P_norm : F → Prop := fun y ↦ y ^ (sqrtCard F + 1) = 1
  rw [haff_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ P_norm]
  have hsum_not : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ P_norm y),
      {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0}.ncard) =
      Fintype.card F - (sqrtCard F + 1) := by
    have hconst : ∀ y ∈ Finset.univ.filter (fun y ↦ ¬ P_norm y),
        {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0}.ncard = 1 :=
      fun y hy ↦ (fiber_ncard_ca0 hq ha y).1 (Finset.mem_filter.mp hy).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
    have htot := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) P_norm (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at htot
    have hnorm_card : (Finset.univ.filter P_norm).card = sqrtCard F + 1 := by
      rw [← Set.ncard_coe_finset]
      convert ncard_pow_sqrtCard_add_one_eq_one hq using 2; ext y; simp [P_norm]
    rw [hnorm_card] at htot; omega
  have hsum_norm : (∑ y ∈ Finset.univ.filter P_norm,
      {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0}.ncard) =
      {y : F | y ^ (sqrtCard F + 1) = 1 ∧
        y ^ (sqrtCard F - 2) * a ^ (sqrtCard F - 1) = 1}.ncard * sqrtCard F := by
    let Q_cond : F → Prop := fun y ↦ y ^ (sqrtCard F - 2) * a ^ (sqrtCard F - 1) = 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter P_norm) Q_cond]
    have hyes : ∀ y ∈ (Finset.univ.filter P_norm).filter Q_cond,
        {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0}.ncard = sqrtCard F :=
      fun y hy ↦ ((fiber_ncard_ca0 hq ha y).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).1 (Finset.mem_filter.mp hy).2
    have hno : ∀ y ∈ (Finset.univ.filter P_norm).filter (fun y ↦ ¬ Q_cond y),
        {x : F | x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0}.ncard = 0 :=
      fun y hy ↦ ((fiber_ncard_ca0 hq ha y).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).2 (Finset.mem_filter.mp hy).2
    rw [Finset.sum_congr rfl hyes, Finset.sum_congr rfl hno, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
    congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [P_norm, Q_cond]
  rw [hsum_norm, hsum_not]; have := sqrtCard_add_one_le_card hq; omega

/-- Every curve `C_{a,0}` (`a ≠ 0`) has at least `q - √q + 1` rational points over `𝔽_q`. -/
theorem ratPointCount_ca0Matrix_ge (hq : IsSquare (Fintype.card F)) {a : F} (ha : a ≠ 0) :
    Fintype.card F - sqrtCard F + 1 ≤ ratPointCount (ca0Matrix ha) := by
  rw [ratPointCount_ca0Matrix_eq hq ha]; exact Nat.le_add_right _ _

private lemma ncard_unitNorm_cond_eq_mod_count (hq : IsSquare (Fintype.card F)) {ω : Fˣ}
    (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) {a : F} {j : ℕ} (ha_eq : a = ((ω ^ j : Fˣ) : F)) :
    {y : F | y ^ (sqrtCard F + 1) = 1 ∧
      y ^ (sqrtCard F - 2) * a ^ (sqrtCard F - 1) = 1}.ncard =
      ((Finset.range (sqrtCard F + 1)).filter
        (fun k ↦ (3 * k) % (sqrtCard F + 1) = j % (sqrtCard F + 1))).card := by
  classical
  have h2 := two_le_sqrtCard hq
  have hord : orderOf ω = Fintype.card F - 1 := orderOf_generator_units hω
  set r := sqrtCard F; set m := r + 1
  have hr1_pos : 0 < r - 1 := by omega
  let g : ℕ → F := fun k ↦ ((ω ^ ((r - 1) * k) : Fˣ) : F)
  have hg_val (k : ℕ) : g k = (ω : F) ^ ((r - 1) * k) := Units.val_pow_eq_pow_val ω _
  have hg_mem (k : ℕ) : g k ^ m = 1 := by
    rw [hg_val, ← pow_mul, show (r - 1) * k * m = ((r - 1) * m) * k by ring,
      ← card_sub_one_eq hq, coe_omega_pow_eq_one_iff hω]
    exact dvd_mul_right _ _
  have hg_inj : Set.InjOn g (Finset.range m) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hlt₁ : (r - 1) * k₁ < orderOf ω := by
      rw [hord, card_sub_one_eq hq]; exact Nat.mul_lt_mul_of_pos_left hk₁ hr1_pos
    have hlt₂ : (r - 1) * k₂ < orderOf ω := by
      rw [hord, card_sub_one_eq hq]; exact Nat.mul_lt_mul_of_pos_left hk₂ hr1_pos
    exact Nat.eq_of_mul_eq_mul_left hr1_pos (pow_injOn_Iio_orderOf hlt₁ hlt₂ (Units.ext heq))
  have hg_img : ((Finset.range m).image g : Set F) = {y : F | y ^ m = 1} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rw [Finset.coe_image]; rintro _ ⟨k, _, rfl⟩; exact hg_mem k
    · rw [ncard_pow_sqrtCard_add_one_eq_one hq, Set.ncard_coe_finset,
        Finset.card_image_of_injOn hg_inj, Finset.card_range]
  have hcong (k : ℕ) : (g k) ^ (r - 2) * a ^ (r - 1) = 1 ↔ (3 * k) % m = j % m := by
    rw [hg_val, ha_eq, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, ← pow_add,
      show (r - 1) * k * (r - 2) + j * (r - 1) = (r - 1) * ((r - 2) * k + j) by ring,
      coe_omega_pow_eq_one_iff hω, card_sub_one_eq hq, mul_dvd_mul_iff_left hr1_pos.ne',
      Nat.dvd_iff_mod_eq_zero]
    have hsum_id : (r - 2) * k + j + 3 * k = m * k + j := by
      have hm_eq : r - 2 + 3 = m := by omega
      calc (r - 2) * k + j + 3 * k = (r - 2 + 3) * k + j := by ring
        _ = m * k + j := by rw [hm_eq]
    change Nat.ModEq m ((r - 2) * k + j) 0 ↔ Nat.ModEq m (3 * k) j
    have hm_j : Nat.ModEq m (m * k + j) j := by simp [Nat.ModEq, Nat.mul_add_mod_self_left]
    refine ⟨fun h0 ↦ ?_, fun h3j ↦ ?_⟩
    · have hadd : Nat.ModEq m ((r - 2) * k + j + 3 * k) (0 + 3 * k) := h0.add_right (3 * k)
      rw [hsum_id, zero_add] at hadd; exact hadd.symm.trans hm_j
    · have hmk : Nat.ModEq m ((r - 2) * k + j + 3 * k) (0 + 3 * k) := by
        rw [hsum_id, zero_add]; exact hm_j.trans h3j.symm
      exact hmk.add_right_cancel' (3 * k)
  let T : Finset ℕ := (Finset.range m).filter (fun k ↦ (3 * k) % m = j % m)
  have hsub_img : ((T.image g : Finset F) : Set F) =
      {y : F | y ^ m = 1 ∧ y ^ (r - 2) * a ^ (r - 1) = 1} := by
    rw [Finset.coe_image]; ext y
    simp only [T, Finset.coe_filter, Finset.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨k, ⟨_, hk_mod⟩, rfl⟩; exact ⟨hg_mem k, (hcong k).mpr hk_mod⟩, ?_⟩
    rintro ⟨hy_m, hy_cond⟩
    have hy_in : y ∈ ((Finset.range m).image g : Set F) := by rwa [hg_img]
    rw [Finset.coe_image] at hy_in; rcases hy_in with ⟨k, hk_range, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hk_range
    exact ⟨k, ⟨hk_range, (hcong k).mp hy_cond⟩, rfl⟩
  rw [← hsub_img, Set.ncard_coe_finset,
    Finset.card_image_of_injOn (hg_inj.mono fun _ hx ↦ (Finset.mem_filter.mp hx).1)]

/-- When `gcd(√q + 1, 3) = 1`, the curve `C_{a,0}` has `q + 1` rational points. -/
theorem ratPointCount_ca0Matrix_of_gcd_eq_one (hq : IsSquare (Fintype.card F))
    (hgcd : Nat.gcd (sqrtCard F + 1) 3 = 1) {a : F} (ha : a ≠ 0) :
    ratPointCount (ca0Matrix ha) = Fintype.card F + 1 := by
  obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
  obtain ⟨j, _, ha_eq⟩ := exists_nat_lt_card_sub_one_pow_eq hω ha
  rw [ratPointCount_ca0Matrix_eq hq ha, ncard_unitNorm_cond_eq_mod_count hq hω ha_eq]
  set m := sqrtCard F + 1
  have hm_pos : 0 < m := by omega
  have hcop : Nat.Coprime 3 m := by rw [Nat.Coprime, Nat.gcd_comm]; exact hgcd
  let f : Fin m → Fin m := fun k ↦ ⟨(3 * k.1) % m, Nat.mod_lt _ hm_pos⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
    have hmod : Nat.ModEq m (3 * k₁.1) (3 * k₂.1) := congrArg Fin.val heq
    have hk_mod : Nat.ModEq m k₁.1 k₂.1 := hmod.cancel_left_of_coprime hcop.symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hk_mod; exact Fin.ext hk_mod
  obtain ⟨k₀, hk₀⟩ := (Finite.injective_iff_bijective.mp hf_inj).2 ⟨j % m, Nat.mod_lt _ hm_pos⟩
  have hfilter : (Finset.range m).filter (fun k ↦ (3 * k) % m = j % m) = {k₀.1} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨hk_lt, hk_eq⟩ ↦ congrArg Fin.val
        (hf_inj (Fin.ext (hk_eq.trans (congrArg Fin.val hk₀).symm) : f ⟨k, hk_lt⟩ = f k₀)),
      fun hk ↦ hk ▸ ⟨k₀.2, congrArg Fin.val hk₀⟩⟩
  rw [hfilter, Finset.card_singleton, one_mul]; have := sqrtCard_add_one_le_card hq; omega

private lemma three_dvd_exp_iff_pow_eq_one (hq : IsSquare (Fintype.card F))
    (hgcd : Nat.gcd (sqrtCard F + 1) 3 = 3) {ω : Fˣ}
    (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) (j : ℕ) :
    3 ∣ j ↔ ((ω ^ j : Fˣ) : F) ^ ((Fintype.card F - 1) / 3) = 1 := by
  have h2 := two_le_sqrtCard hq
  have hdvd_m : 3 ∣ sqrtCard F + 1 := hgcd ▸ Nat.gcd_dvd_left _ _
  set d := (sqrtCard F + 1) / 3
  have hd_mul : 3 * d = sqrtCard F + 1 := Nat.mul_div_cancel' hdvd_m
  have hd_pos : 0 < d := by omega
  have hcard_eq : Fintype.card F - 1 = 3 * ((sqrtCard F - 1) * d) := by
    rw [card_sub_one_eq hq, ← hd_mul]; ring
  have hdiv3 : (Fintype.card F - 1) / 3 = (sqrtCard F - 1) * d := by
    rw [hcard_eq, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have hpos : (sqrtCard F - 1) * d ≠ 0 := (Nat.mul_pos (by omega) hd_pos).ne'
  rw [Units.val_pow_eq_pow_val, ← pow_mul, coe_omega_pow_eq_one_iff hω, hdiv3, hcard_eq,
    show j * ((sqrtCard F - 1) * d) = ((sqrtCard F - 1) * d) * j by ring,
    show 3 * ((sqrtCard F - 1) * d) = ((sqrtCard F - 1) * d) * 3 by ring,
    mul_dvd_mul_iff_left hpos]

/-- When `gcd(√q + 1, 3) = 3` and `a^{(q - 1) / 3} = 1`, `N_q(C_{a,0}) = q + 2√q + 1`. -/
theorem ratPointCount_ca0Matrix_of_gcd_eq_three_of_pow_eq_one (hq : IsSquare (Fintype.card F))
    (hgcd : Nat.gcd (sqrtCard F + 1) 3 = 3) {a : F} (ha : a ≠ 0)
    (hpow : a ^ ((Fintype.card F - 1) / 3) = 1) :
    ratPointCount (ca0Matrix ha) = Fintype.card F + 2 * sqrtCard F + 1 := by
  obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
  obtain ⟨j, _, ha_eq⟩ := exists_nat_lt_card_sub_one_pow_eq hω ha
  rw [ratPointCount_ca0Matrix_eq hq ha, ncard_unitNorm_cond_eq_mod_count hq hω ha_eq]
  have h2 := two_le_sqrtCard hq
  set d := (sqrtCard F + 1) / 3
  have hd_mul : 3 * d = sqrtCard F + 1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left _ _)
  have hj_dvd : 3 ∣ j := (three_dvd_exp_iff_pow_eq_one hq hgcd hω j).mpr (ha_eq ▸ hpow)
  set k₀ := (j % (3 * d)) / 3
  have hjm_eq : j % (3 * d) = 3 * k₀ := (Nat.mul_div_cancel' <| by
    rcases hj_dvd with ⟨t, rfl⟩; rw [Nat.mul_mod_mul_left]; exact dvd_mul_right 3 _).symm
  have hk₀_lt : k₀ < d := by have := Nat.mod_lt j (by omega : 0 < 3 * d); omega
  have hfilter : (Finset.range (sqrtCard F + 1)).filter
      (fun k ↦ (3 * k) % (sqrtCard F + 1) = j % (sqrtCard F + 1)) =
      {k₀, k₀ + d, k₀ + 2 * d} := by
    rw [← hd_mul]; ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    rw [Nat.mul_mod_mul_left, hjm_eq]
    refine ⟨fun ⟨hk_lt, hk_mod⟩ ↦ ?_, ?_⟩
    · have hk_rem : k % d = k₀ := by omega
      have hq_lt : k / d < 3 := Nat.div_lt_of_lt_mul (by omega : k < d * 3)
      have hdiv_eq := Nat.div_add_mod k d; rw [hk_rem] at hdiv_eq
      interval_cases k / d <;> omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by rw [Nat.mod_eq_of_lt hk₀_lt]⟩
      · exact ⟨by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk₀_lt]⟩
      · exact ⟨by omega, by rw [show k₀ + 2 * d = k₀ + d * 2 by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk₀_lt]⟩
  have hcard3 : ({k₀, k₀ + d, k₀ + 2 * d} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  rw [hfilter, hcard3]; have := sqrtCard_add_one_le_card hq; omega

/-- When `gcd(√q + 1, 3) = 3` and `a^{(q - 1) / 3} ≠ 1`, `N_q(C_{a,0}) = q - √q + 1`. -/
theorem ratPointCount_ca0Matrix_of_gcd_eq_three_of_pow_ne_one (hq : IsSquare (Fintype.card F))
    (hgcd : Nat.gcd (sqrtCard F + 1) 3 = 3) {a : F} (ha : a ≠ 0)
    (hpow : a ^ ((Fintype.card F - 1) / 3) ≠ 1) :
    ratPointCount (ca0Matrix ha) = Fintype.card F - sqrtCard F + 1 := by
  obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
  obtain ⟨j, _, ha_eq⟩ := exists_nat_lt_card_sub_one_pow_eq hω ha
  rw [ratPointCount_ca0Matrix_eq hq ha, ncard_unitNorm_cond_eq_mod_count hq hω ha_eq]
  set d := (sqrtCard F + 1) / 3
  have hd_mul : 3 * d = sqrtCard F + 1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left _ _)
  have hj_ndvd : ¬ (3 ∣ j) := fun hdvd ↦ hpow (ha_eq ▸
    (three_dvd_exp_iff_pow_eq_one hq hgcd hω j).mp hdvd)
  have hfilter : (Finset.range (sqrtCard F + 1)).filter
      (fun k ↦ (3 * k) % (sqrtCard F + 1) = j % (sqrtCard F + 1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro k _ hmod
    rw [← hd_mul, Nat.mul_mod_mul_left] at hmod
    have hrem : (j % (3 * d)) % 3 = 0 := by rw [← hmod, Nat.mul_mod_right]
    rw [Nat.mod_mod_of_dvd j ⟨d, rfl⟩] at hrem
    exact hj_ndvd (Nat.dvd_of_mod_eq_zero hrem)
  rw [hfilter, Finset.card_empty, zero_mul, add_zero]

/-- Combined formula for `N_q(C_{a,0})` when `gcd(√q + 1, 3) = 3`. -/
theorem ratPointCount_ca0Matrix_of_gcd_eq_three [DecidableEq F] (hq : IsSquare (Fintype.card F))
    (hgcd : Nat.gcd (sqrtCard F + 1) 3 = 3) {a : F} (ha : a ≠ 0) :
    ratPointCount (ca0Matrix ha) =
      if a ^ ((Fintype.card F - 1) / 3) = 1 then Fintype.card F + 2 * sqrtCard F + 1
      else Fintype.card F - sqrtCard F + 1 := by
  split_ifs with hpow
  · exact ratPointCount_ca0Matrix_of_gcd_eq_three_of_pow_eq_one hq hgcd ha hpow
  · exact ratPointCount_ca0Matrix_of_gcd_eq_three_of_pow_ne_one hq hgcd ha hpow

end Ca0RatPoints

/-! ### 3. Rational Inflexion Count on `C_{a,0}` -/

section Ca0RatInflexions
variable {F : Type*} [Field F] [Fintype F]

/-- Explicit matrix `U = A⁻¹ A^* = !![0, 0, a^{√q}; a⁻¹, 0, 0; 0, 1, 0]` for `ca0Matrix ha`. -/
theorem val_tangentMatrix_ca0Matrix (hq : IsSquare (Fintype.card F)) {a : F} (ha : a ≠ 0) :
    (tangentMatrix hq (ca0Matrix ha)).1 = !![0, 0, a ^ sqrtCard F; a⁻¹, 0, 0; 0, 1, 0] := by
  rw [val_tangentMatrix, ca0Matrix_def, val_inv_cabMatrix, val_cabMatrix, cabRawMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.sigmaConjTranspose_apply, halfFrobenius_apply,
      Fin.sum_univ_three, zero_pow (sqrtCard_ne_zero hq)]

/-- Explicit characteristic determinant `det(λ I - U) = λ^3 - a^{√q - 1}` for `U = A⁻¹ A^*`
of `ca0Matrix ha`. -/
theorem det_smul_one_sub_tangentMatrix_ca0Matrix (hq : IsSquare (Fintype.card F)) {a : F}
    (ha : a ≠ 0) (lam : F) :
    (lam • (1 : Matrix (Fin 3) (Fin 3) F) - (tangentMatrix hq (ca0Matrix ha)).1).det =
      lam ^ 3 - a ^ (sqrtCard F - 1) := by
  rw [val_tangentMatrix_ca0Matrix hq ha, Matrix.det_fin_three]
  simp [pow_sqrtCard_eq_pow_sub_one_mul hq a, ha]; ring

/-- Neither `[1 : 0 : 0]` nor `[0 : 1 : 0]` on `X_2 = 0` is a rational inflexion of `C_{a,0}`. -/
theorem not_isRatInflexion_mk_coord0_and_coord1_ca0Matrix (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) :
    ¬ IsRatInflexion (ca0Matrix ha)
        (Projectivization.mk F (![1, 0, 0] : Fin 3 → F) (by simp)) ∧
      ¬ IsRatInflexion (ca0Matrix ha)
        (Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp)) := by
  refine ⟨by simpa [ca0Matrix_def] using not_isRatInflexion_mk_coord0_cabMatrix hq ha 0, ?_⟩
  have hP1 : Projectivization.mk F (![0, 1, 0] : Fin 3 → F) (by simp) ∈
      curveRatPoints (ca0Matrix ha) := by
    simpa [ca0Matrix_def] using mk_coord1_mem_curveRatPoints_cabMatrix hq ha 0
  rw [isRatInflexion_iff_exists_smul_tangentMatrix hq (ca0Matrix ha) _ hP1,
    val_tangentMatrix_ca0Matrix hq ha]
  rintro ⟨μ, hμ⟩; have h2 := congrFun hμ 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2

/-- An affine point `[x₀ : y₀ : 1]` is an `𝔽_q`-rational inflexion of `C_{a,0}` if and only if
`x₀ = a^{√q} / λ` and `y₀ = λ` for some `λ ≠ 0` satisfying `λ^3 = a^{√q - 1}` and
`λ^{2(√q + 1)} + λ^{√q + 1} + 1 = 0`. -/
theorem mk_affine_mem_ratInflexionPoints_ca0Matrix_iff (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) (x₀ y₀ : F) :
    Projectivization.mk F (![x₀, y₀, 1] : Fin 3 → F) (by simp) ∈
      ratInflexionPoints (ca0Matrix ha) ↔
      ∃ lam : F, lam ≠ 0 ∧ x₀ = a ^ sqrtCard F / lam ∧ y₀ = lam ∧
        lam ^ 3 = a ^ (sqrtCard F - 1) ∧
        lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1 = 0 := by
  rw [mem_ratInflexionPoints_iff]
  have hcurve_iff (x y : F) : Projectivization.mk F (![x, y, 1] : Fin 3 → F) (by simp) ∈
      curveRatPoints (ca0Matrix ha) ↔ x ^ sqrtCard F + y ^ sqrtCard F * x + a * y = 0 := by
    rw [mem_curveRatPoints_mk_iff, eval_curvePoly_ca0Matrix]; simp
  have halg {lam : F} (hlam : lam ≠ 0) (hcube : lam ^ 3 = a ^ (sqrtCard F - 1)) :
      (a ^ sqrtCard F / lam) ^ sqrtCard F + lam ^ sqrtCard F * (a ^ sqrtCard F / lam) + a * lam =
        (a / lam ^ sqrtCard F) * (lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1) := by
    have har : a ^ sqrtCard F = a * lam ^ 3 := by
      rw [pow_sqrtCard_eq_pow_sub_one_mul hq a, hcube, mul_comm]
    have hx_eq : a ^ sqrtCard F / lam = a * lam ^ 2 := by
      rw [har, show a * lam ^ 3 = a * lam ^ 2 * lam by ring, mul_div_cancel_right₀ _ hlam]
    rw [div_pow, pow_sqrtCard_pow_sqrtCard hq, hx_eq]
    have hlams : lam ^ sqrtCard F ≠ 0 := pow_ne_zero _ hlam
    rw [show 2 * (sqrtCard F + 1) = sqrtCard F + sqrtCard F + 2 by omega]
    simp only [pow_add]; field_simp [hlams]; ring
  refine ⟨fun hinf ↦ ?_, ?_⟩
  · have hP : Projectivization.mk F (![x₀, y₀, 1] : Fin 3 → F) (by simp) ∈
        curveRatPoints (ca0Matrix ha) := by
      rw [curveRatPoints_def]; exact ((isInflexion_iff F).mp (isRatInflexion_iff.mp hinf)).1
    obtain ⟨μ, hμ⟩ :=
      (isRatInflexion_iff_exists_smul_tangentMatrix hq (ca0Matrix ha) _ hP).mp hinf
    rw [val_tangentMatrix_ca0Matrix hq ha] at hμ
    let lam : F := (μ : F); have hlam : lam ≠ 0 := μ.ne_zero
    have h0 : a ^ sqrtCard F = lam * x₀ := by
      simpa [lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hμ 0
    have h1 : a⁻¹ * x₀ = lam * y₀ := by
      simpa [lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hμ 1
    have h2 : y₀ = lam := by
      simpa [lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hμ 2
    have hx₀ : x₀ = a ^ sqrtCard F / lam := (eq_div_iff hlam).mpr (by linear_combination -h0)
    have hcube : lam ^ 3 = a ^ (sqrtCard F - 1) := by
      have h1' : x₀ = a * (lam * y₀) := by rw [← h1, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      rw [hx₀, h2] at h1'; have h2' := (div_eq_iff hlam).mp h1'
      refine mul_left_cancel₀ ha ?_
      calc a * lam ^ 3 = a * (lam * lam) * lam := by ring
        _ = a ^ sqrtCard F := h2'.symm
        _ = a * a ^ (sqrtCard F - 1) := by rw [pow_sqrtCard_eq_pow_sub_one_mul hq a, mul_comm]
    have hcurve0 := (hcurve_iff x₀ y₀).mp hP; rw [hx₀, h2, halg hlam hcube] at hcurve0
    exact ⟨lam, hlam, hx₀, h2, hcube,
      (mul_eq_zero.mp hcurve0).resolve_left (div_ne_zero ha (pow_ne_zero _ hlam))⟩
  · rintro ⟨lam, hlam, hx₀, hy₀, hcube, hnorm_eq⟩; rw [hx₀, hy₀]
    have hP : Projectivization.mk F (![a ^ sqrtCard F / lam, lam, 1] : Fin 3 → F) (by simp) ∈
        curveRatPoints (ca0Matrix ha) := by rw [hcurve_iff, halg hlam hcube, hnorm_eq, mul_zero]
    rw [isRatInflexion_iff_exists_smul_tangentMatrix hq (ca0Matrix ha) _ hP,
      val_tangentMatrix_ca0Matrix hq ha]
    refine ⟨Units.mk0 lam hlam, funext fun i ↦ ?_⟩
    have hx_simp : a⁻¹ * (a ^ sqrtCard F / lam) = lam * lam := by
      rw [pow_sqrtCard_eq_pow_sub_one_mul hq a, ← hcube]; field_simp [ha, hlam]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      mul_div_cancel₀ _ hlam, hx_simp]

/-- The number `I_q(C_{a,0})` of rational inflexions equals the number of `λ ∈ F` satisfying
`λ^3 = a^{√q - 1}` and `λ^{2(√q + 1)} + λ^{√q + 1} + 1 = 0`. -/
theorem ratInflexionCount_ca0Matrix_eq_ncard (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) :
    ratInflexionCount (ca0Matrix ha) =
      {lam : F | lam ^ 3 = a ^ (sqrtCard F - 1) ∧
        lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1 = 0}.ncard := by
  let S := {lam : F | lam ^ 3 = a ^ (sqrtCard F - 1) ∧
    lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1 = 0}
  let φ : F → ℙ F (Fin 3 → F) := fun lam ↦
    Projectivization.mk F (![a ^ sqrtCard F / lam, lam, 1] : Fin 3 → F) (by simp)
  have hφ_inj : Function.Injective φ := fun _ _ heq ↦ (Prod.mk.inj (mk_affineVec_injective heq)).2
  have himg : φ '' S = ratInflexionPoints (ca0Matrix ha) := by
    ext P; refine ⟨?_, fun hP ↦ ?_⟩
    · rintro ⟨lam, ⟨hcube, hquad⟩, rfl⟩
      have hlam : lam ≠ 0 := fun h0 ↦
        pow_ne_zero _ ha (by rw [h0, zero_pow (by decide : 3 ≠ 0)] at hcube; exact hcube.symm)
      exact (mk_affine_mem_ratInflexionPoints_ca0Matrix_iff hq ha _ _).mpr
        ⟨lam, hlam, rfl, rfl, hcube, hquad⟩
    · have hP_curve := ratInflexionPoints_subset_curveRatPoints (ca0Matrix ha) hP
      have hnot_inf := not_isRatInflexion_mk_coord0_and_coord1_ca0Matrix hq ha
      have hnot_Z : P ∉ (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F :=
        fun hZ ↦ by
          have hmemZ : P ∈ curveRatPoints (ca0Matrix ha) ∩
              (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F := ⟨hP_curve, hZ⟩
          rw [curveRatPoints_ca0Matrix_inter_zeroSet_X2 hq ha] at hmemZ
          rcases hmemZ with rfl | rfl <;>
            [exact hnot_inf.1 (mem_ratInflexionPoints_iff.mp hP);
             exact hnot_inf.2 (mem_ratInflexionPoints_iff.mp hP)]
      have hmem_aff : P ∈ curveRatPoints (ca0Matrix ha) \
          (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).projectiveZeroSet F := ⟨hP_curve, hnot_Z⟩
      rw [curveRatPoints_ca0Matrix_diff_zeroSet_X2 ha] at hmem_aff
      rcases hmem_aff with ⟨⟨x₀, y₀⟩, _, rfl⟩
      obtain ⟨lam, _, hx₀, hy₀, hcube, hquad⟩ :=
        (mk_affine_mem_ratInflexionPoints_ca0Matrix_iff hq ha x₀ y₀).mp hP
      exact ⟨lam, ⟨hcube, hquad⟩, by rw [hx₀, hy₀]⟩
  rw [ratInflexionCount_def, ← himg, Set.ncard_image_of_injective _ hφ_inj]

/-- The rational inflexion count `I_q(C_{a,0})` equals `1`, `2`, or `0` according as
`√q ≡ 0, 1, 2 (mod 3)`. -/
theorem ratInflexionCount_ca0Matrix (hq : IsSquare (Fintype.card F)) {a : F} (ha : a ≠ 0) :
    (sqrtCard F % 3 = 0 → ratInflexionCount (ca0Matrix ha) = 1) ∧
    (sqrtCard F % 3 = 1 → ratInflexionCount (ca0Matrix ha) = 2) ∧
    (sqrtCard F % 3 = 2 → ratInflexionCount (ca0Matrix ha) = 0) := by
  rw [ratInflexionCount_ca0Matrix_eq_ncard hq ha]
  refine ⟨fun hmod0 ↦ ?_, fun hmod1 ↦ ?_, fun hmod2 ↦ ?_⟩
  · have hchar : CharP F 3 := ringChar.of_eq ((sqrtCard_mod_three_eq_zero_iff hq).mp hmod0)
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have hcube_inj : Function.Injective (fun x : F ↦ x ^ 3) := fun x y hxy ↦
      sub_eq_zero.mp <| (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp <| by
        calc (x - y) ^ 3 = x ^ 3 - 3 * x ^ 2 * y + 3 * x * y ^ 2 - y ^ 3 := by ring
          _ = x ^ 3 - y ^ 3 := by rw [h3]; ring
          _ = 0 := sub_eq_zero.mpr hxy
    obtain ⟨lam₀, hlam₀⟩ :=
      (Finite.injective_iff_bijective.mp hcube_inj).2 (a ^ (sqrtCard F - 1))
    dsimp only at hlam₀
    have hρ1 : lam₀ ^ (sqrtCard F + 1) = 1 := by
      have hmem : lam₀ ^ (sqrtCard F + 1) ∈ {ζ : F | ζ ^ 3 = 1} := by
        change (lam₀ ^ (sqrtCard F + 1)) ^ 3 = 1
        rw [pow_right_comm, hlam₀, ← pow_mul, ← card_sub_one_eq hq]
        exact FiniteField.pow_card_sub_one_eq_one a ha
      rwa [(thirdRoots_eq_singleton_of_sqrtCard_mod_three hq hmod0).1, Set.mem_singleton_iff]
        at hmem
    have hset : {lam : F | lam ^ 3 = a ^ (sqrtCard F - 1) ∧
        lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1 = 0} = {lam₀} := by
      ext lam; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hc, _⟩ ↦ hcube_inj (hc.trans hlam₀.symm), fun h ↦ ?_⟩
      subst h; exact ⟨hlam₀, by rw [mul_comm 2, pow_mul, hρ1, one_pow]; linear_combination h3⟩
    rw [hset, Set.ncard_singleton]
  · have hmod_ne0 : sqrtCard F % 3 ≠ 0 := by omega
    have h3_ne0 : (3 : F) ≠ 0 := three_ne_zero_of_mod_ne_zero hq hmod_ne0
    obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
    obtain ⟨_, _, hζ₁_ne1, hζ₂_ne1, hζ_ne, hset3, _⟩ :=
      thirdRoots_eq_set_of_sqrtCard_mod_three_ne_zero hq hmod_ne0 hω
    set ζ : F := ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F)
    have hζ₂_eq : ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F) = ζ ^ 2 := by
      simp only [ζ, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2]
    rw [hζ₂_eq] at hζ₂_ne1 hζ_ne hset3
    have hζ_cube : ζ ^ 3 = 1 := by change ζ ∈ {z : F | z ^ 3 = 1}; rw [hset3]; simp
    have hsub_half := (thirdRoots_subset_iff_sqrtCard_mod_three hq hmod_ne0).2.2.mpr hmod1
    have hζ_norm : ζ ^ (sqrtCard F + 1) = ζ ^ 2 := by
      rw [pow_succ, (mem_halfSubfield_iff hq).mp (hsub_half hζ_cube), sq]
    set u₀ : F := a ^ ((sqrtCard F - 1) / 3)
    have hu₀_ne : u₀ ≠ 0 := pow_ne_zero _ ha
    have hu₀_cube : u₀ ^ 3 = a ^ (sqrtCard F - 1) := by
      simp only [u₀, ← pow_mul, Nat.div_mul_cancel (by omega : 3 ∣ sqrtCard F - 1)]
    have hquad_iff_ne_one {z : F} (hz : z ^ 3 = 1) : z ^ 2 + z + 1 = 0 ↔ z ≠ 1 :=
      ⟨fun hq0 hz1 ↦ h3_ne0 (by rw [hz1] at hq0; linear_combination hq0), fun hzne ↦
        (mul_eq_zero.mp (by linear_combination hz : (z - 1) * (z ^ 2 + z + 1) = 0)).resolve_left
          (sub_ne_zero.mpr hzne)⟩
    have hnorm_root (lam : F) (hc : lam ^ 3 = a ^ (sqrtCard F - 1)) :
        (lam ^ (sqrtCard F + 1)) ^ 3 = 1 := by
      rw [pow_right_comm, hc, ← pow_mul, ← card_sub_one_eq hq]
      exact FiniteField.pow_card_sub_one_eq_one a ha
    set ρ : F := u₀ ^ (sqrtCard F + 1)
    have hsol_iff (lam : F) :
        (lam ^ 3 = a ^ (sqrtCard F - 1) ∧
          lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1 = 0) ↔
          (lam = u₀ ∨ lam = ζ * u₀ ∨ lam = ζ ^ 2 * u₀) ∧ lam ^ (sqrtCard F + 1) ≠ 1 := by
      refine ⟨fun ⟨hc, hq0⟩ ↦ ?_, fun ⟨hcases, hne1⟩ ↦ ?_⟩
      · have hmem3 : lam / u₀ ∈ ({1, ζ, ζ ^ 2} : Set F) := hset3 ▸ by
          change (lam / u₀) ^ 3 = 1; rw [div_pow, hc, hu₀_cube, div_self (pow_ne_zero _ ha)]
        have hlam_cases : lam = u₀ ∨ lam = ζ * u₀ ∨ lam = ζ ^ 2 * u₀ := by
          rcases hmem3 with h1 | h1 | h1
          · exact Or.inl ((div_eq_one_iff_eq hu₀_ne).mp h1)
          · exact Or.inr (Or.inl ((div_eq_iff hu₀_ne).mp h1))
          · exact Or.inr (Or.inr ((div_eq_iff hu₀_ne).mp (Set.mem_singleton_iff.mp h1)))
        rw [mul_comm 2, pow_mul] at hq0
        exact ⟨hlam_cases, (hquad_iff_ne_one (hnorm_root lam hc)).mp hq0⟩
      · have hc : lam ^ 3 = a ^ (sqrtCard F - 1) := by
          rcases hcases with rfl | rfl | rfl
          · exact hu₀_cube
          · rw [mul_pow, hζ_cube, one_mul, hu₀_cube]
          · rw [mul_pow, pow_right_comm, hζ_cube, one_pow, one_mul, hu₀_cube]
        rw [mul_comm 2, pow_mul]; exact ⟨hc, (hquad_iff_ne_one (hnorm_root lam hc)).mpr hne1⟩
    have hρ_mem : ρ ∈ ({1, ζ, ζ ^ 2} : Set F) := hset3 ▸ hnorm_root u₀ hu₀_cube
    have hnorm_ζ : (ζ * u₀) ^ (sqrtCard F + 1) = ζ ^ 2 * ρ := by rw [mul_pow, hζ_norm]
    have hnorm_ζ2 : (ζ ^ 2 * u₀) ^ (sqrtCard F + 1) = ζ * ρ := by
      rw [mul_pow, pow_right_comm, hζ_norm]
      rw [show (ζ ^ 2) ^ 2 = ζ ^ 3 * ζ by ring, hζ_cube, one_mul]
    rcases hρ_mem with hρ1 | hρζ | hρζ2
    · have hset : {lam : F | lam ^ 3 = a ^ (sqrtCard F - 1) ∧
          lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1 = 0} =
          {ζ * u₀, ζ ^ 2 * u₀} := by
        ext lam
        simp only [Set.mem_ofPred_eq, hsol_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | rfl | rfl, hne1⟩
          · exact absurd hρ1 hne1
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), by rw [hnorm_ζ, hρ1, mul_one]; exact hζ₂_ne1⟩
          · exact ⟨Or.inr (Or.inr rfl), by rw [hnorm_ζ2, hρ1, mul_one]; exact hζ₁_ne1⟩
      rw [hset]; exact Set.ncard_pair fun h ↦ hζ_ne (mul_right_cancel₀ hu₀_ne h)
    · have hset : {lam : F | lam ^ 3 = a ^ (sqrtCard F - 1) ∧
          lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1 = 0} = {u₀, ζ ^ 2 * u₀} := by
        ext lam
        simp only [Set.mem_ofPred_eq, hsol_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | rfl | rfl, hne1⟩
          · exact Or.inl rfl
          · exact absurd (by rw [hnorm_ζ, hρζ, show ζ ^ 2 * ζ = ζ ^ 3 by ring, hζ_cube]) hne1
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by change ρ ≠ 1; rw [hρζ]; exact hζ₁_ne1⟩
          · exact ⟨Or.inr (Or.inr rfl), by rw [hnorm_ζ2, hρζ, ← sq]; exact hζ₂_ne1⟩
      rw [hset]; exact Set.ncard_pair fun h ↦ hζ₂_ne1
        (mul_right_cancel₀ hu₀_ne (by rw [one_mul]; exact h.symm))
    · replace hρζ2 : ρ = ζ ^ 2 := Set.mem_singleton_iff.mp hρζ2
      have hset : {lam : F | lam ^ 3 = a ^ (sqrtCard F - 1) ∧
          lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1 = 0} = {u₀, ζ * u₀} := by
        ext lam
        simp only [Set.mem_ofPred_eq, hsol_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | rfl | rfl, hne1⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (by rw [hnorm_ζ2, hρζ2, show ζ * ζ ^ 2 = ζ ^ 3 by ring, hζ_cube]) hne1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by change ρ ≠ 1; rw [hρζ2]; exact hζ₂_ne1⟩
          · refine ⟨Or.inr (Or.inl rfl), ?_⟩
            rw [hnorm_ζ, hρζ2, show ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ by ring, hζ_cube, one_mul]
            exact hζ₁_ne1
      rw [hset]; exact Set.ncard_pair fun h ↦ hζ₁_ne1
        (mul_right_cancel₀ hu₀_ne (by rw [one_mul]; exact h.symm))
  · have h3_ne0 : (3 : F) ≠ 0 := three_ne_zero_of_mod_ne_zero hq (by omega)
    have hempty : {lam : F | lam ^ 3 = a ^ (sqrtCard F - 1) ∧
        lam ^ (2 * (sqrtCard F + 1)) + lam ^ (sqrtCard F + 1) + 1 = 0} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro lam ⟨hcube, hq0⟩
      rw [mul_comm 2, pow_mul] at hq0
      set ρ : F := lam ^ (sqrtCard F + 1)
      have hρ_cube : ρ ^ 3 = 1 := by
        rw [show ρ ^ 3 = (lam ^ 3) ^ (sqrtCard F + 1) by simp [ρ, pow_right_comm], hcube,
          ← pow_mul, ← card_sub_one_eq hq]
        exact FiniteField.pow_card_sub_one_eq_one a ha
      have hρ_r : ρ ^ sqrtCard F = ρ :=
        (mem_halfSubfield_iff hq).mp (pow_sqrtCard_add_one_mem_halfSubfield hq lam)
      have hr_decomp : sqrtCard F = 3 * (sqrtCard F / 3) + 2 := by omega
      have hρ_sq : ρ ^ 2 = ρ := by
        calc ρ ^ 2 = (ρ ^ 3) ^ (sqrtCard F / 3) * ρ ^ 2 := by rw [hρ_cube, one_pow, one_mul]
          _ = ρ ^ (3 * (sqrtCard F / 3) + 2) := by rw [← pow_mul, ← pow_add]
          _ = ρ := by rw [← hr_decomp, hρ_r]
      have hρ0 : ρ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hρ_cube, h0, zero_pow (by decide)])
      have hρ1 : ρ = 1 := mul_left_cancel₀ hρ0 (by rw [← sq, hρ_sq, mul_one])
      rw [hρ1, one_pow] at hq0; exact h3_ne0 (by linear_combination hq0)
    rw [hempty, Set.ncard_empty]

end Ca0RatInflexions

/-! ### 4. Curve Types `(N_q(C_{a,0}), I_q(C_{a,0}))` -/

section Ca0CurveType
variable {F : Type*} [Field F] [Fintype F]

/-- When `3 ∣ Fintype.card F - 1` (in particular when `√q % 3 ≠ 0`), `a^{(q - 1) / 3} = 1` holds
for `a ≠ 0` if and only if `a = ω^{3j}` for some `j < (q - 1) / 3`, where `ω` generates `Fˣ`. -/
theorem pow_card_sub_one_div_three_eq_one_iff_exists_pow_three_mul
    (hq : IsSquare (Fintype.card F)) (hdvd : 3 ∣ Fintype.card F - 1)
    {ω : Fˣ} (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) {a : F} (ha : a ≠ 0) :
    a ^ ((Fintype.card F - 1) / 3) = 1 ↔
      ∃ j < (Fintype.card F - 1) / 3, a = ((ω ^ (3 * j) : Fˣ) : F) := by
  set k := (Fintype.card F - 1) / 3
  have hk_mul : 3 * k = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := by have := four_le_card hq; omega
  refine ⟨fun hpow ↦ ?_, ?_⟩
  · obtain ⟨m, hm_lt, ha_eq⟩ := exists_nat_lt_card_sub_one_pow_eq hω ha
    have hm_dvd : 3 ∣ m := by
      rw [ha_eq, Units.val_pow_eq_pow_val, ← pow_mul, coe_omega_pow_eq_one_iff hω,
        ← hk_mul, show m * k = k * m by ring, show 3 * k = k * 3 by ring,
        mul_dvd_mul_iff_left hk_pos.ne'] at hpow
      exact hpow
    rcases hm_dvd with ⟨j, rfl⟩; exact ⟨j, by omega, ha_eq⟩
  · rintro ⟨j, _, rfl⟩
    rw [Units.val_pow_eq_pow_val, ← pow_mul, show 3 * j * k = (3 * k) * j by ring, hk_mul,
      coe_omega_pow_eq_one_iff hω]
    exact dvd_mul_right _ _

/-- Complete classification of the curve type `(N_q(C_{a,0}), I_q(C_{a,0}))` across all residue
classes of `√q` modulo `3` (intrinsic `a^{(q - 1) / 3} = 1` criterion). -/
theorem curveType_ca0Matrix [DecidableEq F] (hq : IsSquare (Fintype.card F))
    {a : F} (ha : a ≠ 0) :
    (sqrtCard F % 3 = 0 → curveType (ca0Matrix ha) = (Fintype.card F + 1, 1)) ∧
    (sqrtCard F % 3 = 1 → curveType (ca0Matrix ha) = (Fintype.card F + 1, 2)) ∧
    (sqrtCard F % 3 = 2 →
      curveType (ca0Matrix ha) =
        if a ^ ((Fintype.card F - 1) / 3) = 1 then (Fintype.card F + 2 * sqrtCard F + 1, 0)
        else (Fintype.card F - sqrtCard F + 1, 0)) := by
  obtain ⟨hi0, hi1, hi2⟩ := ratInflexionCount_ca0Matrix hq ha
  have hgcd_of_ndvd (hndvd : ¬ (3 ∣ sqrtCard F + 1)) : Nat.gcd (sqrtCard F + 1) 3 = 1 := by
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three _
      (Nat.gcd_dvd_right (sqrtCard F + 1) 3) with h | h
    · exact h
    · exact absurd (h ▸ Nat.gcd_dvd_left (sqrtCard F + 1) 3) hndvd
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [curveType_def, ratPointCount_ca0Matrix_of_gcd_eq_one hq (hgcd_of_ndvd (by omega)) ha,
      hi0 h0]
  · rw [curveType_def, ratPointCount_ca0Matrix_of_gcd_eq_one hq (hgcd_of_ndvd (by omega)) ha,
      hi1 h1]
  · have hgcd : Nat.gcd (sqrtCard F + 1) 3 = 3 :=
      Nat.gcd_eq_right (by omega : 3 ∣ sqrtCard F + 1)
    rw [curveType_def, ratPointCount_ca0Matrix_of_gcd_eq_three hq hgcd ha, hi2 h2]
    split_ifs <;> rfl

/-- Complete classification of `(N_q(C_{a,0}), I_q(C_{a,0}))` in terms of any multiplicative
generator `ω` of `Fˣ`: when `√q % 3 = 2`, `C_{a,0}` has type `(q + 2√q + 1, 0)` if `a = ω^{3j}`
for some `j < (q - 1) / 3`, and `(q - √q + 1, 0)` otherwise. -/
theorem curveType_ca0Matrix_of_generator [DecidableEq F] (hq : IsSquare (Fintype.card F))
    {ω : Fˣ} (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) {a : F} (ha : a ≠ 0) :
    (sqrtCard F % 3 = 0 → curveType (ca0Matrix ha) = (Fintype.card F + 1, 1)) ∧
    (sqrtCard F % 3 = 1 → curveType (ca0Matrix ha) = (Fintype.card F + 1, 2)) ∧
    (sqrtCard F % 3 = 2 →
      curveType (ca0Matrix ha) =
        if ∃ j < (Fintype.card F - 1) / 3, a = ((ω ^ (3 * j) : Fˣ) : F) then
          (Fintype.card F + 2 * sqrtCard F + 1, 0)
        else (Fintype.card F - sqrtCard F + 1, 0)) := by
  obtain ⟨hc0, hc1, hc2⟩ := curveType_ca0Matrix hq ha
  refine ⟨hc0, hc1, fun h2 ↦ ?_⟩
  have hdvd : 3 ∣ Fintype.card F - 1 := by
    rw [card_sub_one_eq hq]; exact dvd_mul_of_dvd_right (by omega : 3 ∣ sqrtCard F + 1) _
  rw [hc2 h2]
  simp only [pow_card_sub_one_div_three_eq_one_iff_exists_pow_three_mul hq hdvd hω ha]

end Ca0CurveType

end Papers.arxiv_2610_09672

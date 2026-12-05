module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Papers.arxiv_2610_09672.HalfSubfield
public import TauCeti.LinearAlgebra.Projectivization.BaseChange

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Hermitian-Relative Plane Curves, Projective Congruence, Mirror Duality, and Inflexions

Projective geometry of Hermitian-relative plane curves `C_A` over a finite field `F` of square
cardinality `q` (`IsSquare (Fintype.card F)`), formalizing Section 2 and the residual-tangent
framework of Section 4 in `arXiv:2610.09672v1` under standard Lean axioms.
-/

public section

open scoped Polynomial Matrix LinearAlgebra.Projectivization
open Matrix (GeneralLinearGroup)

namespace Papers.arxiv_2610_09672

section Helpers
variable {F : Type*} [Field F] [Fintype F]

private lemma sqrtCard_ne_zero (hq : IsSquare (Fintype.card F)) : sqrtCard F ≠ 0 := by
  have := two_le_sqrtCard hq; omega
omit [Fintype F] in
private lemma charP_of_algebra {R : Type*} [Semiring R] [Nontrivial R] [Algebra F R] :
    CharP R (ringChar F) :=
  ⟨fun n ↦ by
    rw [← map_natCast (algebraMap F R),
      map_eq_zero_iff (algebraMap F R) (RingHom.injective (algebraMap F R)),
      CharP.cast_eq_zero_iff F (ringChar F)]⟩
private lemma add_pow_sqrtCard_of_algebra {R : Type*} [CommSemiring R] [Nontrivial R]
    [Algebra F R] (hq : IsSquare (Fintype.card F)) (x y : R) :
    (x + y) ^ sqrtCard F = x ^ sqrtCard F + y ^ sqrtCard F := by
  obtain ⟨m, _, hp, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  have : CharP R (ringChar F) := charP_of_algebra
  have : ExpChar R (ringChar F) := ExpChar.prime hp
  rw [hsqrt, add_pow_expChar_pow]
private lemma sum_pow_sqrtCard_of_algebra {R ι : Type*} [CommSemiring R] [Nontrivial R]
    [Algebra F R] (hq : IsSquare (Fintype.card F)) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ sqrtCard F = ∑ i ∈ s, f i ^ sqrtCard F := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_pow (sqrtCard_ne_zero hq)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_sqrtCard_of_algebra hq, ih, Finset.sum_insert ha]
private lemma natCast_sqrtCard_eq_zero (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F : F) = 0 := by
  obtain ⟨m, hm, _, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  rw [hsqrt, Nat.cast_pow, CharP.cast_eq_zero F (ringChar F), zero_pow (by omega)]
omit [Fintype F] in
private lemma row_ne_zero_of_generalLinearGroup (A : GeneralLinearGroup (Fin 3) F) (i : Fin 3) :
    ∃ j : Fin 3, A.1 i j ≠ 0 := by
  by_contra! hall
  exact one_ne_zero ((show (A.1 * A⁻¹.1) i i = 1 from by simp).symm.trans
    (by simp [Matrix.mul_apply, hall]))
omit [Fintype F] in
private lemma gl_mulVec_ne_zero {K : Type*} [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) {v : Fin 3 → K} (hv : v ≠ 0) :
    (A.1.map (algebraMap F K)) *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
  have hinv : (A⁻¹.1.map (algebraMap F K)) * (A.1.map (algebraMap F K)) = 1 := by
    rw [← Matrix.map_mul, show A⁻¹.1 * A.1 = 1 from by simp]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [← Matrix.one_mulVec v, ← hinv, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
omit [Fintype F] in
private lemma gl_transpose_mulVec_ne_zero {K : Type*} [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) {v : Fin 3 → K} (hv : v ≠ 0) :
    (A.1.map (algebraMap F K))ᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
  have hinv : (A⁻¹.1.map (algebraMap F K))ᵀ * (A.1.map (algebraMap F K))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, show A.1 * A⁻¹.1 = 1 from by simp,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
  rw [← Matrix.one_mulVec v, ← hinv, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
omit [Fintype F] in
private lemma map_generalLinearProjectivizationEquiv_id {K : Type*} [Field K] [Algebra F K]
    (P : ℙ K (Fin 3 → K)) :
    MvPolynomial.generalLinearProjectivizationEquiv K (1 : GeneralLinearGroup (Fin 3) F) P = P := by
  induction P using Projectivization.ind with | h v hv => simp
end Helpers

/-! ### 1. Defining Polynomial, Smoothness, and Absolute Irreducibility -/

section CurvePoly
variable {F : Type*} [Field F] [Fintype F]

/-- The homogeneous ternary polynomial `∑ i, ∑ j, A_{i,j} X_i^{√q} X_j` defining `C_A`. -/
noncomputable def curvePoly (A : Matrix (Fin 3) (Fin 3) F) : MvPolynomial (Fin 3) F :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    MvPolynomial.C (A i j) * MvPolynomial.X i ^ sqrtCard F * MvPolynomial.X j
theorem curvePoly_def (A : Matrix (Fin 3) (Fin 3) F) :
    curvePoly A = ∑ i : Fin 3, ∑ j : Fin 3,
      MvPolynomial.C (A i j) * MvPolynomial.X i ^ sqrtCard F * MvPolynomial.X j := by rfl
@[simp, grind =] theorem aeval_curvePoly {R : Type*} [CommSemiring R] [Algebra F R]
    (A : Matrix (Fin 3) (Fin 3) F) (v : Fin 3 → R) :
    MvPolynomial.aeval v (curvePoly A) =
      ∑ i : Fin 3, ∑ j : Fin 3, algebraMap F R (A i j) * v i ^ sqrtCard F * v j := by
  simp [curvePoly_def]
@[simp] theorem eval_curvePoly (A : Matrix (Fin 3) (Fin 3) F) (v : Fin 3 → F) :
    MvPolynomial.eval v (curvePoly A) =
      ∑ i : Fin 3, ∑ j : Fin 3, A i j * v i ^ sqrtCard F * v j := by simp [curvePoly_def]
theorem eval_curvePoly_eq_hermitianFormEval (hq : IsSquare (Fintype.card F))
    (A : Matrix (Fin 3) (Fin 3) F) (v : Fin 3 → F) :
    MvPolynomial.eval v (curvePoly A) = Matrix.hermitianFormEval (halfFrobenius hq) A v := by
  rw [eval_curvePoly, Matrix.hermitianFormEval_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, halfFrobenius_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
theorem isHomogeneous_curvePoly (A : Matrix (Fin 3) (Fin 3) F) :
    (curvePoly A).IsHomogeneous (sqrtCard F + 1) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  have hpow : (MvPolynomial.X i ^ sqrtCard F : MvPolynomial (Fin 3) F).IsHomogeneous
      (sqrtCard F) := by simpa [one_mul] using (MvPolynomial.isHomogeneous_X F i).pow (sqrtCard F)
  exact (hpow.C_mul (A i j)).mul (MvPolynomial.isHomogeneous_X F j)
@[simp] theorem curvePoly_zero : curvePoly (0 : Matrix (Fin 3) (Fin 3) F) = 0 := by
  simp [curvePoly_def]
theorem curvePoly_add (A B : Matrix (Fin 3) (Fin 3) F) :
    curvePoly (A + B) = curvePoly A + curvePoly B := by
  simp only [curvePoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
theorem curvePoly_smul (c : F) (A : Matrix (Fin 3) (Fin 3) F) :
    curvePoly (c • A) = MvPolynomial.C c * curvePoly A := by
  simp only [curvePoly_def, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
private lemma finsupp_single_sqrtCard_add_single_one_inj (hq : IsSquare (Fintype.card F))
    {i j i' j' : Fin 3}
    (h : Finsupp.single i' (sqrtCard F) + Finsupp.single j' 1 =
      Finsupp.single i (sqrtCard F) + Finsupp.single j 1) : i' = i ∧ j' = j := by
  have h2 : 2 ≤ sqrtCard F := two_le_sqrtCard hq
  have hii : i' = i := by
    by_contra hne; have hval := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (Ne.symm hne), zero_add] at hval
    have : Finsupp.single j' 1 i ≤ 1 := by by_cases hij : j' = i <;> simp [hij]
    omega
  subst hii; refine ⟨rfl, ?_⟩; by_contra hne
  have hval := DFunLike.congr_fun (add_left_cancel h) j
  simp [Finsupp.single_eq_of_ne (Ne.symm hne)] at hval
theorem coeff_curvePoly (hq : IsSquare (Fintype.card F)) (A : Matrix (Fin 3) (Fin 3) F)
    (i j : Fin 3) :
    (curvePoly A).coeff (Finsupp.single i (sqrtCard F) + Finsupp.single j 1) = A i j := by
  have hmon (a : F) (i' j' : Fin 3) :
      (MvPolynomial.C a * MvPolynomial.X i' ^ sqrtCard F * MvPolynomial.X j' :
        MvPolynomial (Fin 3) F) =
        MvPolynomial.monomial (Finsupp.single i' (sqrtCard F) + Finsupp.single j' 1) a := by
    rw [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]; simp
  simp only [curvePoly_def, hmon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · exact fun j' _ hj' ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (finsupp_single_sqrtCard_add_single_one_inj hq heq).2 hj'
    · simp
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd (finsupp_single_sqrtCard_add_single_one_inj hq heq).1 hi'
  · simp
theorem curvePoly_injective (hq : IsSquare (Fintype.card F)) :
    Function.Injective (curvePoly (F := F)) := fun A B hAB ↦ by
  ext i j; rw [← coeff_curvePoly hq A i j, ← coeff_curvePoly hq B i j, hAB]
@[simp] theorem curvePoly_eq_zero_iff (hq : IsSquare (Fintype.card F))
    {A : Matrix (Fin 3) (Fin 3) F} : curvePoly A = 0 ↔ A = 0 :=
  ⟨fun h ↦ curvePoly_injective hq (by simpa using h), fun h ↦ by simp [h]⟩

theorem linearSubst_curvePoly (hq : IsSquare (Fintype.card F)) (T A : Matrix (Fin 3) (Fin 3) F) :
    MvPolynomial.linearSubst T (curvePoly A) =
      curvePoly (Matrix.sigmaCongruence (halfFrobenius hq) T A) := by
  have hpow (i : Fin 3) :
      (∑ k : Fin 3, MvPolynomial.C (T i k) * MvPolynomial.X k : MvPolynomial (Fin 3) F) ^
        sqrtCard F =
        ∑ k : Fin 3, MvPolynomial.C (T i k ^ sqrtCard F) * MvPolynomial.X k ^ sqrtCard F := by
    rw [sum_pow_sqrtCard_of_algebra hq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← map_pow]
  have hterm (i j : Fin 3) :
      MvPolynomial.linearSubst T
        (MvPolynomial.C (A i j) * MvPolynomial.X i ^ sqrtCard F * MvPolynomial.X j) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          (MvPolynomial.C (T i k ^ sqrtCard F * A i j * T j l) *
            MvPolynomial.X k ^ sqrtCard F * MvPolynomial.X l : MvPolynomial (Fin 3) F) := by
    rw [map_mul, map_mul, map_pow, MvPolynomial.algHom_C, MvPolynomial.linearSubst_X,
      MvPolynomial.linearSubst_X, hpow]
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp only [map_mul, MvPolynomial.algebraMap_eq]; ring
  rw [curvePoly_def, map_sum]; simp_rw [map_sum, hterm]
  have hs1 (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → MvPolynomial (Fin 3) F) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l
        = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ l, ∑ j, f i j k l :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hs1, curvePoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hcoeff : ∑ i : Fin 3, ∑ j : Fin 3, T i k ^ sqrtCard F * A i j * T j l =
      Matrix.sigmaCongruence (halfFrobenius hq) T A k l := by
    simp only [Matrix.sigmaCongruence_def, Matrix.mul_apply, Matrix.sigmaConjTranspose_apply,
      halfFrobenius_apply, Fin.sum_univ_three]; ring
  simp only [← Finset.sum_mul, ← map_sum, hcoeff]

theorem pderiv_curvePoly (hq : IsSquare (Fintype.card F)) (A : Matrix (Fin 3) (Fin 3) F)
    (j : Fin 3) :
    MvPolynomial.pderiv j (curvePoly A) =
      ∑ i : Fin 3, MvPolynomial.C (A i j) * MvPolynomial.X i ^ sqrtCard F := by
  have hr0 : (sqrtCard F : MvPolynomial (Fin 3) F) = 0 := by
    rw [← MvPolynomial.C_eq_natCast, natCast_sqrtCard_eq_zero hq, map_zero]
  rw [curvePoly_def, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.sum_eq_single j]
  · simp [hr0]
  · exact fun j' _ hj' ↦ by simp [MvPolynomial.pderiv_X_of_ne hj', hr0]
  · simp
theorem aeval_pderiv_curvePoly {K : Type*} [CommSemiring K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : Matrix (Fin 3) (Fin 3) F) (v : Fin 3 → K) (j : Fin 3) :
    MvPolynomial.aeval v (MvPolynomial.pderiv j (curvePoly A)) =
      ((A.map (algebraMap F K))ᵀ *ᵥ fun i ↦ v i ^ sqrtCard F) j := by
  rw [pderiv_curvePoly hq]; simp [Matrix.mulVec, dotProduct]
theorem hasNonsingularCone_curvePoly (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) : (curvePoly A.1).HasNonsingularCone := by
  rw [MvPolynomial.hasNonsingularCone_iff]; intro Ω _ _ _ v hv _; by_contra! hall
  have hmul0 : (A.1.map (algebraMap F Ω))ᵀ *ᵥ (fun i ↦ v i ^ sqrtCard F) = 0 := by
    ext j; rw [Pi.zero_apply, ← aeval_pderiv_curvePoly hq A.1 v j]; exact hall j
  have hvpow : (fun i ↦ v i ^ sqrtCard F) = 0 :=
    by_contra fun hne ↦ gl_transpose_mulVec_ne_zero A hne hmul0
  exact hv (funext fun i ↦ (pow_eq_zero_iff (sqrtCard_ne_zero hq)).mp (congrFun hvpow i))
theorem isAbsolutelyIrreducible_curvePoly (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) : (curvePoly A.1).IsAbsolutelyIrreducible := by
  have : (curvePoly A.1).HasNonsingularCone := hasNonsingularCone_curvePoly hq A
  exact MvPolynomial.HasNonsingularCone.isAbsolutelyIrreducible (n := 2) (d := sqrtCard F + 1)
    (le_refl 2) (Nat.succ_pos _) (isHomogeneous_curvePoly A.1)
theorem irreducible_curvePoly (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    Irreducible (curvePoly A.1) := (isAbsolutelyIrreducible_curvePoly hq A).irreducible
end CurvePoly

/-! ### 2. Curve Point Sets, Counts, and Projective Equivalence -/

section PointsAndCongruence
variable {F : Type*} [Field F] [Fintype F]

/-- The `L`-rational projective point set `C_A(L) ⊆ ℙ²(L)` of the curve `C_A`. -/
noncomputable def curvePoints (L : Type*) [Field L] [Algebra F L]
    (A : GeneralLinearGroup (Fin 3) F) : Set (ℙ L (Fin 3 → L)) :=
  (curvePoly A.1).projectiveZeroSet L
theorem curvePoints_def (L : Type*) [Field L] [Algebra F L] (A : GeneralLinearGroup (Fin 3) F) :
    curvePoints L A = (curvePoly A.1).projectiveZeroSet L := by rfl
/-- The geometric point set `C_A(\overline{𝔽}_q) ⊆ ℙ²(\overline{𝔽}_q)`. -/
noncomputable def curveGeomPoints (A : GeneralLinearGroup (Fin 3) F) :
    Set (ℙ (AlgebraicClosure F) (Fin 3 → AlgebraicClosure F)) :=
  curvePoints (AlgebraicClosure F) A
theorem curveGeomPoints_def (A : GeneralLinearGroup (Fin 3) F) :
    curveGeomPoints A = curvePoints (AlgebraicClosure F) A := by rfl
/-- The `𝔽_q`-rational point set `C_A(𝔽_q) ⊆ ℙ²(𝔽_q)`. -/
noncomputable def curveRatPoints (A : GeneralLinearGroup (Fin 3) F) : Set (ℙ F (Fin 3 → F)) :=
  curvePoints F A
theorem curveRatPoints_def (A : GeneralLinearGroup (Fin 3) F) :
    curveRatPoints A = curvePoints F A := by rfl
/-- The number `N_q(C_A)` of `𝔽_q`-rational points on `C_A`. -/
noncomputable def ratPointCount (A : GeneralLinearGroup (Fin 3) F) : ℕ :=
  (curveRatPoints A).ncard
theorem ratPointCount_def (A : GeneralLinearGroup (Fin 3) F) :
    ratPointCount A = (curveRatPoints A).ncard := by rfl
@[simp, grind =] theorem mem_curvePoints_mk_iff (L : Type*) [Field L] [Algebra F L]
    (A : GeneralLinearGroup (Fin 3) F) {v : Fin 3 → L} (hv : v ≠ 0) :
    Projectivization.mk L v hv ∈ curvePoints L A ↔ MvPolynomial.aeval v (curvePoly A.1) = 0 :=
  (isHomogeneous_curvePoly A.1).mem_projectiveZeroSet_mk_iff hv
@[simp, grind =] theorem mem_curveRatPoints_mk_iff (A : GeneralLinearGroup (Fin 3) F)
    {v : Fin 3 → F} (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ curveRatPoints A ↔ MvPolynomial.eval v (curvePoly A.1) = 0 := by
  rw [curveRatPoints_def, mem_curvePoints_mk_iff]; rfl
@[simp, grind =] theorem mem_curveGeomPoints_mk_iff (A : GeneralLinearGroup (Fin 3) F)
    {v : Fin 3 → AlgebraicClosure F} (hv : v ≠ 0) :
    Projectivization.mk (AlgebraicClosure F) v hv ∈ curveGeomPoints A ↔
      MvPolynomial.aeval v (curvePoly A.1) = 0 :=
  mem_curvePoints_mk_iff (AlgebraicClosure F) A hv
@[simp] theorem mapProjective_mem_curvePoints_iff (L : Type*) [Field L] [Algebra F L]
    (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    RingHom.mapProjective (algebraMap F L) P ∈ curvePoints L A ↔ P ∈ curveRatPoints A := by
  induction P using Projectivization.ind with | h v hv =>
  rw [RingHom.mapProjective_mk, mem_curvePoints_mk_iff, mem_curveRatPoints_mk_iff]
  have hmap : MvPolynomial.aeval ((algebraMap F L) ∘ v) (curvePoly A.1) =
      algebraMap F L (MvPolynomial.eval v (curvePoly A.1)) := by simp [Function.comp_apply, map_sum]
  rw [hmap, map_eq_zero_iff (algebraMap F L) (RingHom.injective (algebraMap F L))]
theorem curvePoints_eq_of_eq_units_smul (L : Type*) [Field L] [Algebra F L]
    {A B : GeneralLinearGroup (Fin 3) F} {c : Fˣ} (hB : B.1 = (c : F) • A.1) :
    curvePoints L B = curvePoints L A := by
  ext P; induction P using Projectivization.ind with | h v hv =>
  have hc : algebraMap F L (c : F) ≠ 0 :=
    (map_ne_zero_iff (algebraMap F L) (RingHom.injective (algebraMap F L))).mpr c.ne_zero
  simp [mem_curvePoints_mk_iff, hB, curvePoly_smul, hc]
theorem curvePoints_units_smul (L : Type*) [Field L] [Algebra F L]
    (c : Fˣ) (A : GeneralLinearGroup (Fin 3) F) :
    curvePoints L (⟨(c : F) • A.1, (c⁻¹ : F) • A⁻¹.1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul,
        show A.1 * A⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel A)],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul,
        show A⁻¹.1 * A.1 = 1 from congrArg Units.val (inv_mul_cancel A)]⟩ :
      GeneralLinearGroup (Fin 3) F) = curvePoints L A :=
  curvePoints_eq_of_eq_units_smul L (c := c) rfl

theorem infinite_curveGeomPoints (hq : IsSquare (Fintype.card F))
    (B : GeneralLinearGroup (Fin 3) F) : (curveGeomPoints B).Infinite := by
  let K := AlgebraicClosure F; have h2 : 2 ≤ sqrtCard F := two_le_sqrtCard hq
  let a : Fin 3 → Fin 3 → K := fun i j ↦ algebraMap F K (B.1 i j)
  have hrow0 : a 0 0 ≠ 0 ∨ a 0 1 ≠ 0 ∨ a 0 2 ≠ 0 := by
    obtain ⟨j, hj⟩ := row_ne_zero_of_generalLinearGroup B 0
    have hja : a 0 j ≠ 0 :=
      (map_ne_zero_iff (algebraMap F K) (RingHom.injective (algebraMap F K))).mpr hj
    fin_cases j <;> simp_all
  let p : K → K[X] := fun y ↦
    Polynomial.C (a 0 0) * Polynomial.X ^ (sqrtCard F + 1) +
      Polynomial.C (a 0 1 * y + a 0 2) * Polynomial.X ^ sqrtCard F +
      Polynomial.C (a 1 0 * y ^ sqrtCard F + a 2 0) * Polynomial.X +
      Polynomial.C (a 1 1 * y ^ (sqrtCard F + 1) + a 1 2 * y ^ sqrtCard F + a 2 1 * y + a 2 2)
  have hp_eval (x y : K) :
      Polynomial.eval x (p y) = MvPolynomial.aeval ![x, y, 1] (curvePoly B.1) := by
    have hv0 : (![x, y, 1] : Fin 3 → K) 0 = x := rfl
    have hv1 : (![x, y, 1] : Fin 3 → K) 1 = y := rfl
    have hv2 : (![x, y, 1] : Fin 3 → K) 2 = 1 := rfl
    rw [aeval_curvePoly, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, hv0, hv1, hv2]
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, a, pow_succ]; ring
  have hp_deg {y : K} (hy : y ≠ -a 0 2 / a 0 1) : (p y).degree ≠ 0 := by
    by_cases ha00 : a 0 0 ≠ 0
    · have hcoeff : (p y).coeff (sqrtCard F + 1) = a 0 0 := by
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        split_ifs <;> first | contradiction | omega | ring
      have hle : ((sqrtCard F + 1 : ℕ) : WithBot ℕ) ≤ (p y).degree :=
        Polynomial.le_degree_of_ne_zero (hcoeff ▸ ha00)
      exact fun h0 ↦ by
        rw [h0] at hle; have : sqrtCard F + 1 ≤ 0 := WithBot.coe_le_coe.mp hle; omega
    · push Not at ha00
      have hc_ne : a 0 1 * y + a 0 2 ≠ 0 := by
        by_cases ha01 : a 0 1 = 0
        · rcases hrow0 with h0 | h1 | h2
          · exact absurd ha00 h0
          · exact absurd ha01 h1
          · simpa [ha01] using h2
        · exact fun hsum ↦ hy (by rw [eq_div_iff ha01]; linear_combination hsum)
      have hcoeff : (p y).coeff (sqrtCard F) = a 0 1 * y + a 0 2 := by
        simp only [p, ha00, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]; split_ifs <;> first | omega | ring
      have hle : ((sqrtCard F : ℕ) : WithBot ℕ) ≤ (p y).degree :=
        Polynomial.le_degree_of_ne_zero (hcoeff ▸ hc_ne)
      exact fun h0 ↦ by rw [h0] at hle; have : sqrtCard F ≤ 0 := WithBot.coe_le_coe.mp hle; omega
  let S : Set K := {-a 0 2 / a 0 1}ᶜ
  have : Infinite S := (Set.finite_singleton (-a 0 2 / a 0 1)).infinite_compl.to_subtype
  choose xFun hxFun using fun y : S ↦ IsAlgClosed.exists_root (p y.1) (hp_deg y.2)
  have hv_ne (y : S) : (![xFun y, y.1, (1 : K)] : Fin 3 → K) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun h0 2)
  refine Set.infinite_of_injective_forall_mem (f := fun y : S ↦
    Projectivization.mk K ![xFun y, y.1, 1] (hv_ne y)) (fun y₁ y₂ hfy ↦ Subtype.ext <| by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hfy
      have hc2 : c = 1 := by simpa using congrFun hc 2
      have hc1 : c * (y₂ : K) = (y₁ : K) := by simpa using congrFun hc 1
      simpa [hc2] using hc1.symm)
    fun y ↦ by rw [mem_curveGeomPoints_mk_iff, ← hp_eval]; exact hxFun y

/-- The `halfFrobenius`-conjugate transpose `A^* = (a_{j,i}^{√q})` of `A ∈ GL(3, F)`, defining
the mirror curve `C_{A^*}`. -/
def mirrorMatrix (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    GeneralLinearGroup (Fin 3) F where
  val := A.1.sigmaConjTranspose (halfFrobenius hq)
  inv := A⁻¹.1.sigmaConjTranspose (halfFrobenius hq)
  val_inv := by
    change Matrix.sigmaConjTranspose (halfFrobenius hq).toRingHom A.1 *
        Matrix.sigmaConjTranspose (halfFrobenius hq).toRingHom A⁻¹.1 = 1
    rw [← Matrix.sigmaConjTranspose_mul (halfFrobenius hq).toRingHom A⁻¹.1 A.1,
      show A⁻¹.1 * A.1 = 1 from by simp, Matrix.sigmaConjTranspose_one]
  inv_val := by
    change Matrix.sigmaConjTranspose (halfFrobenius hq).toRingHom A⁻¹.1 *
        Matrix.sigmaConjTranspose (halfFrobenius hq).toRingHom A.1 = 1
    rw [← Matrix.sigmaConjTranspose_mul (halfFrobenius hq).toRingHom A.1 A⁻¹.1,
      show A.1 * A⁻¹.1 = 1 from by simp, Matrix.sigmaConjTranspose_one]
@[simp, grind =] theorem val_mirrorMatrix (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    (mirrorMatrix hq A).1 = A.1.sigmaConjTranspose (halfFrobenius hq) := by rfl
theorem val_inv_mirrorMatrix (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    ((mirrorMatrix hq A)⁻¹).1 = A⁻¹.1.sigmaConjTranspose (halfFrobenius hq) := by rfl
@[simp] theorem mirrorMatrix_mirrorMatrix (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) : mirrorMatrix hq (mirrorMatrix hq A) = A :=
  Units.ext (Matrix.sigmaConjTranspose_sigmaConjTranspose (halfFrobenius_involutive hq) A.1)
theorem mirrorMatrix_mul (hq : IsSquare (Fintype.card F)) (A B : GeneralLinearGroup (Fin 3) F) :
    mirrorMatrix hq (A * B) = mirrorMatrix hq B * mirrorMatrix hq A :=
  Units.ext (Matrix.sigmaConjTranspose_mul (halfFrobenius hq).toRingHom A.1 B.1)
theorem mirrorMatrix_inv (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    mirrorMatrix hq A⁻¹ = (mirrorMatrix hq A)⁻¹ := Units.ext rfl

/-- Projective `halfFrobenius`-congruence of matrices in `GL(3, F)` (`A ∼ B` in `PGL(3, F)`). -/
def AreProjectivelyCongruent (hq : IsSquare (Fintype.card F))
    (A B : GeneralLinearGroup (Fin 3) F) : Prop :=
  ∃ (T : GeneralLinearGroup (Fin 3) F) (c : Fˣ),
    B.1 = (c : F) • Matrix.sigmaCongruence (halfFrobenius hq) T.1 A.1
theorem areProjectivelyCongruent_def (hq : IsSquare (Fintype.card F))
    (A B : GeneralLinearGroup (Fin 3) F) :
    AreProjectivelyCongruent hq A B =
      ∃ (T : GeneralLinearGroup (Fin 3) F) (c : Fˣ),
        B.1 = (c : F) • Matrix.sigmaCongruence (halfFrobenius hq) T.1 A.1 := by rfl
@[simp, grind =] theorem areProjectivelyCongruent_iff (hq : IsSquare (Fintype.card F))
    {A B : GeneralLinearGroup (Fin 3) F} :
    AreProjectivelyCongruent hq A B ↔
      ∃ (T : GeneralLinearGroup (Fin 3) F) (c : Fˣ),
        B.1 = (c : F) • Matrix.sigmaCongruence (halfFrobenius hq) T.1 A.1 := by rfl
/-- `T ∈ GL(3, F)` induces a projective transformation from `C_B` onto `C_A` over
`AlgebraicClosure F`. -/
def InducesCurveEquiv (T B A : GeneralLinearGroup (Fin 3) F) : Prop :=
  MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F) T '' curveGeomPoints B =
    curveGeomPoints A
theorem inducesCurveEquiv_def (T B A : GeneralLinearGroup (Fin 3) F) :
    InducesCurveEquiv T B A =
      (MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F) T ''
        curveGeomPoints B = curveGeomPoints A) := by rfl
@[simp, grind =] theorem inducesCurveEquiv_iff {T B A : GeneralLinearGroup (Fin 3) F} :
    InducesCurveEquiv T B A ↔
      MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F) T '' curveGeomPoints B =
        curveGeomPoints A := by rfl
/-- Projective equivalence of Hermitian-relative curves `C_A` and `C_B` via some `F`-rational
projective transformation `T ∈ GL(3, F)`. -/
def AreProjectivelyEquivalentCurve (A B : GeneralLinearGroup (Fin 3) F) : Prop :=
  ∃ T : GeneralLinearGroup (Fin 3) F, InducesCurveEquiv T B A
theorem areProjectivelyEquivalentCurve_def (A B : GeneralLinearGroup (Fin 3) F) :
    AreProjectivelyEquivalentCurve A B =
      ∃ T : GeneralLinearGroup (Fin 3) F, InducesCurveEquiv T B A := by rfl
@[simp, grind =] theorem areProjectivelyEquivalentCurve_iff {A B : GeneralLinearGroup (Fin 3) F} :
    AreProjectivelyEquivalentCurve A B ↔
      ∃ T : GeneralLinearGroup (Fin 3) F, InducesCurveEquiv T B A := by rfl

private lemma image_generalLinearProjectivizationEquiv_sigmaCongruence
    (L : Type*) [Field L] [Algebra F L] (hq : IsSquare (Fintype.card F))
    (T A : GeneralLinearGroup (Fin 3) F) :
    MvPolynomial.generalLinearProjectivizationEquiv L T ''
      curvePoints L (mirrorMatrix hq T * A * T) = curvePoints L A := by
  have hval : (mirrorMatrix hq T * A * T).1 =
      Matrix.sigmaCongruence (halfFrobenius hq) T.1 A.1 := by
    simp [Units.val_mul, Matrix.sigmaCongruence_def]
  rw [curvePoints_def, curvePoints_def, hval, ← linearSubst_curvePoly hq T.1 A.1]; ext Q
  refine ⟨by rintro ⟨P, hP, rfl⟩
             exact ((MvPolynomial.projectiveZeroSetLinearSubstEquiv L T (curvePoly A.1)) ⟨P, hP⟩).2,
    fun hQ ↦ ⟨((MvPolynomial.projectiveZeroSetLinearSubstEquiv L T (curvePoly A.1)).symm ⟨Q, hQ⟩).1,
      ((MvPolynomial.projectiveZeroSetLinearSubstEquiv L T (curvePoly A.1)).symm ⟨Q, hQ⟩).2, ?_⟩⟩
  rw [MvPolynomial.coe_projectiveZeroSetLinearSubstEquiv_symm_apply, Equiv.apply_symm_apply]

theorem inducesCurveEquiv_iff_eq_smul_sigmaCongruence (hq : IsSquare (Fintype.card F))
    (T B A : GeneralLinearGroup (Fin 3) F) :
    InducesCurveEquiv T B A ↔
      ∃ c : Fˣ, B.1 = (c : F) • Matrix.sigmaCongruence (halfFrobenius hq) T.1 A.1 := by
  let B' : GeneralLinearGroup (Fin 3) F := mirrorMatrix hq T * A * T
  have hB'_val : B'.1 = Matrix.sigmaCongruence (halfFrobenius hq) T.1 A.1 := by
    simp [B', Units.val_mul, Matrix.sigmaCongruence_def]
  have himg := image_generalLinearProjectivizationEquiv_sigmaCongruence (AlgebraicClosure F) hq T A
  have hinj := (MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F) T).injective
  rw [inducesCurveEquiv_iff, curveGeomPoints_def, curveGeomPoints_def, ← himg,
    Set.image_eq_image hinj]
  constructor
  · intro heq
    have hdvd : curvePoly B.1 ∣ curvePoly B'.1 := by
      rcases (irreducible_curvePoly hq B).dvd_or_isRelPrime (n := curvePoly B'.1) with hd | hrel
      · exact hd
      · exfalso
        have hfin := (isHomogeneous_curvePoly B.1).finite_inter_projectiveZeroSet
          (AlgebraicClosure F) (isHomogeneous_curvePoly B'.1) hrel
        rw [← curvePoints_def, ← curvePoints_def, ← heq, Set.inter_self, ← curveGeomPoints_def]
          at hfin
        exact infinite_curveGeomPoints hq B hfin
    rcases hdvd with ⟨Q, hQ⟩
    have hB_ne := (irreducible_curvePoly hq B).ne_zero
    have hB'_ne := (irreducible_curvePoly hq B').ne_zero
    have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hB'_ne)
    have hdegQ : Q.totalDegree = 0 := by
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hB_ne hQ_ne
      rw [← hQ, (isHomogeneous_curvePoly B'.1).totalDegree hB'_ne,
        (isHomogeneous_curvePoly B.1).totalDegree hB_ne] at hmul; omega
    have hQC : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegQ
    let c₀ : Fˣ := Units.mk0 (Q.coeff 0) fun h0 ↦ hQ_ne (by rw [hQC, h0, map_zero])
    have hmat : B'.1 = (c₀ : F) • B.1 := curvePoly_injective hq <| by
      rw [hQ, hQC, mul_comm, ← curvePoly_smul]; rfl
    exact ⟨c₀⁻¹, by rw [← hB'_val, hmat, smul_smul, c₀.inv_mul, one_smul]⟩
  · rintro ⟨c, hc⟩
    exact curvePoints_eq_of_eq_units_smul (AlgebraicClosure F) (c := c) (hB'_val ▸ hc)

theorem areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve
    (hq : IsSquare (Fintype.card F)) (A B : GeneralLinearGroup (Fin 3) F) :
    AreProjectivelyCongruent hq A B ↔ AreProjectivelyEquivalentCurve A B := by
  rw [areProjectivelyCongruent_iff, areProjectivelyEquivalentCurve_iff]
  exact exists_congr fun T ↦ (inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq T B A).symm
@[refl] theorem AreProjectivelyEquivalentCurve.refl (A : GeneralLinearGroup (Fin 3) F) :
    AreProjectivelyEquivalentCurve A A :=
  ⟨1, by rw [inducesCurveEquiv_iff]; simp [map_generalLinearProjectivizationEquiv_id]⟩
@[symm] theorem AreProjectivelyEquivalentCurve.symm {A B : GeneralLinearGroup (Fin 3) F}
    (h : AreProjectivelyEquivalentCurve A B) : AreProjectivelyEquivalentCurve B A := by
  rcases h with ⟨T, hT⟩; refine ⟨T⁻¹, ?_⟩; rw [inducesCurveEquiv_iff] at hT ⊢
  have hinv (P : ℙ (AlgebraicClosure F) (Fin 3 → AlgebraicClosure F)) :
      MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F) T⁻¹
        (MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F) T P) = P := by
    induction P using Projectivization.ind with | h v hv =>
    simp only [MvPolynomial.generalLinearProjectivizationEquiv_mk]; congr 1
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, show T⁻¹.1 * T.1 = 1 from by simp,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  rw [← hT]; ext Q
  exact ⟨by rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; rwa [hinv], fun hQ ↦ ⟨_, ⟨Q, hQ, rfl⟩, hinv Q⟩⟩
@[trans] theorem AreProjectivelyEquivalentCurve.trans {A B C : GeneralLinearGroup (Fin 3) F}
    (hAB : AreProjectivelyEquivalentCurve A B) (hBC : AreProjectivelyEquivalentCurve B C) :
    AreProjectivelyEquivalentCurve A C := by
  rcases hAB with ⟨T₁, hT₁⟩; rcases hBC with ⟨T₂, hT₂⟩; refine ⟨T₁ * T₂, ?_⟩
  rw [inducesCurveEquiv_iff] at hT₁ hT₂ ⊢
  have hcomp (P : ℙ (AlgebraicClosure F) (Fin 3 → AlgebraicClosure F)) :
      MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F) (T₁ * T₂) P =
        MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F) T₁
          (MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F) T₂ P) := by
    induction P using Projectivization.ind with | h v hv =>
    simp [Units.val_mul, Matrix.map_mul, Matrix.mulVec_mulVec]
  rw [← hT₁, ← hT₂]; ext Q
  exact ⟨by rintro ⟨P, hP, rfl⟩; exact ⟨_, ⟨P, hP, rfl⟩, (hcomp P).symm⟩,
    by rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; exact ⟨P, hP, hcomp P⟩⟩
@[refl] theorem AreProjectivelyCongruent.refl (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) : AreProjectivelyCongruent hq A A :=
  (areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq A A).mpr (.refl A)
@[symm] theorem AreProjectivelyCongruent.symm {hq : IsSquare (Fintype.card F)}
    {A B : GeneralLinearGroup (Fin 3) F} (h : AreProjectivelyCongruent hq A B) :
    AreProjectivelyCongruent hq B A :=
  (areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq B A).mpr
    (((areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq A B).mp h).symm)
@[trans] theorem AreProjectivelyCongruent.trans {hq : IsSquare (Fintype.card F)}
    {A B C : GeneralLinearGroup (Fin 3) F}
    (hAB : AreProjectivelyCongruent hq A B) (hBC : AreProjectivelyCongruent hq B C) :
    AreProjectivelyCongruent hq A C :=
  (areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq A C).mpr
    (((areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq A B).mp hAB).trans
      ((areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq B C).mp hBC))
theorem InducesCurveEquiv.image_curvePoints (L : Type*) [Field L] [Algebra F L]
    (hq : IsSquare (Fintype.card F)) {T B A : GeneralLinearGroup (Fin 3) F}
    (h : InducesCurveEquiv T B A) :
    MvPolynomial.generalLinearProjectivizationEquiv L T '' curvePoints L B = curvePoints L A := by
  obtain ⟨c, hc⟩ := (inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq T B A).mp h
  have hval : (mirrorMatrix hq T * A * T).1 =
      Matrix.sigmaCongruence (halfFrobenius hq) T.1 A.1 := by
    simp [Units.val_mul, Matrix.sigmaCongruence_def]
  rw [curvePoints_eq_of_eq_units_smul L (hval ▸ hc),
    image_generalLinearProjectivizationEquiv_sigmaCongruence L hq T A]
theorem InducesCurveEquiv.image_curveRatPoints (hq : IsSquare (Fintype.card F))
    {T B A : GeneralLinearGroup (Fin 3) F} (h : InducesCurveEquiv T B A) :
    MvPolynomial.generalLinearProjectivizationEquiv F T '' curveRatPoints B = curveRatPoints A :=
  h.image_curvePoints F hq
theorem AreProjectivelyEquivalentCurve.ratPointCount_eq (hq : IsSquare (Fintype.card F))
    {A B : GeneralLinearGroup (Fin 3) F} (h : AreProjectivelyEquivalentCurve A B) :
    ratPointCount A = ratPointCount B := by
  rcases h with ⟨T, hT⟩
  rw [ratPointCount_def, ratPointCount_def, ← hT.image_curveRatPoints hq,
    Set.ncard_image_of_injective _ (MvPolynomial.generalLinearProjectivizationEquiv F T).injective]

/-! ### 3. Hermitian Curves and Mirror Characterization -/

/-- A Hermitian-relative curve `C_A` is a Hermitian curve when some nonzero `𝔽_q`-scalar multiple
`(c : F) • A.1` is `halfFrobenius`-Hermitian (`((c : F) • A.1)^* = (c : F) • A.1`). -/
def IsHermitianCurve (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) : Prop :=
  ∃ c : Fˣ, ((c : F) • A.1).IsSigmaHermitian (halfFrobenius hq)
theorem isHermitianCurve_def (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    IsHermitianCurve hq A = ∃ c : Fˣ, ((c : F) • A.1).IsSigmaHermitian (halfFrobenius hq) := by rfl
@[simp, grind =] theorem isHermitianCurve_iff (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F} :
    IsHermitianCurve hq A ↔ ∃ c : Fˣ, ((c : F) • A.1).IsSigmaHermitian (halfFrobenius hq) := by rfl
theorem isHermitianCurve_iff_curveGeomPoints_eq_mirror (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    IsHermitianCurve hq A ↔ curveGeomPoints A = curveGeomPoints (mirrorMatrix hq A) := by
  have himg1 : MvPolynomial.generalLinearProjectivizationEquiv (AlgebraicClosure F)
      (1 : GeneralLinearGroup (Fin 3) F) '' curveGeomPoints A = curveGeomPoints A := by
    ext P; simp [map_generalLinearProjectivizationEquiv_id]
  have h1s : Matrix.sigmaCongruence (⇑(halfFrobenius hq)) (1 : Matrix (Fin 3) (Fin 3) F)
      (mirrorMatrix hq A).1 = (mirrorMatrix hq A).1 :=
    Matrix.sigmaCongruence_one (halfFrobenius hq).toRingHom (mirrorMatrix hq A).1
  have hcong := inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq 1 A (mirrorMatrix hq A)
  rw [inducesCurveEquiv_iff, himg1, show (1 : GeneralLinearGroup (Fin 3) F).1 = 1 from rfl,
    h1s, val_mirrorMatrix] at hcong; rw [hcong]
  have hsmul_sigma (c : F) (M : Matrix (Fin 3) (Fin 3) F) :
      (c • M).sigmaConjTranspose (halfFrobenius hq) =
        (c ^ sqrtCard F) • M.sigmaConjTranspose (halfFrobenius hq) := by
    ext i j; simp [Matrix.sigmaConjTranspose_apply, mul_pow]
  constructor
  · rintro ⟨c, hc⟩; rw [Matrix.isSigmaHermitian_iff, hsmul_sigma] at hc
    refine ⟨Units.mk0 ((c⁻¹ : F) * (c : F) ^ sqrtCard F)
      (mul_ne_zero (inv_ne_zero c.ne_zero) (pow_ne_zero _ c.ne_zero)), ?_⟩
    rw [Units.val_mk0, mul_smul, hc, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
  · rintro ⟨lam, hlam⟩
    have hconj : A.1.sigmaConjTranspose (halfFrobenius hq) = (lam : F) ^ sqrtCard F • A.1 := by
      have h := congrArg (Matrix.sigmaConjTranspose (halfFrobenius hq)) hlam
      rwa [hsmul_sigma, Matrix.sigmaConjTranspose_sigmaConjTranspose (halfFrobenius_involutive hq)]
        at h
    have hnorm1 : Algebra.norm (halfSubfield hq) (lam : F) = 1 := by
      obtain ⟨j, hj⟩ := row_ne_zero_of_generalLinearGroup A 0
      have hentry : A.1 0 j = (lam : F) ^ (sqrtCard F + 1) * A.1 0 j := by
        have h := congrFun (congrFun hlam 0) j; rw [hconj] at h
        simpa [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_succ'] using h
      rw [norm_halfSubfield_eq_one_iff hq]
      exact mul_right_cancel₀ hj (by linear_combination -hentry)
    have hmem : (lam : F) ∈ {x : F | Algebra.norm (halfSubfield hq) x = 1} := hnorm1
    rw [setOf_norm_halfSubfield_eq_one hq] at hmem; rcases hmem with ⟨α, hα, hlam_eq⟩
    refine ⟨(Units.mk0 α hα)⁻¹, ?_⟩
    rw [Matrix.isSigmaHermitian_iff, hsmul_sigma, hconj]; ext i j
    have hαs : α ^ sqrtCard F ≠ 0 := pow_ne_zero _ hα
    simp only [Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
      hlam_eq, inv_pow, div_pow, pow_sqrtCard_pow_sqrtCard hq]; field_simp
theorem AreProjectivelyEquivalentCurve.isHermitianCurve_iff (hq : IsSquare (Fintype.card F))
    {A B : GeneralLinearGroup (Fin 3) F} (h : AreProjectivelyEquivalentCurve A B) :
    IsHermitianCurve hq A ↔ IsHermitianCurve hq B := by
  suffices ∀ {X Y : GeneralLinearGroup (Fin 3) F},
      AreProjectivelyEquivalentCurve X Y → IsHermitianCurve hq X → IsHermitianCurve hq Y from
    ⟨this h, this h.symm⟩
  rintro X Y hXY ⟨c, hc⟩
  obtain ⟨T, lam, hY⟩ :=
    (areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq X Y).mpr hXY
  refine ⟨c * lam⁻¹, ?_⟩
  have hcongr := hc.sigmaCongruence (σ := (halfFrobenius hq).toRingHom)
    (halfFrobenius_involutive hq) T.1
  rw [Matrix.sigmaCongruence_smul_of_map_eq] at hcongr
  rwa [show ((c * lam⁻¹ : Fˣ) : F) • Y.1 =
      (c : F) • Matrix.sigmaCongruence (halfFrobenius hq) T.1 X.1 by
    rw [hY, Units.val_mul, smul_smul, mul_assoc, lam.inv_mul, mul_one]]
end PointsAndCongruence

/-! ### 4. Tangent Lines, Residual Map, Inflexions, and Mirror Duality -/

section TangentAndInflexions
variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private lemma exists_smul_of_dotProduct_eq_zero {K : Type*} [Field K]
    {a b u w : Fin 3 → K} (ha : a ≠ 0) (hu : u ≠ 0)
    (hau : a ⬝ᵥ u = 0) (haw : a ⬝ᵥ w = 0) (hbu : b ⬝ᵥ u = 0) (hbw : b ⬝ᵥ w = 0) :
    (∃ c : K, w = c • u) ∨ (∃ c : K, b = c • a) := by
  let d : Fin 3 → K := ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]
  have hd0 : d 0 = u 1 * w 2 - u 2 * w 1 := rfl
  have hd1 : d 1 = u 2 * w 0 - u 0 * w 2 := rfl
  have hd2 : d 2 = u 0 * w 1 - u 1 * w 0 := rfl
  by_cases hd : d = 0
  · left; obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, u j₀ ≠ 0 := Function.ne_iff.mp hu
    refine ⟨w j₀ / u j₀, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]; rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hj₀]
    have h0 : u 1 * w 2 - u 2 * w 1 = 0 := hd0.symm.trans (congrFun hd 0)
    have h1 : u 2 * w 0 - u 0 * w 2 = 0 := hd1.symm.trans (congrFun hd 1)
    have h2 : u 0 * w 1 - u 1 * w 0 = 0 := hd2.symm.trans (congrFun hd 2)
    fin_cases i <;> fin_cases j₀
    · ring
    · change w 1 * u 0 = w 0 * u 1; linear_combination h2
    · change w 2 * u 0 = w 0 * u 2; linear_combination -h1
    · change w 0 * u 1 = w 1 * u 0; linear_combination -h2
    · ring
    · change w 2 * u 1 = w 1 * u 2; linear_combination h0
    · change w 0 * u 2 = w 2 * u 0; linear_combination h1
    · change w 1 * u 2 = w 2 * u 1; linear_combination -h0
    · ring
  · right
    have hortho {ξ : Fin 3 → K} (hξu : ξ ⬝ᵥ u = 0) (hξw : ξ ⬝ᵥ w = 0) (i k : Fin 3) :
        ξ i * d k = ξ k * d i := by
      simp only [dotProduct, Fin.sum_univ_three] at hξu hξw
      fin_cases i <;> fin_cases k
      · rfl
      · change ξ 0 * d 1 = ξ 1 * d 0; rw [hd0, hd1]; linear_combination -w 2 * hξu + u 2 * hξw
      · change ξ 0 * d 2 = ξ 2 * d 0; rw [hd0, hd2]; linear_combination w 1 * hξu - u 1 * hξw
      · change ξ 1 * d 0 = ξ 0 * d 1; rw [hd0, hd1]; linear_combination w 2 * hξu - u 2 * hξw
      · rfl
      · change ξ 1 * d 2 = ξ 2 * d 1; rw [hd1, hd2]; linear_combination -w 0 * hξu + u 0 * hξw
      · change ξ 2 * d 0 = ξ 0 * d 2; rw [hd0, hd2]; linear_combination -w 1 * hξu + u 1 * hξw
      · change ξ 2 * d 1 = ξ 1 * d 2; rw [hd1, hd2]; linear_combination w 0 * hξu - u 0 * hξw
      · rfl
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, d k₀ ≠ 0 := Function.ne_iff.mp hd
    have hak₀ : a k₀ ≠ 0 := fun h0 ↦ ha (funext fun i ↦ mul_right_cancel₀ hk₀ <| by
      rw [hortho hau haw i k₀, h0, zero_mul, Pi.zero_apply, zero_mul])
    refine ⟨b k₀ / a k₀, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]; rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hak₀]
    exact mul_right_cancel₀ hk₀ (by
      calc b k₀ * a i * d k₀ = b k₀ * (a i * d k₀) := by ring
        _ = b k₀ * (a k₀ * d i) := by rw [hortho hau haw i k₀]
        _ = a k₀ * (b k₀ * d i) := by ring
        _ = a k₀ * (b i * d k₀) := by rw [← hortho hbu hbw i k₀]
        _ = b i * a k₀ * d k₀ := by ring)

private lemma exists_smul_of_pow_sqrtCard_eq_smul {K : Type*} [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) {u w : Fin 3 → K} (hu : u ≠ 0) {c : K}
    (hpow : ∀ k : Fin 3, w k ^ sqrtCard F = c * u k ^ sqrtCard F) : ∃ d : K, w = d • u := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, u j₀ ≠ 0 := Function.ne_iff.mp hu
  refine ⟨w j₀ / u j₀, funext fun i ↦ ?_⟩
  have hrel : (w i * u j₀ - w j₀ * u i) ^ sqrtCard F = 0 := by
    have hadd := add_pow_sqrtCard_of_algebra hq (w i * u j₀ - w j₀ * u i) (w j₀ * u i)
    rw [sub_add_cancel, mul_pow, mul_pow, hpow i, hpow j₀] at hadd; linear_combination -hadd
  have hzero : w i * u j₀ - w j₀ * u i = 0 := (pow_eq_zero_iff (sqrtCard_ne_zero hq)).mp hrel
  simp only [Pi.smul_apply, smul_eq_mul]; rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hj₀]
  linear_combination -hzero

/-- The tangent covector `(A_Kᵀ *ᵥ u^{(√q)})_j = ∑ i, A_{i,j} u_i^{√q}` at `u : Fin 3 → K`. -/
def tangentCovec (K : Type*) [Field K] [Algebra F K] (A : GeneralLinearGroup (Fin 3) F)
    (u : Fin 3 → K) : Fin 3 → K :=
  fun j ↦ ∑ i : Fin 3, algebraMap F K (A.1 i j) * u i ^ sqrtCard F
theorem tangentCovec_def (K : Type*) [Field K] [Algebra F K] (A : GeneralLinearGroup (Fin 3) F)
    (u : Fin 3 → K) :
    tangentCovec K A u = fun j ↦ ∑ i : Fin 3, algebraMap F K (A.1 i j) * u i ^ sqrtCard F := by
  rfl
@[simp, grind =] theorem tangentCovec_apply (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) (j : Fin 3) :
    tangentCovec K A u j = ∑ i : Fin 3, algebraMap F K (A.1 i j) * u i ^ sqrtCard F := by rfl
theorem tangentCovec_eq_transpose_mulVec (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) :
    tangentCovec K A u = (A.1.map (algebraMap F K))ᵀ *ᵥ (fun i ↦ u i ^ sqrtCard F) := by
  ext j; simp [tangentCovec_apply, Matrix.mulVec, dotProduct]
theorem tangentCovec_smul (K : Type*) [Field K] [Algebra F K] (A : GeneralLinearGroup (Fin 3) F)
    (c : K) (u : Fin 3 → K) :
    tangentCovec K A (c • u) = c ^ sqrtCard F • tangentCovec K A u := by
  ext j; simp only [tangentCovec_apply, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem tangentCovec_dotProduct (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) (u w : Fin 3 → K) :
    tangentCovec K A u ⬝ᵥ w =
      ∑ i : Fin 3, ∑ j : Fin 3, algebraMap F K (A.1 i j) * u i ^ sqrtCard F * w j := by
  simp only [dotProduct, tangentCovec_apply, Finset.sum_mul]; exact Finset.sum_comm
@[simp] theorem tangentCovec_dotProduct_self (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) :
    tangentCovec K A u ⬝ᵥ u = MvPolynomial.aeval u (curvePoly A.1) := by
  rw [tangentCovec_dotProduct, aeval_curvePoly]
theorem tangentCovec_ne_zero (K : Type*) [Field K] [Algebra F K] (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {u : Fin 3 → K} (hu : u ≠ 0) : tangentCovec K A u ≠ 0 := by
  rw [tangentCovec_eq_transpose_mulVec]
  refine gl_transpose_mulVec_ne_zero A fun h0 ↦ hu (funext fun i ↦ ?_)
  exact (pow_eq_zero_iff (sqrtCard_ne_zero hq)).mp (congrFun h0 i)

/-- The projective tangent line `𝓛_P(C_A) ⊆ ℙ²(K)` to `C_A` at `P ∈ ℙ²(K)`. -/
def tangentLine (K : Type*) [Field K] [Algebra F K] (A : GeneralLinearGroup (Fin 3) F)
    (P : ℙ K (Fin 3 → K)) : Set (ℙ K (Fin 3 → K)) :=
  {Q | tangentCovec K A P.rep ⬝ᵥ Q.rep = 0}
theorem tangentLine_def (K : Type*) [Field K] [Algebra F K] (A : GeneralLinearGroup (Fin 3) F)
    (P : ℙ K (Fin 3 → K)) : tangentLine K A P = {Q | tangentCovec K A P.rep ⬝ᵥ Q.rep = 0} := by rfl
@[simp, grind =] theorem mem_tangentLine_mk_iff (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) {u w : Fin 3 → K} (hu : u ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk K w hw ∈ tangentLine K A (Projectivization.mk K u hu) ↔
      tangentCovec K A u ⬝ᵥ w = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K w hw
  rw [tangentLine_def, Set.mem_ofPred_eq, ← ha, ← hb, Units.smul_def, Units.smul_def,
    tangentCovec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero _ a.ne_zero) b.ne_zero)
theorem self_mem_tangentLine (K : Type*) [Field K] [Algebra F K] (A : GeneralLinearGroup (Fin 3) F)
    {P : ℙ K (Fin 3 → K)} (hP : P ∈ curvePoints K A) : P ∈ tangentLine K A P := by
  induction P using Projectivization.ind with | h u hu =>
  simpa [mem_tangentLine_mk_iff, mem_curvePoints_mk_iff] using hP

/-- Linear homogeneous polynomial defining the tangent line to `C_A` at `[u]`. -/
noncomputable def tangentLinePoly (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) : MvPolynomial (Fin 3) K :=
  ∑ j : Fin 3, MvPolynomial.C (tangentCovec K A u j) * MvPolynomial.X j
theorem tangentLinePoly_def (K : Type*) [Field K] [Algebra F K] (A : GeneralLinearGroup (Fin 3) F)
    (u : Fin 3 → K) :
    tangentLinePoly K A u =
      ∑ j : Fin 3, MvPolynomial.C (tangentCovec K A u j) * MvPolynomial.X j := by rfl
@[simp, grind =] theorem aeval_tangentLinePoly (K : Type*) [Field K] [Algebra F K]
    {R : Type*} [CommSemiring R] [Algebra K R] (A : GeneralLinearGroup (Fin 3) F)
    (u : Fin 3 → K) (w : Fin 3 → R) :
    MvPolynomial.aeval w (tangentLinePoly K A u) =
      ∑ j : Fin 3, algebraMap K R (tangentCovec K A u j) * w j := by simp [tangentLinePoly_def]
@[simp] theorem eval_tangentLinePoly (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) (u w : Fin 3 → K) :
    MvPolynomial.eval w (tangentLinePoly K A u) = tangentCovec K A u ⬝ᵥ w := by
  simp [tangentLinePoly_def, dotProduct]
theorem isHomogeneous_tangentLinePoly (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) :
    (tangentLinePoly K A u).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
    (MvPolynomial.isHomogeneous_X K j).C_mul (tangentCovec K A u j)
theorem projectiveZeroSet_tangentLinePoly (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) {u : Fin 3 → K} (hu : u ≠ 0) :
    (tangentLinePoly K A u).projectiveZeroSet K = tangentLine K A (Projectivization.mk K u hu) := by
  ext Q; induction Q using Projectivization.ind with | h w hw =>
  rw [(isHomogeneous_tangentLinePoly K A u).mem_projectiveZeroSet_mk_iff hw,
    mem_tangentLine_mk_iff, aeval_tangentLinePoly]; simp [dotProduct]

theorem aeval_smul_add_smul_curvePoly_of_mem_tangentLine (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) {u w : Fin 3 → K}
    (hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0) (htan : tangentCovec K A u ⬝ᵥ w = 0)
    (s t : K) :
    MvPolynomial.aeval (s • u + t • w) (curvePoly A.1) =
      t ^ sqrtCard F * ((tangentCovec K A w ⬝ᵥ u) * s +
        MvPolynomial.aeval w (curvePoly A.1) * t) := by
  have hexp : MvPolynomial.aeval (s • u + t • w) (curvePoly A.1) =
      s ^ (sqrtCard F + 1) * MvPolynomial.aeval u (curvePoly A.1) +
      s ^ sqrtCard F * t * (tangentCovec K A u ⬝ᵥ w) +
      s * t ^ sqrtCard F * (tangentCovec K A w ⬝ᵥ u) +
      t ^ (sqrtCard F + 1) * MvPolynomial.aeval w (curvePoly A.1) := by
    rw [tangentCovec_dotProduct, tangentCovec_dotProduct]
    simp only [aeval_curvePoly, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_pow_sqrtCard_of_algebra hq, mul_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [pow_succ]; ring
  rw [hexp, hu0, htan]; simp only [pow_succ]; ring

/-- Univariate restriction `g(T) = F_A(u + T w) ∈ K[X]` of `curvePoly A.1` to `T ↦ u + T • w`. -/
noncomputable def lineRestrictionPoly (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) (u w : Fin 3 → K) : K[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X)
    ((curvePoly A.1).map (algebraMap F K))
theorem lineRestrictionPoly_def (K : Type*) [Field K] [Algebra F K]
    (A : GeneralLinearGroup (Fin 3) F) (u w : Fin 3 → K) :
    lineRestrictionPoly K A u w =
      MvPolynomial.aeval (fun i ↦ Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X)
        ((curvePoly A.1).map (algebraMap F K)) := by rfl

theorem lineRestrictionPoly_eq (K : Type*) [Field K] [Algebra F K] (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (u w : Fin 3 → K) :
    lineRestrictionPoly K A u w =
      Polynomial.C (MvPolynomial.aeval u (curvePoly A.1)) +
      Polynomial.C (tangentCovec K A u ⬝ᵥ w) * Polynomial.X +
      Polynomial.C (tangentCovec K A w ⬝ᵥ u) * Polynomial.X ^ sqrtCard F +
      Polynomial.C (MvPolynomial.aeval w (curvePoly A.1)) * Polynomial.X ^ (sqrtCard F + 1) := by
  obtain ⟨m, _, hp, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  have : CharP K (ringChar F) := charP_of_algebra (F := F)
  have : ExpChar K[X] (ringChar F) := ExpChar.prime hp
  have hpow (i : Fin 3) :
      (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X : K[X]) ^ sqrtCard F =
        Polynomial.C (u i ^ sqrtCard F) +
          Polynomial.C (w i ^ sqrtCard F) * Polynomial.X ^ sqrtCard F := by
    rw [hsqrt, add_pow_expChar_pow, ← hsqrt, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
  rw [lineRestrictionPoly_def, tangentCovec_dotProduct, tangentCovec_dotProduct,
    aeval_curvePoly, aeval_curvePoly, curvePoly_def]
  simp_rw [map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.aeval_C, Polynomial.algebraMap_eq, MvPolynomial.aeval_X, hpow]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [← Polynomial.C_pow, pow_succ]; ring

theorem lineRestrictionPoly_eq_of_mem_tangentLine (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) {u w : Fin 3 → K}
    (hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0) (htan : tangentCovec K A u ⬝ᵥ w = 0) :
    lineRestrictionPoly K A u w =
      Polynomial.X ^ sqrtCard F *
        (Polynomial.C (tangentCovec K A w ⬝ᵥ u) +
          Polynomial.C (MvPolynomial.aeval w (curvePoly A.1)) * Polynomial.X) := by
  rw [lineRestrictionPoly_eq K hq A u w, hu0, htan, map_zero, zero_mul, zero_add, zero_add,
    pow_succ]; ring

theorem exists_smul_of_tangentCovec_dotProduct_eq_zero (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) {u w : Fin 3 → K}
    (hu : u ≠ 0) (hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0)
    (htan_uw : tangentCovec K A u ⬝ᵥ w = 0) (htan_wu : tangentCovec K A w ⬝ᵥ u = 0)
    (hw0 : MvPolynomial.aeval w (curvePoly A.1) = 0) : ∃ c : K, w = c • u := by
  have hau : tangentCovec K A u ⬝ᵥ u = 0 := by rwa [tangentCovec_dotProduct_self]
  have hbw : tangentCovec K A w ⬝ᵥ w = 0 := by rwa [tangentCovec_dotProduct_self]
  rcases exists_smul_of_dotProduct_eq_zero (tangentCovec_ne_zero K hq A hu) hu hau htan_uw htan_wu
      hbw with h | ⟨c, hc⟩
  · exact h
  · have hdiff : (fun i ↦ w i ^ sqrtCard F - c * u i ^ sqrtCard F) = 0 :=
      by_contra fun hne ↦ gl_transpose_mulVec_ne_zero A hne <| funext fun j ↦ by
        have hcj := congrFun hc j
        simp only [tangentCovec_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hcj
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
          Pi.zero_apply, mul_sub, Finset.sum_sub_distrib, hcj]
        rw [show (∑ x : Fin 3, algebraMap F K (A.1 x j) * (c * u x ^ sqrtCard F)) =
            ∑ x : Fin 3, c * (algebraMap F K (A.1 x j) * u x ^ sqrtCard F) from
          Finset.sum_congr rfl fun _ _ ↦ by ring, sub_self]
    exact exists_smul_of_pow_sqrtCard_eq_smul hq hu fun k ↦ sub_eq_zero.mp (congrFun hdiff k)

/-- A point `P ∈ C_A(K)` is an inflexion when `P` is the unique point of `C_A(K)` on its tangent
line `𝓛_P(C_A)`. -/
def IsInflexion (K : Type*) [Field K] [Algebra F K] (A : GeneralLinearGroup (Fin 3) F)
    (P : ℙ K (Fin 3 → K)) : Prop :=
  P ∈ curvePoints K A ∧ ∀ Q ∈ tangentLine K A P, Q ∈ curvePoints K A → Q = P
theorem isInflexion_def (K : Type*) [Field K] [Algebra F K] (A : GeneralLinearGroup (Fin 3) F)
    (P : ℙ K (Fin 3 → K)) :
    IsInflexion K A P =
      (P ∈ curvePoints K A ∧ ∀ Q ∈ tangentLine K A P, Q ∈ curvePoints K A → Q = P) := by rfl
@[simp, grind =] theorem isInflexion_iff (K : Type*) [Field K] [Algebra F K]
    {A : GeneralLinearGroup (Fin 3) F} {P : ℙ K (Fin 3 → K)} :
    IsInflexion K A P ↔
      P ∈ curvePoints K A ∧ ∀ Q ∈ tangentLine K A P, Q ∈ curvePoints K A → Q = P := by rfl

theorem isInflexion_iff_forall_tangentCovec_dotProduct_eq_zero (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {u : Fin 3 → K} (hu : u ≠ 0) :
    IsInflexion K A (Projectivization.mk K u hu) ↔
      Projectivization.mk K u hu ∈ curvePoints K A ∧
        ∀ w : Fin 3 → K, tangentCovec K A u ⬝ᵥ w = 0 → tangentCovec K A w ⬝ᵥ u = 0 := by
  constructor
  · rintro ⟨hP, huniq⟩; refine ⟨hP, fun w htan ↦ ?_⟩; by_contra hc₀
    have hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0 := (mem_curvePoints_mk_iff K A hu).mp hP
    let s : K := -MvPolynomial.aeval w (curvePoly A.1)
    let t : K := tangentCovec K A w ⬝ᵥ u
    let v : Fin 3 → K := s • u + t • w
    have hw_not_smul : ¬ ∃ c : K, w = c • u := by
      rintro ⟨c, rfl⟩
      rw [tangentCovec_smul, smul_dotProduct, smul_eq_mul, tangentCovec_dotProduct_self, hu0,
        mul_zero] at hc₀; exact hc₀ rfl
    have hv_ne : v ≠ 0 := fun hv0 ↦ hw_not_smul ⟨-s / t, funext fun i ↦ by
      have hvi : s * u i + t * w i = 0 := by simpa [v] using congrFun hv0 i
      simp only [Pi.smul_apply, smul_eq_mul]; rw [div_mul_eq_mul_div, eq_div_iff hc₀]
      linear_combination hvi⟩
    have hv_tan : Projectivization.mk K v hv_ne ∈ tangentLine K A (Projectivization.mk K u hu) := by
      rw [mem_tangentLine_mk_iff]
      simp [v, dotProduct_add, dotProduct_smul, tangentCovec_dotProduct_self, hu0, htan]
    have hv_curve : Projectivization.mk K v hv_ne ∈ curvePoints K A := by
      rw [mem_curvePoints_mk_iff, aeval_smul_add_smul_curvePoly_of_mem_tangentLine K hq A hu0 htan]
      dsimp [s, t]; ring
    obtain ⟨lam, hlam⟩ :=
      (Projectivization.mk_eq_mk_iff' K v u hv_ne hu).mp (huniq _ hv_tan hv_curve)
    exact hw_not_smul ⟨(lam - s) / t, funext fun i ↦ by
      have hi : lam * u i = s * u i + t * w i := by simpa [v] using congrFun hlam i
      simp only [Pi.smul_apply, smul_eq_mul]; rw [div_mul_eq_mul_div, eq_div_iff hc₀]
      linear_combination -hi⟩
  · rintro ⟨hP, hall⟩; refine ⟨hP, fun Q hQtan hQcurve ↦ ?_⟩
    induction Q using Projectivization.ind with | h w hw =>
    obtain ⟨c, hc⟩ := exists_smul_of_tangentCovec_dotProduct_eq_zero K hq A hu
      ((mem_curvePoints_mk_iff K A hu).mp hP) ((mem_tangentLine_mk_iff K A hu hw).mp hQtan)
      (hall w ((mem_tangentLine_mk_iff K A hu hw).mp hQtan))
      ((mem_curvePoints_mk_iff K A hw).mp hQcurve)
    exact (Projectivization.mk_eq_mk_iff' K w u hw hu).mpr ⟨c, hc.symm⟩

/-- Matrix `U_A = A⁻¹ A^* ∈ GL(3, F)` governing the residual tangent intersection map `φ_A`. -/
def tangentMatrix (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    GeneralLinearGroup (Fin 3) F := A⁻¹ * mirrorMatrix hq A
theorem tangentMatrix_def (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    tangentMatrix hq A = A⁻¹ * mirrorMatrix hq A := by rfl
@[simp, grind =] theorem val_tangentMatrix (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    (tangentMatrix hq A).1 = A⁻¹.1 * A.1.sigmaConjTranspose (halfFrobenius hq) := by rfl
@[simp] theorem tangentMatrix_mirrorMatrix (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    tangentMatrix hq (mirrorMatrix hq A) = (tangentMatrix hq A)⁻¹ := by
  rw [tangentMatrix_def, tangentMatrix_def, mirrorMatrix_mirrorMatrix, mul_inv_rev, inv_inv]

/-- Representative vector `(A⁻¹ A^*)_K *ᵥ u^{(q)}` for the residual tangent map `φ_A`. -/
def tangentResidualVec (K : Type*) [Field K] [Algebra F K] (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) : Fin 3 → K :=
  ((tangentMatrix hq A).1.map (algebraMap F K)) *ᵥ (fun i ↦ u i ^ Fintype.card F)
theorem tangentResidualVec_def (K : Type*) [Field K] [Algebra F K] (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) :
    tangentResidualVec K hq A u =
      ((tangentMatrix hq A).1.map (algebraMap F K)) *ᵥ (fun i ↦ u i ^ Fintype.card F) := by rfl
@[simp, grind =] theorem tangentResidualVec_apply (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K)
    (i : Fin 3) :
    tangentResidualVec K hq A u i =
      (((tangentMatrix hq A).1.map (algebraMap F K)) *ᵥ (fun j ↦ u j ^ Fintype.card F)) i := by
  rfl
theorem tangentResidualVec_ne_zero (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {u : Fin 3 → K} (hu : u ≠ 0) : tangentResidualVec K hq A u ≠ 0 :=
  gl_mulVec_ne_zero (tangentMatrix hq A) fun h0 ↦
    hu (funext fun i ↦ (pow_eq_zero_iff Fintype.card_ne_zero).mp (congrFun h0 i))
theorem tangentResidualVec_smul (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (c : K) (u : Fin 3 → K) :
    tangentResidualVec K hq A (c • u) = c ^ Fintype.card F • tangentResidualVec K hq A u := by
  rw [tangentResidualVec_def, tangentResidualVec_def, ← Matrix.mulVec_smul]
  congr 1; ext i; simp [mul_pow]

private lemma mulVec_tangentResidualVec (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) :
    (A.1.map (algebraMap F K)) *ᵥ tangentResidualVec K hq A u =
      fun i ↦ (tangentCovec K A u i) ^ sqrtCard F := by
  have hmul : (A.1.map (algebraMap F K)) * ((tangentMatrix hq A).1.map (algebraMap F K)) =
      (mirrorMatrix hq A).1.map (algebraMap F K) := by
    rw [← Matrix.map_mul, val_tangentMatrix, ← Matrix.mul_assoc, show A.1 * A⁻¹.1 = 1 from by simp,
      Matrix.one_mul, val_mirrorMatrix]
  rw [tangentResidualVec_def, Matrix.mulVec_mulVec, hmul]; ext i
  rw [tangentCovec_apply, sum_pow_sqrtCard_of_algebra hq]
  simp only [Matrix.mulVec, dotProduct, val_mirrorMatrix, Matrix.map_apply,
    Matrix.sigmaConjTranspose_apply, halfFrobenius_apply, map_pow, mul_pow,
    ← pow_mul, sqrtCard_mul_sqrtCard hq]

theorem tangentCovec_dotProduct_tangentResidualVec (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (u w : Fin 3 → K) :
    tangentCovec K A w ⬝ᵥ tangentResidualVec K hq A u =
      (tangentCovec K A u ⬝ᵥ w) ^ sqrtCard F := by
  have hadj : tangentCovec K A w ⬝ᵥ tangentResidualVec K hq A u =
      (fun i ↦ w i ^ sqrtCard F) ⬝ᵥ
        ((A.1.map (algebraMap F K)) *ᵥ tangentResidualVec K hq A u) := by
    rw [tangentCovec_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hadj, mulVec_tangentResidualVec K hq A u, dotProduct, dotProduct,
    sum_pow_sqrtCard_of_algebra hq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, mul_comm]

theorem tangentCovec_self_dotProduct_tangentResidualVec (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) :
    tangentCovec K A u ⬝ᵥ tangentResidualVec K hq A u =
      (MvPolynomial.aeval u (curvePoly A.1)) ^ sqrtCard F := by
  rw [tangentCovec_dotProduct_tangentResidualVec, tangentCovec_dotProduct_self]

theorem aeval_tangentResidualVec_curvePoly (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → K) :
    MvPolynomial.aeval (tangentResidualVec K hq A u) (curvePoly A.1) =
      (MvPolynomial.aeval u (curvePoly A.1)) ^ Fintype.card F := by
  rw [← tangentCovec_dotProduct_self, tangentCovec_dotProduct_tangentResidualVec,
    tangentCovec_self_dotProduct_tangentResidualVec, ← pow_mul, sqrtCard_mul_sqrtCard hq]

/-- Projective residual-tangent map `φ_A : ℙ²(K) → ℙ²(K)` sending `[u]` to `[(A⁻¹ A^*) u^{(q)}]`. -/
def tangentResidualMap (K : Type*) [Field K] [Algebra F K] (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) : ℙ K (Fin 3 → K) → ℙ K (Fin 3 → K) :=
  Projectivization.lift
    (fun u ↦ Projectivization.mk K (tangentResidualVec K hq A u.1)
      (tangentResidualVec_ne_zero K hq A u.2))
    (fun _ b t hab ↦ (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      ⟨t ^ Fintype.card F, by rw [hab, tangentResidualVec_smul]⟩)
theorem tangentResidualMap_def (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (P : ℙ K (Fin 3 → K)) :
    tangentResidualMap K hq A P =
      Projectivization.lift
        (fun u ↦ Projectivization.mk K (tangentResidualVec K hq A u.1)
          (tangentResidualVec_ne_zero K hq A u.2))
        (fun _ b t hab ↦ (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
          ⟨t ^ Fintype.card F, by rw [hab, tangentResidualVec_smul]⟩) P := by rfl
@[simp, grind =] theorem tangentResidualMap_mk (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) {u : Fin 3 → K}
    (hu : u ≠ 0) :
    tangentResidualMap K hq A (Projectivization.mk K u hu) =
      Projectivization.mk K (tangentResidualVec K hq A u)
        (tangentResidualVec_ne_zero K hq A hu) := by rfl

theorem tangentResidualMap_mem_curvePoints (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {P : ℙ K (Fin 3 → K)} (hP : P ∈ curvePoints K A) :
    tangentResidualMap K hq A P ∈ curvePoints K A := by
  induction P using Projectivization.ind with | h u hu =>
  rw [mem_curvePoints_mk_iff] at hP
  rw [tangentResidualMap_mk, mem_curvePoints_mk_iff, aeval_tangentResidualVec_curvePoly, hP,
    zero_pow Fintype.card_ne_zero]
theorem tangentResidualMap_mem_tangentLine (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {P : ℙ K (Fin 3 → K)} (hP : P ∈ curvePoints K A) :
    tangentResidualMap K hq A P ∈ tangentLine K A P := by
  induction P using Projectivization.ind with | h u hu =>
  rw [mem_curvePoints_mk_iff] at hP
  rw [tangentResidualMap_mk, mem_tangentLine_mk_iff,
    tangentCovec_self_dotProduct_tangentResidualVec, hP, zero_pow (sqrtCard_ne_zero hq)]

theorem curvePoints_inter_tangentLine_eq (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {P : ℙ K (Fin 3 → K)} (hP : P ∈ curvePoints K A) :
    curvePoints K A ∩ tangentLine K A P = {P, tangentResidualMap K hq A P} := by
  ext Q; refine ⟨fun ⟨hQcurve, hQtan⟩ ↦ ?_, ?_⟩
  · induction P using Projectivization.ind with | h u hu =>
    induction Q using Projectivization.ind with | h w hw =>
    let v := tangentResidualVec K hq A u
    have hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0 := (mem_curvePoints_mk_iff K A hu).mp hP
    have hw0 : MvPolynomial.aeval w (curvePoly A.1) = 0 :=
      (mem_curvePoints_mk_iff K A hw).mp hQcurve
    have haw : tangentCovec K A u ⬝ᵥ w = 0 := (mem_tangentLine_mk_iff K A hu hw).mp hQtan
    have hav : tangentCovec K A u ⬝ᵥ v = 0 := by
      rw [tangentCovec_self_dotProduct_tangentResidualVec, hu0, zero_pow (sqrtCard_ne_zero hq)]
    have hbw : tangentCovec K A w ⬝ᵥ w = 0 := by rwa [tangentCovec_dotProduct_self]
    have hbv : tangentCovec K A w ⬝ᵥ v = 0 := by
      rw [tangentCovec_dotProduct_tangentResidualVec, haw, zero_pow (sqrtCard_ne_zero hq)]
    rcases exists_smul_of_dotProduct_eq_zero (tangentCovec_ne_zero K hq A hu) hw
        haw hav hbw hbv with ⟨c, hvc⟩ | ⟨c, hbc⟩
    · right; rw [Set.mem_singleton_iff, tangentResidualMap_mk]
      exact ((Projectivization.mk_eq_mk_iff' K v w _ hw).mpr ⟨c, hvc.symm⟩).symm
    · left
      have hwu : tangentCovec K A w ⬝ᵥ u = 0 := by
        rw [hbc, smul_dotProduct, smul_eq_mul, tangentCovec_dotProduct_self, hu0, mul_zero]
      obtain ⟨d, hd⟩ := exists_smul_of_tangentCovec_dotProduct_eq_zero K hq A hu hu0 haw hwu hw0
      exact (Projectivization.mk_eq_mk_iff' K w u hw hu).mpr ⟨d, hd.symm⟩
  · rintro (rfl | rfl)
    · exact ⟨hP, self_mem_tangentLine K A hP⟩
    · exact ⟨tangentResidualMap_mem_curvePoints K hq A hP,
        tangentResidualMap_mem_tangentLine K hq A hP⟩

theorem isInflexion_iff_tangentResidualMap_eq_self (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {P : ℙ K (Fin 3 → K)} (hP : P ∈ curvePoints K A) :
    IsInflexion K A P ↔ tangentResidualMap K hq A P = P :=
  ⟨fun ⟨_, huniq⟩ ↦ huniq _ (tangentResidualMap_mem_tangentLine K hq A hP)
      (tangentResidualMap_mem_curvePoints K hq A hP),
    fun heq ↦ ⟨hP, fun Q hQtan hQcurve ↦ by
      have hmem : Q ∈ curvePoints K A ∩ tangentLine K A P := ⟨hQcurve, hQtan⟩
      rwa [curvePoints_inter_tangentLine_eq K hq A hP, heq, Set.pair_eq_singleton] at hmem⟩⟩

theorem lineRestrictionPoly_ne_zero (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {u w : Fin 3 → K} (hu : u ≠ 0) (hw : w ≠ 0)
    (hP : Projectivization.mk K u hu ∈ curvePoints K A)
    (hQ : Projectivization.mk K w hw ∈ tangentLine K A (Projectivization.mk K u hu))
    (hne : Projectivization.mk K w hw ≠ Projectivization.mk K u hu) :
    lineRestrictionPoly K A u w ≠ 0 := by
  have hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0 := (mem_curvePoints_mk_iff K A hu).mp hP
  have htan : tangentCovec K A u ⬝ᵥ w = 0 := (mem_tangentLine_mk_iff K A hu hw).mp hQ
  rw [lineRestrictionPoly_eq_of_mem_tangentLine K hq A hu0 htan]
  refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) fun hlin ↦ hne ?_
  have hc₀ : tangentCovec K A w ⬝ᵥ u = 0 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, add_zero, Polynomial.eval_zero] using congrArg (Polynomial.eval 0) hlin
  have hc₁ : MvPolynomial.aeval w (curvePoly A.1) = 0 := by
    simpa only [hc₀, map_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one, Polynomial.eval_zero] using congrArg (Polynomial.eval 1) hlin
  obtain ⟨c, hc⟩ := exists_smul_of_tangentCovec_dotProduct_eq_zero K hq A hu hu0 htan hc₀ hc₁
  exact (Projectivization.mk_eq_mk_iff' K w u hw hu).mpr ⟨c, hc.symm⟩

private lemma tangentCovec_dotProduct_eq_zero_iff_isInflexion (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {u w : Fin 3 → K} (hu : u ≠ 0) (hw : w ≠ 0)
    (hP : Projectivization.mk K u hu ∈ curvePoints K A)
    (hQ : Projectivization.mk K w hw ∈ tangentLine K A (Projectivization.mk K u hu))
    (hne : Projectivization.mk K w hw ≠ Projectivization.mk K u hu) :
    tangentCovec K A w ⬝ᵥ u = 0 ↔ IsInflexion K A (Projectivization.mk K u hu) := by
  have hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0 := (mem_curvePoints_mk_iff K A hu).mp hP
  have htan : tangentCovec K A u ⬝ᵥ w = 0 := (mem_tangentLine_mk_iff K A hu hw).mp hQ
  refine ⟨fun hc₀ ↦ ?_, fun hinf ↦
    ((isInflexion_iff_forall_tangentCovec_dotProduct_eq_zero K hq A hu).mp hinf).2 w htan⟩
  rw [isInflexion_iff_tangentResidualMap_eq_self K hq A hP, tangentResidualMap_mk]
  let ar : Fin 3 → K := fun i ↦ (tangentCovec K A u i) ^ sqrtCard F
  let z : Fin 3 → K := (A.1.map (algebraMap F K)) *ᵥ u
  let ur : Fin 3 → K := fun i ↦ u i ^ sqrtCard F
  let wr : Fin 3 → K := fun i ↦ w i ^ sqrtCard F
  have har : ar ≠ 0 := fun h0 ↦ tangentCovec_ne_zero K hq A hu (funext fun i ↦
    (pow_eq_zero_iff (sqrtCard_ne_zero hq)).mp (congrFun h0 i))
  have hur : ur ≠ 0 := fun h0 ↦ hu (funext fun i ↦
    (pow_eq_zero_iff (sqrtCard_ne_zero hq)).mp (congrFun h0 i))
  have hpowdot (x : Fin 3 → K) : ar ⬝ᵥ (fun i ↦ x i ^ sqrtCard F) =
      (tangentCovec K A u ⬝ᵥ x) ^ sqrtCard F := by
    simp only [ar, dotProduct, ← mul_pow, sum_pow_sqrtCard_of_algebra hq]
  have hzdot (x : Fin 3 → K) : z ⬝ᵥ (fun i ↦ x i ^ sqrtCard F) = tangentCovec K A x ⬝ᵥ u := by
    rw [tangentCovec_dotProduct]; simp only [z, dotProduct, Matrix.mulVec, Matrix.map_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have har_u : ar ⬝ᵥ ur = 0 := by
    rw [hpowdot u, tangentCovec_dotProduct_self, hu0, zero_pow (sqrtCard_ne_zero hq)]
  have har_w : ar ⬝ᵥ wr = 0 := by rw [hpowdot w, htan, zero_pow (sqrtCard_ne_zero hq)]
  have hz_u : z ⬝ᵥ ur = 0 := by rw [hzdot u, tangentCovec_dotProduct_self, hu0]
  have hz_w : z ⬝ᵥ wr = 0 := by rw [hzdot w, hc₀]
  rcases exists_smul_of_dotProduct_eq_zero har hur har_u har_w hz_u hz_w with ⟨c, hwc⟩ | ⟨c, hzc⟩
  · obtain ⟨d, hd⟩ := exists_smul_of_pow_sqrtCard_eq_smul hq hu fun k ↦ congrFun hwc k
    exact absurd ((Projectivization.mk_eq_mk_iff' K w u hw hu).mpr ⟨d, hd.symm⟩) hne
  · have hvz : (A.1.map (algebraMap F K)) *ᵥ (u - c • tangentResidualVec K hq A u) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_tangentResidualVec K hq A u]
      exact sub_eq_zero.mpr hzc
    have huv : u = c • tangentResidualVec K hq A u :=
      sub_eq_zero.mp (by_contra fun h0 ↦ gl_mulVec_ne_zero A h0 hvz)
    exact ((Projectivization.mk_eq_mk_iff' K u _ hu _).mpr ⟨c, huv.symm⟩).symm

theorem rootMultiplicity_lineRestrictionPoly_eq_sqrtCard_add_one_iff
    (K : Type*) [Field K] [Algebra F K] (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {u w : Fin 3 → K} (hu : u ≠ 0) (hw : w ≠ 0)
    (hP : Projectivization.mk K u hu ∈ curvePoints K A)
    (hQ : Projectivization.mk K w hw ∈ tangentLine K A (Projectivization.mk K u hu))
    (hne : Projectivization.mk K w hw ≠ Projectivization.mk K u hu) :
    Polynomial.rootMultiplicity 0 (lineRestrictionPoly K A u w) = sqrtCard F + 1 ↔
      IsInflexion K A (Projectivization.mk K u hu) := by
  rw [← tangentCovec_dotProduct_eq_zero_iff_isInflexion K hq A hu hw hP hQ hne]
  have hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0 := (mem_curvePoints_mk_iff K A hu).mp hP
  have htan : tangentCovec K A u ⬝ᵥ w = 0 := (mem_tangentLine_mk_iff K A hu hw).mp hQ
  have hfac := lineRestrictionPoly_eq_of_mem_tangentLine K hq A hu0 htan
  have hmul_ne := hfac ▸ lineRestrictionPoly_ne_zero K hq A hu hw hP hQ hne
  have hrmX : Polynomial.rootMultiplicity 0 (Polynomial.X ^ sqrtCard F : K[X]) = sqrtCard F := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) (sqrtCard F)
  rw [hfac, Polynomial.rootMultiplicity_mul hmul_ne, hrmX]
  by_cases hc₀ : tangentCovec K A w ⬝ᵥ u = 0
  · have hc₁ : MvPolynomial.aeval w (curvePoly A.1) ≠ 0 := fun hc₁ ↦ by
      obtain ⟨c, hc⟩ := exists_smul_of_tangentCovec_dotProduct_eq_zero K hq A hu hu0 htan hc₀ hc₁
      exact hne ((Projectivization.mk_eq_mk_iff' K w u hw hu).mpr ⟨c, hc.symm⟩)
    have hrm1 : Polynomial.rootMultiplicity 0 (Polynomial.X : K[X]) = 1 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : K))
    rw [hc₀, map_zero, zero_add, Polynomial.rootMultiplicity_C_mul hc₁, hrm1]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hc₀)]
    exact ⟨by omega, fun h ↦ absurd h hc₀⟩

theorem rootMultiplicity_lineRestrictionPoly_eq_sqrtCard_of_not_isInflexion
    (K : Type*) [Field K] [Algebra F K] (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {u w : Fin 3 → K} (hu : u ≠ 0) (hw : w ≠ 0)
    (hP : Projectivization.mk K u hu ∈ curvePoints K A)
    (hQ : Projectivization.mk K w hw ∈ tangentLine K A (Projectivization.mk K u hu))
    (hne : Projectivization.mk K w hw ≠ Projectivization.mk K u hu)
    (hnot : ¬ IsInflexion K A (Projectivization.mk K u hu)) :
    Polynomial.rootMultiplicity 0 (lineRestrictionPoly K A u w) = sqrtCard F := by
  have hfac := lineRestrictionPoly_eq_of_mem_tangentLine K hq A
    ((mem_curvePoints_mk_iff K A hu).mp hP) ((mem_tangentLine_mk_iff K A hu hw).mp hQ)
  have hmul_ne := hfac ▸ lineRestrictionPoly_ne_zero K hq A hu hw hP hQ hne
  have hc₀ : tangentCovec K A w ⬝ᵥ u ≠ 0 :=
    mt (tangentCovec_dotProduct_eq_zero_iff_isInflexion K hq A hu hw hP hQ hne).mp hnot
  have hrmX : Polynomial.rootMultiplicity 0 (Polynomial.X ^ sqrtCard F : K[X]) = sqrtCard F := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) (sqrtCard F)
  rw [hfac, Polynomial.rootMultiplicity_mul hmul_ne, hrmX,
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hc₀), add_zero]

theorem lineRestrictionPoly_tangentResidualVec_eq (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {u : Fin 3 → K} (hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0) :
    lineRestrictionPoly K A (tangentResidualVec K hq A u) u =
      Polynomial.C (tangentCovec K A (tangentResidualVec K hq A u) ⬝ᵥ u) * Polynomial.X := by
  rw [lineRestrictionPoly_eq K hq A (tangentResidualVec K hq A u) u,
    aeval_tangentResidualVec_curvePoly, tangentCovec_self_dotProduct_tangentResidualVec, hu0,
    zero_pow Fintype.card_ne_zero, zero_pow (sqrtCard_ne_zero hq)]; simp

theorem rootMultiplicity_lineRestrictionPoly_tangentResidualVec
    (K : Type*) [Field K] [Algebra F K] (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {u : Fin 3 → K} (hu : u ≠ 0)
    (hP : Projectivization.mk K u hu ∈ curvePoints K A)
    (hnot : ¬ IsInflexion K A (Projectivization.mk K u hu)) :
    Polynomial.rootMultiplicity 0
      (lineRestrictionPoly K A (tangentResidualVec K hq A u) u) = 1 := by
  have hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0 := (mem_curvePoints_mk_iff K A hu).mp hP
  rw [lineRestrictionPoly_tangentResidualVec_eq K hq A hu0]
  have hc : tangentCovec K A (tangentResidualVec K hq A u) ⬝ᵥ u ≠ 0 := fun hc0 ↦ hnot <| by
    rw [isInflexion_iff_tangentResidualMap_eq_self K hq A hP, tangentResidualMap_mk]
    have htan : tangentCovec K A u ⬝ᵥ tangentResidualVec K hq A u = 0 := by
      rw [tangentCovec_self_dotProduct_tangentResidualVec, hu0, zero_pow (sqrtCard_ne_zero hq)]
    have hv0 : MvPolynomial.aeval (tangentResidualVec K hq A u) (curvePoly A.1) = 0 := by
      rw [aeval_tangentResidualVec_curvePoly, hu0, zero_pow Fintype.card_ne_zero]
    obtain ⟨c, hc⟩ := exists_smul_of_tangentCovec_dotProduct_eq_zero K hq A hu hu0 htan hc0 hv0
    exact (Projectivization.mk_eq_mk_iff' K _ u _ hu).mpr ⟨c, hc.symm⟩
  rw [Polynomial.rootMultiplicity_C_mul hc]
  simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : K))

theorem tangentResidualVec_over_base (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → F) :
    tangentResidualVec F hq A u = (tangentMatrix hq A).1 *ᵥ u := by
  rw [tangentResidualVec_def]
  have hpow : (fun i ↦ u i ^ Fintype.card F) = u := funext fun i ↦ FiniteField.pow_card (u i)
  rw [hpow]; ext i; simp [Matrix.mulVec, dotProduct]
theorem tangentResidualMap_eq_generalLinearProjectivizationEquiv
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    tangentResidualMap F hq A P =
      MvPolynomial.generalLinearProjectivizationEquiv F (tangentMatrix hq A) P := by
  induction P using Projectivization.ind with | h u hu =>
  rw [tangentResidualMap_mk, MvPolynomial.generalLinearProjectivizationEquiv_mk]
  congr 1; rw [tangentResidualVec_over_base]; ext i; simp [Matrix.mulVec, dotProduct]
theorem tangentResidualMap_mapProjective (L : Type*) [Field L] [Algebra F L]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    tangentResidualMap L hq A (RingHom.mapProjective (algebraMap F L) P) =
      RingHom.mapProjective (algebraMap F L) (tangentResidualMap F hq A P) := by
  induction P using Projectivization.ind with | h u hu =>
  rw [RingHom.mapProjective_mk, tangentResidualMap_mk, tangentResidualMap_mk,
    RingHom.mapProjective_mk]
  congr 1; ext i
  simp [tangentResidualVec_def, Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_pow]

/-- Predicate that `P ∈ ℙ²(F)` is an `𝔽_q`-rational inflexion of `C_A`. -/
def IsRatInflexion (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) : Prop :=
  IsInflexion F A P
theorem isRatInflexion_def (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    IsRatInflexion A P = IsInflexion F A P := by rfl
@[simp, grind =] theorem isRatInflexion_iff {A : GeneralLinearGroup (Fin 3) F}
    {P : ℙ F (Fin 3 → F)} : IsRatInflexion A P ↔ IsInflexion F A P := by rfl
theorem isInflexion_mapProjective_iff (L : Type*) [Field L] [Algebra F L]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    IsInflexion L A (RingHom.mapProjective (algebraMap F L) P) ↔ IsRatInflexion A P := by
  by_cases hP : P ∈ curveRatPoints A
  · have hPL := (mapProjective_mem_curvePoints_iff L A P).mpr hP
    rw [isRatInflexion_iff, isInflexion_iff_tangentResidualMap_eq_self L hq A hPL,
      isInflexion_iff_tangentResidualMap_eq_self F hq A hP, tangentResidualMap_mapProjective,
      (RingHom.mapProjective_injective (algebraMap F L) (ι := Fin 3)).eq_iff]
  · exact ⟨fun h ↦ absurd ((mapProjective_mem_curvePoints_iff L A P).mp h.1) hP,
      fun h ↦ absurd h.1 hP⟩
theorem isRatInflexion_iff_exists_smul_tangentMatrix (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {u : Fin 3 → F} (hu : u ≠ 0)
    (hP : Projectivization.mk F u hu ∈ curveRatPoints A) :
    IsRatInflexion A (Projectivization.mk F u hu) ↔
      ∃ μ : Fˣ, (tangentMatrix hq A).1 *ᵥ u = (μ : F) • u := by
  rw [isRatInflexion_iff, isInflexion_iff_tangentResidualMap_eq_self F hq A hP,
    tangentResidualMap_mk, Projectivization.mk_eq_mk_iff]
  simp_rw [tangentResidualVec_over_base hq A u, Units.smul_def, eq_comm]

theorem eval_curvePoly_mirrorMatrix (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → F) :
    MvPolynomial.eval u (curvePoly (mirrorMatrix hq A).1) =
      (MvPolynomial.eval u (curvePoly A.1)) ^ sqrtCard F := by
  rw [eval_curvePoly, eval_curvePoly, sum_pow_sqrtCard_of_algebra hq]
  simp_rw [sum_pow_sqrtCard_of_algebra hq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [val_mirrorMatrix, Matrix.sigmaConjTranspose_apply, halfFrobenius_apply, mul_pow,
    pow_sqrtCard_pow_sqrtCard hq]; ring
@[simp] theorem curveRatPoints_mirrorMatrix (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    curveRatPoints (mirrorMatrix hq A) = curveRatPoints A := by
  ext P; induction P using Projectivization.ind with | h u hu =>
  rw [mem_curveRatPoints_mk_iff, mem_curveRatPoints_mk_iff, eval_curvePoly_mirrorMatrix,
    pow_eq_zero_iff (sqrtCard_ne_zero hq)]
theorem tangentCovec_mirrorMatrix_tangentResidualVec (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (u : Fin 3 → F) :
    tangentCovec F (mirrorMatrix hq A) (tangentResidualVec F hq A u) = tangentCovec F A u := by
  ext j
  have hstep : tangentCovec F (mirrorMatrix hq A) (tangentResidualVec F hq A u) j =
      ((A.1 *ᵥ tangentResidualVec F hq A u) j) ^ sqrtCard F := by
    rw [tangentCovec_apply, Matrix.mulVec, dotProduct, sum_pow_sqrtCard_of_algebra hq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [val_mirrorMatrix, Matrix.sigmaConjTranspose_apply, halfFrobenius_apply, mul_pow]
  have hmul : A.1 *ᵥ tangentResidualVec F hq A u =
      fun k ↦ (tangentCovec F A u k) ^ sqrtCard F := by
    simpa [Matrix.map_id] using mulVec_tangentResidualVec F hq A u
  rw [hstep, congrFun hmul j, pow_sqrtCard_pow_sqrtCard hq]
@[simp] theorem tangentResidualMap_mirrorMatrix_tangentResidualMap (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    tangentResidualMap F hq (mirrorMatrix hq A) (tangentResidualMap F hq A P) = P := by
  induction P using Projectivization.ind with | h u hu =>
  rw [tangentResidualMap_mk, tangentResidualMap_mk]; congr 1
  have hinv : ((tangentMatrix hq A)⁻¹).1 * (tangentMatrix hq A).1 = 1 :=
    congrArg Units.val (inv_mul_cancel (tangentMatrix hq A))
  rw [tangentResidualVec_over_base, tangentResidualVec_over_base, tangentMatrix_mirrorMatrix,
    Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
theorem tangentLine_mirrorMatrix_tangentResidualMap (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    tangentLine K (mirrorMatrix hq A)
      (RingHom.mapProjective (algebraMap F K) (tangentResidualMap F hq A P)) =
      tangentLine K A (RingHom.mapProjective (algebraMap F K) P) := by
  induction P using Projectivization.ind with | h u hu =>
  ext Q; induction Q using Projectivization.ind with | h w hw =>
  rw [tangentResidualMap_mk, RingHom.mapProjective_mk, RingHom.mapProjective_mk,
    mem_tangentLine_mk_iff, mem_tangentLine_mk_iff]
  have hcov (M : GeneralLinearGroup (Fin 3) F) (x : Fin 3 → F) :
      tangentCovec K M ((algebraMap F K) ∘ x) = (algebraMap F K) ∘ tangentCovec F M x := by
    ext j; simp [tangentCovec_apply, Function.comp_apply, map_sum, map_pow]
  rw [hcov (mirrorMatrix hq A) (tangentResidualVec F hq A u),
    tangentCovec_mirrorMatrix_tangentResidualVec hq A u, ← hcov A u]
theorem isRatInflexion_mirrorMatrix_iff (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    IsRatInflexion (mirrorMatrix hq A) P ↔ IsRatInflexion A P := by
  by_cases hP : P ∈ curveRatPoints A
  · have hPm : P ∈ curveRatPoints (mirrorMatrix hq A) := by rwa [curveRatPoints_mirrorMatrix]
    rw [isRatInflexion_iff, isRatInflexion_iff,
      isInflexion_iff_tangentResidualMap_eq_self F hq (mirrorMatrix hq A) hPm,
      isInflexion_iff_tangentResidualMap_eq_self F hq A hP]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hleft : tangentResidualMap F hq A (tangentResidualMap F hq (mirrorMatrix hq A) P) = P :=
        by simpa only [mirrorMatrix_mirrorMatrix] using
          tangentResidualMap_mirrorMatrix_tangentResidualMap hq (mirrorMatrix hq A) P
      exact (hleft.symm.trans (congrArg (tangentResidualMap F hq A) h)).symm
    · have h2 := congrArg (tangentResidualMap F hq (mirrorMatrix hq A)) h
      rw [tangentResidualMap_mirrorMatrix_tangentResidualMap hq A P] at h2; exact h2.symm
  · have hPm : P ∉ curveRatPoints (mirrorMatrix hq A) := by rwa [curveRatPoints_mirrorMatrix]
    exact ⟨fun h ↦ absurd h.1 hPm, fun h ↦ absurd h.1 hP⟩
theorem tangentLine_mirrorMatrix_eq_of_isRatInflexion (K : Type*) [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {P : ℙ F (Fin 3 → F)} (hP : IsRatInflexion A P) :
    tangentLine K (mirrorMatrix hq A) (RingHom.mapProjective (algebraMap F K) P) =
      tangentLine K A (RingHom.mapProjective (algebraMap F K) P) := by
  have hfix : tangentResidualMap F hq A P = P :=
    (isInflexion_iff_tangentResidualMap_eq_self F hq A hP.1).mp hP
  simpa [hfix] using tangentLine_mirrorMatrix_tangentResidualMap K hq A P
theorem not_isRatInflexion_mirrorMatrix_tangentResidualMap (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {P : ℙ F (Fin 3 → F)}
    (hP : P ∈ curveRatPoints A) (hnot : ¬ IsRatInflexion A P) :
    ¬ IsRatInflexion (mirrorMatrix hq A) (tangentResidualMap F hq A P) := by
  intro hinf
  rw [isRatInflexion_mirrorMatrix_iff, isRatInflexion_iff,
    isInflexion_iff_tangentResidualMap_eq_self F hq A
      (tangentResidualMap_mem_curvePoints F hq A hP)] at hinf
  have h2 := congrArg (tangentResidualMap F hq (mirrorMatrix hq A)) hinf
  rw [tangentResidualMap_mirrorMatrix_tangentResidualMap,
    tangentResidualMap_mirrorMatrix_tangentResidualMap] at h2
  exact hnot (isRatInflexion_iff.mpr
    ((isInflexion_iff_tangentResidualMap_eq_self F hq A hP).mpr h2))
theorem curveRatPoints_mirrorMatrix_inter_tangentLine_tangentResidualMap
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {P : ℙ F (Fin 3 → F)} (hP : P ∈ curveRatPoints A) :
    curveRatPoints (mirrorMatrix hq A) ∩
      tangentLine F (mirrorMatrix hq A) (tangentResidualMap F hq A P) =
      {tangentResidualMap F hq A P, P} := by
  have hP' : tangentResidualMap F hq A P ∈ curveRatPoints (mirrorMatrix hq A) := by
    rw [curveRatPoints_mirrorMatrix]; exact tangentResidualMap_mem_curvePoints F hq A hP
  simpa [curveRatPoints_def, tangentResidualMap_mirrorMatrix_tangentResidualMap] using
    curvePoints_inter_tangentLine_eq F hq (mirrorMatrix hq A) hP'

/-- The set of `𝔽_q`-rational inflexions on `C_A`. -/
def ratInflexionPoints (A : GeneralLinearGroup (Fin 3) F) : Set (ℙ F (Fin 3 → F)) :=
  {P | IsRatInflexion A P}
theorem ratInflexionPoints_def (A : GeneralLinearGroup (Fin 3) F) :
    ratInflexionPoints A = {P | IsRatInflexion A P} := by rfl
@[simp, grind =] theorem mem_ratInflexionPoints_iff {A : GeneralLinearGroup (Fin 3) F}
    {P : ℙ F (Fin 3 → F)} : P ∈ ratInflexionPoints A ↔ IsRatInflexion A P := by rfl
/-- The number `I_q(C_A)` of `𝔽_q`-rational inflexions on `C_A`. -/
noncomputable def ratInflexionCount (A : GeneralLinearGroup (Fin 3) F) : ℕ :=
  (ratInflexionPoints A).ncard
theorem ratInflexionCount_def (A : GeneralLinearGroup (Fin 3) F) :
    ratInflexionCount A = (ratInflexionPoints A).ncard := by rfl
/-- The curve type `(N_q(C_A), I_q(C_A))` of `C_A`. -/
noncomputable def curveType (A : GeneralLinearGroup (Fin 3) F) : ℕ × ℕ :=
  (ratPointCount A, ratInflexionCount A)
theorem curveType_def (A : GeneralLinearGroup (Fin 3) F) :
    curveType A = (ratPointCount A, ratInflexionCount A) := by rfl
theorem ratInflexionPoints_subset_curveRatPoints (A : GeneralLinearGroup (Fin 3) F) :
    ratInflexionPoints A ⊆ curveRatPoints A := fun _ hP ↦ hP.1
theorem ratInflexionCount_le_ratPointCount (A : GeneralLinearGroup (Fin 3) F) :
    ratInflexionCount A ≤ ratPointCount A := by
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  exact Set.ncard_le_ncard (ratInflexionPoints_subset_curveRatPoints A) (Set.toFinite _)

theorem InducesCurveEquiv.mem_tangentLine_iff (L : Type*) [Field L] [Algebra F L]
    (hq : IsSquare (Fintype.card F)) {T B A : GeneralLinearGroup (Fin 3) F}
    (h : InducesCurveEquiv T B A) (P Q : ℙ L (Fin 3 → L)) :
    MvPolynomial.generalLinearProjectivizationEquiv L T Q ∈
      tangentLine L A (MvPolynomial.generalLinearProjectivizationEquiv L T P) ↔
      Q ∈ tangentLine L B P := by
  obtain ⟨c, hc⟩ := (inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq T B A).mp h
  induction P using Projectivization.ind with | h u hu =>
  induction Q using Projectivization.ind with | h w hw =>
  rw [MvPolynomial.generalLinearProjectivizationEquiv_mk,
    MvPolynomial.generalLinearProjectivizationEquiv_mk, mem_tangentLine_mk_iff,
    mem_tangentLine_mk_iff]
  let TL : Matrix (Fin 3) (Fin 3) L := T.1.map (algebraMap F L)
  let AL : Matrix (Fin 3) (Fin 3) L := A.1.map (algebraMap F L)
  let TsL : Matrix (Fin 3) (Fin 3) L :=
    (T.1.sigmaConjTranspose (halfFrobenius hq)).map (algebraMap F L)
  have hpow : (fun i ↦ (TL *ᵥ u) i ^ sqrtCard F) = TsLᵀ *ᵥ (fun k ↦ u k ^ sqrtCard F) := by
    ext i; rw [Matrix.mulVec, dotProduct, sum_pow_sqrtCard_of_algebra hq]
    simp [TL, TsL, Matrix.mulVec, dotProduct, mul_pow]
  have hcovA : tangentCovec L A (TL *ᵥ u) = ALᵀ *ᵥ (TsLᵀ *ᵥ (fun k ↦ u k ^ sqrtCard F)) := by
    rw [tangentCovec_eq_transpose_mulVec, hpow]
  have hmap_smul (M : Matrix (Fin 3) (Fin 3) F) :
      ((c : F) • M).map (algebraMap F L) = algebraMap F L (c : F) • M.map (algebraMap F L) := by
    ext i j; simp
  have hcovB : tangentCovec L B u =
      algebraMap F L (c : F) • (TLᵀ *ᵥ tangentCovec L A (TL *ᵥ u)) := by
    rw [tangentCovec_eq_transpose_mulVec, hcovA, hc, hmap_smul, Matrix.transpose_smul,
      Matrix.smul_mulVec, Matrix.sigmaCongruence_def, Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have hdot : tangentCovec L B u ⬝ᵥ w =
      algebraMap F L (c : F) * (tangentCovec L A (TL *ᵥ u) ⬝ᵥ (TL *ᵥ w)) := by
    rw [hcovB, smul_dotProduct, smul_eq_mul, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
  have hc0 : algebraMap F L (c : F) ≠ 0 :=
    (map_ne_zero_iff (algebraMap F L) (RingHom.injective (algebraMap F L))).mpr c.ne_zero
  rw [hdot, mul_eq_zero_iff_left hc0]

theorem InducesCurveEquiv.isInflexion_iff (L : Type*) [Field L] [Algebra F L]
    (hq : IsSquare (Fintype.card F)) {T B A : GeneralLinearGroup (Fin 3) F}
    (h : InducesCurveEquiv T B A) (P : ℙ L (Fin 3 → L)) :
    IsInflexion L A (MvPolynomial.generalLinearProjectivizationEquiv L T P) ↔
      IsInflexion L B P := by
  let e := MvPolynomial.generalLinearProjectivizationEquiv L T
  have hmem (R : ℙ L (Fin 3 → L)) : e R ∈ curvePoints L A ↔ R ∈ curvePoints L B := by
    rw [← h.image_curvePoints L hq, Set.mem_image]
    exact ⟨by rintro ⟨R', hR', heq⟩; rwa [← e.injective heq], fun hR ↦ ⟨R, hR, rfl⟩⟩
  change IsInflexion L A (e P) ↔ IsInflexion L B P
  rw [isInflexion_def, isInflexion_def, hmem P]
  refine and_congr_right fun _ ↦ ⟨fun hall Q hQtan hQcurve ↦ e.injective <|
      hall (e Q) ((h.mem_tangentLine_iff L hq P Q).mpr hQtan) ((hmem Q).mpr hQcurve),
    fun hall Q' hQ'tan hQ'curve ↦ ?_⟩
  obtain ⟨Q, rfl⟩ := e.surjective Q'
  exact congrArg e (hall Q ((h.mem_tangentLine_iff L hq P Q).mp hQ'tan) ((hmem Q).mp hQ'curve))

theorem InducesCurveEquiv.image_ratInflexionPoints (hq : IsSquare (Fintype.card F))
    {T B A : GeneralLinearGroup (Fin 3) F} (h : InducesCurveEquiv T B A) :
    MvPolynomial.generalLinearProjectivizationEquiv F T '' ratInflexionPoints B =
      ratInflexionPoints A := by
  let e := MvPolynomial.generalLinearProjectivizationEquiv F T
  ext Q; simp only [Set.mem_image, mem_ratInflexionPoints_iff, isRatInflexion_iff]
  refine ⟨by rintro ⟨P, hP, rfl⟩; exact (h.isInflexion_iff F hq P).mpr hP, fun hQ ↦ ?_⟩
  obtain ⟨P, rfl⟩ := e.surjective Q
  exact ⟨P, (h.isInflexion_iff F hq P).mp hQ, rfl⟩

theorem AreProjectivelyEquivalentCurve.ratInflexionCount_eq (hq : IsSquare (Fintype.card F))
    {A B : GeneralLinearGroup (Fin 3) F} (h : AreProjectivelyEquivalentCurve A B) :
    ratInflexionCount A = ratInflexionCount B := by
  rcases h with ⟨T, hT⟩
  rw [ratInflexionCount_def, ratInflexionCount_def, ← hT.image_ratInflexionPoints hq,
    Set.ncard_image_of_injective _ (MvPolynomial.generalLinearProjectivizationEquiv F T).injective]

theorem AreProjectivelyEquivalentCurve.curveType_eq (hq : IsSquare (Fintype.card F))
    {A B : GeneralLinearGroup (Fin 3) F} (h : AreProjectivelyEquivalentCurve A B) :
    curveType A = curveType B := by
  rw [curveType_def, curveType_def, h.ratPointCount_eq hq, h.ratInflexionCount_eq hq]

end TangentAndInflexions

end Papers.arxiv_2610_09672

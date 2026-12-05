module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Lundström, "An infinite completely
   normal basis theorem", arXiv:2610.22247v2, https://arxiv.org/abs/2610.22247v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2610_22247.ZariskiOpen

import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Units of Finite-Dimensional Algebras and Zariski Unit Lifting

This module formalizes Section 2.3 (*Algebras*, lines 650--722) of Patrik Lundstr\"om's paper
*"An infinite completely normal basis theorem"* (`arXiv:2610.22247v2`, 2026-11-20). All `K`-algebras
considered here are associative and unital (`[Ring A] [Algebra K A]`) and are **not** assumed to
be commutative, as Section 3 applies these results to noncommutative group algebras.

We characterize the unit group `Aˣ` of a finite-dimensional `K`-algebra `A` via bijectivity and
nonvanishing determinant of left multiplication `a ↦ LinearMap.mulLeft K a`, express the
left-multiplication determinant as a multivariate polynomial `mulLeftDetPoly K A` in linear
coordinates so that `{a : A | IsUnit a}` is a nonempty basic Zariski-open subset of `A`, and prove
that every surjective `K`-algebra homomorphism `f : R →ₐ[K] S` between finite-dimensional
`K`-algebras maps `Rˣ` onto `Sˣ` via the paper's two-case proof (Zariski intersection of open coset
translates when `K` is infinite, and eventually periodic powers yielding idempotents when `K` is
finite).

## Main declarations

* `Papers.arxiv_2610_22247.isUnit_iff_bijective_mulLeft`,
  `Papers.arxiv_2610_22247.isUnit_iff_det_mulLeft_ne_zero`: an element `a` of a
  finite-dimensional `K`-algebra `A` is a unit if and only if left multiplication `L_a` is
  bijective, equivalently `LinearMap.det (LinearMap.mulLeft K a) ≠ 0`.
* `Papers.arxiv_2610_22247.mulLeftDetPoly`,
  `Papers.arxiv_2610_22247.eval_mulLeftDetPoly`,
  `Papers.arxiv_2610_22247.setOf_isUnit_eq_preimage_basicOpen`: polynomial representation of
  `a ↦ LinearMap.det (LinearMap.mulLeft K a)` in linear coordinates `Module.finBasis K A`.
* `Papers.arxiv_2610_22247.units_isZariskiBasicOpen`,
  `Papers.arxiv_2610_22247.units_isZariskiBasicOpen_and_nonempty`,
  `Papers.arxiv_2610_22247.units_isOpen_zariski`: `{a : A | IsUnit a}` (and
  `Set.range ((↑) : Aˣ → A)`) is a nonempty basic Zariski-open subset of `A`.
* `Papers.arxiv_2610_22247.image_isUnit_eq`,
  `Papers.arxiv_2610_22247.units_map_surjective_of_surjective`,
  `Papers.arxiv_2610_22247.ringHom_units_map_surjective_of_surjective`: every surjective
  homomorphism `f : R →ₐ[K] S` (or `R →+* S`) of finite-dimensional `K`-algebras satisfies
  `f '' {r : R | IsUnit r} = {s : S | IsUnit s}`, so `Units.map f.toMonoidHom : Rˣ →* Sˣ` is
  surjective.

## Source correspondence

Specification file:
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`
(`arXiv:2610.22247v2`, 2026-11-20):

* `\label{lem:units-open}` (lines 661--677): `isUnit_iff_bijective_mulLeft`,
  `isUnit_iff_det_mulLeft_ne_zero`, `mulLeftDetPoly`, `eval_mulLeftDetPoly`,
  `eval_mulLeftDetPoly_one`, `setOf_isUnit_eq_preimage_basicOpen`, `units_isZariskiBasicOpen`,
  `units_isZariskiBasicOpen_and_nonempty`, `units_isOpen_zariski`,
  `range_units_isZariskiBasicOpen`, `range_units_isOpen_zariski`.
* `\label{prop:unit-lifting-zariski}` (lines 679--722): `image_isUnit_eq`,
  `image_range_units_eq`, `units_map_surjective_of_surjective`,
  `ringHom_image_isUnit_eq`, `ringHom_units_map_surjective_of_surjective`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_22247

open Set

section LeftMultiplication

/-- Left multiplication by a unit `u : Aˣ` in a `K`-algebra `A` as a `K`-linear equivalence
`A ≃ₗ[K] A`. -/
def mulLeftLinearEquiv (K : Type*) {A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (u : Aˣ) : A ≃ₗ[K] A where
  toLinearMap := LinearMap.mulLeft K (u : A)
  invFun := LinearMap.mulLeft K (↑u⁻¹ : A)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

@[simp]
theorem mulLeftLinearEquiv_apply (K : Type*) {A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (u : Aˣ) (x : A) :
    mulLeftLinearEquiv K u x = (u : A) * x := by
  rfl

@[simp]
theorem mulLeftLinearEquiv_symm_apply (K : Type*) {A : Type*} [CommSemiring K] [Ring A]
    [Algebra K A] (u : Aˣ) (x : A) :
    (mulLeftLinearEquiv K u).symm x = (↑u⁻¹ : A) * x := by
  rfl

@[simp]
theorem mulLeftLinearEquiv_toLinearMap (K : Type*) {A : Type*} [CommSemiring K] [Ring A]
    [Algebra K A] (u : Aˣ) :
    (mulLeftLinearEquiv K u).toLinearMap = LinearMap.mulLeft K (u : A) := by
  rfl

/-- An element `a` of an associative unital `K`-algebra `A` is a unit if and only if left
multiplication `LinearMap.mulLeft K a : A →ₗ[K] A` is bijective. Following the paper's proof, if
`L_a` is bijective and `a * b = 1`, then `L_a (b * a) = (a * b) * a = a = L_a 1`, so injectivity
of `L_a` yields `b * a = 1`. -/
theorem isUnit_iff_bijective_mulLeft {K A : Type*} [Field K] [Ring A] [Algebra K A] (a : A) :
    IsUnit a ↔ Function.Bijective (LinearMap.mulLeft K a) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact (mulLeftLinearEquiv K u).bijective
  · rintro ⟨hinj, hsurj⟩
    obtain ⟨b, hab⟩ := hsurj 1
    simp only [LinearMap.mulLeft_apply] at hab
    have hba : b * a = 1 := hinj (by simp [← mul_assoc, hab])
    exact ⟨⟨a, b, hab, hba⟩, rfl⟩

private lemma linearMap_bijective_iff_det_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : V →ₗ[K] V) :
    Function.Bijective f ↔ LinearMap.det f ≠ 0 := by
  classical
  let b := Module.finBasis K V
  constructor
  · intro hbij
    let e : V ≃ₗ[K] V := LinearEquiv.ofBijective f hbij
    have hmul : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    intro h0
    have he : e.toLinearMap = f := rfl
    rw [he, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  · intro hdet
    have hm : IsUnit ((LinearMap.toMatrixAlgEquiv b f).det) := by
      change IsUnit ((LinearMap.toMatrix b b f).det)
      rw [LinearMap.det_toMatrix b f]
      exact Ne.isUnit hdet
    have hf : IsUnit f := by
      simpa using ((Matrix.isUnit_iff_isUnit_det _).2 hm).map
        (LinearMap.toMatrixAlgEquiv b).symm.toAlgHom.toMonoidHom
    obtain ⟨u, rfl⟩ := hf
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(↑u⁻¹ : Module.End K V) y, by simp [← mul_apply_eq_comp]⟩⟩
    simpa [← mul_apply_eq_comp] using congrArg (fun z ↦ (↑u⁻¹ : Module.End K V) z) hxy

/-- An element `a` of a finite-dimensional `K`-algebra `A` is a unit if and only if the
determinant of left multiplication `LinearMap.mulLeft K a` is nonzero. -/
theorem isUnit_iff_det_mulLeft_ne_zero {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (a : A) :
    IsUnit a ↔ LinearMap.det (LinearMap.mulLeft K a) ≠ 0 :=
  (isUnit_iff_bijective_mulLeft a).trans (linearMap_bijective_iff_det_ne_zero _)

end LeftMultiplication

section ZariskiOpenUnits

/-- The multivariate polynomial in `MvPolynomial (Fin (Module.finrank K A)) K` expressing
`a ↦ LinearMap.det (LinearMap.mulLeft K a)` in the coordinates of `Module.finBasis K A`. -/
noncomputable def mulLeftDetPoly (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] : MvPolynomial (Fin (Module.finrank K A)) K :=
  let b := Module.finBasis K A
  Matrix.det (Matrix.of fun i j : Fin (Module.finrank K A) ↦
    ∑ k : Fin (Module.finrank K A),
      MvPolynomial.C (LinearMap.toMatrix b b (LinearMap.mulLeft K (b k)) i j) * MvPolynomial.X k)

theorem mulLeftDetPoly_def (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    mulLeftDetPoly K A =
      let b := Module.finBasis K A
      Matrix.det (Matrix.of fun i j : Fin (Module.finrank K A) ↦
        ∑ k : Fin (Module.finrank K A),
          MvPolynomial.C (LinearMap.toMatrix b b (LinearMap.mulLeft K (b k)) i j) *
            MvPolynomial.X k) := by
  rfl

private lemma mulLeft_eq_sum_finBasis {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (a : A) :
    LinearMap.mulLeft K a =
      ∑ k : Fin (Module.finrank K A),
        (Module.finBasis K A).equivFun a k • LinearMap.mulLeft K ((Module.finBasis K A) k) := by
  ext x
  simp only [LinearMap.mulLeft_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Algebra.smul_mul_assoc, ← Finset.sum_mul]
  exact congrArg (· * x) ((Module.finBasis K A).sum_equivFun a).symm

/-- Evaluating `mulLeftDetPoly K A` on the `Module.finBasis K A` coordinates of `a : A` computes
`LinearMap.det (LinearMap.mulLeft K a)`. -/
theorem eval_mulLeftDetPoly {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (a : A) :
    MvPolynomial.eval ((Module.finBasis K A).equivFun a) (mulLeftDetPoly K A) =
      LinearMap.det (LinearMap.mulLeft K a) := by
  let b := Module.finBasis K A
  rw [mulLeftDetPoly_def, RingHom.map_det, ← LinearMap.det_toMatrix b (LinearMap.mulLeft K a)]
  congr 1
  rw [mulLeft_eq_sum_finBasis a, map_sum]
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    map_smul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp]
theorem eval_repr_mulLeftDetPoly {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (a : A) :
    MvPolynomial.eval ⇑((Module.finBasis K A).repr a) (mulLeftDetPoly K A) =
      LinearMap.det (LinearMap.mulLeft K a) :=
  eval_mulLeftDetPoly a

/-- Evaluating `mulLeftDetPoly K A` at the coordinates of `1 : A` gives `1 : K` (`d(1) = 1`). -/
theorem eval_mulLeftDetPoly_one (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    MvPolynomial.eval ((Module.finBasis K A).equivFun (1 : A)) (mulLeftDetPoly K A) = 1 := by
  rw [eval_mulLeftDetPoly, LinearMap.mulLeft_one, LinearMap.det_id]

/-- The determinant polynomial `mulLeftDetPoly K A` is nonzero because its value at `1 : A` is
`1 ≠ 0` in the field `K`. -/
theorem mulLeftDetPoly_ne_zero (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    mulLeftDetPoly K A ≠ 0 := by
  intro h0
  have h1 := eval_mulLeftDetPoly_one K A
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- In the linear coordinates of `Module.finBasis K A`, the set `{a : A | IsUnit a}` is the basic
Zariski-open locus `D(mulLeftDetPoly K A)`. -/
theorem setOf_isUnit_eq_preimage_basicOpen (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    {a : A | IsUnit a} =
      (Module.finBasis K A).equivFun.toAffineEquiv ⁻¹' basicOpen (mulLeftDetPoly K A) := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, LinearEquiv.coe_toAffineEquiv,
    mem_basicOpen_iff, eval_mulLeftDetPoly]
  exact isUnit_iff_det_mulLeft_ne_zero a

/-- Lemma: For any finite-dimensional `K`-algebra `A`, the set of units
`{a : A | IsUnit a}` is a Zariski basic open subset of the affine `K`-space `A`. -/
theorem units_isZariskiBasicOpen (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    IsZariskiBasicOpen K A A {a : A | IsUnit a} := by
  rw [setOf_isUnit_eq_preimage_basicOpen K A]
  exact isZariskiBasicOpen_of_affineEquiv (Module.finBasis K A).equivFun.toAffineEquiv
    (mulLeftDetPoly K A)

/-- Lemma: For any finite-dimensional `K`-algebra `A`, the set of units
`{a : A | IsUnit a}` is a nonempty Zariski basic open subset of the affine `K`-space `A`. -/
theorem units_isZariskiBasicOpen_and_nonempty (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    IsZariskiBasicOpen K A A {a : A | IsUnit a} ∧ {a : A | IsUnit a}.Nonempty :=
  ⟨units_isZariskiBasicOpen K A, ⟨1, isUnit_one⟩⟩

/-- Lemma: For any finite-dimensional `K`-algebra `A`, the set of units
`{a : A | IsUnit a}` is Zariski open in the affine `K`-space `A`. -/
theorem units_isOpen_zariski (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    @IsOpen A (affineSpaceZariskiTopology K A A) {a : A | IsUnit a} :=
  (units_isZariskiBasicOpen K A).isOpen

/-- Variant of `units_isZariskiBasicOpen` stated for `Set.range ((↑) : Aˣ → A)`. -/
theorem range_units_isZariskiBasicOpen (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    IsZariskiBasicOpen K A A (Set.range ((↑) : Aˣ → A)) := by
  have hrange : Set.range ((↑) : Aˣ → A) = {a : A | IsUnit a} := Set.ext fun _ ↦ Iff.rfl
  rw [hrange]
  exact units_isZariskiBasicOpen K A

/-- Variant of `units_isOpen_zariski` stated for `Set.range ((↑) : Aˣ → A)`. -/
theorem range_units_isOpen_zariski (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    @IsOpen A (affineSpaceZariskiTopology K A A) (Set.range ((↑) : Aˣ → A)) :=
  (range_units_isZariskiBasicOpen K A).isOpen

end ZariskiOpenUnits

section UnitLifting

private lemma exists_isUnit_lift_of_infinite {K R S : Type*} [Field K] [Infinite K]
    [Ring R] [Algebra K R] [FiniteDimensional K R]
    [Ring S] [Algebra K S] [FiniteDimensional K S]
    {f : R →ₐ[K] S} (hf : Function.Surjective f) (s : Sˣ) :
    ∃ r : R, IsUnit r ∧ f r = (s : S) := by
  let H : Set S := f '' {r : R | IsUnit r}
  have hf_lin : Function.Surjective f.toLinearMap := hf
  have hH_open : @IsOpen S (affineSpaceZariskiTopology K S S) H :=
    linearMap_isOpenMap_zariski hf_lin {r : R | IsUnit r} (units_isOpen_zariski K R)
  have hH_ne : H.Nonempty := ⟨f 1, 1, isUnit_one, rfl⟩
  let Ls : S ≃ₗ[K] S := mulLeftLinearEquiv K s
  have hsH_open : @IsOpen S (affineSpaceZariskiTopology K S S) (Ls '' H) :=
    linearMap_isOpenMap_zariski (f := Ls.toLinearMap) Ls.surjective H hH_open
  obtain ⟨y, hyH, hysH⟩ := zariski_inter_nonempty_of_infinite hH_open hsH_open hH_ne
    (hH_ne.image Ls)
  obtain ⟨r₁, ⟨u₁, rfl⟩, rfl⟩ := hyH
  obtain ⟨z, ⟨r₂, ⟨u₂, rfl⟩, rfl⟩, hzy⟩ := hysH
  simp only [Ls, mulLeftLinearEquiv_apply] at hzy
  refine ⟨((u₁ * u₂⁻¹ : Rˣ) : R), (u₁ * u₂⁻¹).isUnit, ?_⟩
  calc
    f ((u₁ * u₂⁻¹ : Rˣ) : R) = f (u₁ : R) * f (↑u₂⁻¹ : R) := by rw [Units.val_mul, map_mul]
    _ = (s : S) * (f (u₂ : R) * f (↑u₂⁻¹ : R)) := by rw [← hzy, mul_assoc]
    _ = (s : S) * f ((u₂ * u₂⁻¹ : Rˣ) : R) := by rw [← map_mul, ← Units.val_mul]
    _ = (s : S) := by simp

private lemma exists_pos_pow_isIdempotentElem {M : Type*} [Monoid M] [Finite M] (a : M) :
    ∃ n : ℕ, 1 ≤ n ∧ IsIdempotentElem (a ^ n) := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ a ^ (k + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (Nat.lt_of_le_of_ne (Nat.not_lt.1 hlt) hij.symm)
  let p := i + 1
  let d := j - i
  have hp : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le i)
  have hd : 1 ≤ d := Nat.sub_pos_of_lt hlt
  have hpd : a ^ p = a ^ (p + d) := by
    have hsum : p + d = j + 1 := by omega
    simpa only [p, hsum] using heq
  have hstep : ∀ q : ℕ, p ≤ q → a ^ (q + d) = a ^ q := fun q hq ↦ by
    have hq1 : q + d = (p + d) + (q - p) := by omega
    have hq2 : q = p + (q - p) := by omega
    rw [hq1, pow_add, ← hpd, ← pow_add, ← hq2]
  have hiter : ∀ (m q : ℕ), p ≤ q → a ^ (q + m * d) = a ^ q := by
    intro m
    induction m with
    | zero => intro q _; simp
    | succ m ih =>
      intro q hq
      have hadd : q + (m + 1) * d = (q + m * d) + d := by ring
      rw [hadd, hstep (q + m * d) (Nat.le_add_right_of_le hq), ih q hq]
  refine ⟨p * d, Nat.mul_pos hp hd, ?_⟩
  change a ^ (p * d) * a ^ (p * d) = a ^ (p * d)
  rw [← pow_add]
  exact hiter p (p * d) (Nat.le_mul_of_pos_right p hd)

private lemma eq_one_of_isUnit_of_isIdempotentElem {S : Type*} [Ring S] {x : S}
    (hu : IsUnit x) (hidem : IsIdempotentElem x) :
    x = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have hv : (v : S) * (v : S) = (v : S) := hidem
  calc
    (v : S) = ((↑v⁻¹ : S) * (v : S)) * (v : S) := by rw [Units.inv_mul, one_mul]
    _ = (↑v⁻¹ : S) * ((v : S) * (v : S)) := mul_assoc _ _ _
    _ = 1 := by rw [hv, Units.inv_mul]

private lemma add_pow_succ_of_orthog_idempotent {R : Type*} [Ring R] {x y : R}
    (hxy : x * y = 0) (hyx : y * x = 0) (hyy : IsIdempotentElem y) :
    ∀ m : ℕ, (x + y) ^ (m + 1) = x ^ (m + 1) + y
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, add_pow_succ_of_orthog_idempotent hxy hyx hyy m, add_mul, mul_add, mul_add,
      ← pow_succ, pow_succ x m, mul_assoc (x ^ m) x y, hxy, mul_zero, add_zero, hyx, zero_add,
      hyy.eq]

private lemma exists_isUnit_lift_of_finite {K R S : Type*} [Field K] [Finite K]
    [Ring R] [Algebra K R] [FiniteDimensional K R]
    [Ring S] [Algebra K S]
    {f : R →ₐ[K] S} (hf : Function.Surjective f) (s : Sˣ) :
    ∃ r : R, IsUnit r ∧ f r = (s : S) := by
  have : Finite R := Module.finite_of_finite K
  obtain ⟨a, hfa⟩ := hf (s : S)
  obtain ⟨n, hn, he_idem⟩ := exists_pos_pow_isIdempotentElem a
  let e : R := a ^ n
  have hfe_unit : IsUnit (f e) := by
    change IsUnit (f (a ^ n))
    rw [map_pow, hfa]
    exact s.isUnit.pow n
  have hfe : f e = 1 := eq_one_of_isUnit_of_isIdempotentElem hfe_unit (he_idem.map f)
  let u : R := a * e + (1 - e)
  have hcomm : Commute a e := Commute.self_pow a n
  have hxy : (a * e) * (1 - e) = 0 := by rw [mul_sub, mul_one, mul_assoc, he_idem.eq, sub_self]
  have hyx : (1 - e) * (a * e) = 0 := by
    rw [hcomm.eq, sub_mul, one_mul, ← mul_assoc, he_idem.eq, sub_self]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
  have hun : u ^ (m + 1) = 1 := by
    calc
      u ^ (m + 1) = (a * e) ^ (m + 1) + (1 - e) :=
        add_pow_succ_of_orthog_idempotent hxy hyx he_idem.one_sub m
      _ = a ^ (m + 1) * e ^ (m + 1) + (1 - e) := by rw [hcomm.mul_pow]
      _ = e * e + (1 - e) := by rw [he_idem.pow_succ_eq m]
      _ = 1 := by rw [he_idem.eq, add_sub_cancel]
  have hu_unit : IsUnit u := ⟨⟨u, u ^ m, by rw [← pow_succ', hun], by rw [← pow_succ, hun]⟩, rfl⟩
  refine ⟨u, hu_unit, ?_⟩
  calc
    f u = f a * f e + (1 - f e) := by simp [u]
    _ = (s : S) := by rw [hfa, hfe, mul_one, sub_self, add_zero]

/-- Proposition: Let `R` and `S` be finite-dimensional
`K`-algebras (not necessarily commutative), and let `f : R →ₐ[K] S` be a surjective `K`-algebra
homomorphism. Then `f '' {r : R | IsUnit r} = {s : S | IsUnit s}`. -/
theorem image_isUnit_eq {K R S : Type*} [Field K]
    [Ring R] [Algebra K R] [FiniteDimensional K R]
    [Ring S] [Algebra K S] [FiniteDimensional K S]
    {f : R →ₐ[K] S} (hf : Function.Surjective f) :
    f '' {r : R | IsUnit r} = {s : S | IsUnit s} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact hr.map f
  · rintro _ ⟨s, rfl⟩
    by_cases hK : Infinite K
    · obtain ⟨r, hr, hfr⟩ := exists_isUnit_lift_of_infinite hf s
      exact ⟨r, hr, hfr⟩
    · have : Finite K := not_infinite_iff_finite.1 hK
      obtain ⟨r, hr, hfr⟩ := exists_isUnit_lift_of_finite hf s
      exact ⟨r, hr, hfr⟩

/-- Variant of `image_isUnit_eq` stated in terms of `Set.range ((↑) : Rˣ → R)` and
`Set.range ((↑) : Sˣ → S)`. -/
theorem image_range_units_eq {K R S : Type*} [Field K]
    [Ring R] [Algebra K R] [FiniteDimensional K R]
    [Ring S] [Algebra K S] [FiniteDimensional K S]
    {f : R →ₐ[K] S} (hf : Function.Surjective f) :
    f '' Set.range ((↑) : Rˣ → R) = Set.range ((↑) : Sˣ → S) := by
  have hR : Set.range ((↑) : Rˣ → R) = {r : R | IsUnit r} := Set.ext fun _ ↦ Iff.rfl
  have hS : Set.range ((↑) : Sˣ → S) = {s : S | IsUnit s} := Set.ext fun _ ↦ Iff.rfl
  rw [hR, hS]
  exact image_isUnit_eq hf

/-- Unit-group corollary of Proposition: for any surjective
`K`-algebra homomorphism `f : R →ₐ[K] S` between finite-dimensional `K`-algebras, the induced
group homomorphism `Units.map f.toMonoidHom : Rˣ →* Sˣ` is surjective. -/
theorem units_map_surjective_of_surjective {K R S : Type*} [Field K]
    [Ring R] [Algebra K R] [FiniteDimensional K R]
    [Ring S] [Algebra K S] [FiniteDimensional K S]
    {f : R →ₐ[K] S} (hf : Function.Surjective f) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  intro s
  have hs : (s : S) ∈ f '' {r : R | IsUnit r} := by
    rw [image_isUnit_eq hf]
    exact s.isUnit
  obtain ⟨r, ⟨u, rfl⟩, hfu⟩ := hs
  exact ⟨u, Units.ext (by simpa using hfu)⟩

/-- Corollary of `image_isUnit_eq` for an arbitrary surjective ring homomorphism `g : R →+* S`
out of a finite-dimensional `K`-algebra `R` (without requiring a pre-existing `[Algebra K S]`
instance on `S`, since `g ∘ algebraMap K R` automatically lands in the center of `S`). -/
theorem ringHom_image_isUnit_eq (K : Type*) {R S : Type*} [Field K]
    [Ring R] [Algebra K R] [FiniteDimensional K R] [Ring S]
    {g : R →+* S} (hg : Function.Surjective g) :
    g '' {r : R | IsUnit r} = {s : S | IsUnit s} := by
  let instAlgS : Algebra K S :=
    RingHom.toAlgebra' (g.comp (algebraMap K R)) fun c s ↦ by
      obtain ⟨r, rfl⟩ := hg s
      simp only [RingHom.comp_apply, ← map_mul, Algebra.commutes]
  let f : R →ₐ[K] S := { g with commutes' := fun _ ↦ rfl }
  have hf_surj : Function.Surjective f.toLinearMap := hg
  have : FiniteDimensional K S := Module.Finite.of_surjective f.toLinearMap hf_surj
  exact image_isUnit_eq (f := f) hg

/-- Corollary of `units_map_surjective_of_surjective` for any surjective ring homomorphism
`g : R →+* S` out of a finite-dimensional `K`-algebra `R`. -/
theorem ringHom_units_map_surjective_of_surjective (K : Type*) {R S : Type*} [Field K]
    [Ring R] [Algebra K R] [FiniteDimensional K R] [Ring S]
    {g : R →+* S} (hg : Function.Surjective g) :
    Function.Surjective (Units.map g.toMonoidHom) := by
  intro s
  have hs : (s : S) ∈ g '' {r : R | IsUnit r} := by
    rw [ringHom_image_isUnit_eq K hg]
    exact s.isUnit
  obtain ⟨r, ⟨u, rfl⟩, hgu⟩ := hs
  exact ⟨u, Units.ext (by simpa using hgu)⟩

end UnitLifting

end Papers.arxiv_2610_22247

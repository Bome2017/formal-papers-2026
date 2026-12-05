module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Jesús Bermejo Valdés, "Complex
   slices, inverses, and deformations of a three-dimensional real algebra", arXiv:2610.12483,
   https://arxiv.org/abs/2610.12483. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import PaperLib.Algebra.NonAssociative.Structurable
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2610_12483.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivations, Automorphisms, Antiinvolutions, and the Commutator Lie Algebra of `𝒜`

Formalizes Sections 7 and 8 of `arXiv:2610.12483` under standard Lean axioms:

- Triviality of `F`-linear derivations (`derivation_eq_zero`) and `F`-algebra automorphisms
  (`algEquiv_eq_refl`) of `AlgA F` over every field extension `F / ℝ`, including `ℝ` and `ℂ`
  (Theorem 7.1).
- The canonical antiinvolution `starMap (a, b, c) = (a, c, b)`, uniqueness among `F`-linear
  antiautomorphisms (`unique_antiAut`), characterization of its Hermitian and skew-Hermitian
  subspaces (`hermitianSubmodule_eq`, `skewSubmodule_eq`), and failure of Allison's structurability
  identity over every `F / ℝ` (`not_isStructurable`, Proposition 7.2).
- Failure of the Euclidean quadratic form `euclideanNorm` and coordinate reflection `reflectIm`
  to yield a composition norm or antiinvolution (`no_posDef_multiplicative_quadForm`,
  `mul_reflectIm`, `reflectIm_not_antiMul`, Remark 7.3).
- Automatic Lie-admissibility of every three-dimensional real unital nonassociative algebra
  (`automatic_lie_admissible_dim_three`, Proposition 8.1).
- Identification of the commutator Lie algebra `CommutatorAlgA` with `ℝ × Aff1LieAlg`, its
  Lie-admissibility and Malcev-admissibility (`algA_malcevAdmissible`), center `ℝ · 1`, derived
  series of length 2 (`derivedSeries_commutator_one`, `derivedSeries_commutator_two`), solvability,
  and non-nilpotency (Theorem 8.2).
- Failure of left pre-Lie, right pre-Lie, and Jordan-admissibility identities
  (`associator_not_leftSymmetric`, `associator_not_rightSymmetric`, `algA_not_jordanAdmissible`,
  Proposition 8.3).

## Main declarations

- `IsAlgDerivation`, `derivation_eq_zero`, `algEquiv_eq_refl`, `derivation_real_eq_zero`,
  `derivation_complex_eq_zero`, `algEquiv_real_eq_refl`, `algEquiv_complex_eq_refl`
- `starMap`, `unique_antiAut`, `hermitianSubmodule_eq`, `skewSubmodule_eq`, `not_isStructurable`
- `euclideanNorm`, `no_posDef_multiplicative_quadForm`, `reflectIm`, `mul_reflectIm`,
  `reflectIm_not_antiMul`
- `automatic_lie_admissible_dim_three`
- `commutator_formula`, `algA_malcevAdmissible`, `CommutatorAlgA`, `Aff1LieAlg`,
  `commutatorLieEquiv`, `center_commutator_eq`, `derivedSeries_commutator_one`,
  `derivedSeries_commutator_two`, `commutator_isSolvable`, `commutator_not_isNilpotent`
- `associator_not_leftSymmetric`, `associator_not_rightSymmetric`, `symMul`,
  `algA_not_jordanAdmissible`

## Source correspondence

- `three_dimensional_lie_admissible_algebra.tex`
  (`arXiv:2610.12483`):
  -  — `IsAlgDerivation`, `derivation_eq_zero`, `algEquiv_eq_refl`,
    `derivation_real_eq_zero`, `derivation_complex_eq_zero`, `algEquiv_real_eq_refl`,
    `algEquiv_complex_eq_refl`
  - , ,  — `starMap`,
    `unique_antiAut`, `hermitianSubmodule_eq`, `skewSubmodule_eq`, `not_isStructurable`
  -  — `euclideanNorm`, `no_posDef_multiplicative_quadForm`, `reflectIm`,
    `mul_reflectIm`, `reflectIm_not_antiMul`
  -  — `automatic_lie_admissible_dim_three`
  - , ,  —
    `commutator_formula`, `algA_malcevAdmissible`, `CommutatorAlgA`, `Aff1LieAlg`,
    `commutatorLieEquiv`, `center_commutator_eq`, `derivedSeries_commutator_one`,
    `derivedSeries_commutator_two`, `commutator_isSolvable`, `commutator_not_isNilpotent`
  -  — `associator_not_leftSymmetric`,
    `associator_not_rightSymmetric`, `symMul`, `algA_not_jordanAdmissible`

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2610_12483

/-! ### Section 7: Derivations, automorphisms, and involutions -/

section Symmetries

/-- Predicate asserting that an `F`-linear endomorphism `D` of `AlgA F` is a derivation. -/
@[expose]
def IsAlgDerivation (F : Type*) [Field F] (D : Module.End F (AlgA F)) : Prop :=
  ∀ x y : AlgA F, D (x * y) = D x * y + x * D y

theorem isAlgDerivation_def (F : Type*) [Field F] (D : Module.End F (AlgA F)) :
    IsAlgDerivation F D = ∀ x y : AlgA F, D (x * y) = D x * y + x * D y := rfl

@[simp]
theorem isAlgDerivation_iff {F : Type*} [Field F] {D : Module.End F (AlgA F)} :
    IsAlgDerivation F D ↔ ∀ x y : AlgA F, D (x * y) = D x * y + x * D y := Iff.rfl

private lemma charZero_of_algebra_real (F : Type*) [Field F] [Algebra ℝ F] : CharZero F :=
  ⟨fun m n hmn ↦ Nat.cast_injective (R := ℝ) ((algebraMap ℝ F).injective (by simpa using hmn))⟩

private def leftMulEnd {F : Type*} [Field F] (x : AlgA F) : Module.End F (AlgA F) where
  toFun y := x * y
  map_add' y z := mul_add x y z
  map_smul' r y := mul_smul_comm r x y

private def rightMulEnd {F : Type*} [Field F] (x : AlgA F) : Module.End F (AlgA F) where
  toFun y := y * x
  map_add' y z := add_mul y z x
  map_smul' r y := smul_mul_assoc r y x

private lemma trace_leftMulEnd {F : Type*} [Field F] (x : AlgA F) :
    LinearMap.trace F (AlgA F) (leftMulEnd x) = 3 * x.re + x.imJ := by
  rw [LinearMap.trace_eq_matrix_trace F (AlgA.basis F)]
  simp [Matrix.trace, Fin.sum_univ_three, LinearMap.toMatrix_apply, leftMulEnd]
  ring

private lemma trace_rightMulEnd {F : Type*} [Field F] (x : AlgA F) :
    LinearMap.trace F (AlgA F) (rightMulEnd x) = 3 * x.re + x.imI := by
  rw [LinearMap.trace_eq_matrix_trace F (AlgA.basis F)]
  simp [Matrix.trace, Fin.sum_univ_three, LinearMap.toMatrix_apply, rightMulEnd]
  ring

/-- Every `F`-linear derivation of `AlgA F` vanishes for any field extension `F / ℝ`
(Theorem 7.1). -/
theorem derivation_eq_zero {F : Type*} [Field F] [Algebra ℝ F]
    {D : Module.End F (AlgA F)} (hD : IsAlgDerivation F D) : D = 0 := by
  have : CharZero F := charZero_of_algebra_real F
  have h1 : D 1 = 0 := by
    have hmul : D 1 = D (1 * 1) := by rw [mul_one]
    rw [hD 1 1, mul_one, one_mul] at hmul
    have hsub : D 1 + D 1 - D 1 = D 1 - D 1 := congrArg (fun u ↦ u - D 1) hmul.symm
    simpa only [add_sub_cancel_right, sub_self] using hsub
  have hI : D AlgA.elemI = 0 := by
    have hsq : D (AlgA.elemI * AlgA.elemI) = 0 := by
      rw [AlgA.elemI_mul_elemI, map_neg, h1, neg_zero]
    rw [hD] at hsq
    have hre : -((2 : F) * (D AlgA.elemI).imI) = 0 := by
      have := congrArg AlgA.re hsq
      simp only [AlgA.add_re, AlgA.mul_re, AlgA.elemI_re, AlgA.elemI_imI, AlgA.elemI_imJ,
        AlgA.zero_re] at this
      linear_combination this
    have himJ : (D AlgA.elemI).imJ = 0 := by
      have := congrArg AlgA.imJ hsq
      simp only [AlgA.add_imJ, AlgA.mul_imJ, AlgA.elemI_re, AlgA.elemI_imI, AlgA.elemI_imJ,
        AlgA.zero_imJ] at this
      linear_combination this
    have himI : (D AlgA.elemI).imI = 0 := by
      have h2 : (2 : F) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp (neg_eq_zero.mp hre)).resolve_left h2
    have hre0 : (D AlgA.elemI).re = 0 := by
      have := congrArg AlgA.imI hsq
      simp only [AlgA.add_imI, AlgA.mul_imI, AlgA.elemI_re, AlgA.elemI_imI, AlgA.elemI_imJ,
        AlgA.zero_imI, himJ] at this
      have h2 : (2 : F) ≠ 0 := two_ne_zero
      have h2a : (2 : F) * (D AlgA.elemI).re = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2a).resolve_left h2
    ext <;> simp [hre0, himI, himJ]
  have hJ : D AlgA.elemJ = 0 := by
    have hsq : D (AlgA.elemJ * AlgA.elemJ) = 0 := by
      rw [AlgA.elemJ_mul_elemJ, map_neg, h1, neg_zero]
    rw [hD] at hsq
    have hre : -((2 : F) * (D AlgA.elemJ).imJ) = 0 := by
      have := congrArg AlgA.re hsq
      simp only [AlgA.add_re, AlgA.mul_re, AlgA.elemJ_re, AlgA.elemJ_imI, AlgA.elemJ_imJ,
        AlgA.zero_re] at this
      linear_combination this
    have himI : (D AlgA.elemJ).imI = 0 := by
      have := congrArg AlgA.imI hsq
      simp only [AlgA.add_imI, AlgA.mul_imI, AlgA.elemJ_re, AlgA.elemJ_imI, AlgA.elemJ_imJ,
        AlgA.zero_imI] at this
      linear_combination this
    have himJ : (D AlgA.elemJ).imJ = 0 := by
      have h2 : (2 : F) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp (neg_eq_zero.mp hre)).resolve_left h2
    have hre0 : (D AlgA.elemJ).re = 0 := by
      have := congrArg AlgA.imJ hsq
      simp only [AlgA.add_imJ, AlgA.mul_imJ, AlgA.elemJ_re, AlgA.elemJ_imI, AlgA.elemJ_imJ,
        AlgA.zero_imJ, himI] at this
      have h2 : (2 : F) ≠ 0 := two_ne_zero
      have h2d : (2 : F) * (D AlgA.elemJ).re = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2d).resolve_left h2
    ext <;> simp [hre0, himI, himJ]
  apply LinearMap.ext
  intro x
  rw [AlgA.eq_re_smul_add x]
  simp [map_add, map_smul, h1, hI, hJ]

/-- The automorphism group of `AlgA F` over any field extension `F / ℝ` is trivial
(Theorem 7.1). -/
theorem algEquiv_eq_refl {F : Type*} [Field F] [Algebra ℝ F]
    (φ : AlgA F ≃ₙₐ[F] AlgA F) : φ = NonUnitalAlgEquiv.refl F (AlgA F) := by
  have : CharZero F := charZero_of_algebra_real F
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h1 : φ 1 = 1 := by
    have hsurj : φ (φ.symm 1) = 1 := φ.apply_symm_apply 1
    calc
      φ 1 = φ 1 * 1 := (mul_one _).symm
      _ = φ 1 * φ (φ.symm 1) := by rw [hsurj]
      _ = φ (1 * φ.symm 1) := (map_mul φ _ _).symm
      _ = 1 := by rw [one_mul, hsurj]
  let e : AlgA F ≃ₗ[F] AlgA F :=
    { toFun := φ
      invFun := φ.symm
      left_inv := φ.left_inv
      right_inv := φ.right_inv
      map_add' := map_add φ
      map_smul' := map_smul φ }
  have htrL : ∀ x : AlgA F, 3 * (φ x).re + (φ x).imJ = 3 * x.re + x.imJ := by
    intro x
    have hconj : e.conj (leftMulEnd x) = leftMulEnd (φ x) := by
      apply LinearMap.ext
      intro y
      rw [LinearEquiv.conj_apply]
      change φ (x * φ.symm y) = φ x * y
      rw [map_mul, φ.apply_symm_apply]
    have htr := LinearMap.trace_conj' (leftMulEnd x) e
    rw [hconj, trace_leftMulEnd, trace_leftMulEnd] at htr
    exact htr
  have htrR : ∀ x : AlgA F, 3 * (φ x).re + (φ x).imI = 3 * x.re + x.imI := by
    intro x
    have hconj : e.conj (rightMulEnd x) = rightMulEnd (φ x) := by
      apply LinearMap.ext
      intro y
      rw [LinearEquiv.conj_apply]
      change φ (φ.symm y * x) = y * φ x
      rw [map_mul, φ.apply_symm_apply]
    have htr := LinearMap.trace_conj' (rightMulEnd x) e
    rw [hconj, trace_rightMulEnd, trace_rightMulEnd] at htr
    exact htr
  have hI : φ AlgA.elemI = AlgA.elemI := by
    set p := φ AlgA.elemI
    have hpL : p.imJ = -3 * p.re := by
      have h := htrL AlgA.elemI
      simp only [AlgA.elemI_re, AlgA.elemI_imJ, mul_zero, add_zero] at h
      linear_combination h
    have hpR : p.imI = 1 - 3 * p.re := by
      have h := htrR AlgA.elemI
      simp only [AlgA.elemI_re, AlgA.elemI_imI, mul_zero, zero_add] at h
      linear_combination h
    have hpsq : p * p = -1 := by
      calc
        p * p = φ (AlgA.elemI * AlgA.elemI) := (map_mul φ _ _).symm
        _ = φ (-1) := by rw [AlgA.elemI_mul_elemI]
        _ = -1 := by rw [map_neg, h1]
    have hi1 : 3 * p.re ^ 2 - p.re = 0 := by
      have := congrArg AlgA.imI hpsq
      simp only [AlgA.mul_imI, AlgA.neg_imI, AlgA.one_imI, neg_zero, hpL, hpR] at this
      linear_combination this
    have hi2 : 3 * p.re ^ 2 - 3 * p.re = 0 := by
      have := congrArg AlgA.imJ hpsq
      simp only [AlgA.mul_imJ, AlgA.neg_imJ, AlgA.one_imJ, neg_zero, hpL, hpR] at this
      linear_combination this
    have hre0 : p.re = 0 := by
      have h2a : (2 : F) * p.re = 0 := by linear_combination hi1 - hi2
      exact (mul_eq_zero.mp h2a).resolve_left h2
    ext <;> simp [p, hpL, hpR, hre0]
  have hJ : φ AlgA.elemJ = AlgA.elemJ := by
    set q := φ AlgA.elemJ
    have hqL : q.imJ = 1 - 3 * q.re := by
      have h := htrL AlgA.elemJ
      simp only [AlgA.elemJ_re, AlgA.elemJ_imJ, mul_zero, zero_add] at h
      linear_combination h
    have hqR : q.imI = -3 * q.re := by
      have h := htrR AlgA.elemJ
      simp only [AlgA.elemJ_re, AlgA.elemJ_imI, mul_zero, add_zero] at h
      linear_combination h
    have hqsq : q * q = -1 := by
      calc
        q * q = φ (AlgA.elemJ * AlgA.elemJ) := (map_mul φ _ _).symm
        _ = φ (-1) := by rw [AlgA.elemJ_mul_elemJ]
        _ = -1 := by rw [map_neg, h1]
    have hj1 : 3 * q.re ^ 2 - 3 * q.re = 0 := by
      have := congrArg AlgA.imI hqsq
      simp only [AlgA.mul_imI, AlgA.neg_imI, AlgA.one_imI, neg_zero, hqL, hqR] at this
      linear_combination this
    have hj2 : 3 * q.re ^ 2 - q.re = 0 := by
      have := congrArg AlgA.imJ hqsq
      simp only [AlgA.mul_imJ, AlgA.neg_imJ, AlgA.one_imJ, neg_zero, hqL, hqR] at this
      linear_combination this
    have hre0 : q.re = 0 := by
      have h2d : (2 : F) * q.re = 0 := by linear_combination hj2 - hj1
      exact (mul_eq_zero.mp h2d).resolve_left h2
    ext <;> simp [q, hqL, hqR, hre0]
  apply NonUnitalAlgEquiv.ext
  intro x
  rw [AlgA.eq_re_smul_add x]
  simp [map_add, map_smul, h1, hI, hJ]

/-- Over `ℝ`, every derivation of `AlgA ℝ` is zero (Theorem 7.1). -/
theorem derivation_real_eq_zero {D : Module.End ℝ (AlgA ℝ)} (hD : IsAlgDerivation ℝ D) :
    D = 0 :=
  derivation_eq_zero hD

/-- Over `ℂ`, every `ℂ`-linear derivation of `AlgA ℂ` is zero (Theorem 7.1). -/
theorem derivation_complex_eq_zero {D : Module.End ℂ (AlgA ℂ)} (hD : IsAlgDerivation ℂ D) :
    D = 0 :=
  derivation_eq_zero hD

/-- Over `ℝ`, the automorphism group of `AlgA ℝ` is trivial (Theorem 7.1). -/
theorem algEquiv_real_eq_refl (φ : AlgA ℝ ≃ₙₐ[ℝ] AlgA ℝ) :
    φ = NonUnitalAlgEquiv.refl ℝ (AlgA ℝ) :=
  algEquiv_eq_refl φ

/-- Over `ℂ`, the `ℂ`-linear automorphism group of `AlgA ℂ` is trivial (Theorem 7.1). -/
theorem algEquiv_complex_eq_refl (φ : AlgA ℂ ≃ₙₐ[ℂ] AlgA ℂ) :
    φ = NonUnitalAlgEquiv.refl ℂ (AlgA ℂ) :=
  algEquiv_eq_refl φ

end Symmetries

/-! ### Proposition 7.2: Antiinvolution and non-structurability -/

section AntiInvolution

variable {R : Type*}

/-- The canonical coordinate-swapping antiinvolution `(a, b, c)* = (a, c, b)` on `AlgA R`
(`eq:star`). -/
@[expose]
def starMap (x : AlgA R) : AlgA R :=
  ⟨x.re, x.imJ, x.imI⟩

theorem starMap_def : (starMap : AlgA R → AlgA R) = fun x ↦ ⟨x.re, x.imJ, x.imI⟩ :=
  rfl

@[simp] theorem starMap_re (x : AlgA R) : (starMap x).re = x.re := rfl
@[simp] theorem starMap_imI (x : AlgA R) : (starMap x).imI = x.imJ := rfl
@[simp] theorem starMap_imJ (x : AlgA R) : (starMap x).imJ = x.imI := rfl

instance [CommRing R] : StarRing (AlgA R) where
  star := starMap
  star_involutive x := by ext <;> rfl
  star_mul x y := by ext <;> simp [starMap] <;> ring
  star_add x y := by ext <;> rfl

instance [CommRing R] : StructurableAlgebra.IsLinearStar R (AlgA R) where
  star_smul r x := by ext <;> rfl

@[simp] theorem star_re [CommRing R] (x : AlgA R) : (star x).re = x.re := rfl
@[simp] theorem star_imI [CommRing R] (x : AlgA R) : (star x).imI = x.imJ := rfl
@[simp] theorem star_imJ [CommRing R] (x : AlgA R) : (star x).imJ = x.imI := rfl

/-- Over every field extension `F / ℝ`, `star` is the unique `F`-linear antiautomorphism of
`AlgA F` (Proposition 7.2). -/
theorem unique_antiAut {F : Type*} [Field F] [Algebra ℝ F]
    (σ : AlgA F ≃ₗ[F] AlgA F) (hσ : ∀ x y : AlgA F, σ (x * y) = σ y * σ x) :
    ∀ x : AlgA F, σ x = star x := by
  let φ : AlgA F ≃ₙₐ[F] AlgA F :=
    { toFun := fun x ↦ star (σ x)
      invFun := fun x ↦ σ.symm (star x)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_mul' := fun x y ↦ by rw [hσ, star_mul]
      map_add' := fun x y ↦ by rw [map_add, star_add]
      map_smul' := fun c x ↦ by ext <;> simp }
  have hφ := algEquiv_eq_refl φ
  intro x
  have hx : star (σ x) = x := DFunLike.congr_fun hφ x
  calc
    σ x = star (star (σ x)) := (star_star _).symm
    _ = star x := congrArg star hx

/-- The Hermitian subspace of `(AlgA F, star)` equals `span_F {1, i + j}` (Proposition 7.2). -/
theorem hermitianSubmodule_eq {F : Type*} [Field F] :
    StructurableAlgebra.hermitianSubmodule F (AlgA F) =
      Submodule.span F {(1 : AlgA F), AlgA.elemI + AlgA.elemJ} := by
  apply le_antisymm
  · intro x hx
    rw [← SetLike.mem_coe, StructurableAlgebra.hermitianSubmodule_def, Set.mem_ofPred_eq] at hx
    have him : x.imJ = x.imI := congrArg AlgA.imI hx
    have hdecomp : x = x.re • (1 : AlgA F) + x.imI • (AlgA.elemI + AlgA.elemJ) := by
      ext <;> simp [him]
    rw [hdecomp]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Submodule.span_le, Set.pair_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [StructurableAlgebra.hermitianSubmodule_def, Set.mem_ofPred_eq]
      ext <;> simp
    · rw [StructurableAlgebra.hermitianSubmodule_def, Set.mem_ofPred_eq]
      ext <;> simp

/-- The skew-Hermitian subspace of `(AlgA F, star)` equals `span_F {i - j}` (Proposition 7.2). -/
theorem skewSubmodule_eq {F : Type*} [Field F] [Algebra ℝ F] :
    StructurableAlgebra.skewSubmodule F (AlgA F) =
      Submodule.span F {AlgA.elemI - AlgA.elemJ} := by
  have : CharZero F := charZero_of_algebra_real F
  apply le_antisymm
  · intro x hx
    rw [← SetLike.mem_coe, StructurableAlgebra.skewSubmodule_def, Set.mem_ofPred_eq] at hx
    have hre : x.re = -x.re := congrArg AlgA.re hx
    have him : x.imJ = -x.imI := congrArg AlgA.imI hx
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have h2a : (2 : F) * x.re = 0 := by linear_combination hre
    have hre0 : x.re = 0 := (mul_eq_zero.mp h2a).resolve_left h2
    have hdecomp : x = x.imI • (AlgA.elemI - AlgA.elemJ) := by
      ext <;> simp [hre0, him]
    rw [hdecomp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, ← SetLike.mem_coe,
      StructurableAlgebra.skewSubmodule_def, Set.mem_ofPred_eq]
    ext <;> simp

/-- For every field extension `F / ℝ`, `AlgA F` admits no `F`-linear involution making it
structurable (Proposition 7.2, `eq:structurable`). -/
theorem not_isStructurable {F : Type*} [Field F] [Algebra ℝ F]
    (instStar : StarRing (AlgA F))
    (instLin : @StructurableAlgebra.IsLinearStar F (AlgA F) _ instStar.toStar) :
    ¬ @StructurableAlgebra.IsStructurable F (AlgA F) _ _ instStar _ _ _ := by
  have : CharZero F := charZero_of_algebra_real F
  intro hStruct
  let σ : AlgA F ≃ₗ[F] AlgA F :=
    { toFun := @star (AlgA F) instStar.toStar
      invFun := @star (AlgA F) instStar.toStar
      left_inv := @star_star (AlgA F) instStar.toInvolutiveStar
      right_inv := @star_star (AlgA F) instStar.toInvolutiveStar
      map_add' := @star_add (AlgA F) _ instStar.toStarAddMonoid
      map_smul' := instLin.star_smul }
  have hstar_eq : ∀ x : AlgA F, σ x = starMap x :=
    unique_antiAut σ (@star_mul (AlgA F) _ instStar.toStarMul)
  have hs (x : AlgA F) :
      @star (AlgA F)
        (@InvolutiveStar.toStar (AlgA F)
          (@StarAddMonoid.toInvolutiveStar (AlgA F) _
            (@StarRing.toStarAddMonoid (AlgA F) _ instStar))) x =
      starMap x := hstar_eq x
  have hid :=
    (@StructurableAlgebra.isStructurable_iff F (AlgA F) _ _ instStar _ _ _ instLin).mp
      hStruct 1 AlgA.elemI AlgA.elemI
  have hval := LinearMap.congr_fun hid AlgA.elemI
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    StructurableAlgebra.leftOp_def, StructurableAlgebra.tripleOp_def,
    LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hs] at hval
  have hre := congrArg AlgA.re hval
  simp [starMap] at hre
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  apply h2
  linear_combination -hre

end AntiInvolution

/-! ### Remark 7.3: Euclidean squared length and coordinate reflection -/

section CompositionRemark

/-- The standard Euclidean squared length `Q(a, b, c) = a^2 + b^2 + c^2` on `AlgA ℝ`
(Remark 7.3). -/
@[expose]
def euclideanNorm (x : AlgA ℝ) : ℝ :=
  x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2

theorem euclideanNorm_def :
    euclideanNorm = fun x : AlgA ℝ ↦ x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 := rfl

@[simp]
theorem euclideanNorm_apply (x : AlgA ℝ) :
    euclideanNorm x = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 := rfl

theorem euclideanNorm_elemI : euclideanNorm AlgA.elemI = 1 := by
  simp [euclideanNorm]

theorem euclideanNorm_elemJ : euclideanNorm AlgA.elemJ = 1 := by
  simp [euclideanNorm]

theorem euclideanNorm_elemI_mul_elemJ : euclideanNorm (AlgA.elemI * AlgA.elemJ) = 0 := by
  simp [euclideanNorm]

/-- `AlgA ℝ` admits no positive-definite multiplicative quadratic form (Remark 7.3). -/
theorem no_posDef_multiplicative_quadForm :
    ¬ ∃ Q : QuadraticForm ℝ (AlgA ℝ),
      (∀ x : AlgA ℝ, x ≠ 0 → 0 < Q x) ∧ (∀ x y : AlgA ℝ, Q (x * y) = Q x * Q y) := by
  rintro ⟨Q, hpos, hmul⟩
  have hi : (AlgA.elemI : AlgA ℝ) ≠ 0 := by
    intro h
    have := congrArg AlgA.imI h
    simp at this
  have hj : (AlgA.elemJ : AlgA ℝ) ≠ 0 := by
    intro h
    have := congrArg AlgA.imJ h
    simp at this
  have hprod_pos : 0 < Q AlgA.elemI * Q AlgA.elemJ :=
    mul_pos (hpos _ hi) (hpos _ hj)
  have hprod_zero : Q AlgA.elemI * Q AlgA.elemJ = 0 := by
    rw [← hmul, AlgA.elemI_mul_elemJ, map_zero]
  linarith

/-- The coordinate reflection `x^\dagger = (a, -b, -c)` on `AlgA ℝ` (Remark 7.3). -/
@[expose]
def reflectIm (x : AlgA ℝ) : AlgA ℝ :=
  ⟨x.re, -x.imI, -x.imJ⟩

theorem reflectIm_def :
    reflectIm = fun x : AlgA ℝ ↦ ⟨x.re, -x.imI, -x.imJ⟩ := rfl

@[simp] theorem reflectIm_re (x : AlgA ℝ) : (reflectIm x).re = x.re := rfl
@[simp] theorem reflectIm_imI (x : AlgA ℝ) : (reflectIm x).imI = -x.imI := rfl
@[simp] theorem reflectIm_imJ (x : AlgA ℝ) : (reflectIm x).imJ = -x.imJ := rfl

/-- Coordinate identity `x * x^\dagger = Q(x) • 1 - b c (i + j)` (Remark 7.3). -/
theorem mul_reflectIm (x : AlgA ℝ) :
    x * reflectIm x =
      euclideanNorm x • (1 : AlgA ℝ) - (x.imI * x.imJ) • (AlgA.elemI + AlgA.elemJ) := by
  ext <;> simp [euclideanNorm] <;> ring

/-- The reflection `reflectIm` is not an antiautomorphism of `AlgA ℝ` (Remark 7.3). -/
theorem reflectIm_not_antiMul :
    reflectIm (AlgA.elemI * AlgA.elemJ) ≠ reflectIm AlgA.elemJ * reflectIm AlgA.elemI := by
  intro h
  have him := congrArg AlgA.imI h
  simp at him

end CompositionRemark

/-! ### Section 8: Automatic Lie-admissibility, commutator Lie algebra, and other identities -/

section AutomaticLieAdmissible

private def commBracket {A : Type*} [NonAssocRing A] (x y : A) : A := x * y - y * x

private def commJacobiator {A : Type*} [NonAssocRing A] (x y z : A) : A :=
  commBracket x (commBracket y z) + commBracket y (commBracket z x) +
    commBracket z (commBracket x y)

private lemma commBracket_add_left {A : Type*} [NonAssocRing A] (x₁ x₂ y : A) :
    commBracket (x₁ + x₂) y = commBracket x₁ y + commBracket x₂ y := by
  simp only [commBracket, add_mul, mul_add]; abel

private lemma commBracket_add_right {A : Type*} [NonAssocRing A] (x y₁ y₂ : A) :
    commBracket x (y₁ + y₂) = commBracket x y₁ + commBracket x y₂ := by
  simp only [commBracket, mul_add, add_mul]; abel

private lemma commBracket_smul_left {A : Type*} [NonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (r : ℝ) (x y : A) :
    commBracket (r • x) y = r • commBracket x y := by
  simp [commBracket, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma commBracket_smul_right {A : Type*} [NonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (r : ℝ) (x y : A) :
    commBracket x (r • y) = r • commBracket x y := by
  simp [commBracket, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma commBracket_self {A : Type*} [NonAssocRing A] (x : A) :
    commBracket x x = 0 := sub_self _

private lemma commBracket_skew {A : Type*} [NonAssocRing A] (x y : A) :
    commBracket x y = -commBracket y x := by simp [commBracket, neg_sub]

private lemma commBracket_one_left {A : Type*} [NonAssocRing A] (x : A) :
    commBracket 1 x = 0 := by simp [commBracket]

private lemma commBracket_one_right {A : Type*} [NonAssocRing A] (x : A) :
    commBracket x 1 = 0 := by simp [commBracket]

private lemma commBracket_zero_right {A : Type*} [NonAssocRing A] (x : A) :
    commBracket x 0 = 0 := by simp [commBracket]

private lemma commJacobiator_add_left {A : Type*} [NonAssocRing A] (x₁ x₂ y z : A) :
    commJacobiator (x₁ + x₂) y z = commJacobiator x₁ y z + commJacobiator x₂ y z := by
  simp only [commJacobiator, commBracket_add_left, commBracket_add_right]; abel

private lemma commJacobiator_add_middle {A : Type*} [NonAssocRing A] (x y₁ y₂ z : A) :
    commJacobiator x (y₁ + y₂) z = commJacobiator x y₁ z + commJacobiator x y₂ z := by
  simp only [commJacobiator, commBracket_add_left, commBracket_add_right]; abel

private lemma commJacobiator_add_right {A : Type*} [NonAssocRing A] (x y z₁ z₂ : A) :
    commJacobiator x y (z₁ + z₂) = commJacobiator x y z₁ + commJacobiator x y z₂ := by
  simp only [commJacobiator, commBracket_add_left, commBracket_add_right]; abel

private lemma commJacobiator_smul_left {A : Type*} [NonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (r : ℝ) (x y z : A) :
    commJacobiator (r • x) y z = r • commJacobiator x y z := by
  simp only [commJacobiator, commBracket_smul_left, commBracket_smul_right, smul_add]

private lemma commJacobiator_smul_middle {A : Type*} [NonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (r : ℝ) (x y z : A) :
    commJacobiator x (r • y) z = r • commJacobiator x y z := by
  simp only [commJacobiator, commBracket_smul_left, commBracket_smul_right, smul_add]

private lemma commJacobiator_smul_right {A : Type*} [NonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (r : ℝ) (x y z : A) :
    commJacobiator x y (r • z) = r • commJacobiator x y z := by
  simp only [commJacobiator, commBracket_smul_left, commBracket_smul_right, smul_add]

private lemma commJacobiator_one_left {A : Type*} [NonAssocRing A] (y z : A) :
    commJacobiator 1 y z = 0 := by
  simp [commJacobiator, commBracket_one_left, commBracket_one_right, commBracket_zero_right]

private lemma commJacobiator_one_middle {A : Type*} [NonAssocRing A] (x z : A) :
    commJacobiator x 1 z = 0 := by
  simp [commJacobiator, commBracket_one_left, commBracket_one_right, commBracket_zero_right]

private lemma commJacobiator_one_right {A : Type*} [NonAssocRing A] (x y : A) :
    commJacobiator x y 1 = 0 := by
  simp [commJacobiator, commBracket_one_left, commBracket_one_right, commBracket_zero_right]

private lemma commJacobiator_self_left {A : Type*} [NonAssocRing A] (x z : A) :
    commJacobiator x x z = 0 := by
  simp only [commJacobiator, commBracket_self, commBracket_skew z x, commBracket_zero_right]
  have hneg : commBracket x (-commBracket x z) = -commBracket x (commBracket x z) := by
    simp only [commBracket, mul_neg, neg_mul]; abel
  rw [hneg]; abel

private lemma commJacobiator_self_outer {A : Type*} [NonAssocRing A] (x y : A) :
    commJacobiator x y x = 0 := by
  have hcyc : commJacobiator x y x = commJacobiator x x y := by simp only [commJacobiator]; abel
  rw [hcyc, commJacobiator_self_left]

private lemma commJacobiator_self_right {A : Type*} [NonAssocRing A] (x y : A) :
    commJacobiator x y y = 0 := by
  have hcyc : commJacobiator x y y = commJacobiator y y x := by simp only [commJacobiator]; abel
  rw [hcyc, commJacobiator_self_left]

private lemma commJacobiator_eq_zero_of_span_one {A : Type*} [NonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (u v : A)
    (hspan : ∀ x : A, ∃ a b c : ℝ, x = a • (1 : A) + b • u + c • v) (x y z : A) :
    commJacobiator x y z = 0 := by
  rcases hspan x with ⟨a₁, b₁, c₁, rfl⟩
  rcases hspan y with ⟨a₂, b₂, c₂, rfl⟩
  rcases hspan z with ⟨a₃, b₃, c₃, rfl⟩
  simp only [commJacobiator_add_left, commJacobiator_add_middle, commJacobiator_add_right,
    commJacobiator_smul_left, commJacobiator_smul_middle, commJacobiator_smul_right,
    commJacobiator_one_left, commJacobiator_one_middle, commJacobiator_one_right,
    commJacobiator_self_left, commJacobiator_self_outer, commJacobiator_self_right,
    smul_zero, add_zero]

private lemma span_one_of_basis_swap {A : Type*} [NonAssocRing A] [Module ℝ A]
    (u₀ u₁ u₂ : A) (c₀ c₁ c₂ : ℝ) (h1 : (1 : A) = c₀ • u₀ + c₁ • u₁ + c₂ • u₂) (hc₀ : c₀ ≠ 0)
    (hspan : ∀ x : A, ∃ a₀ a₁ a₂ : ℝ, x = a₀ • u₀ + a₁ • u₁ + a₂ • u₂) :
    ∀ x : A, ∃ a b c : ℝ, x = a • (1 : A) + b • u₁ + c • u₂ := by
  have h0 : c₀ • u₀ = (1 : A) - c₁ • u₁ - c₂ • u₂ := by
    calc
      c₀ • u₀ = (c₀ • u₀ + c₁ • u₁ + c₂ • u₂) - c₁ • u₁ - c₂ • u₂ := by module
      _ = (1 : A) - c₁ • u₁ - c₂ • u₂ := by rw [← h1]
  have hu₀ : u₀ = c₀⁻¹ • ((1 : A) - c₁ • u₁ - c₂ • u₂) := by
    rw [← h0, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  intro x
  rcases hspan x with ⟨a₀, a₁, a₂, hx⟩
  refine ⟨a₀ * c₀⁻¹, a₁ - a₀ * c₀⁻¹ * c₁, a₂ - a₀ * c₀⁻¹ * c₂, ?_⟩
  rw [hx, hu₀]
  simp only [smul_sub, smul_smul, mul_assoc]
  module

/-- Every three-dimensional real algebra with a two-sided unit is Lie-admissible
(Proposition 8.1). -/
theorem automatic_lie_admissible_dim_three (A : Type*) [NonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (hdim : Module.finrank ℝ A = 3) :
    ∀ x y z : A,
      (x * (y * z - z * y) - (y * z - z * y) * x) +
      (y * (z * x - x * z) - (z * x - x * z) * y) +
      (z * (x * y - y * x) - (x * y - y * x) * z) = 0 := by
  have hpos : 0 < Module.finrank ℝ A := by rw [hdim]; decide
  have : Nontrivial A := Module.nontrivial_of_finrank_pos hpos
  have : Module.Finite ℝ A := Module.finite_of_finrank_pos hpos
  let b : Module.Basis (Fin 3) ℝ A := Module.finBasisOfFinrankEq ℝ A hdim
  have h1 : (1 : A) = b.repr 1 0 • b 0 + b.repr 1 1 • b 1 + b.repr 1 2 • b 2 := by
    conv_lhs => rw [← b.sum_repr 1]
    rw [Fin.sum_univ_three]
  have hspan : ∀ x : A, ∃ a₀ a₁ a₂ : ℝ, x = a₀ • b 0 + a₁ • b 1 + a₂ • b 2 := by
    intro x
    refine ⟨b.repr x 0, b.repr x 1, b.repr x 2, ?_⟩
    conv_lhs => rw [← b.sum_repr x]
    rw [Fin.sum_univ_three]
  have hne : b.repr 1 0 ≠ 0 ∨ b.repr 1 1 ≠ 0 ∨ b.repr 1 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hc0, hc1, hc2⟩
    rw [hc0, hc1, hc2] at h1
    simp only [zero_smul, add_zero] at h1
    exact one_ne_zero h1
  rcases hne with hc0 | hc1 | hc2
  · exact commJacobiator_eq_zero_of_span_one (b 1) (b 2)
      (span_one_of_basis_swap (b 0) (b 1) (b 2) (b.repr 1 0) (b.repr 1 1) (b.repr 1 2)
        h1 hc0 hspan)
  · refine commJacobiator_eq_zero_of_span_one (b 0) (b 2)
      (span_one_of_basis_swap (b 1) (b 0) (b 2) (b.repr 1 1) (b.repr 1 0) (b.repr 1 2)
        ?_ hc1 fun x ↦ ?_)
    · conv_lhs => rw [h1]
      module
    · rcases hspan x with ⟨a₀, a₁, a₂, hx⟩
      exact ⟨a₁, a₀, a₂, by rw [hx]; module⟩
  · refine commJacobiator_eq_zero_of_span_one (b 0) (b 1)
      (span_one_of_basis_swap (b 2) (b 0) (b 1) (b.repr 1 2) (b.repr 1 0) (b.repr 1 1)
        ?_ hc2 fun x ↦ ?_)
    · conv_lhs => rw [h1]
      module
    · rcases hspan x with ⟨a₀, a₁, a₂, hx⟩
      exact ⟨a₂, a₀, a₁, by rw [hx]; module⟩

end AutomaticLieAdmissible

/-! ### Theorem 8.2: Commutator Lie algebra `ℬ⁻ ≃ ℝ ⊕ aff(1)` -/

section CommutatorLieAlgebra

/-- Closed commutator formula `[x, y] = (c e - f b)(i + j)` in `AlgA ℝ` (`eq:commutator`). -/
theorem commutator_formula (x y : AlgA ℝ) :
    x * y - y * x = (x.imJ * y.imI - x.imI * y.imJ) • (AlgA.elemI + AlgA.elemJ) := by
  ext <;> simp <;> ring

instance : LieAdmissibleRing (AlgA ℝ) where
  assoc_def x y z := by
    rw [associator_formula, associator_formula, associator_formula,
      associator_formula, associator_formula, associator_formula]
    ext <;> simp <;> ring

instance : LieAdmissibleAlgebra ℝ (AlgA ℝ) where

/-- `AlgA ℝ` is Malcev-admissible with respect to the commutator bracket (Theorem 8.2). -/
theorem algA_malcevAdmissible : ∀ x y z t : AlgA ℝ, sagleDefect x y z t = 0 := by
  intro x y z t
  rw [sagleDefect_apply]
  have hbr : ∀ u v : AlgA ℝ, ⁅u, v⁆ = u * v - v * u := fun _ _ ↦ rfl
  simp only [hbr]
  ext <;> simp <;> ring

/-- The commutator Lie algebra `ℬ⁻` of `AlgA ℝ` equipped with `[x, y] = x * y - y * x`
(Theorem 8.2). -/
@[ext]
structure CommutatorAlgA where
  /-- Coordinate along the unit `1`. -/
  re : ℝ
  /-- Coordinate along `i`. -/
  imI : ℝ
  /-- Coordinate along `j`. -/
  imJ : ℝ

namespace CommutatorAlgA

instance : Zero CommutatorAlgA := ⟨⟨0, 0, 0⟩⟩
instance : One CommutatorAlgA := ⟨⟨1, 0, 0⟩⟩
instance : Add CommutatorAlgA := ⟨fun x y ↦ ⟨x.re + y.re, x.imI + y.imI, x.imJ + y.imJ⟩⟩
instance : Neg CommutatorAlgA := ⟨fun x ↦ ⟨-x.re, -x.imI, -x.imJ⟩⟩
instance : Sub CommutatorAlgA := ⟨fun x y ↦ ⟨x.re - y.re, x.imI - y.imI, x.imJ - y.imJ⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S CommutatorAlgA :=
  ⟨fun s x ↦ ⟨s • x.re, s • x.imI, s • x.imJ⟩⟩
instance : Bracket CommutatorAlgA CommutatorAlgA :=
  ⟨fun x y ↦ ⟨0, x.imJ * y.imI - x.imI * y.imJ, x.imJ * y.imI - x.imI * y.imJ⟩⟩

@[simp] theorem zero_re : (0 : CommutatorAlgA).re = 0 := rfl
@[simp] theorem zero_imI : (0 : CommutatorAlgA).imI = 0 := rfl
@[simp] theorem zero_imJ : (0 : CommutatorAlgA).imJ = 0 := rfl
@[simp] theorem one_re : (1 : CommutatorAlgA).re = 1 := rfl
@[simp] theorem one_imI : (1 : CommutatorAlgA).imI = 0 := rfl
@[simp] theorem one_imJ : (1 : CommutatorAlgA).imJ = 0 := rfl
@[simp] theorem add_re (x y : CommutatorAlgA) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_imI (x y : CommutatorAlgA) : (x + y).imI = x.imI + y.imI := rfl
@[simp] theorem add_imJ (x y : CommutatorAlgA) : (x + y).imJ = x.imJ + y.imJ := rfl
@[simp] theorem neg_re (x : CommutatorAlgA) : (-x).re = -x.re := rfl
@[simp] theorem neg_imI (x : CommutatorAlgA) : (-x).imI = -x.imI := rfl
@[simp] theorem neg_imJ (x : CommutatorAlgA) : (-x).imJ = -x.imJ := rfl
@[simp] theorem sub_re (x y : CommutatorAlgA) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_imI (x y : CommutatorAlgA) : (x - y).imI = x.imI - y.imI := rfl
@[simp] theorem sub_imJ (x y : CommutatorAlgA) : (x - y).imJ = x.imJ - y.imJ := rfl
@[simp] theorem smul_re {S : Type*} [SMul S ℝ] (s : S) (x : CommutatorAlgA) :
    (s • x).re = s • x.re := rfl
@[simp] theorem smul_imI {S : Type*} [SMul S ℝ] (s : S) (x : CommutatorAlgA) :
    (s • x).imI = s • x.imI := rfl
@[simp] theorem smul_imJ {S : Type*} [SMul S ℝ] (s : S) (x : CommutatorAlgA) :
    (s • x).imJ = s • x.imJ := rfl
@[simp] theorem lie_re (x y : CommutatorAlgA) : ⁅x, y⁆.re = 0 := rfl
@[simp] theorem lie_imI (x y : CommutatorAlgA) : ⁅x, y⁆.imI = x.imJ * y.imI - x.imI * y.imJ := rfl
@[simp] theorem lie_imJ (x y : CommutatorAlgA) : ⁅x, y⁆.imJ = x.imJ * y.imI - x.imI * y.imJ := rfl

instance : AddCommGroup CommutatorAlgA where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp <;> ring
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [Nat.cast_add] <;> ring
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ CommutatorAlgA where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance : LieRing CommutatorAlgA where
  add_lie _ _ _ := by ext <;> simp <;> ring
  lie_add _ _ _ := by ext <;> simp <;> ring
  lie_self _ := by ext <;> simp <;> ring
  leibniz_lie _ _ _ := by ext <;> simp <;> ring

instance : LieAlgebra ℝ CommutatorAlgA where
  lie_smul _ _ _ := by ext <;> simp <;> ring

/-- Canonical `ℝ`-linear identification of `CommutatorAlgA` with `AlgA ℝ`. -/
@[expose]
def toAlgA : CommutatorAlgA ≃ₗ[ℝ] AlgA ℝ where
  toFun x := ⟨x.re, x.imI, x.imJ⟩
  invFun y := ⟨y.re, y.imI, y.imJ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toAlgA_apply (x : CommutatorAlgA) : toAlgA x = ⟨x.re, x.imI, x.imJ⟩ := rfl
@[simp] theorem toAlgA_symm_apply (y : AlgA ℝ) : toAlgA.symm y = ⟨y.re, y.imI, y.imJ⟩ := rfl

theorem toAlgA_bracket (x y : CommutatorAlgA) :
    toAlgA ⁅x, y⁆ = toAlgA x * toAlgA y - toAlgA y * toAlgA x := by
  ext <;> simp <;> ring

end CommutatorAlgA

/-- The two-dimensional nonabelian real Lie algebra `aff(1)` with bracket
`[(a₁, b₁), (a₂, b₂)] = (0, a₁ b₂ - a₂ b₁)` (Theorem 8.2). -/
@[ext]
structure Aff1LieAlg where
  /-- First coordinate (dilation direction). -/
  fst : ℝ
  /-- Second coordinate (translation / derived ideal direction). -/
  snd : ℝ

namespace Aff1LieAlg

instance : Zero Aff1LieAlg := ⟨⟨0, 0⟩⟩
instance : Add Aff1LieAlg := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg Aff1LieAlg := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance : Sub Aff1LieAlg := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S Aff1LieAlg := ⟨fun s x ↦ ⟨s • x.fst, s • x.snd⟩⟩
instance : Bracket Aff1LieAlg Aff1LieAlg := ⟨fun x y ↦ ⟨0, x.fst * y.snd - y.fst * x.snd⟩⟩

@[simp] theorem zero_fst : (0 : Aff1LieAlg).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : Aff1LieAlg).snd = 0 := rfl
@[simp] theorem add_fst (x y : Aff1LieAlg) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : Aff1LieAlg) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : Aff1LieAlg) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : Aff1LieAlg) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst (x y : Aff1LieAlg) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd (x y : Aff1LieAlg) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem smul_fst {S : Type*} [SMul S ℝ] (s : S) (x : Aff1LieAlg) :
    (s • x).fst = s • x.fst := rfl
@[simp] theorem smul_snd {S : Type*} [SMul S ℝ] (s : S) (x : Aff1LieAlg) :
    (s • x).snd = s • x.snd := rfl
@[simp] theorem lie_fst (x y : Aff1LieAlg) : ⁅x, y⁆.fst = 0 := rfl
@[simp] theorem lie_snd (x y : Aff1LieAlg) : ⁅x, y⁆.snd = x.fst * y.snd - y.fst * x.snd := rfl

instance : AddCommGroup Aff1LieAlg where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp <;> ring
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [Nat.cast_add] <;> ring
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ Aff1LieAlg where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance : LieRing Aff1LieAlg where
  add_lie _ _ _ := by ext <;> simp; ring
  lie_add _ _ _ := by ext <;> simp; ring
  lie_self _ := by ext <;> simp
  leibniz_lie _ _ _ := by ext <;> simp; ring

instance : LieAlgebra ℝ Aff1LieAlg where
  lie_smul _ _ _ := by ext <;> simp; ring

/-- Canonical `ℝ`-linear equivalence `Aff1LieAlg ≃ₗ[ℝ] ℝ × ℝ`. -/
@[expose]
def toProd : Aff1LieAlg ≃ₗ[ℝ] ℝ × ℝ where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toProd_apply (x : Aff1LieAlg) : toProd x = (x.fst, x.snd) := rfl
@[simp] theorem toProd_symm_apply (p : ℝ × ℝ) : toProd.symm p = ⟨p.1, p.2⟩ := rfl

end Aff1LieAlg

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Lie algebra isomorphism `CommutatorAlgA ≃ₗ⁅ℝ⁆ ℝ × Aff1LieAlg` sending `a 1 + b i + c j` to
`(a, (c - b, b))` (Theorem 8.2, `eq:aff-bracket`). -/
@[expose]
def commutatorLieEquiv : CommutatorAlgA ≃ₗ⁅ℝ⁆ ℝ × Aff1LieAlg where
  toFun x := (x.re, ⟨x.imJ - x.imI, x.imI⟩)
  invFun p := ⟨p.1, p.2.snd, p.2.fst + p.2.snd⟩
  left_inv x := by ext <;> simp
  right_inv p := by rcases p with ⟨r, u⟩; ext <;> simp
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp [mul_sub]
  map_lie' := by intro x y; ext <;> simp [Ring.lie_def] <;> ring

@[simp]
theorem commutatorLieEquiv_apply (x : CommutatorAlgA) :
    commutatorLieEquiv x = (x.re, ⟨x.imJ - x.imI, x.imI⟩) := rfl

@[simp]
theorem commutatorLieEquiv_symm_apply (p : ℝ × Aff1LieAlg) :
    commutatorLieEquiv.symm p = ⟨p.1, p.2.snd, p.2.fst + p.2.snd⟩ := rfl

/-- The center of `CommutatorAlgA` is `ℝ · 1` (Theorem 8.2). -/
theorem center_commutator_eq :
    LieAlgebra.center ℝ CommutatorAlgA = Submodule.span ℝ {(1 : CommutatorAlgA)} := by
  apply le_antisymm
  · intro x hx
    change ∀ y : CommutatorAlgA, ⁅y, x⁆ = 0 at hx
    have hi : x.imJ = 0 := by
      have h0 := congrArg CommutatorAlgA.imI (hx (⟨0, 1, 0⟩ : CommutatorAlgA))
      simp only [CommutatorAlgA.lie_imI, CommutatorAlgA.zero_imI] at h0
      linear_combination -h0
    have hj : x.imI = 0 := by
      have h0 := congrArg CommutatorAlgA.imI (hx (⟨0, 0, 1⟩ : CommutatorAlgA))
      simp only [CommutatorAlgA.lie_imI, CommutatorAlgA.zero_imI] at h0
      linear_combination h0
    have hdecomp : x = x.re • (1 : CommutatorAlgA) := by
      ext <;> simp [hi, hj]
    rw [hdecomp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    change ∀ y : CommutatorAlgA, ⁅y, (1 : CommutatorAlgA)⁆ = 0
    intro y
    ext <;> simp

/-- The derived algebra `[ℬ⁻, ℬ⁻]` is `ℝ · (i + j)` (Theorem 8.2). -/
theorem derivedSeries_commutator_one :
    LieAlgebra.derivedSeries ℝ CommutatorAlgA 1 =
      Submodule.span ℝ {(⟨0, 1, 1⟩ : CommutatorAlgA)} := by
  apply le_antisymm
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro z ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨x.imJ * y.imI - x.imI * y.imJ, ?_⟩
    ext <;> simp
  · rw [Submodule.span_singleton_le_iff_mem, LieAlgebra.coe_derivedSeries_one_eq]
    apply Submodule.subset_span
    refine ⟨⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ?_⟩
    ext <;> simp

/-- The second derived algebra `[[ℬ⁻, ℬ⁻], [ℬ⁻, ℬ⁻]]` vanishes (Theorem 8.2). -/
theorem derivedSeries_commutator_two :
    LieAlgebra.derivedSeries ℝ CommutatorAlgA 2 = ⊥ := by
  change ⁅LieAlgebra.derivedSeries ℝ CommutatorAlgA 1,
    LieAlgebra.derivedSeries ℝ CommutatorAlgA 1⁆ = ⊥
  rw [eq_bot_iff, LieSubmodule.lie_le_iff]
  intro x hx y hy
  have hx' : x ∈ (LieAlgebra.derivedSeries ℝ CommutatorAlgA 1 : Submodule ℝ CommutatorAlgA) := hx
  have hy' : y ∈ (LieAlgebra.derivedSeries ℝ CommutatorAlgA 1 : Submodule ℝ CommutatorAlgA) := hy
  rw [derivedSeries_commutator_one, Submodule.mem_span_singleton] at hx' hy'
  rcases hx' with ⟨r, rfl⟩
  rcases hy' with ⟨s, rfl⟩
  simp only [LieSubmodule.mem_bot, smul_lie, lie_smul, lie_self, smul_zero]

/-- `CommutatorAlgA` is solvable (Theorem 8.2). -/
theorem commutator_isSolvable : LieAlgebra.IsSolvable CommutatorAlgA :=
  LieAlgebra.IsSolvable.mk derivedSeries_commutator_two

/-- `CommutatorAlgA` is not nilpotent (Theorem 8.2). -/
theorem commutator_not_isNilpotent : ¬ LieRing.IsNilpotent CommutatorAlgA := by
  intro hNilp
  let k : CommutatorAlgA := ⟨0, 1, 1⟩
  let j : CommutatorAlgA := ⟨0, 0, 1⟩
  have hmem : ∀ n : ℕ, k ∈ LieModule.lowerCentralSeries ℤ CommutatorAlgA CommutatorAlgA n := by
    intro n
    induction n with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero]
      trivial
    | succ n ih =>
      rw [LieModule.lowerCentralSeries_succ]
      have hjk : ⁅j, k⁆ = k := by
        ext <;> simp [j, k]
      rw [← hjk]
      exact LieSubmodule.lie_mem_lie (by trivial : j ∈ (⊤ : LieIdeal ℤ CommutatorAlgA)) ih
  rcases LieModule.IsNilpotent.nilpotent (R := ℤ) (L := CommutatorAlgA)
      (M := CommutatorAlgA) with ⟨n, hn⟩
  have hk0 : k ∈ (⊥ : LieSubmodule ℤ CommutatorAlgA CommutatorAlgA) := by
    rw [← hn]
    exact hmem n
  rw [LieSubmodule.mem_bot] at hk0
  have him := congrArg CommutatorAlgA.imI hk0
  simp [k] at him

end CommutatorLieAlgebra

/-! ### Proposition 8.3: Failure of pre-Lie and Jordan-admissibility identities -/

section OtherIdentities

/-- The associator of `AlgA ℝ` is not left-symmetric (Proposition 8.3). -/
theorem associator_not_leftSymmetric :
    ∃ x y z : AlgA ℝ, associator x y z ≠ associator y x z := by
  refine ⟨AlgA.elemI, AlgA.elemJ, AlgA.elemI, fun h ↦ ?_⟩
  have hre := congrArg AlgA.re h
  rw [associator_formula, associator_formula] at hre
  simp at hre
  norm_num at hre

/-- The associator of `AlgA ℝ` is not right-symmetric (Proposition 8.3). -/
theorem associator_not_rightSymmetric :
    ∃ x y z : AlgA ℝ, associator x y z ≠ associator x z y := by
  refine ⟨AlgA.elemI, AlgA.elemJ, AlgA.elemI, fun h ↦ ?_⟩
  have hre := congrArg AlgA.re h
  rw [associator_formula, associator_formula] at hre
  simp at hre

/-- Symmetrized Jordan product `u ∘ v = (u * v + v * u) / 2` on `AlgA ℝ` (Proposition 8.3). -/
@[expose]
noncomputable def symMul (u v : AlgA ℝ) : AlgA ℝ :=
  (1 / 2 : ℝ) • (u * v + v * u)

theorem symMul_def :
    symMul = fun u v : AlgA ℝ ↦ (1 / 2 : ℝ) • (u * v + v * u) := rfl

@[simp]
theorem symMul_apply (u v : AlgA ℝ) :
    symMul u v = (1 / 2 : ℝ) • (u * v + v * u) := rfl

/-- `AlgA ℝ` is not Jordan-admissible (Proposition 8.3). -/
theorem algA_not_jordanAdmissible :
    ∃ x y : AlgA ℝ,
      symMul (symMul x x) (symMul y x) ≠ symMul (symMul (symMul x x) y) x := by
  refine ⟨AlgA.elemI + (2 : ℝ) • AlgA.elemJ, AlgA.elemI, fun h ↦ ?_⟩
  have hre := congrArg AlgA.re h
  simp only [symMul_apply, AlgA.smul_re, AlgA.add_re, AlgA.mul_re,
    AlgA.elemI_re, AlgA.elemI_imI, AlgA.elemI_imJ, AlgA.elemJ_re] at hre
  norm_num at hre

end OtherIdentities

end Papers.arxiv_2610_12483

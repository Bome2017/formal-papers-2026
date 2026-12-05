module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Word Algebra, Canonical Pairing, Shuffle Product, and Convolution Logarithm

This module formalizes the basic word-algebra and convolution structures on `FreeAlgebra R A`
from Section 4.1 and Appendix E of `arXiv:2609.40291v1`:

- Monomial basis `wordBasis`, coefficient extraction `wordCoeff`, canonical orthonormal word
  pairing `wordPairing`, and word-level adjunction formulas `wordPairing_mul_ι_right` and
  `wordPairing_ι_mul_left`.
- Recursive list shuffle `listShuffle`, shuffle product `shuffleProduct`, deshuffle coproduct
  `shuffleCoprod`, induced tensor pairing `tensorWordPairing`, and shuffle-deshuffle duality
  `wordPairing_shuffleProduct_eq`.
- Lie subalgebra `lieSpan`, primitivity predicate `IsPrimitive`, counit `wordEpsilon`, and the
  forward direction of Friedrichs' criterion `friedrichs_criterion`.
- Convolution product `convMul`, convolution unit `convUnit`, reduced identity `reducedId`,
  convolution powers `reducedConvPow`, convolution logarithm `convLogId`, and Dynkin's
  right-nested bracketing operator `dynkinBracket`.

## Main declarations

- `Papers.«arxiv-2609.40291».wordBasis`, `Papers.«arxiv-2609.40291».wordCoeff`,
  `Papers.«arxiv-2609.40291».wordPairing`, `Papers.«arxiv-2609.40291».wordPairing_symm`,
  `Papers.«arxiv-2609.40291».wordPairing_nondegenerate`.
- `Papers.«arxiv-2609.40291».listShuffle`, `Papers.«arxiv-2609.40291».wordShuffleList`,
  `Papers.«arxiv-2609.40291».shuffleProduct`, `Papers.«arxiv-2609.40291».shuffleCoprod`,
  `Papers.«arxiv-2609.40291».tensorWordPairing`,
  `Papers.«arxiv-2609.40291».wordPairing_shuffleProduct_eq`.
- `Papers.«arxiv-2609.40291».lieSpan`, `Papers.«arxiv-2609.40291».IsPrimitive`,
  `Papers.«arxiv-2609.40291».wordEpsilon`, `Papers.«arxiv-2609.40291».friedrichs_criterion`.
- `Papers.«arxiv-2609.40291».convMul`, `Papers.«arxiv-2609.40291».convUnit`,
  `Papers.«arxiv-2609.40291».reducedId`, `Papers.«arxiv-2609.40291».reducedConvPow`,
  `Papers.«arxiv-2609.40291».maxWordLen`, `Papers.«arxiv-2609.40291».convLogId`,
  `Papers.«arxiv-2609.40291».dynkinList`, `Papers.«arxiv-2609.40291».dynkinBracket`,
  `Papers.«arxiv-2609.40291».dynkinBracket_mem_lieSpan`.

## Source correspondence

- `arXiv:2609.40291v1`, Section `World algebra and the adjoint Section` (`eq:InnerProdWords`,
  `eq:FriedrichsCrit`, `eq:P2`) and Appendix `sec:Dyson-Magnus-Eulerian`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open TensorProduct
open scoped TensorProduct BigOperators

/-- Commutator Lie ring structure on `FreeAlgebra R A` induced by associative multiplication. -/
scoped instance instLieRingFreeAlgebra (R A : Type*) [CommRing R] : LieRing (FreeAlgebra R A) :=
  LieRing.ofAssociativeRing

/-! ### Word basis and canonical pairing -/

section WordPairing

variable (R : Type*) [CommRing R] {A : Type*}

/-- Linear equivalence between `FreeAlgebra R A` and `FreeMonoid A →₀ R`. -/
noncomputable def freeAlgebraFinsupp : FreeAlgebra R A ≃ₗ[R] (FreeMonoid A →₀ R) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearEquiv.trans (MonoidAlgebra.coeffLinearEquiv R)

/-- Monomial in `FreeAlgebra R A` corresponding to a word `w : FreeMonoid A`. -/
noncomputable def wordBasis (w : FreeMonoid A) : FreeAlgebra R A :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid).symm (MonoidAlgebra.single w 1)

lemma wordBasis_def (w : FreeMonoid A) :
    wordBasis R w = (FreeAlgebra.equivMonoidAlgebraFreeMonoid).symm (MonoidAlgebra.single w 1) := by
  rfl

@[simp] lemma freeAlgebraFinsupp_wordBasis (w : FreeMonoid A) :
    freeAlgebraFinsupp R (wordBasis R w) = Finsupp.single w 1 := by
  simp [freeAlgebraFinsupp, wordBasis_def]

@[simp] lemma wordBasis_one : wordBasis R (1 : FreeMonoid A) = 1 := by
  rw [wordBasis_def, ← MonoidAlgebra.one_def, map_one]

/-- Scoped decidable equality on `FreeMonoid A` inherited from `List A`. -/
scoped instance instDecidableEqFreeMonoid {A : Type*} [DecidableEq A] :
    DecidableEq (FreeMonoid A) :=
  fun a b ↦ decidable_of_iff (a.toList = b.toList) FreeMonoid.ext_iff.symm

@[simp] lemma wordBasis_of (a : A) : wordBasis R (FreeMonoid.of a) = FreeAlgebra.ι R a := by
  rw [wordBasis_def]
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid :
    FreeAlgebra R A ≃ₐ[R] MonoidAlgebra R (FreeMonoid A)).injective
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]

lemma wordBasis_mul (u v : FreeMonoid A) :
    wordBasis R (u * v) = wordBasis R u * wordBasis R v := by
  rw [wordBasis_def, wordBasis_def, wordBasis_def, ← map_mul, MonoidAlgebra.single_mul_single,
    one_mul]

/-- Linear functional extracting the coefficient of word `w : FreeMonoid A` in `P`. -/
noncomputable def wordCoeff (w : FreeMonoid A) : FreeAlgebra R A →ₗ[R] R :=
  (Finsupp.lapply w).comp (freeAlgebraFinsupp R (A := A)).toLinearMap

lemma wordCoeff_apply (w : FreeMonoid A) (P : FreeAlgebra R A) :
    wordCoeff R w P = freeAlgebraFinsupp R P w := by rfl

@[simp] lemma wordCoeff_wordBasis [DecidableEq A] (u w : FreeMonoid A) :
    wordCoeff R w (wordBasis R u) = if u = w then 1 else 0 := by
  rw [wordCoeff_apply, freeAlgebraFinsupp_wordBasis, Finsupp.single_apply]

lemma wordCoeff_inj {P Q : FreeAlgebra R A} (h : ∀ w, wordCoeff R w P = wordCoeff R w Q) :
    P = Q :=
  (freeAlgebraFinsupp R).injective (Finsupp.ext h)

lemma eq_sum_wordBasis (P : FreeAlgebra R A) :
    P = ∑ w ∈ (freeAlgebraFinsupp R P).support, wordCoeff R w P • wordBasis R w := by
  apply (freeAlgebraFinsupp R).injective
  rw [map_sum]
  conv_lhs => rw [← Finsupp.sum_single (freeAlgebraFinsupp R P), Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, freeAlgebraFinsupp_wordBasis, wordCoeff_apply, Finsupp.smul_single, smul_eq_mul,
    mul_one]

end WordPairing

/-- Canonical bilinear scalar product `⟨P, Q⟩` on `FreeAlgebra R A` for which words form an
orthonormal basis. -/
noncomputable def wordPairing {R A : Type*} [CommRing R] :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A →ₗ[R] R where
  toFun P :=
    { toFun := fun Q ↦ (freeAlgebraFinsupp R P).sum fun w r ↦ r * wordCoeff R w Q
      map_add' := fun Q₁ Q₂ ↦ by
        simp only [map_add, mul_add]
        exact Finsupp.sum_add
      map_smul' := fun c Q ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun _ _ ↦ by ring }
  map_add' P₁ P₂ := by
    ext Q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _
  map_smul' c P := by
    ext Q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      map_smul, RingHom.id_apply, Finsupp.mul_sum]
    rw [Finsupp.sum_smul_index fun _ ↦ zero_mul _]
    refine Finsupp.sum_congr fun _ _ ↦ by ring

@[simp] lemma wordPairing_wordBasis_left {R A : Type*} [CommRing R]
    (w : FreeMonoid A) (Q : FreeAlgebra R A) :
    wordPairing (wordBasis R w) Q = wordCoeff R w Q := by
  change (freeAlgebraFinsupp R (wordBasis R w)).sum (fun u r ↦ r * wordCoeff R u Q) =
    wordCoeff R w Q
  simp

@[simp] lemma wordPairing_wordBasis_right {R A : Type*} [CommRing R]
    (P : FreeAlgebra R A) (w : FreeMonoid A) :
    wordPairing P (wordBasis R w) = wordCoeff R w P := by
  classical
  conv_lhs => rw [eq_sum_wordBasis R P]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    wordPairing_wordBasis_left, wordCoeff_wordBasis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (a := w)]
  rw [Finset.sum_ite_eq']
  by_cases hw : w ∈ (freeAlgebraFinsupp R P).support
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    exact (Finsupp.notMem_support_iff.mp hw).symm

lemma wordPairing_symm {R A : Type*} [CommRing R]
    (P Q : FreeAlgebra R A) : wordPairing P Q = wordPairing Q P := by
  conv_lhs => rw [eq_sum_wordBasis R P]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    wordPairing_wordBasis_left]
  conv_rhs => rw [eq_sum_wordBasis R P]
  simp only [map_sum, map_smul, wordPairing_wordBasis_right]

lemma wordPairing_nondegenerate {R A : Type*} [CommRing R]
    {P : FreeAlgebra R A} (h : ∀ Q, wordPairing P Q = 0) : P = 0 := by
  classical
  exact wordCoeff_inj R fun w ↦ by simpa using h (wordBasis R w)

@[simp] lemma wordPairing_one_left {R A : Type*} [CommRing R]
    (Q : FreeAlgebra R A) : wordPairing (1 : FreeAlgebra R A) Q = wordCoeff R 1 Q := by
  rw [← wordBasis_one R, wordPairing_wordBasis_left]

@[simp] lemma wordPairing_one_right {R A : Type*} [CommRing R]
    (P : FreeAlgebra R A) : wordPairing P (1 : FreeAlgebra R A) = wordCoeff R 1 P := by
  rw [wordPairing_symm, wordPairing_one_left]

private lemma freeMonoid_mul_of_inj {A : Type*} (u v : FreeMonoid A) (a b : A) :
    u * FreeMonoid.of a = v * FreeMonoid.of b ↔ u = v ∧ a = b := by
  constructor
  · intro h
    have hl := congr_arg FreeMonoid.toList h
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
    exact ⟨FreeMonoid.ext (List.append_inj_left' hl rfl),
      List.singleton_inj.mp (List.append_inj_right' hl rfl)⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma freeMonoid_of_mul_inj {A : Type*} (u v : FreeMonoid A) (a b : A) :
    FreeMonoid.of a * u = FreeMonoid.of b * v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    have hl := congr_arg FreeMonoid.toList h
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
    exact ⟨(List.cons.inj hl).1, FreeMonoid.ext (List.cons.inj hl).2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma wordPairing_mul_ι_right {R A : Type*} [CommRing R] [DecidableEq A]
    (P Q : FreeAlgebra R A) (a b : A) :
    wordPairing (P * FreeAlgebra.ι R a) (Q * FreeAlgebra.ι R b) =
      if a = b then wordPairing P Q else 0 := by
  rw [eq_sum_wordBasis R P, eq_sum_wordBasis R Q]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← wordBasis_of R a, ← wordBasis_mul R u, ← wordBasis_mul R v,
      wordPairing_wordBasis_left, wordCoeff_wordBasis, wordPairing_wordBasis_left,
      wordCoeff_wordBasis]
    simp only [freeMonoid_mul_of_inj, and_true]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [← wordBasis_of R a, ← wordBasis_of R b, ← wordBasis_mul R u, ← wordBasis_mul R v,
      wordPairing_wordBasis_left, wordCoeff_wordBasis]
    simp only [freeMonoid_mul_of_inj, Ne.symm hab, and_false, ↓reduceIte, mul_zero]

lemma wordPairing_ι_mul_left {R A : Type*} [CommRing R] [DecidableEq A]
    (P Q : FreeAlgebra R A) (a b : A) :
    wordPairing (FreeAlgebra.ι R a * P) (FreeAlgebra.ι R b * Q) =
      if a = b then wordPairing P Q else 0 := by
  rw [eq_sum_wordBasis R P, eq_sum_wordBasis R Q]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← wordBasis_of R a, ← wordBasis_mul R (FreeMonoid.of a) u,
      ← wordBasis_mul R (FreeMonoid.of a) v, wordPairing_wordBasis_left, wordCoeff_wordBasis,
      wordPairing_wordBasis_left, wordCoeff_wordBasis]
    simp only [freeMonoid_of_mul_inj, true_and]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [← wordBasis_of R a, ← wordBasis_of R b, ← wordBasis_mul R (FreeMonoid.of a) v,
      ← wordBasis_mul R (FreeMonoid.of b) u, wordPairing_wordBasis_left, wordCoeff_wordBasis]
    simp only [freeMonoid_of_mul_inj, Ne.symm hab, false_and, ↓reduceIte, mul_zero]

lemma wordPairing_one_mul_ι {R A : Type*} [CommRing R]
    (Q : FreeAlgebra R A) (a : A) :
    wordPairing (1 : FreeAlgebra R A) (Q * FreeAlgebra.ι R a) = 0 := by
  classical
  rw [eq_sum_wordBasis R Q]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [← wordBasis_of R a, ← wordBasis_mul R v, wordPairing_one_left, wordCoeff_wordBasis]
  have hne : v * FreeMonoid.of a ≠ (1 : FreeMonoid A) := by
    intro h; have hl := congr_arg (List.length ∘ FreeMonoid.toList) h; simp at hl
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

lemma wordPairing_one_ι_mul {R A : Type*} [CommRing R]
    (Q : FreeAlgebra R A) (a : A) :
    wordPairing (1 : FreeAlgebra R A) (FreeAlgebra.ι R a * Q) = 0 := by
  classical
  rw [eq_sum_wordBasis R Q]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [← wordBasis_of R a, ← wordBasis_mul R (FreeMonoid.of a) v, wordPairing_one_left,
    wordCoeff_wordBasis]
  have hne : FreeMonoid.of a * v ≠ (1 : FreeMonoid A) := by
    intro h; have hl := congr_arg (List.length ∘ FreeMonoid.toList) h; simp at hl
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

/-! ### Shuffle product, deshuffle coproduct, and Friedrichs' criterion -/

/-- Recursive list shuffle producing all interleavings of two lists while preserving internal
orderings. -/
def listShuffle {A : Type*} : List A → List A → List (List A)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
    (listShuffle u (b :: v)).map (a :: ·) ++ (listShuffle (a :: u) v).map (b :: ·)

lemma listShuffle_nil_left {A : Type*} (v : List A) : listShuffle [] v = [v] := by
  simp [listShuffle]

lemma listShuffle_nil_right {A : Type*} : ∀ u : List A, listShuffle u [] = [u]
  | [] => by simp [listShuffle]
  | a :: u => by simp [listShuffle]

lemma length_mem_listShuffle {A : Type*} :
    ∀ {u v w : List A}, w ∈ listShuffle u v → w.length = u.length + v.length
  | [], v, w, hw => by
    rw [listShuffle_nil_left, List.mem_singleton] at hw
    subst hw
    simp
  | a :: u, [], _, hw => by rw [listShuffle_nil_right, List.mem_singleton] at hw; subst hw; simp
  | a :: u, b :: v, w, hw => by
    rw [listShuffle, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · have ih := length_mem_listShuffle hw'; simp only [List.length_cons] at ih ⊢; omega
    · have ih := length_mem_listShuffle hw'; simp only [List.length_cons] at ih ⊢; omega

/-- Sum of `wordBasis` elements over all list shuffles `listShuffle u v`. -/
noncomputable def wordShuffleList (R : Type*) [CommRing R] {A : Type*} (u v : List A) :
    FreeAlgebra R A :=
  ((listShuffle u v).map fun w ↦ wordBasis R (FreeMonoid.ofList w)).sum

lemma wordShuffleList_def (R : Type*) [CommRing R] {A : Type*} (u v : List A) :
    wordShuffleList R u v =
      ((listShuffle u v).map fun w ↦ wordBasis R (FreeMonoid.ofList w)).sum := by
  rfl

/-- Bilinear shuffle product `P ⧢ Q` on `FreeAlgebra R A`. -/
noncomputable def shuffleProduct {R A : Type*} [CommRing R] :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  (Finsupp.lsum R fun u : FreeMonoid A ↦
    (LinearMap.id : R →ₗ[R] R).smulRight
      ((Finsupp.lsum R fun v : FreeMonoid A ↦
        (LinearMap.id : R →ₗ[R] R).smulRight (wordShuffleList R u.toList v.toList)).comp
        (freeAlgebraFinsupp R (A := A)).toLinearMap)).comp
    (freeAlgebraFinsupp R (A := A)).toLinearMap

lemma shuffleProduct_wordBasis {R A : Type*} [CommRing R] (u v : FreeMonoid A) :
    shuffleProduct (wordBasis R u) (wordBasis R v) = wordShuffleList R u.toList v.toList := by
  simp [shuffleProduct]

@[simp] lemma shuffleProduct_one_left {R A : Type*} [CommRing R] (Q : FreeAlgebra R A) :
    shuffleProduct (1 : FreeAlgebra R A) Q = Q := by
  rw [eq_sum_wordBasis R Q]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← wordBasis_one R, shuffleProduct_wordBasis, wordShuffleList_def]
  simp [listShuffle_nil_left]

@[simp] lemma shuffleProduct_one_right {R A : Type*} [CommRing R] (P : FreeAlgebra R A) :
    shuffleProduct P (1 : FreeAlgebra R A) = P := by
  rw [eq_sum_wordBasis R P]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← wordBasis_one R, shuffleProduct_wordBasis, wordShuffleList_def]
  simp [listShuffle_nil_right]

/-- Deshuffle coproduct `Δ : FreeAlgebra R A →ₐ[R] FreeAlgebra R A ⊗[R] FreeAlgebra R A`
mapping each letter `a` to `a ⊗ 1 + 1 ⊗ a`. -/
noncomputable def shuffleCoprod (R A : Type*) [CommRing R] :
    FreeAlgebra R A →ₐ[R] FreeAlgebra R A ⊗[R] FreeAlgebra R A :=
  FreeAlgebra.lift R fun a ↦ FreeAlgebra.ι R a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R a

@[simp] lemma shuffleCoprod_ι (R A : Type*) [CommRing R] (a : A) :
    shuffleCoprod R A (FreeAlgebra.ι R a) =
      FreeAlgebra.ι R a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R a :=
  FreeAlgebra.lift_ι_apply _ _

/-- Left-curried tensor word pairing. -/
noncomputable def tensorWordPairingLeft {R A : Type*} [CommRing R]
    (P₁ P₂ : FreeAlgebra R A) : (FreeAlgebra R A ⊗[R] FreeAlgebra R A) →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun Q₁ ↦
        { toFun := fun Q₂ ↦ wordPairing P₁ Q₁ * wordPairing P₂ Q₂
          map_add' := fun Q₂ Q₂' ↦ by simp only [map_add, mul_add]
          map_smul' := fun c Q₂ ↦ by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun Q₁ Q₁' ↦ by
        refine LinearMap.ext fun Q₂ ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]
      map_smul' := fun c Q₁ ↦ by
        refine LinearMap.ext fun Q₂ ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply]
        ring }

@[simp] lemma tensorWordPairingLeft_tmul {R A : Type*} [CommRing R]
    (P₁ P₂ Q₁ Q₂ : FreeAlgebra R A) :
    tensorWordPairingLeft P₁ P₂ (Q₁ ⊗ₜ[R] Q₂) = wordPairing P₁ Q₁ * wordPairing P₂ Q₂ := by
  rfl

/-- Induced bilinear pairing on `FreeAlgebra R A ⊗[R] FreeAlgebra R A`. -/
noncomputable def tensorWordPairing {R A : Type*} [CommRing R] :
    (FreeAlgebra R A ⊗[R] FreeAlgebra R A) →ₗ[R]
      (FreeAlgebra R A ⊗[R] FreeAlgebra R A) →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun P₁ ↦
        { toFun := fun P₂ ↦ tensorWordPairingLeft P₁ P₂
          map_add' := fun P₂ P₂' ↦ TensorProduct.ext' fun Q₁ Q₂ ↦ by
            simp only [tensorWordPairingLeft_tmul, LinearMap.add_apply, map_add, mul_add]
          map_smul' := fun c P₂ ↦ TensorProduct.ext' fun Q₁ Q₂ ↦ by
            simp only [tensorWordPairingLeft_tmul, LinearMap.smul_apply, map_smul, smul_eq_mul,
              RingHom.id_apply]
            ring }
      map_add' := fun P₁ P₁' ↦ by
        refine LinearMap.ext fun P₂ ↦ TensorProduct.ext' fun Q₁ Q₂ ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          tensorWordPairingLeft_tmul, map_add, add_mul]
      map_smul' := fun c P₁ ↦ by
        refine LinearMap.ext fun P₂ ↦ TensorProduct.ext' fun Q₁ Q₂ ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          tensorWordPairingLeft_tmul, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }

@[simp] lemma tensorWordPairing_tmul {R A : Type*} [CommRing R]
    (P₁ P₂ Q₁ Q₂ : FreeAlgebra R A) :
    tensorWordPairing (P₁ ⊗ₜ[R] P₂) (Q₁ ⊗ₜ[R] Q₂) = wordPairing P₁ Q₁ * wordPairing P₂ Q₂ := by
  rfl

private lemma wordPairing_shuffle_list_eq {R A : Type*} [CommRing R]
    (w u v : List A) :
    tensorWordPairing (shuffleCoprod R A (wordBasis R (FreeMonoid.ofList w)))
      (wordBasis R (FreeMonoid.ofList u) ⊗ₜ[R] wordBasis R (FreeMonoid.ofList v)) =
    wordPairing (wordBasis R (FreeMonoid.ofList w)) (wordShuffleList R u v) := by
  classical
  induction w generalizing u v with
  | nil =>
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    rw [h1, wordBasis_one, map_one, Algebra.TensorProduct.one_def, tensorWordPairing_tmul]
    simp only [← wordBasis_one R, wordPairing_wordBasis_left, wordCoeff_wordBasis]
    have hcons_ne : ∀ (x : A) (xs : List A),
        (FreeMonoid.ofList (x :: xs) : FreeMonoid A) ≠ 1 :=
      fun x xs h ↦ by have hl := congr_arg (List.length ∘ FreeMonoid.toList) h; simp at hl
    rw [wordShuffleList_def, map_list_sum, List.map_map]
    rcases u with _ | ⟨a, u'⟩ <;> rcases v with _ | ⟨b, v'⟩
    · simp only [listShuffle_nil_left, List.map_singleton, List.sum_singleton, Function.comp_apply,
        h1, wordCoeff_wordBasis, ↓reduceIte, mul_one]
    · simp only [listShuffle_nil_left, List.map_singleton, List.sum_singleton, Function.comp_apply,
        h1, wordCoeff_wordBasis, ↓reduceIte, one_mul]
    · simp only [listShuffle_nil_right, List.map_singleton, List.sum_singleton, Function.comp_apply,
        h1, wordCoeff_wordBasis, ↓reduceIte, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hcons_ne a u'),
        ite_eq_right_iff.mpr fun h ↦ absurd h (hcons_ne b v'), mul_zero]
      symm
      refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      have hlen := length_mem_listShuffle hz
      rcases z with _ | ⟨c, z'⟩
      · simp at hlen
      · simp only [Function.comp_apply, wordCoeff_wordBasis]
        split_ifs with h
        · exact absurd h (hcons_ne c z')
        · rfl
  | cons c w' ih =>
    have hcons : FreeMonoid.ofList (c :: w') = FreeMonoid.of c * FreeMonoid.ofList w' := rfl
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    rcases u with _ | ⟨a, u'⟩ <;> rcases v with _ | ⟨b, v'⟩
    · have hne : (FreeMonoid.ofList (c :: w') : FreeMonoid A) ≠ 1 := by
        intro h; have hl := congr_arg (List.length ∘ FreeMonoid.toList) h; simp at hl
      have hrhs : wordPairing (wordBasis R (FreeMonoid.ofList (c :: w')))
          (wordShuffleList R [] []) = 0 := by
        simp only [wordShuffleList_def, listShuffle_nil_left, List.map_singleton,
          List.sum_singleton, h1, wordPairing_wordBasis_left, wordCoeff_wordBasis]
        split_ifs with h
        · exact absurd h.symm hne
        · rfl
      rw [hrhs, hcons, wordBasis_mul, wordBasis_of, map_mul, shuffleCoprod_ι]
      induction (shuffleCoprod R A (wordBasis R (FreeMonoid.ofList w'))) using
          TensorProduct.inductionOn with
      | tmul T₁ T₂ =>
        simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
          LinearMap.add_apply, tensorWordPairing_tmul, h1, wordBasis_one]
        rw [wordPairing_symm (FreeAlgebra.ι R c * T₁) 1, wordPairing_one_ι_mul,
          wordPairing_symm (FreeAlgebra.ι R c * T₂) 1, wordPairing_one_ι_mul,
          zero_mul, mul_zero, zero_add]
      | add _ _ hA₁ hA₂ => rw [mul_add, map_add, LinearMap.add_apply, hA₁, hA₂, add_zero]
    · have hb : FreeMonoid.ofList (b :: v') = FreeMonoid.of b * FreeMonoid.ofList v' := rfl
      rw [hcons, wordBasis_mul, wordBasis_of, map_mul, shuffleCoprod_ι, hb, wordBasis_mul,
        wordBasis_of, h1, wordBasis_one]
      have hlhs : tensorWordPairing ((FreeAlgebra.ι R c ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R c) *
          shuffleCoprod R A (wordBasis R (FreeMonoid.ofList w')))
          (1 ⊗ₜ[R] (FreeAlgebra.ι R b * wordBasis R (FreeMonoid.ofList v'))) =
          if c = b then wordPairing (wordBasis R (FreeMonoid.ofList w'))
            (wordShuffleList R [] v') else 0 := by
        rw [← ih [] v']
        induction (shuffleCoprod R A (wordBasis R (FreeMonoid.ofList w'))) using
            TensorProduct.inductionOn with
        | tmul T₁ T₂ =>
          simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
            LinearMap.add_apply, tensorWordPairing_tmul, wordPairing_ι_mul_left]
          rw [wordPairing_symm (FreeAlgebra.ι R c * T₁) 1, wordPairing_one_ι_mul,
            zero_mul, zero_add]
          by_cases hcb : c = b <;> simp [hcb, h1]
        | add _ _ hA₁ hA₂ =>
          rw [mul_add, map_add, LinearMap.add_apply, hA₁, hA₂]
          by_cases hcb : c = b <;> simp [hcb]
      simp only [hlhs, wordShuffleList_def, listShuffle_nil_left, List.map_singleton,
        List.sum_singleton]
      rw [hb, wordBasis_mul, wordBasis_of, wordPairing_ι_mul_left]
    · have ha : FreeMonoid.ofList (a :: u') = FreeMonoid.of a * FreeMonoid.ofList u' := rfl
      rw [hcons, wordBasis_mul, wordBasis_of, map_mul, shuffleCoprod_ι, ha, wordBasis_mul,
        wordBasis_of, h1, wordBasis_one]
      have hlhs : tensorWordPairing ((FreeAlgebra.ι R c ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R c) *
          shuffleCoprod R A (wordBasis R (FreeMonoid.ofList w')))
          ((FreeAlgebra.ι R a * wordBasis R (FreeMonoid.ofList u')) ⊗ₜ[R] 1) =
          if c = a then wordPairing (wordBasis R (FreeMonoid.ofList w'))
            (wordShuffleList R u' []) else 0 := by
        rw [← ih u' []]
        induction (shuffleCoprod R A (wordBasis R (FreeMonoid.ofList w'))) using
            TensorProduct.inductionOn with
        | tmul T₁ T₂ =>
          simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
            LinearMap.add_apply, tensorWordPairing_tmul, wordPairing_ι_mul_left]
          rw [wordPairing_symm (FreeAlgebra.ι R c * T₂) 1, wordPairing_one_ι_mul,
            mul_zero, add_zero]
          by_cases hca : c = a <;> simp [hca, h1]
        | add _ _ hA₁ hA₂ =>
          rw [mul_add, map_add, LinearMap.add_apply, hA₁, hA₂]
          by_cases hca : c = a <;> simp [hca]
      simp only [hlhs, wordShuffleList_def, listShuffle_nil_right, List.map_singleton,
        List.sum_singleton]
      rw [ha, wordBasis_mul, wordBasis_of, wordPairing_ι_mul_left]
    · have ha : FreeMonoid.ofList (a :: u') = FreeMonoid.of a * FreeMonoid.ofList u' := rfl
      have hb : FreeMonoid.ofList (b :: v') = FreeMonoid.of b * FreeMonoid.ofList v' := rfl
      rw [hcons, wordBasis_mul, wordBasis_of, map_mul, shuffleCoprod_ι]
      have hlhs : tensorWordPairing ((FreeAlgebra.ι R c ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R c) *
          shuffleCoprod R A (wordBasis R (FreeMonoid.ofList w')))
          (wordBasis R (FreeMonoid.ofList (a :: u')) ⊗ₜ[R]
            wordBasis R (FreeMonoid.ofList (b :: v'))) =
          (if c = a then wordPairing (wordBasis R (FreeMonoid.ofList w'))
            (wordShuffleList R u' (b :: v')) else 0) +
          (if c = b then wordPairing (wordBasis R (FreeMonoid.ofList w'))
            (wordShuffleList R (a :: u') v') else 0) := by
        rw [← ih u' (b :: v'), ← ih (a :: u') v']
        conv_lhs => arg 2; rw [ha, hb, wordBasis_mul, wordBasis_mul, wordBasis_of, wordBasis_of]
        induction (shuffleCoprod R A (wordBasis R (FreeMonoid.ofList w'))) using
            TensorProduct.inductionOn with
        | tmul T₁ T₂ =>
          simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
            LinearMap.add_apply, tensorWordPairing_tmul, wordPairing_ι_mul_left]
          congr 1
          · by_cases hca : c = a <;> simp [hca, wordBasis_mul, wordBasis_of]
          · by_cases hcb : c = b <;> simp [hcb, wordBasis_mul, wordBasis_of]
        | add _ _ hA₁ hA₂ =>
          rw [mul_add, map_add, LinearMap.add_apply, hA₁, hA₂]
          by_cases hca : c = a <;> by_cases hcb : c = b <;> by_cases hab : a = b <;>
            simp [hca, hcb, hab, Ne.symm, map_add] <;> abel
      rw [hlhs]
      simp only [wordShuffleList_def, listShuffle, List.map_append, List.sum_append, map_add]
      have hmap (x : A) (L : List (List A)) :
          (((L.map (x :: ·)).map (fun z ↦ wordBasis R (FreeMonoid.ofList z))).sum) =
            FreeAlgebra.ι R x * ((L.map (fun z ↦ wordBasis R (FreeMonoid.ofList z))).sum) := by
        induction L with
        | nil => simp
        | cons z zs hzs =>
          have hz : FreeMonoid.ofList (x :: z) = FreeMonoid.of x * FreeMonoid.ofList z := rfl
          simp only [List.map_cons, List.sum_cons, hz, wordBasis_mul, wordBasis_of, hzs, mul_add]
      rw [hmap a, hmap b, wordPairing_ι_mul_left, wordPairing_ι_mul_left]

/-- Duality between the shuffle product `P ⧢ Q` and the deshuffle coproduct `Δ W`:
`⟨W, P ⧢ Q⟩ = ⟨Δ W, P ⊗ Q⟩`. -/
theorem wordPairing_shuffleProduct_eq {R A : Type*} [CommRing R]
    (W P Q : FreeAlgebra R A) :
    wordPairing W (shuffleProduct P Q) =
      tensorWordPairing (shuffleCoprod R A W) (P ⊗ₜ[R] Q) := by
  rw [eq_sum_wordBasis R W, eq_sum_wordBasis R P, eq_sum_wordBasis R Q]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun v _ ↦ ?_
  have hw : w = FreeMonoid.ofList w.toList := (FreeMonoid.ofList_toList w).symm
  have hu : u = FreeMonoid.ofList u.toList := (FreeMonoid.ofList_toList u).symm
  have hv : v = FreeMonoid.ofList v.toList := (FreeMonoid.ofList_toList v).symm
  rw [shuffleProduct_wordBasis]
  conv_lhs => rw [hw]
  conv_rhs => rw [hw, hu, hv]
  rw [wordPairing_shuffle_list_eq]

/-- Canonical Lie subalgebra `ℒ(A)` of Lie polynomials in `FreeAlgebra R A` generated by letters
`FreeAlgebra.ι R a`. -/
noncomputable def lieSpan (R A : Type*) [CommRing R] : LieSubalgebra R (FreeAlgebra R A) :=
  LieSubalgebra.lieSpan R (FreeAlgebra R A) (Set.range (FreeAlgebra.ι R))

lemma lieSpan_def (R A : Type*) [CommRing R] :
    lieSpan R A = LieSubalgebra.lieSpan R (FreeAlgebra R A) (Set.range (FreeAlgebra.ι R)) := by
  rfl

/-- Primitivity predicate `Δ P = P ⊗ 1 + 1 ⊗ P` in `(FreeAlgebra R A, shuffleCoprod)`. -/
def IsPrimitive {R A : Type*} [CommRing R] (P : FreeAlgebra R A) : Prop :=
  shuffleCoprod R A P = P ⊗ₜ[R] 1 + 1 ⊗ₜ[R] P

lemma isPrimitive_iff {R A : Type*} [CommRing R] (P : FreeAlgebra R A) :
    IsPrimitive P ↔ shuffleCoprod R A P = P ⊗ₜ[R] 1 + 1 ⊗ₜ[R] P :=
  Iff.rfl

lemma isPrimitive_of_mem_lieSpan {R A : Type*} [CommRing R] {P : FreeAlgebra R A}
    (hP : P ∈ lieSpan R A) : IsPrimitive P := by
  induction hP using LieSubalgebra.lieSpan_induction with
  | mem x hx => rcases hx with ⟨a, rfl⟩; exact shuffleCoprod_ι R A a
  | zero => simp [IsPrimitive]
  | add x y _ _ hx hy =>
    simp only [IsPrimitive, map_add] at hx hy ⊢
    rw [hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  | smul c x _ hx =>
    simp only [IsPrimitive, map_smul] at hx ⊢
    rw [hx, smul_add, TensorProduct.tmul_smul]
    nth_rw 1 [← TensorProduct.tmul_smul, TensorProduct.smul_tmul]
  | lie x y _ _ hx hy =>
    simp only [IsPrimitive, Ring.lie_def, map_sub, map_mul] at hx hy ⊢
    rw [hx, hy]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

/-- Counit `ε : FreeAlgebra R A →ₐ[R] R` extracting the constant term `⟨1, P⟩`. -/
noncomputable def wordEpsilon (R A : Type*) [CommRing R] : FreeAlgebra R A →ₐ[R] R :=
  FreeAlgebra.lift R fun _ ↦ 0

@[simp] lemma wordEpsilon_ι (R A : Type*) [CommRing R] (a : A) :
    wordEpsilon R A (FreeAlgebra.ι R a) = 0 :=
  FreeAlgebra.lift_ι_apply _ _

@[simp] lemma wordEpsilon_wordBasis {R A : Type*} [CommRing R] [DecidableEq A]
    (w : FreeMonoid A) :
    wordEpsilon R A (wordBasis R w) = if w = 1 then 1 else 0 := by
  have hw : w = FreeMonoid.ofList w.toList := (FreeMonoid.ofList_toList w).symm
  rw [hw]
  induction w.toList with
  | nil =>
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1]
  | cons a xs _ =>
    have hcons : FreeMonoid.ofList (a :: xs) = FreeMonoid.of a * FreeMonoid.ofList xs := rfl
    have hne : FreeMonoid.of a * FreeMonoid.ofList xs ≠ (1 : FreeMonoid A) := by
      intro h; have hl := congr_arg (List.length ∘ FreeMonoid.toList) h; simp at hl
    rw [hcons, wordBasis_mul, wordBasis_of, map_mul, wordEpsilon_ι, zero_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne]

lemma wordEpsilon_eq_wordPairing_one {R A : Type*} [CommRing R]
    (P : FreeAlgebra R A) : wordEpsilon R A P = wordPairing (1 : FreeAlgebra R A) P := by
  classical
  rw [eq_sum_wordBasis R P, map_sum, wordPairing_one_left, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, wordEpsilon_wordBasis, wordCoeff_wordBasis]

/-- Friedrichs' criterion, forward direction: every Lie polynomial `P ∈ ℒ(A)` is orthogonal to
every shuffle product `U ⧢ V` of elements with vanishing constant term (`ε(U) = ε(V) = 0`). -/
theorem friedrichs_criterion {R A : Type*} [CommRing R]
    {P : FreeAlgebra R A} (hP : P ∈ lieSpan R A)
    {U V : FreeAlgebra R A} (hU : wordEpsilon R A U = 0) (hV : wordEpsilon R A V = 0) :
    wordPairing P (shuffleProduct U V) = 0 := by
  rw [wordPairing_shuffleProduct_eq, isPrimitive_of_mem_lieSpan hP, map_add,
    LinearMap.add_apply, tensorWordPairing_tmul, tensorWordPairing_tmul]
  rw [wordEpsilon_eq_wordPairing_one] at hU hV
  rw [hU, hV, mul_zero, zero_mul, add_zero]

/-! ### Convolution product, convolution logarithm, and Dynkin operator -/

/-- Convolution product `(f ⋆ g)(P) = m((f ⊗ g)(Δ P))` on linear endomorphisms of
`FreeAlgebra R A`. -/
noncomputable def convMul {R A : Type*} [CommRing R]
    (f g : FreeAlgebra R A →ₗ[R] FreeAlgebra R A) :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  (LinearMap.mul' R (FreeAlgebra R A)).comp
    ((AlgebraTensorModule.map f g).comp (shuffleCoprod R A).toLinearMap)

lemma convMul_apply {R A : Type*} [CommRing R]
    (f g : FreeAlgebra R A →ₗ[R] FreeAlgebra R A) (P : FreeAlgebra R A) :
    convMul f g P = LinearMap.mul' R (FreeAlgebra R A)
      (AlgebraTensorModule.map f g (shuffleCoprod R A P)) := by
  rfl

/-- Convolution unit `u ∘ ε : FreeAlgebra R A →ₗ[R] FreeAlgebra R A`. -/
noncomputable def convUnit (R A : Type*) [CommRing R] :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  (Algebra.linearMap R (FreeAlgebra R A)).comp (wordEpsilon R A).toLinearMap

@[simp] lemma convUnit_apply (R A : Type*) [CommRing R] (P : FreeAlgebra R A) :
    convUnit R A P = algebraMap R (FreeAlgebra R A) (wordEpsilon R A P) := by
  rfl

/-- Reduced identity operator `J = id - u ∘ ε`. -/
noncomputable def reducedId (R A : Type*) [CommRing R] :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  LinearMap.id - convUnit R A

@[simp] lemma reducedId_apply (R A : Type*) [CommRing R] (P : FreeAlgebra R A) :
    reducedId R A P = P - algebraMap R (FreeAlgebra R A) (wordEpsilon R A P) := by
  rfl

/-- Convolution power `J^{\star r}` of `J = id - u ∘ ε`. -/
noncomputable def reducedConvPow (R A : Type*) [CommRing R] :
    ℕ → (FreeAlgebra R A →ₗ[R] FreeAlgebra R A)
  | 0 => convUnit R A
  | r + 1 => convMul (reducedConvPow R A r) (reducedId R A)

@[simp] lemma reducedConvPow_zero (R A : Type*) [CommRing R] (P : FreeAlgebra R A) :
    reducedConvPow R A 0 P = convUnit R A P := by
  rfl

lemma reducedConvPow_succ (R A : Type*) [CommRing R] (r : ℕ) (P : FreeAlgebra R A) :
    reducedConvPow R A (r + 1) P = convMul (reducedConvPow R A r) (reducedId R A) P := by
  rfl

lemma shuffleCoprod_wordBasis_length {R A : Type*} [CommRing R] (w : FreeMonoid A) :
    ∃ L : List (FreeMonoid A × FreeMonoid A),
      shuffleCoprod R A (wordBasis R w) =
        (L.map fun p ↦ wordBasis R p.1 ⊗ₜ[R] wordBasis R p.2).sum ∧
      ∀ p ∈ L, p.1.toList.length + p.2.toList.length = w.toList.length := by
  have hw : w = FreeMonoid.ofList w.toList := (FreeMonoid.ofList_toList w).symm
  rw [hw]
  induction w.toList with
  | nil =>
    refine ⟨[(1, 1)], ?_, by simp⟩
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1, Algebra.TensorProduct.one_def]
  | cons a w' ih =>
    rcases ih with ⟨L, hL, hlen⟩
    have hcons : FreeMonoid.ofList (a :: w') = FreeMonoid.of a * FreeMonoid.ofList w' := rfl
    rw [hcons, wordBasis_mul, wordBasis_of, map_mul, shuffleCoprod_ι, hL]
    refine ⟨L.map (fun p ↦ (FreeMonoid.of a * p.1, p.2)) ++
      L.map (fun p ↦ (p.1, FreeMonoid.of a * p.2)), ?_, ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_map, add_mul]
      congr 1
      · clear hL hlen
        induction L with
        | nil => simp
        | cons _ _ hps =>
          simp only [List.map_cons, List.sum_cons, mul_add, hps, Function.comp_apply,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, wordBasis_mul, wordBasis_of]
      · clear hL hlen
        induction L with
        | nil => simp
        | cons _ _ hps =>
          simp only [List.map_cons, List.sum_cons, mul_add, hps, Function.comp_apply,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, wordBasis_mul, wordBasis_of]
    · intro q hq
      simp only [List.mem_append, List.mem_map] at hq
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> have := hlen p hp <;> simp <;> omega

lemma reducedConvPow_wordBasis_eq_zero_of_lt {R A : Type*} [CommRing R] :
    ∀ (r : ℕ) (w : FreeMonoid A), w.toList.length < r →
      reducedConvPow R A r (wordBasis R w) = 0
  | 0, _, hw => by omega
  | r + 1, w, hw => by
    rcases shuffleCoprod_wordBasis_length (R := R) w with ⟨L, hL, hlen⟩
    rw [reducedConvPow, convMul_apply, hL, map_list_sum, map_list_sum]
    refine List.sum_eq_zero fun x hx ↦ ?_
    rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
    rw [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
    rw [List.mem_map] at hz; rcases hz with ⟨p, hp, rfl⟩
    have hp_len := hlen p hp
    simp only [AlgebraTensorModule.map_tmul, LinearMap.mul'_apply]
    by_cases hp2 : p.2.toList.length = 0
    · have hp2_one : p.2 = 1 :=
        FreeMonoid.ext (List.length_eq_zero_iff.mp hp2)
      rw [hp2_one, wordBasis_one]
      have hred : reducedId R A (1 : FreeAlgebra R A) = 0 := by simp [reducedId, convUnit]
      rw [hred, mul_zero]
    · rw [reducedConvPow_wordBasis_eq_zero_of_lt r p.1 (by omega), zero_mul]

/-- Maximum word length in the support of `P : FreeAlgebra R A`. -/
noncomputable def maxWordLen {R A : Type*} [CommRing R] (P : FreeAlgebra R A) : ℕ :=
  (freeAlgebraFinsupp R P).support.sup (fun w ↦ w.toList.length)

@[simp] lemma maxWordLen_zero {R A : Type*} [CommRing R] :
    maxWordLen (0 : FreeAlgebra R A) = 0 := by
  simp [maxWordLen]

lemma maxWordLen_le_iff {R A : Type*} [CommRing R] {P : FreeAlgebra R A} {N : ℕ} :
    maxWordLen P ≤ N ↔ ∀ w ∈ (freeAlgebraFinsupp R P).support, w.toList.length ≤ N :=
  Finset.sup_le_iff

lemma length_le_maxWordLen {R A : Type*} [CommRing R] {P : FreeAlgebra R A}
    {w : FreeMonoid A} (hw : w ∈ (freeAlgebraFinsupp R P).support) :
    w.toList.length ≤ maxWordLen P :=
  Finset.le_sup (f := fun w : FreeMonoid A ↦ w.toList.length) hw

lemma reducedConvPow_eq_zero_of_maxWordLen_lt {R A : Type*} [CommRing R]
    (P : FreeAlgebra R A) {r : ℕ} (hr : maxWordLen P < r) :
    reducedConvPow R A r P = 0 := by
  rw [eq_sum_wordBasis R P, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [map_smul, reducedConvPow_wordBasis_eq_zero_of_lt r w
    (lt_of_le_of_lt (length_le_maxWordLen hw) hr), smul_zero]

/-- Convolution logarithm `log_⋆(id) = ∑_{r ≥ 1} ((-1)^{r-1} / r) J^{\star r}` over a field of
characteristic zero. -/
noncomputable def convLogId {R A : Type*} [Field R] [CharZero R] :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A where
  toFun P := ∑ r ∈ Finset.Icc 1 (maxWordLen P),
    Rat.castHom R (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) • reducedConvPow R A r P
  map_add' P Q := by
    classical
    set M := max (maxWordLen P) (maxWordLen Q)
    have hsum (X : FreeAlgebra R A) (hX : maxWordLen X ≤ M) :
        (∑ r ∈ Finset.Icc 1 (maxWordLen X),
          Rat.castHom R (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) • reducedConvPow R A r X) =
        ∑ r ∈ Finset.Icc 1 M,
          Rat.castHom R (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) • reducedConvPow R A r X := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hX) fun r hrM hr ↦ ?_
      rw [Finset.mem_Icc] at hrM
      simp only [Finset.mem_Icc, not_and, not_le] at hr
      rw [reducedConvPow_eq_zero_of_maxWordLen_lt X (hr hrM.1), smul_zero]
    rw [hsum P (le_max_left _ _), hsum Q (le_max_right _ _),
      hsum (P + Q) (Finset.sup_le fun w hw ↦ ?_), ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun r _ ↦ by rw [map_add, smul_add]
    · have hsupp : w ∈ (freeAlgebraFinsupp R P).support ∪ (freeAlgebraFinsupp R Q).support := by
        rw [map_add] at hw
        exact Finsupp.support_add hw
      rcases Finset.mem_union.mp hsupp with hwP | hwQ
      · exact (length_le_maxWordLen hwP).trans (le_max_left _ _)
      · exact (length_le_maxWordLen hwQ).trans (le_max_right _ _)
  map_smul' c P := by
    have hsub : maxWordLen (c • P) ≤ maxWordLen P := by
      refine Finset.sup_le fun w hw ↦ length_le_maxWordLen ?_
      have hsupp : (freeAlgebraFinsupp R (c • P)).support ⊆ (freeAlgebraFinsupp R P).support := by
        rw [map_smul]; exact Finsupp.support_smul
      exact hsupp hw
    have hsum :
        (∑ r ∈ Finset.Icc 1 (maxWordLen (c • P)),
          Rat.castHom R (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) • reducedConvPow R A r (c • P)) =
        ∑ r ∈ Finset.Icc 1 (maxWordLen P),
          Rat.castHom R (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) • reducedConvPow R A r (c • P) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hsub) fun r hrP hr ↦ ?_
      rw [Finset.mem_Icc] at hrP
      simp only [Finset.mem_Icc, not_and, not_le] at hr
      rw [reducedConvPow_eq_zero_of_maxWordLen_lt (c • P) (hr hrP.1), smul_zero]
    rw [hsum, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_comm]

lemma convLogId_apply {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    convLogId P = ∑ r ∈ Finset.Icc 1 (maxWordLen P),
      (((-1 : R) ^ (r - 1)) / (r : R)) • reducedConvPow R A r P := by
  change ∑ r ∈ Finset.Icc 1 (maxWordLen P),
      Rat.castHom R (((-1 : ℚ) ^ (r - 1)) / (r : ℚ)) • reducedConvPow R A r P = _
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]

lemma convLogId_eq_sum_of_le {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) {N : ℕ}
    (hN : maxWordLen P ≤ N) :
    convLogId P = ∑ r ∈ Finset.Icc 1 N,
      (((-1 : R) ^ (r - 1)) / (r : R)) • reducedConvPow R A r P := by
  rw [convLogId_apply]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun r hrN hr ↦ ?_
  rw [Finset.mem_Icc] at hrN
  simp only [Finset.mem_Icc, not_and, not_le] at hr
  rw [reducedConvPow_eq_zero_of_maxWordLen_lt P (hr hrN.1), smul_zero]

/-- Right-nested Lie bracketing map `δ(a₁ a₂ ... aₙ) = [a₁, [a₂, ..., aₙ]]` (Dynkin's operator). -/
def dynkinList {R A : Type*} [CommRing R] : List A → FreeAlgebra R A
  | [] => 0
  | [a] => FreeAlgebra.ι R a
  | a :: b :: w =>
    FreeAlgebra.ι R a * dynkinList (b :: w) - dynkinList (b :: w) * FreeAlgebra.ι R a

@[simp] lemma dynkinList_nil {R A : Type*} [CommRing R] :
    dynkinList (R := R) ([] : List A) = 0 := by
  rfl

@[simp] lemma dynkinList_singleton {R A : Type*} [CommRing R] (a : A) :
    dynkinList (R := R) [a] = FreeAlgebra.ι R a := by
  rfl

@[simp] lemma dynkinList_cons_cons {R A : Type*} [CommRing R] (a b : A) (w : List A) :
    dynkinList (R := R) (a :: b :: w) =
      FreeAlgebra.ι R a * dynkinList (b :: w) - dynkinList (b :: w) * FreeAlgebra.ι R a := by
  rfl

lemma dynkinList_mem_lieSpan {R A : Type*} [CommRing R] :
    ∀ w : List A, dynkinList (R := R) w ∈ lieSpan R A
  | [] => (lieSpan R A).zero_mem
  | [a] => LieSubalgebra.subset_lieSpan (Set.mem_range_self a)
  | a :: b :: w => by
    have ha : FreeAlgebra.ι R a ∈ lieSpan R A :=
      LieSubalgebra.subset_lieSpan (Set.mem_range_self a)
    have hrest : dynkinList (R := R) (b :: w) ∈ lieSpan R A := dynkinList_mem_lieSpan (b :: w)
    change ⁅FreeAlgebra.ι R a, dynkinList (R := R) (b :: w)⁆ ∈ lieSpan R A
    exact (lieSpan R A).lie_mem ha hrest

/-- Linear extension of Dynkin's left-to-right commutator map `δ` to `FreeAlgebra R A`. -/
noncomputable def dynkinBracket (R A : Type*) [CommRing R] :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  (Finsupp.lsum R fun w : FreeMonoid A ↦ LinearMap.id.smulRight (dynkinList w.toList)).comp
    (freeAlgebraFinsupp R (A := A)).toLinearMap

@[simp] lemma dynkinBracket_wordBasis (R A : Type*) [CommRing R] (w : FreeMonoid A) :
    dynkinBracket R A (wordBasis R w) = dynkinList w.toList := by
  simp [dynkinBracket]

lemma dynkinBracket_mem_lieSpan {R A : Type*} [CommRing R] (P : FreeAlgebra R A) :
    dynkinBracket R A P ∈ lieSpan R A := by
  rw [eq_sum_wordBasis R P, map_sum]
  refine (lieSpan R A).sum_mem fun w _ ↦ ?_
  rw [map_smul, dynkinBracket_wordBasis]
  exact (lieSpan R A).smul_mem _ (dynkinList_mem_lieSpan w.toList)

end Papers.arxiv_2609_40291

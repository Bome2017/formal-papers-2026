module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Fløystad, "The five-sequence of
   adjoints for combinatorial simplicial complexes", arXiv:2603.06355,
   https://arxiv.org/abs/2603.06355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06355.PosetsAndAdjoints
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.CategoryTheory.Equivalence

/-!
# Categories of Simplicial Complexes and Functorial Stanley–Reisner Dualities

Formalization of Section 4 (and Erratum #2) of Gunnar Fløystad, *"The five-sequence of adjoints
for combinatorial simplicial complexes"* (`arXiv:2603.06355`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): Stanley–Reisner rings & multigrading (4.1),
categories `SC0`/`1`/`2` & `FinSC0`/`1`/`2` (4.2), squarefree ring categories `SqfRing0`/`1`/`2`
& multigrading (4.3), equivalences `(FinSCi)ᵒᵖ ≌ SqfRingi k` (4.4), and Erratum #2.

## Main declarations

- Sec. 4.1: `stanleyReisnerMk_squarefreeMonomial_ne_zero_iff`,
  `stanleyReisnerComplex_stanleyReisnerIdeal_eq`, `mem_stanleyReisnerIdeal_iff_monomial_mem`,
  `multidegreeWeight`, `isWeightedHomogeneous_multidegreeWeight_iff`,
  `isWeightedHomogeneous_monomial_multidegree`, `stanleyReisnerIdeal_isMultiHomogeneous`,
  `stanleyReisnerMk_eq_zero_iff_weightedHomogeneousComponent`
- Sec. 4.2: `notMem_image_of_notMem_scStarStar`, `notMem_preimage_of_notMem_scStarIBang`,
  `SC0`/`1`/`2`, `SC0Hom`/`1`/`2`, `sc0Hom_iff`, `sc1Hom_iff_*`, `sc2Hom_iff_*`, `discreteComplex`,
  `sc2Hom_discreteComplex_iff`, `sc1Hom_iicEmpty_iff`, `exists_sc1Hom_to_iicEmpty_of_bot_lt`,
  `FinSC0`/`1`/`2`, `finSC0ToSC0`, `finSC1ToSC1`, `finSC2ToSC2`
- Sec. 4.3: `SqfRingObj`, `SqfRing0`/`1`/`2`, `SqfRing0Hom`/`1`/`2`, `sqfRing2Hom_map_monomial`,
  `sqfRing2Hom_preserves_multiHomogeneous`, `sqfRing1Hom_map_monomial`,
  `sqfRing1Hom_preserves_multiHomogeneous`, `sqfRing0Hom_not_preserves_multiHomogeneous`
- Sec. 4.4: `stanleyReisnerFunctor0`/`1`/`2`, `sqfRing0Inverse`/`1`/`2`,
  `stanleyReisnerEquivalence0`/`1`/`2`
- Erratum #2: `SqfRing1RawHom`, `SqfRing0RawHom`, `erratum2_sqfRing1Raw_not_full`,
  `erratum2_sqfRing0Raw_not_full`

## Source correspondence

- `AdjSC.tex` (`arXiv:2603.06355`):
  `\label{sec:functSR}` (4.1), `\label{pro:funct-nf}` (4.2), Sections 4.2–4.4.

## Formalization Notes

- Section 4.3 of `AdjSC.tex` omits $\phi(y^\bullet_B) = x^\bullet_A$ in $\mathbf{sqfRing}^1_k$ and
  $\sum_{b \in B} \phi(y_b) = \sum_{a \in A} x_a$ in $\mathbf{sqfRing}^0_k$; on $A = B = \{0\}$,
  $X = Y = \top$, $y_0 \mapsto 1$ and $y_0 \mapsto 0$ fail fullness.
-/

@[expose] public section
namespace Papers.arxiv_2603_06355
open CategoryTheory
/-! ### Section 4.1: Stanley–Reisner rings and fine multigrading -/
section StanleyReisnerSection

/-- Over a nontrivial commutative ring `k`, `squarefreeMonomial k E` has nonzero image in
`MvPolynomial.StanleyReisnerRing k X` iff `(E : Set A) ∈ X`. -/
theorem stanleyReisnerMk_squarefreeMonomial_ne_zero_iff {A k : Type*} [CommRing k] [Nontrivial k]
    (X : LowerSet (Set A)) (E : Finset A) :
    MvPolynomial.stanleyReisnerMk k X (MvPolynomial.squarefreeMonomial k E) ≠ 0 ↔
      (E : Set A) ∈ X := by
  rw [ne_eq, MvPolynomial.stanleyReisnerMk_eq_zero_iff,
    MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, not_not]

/-- Over a finite vertex type `A` and nontrivial commutative semiring `k`, taking the
Stanley–Reisner complex of `MvPolynomial.stanleyReisnerIdeal k X` recovers `X`. -/
@[simp, grind =] theorem stanleyReisnerComplex_stanleyReisnerIdeal_eq {A k : Type*} [Finite A]
    [CommSemiring k] [Nontrivial k] (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerComplex (MvPolynomial.stanleyReisnerIdeal k X) = X := by
  rw [← MvPolynomial.toSetLowerSet_ofSetLowerSet_stanleyReisnerComplex,
    MvPolynomial.ofSetLowerSet_stanleyReisnerComplex_stanleyReisnerIdeal,
    LowerSet.toSetLowerSet_ofSetLowerSet]

/-- A polynomial belongs to `MvPolynomial.stanleyReisnerIdeal k X` iff each support monomial
`MvPolynomial.monomial d (f.coeff d)` belongs to `MvPolynomial.stanleyReisnerIdeal k X`. -/
theorem mem_stanleyReisnerIdeal_iff_monomial_mem {A k : Type*} [CommSemiring k]
    (X : LowerSet (Set A)) (f : MvPolynomial A k) :
    f ∈ MvPolynomial.stanleyReisnerIdeal k X ↔
      ∀ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) ∈ MvPolynomial.stanleyReisnerIdeal k X :=
  by
  classical
  have hmono := MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal k X
  refine ⟨fun hf d hd ↦ ?_, fun hf ↦ f.as_sum ▸ Ideal.sum_mem _ hf⟩
  have hmul : MvPolynomial.monomial d (f.coeff d) =
      MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d (1 : k) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  exact hmul ▸ Ideal.mul_mem_left _ (MvPolynomial.C (f.coeff d))
    (MvPolynomial.isMonomialIdeal_iff.mp hmono hf d hd)

/-- Canonical `(A →₀ ℕ)`-multidegree weight function sending `a : A` to `Finsupp.single a 1`. -/
noncomputable def multidegreeWeight (A : Type*) : A → (A →₀ ℕ) := fun a ↦ Finsupp.single a 1
/-- Definitional formula for `multidegreeWeight`. -/
theorem multidegreeWeight_def (A : Type*) (a : A) :
    multidegreeWeight A a = Finsupp.single a 1 := rfl
/-- Evaluation of `multidegreeWeight`. -/
@[simp, grind =] theorem multidegreeWeight_apply (A : Type*) (a : A) :
    multidegreeWeight A a = Finsupp.single a 1 := rfl
/-- The `Finsupp.weight` induced by `multidegreeWeight A` on `d : A →₀ ℕ` is `d` itself. -/
@[simp, grind =] theorem weight_multidegreeWeight {A : Type*} (d : A →₀ ℕ) :
    Finsupp.weight (multidegreeWeight A) d = d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [multidegreeWeight_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single d
/-- A polynomial is `(A →₀ ℕ)`-multihomogeneous of multidegree `d` iff every nonzero coefficient
occurs at `d`. -/
theorem isWeightedHomogeneous_multidegreeWeight_iff {A k : Type*} [CommSemiring k]
    (f : MvPolynomial A k) (d : A →₀ ℕ) :
    MvPolynomial.IsWeightedHomogeneous (multidegreeWeight A) f d ↔ ∀ c, f.coeff c ≠ 0 → c = d := by
  simp only [MvPolynomial.IsWeightedHomogeneous, weight_multidegreeWeight]
/-- Every monomial `MvPolynomial.monomial d c` is multihomogeneous of multidegree `d`. -/
theorem isWeightedHomogeneous_monomial_multidegree {A k : Type*} [CommSemiring k]
    (d : A →₀ ℕ) (c : k) :
    MvPolynomial.IsWeightedHomogeneous (multidegreeWeight A) (MvPolynomial.monomial d c) d :=
  MvPolynomial.isWeightedHomogeneous_monomial (multidegreeWeight A) d c (weight_multidegreeWeight d)

section MultiGradedIdeal
attribute [local instance] MvPolynomial.weightedGradedAlgebra
/-- `MvPolynomial.stanleyReisnerIdeal k X` is homogeneous for the fine `(A →₀ ℕ)`-multigrading. -/
theorem stanleyReisnerIdeal_isMultiHomogeneous {A k : Type*} [DecidableEq A] [CommSemiring k]
    (X : LowerSet (Set A)) :
    (MvPolynomial.stanleyReisnerIdeal k X).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule k (multidegreeWeight A)) := by
  rw [MvPolynomial.stanleyReisnerIdeal_def]; refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨S, _, rfl⟩; rw [MvPolynomial.squarefreeMonomial_eq_monomial]
  exact ⟨_, isWeightedHomogeneous_monomial_multidegree _ _⟩
/-- An element vanishes in `MvPolynomial.StanleyReisnerRing k X` iff each of its
`(A →₀ ℕ)`-multihomogeneous components vanishes there. -/
theorem stanleyReisnerMk_eq_zero_iff_weightedHomogeneousComponent {A k : Type*}
    [CommRing k] (X : LowerSet (Set A)) (f : MvPolynomial A k) :
    MvPolynomial.stanleyReisnerMk k X f = 0 ↔
      ∀ d : A →₀ ℕ, MvPolynomial.stanleyReisnerMk k X
        (MvPolynomial.weightedHomogeneousComponent (multidegreeWeight A) d f) = 0 := by
  classical
  simp only [MvPolynomial.stanleyReisnerMk_eq_zero_iff]
  exact MvPolynomial.mem_iff_weightedHomogeneousComponent_mem k (multidegreeWeight A)
    (stanleyReisnerIdeal_isMultiHomogeneous X) f
end MultiGradedIdeal
end StanleyReisnerSection
/-! ### Section 4.2: Non-face preservation, `SC₀`, `SC₁`, `SC₂`, examples, and finite subcats -/
section SimplicialCategories

/-- Non-face preservation under `scStarStar`: if `N ∉ X`, then `f '' N ∉ scStarStar f X`. -/
theorem notMem_image_of_notMem_scStarStar {A B : Type*} {f : A → B} {X : LowerSet (Set A)}
    {N : Set A} (hN : N ∉ X) : f '' N ∉ scStarStar f X := by
  rw [mem_scStarStar_iff]; exact fun h ↦ hN (X.lower (Set.subset_preimage_image f N) h)
/-- Non-face preservation under `scStarIBang`: if `C ∉ Y`, then `f ⁻¹' C ∉ scStarIBang f Y`. -/
theorem notMem_preimage_of_notMem_scStarIBang {A B : Type*} {f : A → B} {Y : LowerSet (Set B)}
    {C : Set B} (hC : C ∉ Y) : f ⁻¹' C ∉ scStarIBang f Y := by
  rw [mem_scStarIBang_iff]
  exact fun h ↦ hC (Y.lower ((gc_setStar_setCore f C (f ⁻¹' C)).mp subset_rfl) h)

section CategoriesSC
universe u

/-- Object in the traditional category `SC₀` of combinatorial simplicial complexes. -/
@[ext] structure SC0 : Type (u + 1) where
  /-- Underlying vertex type. -/ carrier : Type u
  /-- Simplicial complex on `carrier`. -/ complex : LowerSet (Set carrier)
/-- Morphism in `SC0` from `X` to `Y`: `f : X.carrier → Y.carrier` with `f^{!!}(X) ≤ Y`. -/
@[ext] structure SC0Hom (X Y : SC0.{u}) : Type u where
  /-- Underlying map on vertex sets. -/ toFun : X.carrier → Y.carrier
  /-- Functoriality on faces. -/ map_complex' : scBangBang toFun X.complex ≤ Y.complex
/-- Identity morphism in `SC0`. -/
def SC0Hom.id (X : SC0.{u}) : SC0Hom X X := ⟨_root_.id, by rw [scBangBang_id]; rfl⟩
/-- Composition of morphisms in `SC0`. -/
def SC0Hom.comp {X Y Z : SC0.{u}} (g : SC0Hom Y Z) (f : SC0Hom X Y) : SC0Hom X Z :=
  ⟨g.toFun ∘ f.toFun, (scBangBang_comp_apply g.toFun f.toFun X.complex).symm ▸
    (OrderHomClass.mono (scBangBang g.toFun) f.map_complex').trans g.map_complex'⟩
/-- Category structure on `SC0`. -/
instance : Category.{u} SC0.{u} where
  Hom := SC0Hom; id := SC0Hom.id; comp f g := SC0Hom.comp g f
  id_comp _ := (by ext; rfl); comp_id _ := (by ext; rfl); assoc _ _ _ := (by ext; rfl)
/-- Underlying vertex map of the identity morphism in `SC0`. -/
@[simp, grind =] theorem SC0.id_toFun (X : SC0.{u}) : (𝟙 X : X ⟶ X).toFun = _root_.id := rfl
/-- Underlying vertex map of a composite morphism in `SC0`. -/
@[simp, grind =] theorem SC0.comp_toFun {X Y Z : SC0.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
/-- A morphism in `SC0` carries every face of `X` to a face of `Y`. -/
theorem SC0Hom.map_image {X Y : SC0.{u}} (f : X ⟶ Y) {D : Set X.carrier}
    (hD : D ∈ X.complex) : f.toFun '' D ∈ Y.complex :=
  (mem_scStarBang_iff f.toFun Y.complex D).mp
    ((gc_scBangBang_scStarBang f.toFun X.complex Y.complex).mp f.map_complex' hD)
/-- Characterization of `SC0` morphisms: `f^{!!}(X) ≤ Y` iff `∀ D ∈ X, f '' D ∈ Y`. -/
theorem sc0Hom_iff {X Y : SC0.{u}} (f : X.carrier → Y.carrier) :
    scBangBang f X.complex ≤ Y.complex ↔ ∀ D ∈ X.complex, f '' D ∈ Y.complex := by
  rw [gc_scBangBang_scStarBang f]; exact forall₂_congr fun D _ ↦ mem_scStarBang_iff f Y.complex D

/-- Object in the category `SC₁` of combinatorial simplicial complexes. -/
@[ext] structure SC1 : Type (u + 1) where
  /-- Underlying vertex type. -/ carrier : Type u
  /-- Simplicial complex on `carrier`. -/ complex : LowerSet (Set carrier)
/-- Morphism in `SC1` from `X` to `Y`: `f : X.carrier → Y.carrier` with `f^{**}(X) ≤ Y`. -/
@[ext] structure SC1Hom (X Y : SC1.{u}) : Type u where
  /-- Underlying map on vertex sets. -/ toFun : X.carrier → Y.carrier
  /-- Simplicial condition `f^{**}(X) ≤ Y`. -/ map_complex' : scStarStar toFun X.complex ≤ Y.complex
/-- Identity morphism in `SC1`. -/
def SC1Hom.id (X : SC1.{u}) : SC1Hom X X := ⟨_root_.id, by rw [scStarStar_id]; rfl⟩
/-- Composition of morphisms in `SC1`. -/
def SC1Hom.comp {X Y Z : SC1.{u}} (g : SC1Hom Y Z) (f : SC1Hom X Y) : SC1Hom X Z :=
  ⟨g.toFun ∘ f.toFun, (scStarStar_comp_apply g.toFun f.toFun X.complex).symm ▸
    (OrderHomClass.mono (scStarStar g.toFun) f.map_complex').trans g.map_complex'⟩
/-- Category structure on `SC1`. -/
instance : Category.{u} SC1.{u} where
  Hom := SC1Hom; id := SC1Hom.id; comp f g := SC1Hom.comp g f
  id_comp _ := (by ext; rfl); comp_id _ := (by ext; rfl); assoc _ _ _ := (by ext; rfl)
/-- Underlying vertex map of the identity morphism in `SC1`. -/
@[simp, grind =] theorem SC1.id_toFun (X : SC1.{u}) : (𝟙 X : X ⟶ X).toFun = _root_.id := rfl
/-- Underlying vertex map of a composite morphism in `SC1`. -/
@[simp, grind =] theorem SC1.comp_toFun {X Y Z : SC1.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
/-- For a morphism `f : X ⟶ Y` in `SC1`, if `f ⁻¹' C ∈ X.complex`, then `C ∈ Y.complex`. -/
theorem SC1Hom.mem_of_preimage {X Y : SC1.{u}} (f : X ⟶ Y) {C : Set Y.carrier}
    (hC : f.toFun ⁻¹' C ∈ X.complex) : C ∈ Y.complex :=
  f.map_complex' ((mem_scStarStar_iff f.toFun X.complex C).mpr hC)
/-- Adjunction equivalence for `SC1` morphisms: `f^{**}(X) ≤ Y ↔ X ≤ f^{*!}(Y)`. -/
theorem sc1Hom_iff_le_scStarIBang {X Y : SC1.{u}} (f : X.carrier → Y.carrier) :
    scStarStar f X.complex ≤ Y.complex ↔ X.complex ≤ scStarIBang f Y.complex :=
  gc_scStarStar_scStarIBang f X.complex Y.complex
/-- Preimage characterization of `SC1` morphisms: `f^{**}(X) ≤ Y` iff `f ⁻¹' C ∈ X → C ∈ Y`. -/
theorem sc1Hom_iff_preimage {X Y : SC1.{u}} (f : X.carrier → Y.carrier) :
    scStarStar f X.complex ≤ Y.complex ↔ ∀ C : Set Y.carrier, f ⁻¹' C ∈ X.complex → C ∈ Y.complex :=
  Iff.rfl
private theorem biUnion_preimage_singleton {A B : Type*} (f : A → B) (C : Set B) :
    (⋃ b ∈ C, f ⁻¹' {b}) = f ⁻¹' C := by ext a; simp
/-- Color-class partition characterization of `SC1` morphisms via `⋃ b ∈ C, f ⁻¹' {b}`. -/
theorem sc1Hom_iff_biUnion_preimage {X Y : SC1.{u}} (f : X.carrier → Y.carrier) :
    scStarStar f X.complex ≤ Y.complex ↔
      ∀ C : Set Y.carrier, (⋃ b ∈ C, f ⁻¹' {b}) ∈ X.complex → C ∈ Y.complex := by
  simp_rw [biUnion_preimage_singleton]; exact sc1Hom_iff_preimage f

/-- Object in the category `SC₂` of combinatorial simplicial complexes. -/
@[ext] structure SC2 : Type (u + 1) where
  /-- Underlying vertex type. -/ carrier : Type u
  /-- Simplicial complex on `carrier`. -/ complex : LowerSet (Set carrier)
/-- Morphism in `SC2` from `X` to `Y`: `g : Y.carrier → X.carrier` with `X ≤ g^{**}(Y)`. -/
@[ext] structure SC2Hom (X Y : SC2.{u}) : Type u where
  /-- Underlying contravariant map `Y.carrier → X.carrier`. -/ toFun : Y.carrier → X.carrier
  /-- Simplicial condition `X ≤ g^{**}(Y)`. -/ map_complex' : X.complex ≤ scStarStar toFun Y.complex
/-- Identity morphism in `SC2`. -/
def SC2Hom.id (X : SC2.{u}) : SC2Hom X X := ⟨_root_.id, by rw [scStarStar_id]; rfl⟩
/-- Composition of morphisms in `SC2` (covariant on complexes, contravariant on vertex maps). -/
def SC2Hom.comp {X Y Z : SC2.{u}} (g : SC2Hom Y Z) (f : SC2Hom X Y) : SC2Hom X Z :=
  ⟨f.toFun ∘ g.toFun, (scStarStar_comp_apply f.toFun g.toFun Z.complex).symm ▸
    f.map_complex'.trans (OrderHomClass.mono (scStarStar f.toFun) g.map_complex')⟩
/-- Category structure on `SC2`. -/
instance : Category.{u} SC2.{u} where
  Hom := SC2Hom; id := SC2Hom.id; comp f g := SC2Hom.comp g f
  id_comp _ := (by ext; rfl); comp_id _ := (by ext; rfl); assoc _ _ _ := (by ext; rfl)
/-- Underlying vertex map of the identity morphism in `SC2`. -/
@[simp, grind =] theorem SC2.id_toFun (X : SC2.{u}) : (𝟙 X : X ⟶ X).toFun = _root_.id := rfl
/-- Underlying vertex map of a composite morphism in `SC2`. -/
@[simp, grind =] theorem SC2.comp_toFun {X Y Z : SC2.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = f.toFun ∘ g.toFun := rfl
/-- For `g : X ⟶ Y` in `SC2`, every face `D ∈ X.complex` satisfies `g.toFun ⁻¹' D ∈ Y.complex`. -/
theorem SC2Hom.preimage_mem {X Y : SC2.{u}} (g : X ⟶ Y) {D : Set X.carrier}
    (hD : D ∈ X.complex) : g.toFun ⁻¹' D ∈ Y.complex :=
  (mem_scStarStar_iff g.toFun Y.complex D).mp (g.map_complex' hD)
/-- Adjunction equivalence for `SC2` morphisms: `X ≤ g^{**}(Y) ↔ g^{*!}(X) ≤ Y`. -/
theorem sc2Hom_iff_scStarBang_le {X Y : SC2.{u}} (g : Y.carrier → X.carrier) :
    X.complex ≤ scStarStar g Y.complex ↔ scStarBang g X.complex ≤ Y.complex :=
  (gc_scStarBang_scStarStar g X.complex Y.complex).symm
/-- Preimage characterization of `SC2` morphisms: `X ≤ g^{**}(Y)` iff `∀ D ∈ X, g ⁻¹' D ∈ Y`. -/
theorem sc2Hom_iff_preimage {X Y : SC2.{u}} (g : Y.carrier → X.carrier) :
    X.complex ≤ scStarStar g Y.complex ↔ ∀ D ∈ X.complex, g ⁻¹' D ∈ Y.complex := Iff.rfl
/-- Blow-up characterization of `SC2` morphisms via `⋃ a ∈ D, g ⁻¹' {a}`. -/
theorem sc2Hom_iff_biUnion_preimage {X Y : SC2.{u}} (g : Y.carrier → X.carrier) :
    X.complex ≤ scStarStar g Y.complex ↔ ∀ D ∈ X.complex, (⋃ a ∈ D, g ⁻¹' {a}) ∈ Y.complex := by
  simp_rw [biUnion_preimage_singleton]; exact sc2Hom_iff_preimage g

end CategoriesSC

section Examples
universe u

/-- The discrete simplicial complex on `A`: down-set generated by all singletons `{a}`. -/
def discreteComplex (A : Type*) : LowerSet (Set A) :=
  lowerClosure (Set.range fun a : A ↦ ({a} : Set A))
/-- Definitional formula for `discreteComplex`. -/
theorem discreteComplex_def (A : Type*) :
    discreteComplex A = lowerClosure (Set.range fun a : A ↦ ({a} : Set A)) := rfl
/-- Membership criterion for `discreteComplex A`: `D ∈ discreteComplex A ↔ ∃ a : A, D ⊆ {a}`. -/
@[simp, grind =] theorem mem_discreteComplex_iff {A : Type*} (D : Set A) :
    D ∈ discreteComplex A ↔ ∃ a : A, D ⊆ {a} := by
  rw [discreteComplex_def, mem_lowerClosure]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, hDa⟩ ↦ ⟨a, hDa⟩, fun ⟨a, hDa⟩ ↦ ⟨{a}, ⟨a, rfl⟩, hDa⟩⟩
/-- When `A` is nonempty, `D ∈ discreteComplex A ↔ D = ∅ ∨ ∃ a : A, D = {a}`. -/
theorem mem_discreteComplex_iff_of_nonempty {A : Type*} [Nonempty A] (D : Set A) :
    D ∈ discreteComplex A ↔ D = ∅ ∨ ∃ a : A, D = {a} := by
  rw [mem_discreteComplex_iff]; refine ⟨fun ⟨a, hDa⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Set.subset_singleton_iff_eq.mp hDa with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨a, rfl⟩
  · rcases h with rfl | ⟨a, rfl⟩ <;> [exact ⟨Classical.arbitrary A, Set.empty_subset _⟩;
      exact ⟨a, subset_rfl⟩]
/-- Every singleton `{a}` is a facet of `discreteComplex A`. -/
theorem isFacet_discreteComplex_singleton {A : Type*} (a : A) :
    (discreteComplex A).IsFacet ({a} : Set A) := by
  rw [LowerSet.isFacet_iff]
  refine ⟨(mem_discreteComplex_iff _).mpr ⟨a, subset_rfl⟩, fun T hT haT ↦ ?_⟩
  obtain ⟨b, hTb⟩ := (mem_discreteComplex_iff T).mp hT
  exact (Set.mem_singleton_iff.mp (hTb (haT rfl))) ▸ hTb
/-- Morphism criterion from `discreteComplex A` in `SC₂` via fiber faces `g ⁻¹' {a} ∈ Y`. -/
theorem sc2Hom_discreteComplex_iff {A B : Type*} (Y : LowerSet (Set B)) (g : B → A) :
    discreteComplex A ≤ scStarStar g Y ↔ ∀ a : A, g ⁻¹' {a} ∈ Y := by
  refine ⟨fun h a ↦ (mem_scStarStar_iff g Y {a}).mp
      (h ((mem_discreteComplex_iff _).mpr ⟨a, subset_rfl⟩)), fun h D hD ↦ ?_⟩
  obtain ⟨a, hDa⟩ := (mem_discreteComplex_iff D).mp hD
  exact (mem_scStarStar_iff g Y D).mpr (Y.lower (Set.preimage_mono hDa) (h a))
/-- Bijection between morphisms `⟨A, discreteComplex A⟩ ⟶ ⟨B, Y⟩` in `SC2` and `Y`-partitions. -/
def sc2HomEquiv_discreteComplex {A B : Type u} (Y : LowerSet (Set B)) :
    (SC2.mk A (discreteComplex A) ⟶ SC2.mk B Y) ≃ {g : B → A // ∀ a : A, g ⁻¹' {a} ∈ Y} where
  toFun G := ⟨G.toFun, (sc2Hom_discreteComplex_iff Y G.toFun).mp G.map_complex'⟩
  invFun g := ⟨g.1, (sc2Hom_discreteComplex_iff Y g.1).mpr g.2⟩
  left_inv _ := rfl; right_inv _ := rfl
/-- Morphism criterion into `LowerSet.Iic ∅` in `SC₁`: no monochromatic fiber is a face. -/
theorem sc1Hom_iicEmpty_iff {A B : Type*} (X : LowerSet (Set A)) (f : A → B) :
    scStarStar f X ≤ LowerSet.Iic (∅ : Set B) ↔ ∀ b : B, f ⁻¹' {b} ∉ X := by
  refine ⟨fun h b hb ↦ (h ((mem_scStarStar_iff f X {b}).mpr hb)) rfl, fun h C hC b hbC ↦ ?_⟩
  exact False.elim (h b (X.lower (Set.preimage_mono (Set.singleton_subset_iff.mpr hbC))
    ((mem_scStarStar_iff f X C).mp hC)))
/-- Bijection between `⟨A, X⟩ ⟶ ⟨B, Iic ∅⟩` in `SC1` and `X`-nonmonochromatic colorings. -/
def sc1HomEquiv_iicEmpty {A B : Type u} (X : LowerSet (Set A)) :
    (SC1.mk A X ⟶ SC1.mk B (LowerSet.Iic (∅ : Set B))) ≃ {f : A → B // ∀ b : B, f ⁻¹' {b} ∉ X}
    where
  toFun F := ⟨F.toFun, (sc1Hom_iicEmpty_iff X F.toFun).mp F.map_complex'⟩
  invFun f := ⟨f.1, (sc1Hom_iicEmpty_iff X f.1).mpr f.2⟩
  left_inv _ := rfl; right_inv _ := rfl
/-- Witness of a morphism in `SC₁` from `discreteComplex (Fin 2)` (`⊥ < X`) into
`LowerSet.Iic (∅ : Set (Fin 1))`, whereas no morphism exists between them in `SC₀`. -/
theorem exists_sc1Hom_to_iicEmpty_of_bot_lt :
    let X := discreteComplex (Fin 2); let Y := LowerSet.Iic (∅ : Set (Fin 1))
    ⊥ < X ∧ Y < LowerSet.Iic (Set.univ : Set (Fin 1)) ∧
      Nonempty (SC1.mk (Fin 2) X ⟶ SC1.mk (Fin 1) Y) ∧
      IsEmpty (SC0.mk (Fin 2) X ⟶ SC0.mk (Fin 1) Y) := by
  intro X Y
  have hbot : ⊥ < X := lt_of_le_of_ne bot_le fun h ↦ by
    have h0 : ({0} : Set (Fin 2)) ∈ X := (mem_discreteComplex_iff _).mpr ⟨0, subset_rfl⟩
    rw [← h] at h0; exact h0
  have hY : Y < LowerSet.Iic (Set.univ : Set (Fin 1)) := lt_of_le_of_ne
    (fun _ _ ↦ LowerSet.mem_Iic_iff.mpr (Set.subset_univ _)) fun h ↦
      (show (Set.univ : Set (Fin 1)) ∈ Y from h ▸ Set.Subset.rfl) (Set.mem_univ 0)
  have hf : ∀ b : Fin 1, (fun _ : Fin 2 ↦ (0 : Fin 1)) ⁻¹' {b} ∉ X := fun b hb ↦ by
    obtain ⟨a, ha⟩ := (mem_discreteComplex_iff _).mp hb; obtain rfl := Subsingleton.elim b 0
    exact absurd ((Set.mem_singleton_iff.mp (ha (rfl : (0 : Fin 2) ∈ _))).trans
      (Set.mem_singleton_iff.mp (ha (rfl : (1 : Fin 2) ∈ _))).symm) (by decide)
  exact ⟨hbot, hY, ⟨⟨fun _ ↦ 0, (sc1Hom_iicEmpty_iff X _).mpr hf⟩⟩,
    ⟨fun F ↦ (F.map_image ((mem_discreteComplex_iff ({0} : Set (Fin 2))).mpr ⟨0, subset_rfl⟩))
      ⟨0, rfl, rfl⟩⟩⟩

end Examples
section FiniteSubcategories
universe u

/-- Object in the full subcategory `FinSC₀` of `SC₀` on finite vertex sets. -/
structure FinSC0 : Type (u + 1) where
  /-- Underlying finite vertex type. -/ carrier : Type u
  /-- Finiteness of vertex type. -/ [fintype : Fintype carrier]
  /-- Simplicial complex on `carrier`. -/ complex : LowerSet (Set carrier)
attribute [instance] FinSC0.fintype
/-- Forget finiteness to view `X : FinSC0` as an object of `SC0`. -/
abbrev FinSC0.toSC0 (X : FinSC0.{u}) : SC0.{u} := ⟨X.carrier, X.complex⟩
/-- Category structure on `FinSC0`. -/
instance : Category.{u} FinSC0.{u} where
  Hom X Y := SC0Hom X.toSC0 Y.toSC0; id X := SC0Hom.id X.toSC0; comp f g := SC0Hom.comp g f
  id_comp _ := (by ext; rfl); comp_id _ := (by ext; rfl); assoc _ _ _ := (by ext; rfl)
/-- Extensionality for morphisms in `FinSC0`. -/
@[ext] theorem FinSC0.hom_ext {X Y : FinSC0.{u}} {f g : X ⟶ Y} (h : f.toFun = g.toFun) : f = g :=
  SC0Hom.ext h
/-- Underlying vertex map of the identity morphism in `FinSC0`. -/
@[simp, grind =] theorem FinSC0.id_toFun (X : FinSC0.{u}) : (𝟙 X : X ⟶ X).toFun = _root_.id := rfl
/-- Underlying vertex map of a composite morphism in `FinSC0`. -/
@[simp, grind =] theorem FinSC0.comp_toFun {X Y Z : FinSC0.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
/-- Full embedding functor `FinSC0 ⥤ SC0`. -/
def finSC0ToSC0 : FinSC0.{u} ⥤ SC0.{u} where obj := FinSC0.toSC0; map f := f
/-- `finSC0ToSC0` is fully faithful. -/
def finSC0ToSC0_fullyFaithful : (finSC0ToSC0.{u}).FullyFaithful where preimage f := f
/-- Fullness of the embedding `finSC0ToSC0`. -/
instance : (finSC0ToSC0.{u}).Full := (finSC0ToSC0_fullyFaithful.{u}).full
/-- Faithfulness of the embedding `finSC0ToSC0`. -/
instance : (finSC0ToSC0.{u}).Faithful := (finSC0ToSC0_fullyFaithful.{u}).faithful

/-- Object in the full subcategory `FinSC₁` of `SC₁` on finite vertex sets. -/
structure FinSC1 : Type (u + 1) where
  /-- Underlying finite vertex type. -/ carrier : Type u
  /-- Finiteness of vertex type. -/ [fintype : Fintype carrier]
  /-- Simplicial complex on `carrier`. -/ complex : LowerSet (Set carrier)
attribute [instance] FinSC1.fintype
/-- Forget finiteness to view `X : FinSC1` as an object of `SC1`. -/
abbrev FinSC1.toSC1 (X : FinSC1.{u}) : SC1.{u} := ⟨X.carrier, X.complex⟩
/-- Category structure on `FinSC1`. -/
instance : Category.{u} FinSC1.{u} where
  Hom X Y := SC1Hom X.toSC1 Y.toSC1; id X := SC1Hom.id X.toSC1; comp f g := SC1Hom.comp g f
  id_comp _ := (by ext; rfl); comp_id _ := (by ext; rfl); assoc _ _ _ := (by ext; rfl)
/-- Extensionality for morphisms in `FinSC1`. -/
@[ext] theorem FinSC1.hom_ext {X Y : FinSC1.{u}} {f g : X ⟶ Y} (h : f.toFun = g.toFun) : f = g :=
  SC1Hom.ext h
/-- Underlying vertex map of the identity morphism in `FinSC1`. -/
@[simp, grind =] theorem FinSC1.id_toFun (X : FinSC1.{u}) : (𝟙 X : X ⟶ X).toFun = _root_.id := rfl
/-- Underlying vertex map of a composite morphism in `FinSC1`. -/
@[simp, grind =] theorem FinSC1.comp_toFun {X Y Z : FinSC1.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
/-- Full embedding functor `FinSC1 ⥤ SC1`. -/
def finSC1ToSC1 : FinSC1.{u} ⥤ SC1.{u} where obj := FinSC1.toSC1; map f := f
/-- `finSC1ToSC1` is fully faithful. -/
def finSC1ToSC1_fullyFaithful : (finSC1ToSC1.{u}).FullyFaithful where preimage f := f
/-- Fullness of the embedding `finSC1ToSC1`. -/
instance : (finSC1ToSC1.{u}).Full := (finSC1ToSC1_fullyFaithful.{u}).full
/-- Faithfulness of the embedding `finSC1ToSC1`. -/
instance : (finSC1ToSC1.{u}).Faithful := (finSC1ToSC1_fullyFaithful.{u}).faithful

/-- Object in the full subcategory `FinSC₂` of `SC₂` on finite vertex sets. -/
structure FinSC2 : Type (u + 1) where
  /-- Underlying finite vertex type. -/ carrier : Type u
  /-- Finiteness of vertex type. -/ [fintype : Fintype carrier]
  /-- Simplicial complex on `carrier`. -/ complex : LowerSet (Set carrier)
attribute [instance] FinSC2.fintype
/-- Forget finiteness to view `X : FinSC2` as an object of `SC2`. -/
abbrev FinSC2.toSC2 (X : FinSC2.{u}) : SC2.{u} := ⟨X.carrier, X.complex⟩
/-- Category structure on `FinSC2`. -/
instance : Category.{u} FinSC2.{u} where
  Hom X Y := SC2Hom X.toSC2 Y.toSC2; id X := SC2Hom.id X.toSC2; comp f g := SC2Hom.comp g f
  id_comp _ := (by ext; rfl); comp_id _ := (by ext; rfl); assoc _ _ _ := (by ext; rfl)
/-- Extensionality for morphisms in `FinSC2`. -/
@[ext] theorem FinSC2.hom_ext {X Y : FinSC2.{u}} {f g : X ⟶ Y} (h : f.toFun = g.toFun) : f = g :=
  SC2Hom.ext h
/-- Underlying vertex map of the identity morphism in `FinSC2`. -/
@[simp, grind =] theorem FinSC2.id_toFun (X : FinSC2.{u}) : (𝟙 X : X ⟶ X).toFun = _root_.id := rfl
/-- Underlying vertex map of a composite morphism in `FinSC2`. -/
@[simp, grind =] theorem FinSC2.comp_toFun {X Y Z : FinSC2.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = f.toFun ∘ g.toFun := rfl
/-- Full embedding functor `FinSC2 ⥤ SC2`. -/
def finSC2ToSC2 : FinSC2.{u} ⥤ SC2.{u} where obj := FinSC2.toSC2; map f := f
/-- `finSC2ToSC2` is fully faithful. -/
def finSC2ToSC2_fullyFaithful : (finSC2ToSC2.{u}).FullyFaithful where preimage f := f
/-- Fullness of the embedding `finSC2ToSC2`. -/
instance : (finSC2ToSC2.{u}).Full := (finSC2ToSC2_fullyFaithful.{u}).full
/-- Faithfulness of the embedding `finSC2ToSC2`. -/
instance : (finSC2ToSC2.{u}).Faithful := (finSC2ToSC2_fullyFaithful.{u}).faithful
end FiniteSubcategories
end SimplicialCategories
/-! ### Section 4.3: Squarefree monomial ring categories and multigrading preservation -/
section SquarefreeRingCategories
universe u v
/-- Presented squarefree monomial quotient ring object `k[x_Var] / ideal` with finite `Var`. -/
structure SqfRingObj (k : Type v) [CommRing k] : Type (max (u + 1) (v + 1)) where
  /-- Finite set of polynomial indeterminates. -/ Var : Type u
  /-- Finiteness of `Var`. -/ [fintypeVar : Fintype Var]
  /-- Defining ideal in `MvPolynomial Var k`. -/ ideal : Ideal (MvPolynomial Var k)
  /-- Proof that `ideal` is a squarefree monomial ideal. -/
  isSquarefree : MvPolynomial.IsSquarefreeMonomialIdeal ideal
attribute [instance] SqfRingObj.fintypeVar
section ObjAPI
variable {k : Type v} [CommRing k]
/-- The quotient `k`-algebra `MvPolynomial R.Var k ⧸ R.ideal` represented by `R`. -/
abbrev SqfRingObj.ring (R : SqfRingObj.{u, v} k) : Type (max u v) := MvPolynomial R.Var k ⧸ R.ideal
/-- Canonical quotient homomorphism `MvPolynomial R.Var k →ₐ[k] R.ring`. -/
noncomputable def SqfRingObj.mkQuot (R : SqfRingObj.{u, v} k) :
    MvPolynomial R.Var k →ₐ[k] R.ring := Ideal.Quotient.mkₐ k R.ideal
/-- Associated Stanley–Reisner simplicial complex `MvPolynomial.stanleyReisnerComplex R.ideal`. -/
noncomputable def SqfRingObj.complex (R : SqfRingObj.{u, v} k) : LowerSet (Set R.Var) :=
  MvPolynomial.stanleyReisnerComplex R.ideal
/-- Definitional formula for `SqfRingObj.complex`. -/
theorem SqfRingObj.complex_def (R : SqfRingObj.{u, v} k) :
    R.complex = MvPolynomial.stanleyReisnerComplex R.ideal := rfl
/-- Every `R : SqfRingObj k` has `MvPolynomial.stanleyReisnerIdeal k R.complex = R.ideal`. -/
@[simp, grind =] theorem SqfRingObj.stanleyReisnerIdeal_complex (R : SqfRingObj.{u, v} k) :
    MvPolynomial.stanleyReisnerIdeal k R.complex = R.ideal :=
  MvPolynomial.isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp R.isSquarefree
/-- Lift a polynomial `k`-algebra map `φ` satisfying `R₁.ideal ≤ R₂.ideal.comap φ` to quotients. -/
noncomputable def SqfRingObj.quotientMap {R₁ R₂ : SqfRingObj.{u, v} k}
    (φ : MvPolynomial R₁.Var k →ₐ[k] MvPolynomial R₂.Var k)
    (hφ : R₁.ideal ≤ R₂.ideal.comap φ) : R₁.ring →ₐ[k] R₂.ring :=
  Ideal.Quotient.liftₐ R₁.ideal ((Ideal.Quotient.mkₐ k R₂.ideal).comp φ) fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hφ hx)
/-- Action of `SqfRingObj.quotientMap` on quotient images. -/
@[simp, grind =] theorem SqfRingObj.quotientMap_mkQuot {R₁ R₂ : SqfRingObj.{u, v} k}
    (φ : MvPolynomial R₁.Var k →ₐ[k] MvPolynomial R₂.Var k)
    (hφ : R₁.ideal ≤ R₂.ideal.comap φ) (p : MvPolynomial R₁.Var k) :
    SqfRingObj.quotientMap φ hφ (R₁.mkQuot p) = R₂.mkQuot (φ p) := rfl
end ObjAPI
/-- Object wrapper for the category `SqfRing0 k` (repaired $\mathbf{sqfRing}^0_k$). -/
structure SqfRing0 (k : Type v) [CommRing k] : Type (max (u + 1) (v + 1)) where
  /-- Underlying presented squarefree monomial ring. -/ toObj : SqfRingObj.{u, v} k
/-- Object wrapper for the category `SqfRing1 k` (repaired $\mathbf{sqfRing}^1_k$). -/
structure SqfRing1 (k : Type v) [CommRing k] : Type (max (u + 1) (v + 1)) where
  /-- Underlying presented squarefree monomial ring. -/ toObj : SqfRingObj.{u, v} k
/-- Object wrapper for the category `SqfRing2 k` ($\mathbf{sqfRing}^2_k$). -/
structure SqfRing2 (k : Type v) [CommRing k] : Type (max (u + 1) (v + 1)) where
  /-- Underlying presented squarefree monomial ring. -/ toObj : SqfRingObj.{u, v} k
section RingMorphisms
noncomputable section
variable {k : Type v} [CommRing k]

/-- Morphism in `SqfRing0 k`: `hom` preserving ideals, sending each `X b` to a sum over pairwise
disjoint sets `A_ b`, and preserving `∑ b, hom (X b) = ∑ a, X a`. -/
@[ext] structure SqfRing0Hom (R₁ R₂ : SqfRing0.{u, v} k) : Type (max u v) where
  /-- Underlying algebra map. -/ hom : MvPolynomial R₁.toObj.Var k →ₐ[k] MvPolynomial R₂.toObj.Var k
  /-- Ideal compatibility. -/ comap_le : R₁.toObj.ideal ≤ R₂.toObj.ideal.comap hom
  /-- Disjoint variable-sum condition plus total variable sum preservation. -/
  map_var_cond :
    (∃ A_ : R₁.toObj.Var → Finset R₂.toObj.Var,
      Pairwise (Function.onFun Disjoint A_) ∧
        (∀ b, hom (MvPolynomial.X b) = ∑ a ∈ A_ b, MvPolynomial.X a)) ∧
    ∑ b : R₁.toObj.Var, hom (MvPolynomial.X b) = ∑ a : R₂.toObj.Var, MvPolynomial.X a
/-- Induced `k`-algebra homomorphism on Stanley–Reisner quotient rings. -/
def SqfRing0Hom.quotientMap {R₁ R₂ : SqfRing0.{u, v} k} (φ : SqfRing0Hom R₁ R₂) :
    R₁.toObj.ring →ₐ[k] R₂.toObj.ring := SqfRingObj.quotientMap φ.hom φ.comap_le
/-- Identity morphism in `SqfRing0 k`. -/
def SqfRing0Hom.id (R : SqfRing0.{u, v} k) : SqfRing0Hom R R where
  hom := AlgHom.id k (MvPolynomial R.toObj.Var k); comap_le := fun _ hx ↦ hx
  map_var_cond :=
    ⟨⟨fun b ↦ {b}, fun _ _ hne ↦ Finset.disjoint_singleton.mpr hne, fun _ ↦ by simp⟩, by simp⟩
/-- Composition of morphisms in `SqfRing0 k`. -/
def SqfRing0Hom.comp {R₁ R₂ R₃ : SqfRing0.{u, v} k}
    (ψ : SqfRing0Hom R₂ R₃) (φ : SqfRing0Hom R₁ R₂) : SqfRing0Hom R₁ R₃ where
  hom := ψ.hom.comp φ.hom; comap_le := fun _ hx ↦ ψ.comap_le (φ.comap_le hx)
  map_var_cond := by
    classical
    rcases φ.map_var_cond with ⟨⟨A₁, hdisj₁, hX₁⟩, hsum₁⟩
    rcases ψ.map_var_cond with ⟨⟨A₂, hdisj₂, hX₂⟩, hsum₂⟩
    refine ⟨⟨fun c ↦ (A₁ c).biUnion A₂, fun c₁ c₂ hne ↦ ?_, fun c ↦ ?_⟩, ?_⟩
    · change Disjoint _ _; rw [Finset.disjoint_left]; intro a ha₁ ha₂
      obtain ⟨b₁, hb₁, ha₁⟩ := Finset.mem_biUnion.mp ha₁
      obtain ⟨b₂, hb₂, ha₂⟩ := Finset.mem_biUnion.mp ha₂
      have hbne : b₁ ≠ b₂ := fun h ↦ by subst h; exact Finset.disjoint_left.mp (hdisj₁ hne) hb₁ hb₂
      exact Finset.disjoint_left.mp (hdisj₂ hbne) ha₁ ha₂
    · simp only [AlgHom.coe_comp, Function.comp_apply, hX₁, map_sum, hX₂]
      exact (Finset.sum_biUnion fun _ _ _ _ hbne ↦ hdisj₂ hbne).symm
    · calc ∑ c : R₁.toObj.Var, (ψ.hom.comp φ.hom) (MvPolynomial.X c)
          = ψ.hom (∑ c : R₁.toObj.Var, φ.hom (MvPolynomial.X c)) := by rw [map_sum]; rfl
        _ = ∑ b : R₂.toObj.Var, ψ.hom (MvPolynomial.X b) := by rw [hsum₁, map_sum]
        _ = ∑ a : R₃.toObj.Var, MvPolynomial.X a := hsum₂
/-- Category structure on `SqfRing0 k`. -/
instance : Category.{max u v} (SqfRing0.{u, v} k) where
  Hom := SqfRing0Hom; id := SqfRing0Hom.id; comp φ ψ := SqfRing0Hom.comp ψ φ
  id_comp _ := (by ext; rfl); comp_id _ := (by ext; rfl); assoc _ _ _ := (by ext; rfl)
/-- Underlying polynomial algebra map of the identity morphism in `SqfRing0 k`. -/
@[simp, grind =] theorem SqfRing0.id_hom (R : SqfRing0.{u, v} k) :
    (𝟙 R : R ⟶ R).hom = AlgHom.id k (MvPolynomial R.toObj.Var k) := rfl
/-- Underlying polynomial algebra map of a composite morphism in `SqfRing0 k`. -/
@[simp, grind =] theorem SqfRing0.comp_hom {R₁ R₂ R₃ : SqfRing0.{u, v} k}
    (φ : R₁ ⟶ R₂) (ψ : R₂ ⟶ R₃) : (φ ≫ ψ).hom = ψ.hom.comp φ.hom := rfl
/-- `SqfRing0Hom.quotientMap` preserves identity morphisms. -/
@[simp] theorem SqfRing0Hom.quotientMap_id (R : SqfRing0.{u, v} k) :
    (𝟙 R : R ⟶ R).quotientMap = AlgHom.id k R.toObj.ring :=
  by ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
/-- `SqfRing0Hom.quotientMap` preserves composition. -/
@[simp] theorem SqfRing0Hom.quotientMap_comp {R₁ R₂ R₃ : SqfRing0.{u, v} k}
    (φ : R₁ ⟶ R₂) (ψ : R₂ ⟶ R₃) : (φ ≫ ψ).quotientMap = ψ.quotientMap.comp φ.quotientMap :=
  by ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- Morphism in `SqfRing1 k`: `hom` preserving ideals, mapping every `squarefreeMonomial k C`
to some `squarefreeMonomial k D`, and mapping `squarefreeMonomial k Finset.univ` to itself. -/
@[ext] structure SqfRing1Hom (R₁ R₂ : SqfRing1.{u, v} k) : Type (max u v) where
  /-- Underlying algebra map. -/ hom : MvPolynomial R₁.toObj.Var k →ₐ[k] MvPolynomial R₂.toObj.Var k
  /-- Ideal compatibility. -/ comap_le : R₁.toObj.ideal ≤ R₂.toObj.ideal.comap hom
  /-- Squarefree-monomial condition plus total-monomial preservation. -/
  map_squarefree_cond :
    (∀ C : Finset R₁.toObj.Var, ∃ D : Finset R₂.toObj.Var,
      hom (MvPolynomial.squarefreeMonomial k C) = MvPolynomial.squarefreeMonomial k D) ∧
    hom (MvPolynomial.squarefreeMonomial k Finset.univ) =
      MvPolynomial.squarefreeMonomial k Finset.univ
/-- Induced `k`-algebra homomorphism on Stanley–Reisner quotient rings. -/
def SqfRing1Hom.quotientMap {R₁ R₂ : SqfRing1.{u, v} k} (φ : SqfRing1Hom R₁ R₂) :
    R₁.toObj.ring →ₐ[k] R₂.toObj.ring := SqfRingObj.quotientMap φ.hom φ.comap_le
/-- Identity morphism in `SqfRing1 k`. -/
def SqfRing1Hom.id (R : SqfRing1.{u, v} k) : SqfRing1Hom R R where
  hom := AlgHom.id k (MvPolynomial R.toObj.Var k); comap_le := fun _ hx ↦ hx
  map_squarefree_cond := ⟨fun C ↦ ⟨C, rfl⟩, rfl⟩
/-- Composition of morphisms in `SqfRing1 k`. -/
def SqfRing1Hom.comp {R₁ R₂ R₃ : SqfRing1.{u, v} k}
    (ψ : SqfRing1Hom R₂ R₃) (φ : SqfRing1Hom R₁ R₂) : SqfRing1Hom R₁ R₃ where
  hom := ψ.hom.comp φ.hom; comap_le := fun _ hx ↦ ψ.comap_le (φ.comap_le hx)
  map_squarefree_cond := ⟨fun C ↦ by
    obtain ⟨D, hD⟩ := φ.map_squarefree_cond.1 C; obtain ⟨E, hE⟩ := ψ.map_squarefree_cond.1 D
    exact ⟨E, by simp [hD, hE]⟩, by simp [φ.map_squarefree_cond.2, ψ.map_squarefree_cond.2]⟩
/-- Category structure on `SqfRing1 k`. -/
instance : Category.{max u v} (SqfRing1.{u, v} k) where
  Hom := SqfRing1Hom; id := SqfRing1Hom.id; comp φ ψ := SqfRing1Hom.comp ψ φ
  id_comp _ := (by ext; rfl); comp_id _ := (by ext; rfl); assoc _ _ _ := (by ext; rfl)
/-- Underlying polynomial algebra map of the identity morphism in `SqfRing1 k`. -/
@[simp, grind =] theorem SqfRing1.id_hom (R : SqfRing1.{u, v} k) :
    (𝟙 R : R ⟶ R).hom = AlgHom.id k (MvPolynomial R.toObj.Var k) := rfl
/-- Underlying polynomial algebra map of a composite morphism in `SqfRing1 k`. -/
@[simp, grind =] theorem SqfRing1.comp_hom {R₁ R₂ R₃ : SqfRing1.{u, v} k}
    (φ : R₁ ⟶ R₂) (ψ : R₂ ⟶ R₃) : (φ ≫ ψ).hom = ψ.hom.comp φ.hom := rfl
/-- `SqfRing1Hom.quotientMap` preserves identity morphisms. -/
@[simp] theorem SqfRing1Hom.quotientMap_id (R : SqfRing1.{u, v} k) :
    (𝟙 R : R ⟶ R).quotientMap = AlgHom.id k R.toObj.ring :=
  by ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
/-- `SqfRing1Hom.quotientMap` preserves composition. -/
@[simp] theorem SqfRing1Hom.quotientMap_comp {R₁ R₂ R₃ : SqfRing1.{u, v} k}
    (φ : R₁ ⟶ R₂) (ψ : R₂ ⟶ R₃) : (φ ≫ ψ).quotientMap = ψ.quotientMap.comp φ.quotientMap :=
  by ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- Morphism in `SqfRing2 k`: `hom` preserving ideals and sending each `X b` to `X a`. -/
@[ext] structure SqfRing2Hom (R₁ R₂ : SqfRing2.{u, v} k) : Type (max u v) where
  /-- Underlying algebra map. -/ hom : MvPolynomial R₁.toObj.Var k →ₐ[k] MvPolynomial R₂.toObj.Var k
  /-- Ideal compatibility. -/ comap_le : R₁.toObj.ideal ≤ R₂.toObj.ideal.comap hom
  /-- Variable-to-variable condition. -/
  map_var : ∀ b : R₁.toObj.Var, ∃ a : R₂.toObj.Var, hom (MvPolynomial.X b) = MvPolynomial.X a
/-- Induced `k`-algebra homomorphism on Stanley–Reisner quotient rings. -/
def SqfRing2Hom.quotientMap {R₁ R₂ : SqfRing2.{u, v} k} (φ : SqfRing2Hom R₁ R₂) :
    R₁.toObj.ring →ₐ[k] R₂.toObj.ring := SqfRingObj.quotientMap φ.hom φ.comap_le
/-- Identity morphism in `SqfRing2 k`. -/
def SqfRing2Hom.id (R : SqfRing2.{u, v} k) : SqfRing2Hom R R where
  hom := AlgHom.id k (MvPolynomial R.toObj.Var k); comap_le := fun _ hx ↦ hx; map_var b := ⟨b, rfl⟩
/-- Composition of morphisms in `SqfRing2 k`. -/
def SqfRing2Hom.comp {R₁ R₂ R₃ : SqfRing2.{u, v} k}
    (ψ : SqfRing2Hom R₂ R₃) (φ : SqfRing2Hom R₁ R₂) : SqfRing2Hom R₁ R₃ where
  hom := ψ.hom.comp φ.hom; comap_le := fun _ hx ↦ ψ.comap_le (φ.comap_le hx)
  map_var c := by
    obtain ⟨b, hb⟩ := φ.map_var c; obtain ⟨a, ha⟩ := ψ.map_var b; exact ⟨a, by simp [hb, ha]⟩
/-- Category structure on `SqfRing2 k`. -/
instance : Category.{max u v} (SqfRing2.{u, v} k) where
  Hom := SqfRing2Hom; id := SqfRing2Hom.id; comp φ ψ := SqfRing2Hom.comp ψ φ
  id_comp _ := (by ext; rfl); comp_id _ := (by ext; rfl); assoc _ _ _ := (by ext; rfl)
/-- Underlying polynomial algebra map of the identity morphism in `SqfRing2 k`. -/
@[simp, grind =] theorem SqfRing2.id_hom (R : SqfRing2.{u, v} k) :
    (𝟙 R : R ⟶ R).hom = AlgHom.id k (MvPolynomial R.toObj.Var k) := rfl
/-- Underlying polynomial algebra map of a composite morphism in `SqfRing2 k`. -/
@[simp, grind =] theorem SqfRing2.comp_hom {R₁ R₂ R₃ : SqfRing2.{u, v} k}
    (φ : R₁ ⟶ R₂) (ψ : R₂ ⟶ R₃) : (φ ≫ ψ).hom = ψ.hom.comp φ.hom := rfl
/-- `SqfRing2Hom.quotientMap` preserves identity morphisms. -/
@[simp] theorem SqfRing2Hom.quotientMap_id (R : SqfRing2.{u, v} k) :
    (𝟙 R : R ⟶ R).quotientMap = AlgHom.id k R.toObj.ring :=
  by ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
/-- `SqfRing2Hom.quotientMap` preserves composition. -/
@[simp] theorem SqfRing2Hom.quotientMap_comp {R₁ R₂ R₃ : SqfRing2.{u, v} k}
    (φ : R₁ ⟶ R₂) (ψ : R₂ ⟶ R₃) : (φ ≫ ψ).quotientMap = ψ.quotientMap.comp φ.quotientMap :=
  by ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

end
end RingMorphisms

section MultigradingPreservation
variable {k : Type v} [CommRing k]

private lemma algHom_map_monomial_of_map_X_eq_monomial {A B : Type*}
    (φ : MvPolynomial A k →ₐ[k] MvPolynomial B k) (e : A → (B →₀ ℕ))
    (he : ∀ a, φ (MvPolynomial.X a) = MvPolynomial.monomial (e a) 1) (d : A →₀ ℕ) (c : k) :
    φ (MvPolynomial.monomial d c) = MvPolynomial.monomial (d.sum fun a n ↦ n • e a) c := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  have hprod : ∏ a ∈ d.support, φ (MvPolynomial.X a ^ d a) =
      MvPolynomial.monomial (d.sum fun a n ↦ n • e a) 1 := by
    simp only [map_pow, he, MvPolynomial.monomial_pow, one_pow, Finsupp.sum]; clear he
    induction d.support using Finset.induction with
    | empty => simp
    | insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, ih,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod, MvPolynomial.C_mul_monomial, mul_one]

private lemma preserves_multiHomogeneous_of_map_monomial {A B : Type*}
    (φ : MvPolynomial A k →ₐ[k] MvPolynomial B k)
    (hmono : ∀ (d : A →₀ ℕ) (c : k), ∃ d' : B →₀ ℕ, φ (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d' c)
    {p : MvPolynomial A k} {d : A →₀ ℕ}
    (hp : MvPolynomial.IsWeightedHomogeneous (multidegreeWeight A) p d) :
    ∃ d' : B →₀ ℕ, MvPolynomial.IsWeightedHomogeneous (multidegreeWeight B) (φ p) d' := by
  have hp_eq : p = MvPolynomial.monomial d (p.coeff d) := by
    ext c
    classical
    rw [MvPolynomial.coeff_monomial]; split_ifs with h
    · subst h; rfl
    · by_contra hc; exact h ((isWeightedHomogeneous_multidegreeWeight_iff p d).mp hp c hc).symm
  obtain ⟨d', hd'⟩ := hmono d (p.coeff d)
  exact ⟨d', by rw [hp_eq, hd']; exact isWeightedHomogeneous_monomial_multidegree d' (p.coeff d)⟩

/-- Every morphism in `SqfRing2 k` sends each monomial to a monomial of the same coefficient. -/
theorem sqfRing2Hom_map_monomial {R₁ R₂ : SqfRing2.{u, v} k} (φ : R₁ ⟶ R₂)
    (d : R₁.toObj.Var →₀ ℕ) (c : k) :
    ∃ d' : R₂.toObj.Var →₀ ℕ, φ.hom (MvPolynomial.monomial d c) = MvPolynomial.monomial d' c := by
  choose g hg using φ.map_var
  exact ⟨d.sum fun a n ↦ n • Finsupp.single (g a) 1,
    algHom_map_monomial_of_map_X_eq_monomial φ.hom (fun a ↦ Finsupp.single (g a) 1)
      (fun a ↦ by rw [hg a, MvPolynomial.X]) d c⟩
/-- Every morphism in `SqfRing2 k` preserves `(Var →₀ ℕ)`-multihomogeneous polynomials. -/
theorem sqfRing2Hom_preserves_multiHomogeneous {R₁ R₂ : SqfRing2.{u, v} k} (φ : R₁ ⟶ R₂)
    {p : MvPolynomial R₁.toObj.Var k} {d : R₁.toObj.Var →₀ ℕ}
    (hp : MvPolynomial.IsWeightedHomogeneous (multidegreeWeight R₁.toObj.Var) p d) :
    ∃ d' : R₂.toObj.Var →₀ ℕ,
      MvPolynomial.IsWeightedHomogeneous (multidegreeWeight R₂.toObj.Var) (φ.hom p) d' :=
  preserves_multiHomogeneous_of_map_monomial φ.hom (sqfRing2Hom_map_monomial φ) hp

/-- Every morphism in `SqfRing1 k` sends each monomial to a monomial of the same coefficient. -/
theorem sqfRing1Hom_map_monomial {R₁ R₂ : SqfRing1.{u, v} k} (φ : R₁ ⟶ R₂)
    (d : R₁.toObj.Var →₀ ℕ) (c : k) :
    ∃ d' : R₂.toObj.Var →₀ ℕ, φ.hom (MvPolynomial.monomial d c) = MvPolynomial.monomial d' c := by
  choose D hD using fun b : R₁.toObj.Var ↦ φ.map_squarefree_cond.1 {b}
  refine ⟨d.sum fun b n ↦ n • (∑ a ∈ D b, Finsupp.single a 1),
    algHom_map_monomial_of_map_X_eq_monomial φ.hom (fun b ↦ ∑ a ∈ D b, Finsupp.single a 1)
      (fun b ↦ ?_) d c⟩
  rw [← MvPolynomial.squarefreeMonomial_singleton k b, hD b,
    MvPolynomial.squarefreeMonomial_eq_monomial]
/-- Every morphism in `SqfRing1 k` preserves `(Var →₀ ℕ)`-multihomogeneous polynomials. -/
theorem sqfRing1Hom_preserves_multiHomogeneous {R₁ R₂ : SqfRing1.{u, v} k} (φ : R₁ ⟶ R₂)
    {p : MvPolynomial R₁.toObj.Var k} {d : R₁.toObj.Var →₀ ℕ}
    (hp : MvPolynomial.IsWeightedHomogeneous (multidegreeWeight R₁.toObj.Var) p d) :
    ∃ d' : R₂.toObj.Var →₀ ℕ,
      MvPolynomial.IsWeightedHomogeneous (multidegreeWeight R₂.toObj.Var) (φ.hom p) d' :=
  preserves_multiHomogeneous_of_map_monomial φ.hom (sqfRing1Hom_map_monomial φ) hp

end MultigradingPreservation

/-- Over any nontrivial commutative ring `k`, morphisms in `SqfRing0 k` need not preserve
`(Var →₀ ℕ)`-multihomogeneity: collapsing `Fin 2 → Fin 1` sends `X 0` to `X 0 + X 1`. -/
theorem sqfRing0Hom_not_preserves_multiHomogeneous (k : Type v) [CommRing k] [Nontrivial k] :
    let R₁ : SqfRing0.{0, v} k := ⟨⟨Fin 1, ⊥, MvPolynomial.isSquarefreeMonomialIdeal_bot⟩⟩
    let R₂ : SqfRing0.{0, v} k := ⟨⟨Fin 2, ⊥, MvPolynomial.isSquarefreeMonomialIdeal_bot⟩⟩
    ∃ φ : R₁ ⟶ R₂,
      MvPolynomial.IsWeightedHomogeneous (multidegreeWeight (Fin 1))
        (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) (Finsupp.single 0 1) ∧
      ∀ d' : Fin 2 →₀ ℕ,
        ¬ MvPolynomial.IsWeightedHomogeneous (multidegreeWeight (Fin 2))
          (φ.hom (MvPolynomial.X 0)) d' := by
  intro R₁ R₂; let t : MvPolynomial (Fin 2) k := MvPolynomial.X 0 + MvPolynomial.X 1
  let φ : R₁ ⟶ R₂ :=
    { hom := MvPolynomial.aeval (fun _ : Fin 1 ↦ t)
      comap_le := fun _ hp ↦ (Ideal.mem_bot.mp hp) ▸ by simp
      map_var_cond :=
        ⟨⟨fun _ ↦ Finset.univ, fun b₁ b₂ hne ↦ absurd (Subsingleton.elim b₁ b₂) hne,
          fun _ ↦ by
            change MvPolynomial.aeval _ (MvPolynomial.X _) = ∑ a : Fin 2, MvPolynomial.X a
            rw [MvPolynomial.aeval_X, Fin.sum_univ_two]⟩,
          by
            change ∑ _ : Fin 1, (MvPolynomial.aeval fun _ : Fin 1 ↦ t) (MvPolynomial.X _) =
              ∑ a : Fin 2, MvPolynomial.X a
            rw [Fin.sum_univ_one, Fin.sum_univ_two, MvPolynomial.aeval_X]⟩ }
  refine ⟨φ, isWeightedHomogeneous_monomial_multidegree _ _, fun d' hd' ↦ ?_⟩
  rw [isWeightedHomogeneous_multidegreeWeight_iff] at hd'
  have hne01 : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at h0
  have hsum : φ.hom (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 :=
    MvPolynomial.aeval_X _ 0
  have hc0 : (φ.hom (MvPolynomial.X 0)).coeff (Finsupp.single 0 1) ≠ 0 := by
    rw [hsum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, ite_eq_left rfl, ite_eq_right hne01.symm, add_zero]; exact one_ne_zero
  have hc1 : (φ.hom (MvPolynomial.X 0)).coeff (Finsupp.single 1 1) ≠ 0 := by
    rw [hsum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, ite_eq_right hne01, ite_eq_left rfl, zero_add]; exact one_ne_zero
  exact hne01 ((hd' _ hc0).trans (hd' _ hc1).symm)

end SquarefreeRingCategories
/-! ### Section 4.4: Contravariant functors and Stanley–Reisner equivalences -/
section Equivalences
universe u v
/-- Fiber `{a : A | f a = b}` as a `Finset A`. -/
noncomputable def fiberFinset {A B : Type*} [Fintype A] (f : A → B) (b : B) : Finset A := by
  classical exact Finset.univ.filter (fun a ↦ f a = b)
/-- Preimage `{a : A | f a ∈ C}` as a `Finset A`. -/
noncomputable def preimageFinset {A B : Type*} [Fintype A] (f : A → B) (C : Finset B) :
    Finset A := by
  classical exact Finset.univ.filter (fun a ↦ f a ∈ C)
@[simp] private lemma mem_fiberFinset {A B : Type*} [Fintype A] {f : A → B} {b : B} {a : A} :
    a ∈ fiberFinset f b ↔ f a = b := by classical simp [fiberFinset]
@[simp] private lemma mem_preimageFinset {A B : Type*} [Fintype A] {f : A → B}
    {C : Finset B} {a : A} : a ∈ preimageFinset f C ↔ f a ∈ C := by classical simp [preimageFinset]
private lemma preimageFinset_singleton {A B : Type*} [Fintype A] (f : A → B) (b : B) :
    preimageFinset f {b} = fiberFinset f b := by ext a; simp
private lemma coe_preimageFinset {A B : Type*} [Fintype A] (f : A → B) (C : Finset B) :
    (preimageFinset f C : Set A) = f ⁻¹' (C : Set B) := by ext a; simp
private lemma preimageFinset_univ {A B : Type*} [Fintype A] [Fintype B] (f : A → B) :
    preimageFinset f Finset.univ = Finset.univ := by ext a; simp
private lemma fiberFinset_pairwiseDisjoint {A B : Type*} [Fintype A] (f : A → B) :
    Pairwise (Function.onFun Disjoint (fiberFinset f)) := by
  intro b₁ b₂ hne; change Disjoint (fiberFinset f b₁) (fiberFinset f b₂)
  rw [Finset.disjoint_left]; intro a ha₁ ha₂
  exact hne ((mem_fiberFinset.mp ha₁).symm.trans (mem_fiberFinset.mp ha₂))
private lemma biUnion_fiberFinset {A B : Type*} [Fintype A] [DecidableEq A]
    (f : A → B) (C : Finset B) : C.biUnion (fiberFinset f) = preimageFinset f C := by ext a; simp
private lemma biUnion_fiberFinset_comp {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (g : B → C) (f : A → B) (c : C) :
    (fiberFinset g c).biUnion (fiberFinset f) = fiberFinset (g ∘ f) c := by ext a; simp
private lemma fiberFinset_id {A : Type*} [Fintype A] (b : A) :
    fiberFinset (_root_.id : A → A) b = {b} := by ext a; simp
private lemma prod_X_comp_eq_monomial {A B k : Type*} [CommRing k] (g : A → B) (C : Finset A) :
    ∏ b ∈ C, (MvPolynomial.X (g b) : MvPolynomial B k) =
      MvPolynomial.monomial (∑ b ∈ C, Finsupp.single (g b) 1) 1 := by
  classical
  simp only [MvPolynomial.X]
  induction C using Finset.induction with
  | empty => simp
  | insert b s hbs ih => rw [Finset.prod_insert hbs, Finset.sum_insert hbs, ih,
      MvPolynomial.monomial_mul_monomial, one_mul]
private lemma support_sum_single_eq {A B : Type*} (S : Finset A) (s : A → B) :
    ((∑ a ∈ S, Finsupp.single (s a) (1 : ℕ)).support : Set B) = s '' (S : Set A) := by
  ext b; rw [Finset.mem_coe, Finsupp.mem_support_iff, Finset.sum_apply']; constructor
  · intro hb; obtain ⟨a, haS, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact ⟨a, haS, (Finset.mem_singleton.mp
      (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hab))).symm⟩
  · rintro ⟨a, haS, rfl⟩ hzero; exact absurd (Finset.sum_eq_zero_iff.mp hzero a haS) (by simp)

section ForwardFunctors
variable (k : Type v) [CommRing k]

private lemma mem_support_prod_sum_fiber {A B : Type*} [Fintype A] (f : A → B) (C : Finset B)
    (m : A →₀ ℕ)
    (hm : m ∈ (∏ b ∈ C, ∑ a ∈ fiberFinset f b, (MvPolynomial.X a : MvPolynomial A k)).support) :
    ∀ b ∈ C, ∃ a ∈ m.support, f a = b := by
  classical
  induction C using Finset.induction generalizing m with
  | empty => intro _ hb; simp at hb
  | insert b₀ C' hb₀ ih =>
    rw [Finset.prod_insert hb₀] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    have hm₁' := MvPolynomial.support_sum hm₁; rw [Finset.mem_biUnion] at hm₁'
    rcases hm₁' with ⟨a₀, ha₀, ha₀m⟩
    have ha₀_supp : m₁ = Finsupp.single a₀ 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha₀m)
    intro b hb; rcases Finset.mem_insert.mp hb with rfl | hbC'
    · refine ⟨a₀, ?_, mem_fiberFinset.mp ha₀⟩
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, ha₀_supp, Finsupp.single_eq_same]; omega
    · obtain ⟨a, ha₂, hfa⟩ := ih m₂ hm₂ b hbC'; refine ⟨a, ?_, hfa⟩
      have ha₂' := Finsupp.mem_support_iff.mp ha₂; rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      omega

private lemma srIdeal_le_comap_of_sqf {A B : Type*} (X : LowerSet (Set A)) (Y : LowerSet (Set B))
    (φ : MvPolynomial A k →ₐ[k] MvPolynomial B k)
    (h : ∀ C : Finset A, (C : Set A) ∉ X →
      φ (MvPolynomial.squarefreeMonomial k C) ∈ MvPolynomial.stanleyReisnerIdeal k Y) :
    MvPolynomial.stanleyReisnerIdeal k X ≤ Ideal.comap φ (MvPolynomial.stanleyReisnerIdeal k Y) :=
  by rw [MvPolynomial.stanleyReisnerIdeal_def, Ideal.span_le]; rintro _ ⟨C, hC, rfl⟩; exact h C hC

/-- Contravariant Stanley–Reisner functor `(FinSC0)ᵒᵖ ⥤ SqfRing0 k`. -/
noncomputable def stanleyReisnerFunctor0 : (FinSC0.{u})ᵒᵖ ⥤ SqfRing0.{u, v} k where
  obj X := ⟨⟨X.unop.carrier, MvPolynomial.stanleyReisnerIdeal k X.unop.complex,
    MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k X.unop.complex⟩⟩
  map {X Y} F :=
    let f := F.unop.toFun
    let φ : MvPolynomial X.unop.carrier k →ₐ[k] MvPolynomial Y.unop.carrier k :=
      MvPolynomial.aeval fun b ↦ ∑ a ∈ fiberFinset f b, MvPolynomial.X a
    { hom := φ
      comap_le := by
        exact srIdeal_le_comap_of_sqf k X.unop.complex Y.unop.complex φ fun C hC ↦ by
          rw [MvPolynomial.mem_stanleyReisnerIdeal_iff]; intro m hm hmem
          have hm' : m ∈ (∏ b ∈ C, ∑ a ∈ fiberFinset f b,
              (MvPolynomial.X a : MvPolynomial Y.unop.carrier k)).support := by
            simpa [φ, MvPolynomial.squarefreeMonomial_def] using hm
          exact hC (X.unop.complex.lower
            (fun b hb ↦ mem_support_prod_sum_fiber k f C m hm' b hb) (F.unop.map_image hmem))
      map_var_cond := by
        refine ⟨⟨fiberFinset f, fiberFinset_pairwiseDisjoint f,
          fun b ↦ MvPolynomial.aeval_X _ b⟩, ?_⟩
        simp only [φ, MvPolynomial.aeval_X]; classical
        exact Finset.sum_fiberwise_of_maps_to (fun a _ ↦ Finset.mem_univ (f a)) _ }
  map_id _ := by
    apply SqfRing0Hom.ext; apply MvPolynomial.algHom_ext; intro b; simp [fiberFinset_id]
  map_comp {X Y Z} F G := by
    apply SqfRing0Hom.ext; apply MvPolynomial.algHom_ext; intro c; classical
    simp only [SqfRing0.comp_hom, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
      unop_comp, FinSC0.comp_toFun, map_sum]
    rw [← Finset.sum_biUnion (fun _ _ _ _ hbne ↦ fiberFinset_pairwiseDisjoint G.unop.toFun hbne),
      biUnion_fiberFinset_comp]

/-- Contravariant Stanley–Reisner functor `(FinSC1)ᵒᵖ ⥤ SqfRing1 k`. -/
noncomputable def stanleyReisnerFunctor1 : (FinSC1.{u})ᵒᵖ ⥤ SqfRing1.{u, v} k where
  obj X := ⟨⟨X.unop.carrier, MvPolynomial.stanleyReisnerIdeal k X.unop.complex,
    MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k X.unop.complex⟩⟩
  map {X Y} F :=
    let f := F.unop.toFun
    let φ : MvPolynomial X.unop.carrier k →ₐ[k] MvPolynomial Y.unop.carrier k :=
      MvPolynomial.aeval fun b ↦ MvPolynomial.squarefreeMonomial k (fiberFinset f b)
    have hmap_sq : ∀ C : Finset X.unop.carrier,
        φ (MvPolynomial.squarefreeMonomial k C) =
          MvPolynomial.squarefreeMonomial k (preimageFinset f C) := fun C ↦ by
      classical
      rw [MvPolynomial.squarefreeMonomial_def, map_prod]
      simp only [φ, MvPolynomial.aeval_X, MvPolynomial.squarefreeMonomial_def]
      rw [← Finset.prod_biUnion (fun _ _ _ _ hbne ↦ fiberFinset_pairwiseDisjoint f hbne),
        biUnion_fiberFinset]
    { hom := φ
      comap_le := by
        exact srIdeal_le_comap_of_sqf k X.unop.complex Y.unop.complex φ fun C hC ↦ by
          rw [hmap_sq C]; refine MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k ?_
          rw [coe_preimageFinset]; exact fun hmem ↦ hC (F.unop.mem_of_preimage hmem)
      map_squarefree_cond := ⟨fun C ↦ ⟨preimageFinset f C, hmap_sq C⟩,
        by rw [hmap_sq Finset.univ, preimageFinset_univ]⟩ }
  map_id _ := by
    apply SqfRing1Hom.ext; apply MvPolynomial.algHom_ext; intro b; simp [fiberFinset_id]
  map_comp {X Y Z} F G := by
    apply SqfRing1Hom.ext; apply MvPolynomial.algHom_ext; intro c; classical
    simp only [SqfRing1.comp_hom, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
      unop_comp, FinSC1.comp_toFun, MvPolynomial.squarefreeMonomial_def, map_prod]
    rw [← Finset.prod_biUnion (fun _ _ _ _ hbne ↦ fiberFinset_pairwiseDisjoint G.unop.toFun hbne),
      biUnion_fiberFinset_comp]

/-- Contravariant Stanley–Reisner functor `(FinSC2)ᵒᵖ ⥤ SqfRing2 k`. -/
noncomputable def stanleyReisnerFunctor2 : (FinSC2.{u})ᵒᵖ ⥤ SqfRing2.{u, v} k where
  obj X := ⟨⟨X.unop.carrier, MvPolynomial.stanleyReisnerIdeal k X.unop.complex,
    MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k X.unop.complex⟩⟩
  map {X Y} G :=
    let g := G.unop.toFun
    { hom := MvPolynomial.rename g
      comap_le := by
        exact srIdeal_le_comap_of_sqf k X.unop.complex Y.unop.complex
          (MvPolynomial.rename g) fun C hC ↦ by
            classical
            rw [MvPolynomial.mem_stanleyReisnerIdeal_iff]; intro m hm
            have hm_eq : MvPolynomial.rename g (MvPolynomial.squarefreeMonomial k C) =
                MvPolynomial.monomial (∑ b ∈ C, Finsupp.single (g b) 1) (1 : k) := by
              rw [MvPolynomial.squarefreeMonomial_def, map_prod]; simp only [MvPolynomial.rename_X]
              exact prod_X_comp_eq_monomial g C
            have hdm := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset (hm_eq ▸ hm))
            have hsupp : (C : Set X.unop.carrier) ⊆ g ⁻¹' (m.support : Set Y.unop.carrier) := by
              rw [hdm, support_sum_single_eq]; exact Set.subset_preimage_image g _
            exact fun hmem ↦ hC (X.unop.complex.lower hsupp (G.unop.map_complex' hmem))
      map_var b := ⟨g b, MvPolynomial.rename_X g b⟩ }
  map_id _ := by apply SqfRing2Hom.ext; apply MvPolynomial.algHom_ext; intro b; simp
  map_comp _ _ := by apply SqfRing2Hom.ext; apply MvPolynomial.algHom_ext; intro c; simp

end ForwardFunctors

section InverseFunctorsAndEquivalences
variable (k : Type v) [CommRing k] [Nontrivial k]

private lemma squarefreeMonomial_inj {A : Type*} {S T : Finset A}
    (h : MvPolynomial.squarefreeMonomial k S = MvPolynomial.squarefreeMonomial k T) : S = T := by
  have hs := congrArg MvPolynomial.support h
  rw [MvPolynomial.support_squarefreeMonomial, MvPolynomial.support_squarefreeMonomial] at hs
  have he := congrArg Finsupp.support (Finset.singleton_injective hs)
  rwa [MvPolynomial.support_finset_sum_single_one, MvPolynomial.support_finset_sum_single_one] at he

omit [Nontrivial k] in
private lemma coeff_prod_sum_section {A B : Type*} (S : Finset B)
    (A_ : B → Finset A) (hdisj : Pairwise (Function.onFun Disjoint A_))
    (s : B → A) (hs : ∀ b ∈ S, s b ∈ A_ b) :
    (∏ b ∈ S, ∑ a ∈ A_ b, (MvPolynomial.X a : MvPolynomial A k)).coeff
      (∑ b ∈ S, Finsupp.single (s b) 1) = 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert b₀ S' hb₀ ih =>
    have hs' : ∀ b ∈ S', s b ∈ A_ b := fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
    have hb₀s : s b₀ ∈ A_ b₀ := hs b₀ (Finset.mem_insert_self b₀ S')
    rw [Finset.prod_insert hb₀, Finset.sum_insert hb₀, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hnot : ∀ a ∈ A_ b₀, a ≠ s b₀ →
        ((MvPolynomial.X a : MvPolynomial A k) * ∏ b ∈ S', ∑ a' ∈ A_ b, MvPolynomial.X a').coeff
          (Finsupp.single (s b₀) 1 + ∑ b ∈ S', Finsupp.single (s b) 1) = 0 := by
      intro a ha hne; rw [MvPolynomial.coeff_X_mul', ite_eq_right]; intro hsupp
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right hne.symm, zero_add, Finset.sum_apply'] at hsupp
      obtain ⟨b, hbS', hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsupp
      have ha_eq : a = s b := Finset.mem_singleton.mp
        (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hab))
      have hbb₀ : b₀ ≠ b := fun heq ↦ by subst heq; exact hb₀ hbS'
      exact Finset.disjoint_left.mp (hdisj hbb₀) ha (ha_eq ▸ hs' b hbS')
    refine (Finset.sum_eq_single (s b₀) (fun a ha hne ↦ hnot a ha hne)
      (fun h ↦ absurd hb₀s h)).trans ?_
    rw [MvPolynomial.coeff_X_mul]; exact ih hs'

/-- Every morphism `φ : R₁ ⟶ R₂` in `SqfRing0 k` induces a vertex map `f : R₂.Var → R₁.Var`
partitioning `R₂.Var` into fibers matching `φ(X b)`. -/
theorem sqfRing0Hom_fiber_partition {R₁ R₂ : SqfRing0.{u, v} k} (φ : R₁ ⟶ R₂) :
    ∃ f : R₂.toObj.Var → R₁.toObj.Var,
      ∀ b : R₁.toObj.Var, φ.hom (MvPolynomial.X b) = ∑ a ∈ fiberFinset f b, MvPolynomial.X a := by
  classical
  rcases φ.map_var_cond with ⟨⟨A_, hdisj, hX⟩, hsum⟩
  have hex : ∀ a : R₂.toObj.Var, ∃ b : R₁.toObj.Var, a ∈ A_ b := fun a ↦ by
    by_contra hnot; push Not at hnot
    have hcoeff := congrArg (fun p : MvPolynomial R₂.toObj.Var k ↦ p.coeff (Finsupp.single a 1))
      hsum
    have hlhs : (∑ b : R₁.toObj.Var, φ.hom (MvPolynomial.X b)).coeff (Finsupp.single a 1) = 0 := by
      rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [hX b, MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun a' ha' ↦ ?_
      rw [MvPolynomial.coeff_X, ite_eq_right]; intro hsing
      exact hnot b ((Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) hsing) ▸ ha')
    have hrhs : (∑ a' : R₂.toObj.Var, (MvPolynomial.X a' : MvPolynomial R₂.toObj.Var k)).coeff
        (Finsupp.single a 1) = 1 := by
      rw [MvPolynomial.coeff_sum]
      refine (Finset.sum_eq_single a (fun a' _ hne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ a) h)).trans ?_
      · rw [MvPolynomial.coeff_X, ite_eq_right]
        exact fun hsing ↦ hne (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) hsing)
      · rw [MvPolynomial.coeff_X, ite_eq_left rfl]
    rw [hlhs, hrhs] at hcoeff; exact zero_ne_one hcoeff
  choose f hf using hex; refine ⟨f, fun b ↦ ?_⟩; rw [hX b]; congr 1; ext a; rw [mem_fiberFinset]
  refine ⟨fun ha ↦ ?_, fun hfa ↦ hfa ▸ hf a⟩
  by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hf a) ha

/-- Vertex map `R₂.Var → R₁.Var` extracted from a morphism `φ : R₁ ⟶ R₂` in `SqfRing0 k`. -/
noncomputable def sqfRing0Map {R₁ R₂ : SqfRing0.{u, v} k} (φ : R₁ ⟶ R₂) :
    R₂.toObj.Var → R₁.toObj.Var := Classical.choose (sqfRing0Hom_fiber_partition k φ)
private lemma sqfRing0Map_spec {R₁ R₂ : SqfRing0.{u, v} k} (φ : R₁ ⟶ R₂) (b : R₁.toObj.Var) :
    φ.hom (MvPolynomial.X b) = ∑ a ∈ fiberFinset (sqfRing0Map k φ) b, MvPolynomial.X a :=
  Classical.choose_spec (sqfRing0Hom_fiber_partition k φ) b
private lemma sqfRing0Map_unique {R₁ R₂ : SqfRing0.{u, v} k} (φ : R₁ ⟶ R₂)
    {f : R₂.toObj.Var → R₁.toObj.Var}
    (hf : ∀ b : R₁.toObj.Var,
      φ.hom (MvPolynomial.X b) = ∑ a ∈ fiberFinset f b, MvPolynomial.X a) :
    sqfRing0Map k φ = f := by
  classical
  ext a
  have hmem : Finsupp.single a 1 ∈ (φ.hom (MvPolynomial.X (f a))).support := by
    rw [hf (f a), MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single a (fun a' _ hne ↦ ?_) (fun h ↦ absurd (mem_fiberFinset.mpr rfl) h)]
    · rw [MvPolynomial.coeff_X, ite_eq_left rfl]; exact one_ne_zero
    · rw [MvPolynomial.coeff_X, ite_eq_right]
      exact fun hsing ↦ hne (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) hsing)
  rw [sqfRing0Map_spec k φ (f a), MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hmem
  by_contra hne; apply hmem; refine Finset.sum_eq_zero fun a' ha' ↦ ?_
  have hne' : a' ≠ a := fun heq ↦ hne (by subst heq; exact mem_fiberFinset.mp ha')
  rw [MvPolynomial.coeff_X, ite_eq_right]
  exact fun hsing ↦ hne' (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) hsing)

/-- Every morphism `φ : R₁ ⟶ R₂` in `SqfRing1 k` induces a vertex map `f : R₂.Var → R₁.Var`
acting on squarefree monomials by `preimageFinset f`. -/
theorem sqfRing1Hom_fiber_partition {R₁ R₂ : SqfRing1.{u, v} k} (φ : R₁ ⟶ R₂) :
    ∃ f : R₂.toObj.Var → R₁.toObj.Var,
      ∀ C : Finset R₁.toObj.Var,
        φ.hom (MvPolynomial.squarefreeMonomial k C) =
          MvPolynomial.squarefreeMonomial k (preimageFinset f C) := by
  classical
  choose A_ hA using fun b : R₁.toObj.Var ↦ φ.map_squarefree_cond.1 {b}
  have hX : ∀ b : R₁.toObj.Var,
      φ.hom (MvPolynomial.X b) = MvPolynomial.squarefreeMonomial k (A_ b) :=
    fun b ↦ (congrArg φ.hom (MvPolynomial.squarefreeMonomial_singleton k b)).symm.trans (hA b)
  have hdisj : Pairwise (Function.onFun Disjoint A_) := by
    intro b₁ b₂ hne; obtain ⟨D, hD⟩ := φ.map_squarefree_cond.1 {b₁, b₂}
    have hprod : MvPolynomial.squarefreeMonomial k D =
        MvPolynomial.squarefreeMonomial k (A_ b₁) * MvPolynomial.squarefreeMonomial k (A_ b₂) := by
      rw [← hD, MvPolynomial.squarefreeMonomial_def, Finset.prod_pair hne, map_mul, hX b₁, hX b₂]
    rw [MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.squarefreeMonomial_eq_monomial,
      MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.monomial_mul_monomial] at hprod
    have hsupp := congrArg MvPolynomial.support hprod
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, MvPolynomial.support_monomial,
      ite_eq_right (by simp : (1 : k) * 1 ≠ 0)] at hsupp
    have hexp := congrArg (fun m : R₂.toObj.Var →₀ ℕ ↦ m) (Finset.singleton_injective hsupp)
    change Disjoint (A_ b₁) (A_ b₂); rw [Finset.disjoint_left]; intro a ha₁ ha₂
    have hval := congrFun (congrArg DFunLike.coe hexp) a
    simp only [Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq',
      ite_eq_left ha₁, ite_eq_left ha₂] at hval
    split_ifs at hval; omega
  have huniv : Finset.univ.biUnion A_ = Finset.univ := by
    apply squarefreeMonomial_inj k
    conv_rhs => rw [← φ.map_squarefree_cond.2, MvPolynomial.squarefreeMonomial_def, map_prod]
    simp only [hX, MvPolynomial.squarefreeMonomial_def]
    exact Finset.prod_biUnion (fun b₁ _ b₂ _ hbne ↦ hdisj hbne)
  have hex : ∀ a : R₂.toObj.Var, ∃ b : R₁.toObj.Var, a ∈ A_ b := fun a ↦ by
    have ha : a ∈ Finset.univ.biUnion A_ := huniv ▸ Finset.mem_univ a; simpa using ha
  choose f hf using hex
  have hA_eq : ∀ b : R₁.toObj.Var, A_ b = fiberFinset f b := fun b ↦ by
    ext a; rw [mem_fiberFinset]; refine ⟨fun ha ↦ ?_, fun hfa ↦ hfa ▸ hf a⟩
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hf a) ha
  refine ⟨f, fun C ↦ ?_⟩; rw [MvPolynomial.squarefreeMonomial_def, map_prod]
  simp only [hX, hA_eq, MvPolynomial.squarefreeMonomial_def]
  rw [← Finset.prod_biUnion (fun _ _ _ _ hbne ↦ fiberFinset_pairwiseDisjoint f hbne),
    biUnion_fiberFinset]

/-- Vertex map `R₂.Var → R₁.Var` extracted from a morphism `φ : R₁ ⟶ R₂` in `SqfRing1 k`. -/
noncomputable def sqfRing1Map {R₁ R₂ : SqfRing1.{u, v} k} (φ : R₁ ⟶ R₂) :
    R₂.toObj.Var → R₁.toObj.Var := Classical.choose (sqfRing1Hom_fiber_partition k φ)
private lemma sqfRing1Map_spec {R₁ R₂ : SqfRing1.{u, v} k} (φ : R₁ ⟶ R₂)
    (C : Finset R₁.toObj.Var) :
    φ.hom (MvPolynomial.squarefreeMonomial k C) =
      MvPolynomial.squarefreeMonomial k (preimageFinset (sqfRing1Map k φ) C) :=
  Classical.choose_spec (sqfRing1Hom_fiber_partition k φ) C
private lemma sqfRing1Map_unique {R₁ R₂ : SqfRing1.{u, v} k} (φ : R₁ ⟶ R₂)
    {f : R₂.toObj.Var → R₁.toObj.Var}
    (hf : ∀ b : R₁.toObj.Var,
      φ.hom (MvPolynomial.X b) = MvPolynomial.squarefreeMonomial k (fiberFinset f b)) :
    sqfRing1Map k φ = f := by
  ext a; have hsq := sqfRing1Map_spec k φ {f a}
  rw [MvPolynomial.squarefreeMonomial_singleton, hf (f a)] at hsq
  have ha : a ∈ preimageFinset (sqfRing1Map k φ) {f a} := by
    rw [← squarefreeMonomial_inj k hsq, mem_fiberFinset]
  simpa using ha

/-- Vertex map `R₁.Var → R₂.Var` extracted from a morphism `φ : R₁ ⟶ R₂` in `SqfRing2 k`. -/
noncomputable def sqfRing2Map {R₁ R₂ : SqfRing2.{u, v} k} (φ : R₁ ⟶ R₂) :
    R₁.toObj.Var → R₂.toObj.Var := fun b ↦ Classical.choose (φ.map_var b)
omit [Nontrivial k] in
private lemma sqfRing2Map_spec {R₁ R₂ : SqfRing2.{u, v} k} (φ : R₁ ⟶ R₂) (b : R₁.toObj.Var) :
    φ.hom (MvPolynomial.X b) = MvPolynomial.X (sqfRing2Map k φ b) :=
  Classical.choose_spec (φ.map_var b)
private lemma sqfRing2Map_unique {R₁ R₂ : SqfRing2.{u, v} k} (φ : R₁ ⟶ R₂)
    {g : R₁.toObj.Var → R₂.toObj.Var}
    (hg : ∀ b : R₁.toObj.Var, φ.hom (MvPolynomial.X b) = MvPolynomial.X (g b)) :
    sqfRing2Map k φ = g := by
  ext b; exact MvPolynomial.X_injective (R := k) ((sqfRing2Map_spec k φ b).symm.trans (hg b))

omit [Nontrivial k] in
private lemma sqf_nonface_support_mem {R₁ R₂ : SqfRingObj.{u, v} k}
    {φ : MvPolynomial R₁.Var k →ₐ[k] MvPolynomial R₂.Var k} (hcomap : R₁.ideal ≤ R₂.ideal.comap φ)
    {C_fin : Finset R₁.Var} (hnot : (C_fin : Set R₁.Var) ∉ R₁.complex) :
    ∀ m ∈ (φ (MvPolynomial.squarefreeMonomial k C_fin)).support,
      (m.support : Set R₂.Var) ∉ R₂.complex := by
  have hmem := hcomap (R₁.stanleyReisnerIdeal_complex ▸
    MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k hnot)
  rw [Ideal.mem_comap, ← R₂.stanleyReisnerIdeal_complex,
    MvPolynomial.mem_stanleyReisnerIdeal_iff] at hmem
  exact hmem

/-- Inverse functor `SqfRing0 k ⥤ (FinSC0)ᵒᵖ` over a nontrivial commutative ring `k`. -/
noncomputable def sqfRing0Inverse : SqfRing0.{u, v} k ⥤ (FinSC0.{u})ᵒᵖ where
  obj R := Opposite.op ⟨R.toObj.Var, R.toObj.complex⟩
  map {R₁ R₂} φ :=
    let f := sqfRing0Map k φ
    Opposite.op
      { toFun := f
        map_complex' := by
          classical
          change scBangBang f R₂.toObj.complex ≤ R₁.toObj.complex
          rw [sc0Hom_iff (X := ⟨_, _⟩) (Y := ⟨_, _⟩) f]
          intro D hD; let D_fin := D.toFinite.toFinset; let C_fin := D_fin.image f
          have hC_eq : (C_fin : Set R₁.toObj.Var) = f '' D := by simp [C_fin, D_fin]
          rw [← hC_eq]; by_contra hnot
          have hmem_I₂ := sqf_nonface_support_mem k φ.comap_le hnot
          rcases C_fin.eq_empty_or_nonempty with hCemp | ⟨b₀, hb₀⟩
          · have hm0 : (0 : R₂.toObj.Var →₀ ℕ) ∈
                (φ.hom (MvPolynomial.squarefreeMonomial k C_fin)).support := by
              rw [hCemp, MvPolynomial.squarefreeMonomial_empty, map_one, MvPolynomial.support_one]
              exact Finset.mem_singleton_self 0
            exact hmem_I₂ 0 hm0 (by simpa using R₂.toObj.complex.lower (Set.empty_subset D) hD)
          · obtain ⟨a₀, _, _⟩ := Finset.mem_image.mp hb₀
            choose s hsD hsf using fun (b : R₁.toObj.Var) (hb : b ∈ C_fin) ↦ Finset.mem_image.mp hb
            let s' : R₁.toObj.Var → R₂.toObj.Var := fun b ↦ if hb : b ∈ C_fin then s b hb else a₀
            have hs'_mem : ∀ b ∈ C_fin, s' b ∈ fiberFinset f b := fun b hb ↦ by
              dsimp only [s']; rw [mem_fiberFinset]; split_ifs; exact hsf b hb
            let m₀ : R₂.toObj.Var →₀ ℕ := ∑ b ∈ C_fin, Finsupp.single (s' b) 1
            have hcoeff : (φ.hom (MvPolynomial.squarefreeMonomial k C_fin)).coeff m₀ = 1 := by
              rw [MvPolynomial.squarefreeMonomial_def, map_prod,
                Finset.prod_congr rfl fun b _ ↦ sqfRing0Map_spec k φ b]
              exact coeff_prod_sum_section k C_fin _ (fiberFinset_pairwiseDisjoint f) s' hs'_mem
            have hm₀_sub : (m₀.support : Set R₂.toObj.Var) ⊆ D := by
              rw [support_sum_single_eq]; rintro a ⟨b, hb, rfl⟩
              have ha_D : s' b ∈ D_fin := by
                dsimp only [s']; split_ifs with hb'
                · exact hsD b hb'
                · exact absurd (Finset.mem_coe.mp hb) hb'
              simpa [D_fin] using ha_D
            exact hmem_I₂ m₀ (MvPolynomial.mem_support_iff.mpr (hcoeff ▸ one_ne_zero))
              (R₂.toObj.complex.lower hm₀_sub hD) }
  map_id R := by
    apply Quiver.Hom.unop_inj; ext a
    exact congrFun (sqfRing0Map_unique k (𝟙 R) fun b ↦ by simp [fiberFinset_id]) a
  map_comp {R₁ R₂ R₃} φ ψ := by
    apply Quiver.Hom.unop_inj; ext a; classical
    change sqfRing0Map k (φ ≫ ψ) a = (sqfRing0Map k φ ∘ sqfRing0Map k ψ) a
    refine congrFun (sqfRing0Map_unique k (φ ≫ ψ) fun c ↦ ?_) a
    simp only [SqfRing0.comp_hom, AlgHom.coe_comp, Function.comp_apply,
      sqfRing0Map_spec k φ c, map_sum, sqfRing0Map_spec k ψ]
    rw [← Finset.sum_biUnion (fun _ _ _ _ hbne ↦
      fiberFinset_pairwiseDisjoint (sqfRing0Map k ψ) hbne), biUnion_fiberFinset_comp]

/-- Inverse functor `SqfRing1 k ⥤ (FinSC1)ᵒᵖ` over a nontrivial commutative ring `k`. -/
noncomputable def sqfRing1Inverse : SqfRing1.{u, v} k ⥤ (FinSC1.{u})ᵒᵖ where
  obj R := Opposite.op ⟨R.toObj.Var, R.toObj.complex⟩
  map {R₁ R₂} φ :=
    let f := sqfRing1Map k φ
    Opposite.op
      { toFun := f
        map_complex' := by
          classical
          change scStarStar f R₂.toObj.complex ≤ R₁.toObj.complex
          rw [sc1Hom_iff_preimage (X := ⟨_, _⟩) (Y := ⟨_, _⟩) f]
          intro C hC; let C_fin := C.toFinite.toFinset
          have hC_eq : (C_fin : Set R₁.toObj.Var) = C := by simp [C_fin]
          have hD_notMem := (MvPolynomial.coe_mem_stanleyReisnerComplex_iff
            (I := R₂.toObj.ideal)).mp (by rw [coe_preimageFinset, hC_eq]; exact hC)
          have hC_notMem : MvPolynomial.squarefreeMonomial k C_fin ∉ R₁.toObj.ideal := fun hmem ↦
            hD_notMem (by rw [← sqfRing1Map_spec k φ C_fin]; exact φ.comap_le hmem)
          exact hC_eq ▸ (MvPolynomial.coe_mem_stanleyReisnerComplex_iff
            (I := R₁.toObj.ideal)).mpr hC_notMem }
  map_id R := by
    apply Quiver.Hom.unop_inj; ext a
    refine congrFun (sqfRing1Map_unique k (𝟙 R) fun b ↦ ?_) a; simp [fiberFinset_id]
  map_comp {R₁ R₂ R₃} φ ψ := by
    apply Quiver.Hom.unop_inj; ext a
    change sqfRing1Map k (φ ≫ ψ) a = (sqfRing1Map k φ ∘ sqfRing1Map k ψ) a
    refine congrFun (sqfRing1Map_unique k (φ ≫ ψ) fun c ↦ ?_) a
    have h₁ : φ.hom (MvPolynomial.X c) =
        MvPolynomial.squarefreeMonomial k (fiberFinset (sqfRing1Map k φ) c) := by
      simpa [MvPolynomial.squarefreeMonomial_singleton, preimageFinset_singleton] using
        sqfRing1Map_spec k φ {c}
    simp only [SqfRing1.comp_hom, AlgHom.coe_comp, Function.comp_apply, h₁, sqfRing1Map_spec k ψ]
    congr 1; ext a'; simp

/-- Inverse functor `SqfRing2 k ⥤ (FinSC2)ᵒᵖ` over a nontrivial commutative ring `k`. -/
noncomputable def sqfRing2Inverse : SqfRing2.{u, v} k ⥤ (FinSC2.{u})ᵒᵖ where
  obj R := Opposite.op ⟨R.toObj.Var, R.toObj.complex⟩
  map {R₁ R₂} φ :=
    let g := sqfRing2Map k φ
    Opposite.op
      { toFun := g
        map_complex' := by
          classical
          change R₂.toObj.complex ≤ scStarStar g R₁.toObj.complex
          rw [sc2Hom_iff_preimage (X := ⟨_, _⟩) (Y := ⟨_, _⟩) g]
          intro D hD; let C_fin := (g ⁻¹' D).toFinite.toFinset
          have hC_eq : (C_fin : Set R₁.toObj.Var) = g ⁻¹' D := Set.Finite.coe_toFinset _
          rw [← hC_eq]; by_contra hnot
          have hmem_I₂ := sqf_nonface_support_mem k φ.comap_le hnot
          let m₀ : R₂.toObj.Var →₀ ℕ := ∑ b ∈ C_fin, Finsupp.single (g b) 1
          have hφ_eq : φ.hom (MvPolynomial.squarefreeMonomial k C_fin) =
              MvPolynomial.monomial m₀ 1 := by
            rw [MvPolynomial.squarefreeMonomial_def, map_prod]
            simp only [sqfRing2Map_spec k φ]; exact prod_X_comp_eq_monomial g C_fin
          have hm₀_supp : m₀ ∈ (φ.hom (MvPolynomial.squarefreeMonomial k C_fin)).support := by
            rw [hφ_eq, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
            exact Finset.mem_singleton_self m₀
          have hm₀_sub : (m₀.support : Set R₂.toObj.Var) ⊆ D := by
            rw [support_sum_single_eq, hC_eq]; exact Set.image_preimage_subset g D
          exact hmem_I₂ m₀ hm₀_supp (R₂.toObj.complex.lower hm₀_sub hD) }
  map_id R := by
    apply Quiver.Hom.unop_inj; ext b
    exact congrFun (sqfRing2Map_unique k (𝟙 R) fun _ ↦ rfl) b
  map_comp {R₁ R₂ R₃} φ ψ := by
    apply Quiver.Hom.unop_inj; ext c
    refine congrFun (sqfRing2Map_unique k (φ ≫ ψ) fun b ↦ ?_) c
    simp [sqfRing2Map_spec k φ, sqfRing2Map_spec k ψ]

omit [Nontrivial k] in
private lemma algHom_id_map_var_cond (R : SqfRing0.{u, v} k) :
    (∃ A_ : R.toObj.Var → Finset R.toObj.Var,
      Pairwise (Function.onFun Disjoint A_) ∧
        (∀ b, (AlgHom.id k (MvPolynomial R.toObj.Var k)) (MvPolynomial.X b) =
          ∑ a ∈ A_ b, MvPolynomial.X a)) ∧
    ∑ b : R.toObj.Var, (AlgHom.id k (MvPolynomial R.toObj.Var k)) (MvPolynomial.X b) =
      ∑ a : R.toObj.Var, MvPolynomial.X a :=
  ⟨⟨fun b ↦ {b}, fun _ _ hne ↦ Finset.disjoint_singleton.mpr hne,
    fun b ↦ by rw [AlgHom.id_apply, Finset.sum_singleton]⟩, by simp⟩
omit [Nontrivial k] in
private lemma sr_counit (R : SqfRingObj.{u, v} k) :
    MvPolynomial.stanleyReisnerIdeal k R.complex ≤ R.ideal.comap (AlgHom.id k _) ∧
    R.ideal ≤ (MvPolynomial.stanleyReisnerIdeal k R.complex).comap (AlgHom.id k _) :=
  ⟨fun _ hp ↦ R.stanleyReisnerIdeal_complex ▸ hp,
   fun _ hp ↦ R.stanleyReisnerIdeal_complex.symm ▸ hp⟩

private lemma sr_unit_bang {A : Type u} [Finite A] (X : LowerSet (Set A)) :
    scBangBang _root_.id
      (MvPolynomial.stanleyReisnerComplex (MvPolynomial.stanleyReisnerIdeal k X)) ≤ X ∧
    scBangBang _root_.id X ≤
      MvPolynomial.stanleyReisnerComplex (MvPolynomial.stanleyReisnerIdeal k X) := by
  rw [scBangBang_id, sSupHom.id_apply, stanleyReisnerComplex_stanleyReisnerIdeal_eq]
  exact ⟨le_rfl, le_rfl⟩
private lemma sr_unit_star {A : Type u} [Finite A] (X : LowerSet (Set A)) :
    scStarStar _root_.id
      (MvPolynomial.stanleyReisnerComplex (MvPolynomial.stanleyReisnerIdeal k X)) ≤ X ∧
    scStarStar _root_.id X ≤
      MvPolynomial.stanleyReisnerComplex (MvPolynomial.stanleyReisnerIdeal k X) := by
  rw [scStarStar_id, CompleteLatticeHom.id_apply, stanleyReisnerComplex_stanleyReisnerIdeal_eq]
  exact ⟨le_rfl, le_rfl⟩
private lemma sr_unit_star2 {A : Type u} [Finite A] (X : LowerSet (Set A)) :
    MvPolynomial.stanleyReisnerComplex (MvPolynomial.stanleyReisnerIdeal k X) ≤
      scStarStar _root_.id X ∧
    X ≤ scStarStar _root_.id
      (MvPolynomial.stanleyReisnerComplex (MvPolynomial.stanleyReisnerIdeal k X)) := by
  rw [scStarStar_id, CompleteLatticeHom.id_apply, stanleyReisnerComplex_stanleyReisnerIdeal_eq]
  exact ⟨le_rfl, le_rfl⟩

/-- Stanley–Reisner categorical duality `(FinSC0)ᵒᵖ ≌ SqfRing0 k` over any nontrivial commutative
ring `k`. -/
noncomputable def stanleyReisnerEquivalence0 : (FinSC0.{u})ᵒᵖ ≌ SqfRing0.{u, v} k :=
  Equivalence.mk' (stanleyReisnerFunctor0.{u, v} k) (sqfRing0Inverse.{u, v} k)
    (NatIso.ofComponents (fun X ↦
      { hom := Opposite.op ⟨_root_.id, (by exact (sr_unit_bang k X.unop.complex).1)⟩
        inv := Opposite.op ⟨_root_.id, (by exact (sr_unit_bang k X.unop.complex).2)⟩
        hom_inv_id := (by apply Quiver.Hom.unop_inj; ext; rfl)
        inv_hom_id := (by apply Quiver.Hom.unop_inj; ext; rfl) })
      fun {X Y} F ↦ Quiver.Hom.unop_inj (by
        ext a; exact (congrFun (sqfRing0Map_unique k ((stanleyReisnerFunctor0 k).map F)
          fun b ↦ MvPolynomial.aeval_X _ b) a).symm))
    (NatIso.ofComponents (fun R ↦
      { hom := { hom := AlgHom.id k _, comap_le := (by exact (sr_counit k R.toObj).1)
                 map_var_cond := (by exact algHom_id_map_var_cond k R) }
        inv := { hom := AlgHom.id k _, comap_le := (by exact (sr_counit k R.toObj).2)
                 map_var_cond := (by exact algHom_id_map_var_cond k R) }
        hom_inv_id := (by apply SqfRing0Hom.ext; rfl)
        inv_hom_id := (by apply SqfRing0Hom.ext; rfl) })
      fun {R₁ R₂} φ ↦ by
        apply SqfRing0Hom.ext; apply MvPolynomial.algHom_ext; intro b
        dsimp only [Functor.comp_obj, stanleyReisnerFunctor0, sqfRing0Inverse] at b ⊢
        change (MvPolynomial.aeval fun b' ↦ ∑ a ∈ fiberFinset (sqfRing0Map k φ) b',
          MvPolynomial.X a) (MvPolynomial.X b) = φ.hom (MvPolynomial.X b)
        rw [MvPolynomial.aeval_X, ← sqfRing0Map_spec k φ b])
    (fun X ↦ by
      apply SqfRing0Hom.ext; apply MvPolynomial.algHom_ext; intro b
      dsimp only [Functor.comp_obj, stanleyReisnerFunctor0, sqfRing0Inverse] at b ⊢
      change (MvPolynomial.aeval fun b' ↦ ∑ a ∈ fiberFinset _root_.id b',
        MvPolynomial.X a) (MvPolynomial.X b) = MvPolynomial.X b; simp [fiberFinset_id])

/-- Stanley–Reisner categorical duality `(FinSC1)ᵒᵖ ≌ SqfRing1 k` over any nontrivial commutative
ring `k`. -/
noncomputable def stanleyReisnerEquivalence1 : (FinSC1.{u})ᵒᵖ ≌ SqfRing1.{u, v} k :=
  Equivalence.mk' (stanleyReisnerFunctor1.{u, v} k) (sqfRing1Inverse.{u, v} k)
    (NatIso.ofComponents (fun X ↦
      { hom := Opposite.op ⟨_root_.id, (by exact (sr_unit_star k X.unop.complex).1)⟩
        inv := Opposite.op ⟨_root_.id, (by exact (sr_unit_star k X.unop.complex).2)⟩
        hom_inv_id := (by apply Quiver.Hom.unop_inj; ext; rfl)
        inv_hom_id := (by apply Quiver.Hom.unop_inj; ext; rfl) })
      fun {X Y} F ↦ Quiver.Hom.unop_inj (by
        ext a; exact (congrFun (sqfRing1Map_unique k ((stanleyReisnerFunctor1 k).map F)
          fun b ↦ MvPolynomial.aeval_X _ b) a).symm))
    (NatIso.ofComponents (fun R ↦
      { hom := { hom := AlgHom.id k _, comap_le := (by exact (sr_counit k R.toObj).1)
                 map_squarefree_cond := ⟨fun C ↦ ⟨C, rfl⟩, rfl⟩ }
        inv := { hom := AlgHom.id k _, comap_le := (by exact (sr_counit k R.toObj).2)
                 map_squarefree_cond := ⟨fun C ↦ ⟨C, rfl⟩, rfl⟩ }
        hom_inv_id := (by apply SqfRing1Hom.ext; rfl)
        inv_hom_id := (by apply SqfRing1Hom.ext; rfl) })
      fun {R₁ R₂} φ ↦ by
        apply SqfRing1Hom.ext; apply MvPolynomial.algHom_ext; intro b
        dsimp only [Functor.comp_obj, stanleyReisnerFunctor1, sqfRing1Inverse] at b ⊢
        change (MvPolynomial.aeval fun b' ↦ MvPolynomial.squarefreeMonomial k
          (fiberFinset (sqfRing1Map k φ) b')) (MvPolynomial.X b) = φ.hom (MvPolynomial.X b)
        rw [MvPolynomial.aeval_X]
        simpa [MvPolynomial.squarefreeMonomial_singleton, preimageFinset_singleton] using
          (sqfRing1Map_spec k φ {b}).symm)
    (fun X ↦ by
      apply SqfRing1Hom.ext; apply MvPolynomial.algHom_ext; intro b
      dsimp only [Functor.comp_obj, stanleyReisnerFunctor1, sqfRing1Inverse] at b ⊢
      change (MvPolynomial.aeval fun b' ↦ MvPolynomial.squarefreeMonomial k
        (fiberFinset _root_.id b')) (MvPolynomial.X b) = MvPolynomial.X b; simp [fiberFinset_id])

/-- Stanley–Reisner categorical duality `(FinSC2)ᵒᵖ ≌ SqfRing2 k` over any nontrivial commutative
ring `k`. -/
noncomputable def stanleyReisnerEquivalence2 : (FinSC2.{u})ᵒᵖ ≌ SqfRing2.{u, v} k :=
  Equivalence.mk' (stanleyReisnerFunctor2.{u, v} k) (sqfRing2Inverse.{u, v} k)
    (NatIso.ofComponents (fun X ↦
      { hom := Opposite.op ⟨_root_.id, (by exact (sr_unit_star2 k X.unop.complex).1)⟩
        inv := Opposite.op ⟨_root_.id, (by exact (sr_unit_star2 k X.unop.complex).2)⟩
        hom_inv_id := (by apply Quiver.Hom.unop_inj; ext; rfl)
        inv_hom_id := (by apply Quiver.Hom.unop_inj; ext; rfl) })
      fun {X Y} G ↦ Quiver.Hom.unop_inj (by
        ext b; exact (congrFun (sqfRing2Map_unique k ((stanleyReisnerFunctor2 k).map G)
          fun b' ↦ MvPolynomial.rename_X _ b') b).symm))
    (NatIso.ofComponents (fun R ↦
      { hom := { hom := AlgHom.id k _, comap_le := (by exact (sr_counit k R.toObj).1)
                 map_var := fun (b : R.toObj.Var) ↦ ⟨b, rfl⟩ }
        inv := { hom := AlgHom.id k _, comap_le := (by exact (sr_counit k R.toObj).2)
                 map_var := fun (b : R.toObj.Var) ↦ ⟨b, rfl⟩ }
        hom_inv_id := (by apply SqfRing2Hom.ext; rfl)
        inv_hom_id := (by apply SqfRing2Hom.ext; rfl) })
      fun {R₁ R₂} φ ↦ by
        apply SqfRing2Hom.ext; apply MvPolynomial.algHom_ext; intro b
        dsimp only [Functor.comp_obj, stanleyReisnerFunctor2, sqfRing2Inverse] at b ⊢
        change MvPolynomial.rename (sqfRing2Map k φ) (MvPolynomial.X b) = φ.hom (MvPolynomial.X b)
        rw [MvPolynomial.rename_X, ← sqfRing2Map_spec k φ b])
    (fun X ↦ by
      apply SqfRing2Hom.ext; apply MvPolynomial.algHom_ext; intro b
      dsimp only [Functor.comp_obj, stanleyReisnerFunctor2, sqfRing2Inverse] at b ⊢
      change MvPolynomial.rename _root_.id (MvPolynomial.X b) = MvPolynomial.X b; simp)

end InverseFunctorsAndEquivalences
end Equivalences
/-! ### Erratum #2: Raw unguarded morphisms fail fullness -/
section Erratum2
universe u v
section Erratum2Raw
variable {k : Type v} [CommRing k]

/-- Unguarded morphism predicate for $\mathbf{sqfRing}^1_k$ omitting the total-product
condition `hom (squarefreeMonomial k Finset.univ) = squarefreeMonomial k Finset.univ`. -/
@[ext] structure SqfRing1RawHom (R₁ R₂ : SqfRingObj.{u, v} k) : Type (max u v) where
  /-- Underlying algebra map. -/ hom : MvPolynomial R₁.Var k →ₐ[k] MvPolynomial R₂.Var k
  /-- Ideal compatibility. -/ comap_le : R₁.ideal ≤ R₂.ideal.comap hom
  /-- Raw squarefree-monomial preservation without the `Finset.univ` covering clause. -/
  map_squarefree' : ∀ C : Finset R₁.Var, ∃ D : Finset R₂.Var,
    hom (MvPolynomial.squarefreeMonomial k C) = MvPolynomial.squarefreeMonomial k D
/-- Induced `k`-algebra homomorphism on quotient rings for a raw `SqfRing1RawHom`. -/
noncomputable def SqfRing1RawHom.quotientMap {R₁ R₂ : SqfRingObj.{u, v} k}
    (φ : SqfRing1RawHom R₁ R₂) : R₁.ring →ₐ[k] R₂.ring :=
  SqfRingObj.quotientMap φ.hom φ.comap_le

/-- Unguarded morphism predicate for $\mathbf{sqfRing}^0_k$ omitting the covering sum condition
`∑ b, hom (X b) = ∑ a, X a`. -/
@[ext] structure SqfRing0RawHom (R₁ R₂ : SqfRingObj.{u, v} k) : Type (max u v) where
  /-- Underlying algebra map. -/ hom : MvPolynomial R₁.Var k →ₐ[k] MvPolynomial R₂.Var k
  /-- Ideal compatibility. -/ comap_le : R₁.ideal ≤ R₂.ideal.comap hom
  /-- Raw disjoint variable-sum condition without the total-sum covering clause. -/
  map_var_sum' : ∃ A_ : R₁.Var → Finset R₂.Var,
    Pairwise (Function.onFun Disjoint A_) ∧
      (∀ b, hom (MvPolynomial.X b) = ∑ a ∈ A_ b, MvPolynomial.X a)
/-- Induced `k`-algebra homomorphism on quotient rings for a raw `SqfRing0RawHom`. -/
noncomputable def SqfRing0RawHom.quotientMap {R₁ R₂ : SqfRingObj.{u, v} k}
    (φ : SqfRing0RawHom R₁ R₂) : R₁.ring →ₐ[k] R₂.ring :=
  SqfRingObj.quotientMap φ.hom φ.comap_le

omit [CommRing k] in
private lemma erratum2_X_zero_ne_one [CommRing k] [Nontrivial k] :
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ≠ 1 := fun h ↦ by
  have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun heq ↦ by
    have h0 := congrArg (fun m : Fin 1 →₀ ℕ ↦ m 0) heq; simp at h0
  have hc := congrArg (fun p : MvPolynomial (Fin 1) k ↦ p.coeff 0) h
  rw [MvPolynomial.coeff_X, ite_eq_right hne.symm, MvPolynomial.coeff_one, ite_eq_left rfl] at hc
  exact zero_ne_one hc

private lemma erratum2_mk_ne_of_ideal_bot {I : Ideal (MvPolynomial (Fin 1) k)} (hI : I = ⊥)
    {p q : MvPolynomial (Fin 1) k} (hpq : p ≠ q) :
    Ideal.Quotient.mkₐ k I p ≠ Ideal.Quotient.mkₐ k I q := fun h ↦ by
  have hsub : Ideal.Quotient.mk I (p - q) = 0 := by
    rw [map_sub]; change (Ideal.Quotient.mkₐ k I) p - (Ideal.Quotient.mkₐ k I) q = 0
    rw [h, sub_self]
  have hmem : p - q ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hsub
  rw [hI, Ideal.mem_bot, sub_eq_zero] at hmem; exact hpq hmem
end Erratum2Raw

/-- Counterexample witnessing Erratum #2 for $\mathbf{sqfRing}^1_k$: on `A = B = Fin 1` and
`X = Y = ⊤`, the algebra homomorphism `y_0 ↦ 1` satisfies `SqfRing1RawHom`, yet no morphism in
`(FinSC1)ᵒᵖ` induces it (neither at the polynomial level nor on the quotient rings). -/
theorem erratum2_sqfRing1Raw_not_full (k : Type v) [CommRing k] [Nontrivial k] :
    let X₀ : FinSC1.{0} := ⟨Fin 1, ⊤⟩
    let R₀ : SqfRingObj.{0, v} k :=
      ⟨Fin 1, MvPolynomial.stanleyReisnerIdeal k (⊤ : LowerSet (Set (Fin 1))),
        MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k ⊤⟩
    ∃ φ : SqfRing1RawHom R₀ R₀, φ.hom (MvPolynomial.X 0) = 1 ∧
      (∀ F : Opposite.op X₀ ⟶ Opposite.op X₀,
        ((stanleyReisnerFunctor1.{0, v} k).map F).hom ≠ φ.hom) ∧
      (∀ F : Opposite.op X₀ ⟶ Opposite.op X₀,
        ((stanleyReisnerFunctor1.{0, v} k).map F).quotientMap ≠ φ.quotientMap) := by
  intro X₀ R₀; have hI : R₀.ideal = ⊥ := MvPolynomial.stanleyReisnerIdeal_top k
  let φ : SqfRing1RawHom R₀ R₀ :=
    { hom := MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin 1) k))
      comap_le := fun p hp ↦ by rw [hI, Ideal.mem_bot] at hp; simp [hp]
      map_squarefree' := fun C ↦ ⟨∅, by
        rw [MvPolynomial.squarefreeMonomial_empty, MvPolynomial.squarefreeMonomial_def, map_prod]
        simp⟩ }
  have hF0 : ∀ F : Opposite.op X₀ ⟶ Opposite.op X₀,
      ((stanleyReisnerFunctor1.{0, v} k).map F).hom (MvPolynomial.X (0 : R₀.Var)) =
        MvPolynomial.X (0 : Fin 1) := fun F ↦ by
    have huniq : F.unop.toFun = _root_.id := funext fun _ ↦ Subsingleton.elim _ _
    change (MvPolynomial.aeval fun b ↦ MvPolynomial.squarefreeMonomial k
      (fiberFinset F.unop.toFun b)) (MvPolynomial.X (0 : Fin 1)) = MvPolynomial.X 0
    rw [MvPolynomial.aeval_X, huniq, fiberFinset_id, MvPolynomial.squarefreeMonomial_singleton]
  refine ⟨φ, MvPolynomial.aeval_X _ 0, fun F hF ↦ ?_, fun F hF ↦ ?_⟩
  · have hval : ((stanleyReisnerFunctor1.{0, v} k).map F).hom (MvPolynomial.X (0 : R₀.Var)) =
        φ.hom (MvPolynomial.X 0) :=
      congrArg (fun ψ : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 1) k ↦ ψ _) hF
    rw [hF0 F, MvPolynomial.aeval_X] at hval; exact erratum2_X_zero_ne_one hval
  · have hval : ((stanleyReisnerFunctor1.{0, v} k).map F).quotientMap
        (R₀.mkQuot (MvPolynomial.X 0)) = φ.quotientMap (R₀.mkQuot (MvPolynomial.X 0)) :=
      congrArg (fun ψ : R₀.ring →ₐ[k] R₀.ring ↦ ψ _) hF
    change R₀.mkQuot (((stanleyReisnerFunctor1.{0, v} k).map F).hom (MvPolynomial.X (0 : R₀.Var))) =
      R₀.mkQuot (φ.hom (MvPolynomial.X 0)) at hval
    rw [hF0 F, MvPolynomial.aeval_X] at hval
    exact erratum2_mk_ne_of_ideal_bot hI erratum2_X_zero_ne_one hval

/-- Counterexample witnessing Erratum #2 for $\mathbf{sqfRing}^0_k$: on `A = B = Fin 1` and
`X = Y = ⊤`, the algebra homomorphism `y_0 ↦ 0` satisfies `SqfRing0RawHom`, yet no morphism in
`(FinSC0)ᵒᵖ` induces it (neither at the polynomial level nor on the quotient rings). -/
theorem erratum2_sqfRing0Raw_not_full (k : Type v) [CommRing k] [Nontrivial k] :
    let X₀ : FinSC0.{0} := ⟨Fin 1, ⊤⟩
    let R₀ : SqfRingObj.{0, v} k :=
      ⟨Fin 1, MvPolynomial.stanleyReisnerIdeal k (⊤ : LowerSet (Set (Fin 1))),
        MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k ⊤⟩
    ∃ φ : SqfRing0RawHom R₀ R₀, φ.hom (MvPolynomial.X 0) = 0 ∧
      (∀ F : Opposite.op X₀ ⟶ Opposite.op X₀,
        ((stanleyReisnerFunctor0.{0, v} k).map F).hom ≠ φ.hom) ∧
      (∀ F : Opposite.op X₀ ⟶ Opposite.op X₀,
        ((stanleyReisnerFunctor0.{0, v} k).map F).quotientMap ≠ φ.quotientMap) := by
  intro X₀ R₀; have hI : R₀.ideal = ⊥ := MvPolynomial.stanleyReisnerIdeal_top k
  let φ : SqfRing0RawHom R₀ R₀ :=
    { hom := MvPolynomial.aeval (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) k))
      comap_le := fun p hp ↦ by rw [hI, Ideal.mem_bot] at hp; simp [hp]
      map_var_sum' := ⟨fun _ ↦ ∅,
        fun b₁ b₂ hne ↦ absurd (Subsingleton.elim b₁ b₂) hne, fun _ ↦ by simp⟩ }
  have hF0 : ∀ F : Opposite.op X₀ ⟶ Opposite.op X₀,
      ((stanleyReisnerFunctor0.{0, v} k).map F).hom (MvPolynomial.X (0 : R₀.Var)) =
        MvPolynomial.X (0 : Fin 1) := fun F ↦ by
    have huniq : F.unop.toFun = _root_.id := funext fun _ ↦ Subsingleton.elim _ _
    change (MvPolynomial.aeval fun b ↦ ∑ a ∈ fiberFinset F.unop.toFun b, MvPolynomial.X a)
      (MvPolynomial.X (0 : Fin 1)) = MvPolynomial.X 0
    rw [MvPolynomial.aeval_X, huniq, fiberFinset_id, Finset.sum_singleton]
  refine ⟨φ, MvPolynomial.aeval_X _ 0, fun F hF ↦ ?_, fun F hF ↦ ?_⟩
  · have hval : ((stanleyReisnerFunctor0.{0, v} k).map F).hom (MvPolynomial.X (0 : R₀.Var)) =
        φ.hom (MvPolynomial.X 0) :=
      congrArg (fun ψ : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 1) k ↦ ψ _) hF
    rw [hF0 F, MvPolynomial.aeval_X] at hval; exact MvPolynomial.X_ne_zero (0 : Fin 1) hval
  · have hval : ((stanleyReisnerFunctor0.{0, v} k).map F).quotientMap
        (R₀.mkQuot (MvPolynomial.X 0)) = φ.quotientMap (R₀.mkQuot (MvPolynomial.X 0)) :=
      congrArg (fun ψ : R₀.ring →ₐ[k] R₀.ring ↦ ψ _) hF
    change R₀.mkQuot (((stanleyReisnerFunctor0.{0, v} k).map F).hom (MvPolynomial.X (0 : R₀.Var))) =
      R₀.mkQuot (φ.hom (MvPolynomial.X 0)) at hval
    rw [hF0 F, MvPolynomial.aeval_X] at hval
    exact erratum2_mk_ne_of_ideal_bot hI (MvPolynomial.X_ne_zero 0) hval
end Erratum2
end Papers.arxiv_2603_06355

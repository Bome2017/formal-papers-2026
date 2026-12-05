module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun,
   "A Novel Approach to Counterexamples of the Polujan-Pott Conjecture via Set-Partition
   Permutations", arXiv:2609.13968, https://arxiv.org/abs/2609.13968v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Jiaxin Wang, Jong Yoon Hyun,
"A Novel Approach to Counterexamples of the Polujan-Pott Conjecture via Set-Partition Permutations",
arXiv:2609.13968 (v1), https://arxiv.org/abs/2609.13968v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2609_13968/README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2609_13968.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Translation Designs, Symplectic 2-Transitivity, and Sufficiency of the Polujan--Pott Conjecture

Formalizes translation designs of Boolean functions, symplectic vector spaces and nondegenerate
quadratic forms over `ZMod 2`, the 2-transitivity of classical symplectic translation designs, the
cubic Maiorana--McFarland monomial reduction lemmas and isomorphism to classical symplectic
designs, and the proof of the sufficiency direction of the Polujan--Pott conjecture from
`arXiv:2609.13968v1`:

1. **Translation designs and affine transport**: function support sets `supportSet`, indexed
   translation design block families `translationDesignBlocks`, automorphism groups
   `TranslationDesignAut`, development bridge
   `image_translationDesignBlocks_eq_differenceSetDevelopment`, and incidence isomorphism under
   affine coordinate equivalences `translationDesignIsoOfLinearEquiv`.
2. **Symplectic vector spaces and nondegenerate quadratic forms**: `IsSymplecticForm`,
   `SymplecticIso`, `polarForm`, `IsNondegenerateQuadForm`, `stdQuadForm`, and `stdSymplecticForm`.
3. **2-transitivity of classical symplectic designs**:
   `isMultiplyPretransitive_translationDesignAut_of_isNondegenerateQuadForm`,
   `isTwoTransitiveAction_translationDesignAut_of_isNondegenerateQuadForm`, and
   `isTwoTransitiveAction_translationDesignAut_stdQuadForm`.
4. **Cubic Maiorana--McFarland design reduction and sufficiency of the Polujan--Pott conjecture**:
   monomial-removal isomorphisms for linear, quadratic, and cubic terms in `canonicalMM g`,
   isomorphism of `translationDesignBlocks (canonicalMM g)` with `stdQuadForm + g 0` whenever
   `algDegree g ≤ 3`, EA-equivalence transport to `canonicalMM g'`, and the 2-transitivity theorem
   `isTwoTransitiveAction_of_isEAEquivalent_canonicalMM_of_algDegree_le_three` establishing
   `polujanPottSufficiency`.

## Main declarations

- `supportSet`, `translationDesignBlocks`, `TranslationDesignAut`, `add_eq_sub_of_zmod2Module`,
  `translationDesignBlocks_eq_image_supportSet`,
  `image_translationDesignBlocks_eq_differenceSetDevelopment`,
  `translationDesignIsoOfAddEquiv`, `translationDesignIsoOfLinearEquiv`: translation designs and
  affine transport.
- `IsSymplecticForm`, `SymplecticIso`, `polarForm`, `IsNondegenerateQuadForm`, `stdQuadForm`,
  `stdSymplecticForm`, `isSymplecticForm_stdSymplecticForm`, `isNondegenerateQuadForm_stdQuadForm`:
  symplectic forms and nondegenerate quadratic forms over `ZMod 2`.
- `isMultiplyPretransitive_translationDesignAut_of_isNondegenerateQuadForm`,
  `isTwoTransitiveAction_translationDesignAut_of_isNondegenerateQuadForm`,
  `isTwoTransitiveAction_blockSetAutSubgroup_differenceSetDevelopment_of_isNondegenerateQuadForm`,
  `isTwoTransitiveAction_translationDesignAut_stdQuadForm`: 2-transitivity of classical symplectic
  translation designs.
- `translationDesignIso_canonicalMM_add_var`, `translationDesignIso_canonicalMM_add_mul_pair`,
  `translationDesignIso_canonicalMM_add_mul_triple`,
  `translationDesignIso_canonicalMM_add_monomial`,
  `translationDesignIso_canonicalMM_of_algDegree_le_three`,
  `translationDesignIso_canonicalMM_stdQuadForm_of_eval_zero`,
  `translationDesignIso_canonicalMM_stdQuadForm_add_one_of_eval_one`: cubic Maiorana--McFarland
  monomial elimination and symplectic design isomorphism.
- `prodToSum`, `algDegree_canonicalMM_le`, `algDegree_le_three_of_isEAEquivalent_canonicalMM`,
  `exists_canonicalMM_comp_affine_of_isEAEquivalent`,
  `translationDesignIso_of_isEAEquivalent_canonicalMM_of_algDegree_le_three`,
  `isTwoTransitiveAction_of_isEAEquivalent_canonicalMM_of_algDegree_le_three`,
  `PolujanPottConjecture`, `PolujanPottSufficiency`, `PolujanPottNecessity`,
  `polujanPottSufficiency`: degree bounds, EA-equivalence reduction, Conjecture I.4, and
  Theorem I.5.

## Source correspondence

Sections I-A, I-B, II-B, II-C, and III of `proof_.tex`
(`arXiv:2609.13968v1`):

- Section I-A and Section I-B: `PolujanPottConjecture`,
  `PolujanPottSufficiency`, `PolujanPottNecessity`, `polujanPottSufficiency`,
  `isTwoTransitiveAction_of_isEAEquivalent_canonicalMM_of_algDegree_le_three`.
- Section II-B (equation (5) and `\label{thm:symplectic_2_transitive}`): `supportSet`,
  `translationDesignBlocks`, `TranslationDesignAut`,
  `isTwoTransitiveAction_translationDesignAut_of_isNondegenerateQuadForm`,
  `isTwoTransitiveAction_translationDesignAut_stdQuadForm`.
- Section II-C (equation (7)): `IsSymplecticForm`, `SymplecticIso`, `polarForm`,
  `IsNondegenerateQuadForm`, `stdQuadForm`, `stdSymplecticForm`.
- Section III: `translationDesignIso_canonicalMM_add_var`,
  `translationDesignIso_canonicalMM_add_mul_pair`,
  `translationDesignIso_canonicalMM_add_mul_triple`,
  `translationDesignIso_canonicalMM_add_monomial`,
  `translationDesignIso_canonicalMM_of_algDegree_le_three`,
  `translationDesignIso_canonicalMM_stdQuadForm_of_eval_zero`,
  `translationDesignIso_canonicalMM_stdQuadForm_add_one_of_eval_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13968

open BooleanFunction BlockIncidence

/-! ### 1. Translation Designs and Affine Equivalence Transport -/

section ZMod2Helpers

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_one_mul_self (a : ZMod 2) : (a + 1) * a = 0 := by
  fin_cases a <;> decide

private lemma linearMap_eq_dotProduct {ι : Type*} [Fintype ι]
    (L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : ι → ZMod 2) :
    L x = dotProduct (fun i ↦ by classical exact L (Pi.single i 1)) x := by
  classical
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end ZMod2Helpers

section TranslationDesign

/-- The support `{x : V | f x = 1}` of a Boolean function `f : V → ZMod 2`. -/
def supportSet {V : Type*} [Fintype V] (f : V → ZMod 2) : Finset V :=
  Finset.univ.filter fun x ↦ f x = 1

/-- Definitional unfolding of `supportSet`. -/
lemma supportSet_def {V : Type*} [Fintype V] (f : V → ZMod 2) :
    supportSet f = Finset.univ.filter fun x ↦ f x = 1 := rfl

/-- Membership characterization for `supportSet`. -/
@[simp, grind =] lemma mem_supportSet_iff {V : Type*} [Fintype V] (f : V → ZMod 2) (x : V) :
    x ∈ supportSet f ↔ f x = 1 := by
  simp [supportSet_def]

/-- The indexed block family `b ↦ {x : V | f (x + b) = 1}` of the translation design associated
with `f : V → ZMod 2`. -/
def translationDesignBlocks {V : Type*} [AddGroup V] [Fintype V]
    (f : V → ZMod 2) (b : V) : Finset V :=
  Finset.univ.filter fun x ↦ f (x + b) = 1

/-- Definitional unfolding of `translationDesignBlocks`. -/
lemma translationDesignBlocks_def {V : Type*} [AddGroup V] [Fintype V]
    (f : V → ZMod 2) (b : V) :
    translationDesignBlocks f b = Finset.univ.filter fun x ↦ f (x + b) = 1 := rfl

/-- Membership characterization for `translationDesignBlocks`. -/
@[simp, grind =] lemma mem_translationDesignBlocks_iff {V : Type*} [AddGroup V] [Fintype V]
    (f : V → ZMod 2) (b x : V) : x ∈ translationDesignBlocks f b ↔ f (x + b) = 1 := by
  simp [translationDesignBlocks_def]

/-- Full automorphism group of the translation design of `f : V → ZMod 2`. -/
abbrev TranslationDesignAut {V : Type*} [AddGroup V] [Fintype V] (f : V → ZMod 2) : Type _ :=
  Aut (translationDesignBlocks f)

section ElemAbelian2Group

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma elem2_add_self (x : V) : x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul (1 : ZMod 2) 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [zmod2_add_self]
    _ = 0 := zero_smul _ _

private lemma elem2_neg_eq (x : V) : -x = x := by
  symm
  exact eq_neg_of_add_eq_zero_left (elem2_add_self x)

/-- In any `ZMod 2`-vector space, `x + b = x - b`. -/
lemma add_eq_sub_of_zmod2Module (x b : V) : x + b = x - b := by
  rw [sub_eq_add_neg, elem2_neg_eq]

/-- Over a finite `ZMod 2`-vector space,
`translationDesignBlocks f b = (supportSet f).image (· + b)`. -/
theorem translationDesignBlocks_eq_image_supportSet [Fintype V] [DecidableEq V]
    (f : V → ZMod 2) (b : V) :
    translationDesignBlocks f b = (supportSet f).image (· + b) := by
  ext x
  simp only [mem_translationDesignBlocks_iff, Finset.mem_image, mem_supportSet_iff]
  constructor
  · intro h
    refine ⟨x + b, h, ?_⟩
    rw [add_assoc, elem2_add_self, add_zero]
  · rintro ⟨y, hy, rfl⟩
    rwa [add_assoc, elem2_add_self, add_zero]

/-- Over a finite `ZMod 2`-vector space, the image of `translationDesignBlocks f` equals
`Finset.differenceSetDevelopment (supportSet f)`. -/
theorem image_translationDesignBlocks_eq_differenceSetDevelopment [Fintype V] [DecidableEq V]
    (f : V → ZMod 2) :
    Finset.univ.image (translationDesignBlocks f) =
      Finset.differenceSetDevelopment (supportSet f) := by
  rw [Finset.differenceSetDevelopment_def]
  ext β
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, (translationDesignBlocks_eq_image_supportSet f b).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, translationDesignBlocks_eq_image_supportSet f b⟩

end ElemAbelian2Group

section AffineTransport

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]

/-- Precomposing `f : W → ZMod 2` with an affine equivalence `x ↦ A x + a` (for `A : V ≃+ W`)
induces an incidence isomorphism of translation designs. -/
def translationDesignIsoOfAddEquiv (A : V ≃+ W) (a : W) (f : W → ZMod 2) :
    Iso (translationDesignBlocks (fun x : V ↦ f (A x + a))) (translationDesignBlocks f) :=
  Iso.mkOfEquivs (A.toEquiv.trans (Equiv.addRight a)) A.toEquiv fun x b ↦ by
    rw [mem_translationDesignBlocks_iff, mem_translationDesignBlocks_iff]
    change f ((A x + a) + A b) = 1 ↔ f (A (x + b) + a) = 1
    have h : (A x + a) + A b = A (x + b) + a := by
      rw [map_add]
      abel
    rw [h]

/-- Definitional unfolding of `translationDesignIsoOfAddEquiv`. -/
lemma translationDesignIsoOfAddEquiv_def (A : V ≃+ W) (a : W) (f : W → ZMod 2) :
    (translationDesignIsoOfAddEquiv A a f).pointEquiv = A.toEquiv.trans (Equiv.addRight a) := rfl

/-- Point action of `translationDesignIsoOfAddEquiv`. -/
@[simp, grind =] lemma translationDesignIsoOfAddEquiv_pointEquiv_apply
    (A : V ≃+ W) (a : W) (f : W → ZMod 2) (x : V) :
    (translationDesignIsoOfAddEquiv A a f).pointEquiv x = A x + a := rfl

/-- Precomposing `f : W → ZMod 2` with a linear equivalence `A : V ≃ₗ[ZMod 2] W` and translation
`a : W` induces an incidence isomorphism of translation designs. -/
def translationDesignIsoOfLinearEquiv [Module (ZMod 2) V] [Module (ZMod 2) W]
    (A : V ≃ₗ[ZMod 2] W) (a : W) (f : W → ZMod 2) :
    Iso (translationDesignBlocks (fun x : V ↦ f (A x + a))) (translationDesignBlocks f) :=
  translationDesignIsoOfAddEquiv A.toAddEquiv a f

/-- Definitional unfolding of `translationDesignIsoOfLinearEquiv`. -/
lemma translationDesignIsoOfLinearEquiv_def [Module (ZMod 2) V] [Module (ZMod 2) W]
    (A : V ≃ₗ[ZMod 2] W) (a : W) (f : W → ZMod 2) :
    translationDesignIsoOfLinearEquiv A a f =
      translationDesignIsoOfAddEquiv A.toAddEquiv a f := rfl

/-- Point action of `translationDesignIsoOfLinearEquiv`. -/
@[simp, grind =] lemma translationDesignIsoOfLinearEquiv_pointEquiv_apply
    [Module (ZMod 2) V] [Module (ZMod 2) W]
    (A : V ≃ₗ[ZMod 2] W) (a : W) (f : W → ZMod 2) (x : V) :
    (translationDesignIsoOfLinearEquiv A a f).pointEquiv x = A x + a := rfl

end AffineTransport

end TranslationDesign

/-! ### 2. Symplectic Vector Spaces and Nondegenerate Quadratic Forms -/

section SymplecticSpace

/-- A bilinear form `ω` on an `F`-vector space `V` is *symplectic* if it is alternating and
nondegenerate. -/
def IsSymplecticForm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ω : LinearMap.BilinForm F V) : Prop :=
  ω.IsAlt ∧ ω.Nondegenerate

/-- Definitional unfolding of `IsSymplecticForm`. -/
lemma isSymplecticForm_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ω : LinearMap.BilinForm F V) :
    IsSymplecticForm ω = (ω.IsAlt ∧ ω.Nondegenerate) := rfl

/-- Characterization of `IsSymplecticForm`. -/
@[simp, grind =] lemma isSymplecticForm_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ω : LinearMap.BilinForm F V) :
    IsSymplecticForm ω ↔ ω.IsAlt ∧ ω.Nondegenerate := Iff.rfl

/-- A symplectic isomorphism between `(V, ωV)` and `(W, ωW)` is a linear equivalence
`T : V ≃ₗ[F] W` preserving the bilinear form (`ωW (T u) (T v) = ωV u v`). -/
abbrev SymplecticIso {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (ωV : LinearMap.BilinForm F V)
    (ωW : LinearMap.BilinForm F W) : Type _ :=
  LinearMap.BilinForm.IsometryEquiv ωV ωW

/-- Construct a `SymplecticIso` from a linear equivalence preserving the forms. -/
def SymplecticIso.mkOfEquiv {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {ωV : LinearMap.BilinForm F V}
    {ωW : LinearMap.BilinForm F W} (T : V ≃ₗ[F] W)
    (hT : ∀ u v : V, ωW (T u) (T v) = ωV u v) : SymplecticIso ωV ωW :=
  { T with map_app' := hT }

/-- Definitional unfolding of `SymplecticIso.mkOfEquiv`. -/
lemma SymplecticIso.mkOfEquiv_def {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {ωV : LinearMap.BilinForm F V}
    {ωW : LinearMap.BilinForm F W} (T : V ≃ₗ[F] W)
    (hT : ∀ u v : V, ωW (T u) (T v) = ωV u v) :
    SymplecticIso.mkOfEquiv T hT = { T with map_app' := hT } := rfl

/-- Evaluation of `SymplecticIso.mkOfEquiv`. -/
@[simp, grind =] lemma SymplecticIso.mkOfEquiv_apply {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] {ωV : LinearMap.BilinForm F V}
    {ωW : LinearMap.BilinForm F W} (T : V ≃ₗ[F] W)
    (hT : ∀ u v : V, ωW (T u) (T v) = ωV u v) (u : V) :
    SymplecticIso.mkOfEquiv T hT u = T u := rfl

/-- Being a symplectic form is invariant under `SymplecticIso`. -/
theorem SymplecticIso.isSymplecticForm_iff {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {ωV : LinearMap.BilinForm F V}
    {ωW : LinearMap.BilinForm F W} (T : SymplecticIso ωV ωW) :
    IsSymplecticForm ωV ↔ IsSymplecticForm ωW := by
  have hTsymm : ∀ y : W, T (T.symm y) = y := T.apply_symm_apply
  have halt : ωV.IsAlt ↔ ωW.IsAlt := by
    constructor
    · intro h y
      rw [← hTsymm y, T.map_app]
      exact h _
    · intro h x
      rw [← T.map_app]
      exact h _
  have hnd : ωV.Nondegenerate ↔ ωW.Nondegenerate := by
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · have h0 : T.symm y = 0 := hL (T.symm y) fun x ↦ by
          rw [← T.map_app, hTsymm]
          exact hy (T x)
        simpa using congrArg T h0
      · have h0 : T.symm y = 0 := hR (T.symm y) fun x ↦ by
          rw [← T.map_app, hTsymm]
          exact hy (T x)
        simpa using congrArg T h0
    · rintro ⟨hL, hR⟩
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have h0 : T x = 0 := hL (T x) fun y ↦ by
          rw [← hTsymm y, T.map_app]
          exact hx _
        simpa using congrArg T.symm h0
      · have h0 : T x = 0 := hR (T x) fun y ↦ by
          rw [← hTsymm y, T.map_app]
          exact hx _
        simpa using congrArg T.symm h0
  exact and_congr halt hnd

end SymplecticSpace

section QuadraticForm

variable {V : Type*} [AddCommGroup V]

/-- Polar form `q (u + v) + q u + q v` of a map `q : V → ZMod 2`. -/
def polarForm (q : V → ZMod 2) (u v : V) : ZMod 2 := q (u + v) + q u + q v

/-- Definitional unfolding of `polarForm`. -/
lemma polarForm_def (q : V → ZMod 2) (u v : V) :
    polarForm q u v = q (u + v) + q u + q v := rfl

/-- Pointwise evaluation of `polarForm`. -/
@[simp, grind =] lemma polarForm_apply (q : V → ZMod 2) (u v : V) :
    polarForm q u v = q (u + v) + q u + q v := rfl

variable [Module (ZMod 2) V]

/-- A map `q : V → ZMod 2` on a `ZMod 2`-vector space is a *nondegenerate quadratic form* if
`q 0 = 0` and its polar form is given by an alternating nondegenerate bilinear form `B`. -/
def IsNondegenerateQuadForm (q : V → ZMod 2) : Prop :=
  q 0 = 0 ∧ ∃ B : LinearMap.BilinForm (ZMod 2) V,
    B.IsAlt ∧ B.Nondegenerate ∧ ∀ u v : V, q (u + v) = q u + q v + B u v

/-- Definitional unfolding of `IsNondegenerateQuadForm`. -/
lemma isNondegenerateQuadForm_def (q : V → ZMod 2) :
    IsNondegenerateQuadForm q = (q 0 = 0 ∧ ∃ B : LinearMap.BilinForm (ZMod 2) V,
      B.IsAlt ∧ B.Nondegenerate ∧ ∀ u v : V, q (u + v) = q u + q v + B u v) := rfl

/-- Characterization of `IsNondegenerateQuadForm`. -/
@[simp, grind =] lemma isNondegenerateQuadForm_iff (q : V → ZMod 2) :
    IsNondegenerateQuadForm q ↔ q 0 = 0 ∧ ∃ B : LinearMap.BilinForm (ZMod 2) V,
      B.IsAlt ∧ B.Nondegenerate ∧ ∀ u v : V, q (u + v) = q u + q v + B u v := Iff.rfl

/-- Over `ZMod 2`, any nondegenerate bilinear form `B` satisfying `q (u + v) = q u + q v + B u v`
with `q 0 = 0` is automatically alternating, yielding `IsNondegenerateQuadForm q`. -/
theorem isNondegenerateQuadForm_of_bilin {q : V → ZMod 2} (hq0 : q 0 = 0)
    {B : LinearMap.BilinForm (ZMod 2) V} (hB_nd : B.Nondegenerate)
    (hpol : ∀ u v : V, q (u + v) = q u + q v + B u v) : IsNondegenerateQuadForm q := by
  refine ⟨hq0, B, fun u ↦ ?_, hB_nd, hpol⟩
  have hu := hpol u u
  rw [elem2_add_self, hq0, zmod2_add_self, zero_add] at hu
  exact hu.symm

/-- Every bilinear form witnessing `IsNondegenerateQuadForm q` coincides with `polarForm q`. -/
theorem polarForm_eq_of_isNondegenerateQuadForm {q : V → ZMod 2}
    {B : LinearMap.BilinForm (ZMod 2) V} (hpol : ∀ u v : V, q (u + v) = q u + q v + B u v)
    (u v : V) : polarForm q u v = B u v := by
  rw [polarForm_apply, hpol u v]
  calc q u + q v + B u v + q u + q v
      = (q u + q u) + (q v + q v) + B u v := by ring
    _ = B u v := by
        rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]

section StdQuadForm

variable {ι : Type*} [Fintype ι]

/-- Standard hyperbolic quadratic form `(x, y) ↦ x ⬝ᵥ y` on `(ι → ZMod 2) × (ι → ZMod 2)`. -/
def stdQuadForm (p : (ι → ZMod 2) × (ι → ZMod 2)) : ZMod 2 :=
  dotProduct p.1 p.2

/-- Definitional unfolding of `stdQuadForm`. -/
lemma stdQuadForm_def (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    stdQuadForm p = dotProduct p.1 p.2 := rfl

/-- Pointwise evaluation of `stdQuadForm`. -/
@[simp, grind =] lemma stdQuadForm_apply (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    stdQuadForm p = dotProduct p.1 p.2 := rfl

/-- `canonicalMM (0 : (ι → ZMod 2) → ZMod 2)` coincides with `stdQuadForm`. -/
@[simp, grind =] lemma canonicalMM_zero :
    canonicalMM (0 : (ι → ZMod 2) → ZMod 2) = stdQuadForm := by
  ext p
  simp [canonicalMM_apply, stdQuadForm_apply]

/-- `canonicalMM (fun _ ↦ c)` equals `fun p ↦ stdQuadForm p + c`. -/
@[simp] lemma canonicalMM_const (c : ZMod 2) :
    canonicalMM (fun _ : ι → ZMod 2 ↦ c) = fun p ↦ stdQuadForm p + c := by
  ext p
  rfl

/-- Standard symplectic bilinear form `((x₁, y₁), (x₂, y₂)) ↦ x₁ ⬝ᵥ y₂ + y₁ ⬝ᵥ x₂` on
`(ι → ZMod 2) × (ι → ZMod 2)`. -/
def stdSymplecticForm :
    LinearMap.BilinForm (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2)) :=
  LinearMap.mk₂ (ZMod 2) (fun u v ↦ dotProduct u.1 v.2 + dotProduct u.2 v.1)
    (fun u v w ↦ by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
    (fun u v w ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring)

/-- Definitional unfolding of `stdSymplecticForm`. -/
lemma stdSymplecticForm_def :
    (stdSymplecticForm (ι := ι)) = LinearMap.mk₂ (ZMod 2)
      (fun u v ↦ dotProduct u.1 v.2 + dotProduct u.2 v.1)
      (fun u v w ↦ by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
      (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
      (fun u v w ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
      (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring)
    := rfl

/-- Pointwise evaluation of `stdSymplecticForm`. -/
@[simp, grind =] lemma stdSymplecticForm_apply (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    stdSymplecticForm u v = dotProduct u.1 v.2 + dotProduct u.2 v.1 := rfl

/-- `stdSymplecticForm` is a symplectic bilinear form on `(ι → ZMod 2) × (ι → ZMod 2)`. -/
theorem isSymplecticForm_stdSymplecticForm :
    IsSymplecticForm (stdSymplecticForm (ι := ι)) := by
  classical
  refine ⟨fun u ↦ ?_, ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩⟩
  · rw [stdSymplecticForm_apply, dotProduct_comm u.2 u.1, zmod2_add_self]
  · ext i
    · have h := hu (0, Pi.single i 1)
      simpa [stdSymplecticForm_apply] using h
    · have h := hu (Pi.single i 1, 0)
      simpa [stdSymplecticForm_apply] using h
  · ext i
    · have h := hv (0, Pi.single i 1)
      simpa [stdSymplecticForm_apply, dotProduct_comm] using h
    · have h := hv (Pi.single i 1, 0)
      simpa [stdSymplecticForm_apply, dotProduct_comm] using h

/-- The standard inner-product form `(x, y) ↦ x ⬝ᵥ y` on `(ι → ZMod 2) × (ι → ZMod 2)` is a
nondegenerate quadratic form. -/
theorem isNondegenerateQuadForm_stdQuadForm :
    IsNondegenerateQuadForm (stdQuadForm (ι := ι)) := by
  refine ⟨by simp, stdSymplecticForm, isSymplecticForm_stdSymplecticForm.1,
    isSymplecticForm_stdSymplecticForm.2, fun u v ↦ ?_⟩
  simp only [stdQuadForm_apply, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
    stdSymplecticForm_apply, dotProduct_comm v.1 u.2]
  ring

end StdQuadForm

end QuadraticForm

/-! ### 3. Symplectic Translation Design 2-Transitivity (Lemma II.1) -/

section SymplecticTwoTransitivity

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma quad_smul_zmod2 {q : V → ZMod 2} (hq0 : q 0 = 0) (r : ZMod 2) (u : V) :
    q (r • u) = r * q u := by
  rcases zmod2_eq_zero_or_one r with rfl | rfl
  · rw [zero_smul, hq0, zero_mul]
  · rw [one_smul, one_mul]

private lemma zmod2_bilin_symm {B : LinearMap.BilinForm (ZMod 2) V} (hB_alt : B.IsAlt) (u v : V) :
    B u v = B v u := by
  rw [← hB_alt.neg_eq, zmod2_neg_eq]

private lemma transvectionMap_involutive {B : LinearMap.BilinForm (ZMod 2) V}
    (hB_alt : B.IsAlt) (u : V) :
    Function.Involutive (fun x : V ↦ x + B x u • u) := fun x ↦ by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB_alt.self_eq_zero u, mul_zero, add_zero]
  rw [add_assoc, elem2_add_self, add_zero]

private lemma transvectionShift_involutive {B : LinearMap.BilinForm (ZMod 2) V}
    (hB_alt : B.IsAlt) (q : V → ZMod 2) (u : V) :
    Function.Involutive (fun v : V ↦ (v + B v u • u) + (q u + 1) • u) := fun v ↦ by
  set T : V → V := fun x ↦ x + B x u • u
  have hT_inv : ∀ x : V, T (T x) = x := transvectionMap_involutive hB_alt u
  have hT_add : ∀ x y : V, T (x + y) = T x + T y := fun x y ↦ by
    simp only [T, map_add, LinearMap.add_apply, add_smul]
    abel
  have hT_u : ∀ r : ZMod 2, T (r • u) = r • u := fun r ↦ by
    simp [T, hB_alt.self_eq_zero u]
  calc T (T v + (q u + 1) • u) + (q u + 1) • u
      = T (T v) + T ((q u + 1) • u) + (q u + 1) • u := by rw [hT_add]
    _ = v + (q u + 1) • u + (q u + 1) • u := by
        rw [hT_inv, hT_u]
    _ = v + ((q u + 1) • u + (q u + 1) • u) := add_assoc _ _ _
    _ = v := by rw [elem2_add_self, add_zero]

private lemma exists_bilin_pair_eq_one_of_ne_zero {B : LinearMap.BilinForm (ZMod 2) V}
    (hB_alt : B.IsAlt) (hB_nd : B.Nondegenerate) {x y : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ∃ z : V, B x z = 1 ∧ B z y = 1 := by
  have hadd : x + y ≠ 0 := fun h ↦ hxy (by
    calc x = x + (y + y) := by rw [elem2_add_self, add_zero]
      _ = (x + y) + y := (add_assoc x y y).symm
      _ = 0 + y := by rw [h]
      _ = y := zero_add y)
  have ha_ex : ∃ a : V, B (x + y) a = 1 := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ a : V, B (x + y) a = 0 := fun a ↦
      (zmod2_eq_zero_or_one (B (x + y) a)).resolve_right (hall a)
    exact hadd (hB_nd.1 (x + y) hall0)
  obtain ⟨a, ha⟩ := ha_ex
  rw [map_add, LinearMap.add_apply] at ha
  have hpair : (B x a = 1 ∧ B y a = 0) ∨ (B x a = 0 ∧ B y a = 1) := by
    rcases zmod2_eq_zero_or_one (B x a) with hxa | hxa <;>
      rcases zmod2_eq_zero_or_one (B y a) with hya | hya
    · rw [hxa, hya, add_zero] at ha; exact absurd ha zero_ne_one
    · exact Or.inr ⟨hxa, hya⟩
    · exact Or.inl ⟨hxa, hya⟩
    · rw [hxa, hya, zmod2_add_self] at ha; exact absurd ha zero_ne_one
  rcases hpair with ⟨hxa, hya⟩ | ⟨hxa, hya⟩
  · have hb_ex : ∃ b : V, B y b = 1 := by
      by_contra hall
      push Not at hall
      exact hy (hB_nd.1 y fun b ↦
        (zmod2_eq_zero_or_one (B y b)).resolve_right (hall b))
    obtain ⟨b, hb⟩ := hb_ex
    rcases zmod2_eq_zero_or_one (B x b) with hxb | hxb
    · refine ⟨a + b, ?_, ?_⟩
      · rw [map_add, hxa, hxb, add_zero]
      · rw [zmod2_bilin_symm hB_alt, map_add, hya, hb, zero_add]
    · exact ⟨b, hxb, (zmod2_bilin_symm hB_alt b y).trans hb⟩
  · have hb_ex : ∃ b : V, B x b = 1 := by
      by_contra hall
      push Not at hall
      exact hx (hB_nd.1 x fun b ↦
        (zmod2_eq_zero_or_one (B x b)).resolve_right (hall b))
    obtain ⟨b, hb⟩ := hb_ex
    rcases zmod2_eq_zero_or_one (B y b) with hyb | hyb
    · refine ⟨a + b, ?_, ?_⟩
      · rw [map_add, hxa, hb, zero_add]
      · rw [zmod2_bilin_symm hB_alt, map_add, hya, hyb, add_zero]
    · exact ⟨b, hb, (zmod2_bilin_symm hB_alt b y).trans hyb⟩

variable [Fintype V]

private def translationAut (f : V → ZMod 2) (a : V) : TranslationDesignAut f :=
  Aut.mkOfEquivs (Equiv.addRight a) (Equiv.addRight a) fun x b ↦ by
    rw [mem_translationDesignBlocks_iff, mem_translationDesignBlocks_iff]
    change f ((x + a) + (b + a)) = 1 ↔ f (x + b) = 1
    have heq : (x + a) + (b + a) = x + b := by
      calc (x + a) + (b + a) = (x + b) + (a + a) := by abel
        _ = x + b := by rw [elem2_add_self, add_zero]
    rw [heq]

private lemma translationAut_smul (f : V → ZMod 2) (a x : V) :
    (translationAut f a) • x = x + a := rfl

private def quadTransvectionAut {q : V → ZMod 2} (hq0 : q 0 = 0)
    {B : LinearMap.BilinForm (ZMod 2) V} (hB_alt : B.IsAlt)
    (hpol : ∀ u v : V, q (u + v) = q u + q v + B u v) (c : ZMod 2) (u : V) :
    TranslationDesignAut (fun x ↦ q x + c) :=
  Aut.mkOfEquivs
    ((transvectionMap_involutive hB_alt u).toPerm _)
    ((transvectionShift_involutive hB_alt q u).toPerm _) fun x v ↦ by
      simp only [Function.Involutive.coe_toPerm, mem_translationDesignBlocks_iff]
      set y := x + v
      set a := q u + B y u
      have hxy : (x + B x u • u) + ((v + B v u • u) + (q u + 1) • u) = y + (a + 1) • u := by
        have hB : B x u + B v u = B y u := by rw [← LinearMap.add_apply, ← map_add]
        calc (x + B x u • u) + ((v + B v u • u) + (q u + 1) • u)
            = (x + v) + ((B x u • u + B v u • u) + (q u + 1) • u) := by abel
          _ = y + (a + 1) • u := by
              rw [← add_smul, hB, ← add_smul]
              congr 2
              ring
      have hq_eq : q (y + (a + 1) • u) = q y := by
        rw [hpol y ((a + 1) • u), quad_smul_zmod2 hq0 (a + 1) u, map_smul, smul_eq_mul]
        have hfac : (a + 1) * q u + (a + 1) * B y u = (a + 1) * a := by
          simp only [a]; ring
        rw [add_assoc, hfac, zmod2_add_one_mul_self, add_zero]
      rw [hxy, hq_eq]

private lemma quadTransvectionAut_smul {q : V → ZMod 2} (hq0 : q 0 = 0)
    {B : LinearMap.BilinForm (ZMod 2) V} (hB_alt : B.IsAlt)
    (hpol : ∀ u v : V, q (u + v) = q u + q v + B u v) (c : ZMod 2) (u x : V) :
    (quadTransvectionAut hq0 hB_alt hpol c u) • x = x + B x u • u := rfl

private lemma quadTransvectionAut_smul_zero {q : V → ZMod 2} (hq0 : q 0 = 0)
    {B : LinearMap.BilinForm (ZMod 2) V} (hB_alt : B.IsAlt)
    (hpol : ∀ u v : V, q (u + v) = q u + q v + B u v) (c : ZMod 2) (u : V) :
    (quadTransvectionAut hq0 hB_alt hpol c u) • (0 : V) = 0 := by
  rw [quadTransvectionAut_smul]
  simp

private lemma exists_aut_fix_zero_smul_eq {q : V → ZMod 2}
    (hq : IsNondegenerateQuadForm q) (c : ZMod 2) {x y : V}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : TranslationDesignAut (fun v ↦ q v + c), g • (0 : V) = 0 ∧ g • x = y := by
  rcases hq with ⟨hq0, B, hB_alt, hB_nd, hpol⟩
  let T : V → TranslationDesignAut (fun v ↦ q v + c) := quadTransvectionAut hq0 hB_alt hpol c
  have hT_map : ∀ u v : V, B v u = 1 → (T (v + u)) • v = u := fun u v huv ↦ by
    rw [quadTransvectionAut_smul, map_add, hB_alt.self_eq_zero v, zero_add, huv, one_smul]
    rw [← add_assoc, elem2_add_self, zero_add]
  by_cases hxy : x = y
  · subst hxy
    exact ⟨1, one_smul _ _, one_smul _ _⟩
  · rcases zmod2_eq_zero_or_one (B x y) with hBxy | hBxy
    · obtain ⟨z, hxz, hzy⟩ := exists_bilin_pair_eq_one_of_ne_zero hB_alt hB_nd hx hy hxy
      refine ⟨T (z + y) * T (x + z), ?_, ?_⟩
      · rw [mul_smul, quadTransvectionAut_smul_zero, quadTransvectionAut_smul_zero]
      · rw [mul_smul, hT_map z x hxz, hT_map y z hzy]
    · exact ⟨T (x + y), quadTransvectionAut_smul_zero hq0 hB_alt hpol c (x + y), hT_map y x hBxy⟩

/-- For any finite `ZMod 2`-vector space `V` equipped with a nondegenerate quadratic form `q` and
constant shift `c`, the automorphism group of `translationDesignBlocks (fun x ↦ q x + c)` acts
`2`-pretransitively on `V`. -/
theorem isMultiplyPretransitive_translationDesignAut_of_isNondegenerateQuadForm
    {q : V → ZMod 2} (hq : IsNondegenerateQuadForm q) (c : ZMod 2) :
    MulAction.IsMultiplyPretransitive (TranslationDesignAut (fun x ↦ q x + c)) V 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro x₁ x₂ y₁ y₂ hx hy
  let f : V → ZMod 2 := fun x ↦ q x + c
  have hx' : x₂ + x₁ ≠ 0 := fun h ↦ hx (by
    calc x₁ = (x₂ + x₁) + x₂ := by rw [add_comm x₂ x₁, add_assoc, elem2_add_self, add_zero]
      _ = 0 + x₂ := by rw [h]
      _ = x₂ := zero_add x₂)
  have hy' : y₂ + y₁ ≠ 0 := fun h ↦ hy (by
    calc y₁ = (y₂ + y₁) + y₂ := by rw [add_comm y₂ y₁, add_assoc, elem2_add_self, add_zero]
      _ = 0 + y₂ := by rw [h]
      _ = y₂ := zero_add y₂)
  obtain ⟨g₀, hg0, hgx⟩ := exists_aut_fix_zero_smul_eq hq c hx' hy'
  refine ⟨translationAut f y₁ * g₀ * translationAut f x₁, ?_, ?_⟩
  · simp only [mul_smul, translationAut_smul]
    rw [elem2_add_self, hg0, zero_add]
  · simp only [mul_smul, translationAut_smul]
    rw [hgx, add_assoc, elem2_add_self, add_zero]

/-- For `2 ≤ Fintype.card V`, the automorphism group of the translation design induced by a
nondegenerate quadratic form `q` (plus any constant shift `c`) acts `2`-transitively on `V`. -/
theorem isTwoTransitiveAction_translationDesignAut_of_isNondegenerateQuadForm
    {q : V → ZMod 2} (hq : IsNondegenerateQuadForm q) (c : ZMod 2)
    (hV : 2 ≤ Fintype.card V) :
    IsTwoTransitiveAction (TranslationDesignAut (fun x ↦ q x + c)) V :=
  ⟨hV, isMultiplyPretransitive_translationDesignAut_of_isNondegenerateQuadForm hq c⟩

/-- Set-level `blockSetAutSubgroup` version of `2`-pretransitivity for the development of
`supportSet (fun x ↦ q x + c)`. -/
theorem
    isMultiplyPretransitive_blockSetAutSubgroup_differenceSetDevelopment_of_isNondegenerateQuadForm
    [DecidableEq V] {q : V → ZMod 2} (hq : IsNondegenerateQuadForm q)
    (c : ZMod 2) :
    MulAction.IsMultiplyPretransitive
      (blockSetAutSubgroup
        (Finset.differenceSetDevelopment (supportSet (fun x ↦ q x + c))))
      V 2 := by
  have h2 := isMultiplyPretransitive_translationDesignAut_of_isNondegenerateQuadForm hq c
  rw [MulAction.is_two_pretransitive_iff] at h2 ⊢
  intro x₁ x₂ y₁ y₂ hx hy
  obtain ⟨g, hg1, hg2⟩ := h2 hx hy
  let π := autToBlockSetAutHom (translationDesignBlocks (fun x ↦ q x + c)) g
  have hπ : π.1 ∈ blockSetAutSubgroup
      (Finset.differenceSetDevelopment (supportSet (fun x ↦ q x + c))) := by
    rw [← image_translationDesignBlocks_eq_differenceSetDevelopment]
    exact π.2
  refine ⟨⟨π.1, hπ⟩, ?_, ?_⟩
  · simpa [π] using hg1
  · simpa [π] using hg2

/-- Set-level `blockSetAutSubgroup` version of `2`-transitivity for the development of
`supportSet (fun x ↦ q x + c)` when `2 ≤ Fintype.card V`. -/
theorem
    isTwoTransitiveAction_blockSetAutSubgroup_differenceSetDevelopment_of_isNondegenerateQuadForm
    [DecidableEq V] {q : V → ZMod 2} (hq : IsNondegenerateQuadForm q)
    (c : ZMod 2) (hV : 2 ≤ Fintype.card V) :
    IsTwoTransitiveAction
      (blockSetAutSubgroup
        (Finset.differenceSetDevelopment (supportSet (fun x ↦ q x + c))))
      V :=
  ⟨hV,
    isMultiplyPretransitive_blockSetAutSubgroup_differenceSetDevelopment_of_isNondegenerateQuadForm
      hq c⟩

/-- On `(ι → ZMod 2) × (ι → ZMod 2)` with `[Nonempty ι]`, the canonical symplectic translation
design induced by `stdQuadForm` (plus any constant shift `c`) has a `2`-transitive automorphism
group. -/
theorem isTwoTransitiveAction_translationDesignAut_stdQuadForm {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (c : ZMod 2) :
    IsTwoTransitiveAction
      (TranslationDesignAut (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ stdQuadForm p + c))
      ((ι → ZMod 2) × (ι → ZMod 2)) := by
  refine isTwoTransitiveAction_translationDesignAut_of_isNondegenerateQuadForm
    isNondegenerateQuadForm_stdQuadForm c ?_
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpow : 2 ≤ 2 ^ Fintype.card ι :=
    Nat.le_self_pow (Nat.ne_of_gt h1) 2
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
  nlinarith

end SymplecticTwoTransitivity

/-! ### 4. Monomial Elimination in Cubic Maiorana--McFarland Designs (Lemma III.1 & Prop. III.2) -/

section MonomialElimination

variable {ι : Type*}

/-- Shear transformation `(x, y) ↦ (x + φ y, y)` on `(ι → ZMod 2) × (ι → ZMod 2)`. -/
def shearMap (φ : (ι → ZMod 2) → (ι → ZMod 2))
    (p : (ι → ZMod 2) × (ι → ZMod 2)) : (ι → ZMod 2) × (ι → ZMod 2) :=
  (p.1 + φ p.2, p.2)

/-- Definitional unfolding of `shearMap`. -/
lemma shearMap_def (φ : (ι → ZMod 2) → (ι → ZMod 2))
    (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    shearMap φ p = (p.1 + φ p.2, p.2) := rfl

/-- Pointwise evaluation of `shearMap`. -/
@[simp, grind =] lemma shearMap_apply (φ : (ι → ZMod 2) → (ι → ZMod 2))
    (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    shearMap φ p = (p.1 + φ p.2, p.2) := rfl

/-- Every shear transformation `shearMap φ` over `ZMod 2` is involutive. -/
lemma shearMap_involutive (φ : (ι → ZMod 2) → (ι → ZMod 2)) :
    Function.Involutive (shearMap φ) := fun ⟨x, y⟩ ↦ by
  dsimp [shearMap]
  rw [add_assoc, elem2_add_self, add_zero]

/-- Permutation of `(ι → ZMod 2) × (ι → ZMod 2)` induced by `shearMap φ`. -/
def shearPerm (φ : (ι → ZMod 2) → (ι → ZMod 2)) :
    Equiv.Perm ((ι → ZMod 2) × (ι → ZMod 2)) where
  toFun := shearMap φ
  invFun := shearMap φ
  left_inv := shearMap_involutive φ
  right_inv := shearMap_involutive φ

/-- Definitional unfolding of `shearPerm`. -/
lemma shearPerm_def (φ : (ι → ZMod 2) → (ι → ZMod 2)) :
    (shearPerm φ : ((ι → ZMod 2) × (ι → ZMod 2)) → ((ι → ZMod 2) × (ι → ZMod 2))) =
      shearMap φ := rfl

/-- Pointwise evaluation of `shearPerm`. -/
@[simp, grind =] lemma shearPerm_apply (φ : (ι → ZMod 2) → (ι → ZMod 2))
    (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    shearPerm φ p = (p.1 + φ p.2, p.2) := rfl

variable [Fintype ι]

/-- Adding a function `h` to `g` shifts `canonicalMM g` by `p ↦ h p.2`. -/
lemma canonicalMM_add_right (g h : (ι → ZMod 2) → ZMod 2)
    (p : (ι → ZMod 2) × (ι → ZMod 2)) :
    canonicalMM (fun y ↦ g y + h y) p = canonicalMM g p + h p.2 := by
  simp only [canonicalMM_apply]
  ring

private lemma canonicalMM_shearPerm_add (g : (ι → ZMod 2) → ZMod 2)
    (φ ψ : (ι → ZMod 2) → (ι → ZMod 2)) (p q : (ι → ZMod 2) × (ι → ZMod 2)) :
    canonicalMM g (shearPerm φ p + shearPerm ψ q) =
      canonicalMM g (p + q) + dotProduct (φ p.2 + ψ q.2) (p.2 + q.2) := by
  simp only [shearPerm_apply, Prod.mk_add_mk, canonicalMM_apply, Prod.fst_add, Prod.snd_add]
  have h1 : p.1 + φ p.2 + (q.1 + ψ q.2) = (p.1 + q.1) + (φ p.2 + ψ q.2) := by abel
  rw [h1, add_dotProduct]
  ring

variable [DecidableEq ι]

/-- Adding a single linear variable `p.2 i` to `canonicalMM g` yields an isomorphic translation
design via the point involution `(x, y) ↦ (x + Pi.single i 1, y)`. -/
def translationDesignIso_canonicalMM_add_var (g : (ι → ZMod 2) → ZMod 2) (i : ι) :
    Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ canonicalMM g p + p.2 i)) :=
  (Iso.mkOfEquivs (shearPerm fun _ ↦ Pi.single i 1) (shearPerm fun _ ↦ 0) fun p q ↦ by
    simp only [mem_translationDesignBlocks_iff, canonicalMM_shearPerm_add, add_zero,
      single_dotProduct, one_mul, Prod.snd_add]).symm

/-- `canonicalMM` form of `translationDesignIso_canonicalMM_add_var`. -/
def translationDesignIso_canonicalMM_add_coord (g : (ι → ZMod 2) → ZMod 2) (i : ι) :
    Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks (canonicalMM (fun y ↦ g y + y i))) := by
  have heq : (canonicalMM (fun y ↦ g y + y i)) =
      fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ canonicalMM g p + p.2 i := by
    ext p; exact canonicalMM_add_right g (fun y ↦ y i) p
  exact heq ▸ translationDesignIso_canonicalMM_add_var g i

/-- Adding a quadratic product `p.2 i * p.2 j` to `canonicalMM g` yields an isomorphic translation
design via the linear involution `(x, y) ↦ (x + Pi.single i (y j), y)`. -/
def translationDesignIso_canonicalMM_add_mul_pair (g : (ι → ZMod 2) → ZMod 2) (i j : ι) :
    Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks
        (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ canonicalMM g p + p.2 i * p.2 j)) :=
  (Iso.mkOfEquivs (shearPerm fun y ↦ Pi.single i (y j))
    (shearPerm fun y ↦ Pi.single i (y j)) fun p q ↦ by
      simp only [mem_translationDesignBlocks_iff, canonicalMM_shearPerm_add, add_dotProduct,
        single_dotProduct, Prod.snd_add, Pi.add_apply]
      have hmul :
          p.2 j * (p.2 i + q.2 i) + q.2 j * (p.2 i + q.2 i) =
            (p.2 i + q.2 i) * (p.2 j + q.2 j) := by ring
      rw [hmul]).symm

/-- For distinct indices `i ≠ j`, adding the 2-element Finset product `∏ l ∈ {i, j}, y l` to `g`
preserves the isomorphism class of `translationDesignBlocks (canonicalMM g)`. -/
def translationDesignIso_canonicalMM_add_prod_pair (g : (ι → ZMod 2) → ZMod 2) {i j : ι}
    (hij : i ≠ j) :
    Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks (canonicalMM (fun y ↦ g y + ∏ l ∈ ({i, j} : Finset ι), y l))) := by
  have heq : canonicalMM (fun y ↦ g y + ∏ l ∈ ({i, j} : Finset ι), y l) =
      fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ canonicalMM g p + p.2 i * p.2 j := by
    ext p
    rw [canonicalMM_add_right, Finset.prod_pair hij]
  exact heq ▸ translationDesignIso_canonicalMM_add_mul_pair g i j

/-- Ordered-index specialization of `translationDesignIso_canonicalMM_add_prod_pair` for `i < j`.
-/
def translationDesignIso_canonicalMM_add_prod_pair_of_lt {κ : Type*} [Fintype κ] [LinearOrder κ]
    (g : (κ → ZMod 2) → ZMod 2) {i j : κ} (hij : i < j) :
    Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks (canonicalMM (fun y ↦ g y + ∏ l ∈ ({i, j} : Finset κ), y l))) :=
  translationDesignIso_canonicalMM_add_prod_pair g hij.ne

private lemma zmod2_cubic_shear_identity (yi yj yk bi bj bk : ZMod 2) :
    yj * yk * (yi + bi) + yi * yk * (yj + bj) + yi * yj * (yk + bk) +
        (bj * bk * (yi + bi) + bi * bk * (yj + bj) + bi * bj * (yk + bk)) =
      (yi + bi) * (yj + bj) * (yk + bk) := by
  fin_cases yi <;> fin_cases yj <;> fin_cases yk <;>
    fin_cases bi <;> fin_cases bj <;> fin_cases bk <;> decide

/-- Adding a cubic product `p.2 i * p.2 j * p.2 k` to `canonicalMM g` yields an isomorphic
translation design via the involution
`(x, y) ↦ (x + Pi.single i (y j * y k) + Pi.single j (y i * y k) + Pi.single k (y i * y j), y)`. -/
def translationDesignIso_canonicalMM_add_mul_triple (g : (ι → ZMod 2) → ZMod 2) (i j k : ι) :
    Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks
        (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ canonicalMM g p + p.2 i * p.2 j * p.2 k)) :=
  let φ : (ι → ZMod 2) → (ι → ZMod 2) := fun y ↦
    Pi.single i (y j * y k) + Pi.single j (y i * y k) + Pi.single k (y i * y j)
  (Iso.mkOfEquivs (shearPerm φ) (shearPerm φ) fun p q ↦ by
    dsimp only [φ]
    simp only [mem_translationDesignBlocks_iff, canonicalMM_shearPerm_add, add_dotProduct,
      single_dotProduct, Prod.snd_add, Pi.add_apply,
      zmod2_cubic_shear_identity (p.2 i) (p.2 j) (p.2 k) (q.2 i) (q.2 j) (q.2 k)]).symm

/-- For pairwise distinct indices `i, j, k`, adding the 3-element Finset product
`∏ l ∈ {i, j, k}, y l` to `g` preserves the isomorphism class of
`translationDesignBlocks (canonicalMM g)`. -/
def translationDesignIso_canonicalMM_add_prod_triple (g : (ι → ZMod 2) → ZMod 2) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks
        (canonicalMM (fun y ↦ g y + ∏ l ∈ ({i, j, k} : Finset ι), y l))) := by
  have hi_notMem : i ∉ ({j, k} : Finset ι) := by
    simp [hij, hik]
  have heq : canonicalMM (fun y ↦ g y + ∏ l ∈ ({i, j, k} : Finset ι), y l) =
      fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ canonicalMM g p + p.2 i * p.2 j * p.2 k := by
    ext p
    rw [canonicalMM_add_right, Finset.prod_insert hi_notMem, Finset.prod_pair hjk, mul_assoc]
  exact heq ▸ translationDesignIso_canonicalMM_add_mul_triple g i j k

/-- Ordered-index specialization of `translationDesignIso_canonicalMM_add_prod_triple` for
`i < j` and `j < k`. -/
def translationDesignIso_canonicalMM_add_prod_triple_of_lt {κ : Type*} [Fintype κ] [LinearOrder κ]
    (g : (κ → ZMod 2) → ZMod 2) {i j k : κ} (hij : i < j) (hjk : j < k) :
    Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks
        (canonicalMM (fun y ↦ g y + ∏ l ∈ ({i, j, k} : Finset κ), y l))) :=
  translationDesignIso_canonicalMM_add_prod_triple g hij.ne (hij.trans hjk).ne hjk.ne

/-- Unified monomial-addition isomorphism for `canonicalMM g`: for any `S : Finset ι` with
`1 ≤ S.card` and `S.card ≤ 3`, adding `∏ i ∈ S, y i` to `g` yields an isomorphic translation
design. -/
theorem translationDesignIso_canonicalMM_add_monomial (g : (ι → ZMod 2) → ZMod 2)
    {S : Finset ι} (h1 : 1 ≤ S.card) (h3 : S.card ≤ 3) :
    Nonempty (Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks (canonicalMM (fun y ↦ g y + ∏ i ∈ S, y i)))) := by
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with hc1 | hc2 | hc3
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
    simpa using ⟨translationDesignIso_canonicalMM_add_coord g i⟩
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc2
    exact ⟨translationDesignIso_canonicalMM_add_prod_pair g hij⟩
  · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hc3
    exact ⟨translationDesignIso_canonicalMM_add_prod_triple g hij hik hjk⟩

private lemma eq_sum_anfCoeff (g : (ι → ZMod 2) → ZMod 2) (y : ι → ZMod 2) :
    g y = ∑ S : Finset ι, anfCoeff g S * ∏ i ∈ S, y i := by
  rw [← eval_anfPoly g y, anfPoly_def, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp

omit [Fintype ι] in
private lemma anfCoeff_empty (g : (ι → ZMod 2) → ZMod 2) :
    anfCoeff g (∅ : Finset ι) = g 0 := by
  rw [anfCoeff_def, Finset.powerset_empty, Finset.sum_singleton]
  congr 1

private lemma eval_eq_eval_zero_add_sum_filter_nonempty (g : (ι → ZMod 2) → ZMod 2)
    (y : ι → ZMod 2) :
    g y = g 0 + ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.Nonempty ∧ anfCoeff g S ≠ 0),
      ∏ i ∈ S, y i := by
  rw [eq_sum_anfCoeff g y,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι)),
    anfCoeff_empty, Finset.prod_empty, mul_one]
  congr 1
  have hterm : ∀ S : Finset ι,
      anfCoeff g S * (∏ i ∈ S, y i) = if anfCoeff g S ≠ 0 then ∏ i ∈ S, y i else 0 := fun S ↦ by
    rcases zmod2_eq_zero_or_one (anfCoeff g S) with h | h <;> simp [h]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp [Finset.nonempty_iff_ne_empty]

private lemma translationDesignIso_canonicalMM_sum_monomials (h₀ : (ι → ZMod 2) → ZMod 2)
    (𝒜 : Finset (Finset ι)) (h𝒜 : ∀ S ∈ 𝒜, 1 ≤ S.card ∧ S.card ≤ 3) :
    Nonempty (Iso
      (translationDesignBlocks (canonicalMM (fun y ↦ h₀ y + ∑ S ∈ 𝒜, ∏ i ∈ S, y i)))
      (translationDesignBlocks (canonicalMM h₀))) := by
  induction 𝒜 using Finset.induction_on with
  | empty =>
    simpa using ⟨Iso.mkOfEquivs (Equiv.refl _) (Equiv.refl _) fun _ _ ↦ Iff.rfl⟩
  | insert S₀ 𝒜 hS₀ ih =>
    have hS₀_card : 1 ≤ S₀.card ∧ S₀.card ≤ 3 := h𝒜 S₀ (Finset.mem_insert_self S₀ 𝒜)
    obtain ⟨e₁⟩ := ih fun S hS ↦ h𝒜 S (Finset.mem_insert_of_mem hS)
    obtain ⟨e₂⟩ := translationDesignIso_canonicalMM_add_monomial
      (fun y ↦ h₀ y + ∑ S ∈ 𝒜, ∏ i ∈ S, y i) hS₀_card.1 hS₀_card.2
    have hfun : (fun y ↦ h₀ y + ∑ S ∈ insert S₀ 𝒜, ∏ i ∈ S, y i) =
        fun y ↦ (h₀ y + ∑ S ∈ 𝒜, ∏ i ∈ S, y i) + ∏ i ∈ S₀, y i := by
      ext y
      rw [Finset.sum_insert hS₀]
      ring
    rw [hfun]
    exact ⟨e₂.symm.trans e₁⟩

/-- For any Boolean function `g : (ι → ZMod 2) → ZMod 2` with `algDegree g ≤ 3`, the translation
design of `canonicalMM g` is isomorphic to the classical symplectic translation design of
`p ↦ stdQuadForm p + g 0`. -/
theorem translationDesignIso_canonicalMM_of_algDegree_le_three
    {g : (ι → ZMod 2) → ZMod 2} (hdeg : algDegree g ≤ 3) :
    Nonempty (Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ stdQuadForm p + g 0))) := by
  let ℱ : Finset (Finset ι) :=
    Finset.univ.filter fun S : Finset ι ↦ S.Nonempty ∧ anfCoeff g S ≠ 0
  have hℱ : ∀ S ∈ ℱ, 1 ≤ S.card ∧ S.card ≤ 3 := fun S hS ↦ by
    rw [Finset.mem_filter] at hS
    exact ⟨Finset.Nonempty.card_pos hS.2.1,
      (le_algDegree_of_anfCoeff_ne_zero hS.2.2).trans hdeg⟩
  have hg_eq : g = fun y ↦ g 0 + ∑ S ∈ ℱ, ∏ i ∈ S, y i :=
    funext (eval_eq_eval_zero_add_sum_filter_nonempty g)
  obtain ⟨e⟩ := translationDesignIso_canonicalMM_sum_monomials (fun _ ↦ g 0) ℱ hℱ
  rw [← hg_eq, canonicalMM_const (g 0)] at e
  exact ⟨e⟩

/-- If `algDegree g ≤ 3` and `g 0 = 0`, then `translationDesignBlocks (canonicalMM g)` is
isomorphic to `translationDesignBlocks stdQuadForm`. -/
theorem translationDesignIso_canonicalMM_stdQuadForm_of_eval_zero
    {g : (ι → ZMod 2) → ZMod 2} (hdeg : algDegree g ≤ 3) (hg0 : g 0 = 0) :
    Nonempty (Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks (stdQuadForm (ι := ι)))) := by
  obtain ⟨e⟩ := translationDesignIso_canonicalMM_of_algDegree_le_three hdeg
  have heq : (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ stdQuadForm p + g 0) = stdQuadForm := by
    ext p
    simp [hg0]
  exact ⟨heq ▸ e⟩

/-- If `algDegree g ≤ 3` and `g 0 = 1`, then `translationDesignBlocks (canonicalMM g)` is
isomorphic to `translationDesignBlocks (fun p ↦ stdQuadForm p + 1)`. -/
theorem translationDesignIso_canonicalMM_stdQuadForm_add_one_of_eval_one
    {g : (ι → ZMod 2) → ZMod 2} (hdeg : algDegree g ≤ 3) (hg0 : g 0 = 1) :
    Nonempty (Iso (translationDesignBlocks (canonicalMM g))
      (translationDesignBlocks (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ stdQuadForm p + 1))) := by
  obtain ⟨e⟩ := translationDesignIso_canonicalMM_of_algDegree_le_three hdeg
  rw [hg0] at e
  exact ⟨e⟩

end MonomialElimination

/-! ### 5. Degree Bounds, EA-Equivalence Reduction, Conjecture I.4, and Theorem I.5 -/

section SufficiencyAndConjecture

variable {ι : Type*}

/-- Reindexing a product-space Boolean function `((ι → ZMod 2) × (ι → ZMod 2)) → ZMod 2` as a
Boolean function on `ι ⊕ ι → ZMod 2` via `Equiv.sumArrowEquivProdArrow`. -/
def prodToSum (ι : Type*) (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2) :
    (ι ⊕ ι → ZMod 2) → ZMod 2 :=
  f ∘ Equiv.sumArrowEquivProdArrow ι ι (ZMod 2)

/-- Definitional unfolding of `prodToSum`. -/
lemma prodToSum_def (ι : Type*) (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2) :
    prodToSum ι f = f ∘ Equiv.sumArrowEquivProdArrow ι ι (ZMod 2) := rfl

/-- Pointwise evaluation of `prodToSum`. -/
@[simp, grind =] lemma prodToSum_apply (f : (ι → ZMod 2) × (ι → ZMod 2) → ZMod 2)
    (v : ι ⊕ ι → ZMod 2) :
    prodToSum ι f v = f (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i)) := rfl

/-- Canonical `ZMod 2`-linear equivalence
`(ι ⊕ ι → ZMod 2) ≃ₗ[ZMod 2] ((ι → ZMod 2) × (ι → ZMod 2))` splitting coordinates along `Sum.inl`
and `Sum.inr`. -/
def sumArrowLinearEquivProdArrow (ι : Type*) :
    (ι ⊕ ι → ZMod 2) ≃ₗ[ZMod 2] ((ι → ZMod 2) × (ι → ZMod 2)) where
  toEquiv := Equiv.sumArrowEquivProdArrow ι ι (ZMod 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `sumArrowLinearEquivProdArrow`. -/
lemma sumArrowLinearEquivProdArrow_def (ι : Type*) :
    (sumArrowLinearEquivProdArrow ι).toEquiv = Equiv.sumArrowEquivProdArrow ι ι (ZMod 2) := rfl

/-- Forward evaluation of `sumArrowLinearEquivProdArrow`. -/
@[simp, grind =] lemma sumArrowLinearEquivProdArrow_apply (v : ι ⊕ ι → ZMod 2) :
    sumArrowLinearEquivProdArrow ι v = (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i)) := rfl

section DegreeBounds

variable [Fintype ι] [DecidableEq ι]

/-- The algebraic degree of `prodToSum ι (canonicalMM g)` is at most `max 2 (algDegree g)`. -/
theorem algDegree_canonicalMM_le (g : (ι → ZMod 2) → ZMod 2) :
    algDegree (prodToSum ι (canonicalMM g)) ≤ max 2 (algDegree g) := by
  let f₁ : (ι ⊕ ι → ZMod 2) → ZMod 2 :=
    fun v ↦ ∑ i : ι, v (Sum.inl i) * v (Sum.inr i)
  let L : (ι ⊕ ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun v i ↦ v (Sum.inr i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f₂ : (ι ⊕ ι → ZMod 2) → ZMod 2 := fun v ↦ g (L v + 0)
  have hdecomp : prodToSum ι (canonicalMM g) = f₁ + f₂ := by
    ext v
    simp [prodToSum_apply, canonicalMM_apply, dotProduct, f₁, f₂, L]
  have hX : ∀ s : ι ⊕ ι,
      (MvPolynomial.X s : MvPolynomial (ι ⊕ ι) (ZMod 2)).totalDegree ≤ 1 := fun s ↦ by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm
    rw [MvPolynomial.X] at hm
    have hms := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hms
    simp
  have hf₁ : algDegree f₁ ≤ 2 := by
    let p : MvPolynomial (ι ⊕ ι) (ZMod 2) :=
      ∑ i : ι, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)
    refine algDegree_le_iff_exists_mvPolynomial.mpr ⟨p, ?_, fun v ↦ by simp [p, f₁]⟩
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hX (Sum.inl i)) (hX (Sum.inr i)))
  have hf₂ : algDegree f₂ ≤ algDegree g :=
    algDegree_comp_linear_add_le g L 0
  rw [hdecomp]
  exact (algDegree_add_le f₁ f₂).trans (max_le_max hf₁ hf₂)

/-- Any Boolean function EA-equivalent to `prodToSum ι (canonicalMM g)` with `algDegree g ≤ 3`
has algebraic degree at most `3`. -/
theorem algDegree_le_three_of_isEAEquivalent_canonicalMM {g : (ι → ZMod 2) → ZMod 2}
    {f : (ι ⊕ ι → ZMod 2) → ZMod 2} (hdeg : algDegree g ≤ 3)
    (hEA : IsEAEquivalent (prodToSum ι (canonicalMM g)) f) :
    algDegree f ≤ 3 := by
  have h1 : algDegree (prodToSum ι (canonicalMM g)) ≤ 3 :=
    (algDegree_canonicalMM_le g).trans (max_le (by decide) hdeg)
  exact (hEA.algDegree_le_iff (by decide : 1 ≤ 3)).mp h1

end DegreeBounds

section EAReduction

variable [Fintype ι]

/-- Absorbing an affine perturbation into `canonicalMM g`: any `f : (ι ⊕ ι → ZMod 2) → ZMod 2`
that is EA-equivalent to `prodToSum ι (canonicalMM g)` has the form
`z ↦ canonicalMM g' (A z + a)` for a linear equivalence `A`, shift `a`, and function `g'`
obtained from `g` by a translation and constant shift `g' y = g (y + b₁) + c`. -/
theorem exists_canonicalMM_comp_affine_of_isEAEquivalent (g : (ι → ZMod 2) → ZMod 2)
    {f : (ι ⊕ ι → ZMod 2) → ZMod 2} (hEA : IsEAEquivalent (prodToSum ι (canonicalMM g)) f) :
    ∃ (A : (ι ⊕ ι → ZMod 2) ≃ₗ[ZMod 2] ((ι → ZMod 2) × (ι → ZMod 2)))
      (a : (ι → ZMod 2) × (ι → ZMod 2)) (b₁ : ι → ZMod 2) (c : ZMod 2),
      ∀ z : ι ⊕ ι → ZMod 2,
        f z = canonicalMM (fun y ↦ g (y + b₁) + c) (A z + a) := by
  classical
  rcases hEA with ⟨B, a₀, b, ε, hf⟩
  let A : (ι ⊕ ι → ZMod 2) ≃ₗ[ZMod 2] ((ι → ZMod 2) × (ι → ZMod 2)) :=
    B.trans (sumArrowLinearEquivProdArrow ι)
  let a₁ : (ι → ZMod 2) × (ι → ZMod 2) := sumArrowLinearEquivProdArrow ι a₀
  let L : ((ι → ZMod 2) × (ι → ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p ↦ dotProduct b (A.symm p)
      map_add' := fun p q ↦ by rw [map_add, dotProduct_add]
      map_smul' := fun r p ↦ by rw [map_smul, dotProduct_smul, smul_eq_mul]; rfl }
  let L₁ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    L.comp (LinearMap.inl (ZMod 2) (ι → ZMod 2) (ι → ZMod 2))
  let L₂ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    L.comp (LinearMap.inr (ZMod 2) (ι → ZMod 2) (ι → ZMod 2))
  let b₁ : ι → ZMod 2 := fun i ↦ L₁ (Pi.single i 1)
  let b₂ : ι → ZMod 2 := fun i ↦ L₂ (Pi.single i 1)
  let ε' : ZMod 2 := L a₁ + ε
  let c : ZMod 2 := dotProduct b₂ b₁ + ε'
  refine ⟨A, a₁ + (b₂, b₁), b₁, c, fun z ↦ ?_⟩
  have hBz : sumArrowLinearEquivProdArrow ι (B z + a₀) = A z + a₁ :=
    map_add (sumArrowLinearEquivProdArrow ι) (B z) a₀
  have hprod : prodToSum ι (canonicalMM g) (B z + a₀) = canonicalMM g (A z + a₁) := by
    change canonicalMM g (sumArrowLinearEquivProdArrow ι (B z + a₀)) = canonicalMM g (A z + a₁)
    rw [hBz]
  have hsymm : A.symm (A z + a₁) = z + A.symm a₁ := by
    rw [map_add, A.symm_apply_apply]
  have hLz : dotProduct b z = L (A z + a₁) + L a₁ := by
    have h1 : L (A z + a₁) = dotProduct b z + L a₁ := by
      change dotProduct b (A.symm (A z + a₁)) = dotProduct b z + dotProduct b (A.symm a₁)
      rw [hsymm, dotProduct_add]
    rw [h1, add_assoc, zmod2_add_self, add_zero]
  set x : ι → ZMod 2 := (A z + a₁).1
  set y : ι → ZMod 2 := (A z + a₁).2
  have hL_split : L (x, y) = dotProduct b₁ x + dotProduct b₂ y := by
    have hpair : ((x, y) : (ι → ZMod 2) × (ι → ZMod 2)) = (x, 0) + (0, y) := by
      ext i <;> simp
    rw [hpair, map_add]
    exact congrArg₂ (· + ·) (linearMap_eq_dotProduct L₁ x) (linearMap_eq_dotProduct L₂ y)
  have hlin : dotProduct b z + ε = dotProduct b₁ x + dotProduct b₂ y + ε' := by
    rw [hLz]
    change L (x, y) + L a₁ + ε = dotProduct b₁ x + dotProduct b₂ y + (L a₁ + ε)
    rw [hL_split, add_assoc]
  rw [hf z, hprod, hlin]
  have hfst : (A z + (a₁ + (b₂, b₁))).1 = x + b₂ := by
    rw [← add_assoc]
    rfl
  have hsnd : (A z + (a₁ + (b₂, b₁))).2 = y + b₁ := by
    rw [← add_assoc]
    rfl
  rw [canonicalMM_apply, canonicalMM_apply, hfst, hsnd]
  change dotProduct x y + g y + (dotProduct b₁ x + dotProduct b₂ y + ε') =
    dotProduct (x + b₂) (y + b₁) + (g (y + b₁ + b₁) + c)
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm x b₁]
  have hyb : y + b₁ + b₁ = y := by
    rw [add_assoc, elem2_add_self, add_zero]
  rw [hyb]
  dsimp [c]
  calc dotProduct x y + g y + (dotProduct b₁ x + dotProduct b₂ y + ε')
      = dotProduct x y + g y + (dotProduct b₁ x + dotProduct b₂ y +
          (dotProduct b₂ b₁ + dotProduct b₂ b₁ + ε')) := by
        rw [zmod2_add_self, zero_add]
    _ = dotProduct x y + dotProduct b₂ y + (dotProduct b₁ x + dotProduct b₂ b₁) +
          (g y + (dotProduct b₂ b₁ + ε')) := by
        ring

/-- If `f : (ι ⊕ ι → ZMod 2) → ZMod 2` is EA-equivalent to `prodToSum ι (canonicalMM g)` with
`algDegree g ≤ 3`, then `translationDesignBlocks f` is isomorphic to a classical symplectic
translation design `translationDesignBlocks (fun p ↦ stdQuadForm p + c)`. -/
theorem translationDesignIso_of_isEAEquivalent_canonicalMM_of_algDegree_le_three
    [DecidableEq ι] {g : (ι → ZMod 2) → ZMod 2} {f : (ι ⊕ ι → ZMod 2) → ZMod 2}
    (hdeg : algDegree g ≤ 3) (hEA : IsEAEquivalent (prodToSum ι (canonicalMM g)) f) :
    ∃ c : ZMod 2, Nonempty (Iso (translationDesignBlocks f)
      (translationDesignBlocks (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ stdQuadForm p + c))) := by
  obtain ⟨A, a, b₁, c₀, hf⟩ := exists_canonicalMM_comp_affine_of_isEAEquivalent g hEA
  let idL : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) := LinearMap.id
  let g' : (ι → ZMod 2) → ZMod 2 := fun y ↦ g (y + b₁) + c₀
  have hg'_deg : algDegree g' ≤ 3 := by
    have hsplit : g' = (fun y ↦ g (idL y + b₁)) + (fun _ ↦ c₀) := rfl
    rw [hsplit]
    refine (algDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (algDegree_comp_linear_add_le g idL b₁).trans hdeg
  obtain ⟨e₂⟩ := translationDesignIso_canonicalMM_of_algDegree_le_three hg'_deg
  have hf_eq : f = fun z ↦ canonicalMM g' (A z + a) := funext hf
  let e₁ : Iso (translationDesignBlocks f) (translationDesignBlocks (canonicalMM g')) :=
    hf_eq ▸ translationDesignIsoOfLinearEquiv A a (canonicalMM g')
  exact ⟨g' 0, ⟨e₁.trans e₂⟩⟩

/-- **Sufficiency of the Polujan--Pott conjecture**: for any finite nonempty index type `ι`, if
`f : (ι ⊕ ι → ZMod 2) → ZMod 2` is EA-equivalent to `prodToSum ι (canonicalMM g)` with
`algDegree g ≤ 3`, then the automorphism group `TranslationDesignAut f` acts `2`-transitively on
`ι ⊕ ι → ZMod 2`. -/
theorem isTwoTransitiveAction_of_isEAEquivalent_canonicalMM_of_algDegree_le_three
    [DecidableEq ι] [Nonempty ι] {g : (ι → ZMod 2) → ZMod 2}
    {f : (ι ⊕ ι → ZMod 2) → ZMod 2} (hdeg : algDegree g ≤ 3)
    (hEA : IsEAEquivalent (prodToSum ι (canonicalMM g)) f) :
    IsTwoTransitiveAction (TranslationDesignAut f) (ι ⊕ ι → ZMod 2) := by
  obtain ⟨c, ⟨e⟩⟩ :=
    translationDesignIso_of_isEAEquivalent_canonicalMM_of_algDegree_le_three hdeg hEA
  exact (Iso.isTwoTransitiveAction_iff e).mpr
    (isTwoTransitiveAction_translationDesignAut_stdQuadForm c)

end EAReduction

section PolujanPottStatements

/-- The **Polujan--Pott conjecture**: for every `n ≥ 3` and bent Boolean function
`f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2`, the translation design of `f` has a `2`-transitive
automorphism group if and only if `f` is EA-equivalent to `prodToSum (Fin n) (canonicalMM g)` for
some `g : (Fin n → ZMod 2) → ZMod 2` with `algDegree g ≤ 3`. -/
def PolujanPottConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2, IsBentAt n f →
    (IsTwoTransitiveAction (TranslationDesignAut f) (Fin n ⊕ Fin n → ZMod 2) ↔
      ∃ g : (Fin n → ZMod 2) → ZMod 2,
        algDegree g ≤ 3 ∧ IsEAEquivalent (prodToSum (Fin n) (canonicalMM g)) f)

/-- Definitional unfolding of `PolujanPottConjecture`. -/
lemma polujanPottConjecture_def :
    PolujanPottConjecture =
      (∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2, IsBentAt n f →
        (IsTwoTransitiveAction (TranslationDesignAut f) (Fin n ⊕ Fin n → ZMod 2) ↔
          ∃ g : (Fin n → ZMod 2) → ZMod 2,
            algDegree g ≤ 3 ∧ IsEAEquivalent (prodToSum (Fin n) (canonicalMM g)) f)) := rfl

/-- Logical characterization of `PolujanPottConjecture`. -/
@[simp, grind =] lemma polujanPottConjecture_iff :
    PolujanPottConjecture ↔
      ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2, IsBentAt n f →
        (IsTwoTransitiveAction (TranslationDesignAut f) (Fin n ⊕ Fin n → ZMod 2) ↔
          ∃ g : (Fin n → ZMod 2) → ZMod 2,
            algDegree g ≤ 3 ∧ IsEAEquivalent (prodToSum (Fin n) (canonicalMM g)) f) := Iff.rfl

/-- The sufficiency (`←`) direction of the Polujan--Pott conjecture. -/
def PolujanPottSufficiency : Prop :=
  ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2, IsBentAt n f →
    (∃ g : (Fin n → ZMod 2) → ZMod 2,
      algDegree g ≤ 3 ∧ IsEAEquivalent (prodToSum (Fin n) (canonicalMM g)) f) →
    IsTwoTransitiveAction (TranslationDesignAut f) (Fin n ⊕ Fin n → ZMod 2)

/-- Definitional unfolding of `PolujanPottSufficiency`. -/
lemma polujanPottSufficiency_def :
    PolujanPottSufficiency =
      (∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2, IsBentAt n f →
        (∃ g : (Fin n → ZMod 2) → ZMod 2,
          algDegree g ≤ 3 ∧ IsEAEquivalent (prodToSum (Fin n) (canonicalMM g)) f) →
        IsTwoTransitiveAction (TranslationDesignAut f) (Fin n ⊕ Fin n → ZMod 2)) := rfl

/-- Logical characterization of `PolujanPottSufficiency`. -/
@[simp, grind =] lemma polujanPottSufficiency_iff :
    PolujanPottSufficiency ↔
      ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2, IsBentAt n f →
        (∃ g : (Fin n → ZMod 2) → ZMod 2,
          algDegree g ≤ 3 ∧ IsEAEquivalent (prodToSum (Fin n) (canonicalMM g)) f) →
        IsTwoTransitiveAction (TranslationDesignAut f) (Fin n ⊕ Fin n → ZMod 2) := Iff.rfl

/-- The necessity (`→`) direction of the Polujan--Pott conjecture. -/
def PolujanPottNecessity : Prop :=
  ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2, IsBentAt n f →
    IsTwoTransitiveAction (TranslationDesignAut f) (Fin n ⊕ Fin n → ZMod 2) →
    ∃ g : (Fin n → ZMod 2) → ZMod 2,
      algDegree g ≤ 3 ∧ IsEAEquivalent (prodToSum (Fin n) (canonicalMM g)) f

/-- Definitional unfolding of `PolujanPottNecessity`. -/
lemma polujanPottNecessity_def :
    PolujanPottNecessity =
      (∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2, IsBentAt n f →
        IsTwoTransitiveAction (TranslationDesignAut f) (Fin n ⊕ Fin n → ZMod 2) →
        ∃ g : (Fin n → ZMod 2) → ZMod 2,
          algDegree g ≤ 3 ∧ IsEAEquivalent (prodToSum (Fin n) (canonicalMM g)) f) := rfl

/-- Logical characterization of `PolujanPottNecessity`. -/
@[simp, grind =] lemma polujanPottNecessity_iff :
    PolujanPottNecessity ↔
      ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ f : (Fin n ⊕ Fin n → ZMod 2) → ZMod 2, IsBentAt n f →
        IsTwoTransitiveAction (TranslationDesignAut f) (Fin n ⊕ Fin n → ZMod 2) →
        ∃ g : (Fin n → ZMod 2) → ZMod 2,
          algDegree g ≤ 3 ∧ IsEAEquivalent (prodToSum (Fin n) (canonicalMM g)) f := Iff.rfl

/-- `PolujanPottConjecture` is equivalent to `PolujanPottSufficiency ∧ PolujanPottNecessity`. -/
theorem polujanPottConjecture_iff_sufficiency_and_necessity :
    PolujanPottConjecture ↔ PolujanPottSufficiency ∧ PolujanPottNecessity := by
  constructor
  · intro h
    exact ⟨fun n hn f hf hMM ↦ (h hn f hf).mpr hMM, fun n hn f hf h2t ↦ (h hn f hf).mp h2t⟩
  · rintro ⟨hsuff, hnec⟩ n hn f hf
    exact ⟨hnec hn f hf, hsuff hn f hf⟩

/-- The sufficiency part of the Polujan--Pott conjecture holds. -/
theorem polujanPottSufficiency : PolujanPottSufficiency := by
  intro n hn f _ ⟨g, hdeg, hEA⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact isTwoTransitiveAction_of_isEAEquivalent_canonicalMM_of_algDegree_le_three
    (ι := Fin n) hdeg hEA

end PolujanPottStatements

end SufficiencyAndConjecture

end Papers.arxiv_2609_13968
